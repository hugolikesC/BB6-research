// Nested intervals centered on every crossing. Children overlap, so a hot
// central boundary may itself be covered by a larger cached excursion.
#include "machine.hpp"

namespace {
using namespace bb;
using U = std::uint64_t;
using std::min;
using std::max;
constexpr int bits=15;
constexpr int slots=1<<bits;
U bottom(int n) { return n==64 ? ~U(0) : (U(1)<<n)-1; }
struct Jump {
    U l,r;
    Time dt;
    std::uint16_t mask;
    std::int8_t q,p,lo,hi; // coordinates relative to the cut
};
struct Cell {
    U front,back,test;
    Jump a;
    Word part,generation,serial;
};
struct Layer {
    int width;
    U word;
    std::vector<Cell> left,right,exact;
    explicit Layer(int w) : width(w),word(bottom(w)),left(slots),right(slots),exact(slots) {}
    Cell& full(U l,U r,Word part) {
        if (width<=5) return exact[((part<<width)|l)<<width|r];
        U x=l*0x9e3779b97f4a7c15ULL+r*0xbf58476d1ce4e5b9ULL+part*0x94d049bb133111ebULL;
        x^=x>>32;
        return exact[(x*0xd6e8feb86659fd93ULL)>>(64-bits)];
    }
    Cell& bucket(U front,Word part,bool exitRight) {
        U x=front+(U(part)+1)*0x9e3779b97f4a7c15ULL;
        x^=x>>32;
        auto hash=(x*0xbf58476d1ce4e5b9ULL)>>(64-bits);
        return (exitRight ? right : left)[hash];
    }
};
struct Sim {
    History h;
    Stats s;
    std::vector<Layer> layers;
    Time cap;
    bool trim;
    Time partial=0,saved=0;
    Sim(int width,int depth,Time work,bool masks) : cap(work),trim(masks) {
        layers.reserve(depth+1);
        for (int j=0;j<=depth;++j) layers.emplace_back(width<<j);
    }
    Jump solve(int k,U l,U r,int state,int side,Time budget) {
        if (++s.work>cap) throw Limit{};
        Layer& layer=layers[k];
        int w=layer.width;
        Word part=Word(2*state+side);
        auto& e=layer.full(l,r,part);
        if (e.front==l && e.back==r && e.part==part && e.a.dt<=budget &&
            h.valid(e.generation,e.a.mask)) {
            ++s.hits; s.cached+=e.a.dt;
            if (e.serial!=h.serial) {
                s.earlier+=e.a.dt;
                if (e.generation!=h.generation) s.other+=e.a.dt;
            }
            return e.a;
        }
        if (trim && w>5) for (int j=0;j<2;++j) {
            int dir=side^j;
            U front=dir ? r:l,back=dir ? l:r;
            Cell& c=layer.bucket(front,part,dir);
            if (front==c.front && c.part==part && !((back^c.back)&c.test) &&
                c.a.dt<=budget && h.valid(c.generation,c.a.mask)) {
                ++s.hits; s.cached+=c.a.dt;
                if (c.serial!=h.serial) {
                    s.earlier+=c.a.dt;
                    if (c.generation!=h.generation) s.other+=c.a.dt;
                }
                if (c.back==back) return c.a;
                ++partial; saved+=c.a.dt;
                Jump a=c.a;
                U& dest=dir ? a.l : a.r;
                dest=(dest & c.test) | (back & ~c.test);
                return a;
            }
        }
        int p=side-1,lo=p,hi=p,q=state,m=0;
        U x=l,y=r;
        Time dt=0,st=0,at=1;
        U sx=x,sy=y; int sp=p,sq=q;
        do {
            if (!k) {
                if (++s.work>cap) throw Limit{};
                ++s.literal;
                U& word=p<0 ? x:y;
                int bit=p<0 ? p+w : p;
                int rule=2*q+int((word>>bit)&1);
                auto a=h.rules[rule]; m|=1<<rule;
                word=(word&~(U(1)<<bit)) | (U(a.mark)<<bit);
                ++dt; q=a.next; p+=a.dir;
                lo=min(lo,p); hi=max(hi,p);
            } else {
                int half=w/2;
                U mask=layers[k-1].word;
                // Possible child cuts are -half, 0 and +half.
                int off=p< -1 ? -half : p>0 ? half:0;
                U a,b;
                if (off==0) { a=x>>half; b=y&mask; }
                else {
                    U z=off<0 ? x : y;
                    a=z&mask; b=z>>half;
                }
                check(p==off || p==off-1,"bad child cut");
                auto child=solve(k-1,a,b,q,p==off,budget-dt);
                if (off==0) {
                    x=(x&mask)|(child.l<<half);
                    y=(y&~mask)|child.r;
                } else {
                    (off<0 ? x:y)=child.l|(child.r<<half);
                }
                dt+=child.dt; m|=child.mask;
                p=off+child.p; q=child.q;
                lo=min(lo,off+child.lo); hi=max(hi,off+child.hi);
            }
            if (q==halt || dt==budget || p< -w || p>=w) break;
            if (p==sp && q==sq && sx==x && sy==y) {
                Time d=dt-st,skip=(budget-dt)/d*d;
                s.cycles+=skip; dt+=skip;
            }
            if (dt>=at) { sx=x; sy=y; sp=p; sq=q; st=dt; at=2*dt+1; }
        } while (dt<budget);
        Jump a{x,y,dt,std::uint16_t(m),std::int8_t(q),std::int8_t(p),std::int8_t(lo),std::int8_t(hi)};
        if (p< -w || p>=w) {
            e={l,r,0,a,part,h.generation,h.serial};
            if (!trim || w<=5) return a;
            bool dir=p>=w;
            U front=dir ? r:l,back=dir ? l:r;
            U test=layer.word;
            if (trim) test=dir ? (layer.word ^ bottom(w+lo)) : bottom(hi+1);
            layer.bucket(front,part,dir)={front,back,test,a,part,h.generation,h.serial};
        }
        return a;
    }
    void run(const Query& input,const std::string& mode) {
        h.begin(input.table); s=Stats{}; partial=saved=0;
        Outcome a; a.q=input.start;
        const int w=layers.back().width;
        std::vector<U> tape[2];
        auto word=[&](Pos index)->U& {
            size_t i=size_t(index<0 ? -1-index : index);
            auto& v=tape[index>=0];
            if (v.size()==i) {
                if (i>=1u<<20) throw Limit{};
                v.push_back(0);
            }
            return v[i];
        };
        Pos cut=0; int side=1;
        while (a.dt<input.budget && a.q!=halt) {
            ++s.jumps;
            auto b=solve(int(layers.size())-1,word(cut-1),word(cut),a.q,side,input.budget-a.dt);
            word(cut-1)=b.l; word(cut)=b.r;
            a.q=b.q; a.dt+=b.dt; a.mask|=b.mask; a.p=w*cut+b.p;
            a.lo=min(a.lo,w*cut+b.lo); a.hi=max(a.hi,w*cut+b.hi);
            side=b.p>=w;
            cut+=side ? 1 : -1;
        }
        Time ones=0;
        for (const auto& v:tape) for (auto z:v) ones+=__builtin_popcountll(z);
        s.pieces=tape[0].size()+tape[1].size();
        auto read=[&](Pos from,Pos to) {
            std::string result;
            for (Pos p=from;p<=to;++p) {
                Pos j=p<0 ? -1-((-1-p)/w) : p/w;
                size_t i=size_t(j<0 ? -1-j : j);
                auto& v=tape[j>=0];
                U z=i<v.size() ? v[i]:0;
                result+=char('0'+((z>>(p-w*j))&1));
            }
            return result;
        };
        a.print(input,mode,ones,read);
        s.groups=partial; s.max_group=saved;
        s.print(a.dt);
    }
};
} // namespace
int main(int argc,char**argv) {
    try {
        std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
        Time width=argc>1 ? number(argv[1]) : 4;
        Time cap=argc>2 ? number(argv[2]) : 30000000;
        auto mode=style(argc,argv,3);
        Time depth=argc>4 ? number(argv[4]) : 4;
        Time masks=argc>5 ? number(argv[5]) : 1;
        check(argc<=6 && width>=1 && width<=64 && depth<=6 && (width<<depth)<=64 &&
              cap>=1 && cap<=1000000000 && masks<=1,
              "usage: arches [base] [work] [sample|full|compact] [depth] [trim 0|1]");
        Sim sim{int(width),int(depth),cap,bool(masks)};
        Query input;
        while (input.read()) {
            try { sim.run(input,mode); }
            catch (Limit&) { std::cout<<input.id<<"\tLIMIT\t"<<sim.s.work<<'\t'
                <<(sim.s.literal+sim.s.cached+sim.s.cycles)<<'\n'; }
        }
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 2; }
}
