// Exact first exits straddling a cursor. Repeated crossings of an unchanged
// interface are a transducer on an entire strip, including the blank tail.
#include "machine.hpp"

namespace {
using namespace bb;
using std::min;
using std::max;
struct Run { Time n; Word w; };
struct Stack {
    std::vector<Run> v; // Nearest run last. Beyond the bottom are only zeros.
    void put(Word w, Time n) {
        if (!v.empty() && v.back().w==w) v.back().n+=n;
        else if (!v.empty() || w) {
            if (v.size() >= 1u<<19) throw Limit{};
            v.push_back({n,w});
        }
    }
    Time take(Word w, Time n) {
        if (v.empty()) return w ? 0 : n;
        Run& r=v.back();
        if (r.w!=w) return 0;
        n=min(n,r.n);
        if (!(r.n-=n)) v.pop_back();
        return n;
    }
    Word pop() {
        if (v.empty()) return 0;
        Word w=v.back().w;
        if (!--v.back().n) v.pop_back();
        return w;
    }
};
// Both halves are written in physical order, low bit to the left.
// x includes the final move, so -1 and width are legal.
struct Exit {
    Time dt;
    Word w;
    std::uint16_t mask;
    std::int8_t q,x,lo,hi;
};
struct Cell { Exit a; Word generation,serial; };
struct PairCell { Cell c; Word left,right,entry; };
#include "affine.hpp"
struct Sim {
    const int width;
    const Time cap;
    const bool pairs;
    const Word mask;
    History h;
    Stats s;
    std::vector<Cell> leaf;
    std::vector<PairCell> memo;
    Predictor predict;
    Sim(int w,Time limit,int method) : width(w),cap(limit),pairs(method!=0),mask((Word(1)<<w)-1),
        leaf(12u<<w),memo(pairs ? 1u<<16 : 0u),predict(method>=2) {}

    bool hit(const Cell& c, Time left) {
        if (c.a.dt>left || !h.valid(c.generation,c.a.mask)) return false;
        ++s.hits;
        s.cached+=c.a.dt;
        if (c.serial!=h.serial) {
            s.earlier+=c.a.dt;
            if (c.generation!=h.generation) s.other+=c.a.dt;
        }
        return true;
    }
    Exit small(Word w, int state, int side, Time budget) {
        if (++s.work>cap) throw Limit{};
        auto& c=leaf[((2*state+side)<<width) | w];
        if (hit(c,budget)) return c.a;
        int x=side ? 0 : width-1, q=state, lo=x, hi=x;
        int sx=x,sq=q;
        unsigned m=0;
        Word sw=w;
        Time dt=0,st=0,at=1;
        do {
            if (++s.work>cap) throw Limit{};
            ++s.literal;
            int r=2*q+int((w>>x)&1u);
            m|=1u<<r;
            Rule a=h.rules[r];
            w=(w&~(1u<<x)) | (Word(a.mark)<<x);
            q=a.next; x+=a.dir; ++dt;
            lo=min(lo,x); hi=max(hi,x);
            if (q==halt || x<0 || x>=width || dt==budget) break;
            if (x==sx && q==sq && w==sw) {
                Time d=dt-st, skip=(budget-dt)/d*d;
                s.cycles+=skip; dt+=skip;
            }
            if (dt>=at) { sw=w; sx=x; sq=q; st=dt; at=2*dt+1; }
        } while (dt<budget);
        Exit ans{dt,w,std::uint16_t(m),std::int8_t(q),std::int8_t(x),std::int8_t(lo),std::int8_t(hi)};
        if (q==halt || x<0 || x>=width) c={ans,h.generation,h.serial};
        return ans;
    }
    PairCell& slot(Word l,Word r,Word entry) {
        Word key=l*0x9e3779b1u+r*0x68e31da5u+entry*0xb5297a4du;
        return memo[key>>16];
    }
    Exit pair(Word l,Word r,int state,int side,Time budget) {
        if (++s.work>cap) throw Limit{};
        Word entry=Word(2*state+side);
        PairCell& pc=slot(l,r,entry);
        if (pc.left==l && pc.right==r && pc.entry==entry && hit(pc.c,budget)) return pc.c.a;
        Word z[2]={l,r};
        int q=state,x=width-1+side,lo=x,hi=x;
        Word sl=l,sr=r;
        int sq=q,sx=x;
        Time dt=0,st=0,at=1;
        unsigned m=0;
        do {
            auto a=small(z[side],q,side,budget-dt);
            z[side]=a.w; q=a.q; dt+=a.dt; m|=a.mask;
            int off=side*width;
            x=off+a.x;
            lo=min(lo,off+a.lo); hi=max(hi,off+a.hi);
            if (q==halt || x<0 || x>=2*width || dt==budget) break;
            // The only unfinished transfers are crossings of the central cut.
            side=1-side;
            if (x==sx && q==sq && sl==z[0] && sr==z[1]) {
                Time d=dt-st, skip=(budget-dt)/d*d;
                s.cycles+=skip; dt+=skip;
            }
            if (dt>=at) { sl=z[0]; sr=z[1]; sq=q; sx=x; st=dt; at=2*dt+1; }
        } while (dt<budget);
        Exit ans{dt,z[0]|(z[1]<<width),std::uint16_t(m),std::int8_t(q),std::int8_t(x),
                 std::int8_t(lo),std::int8_t(hi)};
        if (q==halt || x<0 || x>=2*width) pc={{ans,h.generation,h.serial},l,r,entry};
        return ans;
    }
    void run(const Query& input, const std::string& mode) {
        h.begin(input.table); s=Stats{};
        if (predict.audit) std::clog<<"strips1 "<<input.id<<' '<<input.table<<' '
            <<char('A'+input.start)<<' '<<input.budget<<' '<<width<<' '<<input.mirrored<<'\n';
        Outcome a;
        a.q=input.start;
        Word w[2]={0,0};
        Stack tape[2];
        Pos cut=0;
        int side=1;
        ++predict.epoch;
        while (a.dt<input.budget && a.q!=halt) {
            ++s.jumps;
            Word old[2]={w[0],w[1]};
            Exit b;
            if (pairs) {
                b=pair(w[0],w[1],a.q,side,input.budget-a.dt);
                w[0]=b.w&mask; w[1]=b.w>>width;
            } else {
                b=small(w[side],a.q,side,input.budget-a.dt);
                w[side]=b.w;
                int off=side*width;
                b.x+=off; b.lo+=off; b.hi+=off;
            }
            a.mask|=b.mask;
            a.dt+=b.dt;
            a.lo=min(a.lo,cut-width+b.lo);
            a.hi=max(a.hi,cut-width+b.hi);
            a.p=cut-width+b.x;
            int prev=a.q;
            a.q=b.q;
            if (a.q==halt || a.dt==input.budget) break;
            int next=b.x>=width;
            if (!pairs && side!=next) {
                side=next;
                continue;
            }
            check(b.x==(next ? 2*width : -1), "interior exit");
            Time extra=0;
            // After shifting, the front becomes the trailing word. A matching
            // run in front restores both registers and the entry exactly.
            if (side==next && prev==a.q && w[side]==old[1-side]) {
                extra=tape[side].take(old[side],(input.budget-a.dt)/b.dt);
                if (extra) {
                    ++s.groups;
                    s.max_group=max(s.max_group,extra+1);
                    s.repeated+=extra*b.dt; a.dt+=extra*b.dt;
                    Pos d=Pos(extra)*(side ? width : -width);
                    a.lo=min(a.lo,cut-width+b.lo+d);
                    a.hi=max(a.hi,cut-width+b.hi+d);
                    a.p+=d;
                }
            }
            bool turn=next!=side;
            side=next;
            tape[1-side].put(w[1-side],extra+1);
            w[1-side]=w[side]; w[side]=tape[side].pop();
            cut+=Pos(extra+1)*(side ? width : -width);
            if (turn && !predict.shapes.empty() && a.dt<input.budget)
                predict.attempt(*this,a,side,w,tape,cut,input.budget-a.dt);
        }
        auto runs=[&](auto visit) {
            for (int j=0;j<2;++j) {
                Pos p=cut;
                auto add=[&](Word z,Time n) {
                    Pos d=Pos(n)*width;
                    visit(z,j ? p : p-d,j ? p+d : p,n);
                    p+=j ? d : -d;
                };
                add(w[j],1);
                for (auto i=tape[j].v.rbegin();i!=tape[j].v.rend();++i) add(i->w,i->n);
            }
        };
        Time ones=0;
        runs([&](Word w,Pos,Pos,Time n) { ++s.pieces; ones+=n*__builtin_popcount(w); });
        auto read=[&](Pos from,Pos to) {
            std::string z(size_t(to-from+1),'0');
            runs([&](Word w,Pos x,Pos y,Time) {
                if (w) for (Pos p=max(from,x);p<=min(to,y-1);++p)
                    z[size_t(p-from)]=char('0'+((w>>((p-x)%width))&1));
            });
            return z;
        };
        a.print(input,mode,ones,read); s.print(a.dt);
        if (predict.audit) {
            std::clog<<"end "<<a.dt<<' '<<a.q<<' '<<a.p<<' '<<a.lo<<' '<<a.hi<<' '<<ones<<' '<<a.mask
                     <<' '<<cut<<' '<<w[0]<<' '<<w[1];
            for (int j=0;j<2;++j) {
                std::clog<<' '<<tape[j].v.size();
                for (auto r:tape[j].v) std::clog<<' '<<r.w<<' '<<r.n;
            }
            std::clog<<'\n';
        }
    }
};
} // namespace
int main(int argc,char**argv) {
    try {
        std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
        Time width=argc>1 ? number(argv[1]) : 12, work=argc>2 ? number(argv[2]) : 30000000;
        auto mode=style(argc,argv,3);
        auto method=argc>4 ? number(argv[4]) : 2;
        bool audit=argc==6 && std::string(argv[5])=="audit";
        check((argc<=5 || (audit && method>0)) && width>=1 && width<=16 && work>0 && work<=1000000000 && method<=2,
              "usage: strips [width 1..16] [work 1..1e9] [sample|full|compact] [method 0|1|2] [audit]");
        Sim sim{int(width),work,int(method)};
        sim.predict.audit=audit;
        Query input;
        while (input.read()) {
            try { sim.run(input,mode); }
            catch (Limit&) { if (audit) std::clog<<"limit\n"; std::cout<<input.id<<"\tLIMIT\t"<<sim.s.work<<'\n'; }
        }
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 2; }
}
