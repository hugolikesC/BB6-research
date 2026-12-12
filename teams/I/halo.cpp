// Variable-radius overlapping intervals on a byte array of b-bit letters.
#include "machine.hpp"
#include <cstring>

namespace {
using namespace bb;
using std::max;
using std::min;
using Byte=std::uint8_t;
constexpr int outer=256, extent=1<<20;
struct Jump {
    Time dt;
    std::int16_t p,lo,hi;
    std::uint16_t mask;
    std::int8_t q;
};
struct Entry {
    Jump a;
    Word part,generation,serial;
};
inline Time hash(const Byte* ptr,int n) {
    Time h=0x9e3779b97f4a7c15ULL;
    for (; n>=8; ptr+=8,n-=8) {
        Time a;
        std::memcpy(&a,ptr,8);
        h=(h^a)*0xd6e8feb86659fd93ULL;
    }
    Time a=0;
    if (n) std::memcpy(&a,ptr,size_t(n));
    return (h^a)*0xbf58476d1ce4e5b9ULL;
}
struct Layer {
    int k,shift;
    std::vector<Entry> slot;
    std::vector<Byte> words;
    std::vector<Word> index;
    Layer(int b,int radius) : k(radius),shift(49) {
        while (shift<57 && (Time{1}<<(64-shift))*k*k>524288) ++shift;
        size_t n=k==1 ? 12u<<(2*b) : 1u<<(64-shift);
        slot.resize(n);
        words.resize(4*k*n);
        if (k!=1) index.resize(2*n);
    }
    Byte* key(Word id) { return &words[4*k*size_t(id)]; }
    Word address(Time value) const {
        value^=value>>32;
        return Word((value*0x94d049bb133111ebULL)>>shift);
    }
    Word& alias(Time value,int side) { return index[2*address(value)+side]; }
};
struct Sim {
    int b,n,stride,geometry;
    Time cap;
    bool trim;
    History h;
    Stats s;
    std::vector<Layer> layers;
    std::vector<Byte> storage;
    Byte* const tape;
    int first=0,last=0;
    Sim(int bits,int radius,int step,int mode,Time work,bool masks) :
        b(bits),n(radius),stride(step),geometry(mode),cap(work),trim(masks),
        storage(2*extent),tape(storage.data()+extent) {
        layers.reserve(n);
        for (int k=1;k<=n;++k) layers.emplace_back(b,k);
    }
    bool valid(const Entry& c,Word part,Time remaining) {
        return c.part==part && c.a.dt<=remaining && h.valid(c.generation,c.a.mask);
    }
    Jump hit(const Entry& c) {
        ++s.hits; s.cached+=c.a.dt;
        if (c.serial!=h.serial) {
            s.earlier+=c.a.dt;
            if (c.generation!=h.generation) s.other+=c.a.dt;
        }
        return c.a;
    }
    Jump solve(Byte* center,int k,int state,int side,Time budget) {
        if (++s.work>cap) throw Limit{};
        Byte* tape=center-k;
        int w=k*b;
        auto& layer=layers[k-1];
        Word part=Word(2*state+side);
        Time code[2]{};
        Word id;
        if (k==1) id=(part<<(2*b)) | (tape[0]<<b) | tape[1];
        else {
            Time salt=part*0x9e3779b97f4a7c15ULL;
            code[0]=hash(tape,k)+salt;
            code[1]=hash(center,k)+salt;
            id=layer.address(code[0]+0xbf58476d1ce4e5b9ULL*code[1]);
        }
        Entry& e=layer.slot[id];
        Byte* key=layer.key(id);
        if (valid(e,part,budget) && !std::memcmp(key,tape,2*k)) {
            std::memcpy(tape,key+2*k,2*k);
            return hit(e);
        }
        if (trim && k>1) for (int j=0;j<2;++j) {
            int dir=side^j;
            Word old=layer.alias(code[dir],dir);
            const auto& c=layer.slot[old];
            if (old==id || !valid(c,part,budget) || (c.a.p>=w)!=bool(dir)) continue;
            int lo=(w+c.a.lo)/b,hi=(w+c.a.hi)/b+1;
            // The endpoint outside the interval is visited but not read.
            int start=dir ? lo:0, size=(dir ? 2*k:hi)-start;
            auto* ptr=layer.key(old)+start;
            if (!std::memcmp(ptr,tape+start,size)) {
                std::memcpy(tape+start,ptr+2*k,size);
                ++s.groups; s.max_group+=c.a.dt;
                return hit(c);
            }
        }
        e.generation=0; // This layer cannot be re-entered before we return.
        std::memcpy(key,tape,2*k);
        int p=side-1,lo=p,hi=p,q=state,m=0;
        int sq=q,sp=p;
        Time dt=0,st=0,count=0,next=k==1 ? 0 : 32;
        std::array<Byte,2*outer> snap;
        do {
            if (count>=next) {
                std::memcpy(snap.data(),tape,2*k);
                sq=q; sp=p; st=dt; next=2*count+1;
            }
            if (k==1) {
                if (++s.work>cap) throw Limit{};
                ++s.literal;
                Byte& data=tape[p>=0];
                int pos=p>=0 ? p : p+b;
                int slot=2*q+int((data>>pos)&1);
                auto rule=h.rules[slot]; m|=1<<slot;
                data=Byte((data&~(1<<pos)) | (rule.mark<<pos));
                p+=rule.dir; q=rule.next; ++dt;
                lo=min(lo,p); hi=max(hi,p);
            } else {
                int off=(p>=0 ? p+1 : p)/b;
                int r=std::abs(off);
                check(p==off*b || p==off*b-1,"unaligned cut");
                int kid;
                if (!r) kid=stride ? max(1,k-stride) : k/2;
                else if (geometry==0) kid=min(r,k-r);
                else kid=k-r;
                auto a=solve(center+off,kid,q,p==off*b,budget-dt);
                dt+=a.dt; m|=a.mask;
                p=off*b+a.p; q=a.q;
                lo=min(lo,off*b+a.lo); hi=max(hi,off*b+a.hi);
            }
            if (p< -w || p>=w || dt==budget || q==halt) break;
            if ((k==1 || count>=32) && sq==q && sp==p && !std::memcmp(snap.data(),tape,2*k)) {
                Time d=dt-st,skip=(budget-dt)/d*d;
                s.cycles+=skip; dt+=skip;
            }
            ++count;
        } while (dt<budget);
        Jump a{dt,std::int16_t(p),std::int16_t(lo),std::int16_t(hi),
               std::uint16_t(m),std::int8_t(q)};
        if (p< -w || p>=w) {
            e={a,part,h.generation,h.serial};
            std::memcpy(key+2*k,tape,2*k);
            if (trim && k>1) layer.alias(code[p>=w],p>=w)=id;
        }
        return a;
    }
    void run(const Query& input,const std::string& mode) {
        h.begin(input.table); s=Stats{};
        std::fill(tape+first,tape+last,0);
        first=last=0;
        Outcome a; a.q=input.start;
        int cut=0,side=1;
        while (a.dt<input.budget && a.q!=halt) {
            if (cut-n<=-extent || cut+n>=extent) throw Limit{};
            first=min(first,cut-n); last=max(last,cut+n);
            ++s.jumps;
            auto step=solve(tape+cut,n,a.q,side,input.budget-a.dt);
            a.q=step.q; a.dt+=step.dt; a.mask|=step.mask; a.p=cut*b+step.p;
            a.lo=min(a.lo,Pos(cut*b+step.lo)); a.hi=max(a.hi,Pos(cut*b+step.hi));
            side=step.p>=n*b;
            cut+=side ? n : -n;
        }
        Time ones=0;
        for (int i=first;i<last;++i) ones+=__builtin_popcount(tape[i]);
        s.pieces=last-first;
        auto read=[&](Pos from,Pos to) {
            std::string result;
            for (Pos p=from;p<=to;++p) {
                Pos j=p<0 ? -1-((-1-p)/b) : p/b;
                result+=char('0'+((tape[j]>>(p-b*j))&1));
            }
            return result;
        };
        a.print(input,mode,ones,read); s.print(a.dt);
    }
};
} // namespace

int main(int argc,char** argv) {
    try {
        std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
        Time width=argc>1 ? number(argv[1]) : 4;
        Time cap=argc>2 ? number(argv[2]) : 30000000;
        auto mode=style(argc,argv,3);
        Time n=argc>4 ? number(argv[4]) : 32;
        Time stride=argc>5 ? number(argv[5]) : 1;
        Time trim=argc>6 ? number(argv[6]) : 1;
        Time geom=argc>7 ? number(argv[7]) : 0;
        check(argc<=8 && width>=2 && width<=6 && cap>=1 && cap<=1000000000 &&
              n>=1 && n<=outer && stride<=n && trim<=1 && geom<=1,
              "usage: halo [b 2..6] [work] [sample|full|compact] [radius] [stride] [trim] [geometry]");
        Sim sim{int(width),int(n),int(stride),int(geom),cap,bool(trim)};
        Query input;
        while (input.read()) {
            try { sim.run(input,mode); }
            catch (Limit&) { std::cout<<input.id<<"\tLIMIT\t"<<sim.s.work<<'\t'
                <<(sim.s.literal+sim.s.cached+sim.s.cycles)<<'\n'; }
        }
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 2; }
}
