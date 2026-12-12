// Powers of returns to an observed instruction history. The history is
// only a partition heuristic. Every stored path has an exact read footprint.
#include "machine.hpp"
#include "path.hpp"
namespace {
using namespace bb;
using Byte=std::uint8_t;
using std::min;
using std::max;
constexpr int extent=1<<20, span=1024;
struct Block {
    Time dt=0;
    int dx=0,lo=0,hi=0,mask=0;
    Word proof=0;
    bool complete=false;
};
struct Record {
    Block b;
    std::vector<Byte> data; // preimage, then image, over the read interval
};
struct Fork { int at,to[2]; };
struct Tree {
    // Zero = empty. Positive = record index + 1. Negative = -1 - fork index.
    int root=0;
    std::vector<Record> records;
    std::vector<Fork> forks;
    int find(const Byte* tape) const {
        int id=root;
        while (id<0) {
            const auto& f=forks[size_t(-id-1)];
            id=f.to[tape[f.at]];
        }
        return id;
    }
    void add(const Byte* before,const Byte* after,const Block& b) {
        int id=root,j=-1,k=0;
        while (id<0) {
            j=-id-1;
            k=before[forks[j].at];
            id=forks[j].to[k];
        }
        int node=int(records.size())+1;
        if (id) {
            // Any two distinct deterministic powers disagree on a common
            // read. Choose the nearest such cell to branch on. Additional
            // tests may miss a match. The final comparison is mandatory.
            const auto& old=records[id-1];
            int split=2*span;
            for (int p=max(old.b.lo,b.lo);p<=min(old.b.hi,b.hi);++p) {
                if (before[p]!=old.data[size_t(p-old.b.lo)] && std::abs(p)<std::abs(split))
                    split=p;
            }
            if (split==2*span) return;
            Fork f{split,{id,id}};
            f.to[before[split]]=node;
            forks.push_back(f);
            node=-int(forks.size());
        }
        int len=b.hi-b.lo+1;
        Record r{b,std::vector<Byte>(size_t(2*len))};
        std::copy_n(before+b.lo,len,r.data.begin());
        std::copy_n(after+b.lo,len,r.data.begin()+len);
        records.push_back(std::move(r));
        if (j<0) root=node;
        else forks[j].to[k]=node;
    }
};
struct Event { Time code; int t,p; };
struct Solver {
    const Machine m;
    const Time budget,cap,mask;
    const int length,probe,rank,arity,timeout;
    Path& path;
    std::vector<Byte> buffer;
    Byte* tape;
    std::array<Tree,61> levels;
    std::array<Time,61> calls;
    Time history=0,gate=0,traffic=0,bytes=0;
    int p=0,q,gateState=0;
    Stats s;
    Solver(const Query& input,Time work,int len,int learn,int heuristic,int base,int restart,Path& proof) :
      m(input.table),budget(input.budget),cap(work),mask(len==16 ? ~Time(0) : (Time(1)<<(4*len))-1),
      length(len),probe(learn),rank(heuristic),arity(base),timeout(restart),path(proof),buffer(2*extent+2*span),
      tape(buffer.data()+extent+span),q(input.start) {
        calls[0]=1;
        for (int i=1;i<=60;++i) calls[i]=min(max_time,calls[i-1]*arity);
    }
    void tick(Path::Sequence& seq,Block& b,int origin) {
        if (++s.work>cap || std::abs(p)>=extent) throw Limit{};
        int slot=2*q+tape[p];
        seq.step(slot);
        ++traffic; ++s.literal;
        b.mask|=1<<slot;
        b.lo=min(b.lo,p-origin); b.hi=max(b.hi,p-origin);
        auto r=m.actions[slot];
        history=((history<<4)+slot)&mask;
        tape[p]=Byte(r.mark);
        p+=r.dir; q=r.next;
        ++b.dt; b.dx=p-origin;
    }
    void choose(std::vector<Event>& trace) {
        // Favour return sites with many visits at the same physical position.
        std::sort(trace.begin(),trace.end(),[](const Event& a,const Event& b) {
            return a.code!=b.code ? a.code<b.code : a.t<b.t;
        });
        gate=history;
        Time best=0;
        for (size_t i=0,j;i<trace.size();i=j) {
            unsigned fixed=0,moving=0,distance=0;
            for (j=i+1;j<trace.size() && trace[j].code==trace[i].code;++j) {
                int d=std::abs(trace[j].p-trace[j-1].p);
                distance+=unsigned(d);
                if (d) ++moving; else ++fixed;
            }
            if (trace[j-1].t<probe*3/4 || fixed+moving<3) continue;
            Time f=fixed+1;
            Time score;
            if (rank==0) score=f*f*1024/(moving+1);
            else if (rank==1) score=f*1024/(distance+1);
            else if (rank==2) score=(f+moving)*1024;
            else score=(fixed>=4 ? 1u<<24 : 0u)+Time(trace[j-1].t-trace[i].t)*1024/(moving+1);
            if (score>best) { best=score; gate=trace[i].code; }
        }
    }
    Block begin() {
        std::vector<Event> trace;
        Block a;
        Path::Sequence seq(path);
        int origin=p;
        while (q!=halt && traffic<budget && a.dt<Time(probe)) {
            tick(seq,a,origin);
            if (a.dt>=Time(length)) trace.push_back({history,int(a.dt),p});
        }
        if (q!=halt && traffic<budget) {
            choose(trace);
            while (q!=halt && traffic<budget && history!=gate) {
                tick(seq,a,origin);
                if (timeout && a.dt>=Time(probe+timeout)) {
                    gate=history;
                    break;
                }
            }
            gateState=q;
        }
        a.proof=seq.root();
        return a;
    }
    Block concatenate(const Block& a,const Block& b) {
        if (!a.dt) return b;
        if (!b.dt) return a;
        return {a.dt+b.dt,a.dx+b.dx,min(a.lo,a.dx+b.lo),max(a.hi,a.dx+b.hi),
                a.mask|b.mask,path.join(a.proof,b.proof),a.complete&&b.complete};
    }
    Block power(int k) {
        if (++s.work>cap) throw Limit{};
        check(q==gateState && history==gate && q!=halt && traffic<budget,"gate precondition");
        auto& level=levels[k];
        int origin=p;
        auto* in=tape+origin;
        int id=level.find(in);
        if (id) {
            const auto& r=level.records[id-1];
            auto a=r.b;
            int n=a.hi-a.lo+1;
            if (a.dt<=budget-traffic && std::equal(in+a.lo,in+a.hi+1,r.data.begin())) {
                std::copy_n(r.data.begin()+n,n,in+a.lo);
                traffic+=a.dt; p+=a.dx;
                if (std::abs(p)>extent) throw Limit{};
                ++s.hits; s.cached+=a.dt;
                s.max_group=max(s.max_group,calls[k]);
                return a;
            }
        }
        std::array<Byte,2*span> original;
        std::copy_n(in-span,2*span,original.begin());
        Block a;
        if (!k) {
            ++s.jumps;
            Path::Sequence seq(path);
            do { tick(seq,a,origin); }
            while (traffic<budget && q!=halt && history!=gate && (!timeout || a.dt<Time(timeout)));
            a.complete=q!=halt && history==gate;
            a.proof=seq.root();
        } else {
            a=power(k-1);
            for (int j=1;j<arity;++j) {
                if (q==halt || traffic==budget || !a.complete) { a.complete=false; return a; }
                Block b=power(k-1);
                a=concatenate(a,b);
            }
        }
        if (a.complete && a.lo>=-span && a.hi<span && s.pieces<(1u<<17) && bytes<(40u<<20)) {
            check(q==gateState && history==gate,"invalid return");
            auto size=level.records.size();
            level.add(original.data()+span,in,a);
            if (size!=level.records.size()) {
                ++s.pieces; bytes+=2*(a.hi-a.lo+1);
            }
        }
        return a;
    }
    void run(const Query& input,const std::string& mode) {
        path.start(input);
        Block a;
        while (q!=halt && traffic<budget) {
            Block prefix=begin();
            a=concatenate(a,prefix);
            if (q!=halt && traffic<budget) {
                auto tail=power(60);
                a=concatenate(a,tail);
            }
            if (q!=halt && traffic<budget) {
                ++s.groups;
                for (auto& t:levels) t=Tree{};
                bytes=0;
            }
        }
        check(traffic==a.dt && p==a.dx,"displacement");
        Outcome ans{a.dt,p,min(a.lo,p),max(a.hi,p),q,a.mask};
        Time ones=Time(std::count(tape+ans.lo,tape+ans.hi+1,Byte(1)));
        ans.print(input,mode,ones,[&](Pos from,Pos to) {
            std::string str;
            for (Pos i=from;i<=to;++i) str+=char('0'+tape[i]);
            return str;
        });
        s.print(a.dt);
        path.finish(a.proof,ans,ones);
    }
};
} // namespace
int main(int argc,char** argv) {
    try {
        std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
        Time length=argc>1 ? number(argv[1]) : 12;
        Time cap=argc>2 ? number(argv[2]) : 500000;
        auto mode=style(argc,argv,3);
        Time probe=argc>4 ? number(argv[4]) : 8192;
        Time rank=argc>5 ? number(argv[5]) : 0;
        Time arity=argc>6 ? number(argv[6]) : 2;
        Time timeout=argc>7 ? number(argv[7]) : 2048;
        bool audit=argc==9 && std::string(argv[8])=="audit";
        check((argc<=8 || audit) && arity>=2 && arity<=8 && timeout<=1000000 && length>=1 && length<=16 && cap && cap<=1000000000
              && probe>=length && probe<=131072 && rank<=3,
              "usage: returns [length] [work] [sample|full|compact] [probe] [rank] [arity] [restart] [audit]");
        Query input;
        Path path(audit);
        while (input.read()) {
            Solver sim(input,cap,int(length),int(probe),int(rank),int(arity),int(timeout),path);
            try { sim.run(input,mode); }
            catch (Limit&) {
                if (audit) std::clog<<"limit\n";
                std::cout<<input.id<<"\tLIMIT\t"<<sim.s.work<<'\t'<<sim.traffic<<'\n';
            }
        }
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 2; }
}
