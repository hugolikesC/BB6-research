// An optional DAG of concatenations of raw rule numbers. A slot collision
// only loses compression. Proof records have implicit, increasing IDs.
#pragma once
#include "machine.hpp"
namespace bb {
struct Path {
    struct Pair { Word left,right,id; };
    std::vector<Pair> table;
    Word next=13;
    explicit Path(bool enabled) : table(enabled ? 1u<<16 : 0u) {}
    bool on() const { return !table.empty(); }
    void start(const Query& query) {
        if (!on()) return;
        std::fill(table.begin(),table.end(),Pair{});
        next=13;
        std::clog<<"path1 "<<query.id<<' '<<query.table<<' '<<char('A'+query.start)
                 <<' '<<query.budget<<' '<<query.mirrored<<'\n';
    }
    Word join(Word l,Word r) {
        if (!on()) return 0;
        if (!l || !r) return l|r;
        auto& x=table[(l*0x9e3779b1u+r*0x68e31da5u)>>16];
        if (x.left!=l || x.right!=r) {
            if (next>=250000) throw Limit{};
            x={l,r,next++};
            std::clog<<l<<' '<<r<<'\n';
        }
        return x.id;
    }
    void finish(Word root,const Outcome& a,Time ones) const {
        if (on()) std::clog<<"end "<<root<<' '<<a.dt<<' '<<a.q<<' '<<a.p<<' '
                          <<a.lo<<' '<<a.hi<<' '<<ones<<' '<<a.mask<<'\n';
    }
    struct Sequence {
        Path& path;
        Time count=0;
        Word parts[62]{};
        explicit Sequence(Path& p) : path(p) {}
        void step(int rule) {
            if (!path.on()) return;
            Word id=Word(rule+1);
            int i=0;
            for (Time m=count;m&1;m>>=1) id=path.join(parts[i++],id);
            parts[i]=id;
            ++count;
        }
        Word root() const {
            Word id=0;
            for (int i=0;i<=60;++i)
                if (count&(Time(1)<<i)) id=path.join(parts[i],id);
            return id;
        }
    };
};
} // namespace bb
