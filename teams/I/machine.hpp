// Shared conventions for exact, bounded BB(6) runs.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace bb {
using Time = std::uint64_t;
using Pos = std::int64_t;
using Word = std::uint32_t;
constexpr Time max_time = Time{1} << 60;
constexpr int halt = 6;
inline void check(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
struct Limit {};
struct Rule {
    int mark, dir, next;
    bool operator==(const Rule& r) const {
        return mark == r.mark && dir == r.dir && next == r.next;
    }
};
struct Machine {
    Rule actions[12]{};
    int states;
    explicit Machine(const std::string& t) {
        check(t.size() <= 41 && (t.size()+1)%7 == 0, "invalid table size");
        states = int((t.size()+1)/7);
        for (int i=0; i<states; ++i) {
            if (i) check(t[i*7-1] == '_', "missing separator");
            for (int j=0; j<2; ++j) {
                std::string a = t.substr(7*i+3*j, 3);
                if (a=="---") a="1RZ";
                check((a[0]=='0'||a[0]=='1') && (a[1]=='L'||a[1]=='R') &&
                    (a[2]=='Z'||(a[2]>='A'&&a[2]<'A'+states)), "invalid action");
                actions[2*i+j]={a[0]-'0', a[1]=='L' ? -1 : 1, a[2]=='Z' ? halt : a[2]-'A'};
            }
        }
    }
};
inline Time number(const std::string& x) {
    check(!x.empty() && x.find_first_not_of("0123456789")==std::string::npos, "bad unsigned integer");
    return std::stoull(x);
}
inline std::string style(int argc, char** argv, int idx) {
    std::string s = argc>idx ? argv[idx] : "sample";
    check(s=="sample" || s=="full" || s=="compact", "invalid output style");
    return s;
}
struct Query {
    std::string id, table;
    Time budget;
    int start;
    bool mirrored;
    bool read() {
        std::string q, b;
        if (!(std::cin>>id)) return false;
        check(bool(std::cin>>table>>q>>b) && q.size()==1, "expected ID TABLE STATE LIMIT");
        mirrored = q[0]>='a' && q[0]<='f';
        start = q[0]-(mirrored ? 'a':'A');
        budget=number(b);
        check(budget<=max_time && start>=0 && start<int((table.size()+1)/7), "bad query");
        return true;
    }
};
struct Stats {
    Time work=0, literal=0, cached=0, repeated=0, cycles=0, hits=0, earlier=0, other=0;
    Time series=0, periods=0, batches=0, probes=0, probe_work=0;
    Time jumps=0, groups=0, max_group=0, pieces=0;
    void print(Time t) const {
        check(literal+cached+repeated+cycles+series==t, "inconsistent clock");
        check(other<=earlier && earlier<=cached, "bad reuse accounting");
        std::cout << '\t' << work << '\t' << literal << '\t' << cached << '\t' << repeated
            << '\t' << cycles << '\t' << hits << '\t' << earlier << '\t' << other
            << '\t' << jumps << '\t' << groups << '\t' << max_group << '\t' << pieces
            << '\t' << series << '\t' << periods << '\t' << batches << '\t' << probes << '\t' << probe_work << '\n';
    }
};
struct Outcome {
    Time dt=0;
    Pos p=0, lo=0, hi=0;
    int q=0, mask=0;
    template<class Read>
    void print(const Query& query, const std::string& mode, Time ones, Read read) const {
        check(dt<=query.budget && (dt==query.budget || q==halt), "incomplete");
        check(lo<=p && p<=hi && lo<=0 && hi>=0 && ones<=Time(hi-lo+1), "bad extent");
        std::string sample;
        if (mode=="compact") sample="-";
        else if (mode=="full" || hi-lo<192) {
            if (hi-lo>=10000000) throw Limit{};
            sample=read(lo,hi);
            check(Pos(sample.size())==hi-lo+1 && Time(std::count(sample.begin(),sample.end(),'1'))==ones,
                "bad tape");
        } else {
            sample=read(lo,lo+47)+".."+read(std::max(lo,p-48+query.mirrored),std::min(hi,p+47+query.mirrored))
                   +".."+read(hi-47,hi);
        }
        std::cout<<query.id<<'\t'<<dt<<'\t'<<char(q==halt ? 'Z' : 'A'+q)
                 <<'\t'<<p<<'\t'<<lo<<'\t'<<hi<<'\t'<<ones<<'\t'<<mask<<'\t'<<sample;
    }
};
// For a candidate entry built at generation g, every slot in its read mask
// must be unchanged since g. A change followed by a reversal is conservative.
struct History {
    std::string table;
    Rule rules[12]{};
    Word changed[12]{};
    Word generation=0, serial=0;
    void begin(const std::string& t) {
        check(++serial!=0, "too many queries");
        if (t==table) return;
        ++generation;
        Machine m(t);
        for (int i=0; i<12; ++i) {
            if (!(rules[i]==m.actions[i])) changed[i]=generation;
            rules[i]=m.actions[i];
        }
        table=t;
    }
    bool valid(Word g, unsigned mask) const {
        if (!g) return false;
        if (g==generation) return true;
        for (;mask;mask&=mask-1) if (changed[__builtin_ctz(mask)]>g) return false;
        return true;
    }
};
} // namespace bb
