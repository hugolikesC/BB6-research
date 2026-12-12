// Certificate generator AND verifier for the weighted inverse bound.
// Exact integer arithmetic, no tolerances or rate estimates.
// Prove a super-solution on 577317 ternary states and three directions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <vector>

namespace {
using I = std::int64_t;
using Row = std::array<int,6>;
using Weight = std::array<std::uint32_t,3>;
constexpr int N=2187, M=3*N;
constexpr I scale=5000000, a=1217319, b=1092454, lambda=6477500;
// lambda/scale = 1.2955; a,b round 10^6 times (3/2)^s,(6/5)^s
// upward for s=97/200. The power comparisons are checked in check.py.

void require(bool x) { if (!x) throw std::logic_error("certificate check"); }

// Obtain all (x,y) mod N admitting at least 7 unguarded integer predecessors.
// At each round the old encoding is x*k+y, with residues in [0,k).
std::vector<int> active_ids() {
    std::vector<int> states={0};
    for(int k=1; k<N; k*=3) {
        std::vector<int> next;
        next.reserve(states.size()*6);
        for(int id:states) {
            const int x=id/k, y=id%k;
            for(int j=0; j<3; ++j) {
                next.push_back((x-y+j*k+3*k)%(3*k)*(3*k)+3*y);
                next.push_back((3*x+1)*(3*k)+(y-x+j*k+3*k)%(3*k));
            }
        }
        std::sort(next.begin(),next.end());
        next.erase(std::unique(next.begin(),next.end()),next.end());
        next.swap(states);
    }
    require(states.size()==192439);
    // Retain d=x-y modulo M and y modulo N.
    std::vector<int> ids;
    ids.reserve(3*states.size());
    for(int id:states) {
        const int x=id/N, y=id%N;
        for(int j=0; j<3; ++j) ids.push_back(((x-y+N)%N+j*N)*N+y);
    }
    std::sort(ids.begin(),ids.end());
    require(std::adjacent_find(ids.begin(),ids.end())==ids.end());
    return ids;
}

std::vector<Row> graph() {
    const std::vector<int> ids=active_ids();
    auto id=[&](int x)->int {
        const auto it=std::lower_bound(ids.begin(),ids.end(),x);
        return it!=ids.end() && *it==x ? int(it-ids.begin())+1 : 0;
    };
    std::vector<Row> g(1);  // vertex 0 gives a zero contribution
    g.reserve(ids.size()+1);
    for (int code:ids) {
        const int d=code/N, v=code%N;
        Row row{};
        for(int j=0; j<3; ++j) {
            const int y=v+j*N, x=(d+y)%M;
            if(y%3==0) row[2*j]=id(x*N+y/3);
            if(x%3==1) row[2*j+1]=id((M-y)%M*N+(y+(x-1)/3)%N);
        }
        g.push_back(row);
    }
    return g;
}

// Each admissible lift groups its A and B contributions. Rows have 3 lifts.
// A zero child has identically zero weight. The bound only concerns paths
// that stay inside the active graph. The proof discards 7 final letters.
std::array<I,3> bellmanUpper(const Row &row,const std::vector<Weight> &f) {
    std::array<I,3> value{};
    for (int j=0;j<6;j+=2) {
        const auto& x=f[row[j]];
        const auto& y=f[row[j+1]];
        value[0]=std::max(value[0], 5*a*x[1]+scale*y[0]);
        value[1]=std::max(value[1], b*(2*I(x[1])+3*I(x[2])+3*I(y[0])+2*I(y[1])));
        value[2]=std::max(value[2], scale*x[2]+5*a*y[1]);
    }
    return value;
}

} // namespace

int main(int argc, char** argv) {
    require(argc==1 || argc==2);
    const auto g=graph();
    std::vector<Weight> f(g.size(), {10000000,10000000,10000000}), other(g.size());
    f[0]={};
    std::cout<<"active vertices "<<g.size()-1<<'\n';
    // Scaling is just proof search. Only the inequalities in the final
    // verification pass matter. Fail on overflow or failure to converge.
    constexpr I divisor=6465000;
    for(int iteration=0; iteration<512; ++iteration) {
        bool valid=true;
        for(std::size_t j=1;j<g.size();++j) {
            const auto v=bellmanUpper(g[j],f);
            for(int i=0;i<3;++i) {
                valid &= v[i] <= lambda*f[j][i];
                const I w=std::max(I(1),(v[i]+divisor-1)/divisor);
                require(w<=UINT32_MAX);
                other[j][i]=std::uint32_t(w);
            }
        }
        if(valid) {
            I minWeight=UINT32_MAX, maxWeight=0, minSlack=INT64_MAX;
            require(f[0]==Weight{});
            for(std::size_t j=1; j<g.size(); ++j) {
                const auto v=bellmanUpper(g[j],f);
                for(int i=0; i<3; ++i) {
                    const I w=f[j][i];
                    require(w>0 && v[i]<=lambda*w);
                    minWeight=std::min(minWeight,w);
                    maxWeight=std::max(maxWeight,w);
                    minSlack=std::min(minSlack,lambda*w-v[i]);
                }
            }
            std::cout<<"iteration "<<iteration<<" min "<<minWeight
                     <<" max "<<maxWeight<<" min scaled slack "<<minSlack
                     <<" verified inequalities "<<3*(g.size()-1)<<'\n';
            if(argc==2) {
                std::ofstream out(argv[1],std::ios::binary);
                for (const auto& entry : f)
                    for (auto v : entry)
                        for(int shift=0; shift<32; shift+=8)
                            out.put(static_cast<char>((v>>shift)&255));
                out.close();
                require(out.good());
            }
            return 0;
        }
        f.swap(other);
    }
    throw std::logic_error("no positive super-solution");
}
