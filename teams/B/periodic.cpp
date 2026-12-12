// Exhaustive low-period trit sieve. Depth p works on 2^p inverse words.
// No large table. No empirical cutoff for the rational tail search.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
using Point = std::pair<I, I>;

// At p<=23, 3^p < 10^11. During a continued inverse outside the exceptional
// axes the actual sizes are far below int64 limits. Explicit guards fail closed.
static constexpr I cap = 1000000000000000LL;
static I checked(Wide v) {
    if (v < -cap || v > cap) throw std::overflow_error("sieve state");
    return static_cast<I>(v);
}

struct Sieve {
    int length, delta;
    I D;
    std::set<I> allowed;
    std::set<I> via_cycle;
    std::vector<Point> chain;
    std::uint64_t stems = 0;
    int max_finite = 0;
    std::uint64_t calls = 0;

    Sieve(int p, int d, I den) : length(p), delta(d), D(den) { chain.reserve(256); }

    // A cycle or axis encountered before the end of the p-letter stem also
    // has at least one p-letter continuation staying there. Checking the tail
    // for every stem therefore suffices.
    void tail(I x, I y, I r) {
        ++calls;
        if (2*x == -D || y == 0) {
            allowed.insert(r);
            return;
        }
        if (std::find(chain.begin(), chain.end(), Point{x,y}) != chain.end()) {
            allowed.insert(r);
            via_cycle.insert(r);
            return;
        }
        if (chain.size() >= 4096) throw std::runtime_error("recursion guard");
        chain.emplace_back(x,y);
        bool a = (y%3 == 0), b = ((x-D)%3 == 0);
        if (a) tail(checked(x+y/3), y/3, r);
        if (b) tail((x-D)/3, checked(y+(x-D)/3), r);
        if (!a && !b)
            max_finite = std::max(max_finite, length+int(chain.size())-1);
        chain.pop_back();
    }

    // After the current j backwards letters, t=r+mod*z gives
    // coordinates (x+u*z,y+v*z); u and v are both 1 mod 3.
    void stems_at(int j, I mod, I r, I x, I y, I u, I v) {
        if (j == length) {
            ++stems;
            tail(checked(Wide(D)*x-Wide(u)*r), checked(Wide(D)*y-Wide(v)*r), r);
            return;
        }
        if (x<0 || y<0 || x>cap || y>cap || u<=0 || v<=0 || u>cap || v>cap
                || u%3!=1 || v%3!=1 || r<0 || r>=mod)
            throw std::logic_error("stem invariant");
        const I a = (3-y%3)%3;
        const I n = (y+a*v)/3;
        stems_at(j+1, 3*mod, r+mod*a, x+a*u+n, n, 3*u+v, v);
        const I b = (4-x%3)%3;
        const I m = (x+b*u-1)/3;
        stems_at(j+1, 3*mod, r+mod*b, m, y+b*v+m, u, u+3*v);
    }
    void run() {
        stems_at(0,1,0,0,delta,1,1);
        if (stems != (std::uint64_t(1)<<length)) throw std::logic_error("leaf count");
        // A discarded r with no stem has depth at most p-1.
        const int cutoff = std::max(max_finite, length-1)+1;
        std::cout << length << '\t' << delta << '\t' << stems << '\t' << calls
                  << '\t' << cutoff << '\t' << allowed.size() << '\t' << via_cycle.size() << '\t';
        bool first=true;
        for (I a : allowed) {
            if (!first) std::cout << ',';
            first=false;
            std::cout << a;
        }
        std::cout << std::endl;
    }
};

int main(int argc, char **argv) {
    const int top = argc > 1 ? std::atoi(argv[1]) : 12;
    if (top<1 || top>23) return 2;
    std::cout << "period\tdelta\tstems\ttail_calls\tcutoff\tcount\tcycle_count\tallowed_r\n";
    I power = 1;
    for (int p=1;p<=top;++p) {
        power *= 3;
        for (int d : {0,1}) Sieve(p,d,power-1).run();
    }
}
