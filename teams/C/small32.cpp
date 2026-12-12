// All mixed rational direction cycles of line 32 with 1 < q <= 3*4^8.
// A direction cycle alone does not certify a translated machine orbit.
#ifdef NDEBUG
#error compile with assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>

constexpr int limit = 3 * (1 << 16);

// A putative minimum p satisfies p = q mod 12 and 4p < q.
// Reject if a smaller numerator occurs or a necessary mod-3 test fails.
int period_at_minimum(int p, int q) {
    int x = p;
    for (int h=1; h<q; ++h) {
        x = 4*x < q ? 4*x : (4*x-q)/3;
        if (x == p) return h;
        if (x < p || x%3 != q%3) return 0;
    }
    return 0;
}

// On small denominators compare with every numerator, allowing the
// smallest one to be anywhere. Enforce integrality only where needed.
int unfiltered_period(int p, int q) {
    int x=p, least=p;
    for (int h=1; h<q; ++h) {
        if (4*x < q) x *= 4;
        else {
            if ((4*x-q)%3) return 0;
            x = (4*x-q)/3;
        }
        if (x == p) return least == p ? h : 0;
        least = std::min(least,x);
    }
    return 0;
}

int main() {
    int64_t candidates=0, cycles=0, reduced=0;
    int longest=0;
    for (int q=5; q<=limit; q+=2) {
        if (q%3==0) continue;
        if (q<=1000) {
            for (int p=1; p<q; ++p) {
                int h=(p%12==q%12 && 4*p<q) ? period_at_minimum(p,q) : 0;
                assert(h==unfiltered_period(p,q));
            }
        }
        for (int p=q%12; 4*p<q; p+=12) {
            ++candidates;
            int h=period_at_minimum(p,q);
            if (!h) continue;
            ++cycles;
            if (std::gcd(p,q)==1) ++reduced;
            if (h>longest) {
                longest=h;
                std::printf("new maximum %d at %d/%d\n",h,p,q);
            }
        }
    }
    std::printf("q <= %d, candidates %lld, cycles %lld, reduced %lld, maximum %d\n",
       limit,(long long)candidates,(long long)cycles,(long long)reduced,longest);
    assert(longest<=24);
}
