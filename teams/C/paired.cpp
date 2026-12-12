// Second implementation of the long jump for 447. Compose two 12-step
// tables over the full 24-bit cell with an independent parity selection.
// See BLOCKS.md. Unsigned wrap is deliberate only in the final affine sum
// and the rejected-remainder test.
#ifdef NDEBUG
#error compile with assertions enabled
#endif
#include <cstring>
#include <random>
#define TEST_FOLD
#define WIDTH 12
#include "fold.cpp"

constexpr U cells=U(N)*N, guard=32*cells;
static U inverseScale(U s) {
    return s>2*guard ? U((Wide(cells)<<64)/s) : 0;
}

bool paired(U &a0,U &s0,U &i,U n) {
    U a=a0,s=s0,recip=inverseScale(s);
    while (n-i>=2*W) {
        U j=U((Wide(a)*recip)>>64);
        Wide v=Wide(a)*cells-Wide(j)*s;
        if (__builtin_expect(v-guard<s-2*guard && s>2*guard && j<cells,1)) {
            U b=j>>W, low=j&(N-1);
            U c=(b&1) ? N-1-low : low;
            // The last L resets S to odd. Count the trailing R letters.
            U parity=1^(__builtin_ctzll((b^(b>>1))|cells)&1);
            if (!b) parity=(s^W)&1;
            auto two=tbl[2*c+parity];
            auto one=tbl[2*b+(s&1)];
            U adj=(U(one.da)<<W)-(c+(c&1))*one.ds;
            U r=U(v)+((b&1) ? -adj : adj);
            a=((j&1) ? s-r : r)+two.da;
            s+=one.ds+two.ds;
            i+=2*W;
        } else {
            if (single(a,s)) {a0=a; s0=s; return true;}
            ++i;
            recip=inverseScale(s);
        }
    }
    for (;i<n;++i) if (single(a,s)) {a0=a; s0=s; return true;}
    a0=a; s0=s;
    return false;
}

#define TEST_SCALAR
namespace direct {
#include "search.cpp"
}

static void compare(U a, U s, U n, int target=-1) {
    assert(a<=s && (a&1));
    U i=0,j=0;
    direct::State t{a,s-a,0};
    bool left=paired(a,s,i,n);
    bool right=direct::run<447>(t,j,n);
    assert(left==right && i==j && a==t.a && s==t.a+t.b);
    if (target>=0) assert(left && i==U(target));
}

static void check() {
    constexpr U scale=U(1)<<20;
    for (U j=0;j<cells;++j) {
        U a=j*scale+scale/2+1;
        for (U p=0;p<2;++p) compare(a,cells*scale+p,2*W);
    }
    for (int i=0;i<=2*W;++i) {
        U a=10000001, s=2*((a+5)<<i)-8-i;
        compare(a,s,4*W+1,i);
    }
    std::mt19937_64 rng(891057);
    for (int i=0;i<100000;++i) {
        U s=(U(1)<<(rng()%55+1))+(rng()&1);
        compare((rng()%s)|1,s,10*W+1);
        U j=rng()%cells;
        for (U d : {31,32,33}) {
            compare((j*scale+d)|1,cells*scale,4*W);
            compare(((j+1)*scale-d)|1,cells*scale+1,4*W);
        }
    }
    std::printf("Paired cells %llu, both parities, %d forced gates, 700000 additional comparisons passed\n",
                (unsigned long long)cells,2*W+1);
}

int main(int argc,char **argv) {
    setup();
    if (argc==2 && std::strcmp(argv[1],"--test")==0) {
        check();
        return 0;
    }
    if (argc!=3 && argc!=6) return 2;
    auto parse=[&](int j){return strtoull(argv[j],nullptr,10);};
    U n=parse(1),stride=parse(2),i=argc==6?parse(3):0,a=1,s=1;
    if (n>100000000000000000ULL || i>=n || !stride || stride>n) return 2;
    if (argc==6) {
        a=parse(4);
        s=a+parse(5);
        if (s<a || !(a&1) || s>4*i+1) return 2;
    }
    auto start=clock();
    while (i<n) {
        bool hit=paired(a,s,i,std::min(i+stride,n));
        std::printf("%s 447 %llu %llu %llu 0 %.3f\n",hit?"GATE":"AT",
            (unsigned long long)i,(unsigned long long)a,(unsigned long long)(s-a),
            double(clock()-start)/CLOCKS_PER_SEC);
        std::fflush(stdout);
        if (hit) break;
    }
}
