// Seek D(t,t+d) >= 4 log_3(t) on all integer terminals in a range.
// Depth D ignores guards and is an upper bound on any genuine suffix length.
// Only exact integer comparisons. One row per ternary digit length and diagonal.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <map>
using I=std::uint64_t;


static I pow3[33];
struct Record {
    I stems=0, maximum=0, witness=0;
    std::map<I,int> near;
};
struct Scan {
    int p;
    Record rows[32];
    // x >= 0, y > 0. Both integer inverses strictly decrease x+y.
    static int depth(I x, I y, int limit=1024) {
        if (!limit || !y) throw std::runtime_error("depth guard");
        int m=0;
        if (y%3==0) m=1+depth(x+y/3,y/3,limit-1);
        if (x%3==1) m=std::max(m,1+depth((x-1)/3,y+(x-1)/3,limit-1));
        return m;
    }
    // Test all terminals whose least p trits match the inverse word.
    void visit(int j, I t, I x, I y, I a, I b) {
        if (j>0 && t>=pow3[j-1] && t>=2) {
            Record& R=rows[j];
            ++R.stems;
            // h >= 4(j-1) requires h >= j except for j=1, where t=2.
            int h=j+depth(x,y);
            if (I(h)>R.maximum || (I(h)==R.maximum && t<R.witness)) {
                R.maximum=I(h); R.witness=t;
            }
            if (h>=4*(j-1))
                R.near[t] = std::max(R.near[t], h);
        }
        if (j==p) return;
        I c=(3-y%3)%3, n=(y+b*c)/3;
        visit(j+1,t+pow3[j]*c,x+a*c+n,n,3*a+b,b);
        c=(4-x%3)%3;
        I m=(x+a*c-1)/3;
        visit(j+1,t+pow3[j]*c,m,y+b*c+m,a,a+3*b);
    }
    void run(int d) {
        visit(0,0,0,d,1,1);
        for (int j=1;j<=p;++j) {
            const Record& R=rows[j];
            std::cout<<j<<'\t'<<d<<'\t'<<R.stems<<'\t'<<R.maximum<<'\t'<<R.witness
                     <<'\t';
            bool first=true;
            for (const auto& pair : R.near) {
                if (!first) std::cout<<',';
                first=false;
                std::cout<<pair.first<<':'<<pair.second;
            }
            if (first) std::cout<<'-';
            std::cout<<'\n';
        }
        std::cout<<std::flush;
    }
};

int main(int argc,char **argv) {
    int p=argc>1 ? std::atoi(argv[1]) : 15;
    if (p<1 || p>30) return 2;
    pow3[0]=1;
    for(int i=1;i<=32;i++) pow3[i]=pow3[i-1]*3;
    std::cout<<"trits\tdelta\tstems\tmax_at_least_j\tfirst_witness\tnear_t_depth\n";
    for(int d : {0,1}) Scan{p,{}}.run(d);
}
