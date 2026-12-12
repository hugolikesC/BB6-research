// Exact small signed-model tail bounds for ones.md.
// Reverse words are stopped when they first touch either axis.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using i64 = std::int64_t;
int off(i64 x, i64 y, int remaining=512) {
    if (x==0 || y==0) return 0;
    if (remaining==0) throw std::runtime_error("depth guard");
    int d=0;
    if (y%3==0) d=1+off(x+y/3,y/3,remaining-1);
    if (x%3==0) d=std::max(d,1+off(x/3,y+x/3-2,remaining-1));
    return d;
}

int digits(i64 r) {
    int j=0;
    do {++j; r/=3;} while(r);
    return j;
}

int f(int L) {return 3*L*L+9*L+4;}

int row(int H) {
    int l=digits(H),s=0,u=0,wh=0,wu=0;
    for (int h=3; h<=H+1; h+=3) {
        int d=1+off(-2*h/3,-2*h/3);
        if (d>s) {s=d;wh=h;}
    }
    for (int v=3; v<=14*(H+1)+27; v+=6) {
        int d=1+off(v/3,v/3-2);
        if (d>u) {u=d;wu=v;}
    }
    int E=2*(l+3);
    int L=std::max({l+4,s+3,E+u+3});
    int cut=f(L)+E;
    std::cout<<H<<'\t'<<l<<'\t'<<s<<'\t'<<wh<<'\t'<<u<<'\t'<<wu<<'\t'<<E<<'\t'<<L<<'\t'<<cut<<'\n';
    return cut;
}

int main() {
    std::cout<<"H\tl\tmax_s\th\tmax_later_s\tu\tE\tL\tcut\n";
    int h=12000000;
    while (true) {
        int next=row(h);
        if (next>=h) break;
        h=next;
    }
}
