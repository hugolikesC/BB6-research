// Exact fast search for 447. The estimate for j is never trusted.
// Build only for WIDTH=1..16. Tape parameters are unsigned.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <cassert>
#include <algorithm>
using U=uint64_t;
using Wide=__uint128_t;
#ifndef WIDTH
#define WIDTH 11
#endif
constexpr int W=WIDTH,N=1<<W;
constexpr U margin=32*N;
static_assert(0<W && W<=16);
struct Entry { int32_t da,ds; };
alignas(64) static std::array<Entry,2*N> tbl;
void setup(){
 for(int j=0;j<N;j++) for(int p=0;p<2;p++){
    int v=2*j+1,x=0,y=0;
    for(int i=0;i<W;i++){
      if(v<N){v*=2; x=2*x+5; y+=1;}
      else {v=4*N-2*v; int bpar=(p+y+1)%2; x=2*(y-x)+3+2*bpar; y+=4-bpar;}
    }
    tbl[2*j+p]={x,y};
 }
}
bool single(U &a,U &s){
 U b=s-a;
 if(a>b){ U p=b&1; a=2*b+3+2*p; s+=4-p; }
 else{
  switch(b-a){
    case 2: return true;
    case 0: a=2*a-1; s=a; break;
    case 1: a=2*a+5; s=a; break;
    case 3: a=2*a+3; s=a; break;
    default: a=2*a+5; s+=1;
  }
 }
 return false;
}
bool run(U &a0,U &s0,U &i,U n) {
 U a=a0,s=s0,recip=~U(0)/s;
 while(n-i>=W) {
    U z=a<<W;
    U j=U((Wide(z)*recip)>>64);
    U r=z-j*s;
    if(__builtin_expect(r-margin<s-2*margin && s>2*margin && j<N,1)){
      auto rec=tbl[j*2+(s&1)];
      a=((j&1)?s-r:r)+rec.da;
      s+=rec.ds;
      i+=W;
    }else{
      if(single(a,s)){a0=a; s0=s; return true;}
      recip=~U(0)/s; ++i;
    }
 }
 for(;i<n;++i) if(single(a,s)){a0=a; s0=s; return true;}
 a0=a; s0=s; return false;
}
#ifndef TEST_FOLD
int main(int argc,char **argv) {
 if(argc!=3 && argc!=6) return 2;
 auto parse=[&](int j){return strtoull(argv[j],nullptr,10);};
 U n=parse(1),stride=parse(2),i=0,a=1,s=1;
 if(argc==6){i=parse(3); a=parse(4); U b=parse(5); s=a+b;
  if(s<a || !(a&1) || s>4*i+1) return 2;
 }
 if(n>=(U(1)<<(61-W)) || i>=n || !stride || stride>n) return 2;
 setup(); auto t=clock();
 while(i<n){
   bool h=run(a,s,i,std::min(i+stride,n));
   printf("%s 447 %llu %llu %llu 0 %.3f\n",h?"GATE":"AT",(unsigned long long)i,(unsigned long long)a,(unsigned long long)(s-a),double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
   if(h) break;
 }
}
#endif
