// Fast first pass. No timing information is used in the state updates.
// All counters are bounded by the initial tape length + 5 per iteration.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
using U=uint64_t;
struct State { U a,b,k; };
template<int M> bool run(State& s, U& i, U n) {
  auto [a,b,k]=s;
  for(;i<n;++i){
    if constexpr(M==447){
      U p=b&1, x=2*b+3+2*p, y=a-b+1-3*p, u=2*a+5, v=b-a-4;
      if(__builtin_expect(b-a<=3,0)){
        if(b-a==2) { s={a,b,0}; return true; }
        a=u-(b==a?6:b==a+3?2:0); b=0;
      } else {
        bool low=b<a;
        a=low?x:u;
        b=low?y:v;
      }
    }else{
      U q=a/3, r=a-3*q, d=b-q;
      if(__builtin_expect(a<3 && b>0,0)){
        if(a==2 && !k){
          if(b>1){ s={a,b,k}; return true; }
          a=0; k=1; b=0; continue;
        }
        if(a==1 && !k){ a=0; b+=2; continue; }
        if(a==2 && k==1){ a=0; continue; }
      }
      U x=4*q+2*k+2+2*(r==1)+(d==1);
      U y=d==1?2:d-2;
      U u=a-3*b+1,v=4*b+2*k+2;
      a=b<=q?u:x;
      k=b>q+1;
      b=b<=q?v:y;
    }
  }
  s={a,b,k}; return false;
}
#ifndef TEST_SCALAR
int main(int argc,char**argv){
 if(argc!=4 && argc!=8) return 2;
 int m=atoi(argv[1]); if(m!=32 && m!=447) return 2;
 auto parse=[&](int j){return strtoull(argv[j],nullptr,10);};
 U i=0, n=parse(2), stride=parse(3);
 State s=m==447?State{1,0,0}:State{0,2,0};
 if(argc==8){ i=parse(4); s={parse(5),parse(6),parse(7)}; }
 if(i>=n || n>100000000000000000ULL || !stride || stride>n || s.a>6*i+2 || s.b>6*i+2 || s.k>1) return 2;
 auto t=clock();
 while(i<n){
   U bound=n-i>stride?i+stride:n;
   bool h=m==447?run<447>(s,i,bound):run<32>(s,i,bound);
   printf("%s %d %llu %llu %llu %llu %.3f\n",h?"GATE":"AT",m,(unsigned long long)i,(unsigned long long)s.a,(unsigned long long)s.b,(unsigned long long)s.k,double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
   if(h) break;
 }
}
#endif
