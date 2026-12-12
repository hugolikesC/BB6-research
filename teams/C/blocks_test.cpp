// Compile separately. Tests both fast programs against the direct C++ map.
// Positive controls force a genuine gate at every possible internal offset.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <algorithm>
#include <cassert>
#include <random>
#ifdef NDEBUG
#error compile tests with assertions enabled
#endif
#define TEST_SCALAR
#define TEST_FOLD
#define TEST_SKEW
namespace scalar {
#include "search.cpp"
}
namespace f {
#include "fold.cpp"
}
namespace g {
#include "skew.cpp"
}
using U=uint64_t;
int checked=0,positive=0;
void check447(U a,U b,U count,int forced=-1) {
 assert(a%2==1);
 scalar::State s{a,b,0};
 U i=0,j=0,t=a+b;
 bool hit=scalar::run<447>(s,i,count);
 bool got=f::run(a,t,j,count);
 assert(hit==got && i==j && a==s.a && t==a+s.b);
 if(forced>=0) {assert(hit && i==U(forced)); ++positive;}
 ++checked;
}
void check32(U m,U b,U k,U count,int forced=-1) {
 assert(k<2);
 scalar::State s{m,b,k};
 U i=0,j=0,x=2*b+k,p=2*(m+b+2*k);
 assert(p);
 bool hit=scalar::run<32>(s,i,count);
 bool got=g::run(x,p,j,count);
 auto t=g::decode(x,p);
 assert(hit==got && i==j && t.m==s.a && t.b==s.b && t.k==s.k);
 if(forced>=0) {assert(hit && i==U(forced)); ++positive;}
 ++checked;
}
int main() {
 f::setup();g::setup();
 for(U t=0;t<=f::W;++t) {
   U a=100000001,s=2*((a+5)<<t)-8-t;
   check447(a,s-a,2*f::W+2,int(t));
 }
 for(U t=0;t<=g::W;++t) {
   U b=100000001,z=b;
   for(U i=0;i<t;i++) z=4*z+2;
   check32(4*z+1-3*t-b,b,0,2*g::W+2,int(t+1));
 }
 for(U a=0;a<100;a++) for(U b=0;b<100;b++){
   check447(2*a+1,b,100);
   if(a+b) check32(a,b,0,100);
   check32(a,b,1,100);
 }
 // Every 447 lookup and distances around both sides of the guard.
 for(U j=0;j<f::N;j++) for(U p=0;p<=1;p++){
   U s=(U(1)<<43)+p;
   for(int d : {0,1,31,32,33,35,100,1025})
    for(U a : {j*(s/f::N)+d, (j+1)*(s/f::N)-d, (2*j+1)*(s/f::N/2)})
      if((a|1)<=s) check447(a|1,s-(a|1),2*f::W);
 }
 // All 32 residue records, including neighborhoods of word boundaries.
 for(U j=0;j<g::N;){
   auto v=g::intervals[j];
   assert(v.j==j && v.w>0);
   U p=U(1)<<44;
   auto trial=[&](U x){
     if(x+4<=p){
      auto s=g::decode(x,p);
      check32(s.m,s.b,s.k,2*g::W);
     }
   };
   for(U d=0;d<v.w;d++){
     assert(g::intervals[j+d].j==j && g::intervals[j+d].w==v.w);
     trial(j*(p/g::N)+d+500);
   }
   for(int d : {0,1,98,99,100,101,102,125,257})
      {trial(j*(p/g::N)+d); trial((j+v.w)*(p/g::N)-d);}
   j+=v.w;
 }
 std::mt19937_64 rng(8372);
#ifdef QUICK
 for(unsigned w=1;w<=2187;w*=3) {
    auto hint=g::proposal({0,uint16_t(w)});
    for(U u : {U(0),U(1),U(w-1),U(w),U(w+1),(U(1)<<63)-1})
       assert(hint.quotient(u)==u/w);
    for(int i=0;i<100000;++i) {
       U u=rng()>>1;
       assert(hint.quotient(u)==u/w);
    }
 }
 puts("800048 reciprocal quotient comparisons passed");
 rng.seed(8372);
#endif
 for(int test=0;test<100000;++test){
   U u=U(1)<<(rng()%44+1);
   U a=(rng()%u)|1,b=rng()%u,k=rng()&1;
   check447(a,b,123);
   check32(a-1,b+1,k,123);
 }
 printf("%d comparisons passed, including %d forced internal gates (widths %d and %d)\n",checked,positive,f::W,g::W);
}
