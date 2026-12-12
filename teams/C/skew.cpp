// Exact multi-return acceleration for line 32. See RESULT.md for proof.
// Use X=2*b+k and P=2*(m+b+2*k), so k=X%2. Generic branches are
// X -> 4*X+4 and X -> (4*X-P+2*r)/3-3, r=m%3. No floating point.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <algorithm>
#include <cassert>
using U=uint64_t;
using Wide=__uint128_t;
#ifndef BATCH
#define BATCH 6
#endif
constexpr int W=BATCH,N=1<<(2*W);
static_assert(W>=1 && W<=7);
constexpr U margin=100*N;
struct Interval { uint16_t j,w; };
struct Offset { int32_t x,p; };
alignas(64) static std::array<Interval,N> intervals;
alignas(64) static std::array<Offset,N> offsets;

static void build(int j,int w,int depth,int path){
  if(depth<W) {
    build(4*j,w,depth+1,path);
    build(4*j+w,3*w,depth+1,path|(1<<depth));
    return;
  }
  // Set P=0 and vary X through a full residue system, algebraically
  // forcing the path for each sample. Temporary coordinates can be negative.
  for(int a=0;a<w;++a) {
    intervals[j+a]={uint16_t(j),uint16_t(w)};
    int64_t x=a,p=0;
    for(int t=0;t<W;++t){
      if(path>>t&1) {
        int r=int(((p/2-2*x)%3+3)%3);
        x=(4*x-p+2*r)/3-3;
        p+=2*(2+2*(r==1)-r);
      }else{
        x=4*x+4;
        p+=6;
      }
    }
    assert(j+w<=N && x-N*a/w>=INT32_MIN && x-N*a/w<=INT32_MAX);
    offsets[j+(N*a%w)]={int32_t(x-N*a/w),int32_t(p)};
  }
}
#ifdef QUICK
// The proposal array covers groups of four grid points. It is never used
// without the ordinary exact interval guard. Proof of quotient in BLOCKS.md.
struct Proposal {
  U multiplier;
  Interval interval;
  unsigned shift;
  U quotient(U u) const { return U((Wide(u+1)*multiplier)>>64)>>shift; }
};
alignas(64) static std::array<Proposal,N/4> plan;
static Proposal proposal(Interval v) {
  unsigned shift=0;
  while ((1u<<(shift+1))<=v.w) ++shift;
  U multiplier=U(((Wide(1)<<(64+shift))-1)/v.w);
  return {multiplier,v,shift};
}
#endif
void setup(){
  build(0,1,0,0);
#ifdef QUICK
  for (int i=0;i<N/4;++i) plan[i]=proposal(intervals[4*i+2]);
#endif
}
struct State {U m,b,k;};
State decode(U x,U p){ U k=x&1; return {p/2-x/2-2*k,x/2,k}; }

bool single(U &x,U &p){
  auto [m,b,k]=decode(x,p);
  const U t=std::min(b,m/3);
  m-=3*t; b-=t; k+=2*t;
  if(!b) {m++; b=2*k+2; k=0;}
  else if(m==1 && !k) {m=0; b+=2;}
  else if(m==2 && !k) {
    if(b>1) return true;
    m=b=0; k=1;
  }
  else if(m==2 && k==1) {m=0;}
  else{
    m=2*k+(m==1?4:2);
    if(b==1) {m++; b=2; k=0;}
    else {k=1; b-=2;}
  }
  x=2*b+k; p=2*(m+b+2*k); return false;
}
bool run(U &x0,U &p0,U &i,U n){
  U x=x0,p=p0,recip=~U(0)/p;
  while(n-i>=W){
    U z=x*N;
    U guess=U(Wide(z)*recip>>64);
#ifdef QUICK
    Proposal hint=plan[(guess&(N-1))>>2];
    Interval v=hint.interval;
#else
    Interval v=intervals[guess&(N-1)];
#endif
    U u=z-v.j*p, span=v.w*p;
    if(__builtin_expect(u-margin<span-2*margin && span>2*margin,1)){
#ifdef QUICK
      U q=hint.quotient(u);
#else
      U q=u/v.w;
#endif
      auto delta=offsets[v.j+(u-q*v.w)];
      x=q+delta.x;
      p+=delta.p;
      i+=W;
    }else{
      if(single(x,p)){x0=x; p0=p; return true;}
      recip=~U(0)/p; ++i;
    }
  }
  for(;i<n;++i) if(single(x,p)){x0=x; p0=p; return true;}
  x0=x; p0=p; return false;
}
#ifndef TEST_SKEW
int main(int argc,char**argv){
 if(argc!=3 && argc!=7) return 2;
 auto parse=[&](int j){return strtoull(argv[j],nullptr,10);};
 U i=0,n=parse(1),stride=parse(2),x=4,p=4;
 if(argc==7){
    i=parse(3);
    U m=parse(4),b=parse(5),k=parse(6);
    if(i>=n || m>5*i+2 || b>5*i+2 || k>1) return 2;
    x=2*b+k; p=2*(m+b+2*k);
    if(!p || p>10*i+4) return 2;
 }
 if(n>=(U(1)<<59)/N || i>=n || !stride || stride>n) return 2;
 setup(); auto t=clock();
 while(i<n){
   bool h=run(x,p,i,std::min(i+stride,n));
   auto s=decode(x,p);
   printf("%s 32 %llu %llu %llu %llu %.3f\n",h?"GATE":"AT",(unsigned long long)i,(unsigned long long)s.m,(unsigned long long)s.b,(unsigned long long)s.k,double(clock()-t)/CLOCKS_PER_SEC);fflush(stdout);
   if(h) break;
 }
}
#endif
