// Exact test of translated families for line 32. Each primitive mixed
// R,L necklace is tested once. No random sampling. See RAYS32.md.
#ifdef NDEBUG
#error compile with assertions enabled
#endif
#include <array>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <cassert>
using I=int64_t;
struct Phase { I p,lo,hi; bool right; };
struct System {
  std::array<Phase,25> a{};
  int h;
  I q;
  System(int len,I word):h(len){
    I j=0,w=1;
    for(int i=0;i<h;i++){
      j*=4;
      if((word>>i)&1){j+=w;w*=3;}
    }
    I d=(I(1)<<(2*h))-w, g=std::gcd(j,d);
    q=d/g;
    a[0].p=j/g;
    for(int i=0;i<h;i++){
      I p=a[i].p;
      assert(p>0 && p<q && p%3==q%3 && (4*p<q)==!(word>>i&1));
      a[i].right=4*p<q;
      a[i+1].p=a[i].right?4*p:(4*p-q)/3;
    }
    assert(a[h].p==a[0].p && a[0].p%4==0);
    a[h].lo=-27*q; a[h].hi=27*q;
    for(int i=h-1;i>=0;i--){
       Phase v=a[i+1];
       I lo,hi;
       if(a[i].right){
         lo=v.lo-4*q+6*v.p; hi=v.hi-4*q+6*v.p;
       }else{
         // 4E = 3E' + (9-2r)q + 6p' Delta(r).
         lo=3*v.lo+5*q; hi=3*v.hi+std::max(9*q+12*v.p,7*q+18*v.p);
       }
       // Round outwards; surplus candidates are harmless.
       a[i].lo=std::max(-27*q,lo/4-1);
       a[i].hi=std::min(27*q,hi/4+1);
    }
  }
  bool advance(I &e) const {
    for(int i=0;i<h;i++){
      if(e<a[i].lo || e>a[i].hi) return false;
      I pp=a[i+1].p;
      if(a[i].right) e=4*e+4*q-6*pp;
      else{
        I r=((e%3)*(q%3)+3)%3;
        e=(4*e+2*q*r)/3-3*q-2*pp*(2+2*(r==1)-r);
      }
    }
    return true;
  }
  bool survives(I e) const {
    I anchor=e,span=1,count=0;
    while(advance(e)){
      ++count;
      if(e==anchor) {
        printf("cycle h=%d p=%lld q=%lld E=%lld periods=%lld\n",h,
          (long long)a[0].p,(long long)q,(long long)e,(long long)count);
        return true;
      }
      if(count==span){anchor=e;span*=2;count=0;}
    }
    return false;
  }
  bool test(I &trials) const {
    for(int u=0;u<3*h && u<q;++u){
      I shift=2*a[0].p*u;
      for(I t=((a[0].lo+shift)/(4*q)-1)*4;t*q-shift<=a[0].hi;t+=4){
        I e=t*q-shift;
        if(e<a[0].lo) continue;
        ++trials;
        if(survives(e)) return true;
      }
    }
    return false;
  }
};
int main(int argc,char **argv){
 int top=argc>1?atoi(argv[1]):16;
 if(top>24 || top<2)return 2;
 puts("period necklaces offset_trials cycles_found");
 for(int n=2;n<=top;n++){
    I checked=0,trials=0,hits=0;
    for(int word=1;word<(1<<(n-1));word+=2){
      bool primitive=true;
      for(int i=1;i<n;i++){
        int rotated=((word>>i)|(I(word)<<(n-i)))&((1<<n)-1);
        if(rotated<=word){primitive=false;break;}
      }
      if(!primitive) continue;
      ++checked;
      System s(n,word);
      bool hit=s.test(trials);
      hits+=hit;
      if(n<=5) {
        bool naive=false;
        for(I e=-27*s.q;e<=27*s.q && !naive;e++) naive=s.survives(e);
        assert(naive==hit);
      }
    }
    printf("%d %lld %lld %lld\n",n,(long long)checked,(long long)trials,(long long)hits);fflush(stdout);
 }
}
