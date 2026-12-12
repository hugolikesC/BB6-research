// Count late-gate residue classes, without storing the inverse tree.
// Run from teams/C. Fixed memory limits of 2^24 leaves and depth 24 or 12.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using I=int64_t;
using U=uint64_t;
struct Profile {
    U count=0, mass=0, nodes=0;
    std::vector<U> seen;
};
static std::array<Profile,25> data;
int depth;
void mark(int d,U n,int weight){
   auto &p=data[d];
   ++p.nodes;
   p.mass+=weight;
   auto &cell=p.seen.at(n/64);
   U mask=U(1)<<(n%64);
   if(!(cell&mask)) {++p.count;cell|=mask;}
}
// A,B are slopes in the free digit parameter. Node coordinates may be
// negative. All integer divisions below are exact, including for negatives.
void tree447(int d,U n,I a,I A,I b,I B){
    assert((U(a)&3)==3 && (U(A)&7)==4 && !(U(B)&3));
    mark(d,n,2-(U(b)&1));
    if(d==depth) return;
    for(int e=0;e<2;e++){
      I x=a+e*A,y=b+e*B;
      U j=n+(U(e)<<d);
      if((U(x)&7)==3){
          I u=(x-5)/2;
          tree447(d+1,j,u,A,y+u+4,2*B+A);
      }
      if(!(U(y)&1)){
          I v=(x-3)/2;
          if(!((v+y)&3))
            tree447(d+1,j,v+y-1,A+2*B,v,A);
          else
            tree447(d+1,j,v+y+1,A+2*B,v-1,A);
      }
    }
}
void tree32(int d,U n,I m,I M,int k,I b,I B){
    assert(!((k?m:b)&1) && ((k?M:B)&3)==2 && !(M&1) && !(B&1));
    mark(d,n,k?3:1);
    if(d==depth) return;
    for(int e=0;e<4;e++){
      I x=m+e*M,y=b+e*B;
      U idx=n+(U(e)<<(2*d));
      if(k==0) {
        int j=U(y/2-1)&1;
        I v=(y-2-2*j)/4,u=x-1+3*v;
        if(!((j?u:v)&1))
            tree32(d+1,idx,u,4*M+3*B,j,v,B);
      }else{
        for(int r=0;r<3;r++) {
          I z=x-2-2*(r==1);
          int j=U(z/2)&1;
          I q=(z-2*j)/4,u=3*q+r,v=y+q+2;
          if(!((j?u:v)&1))
            tree32(d+1,idx,u,3*M,j,v,4*B+M);
        }
      }
    }
}
int main(int argc,char **argv) {
 int line=argc>1?atoi(argv[1]):0;
 depth=argc>2?atoi(argv[2]):0;
 int bits=line==447?1:2;
 if((line!=447 && line!=32) || depth<1 || depth>24/bits) return 2;
 for(int d=0;d<=depth;++d) data[d].seen.assign(((1u<<(d*bits))+63)/64,0);
 if(line==447) tree447(0,0,3,4,5,4);
 else tree32(0,0,2,0,0,0,2);
 puts("line depth modulus surviving_classes histories weighted_count");
 for(int d=0;d<=depth;++d){
    auto &p=data[d]; U m=U(1)<<(d*bits);
    assert(p.mass==m);
    printf("%d %d %llu %llu %llu %llu\n", line,d,
      (unsigned long long)m,(unsigned long long)p.count,
      (unsigned long long)p.nodes,(unsigned long long)p.mass);
 }
}
