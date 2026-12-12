// Exact weighted tree normal form for the time-bounded classification.
// Under --emit unresolved prefix nodes are written on stderr.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <string>
using namespace std;
using U=uint64_t;
struct Act{int w,s,q;}; // q=-1 means not assigned
struct Node{U tape;int pos,q;};
struct Totals{ U leaves=0,collapsed=0,raw=0; };
int n,N,limit;bool emit=false,ignoreClosed=false;
Act tab[12];
Node hist[32];
enum Kind{halted,translated,escape,closed,unknown,kinds};
string kind[]={"halt","cycle_or_translate","fresh_ray","closed_table","frontier"};
Totals counts[kinds][32][13];U cp[13],rp[13];
U totalsU,totalsV;
string show(int haltslot=-1){
 string s;
 for(int i=0;i<N;++i){
  if(i && i%2==0)s+='_';
  auto a=tab[i];
  if(i==haltslot)s+="1RZ";
  else if(a.q<0)s+="---";
  else {s+=char('0'+a.w);s+=a.s>0?'R':'L';s+=char('A'+a.q);}
 }
 return s;
}
int record=-1;string witness;int best=-1;string winner;
void finish(int what,int t,int u,U mult,int k=-1,int score=-1){
 auto& c=counts[what][t][u];++c.leaves;
 U a=mult*cp[N-u],b=mult*rp[N-u]*(what==halted?4:1);
 c.collapsed+=a;c.raw+=b;totalsU+=a;totalsV+=b;
 if(what==halted){
   if(t>record){record=t;witness=show(k);}
   if(score>best){best=score;winner=show(k);}
 }
 if(emit&&what==unknown)cerr<<show()<<" "<<t<<" "<<u<<" "<<mult<<"\n";
}
void enumerate(Node x,int t,int u,int k,U mult){
 // Every table extending this primary representative has reached the same history.
 if(u==N && !ignoreClosed){finish(closed,t,u,mult);return;}
 int lo=x.pos,hi=x.pos;
 for(int j=t-1;j>=0;--j){
  auto y=hist[j];lo=min(lo,y.pos);hi=max(hi,y.pos);
  if(y.q!=x.q)continue;
  // Compare the whole tape translated. Bits outside [0,63] are zero.
  if((x.tape>>x.pos)==(y.tape>>y.pos) &&
     (x.tape<<(63-x.pos))==(y.tape<<(63-y.pos))){
    finish(translated,t,u,mult);return;
  }
  // Same state at both endpoints. Segment never visits the other half.
  if((x.pos>y.pos && lo==y.pos && !(x.tape>>x.pos) && !(y.tape>>y.pos))||
     (x.pos<y.pos && hi==y.pos && !(x.tape<<(63-x.pos)) && !(y.tape<<(63-y.pos)))){
    finish(escape,t,u,mult);return;
  }
 }
 if(t==limit){finish(unknown,t,u,mult);return;}
 hist[t]=x;
 U m=U(1)<<x.pos;int h=x.tape&m?1:0,slot=2*x.q+h;
 Act &a=tab[slot];
 auto next=[&](int du,int nk,U factor){
   Node y{a.w?x.tape|m:x.tape&~m, x.pos+a.s,a.q};
   enumerate(y,t+1,u+du,nk,mult*factor);
 };
 if(a.q>=0){next(0,k,1);return;}
 // The halt collapses to 1RZ for the maximal score. 4 literal choices for raw counts.
 finish(halted,t+1,u+1,mult,slot,__builtin_popcountll(x.tape|m));
 for(int w=0;w<2;w++)for(int s=t?-1:1;s<=1;s+=2)for(int q=0;q<min(k+1,n);q++){
   a={w,s,q};
   next(1,k+(q==k),(q==k?n-k:1)*(t==0?2:1));
 }
 a={0,0,-1};
}
int main(int argc,char**argv){
 if(argc<3||argc>4)return 2;
 n=stoi(argv[1]);limit=stoi(argv[2]);emit=argc==4 && string(argv[3])=="--emit";
 ignoreClosed=argc==4 && string(argv[3])=="--complete";
 if(n<1||n>6||limit<1||limit>31)return 2;
 N=2*n;rp[0]=cp[0]=1;
 for(int i=1;i<=N;++i){cp[i]=cp[i-1]*(4*n+1);rp[i]=rp[i-1]*(4*n+4);}
 for(auto& a:tab)a={0,0,-1};
 enumerate({0,32,0},0,0,1,1);
 assert(totalsU==cp[N] && totalsV==rp[N]);
 cout<<"# states "<<n<<" limit "<<limit<<" collapsed "<<totalsU<<" literal "<<totalsV<<"\n";
 cout<<"# maxTimeSeen "<<record<<" "<<witness<<" maxScoreSeen "<<best<<" "<<winner<<"\n";
 cout<<"class,t,queried,leaves,collapsed,literal\n";
 for(int z=0;z<kinds;++z)for(int t=0;t<=limit;++t)for(int u=0;u<=N;++u){
   auto a=counts[z][t][u];if(a.leaves)cout<<kind[z]<<","<<t<<","<<u<<","<<a.leaves<<","<<a.collapsed<<","<<a.raw<<"\n";
 }
}
