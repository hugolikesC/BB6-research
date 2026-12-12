// Ordinary step interpreter and deterministic finite fingerprints. No acceleration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Rule {int write,dir,q;};
struct Machine {
  Rule t[6][2];
  int states;
  Machine(const string& code){
    states=(code.size()+1)/7;
    if (states<1 || states>6 || code.size()!=size_t(7*states-1)) throw invalid_argument(code);
    for (int s=0;s<states;s++){
      if(s>0 && code[7*s-1]!='_') throw invalid_argument(code);
      for(int b=0;b<2;++b){
        string item=code.substr(7*s+3*b,3);
        if (item=="---") item="1RZ"; // convention for a queried stop
        if((item[0]!='0'&&item[0]!='1')||(item[1]!='L'&&item[1]!='R')||
          (item[2]!='Z'&&(item[2]<'A'||item[2]>='A'+states)))throw invalid_argument(code);
        t[s][b]={item[0]-'0',item[1]=='R'?1:-1,item[2]=='Z'?6:item[2]-'A'};
      }
    }
  }
};
struct Tape {
  vector<unsigned char> l,r;
  int pos=0,lo=0,hi=0,q=0,ones=0;
  uint64_t n=0;
  unsigned char at(int p) const{return p>=0?r[p]:l[-1-p];}
  void init(){r.push_back(0);}
  void step(const Machine& m) {
    auto& bit=pos>=0?r[pos]:l[-1-pos];const auto& a=m.t[q][bit];
    ones+=a.write-bit;bit=a.write;q=a.q;pos+=a.dir;++n;
    if(pos>hi) {hi=pos;r.push_back(0);} else if(pos<lo) {lo=pos;l.push_back(0);}
  }
  string bits(int x,int y) const {
    string s;for(int p=max(x,lo);p<=min(y,hi);p++)s+=char('0'+at(p));return s;
  }
  string sample()const{
    if(hi-lo<192)return bits(lo,hi);
    return bits(lo,lo+47)+".."+bits(pos-48,pos+47)+".."+bits(hi-47,hi);
  }
};
int main(int argc,char**argv){
 if(argc<2 || argc>4)throw invalid_argument("run limit [edge|trace|check|full] [stride]");
 uint64_t limit=stoull(argv[1]);if(limit>1000000000) throw invalid_argument("cap <= 1e9");
 string mode=argc>=3?argv[2]:"check";
 int stride=argc>=4?stoi(argv[3]):1; if(stride<1)throw invalid_argument("positive stride");
 string code;
 while(cin>>code) {
  Machine m(code);Tape x;x.init();
  int prev=0,switches=0;uint64_t lastL=0,lastR=0;int visited=0;
  auto show=[&](){cout<<x.n<<" "<<x.lo<<" "<<x.hi<<" "<<x.pos<<" "<<char(x.q==6?'Z':'A'+x.q)<<" "<<x.ones<<" "<<x.sample()<<"\n";};
  while(x.n<limit && x.q!=6){
   if(mode=="trace"&&x.n%stride==0)show();
   visited|=1<<(2*x.q+x.at(x.pos));
   int old=x.hi-x.lo;x.step(m);
   if(x.hi-x.lo>old){
    int d=x.pos==x.hi?1:-1;
    if(d*prev<0)switches++;prev=d;
    (d>0?lastR:lastL)=x.n;
    if(mode=="edge"&&old%stride==0)show();
   }
  }
  if(mode!="check" && mode!="full")show();
  else cout<<code<<"\t"<<x.n<<"\t"<<char(x.q==6?'Z':'A'+x.q)<<"\t"<<x.pos<<"\t"<<x.lo<<"\t"<<x.hi<<"\t"<<x.ones<<"\t"<<lastL<<"\t"<<lastR<<"\t"<<switches<<"\t"<<visited<<"\t"<<(mode=="full"?x.bits(x.lo,x.hi):x.sample())<<"\n";
 }
}
