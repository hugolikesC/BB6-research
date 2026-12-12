// Differential checks on the physical bit tape. No imports from the queue and log verifiers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
void check(bool c){if(!c)throw runtime_error("direct comparison failed");}
using Q=deque<int>;
int B(int n){int a=0,b=1;while(n--){int c=a+b+2;a=b;b=c;}return a;}
string P(int k){string ans;while(k--)ans+="01101";return ans;}
const string U="00001",V="0001",J="0111";
string tail(int n){
  if(n==0)return V+"011";
  if(n==1)return U+V+J+"011";
  string ans;
  for(int i=0;i<B(n);++i)ans+=U;
  return ans+V+J+tail(n-2);
}
string word(int n,int x,Q q){
  string ans;
  for(auto i=q.rbegin();i!=q.rend();++i)ans+=P(*i)+J;
  return ans+P(x)+U+tail(n);
}
struct Run{
  string tab;
  vector<char> tape;
  int pos,ones=0;
  long long t=0,extra=0;
  char state;
  Run(string table,const string& initial,char s):tab(table),tape(2000000,'0'),pos(tape.size()/2),state(s){
    for(int i=0;i<int(initial.size());i++){
      tape[pos-i-1]=initial[i];ones+=initial[i]-'0';
    }
  }
  void step(){
    check(state!='Z'&&pos>0&&pos+1<int(tape.size()));
    int i=7*(state-'A')+3*(tape[pos]-'0');
    if(state=='C'&&tape[pos]=='1'&&tape[pos+1]=='0')extra+=2;
    ones+=tab[i]-tape[pos];
    tape[pos]=tab[i];
    pos+=tab[i+1]=='R'?1:-1;
    state=tab[i+2];
    ++t;
  }
  bool test(const string& v,int score){
    return state=='C'&&tape[pos]=='0'&&ones==score&&int(v.size())<=pos&&
      equal(v.begin(),v.end(),make_reverse_iterator(tape.begin()+pos));
  }
};
const string line="1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ",
  twin="1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA1RZ";
void repeat(const string& tag,const string &w,const string &goal,int n,int x,int v,char start='C'){
  Run a(line,w,start),b(twin,w,start);
  int score=count(goal.begin(),goal.end(),'1');
  do{
    a.step();
    check(a.t<3000000000LL);
  }while(a.state!='Z'&&(goal.empty()||!a.test(goal,score)));
  check((a.state=='Z')==goal.empty());
  while(b.t<a.t-a.extra)b.step();
  check(b.state==a.state&&b.pos==a.pos&&b.extra==a.extra);
  if(a.state=='Z'){
    check(a.tape[a.pos-2]=='1'&&b.tape[b.pos-2]=='0'&&a.ones==b.ones+1);
    a.tape[a.pos-2]='0';
  }
  check(a.tape==b.tape);
  cout<<tag<<","<<n<<","<<x<<","<<v<<","<<a.t<<","<<b.t<<","<<a.ones<<","<<a.pos-1000000<<"\n";
}
void test(int n,int x,Q q){
  int a=B(n-1),b=B(n),c=B(n+1),z=B(n+2);
  int v=q.front(),nx=x,nn=n;
  string from=word(n,x,q),tag;
  auto push=[&](int d,int h){int e=d*accumulate(q.begin(),q.end(),0)+h;check(e>0);q.push_back(e);};
  bool terminal=false;
  if(x>=b+2){tag="up";push(1,x-1);nn++;nx-=b+1;}
  else if(x==b+1){tag="take";push(1,z);q.pop_front();nx=v+b+3;}
  else if(x>1){tag="pair";push(3,b+x-3);push(1,x+a+2);nx+=2;}
  else if(v<b){tag="small";push(3,b-2*v-2);q.front()++;push(1,a+2);nx=2;}
  else if(v>=b+2&&v<=z-2){
    tag="M1";push(1,0);q.pop_front();push(3,c+v-b-3);q.push_front(v+1);nx=2;
  }else if(v>=z+1&&v<=2*z-2){
    tag="M2";push(1,0);q.pop_front();push(1,v-b-1);push(7,b+3*v-6);q.push_front(v+1);
    push(1,a+4);nx=4;
  }else if(v>=2*z){tag="halt";terminal=true;}else return;
  repeat(tag,from,terminal?"":word(nn,nx,q),n,x,v);
}
int main(){
  cout.setf(ios::unitbuf);
  cout<<"branch,n,x,oldest,main_steps,twin_steps,main_score,displacement\n";
  repeat("seed","",word(1,4,{4,4,12,26}),1,4,4,'A');
  test(1,4,{4,4,12,26});
  for(int n=2;n<=6;n++){
    for(int x=2;x<=B(n)+3;x++)test(n,x,{1,2,3,1});
    if(n>=3){
      int b=B(n),z=B(n+2);
      for(int v:{1,b-1,b+2,z-2,z+1,2*z-2,2*z,2*z+1})test(n,1,{v,1,1,2});
    }
  }
}
