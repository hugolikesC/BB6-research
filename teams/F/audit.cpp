// Standalone second implementation of the finite coverage check.
// No code or data structures from the search program are used here.
// It recomputes each partial run, the closure proofs used for triage,
// and the normalized read projection of each residual family.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include <unordered_set>
#ifdef NDEBUG
#error Assertions required
#endif
namespace review {
using namespace std;
using Count=uint64_t;
constexpr int Stop=24, Hole=25, MaxT=4096;
using Table=array<int,12>;
const string M="1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE";
Table decode(string s){
    assert(s.size()==41);
    Table table;
    for(int k=0;k<12;++k){
        string a=s.substr(k*3+k/2,3);
        if(a=="???")table[k]=Hole;
        else if(a=="1RZ")table[k]=Stop;
        else{
            assert((a[0]=='0'||a[0]=='1')&&(a[1]=='L'||a[1]=='R')&&a[2]>='A'&&a[2]<='F');
            table[k]=(a[0]-'0')*12+(a[1]=='R'?6:0)+(a[2]-'A');
        }
    }
    return table;
}
string encode(Table t){
    string s;
    for(int i=0;i<12;i++){
        if(i&&i%2==0)s+='_';
        int a=t[i];
        if(a==Hole)s+="???";
        else if(a==Stop)s+="1RZ";
        else{s+=char('0'+a/12);s+="LR"[a/6%2];s+=char('A'+a%6);}
    }
    return s;
}
Count binomial(int n,int k){
    if(k<0||k>n)return 0;
    Count v=1;
    for(int i=1;i<=k;i++)v=v*(n-i+1)/i;
    return v;
}
Count powi(int n,int k){
    Count v=1;while(k-->0)v*=n;return v;
}
bool noexit(const Table& t,int start){
    int states=1<<start;
    for(;;){
        int next=states;
        for(int i=0;i<12;i++)if(states>>(i/2)&1){
            if(t[i]>=Stop)return false;
            next|=1<<(t[i]%6);
        }
        if(next==states)return true;
        states=next;
    }
}
struct Gram {
    // Each arc (near,oldest) supplements k known symbols by the next one.
    // Bit k-1 is the NEAREST symbol. An item reads its central bit first.
    struct Item{int left,slot,right;};
    vector<unsigned char> tails[2];
    vector<pair<int,int>> reset;
    unordered_set<Count> seen;
    vector<Item> items;
    Gram(){tails[0].resize(1<<20);tails[1].resize(1<<20);}
    bool check(const Table&t,int q,int k,int prefix,int cap) {
        for(auto [s,i]:reset)tails[s][i]=0;
        reset.clear();
        items.clear();seen.clear();
        int top=1<<(k-1);
        bool change=false;
        auto arc=[&](int s,int x,int b){
            int next=x/2+top*b;
            int extra=1<<(x&1);
            auto& v=tails[s][next];
            if(!v)reset.emplace_back(s,next);
            if(!(v&extra))v|=extra,change=true;
            return next;
        };
        auto add=[&](int l,int i,int r){
            Count v=((Count(l)<<20)+r)*12+i;
            if(seen.insert(v).second)items.push_back({l,i,r});
        };
        arc(0,0,0);arc(1,0,0);
        int bits[161]={};int p=80;
        assert(prefix==0||prefix==80);
        for(int j=0;j<prefix;j++){
            int a=t[2*q+bits[p]];
            if(a>=Stop)return false;
            bits[p]=a/12;q=a%6;p+=a/6%2?1:-1;
        }
        int l=0,r=0;
        if(prefix){
            for(int i=0;i<p;i++)l=arc(0,l,bits[i]);
            for(int i=160;i>p;i--)r=arc(1,r,bits[i]);
        }
        add(l,2*q+bits[p],r);
        do{
            change=false;
            for(size_t j=0;j<items.size();j++){
                if(int(items.size())>cap)return false;
                auto [x,i,y]=items[j];
                int a=t[i];if(a>=Stop)return false;
                int dir=a/6%2;
                int pop=dir?y:x,other=arc(1-dir,dir?x:y,a/12);
                int u=2*(a%6)+pop/top;
                int v=(pop%top)*2;
                for(int b=0;b<2;b++)if(tails[dir][pop]>>b&1){
                    if(dir)add(other,u,v+b);else add(v+b,u,other);
                }
            }
        }while(change);
        return true;
    }
};
struct Stepper {
    // Finite direct run. Head coordinates are signed, cells outside the
    // scanned interval are known to be 0. Save a reference at t=0,1,2,4,...
    array<uint8_t,MaxT*2+3> current{},saved{};
    int minused=0,maxused=0;
    Table projection;
    int halttime,score;
    int run(const Table&t,int initial){
        auto a=current.data()+MaxT+1,b=saved.data()+MaxT+1;
        fill(a+minused,a+maxused+1,0);fill(b+minused,b+maxused+1,0);
        minused=maxused=0;
        int start=0,h=0,q=initial,oldq=q,low=h,high=h;
        int oldl=0,oldr=0;
        score=0;
        int labels[6]={-1,-1,-1,-1,-1,-1};labels[q]=0;int next=1;
        bool reflect=t[q*2]<Stop&&t[q*2]/6%2==0;
        projection.fill(Stop);
        for(int time=1;time<=MaxT;time++){
            int i=q*2+a[h],e=t[i];
            if(e==Hole)return i;
            if(e==Stop){halttime=time;score+=1-a[h];return -1;}
            int w=e/12,d=e/6%2,v=e%6;
            if(labels[v]<0)labels[v]=next++;
            projection[2*labels[q]+a[h]]=w*12+(d^int(reflect))*6+labels[v];
            score+=w-a[h];a[h]=w;h+=d?1:-1;q=v;
            minused=min(minused,h);maxused=max(maxused,h);
            low=min(low,h);high=max(high,h);
            int delta=h-start;
            if(q==oldq&&a[h]==b[start]){
                // For drift to the right include the full right ray,
                // and for drift to the left the full left ray.
                int l=delta<0?min(oldl,minused-delta):low;
                int r=delta>0?max(oldr,maxused-delta):high;
                bool ok=true;
                for(int x=l;x<=r;x++){
                    int y=x+delta;
                    if((x<oldl||x>oldr?0:b[x])!=(y<minused||y>maxused?0:a[y])){ok=false;break;}
                }
                if(ok)return -2;
            }
            if((time&(time-1))==0){
                start=low=high=h;oldq=q;oldl=minused;oldr=maxused;
                copy(a+oldl,a+oldr+1,b+oldl);
            }
        }
        return -3;
    }
};
struct Audit {
    Stepper sim;
    Gram gram;
    Table base=decode(M);
    Count total=0,expected=0,finite=0,nonhalt=0,pending=0,visits=0;
    int best=0,most=0;string win,rich;
    void recurse(Table t,int root,int k,Count mult){
        // k = -1 for unrestricted completions with at least one halt.
        int free=count(t.begin(),t.end(),Hole);
        bool gate=find(t.begin(),t.end(),Stop)!=t.end();
        if(k>free)return;
        if(k==-1&&!gate&&free==0)return;
        if(k==0||(!gate&&k==-1&&free==1)){
            for(int i=0;i<12;i++)if(t[i]==Hole)t[i]=k==0?base[i]:Stop;
            free=0;
            gate=find(t.begin(),t.end(),Stop)!=t.end();
        }
        Count mass=mult*(k==-1?(powi(25,free)-(gate?0:powi(24,free))):binomial(free,k)*powi(24,k));
        assert(mass);
        ++visits;
        int r=sim.run(t,root);
        if(r>=0){
            assert(t[r]==Hole);
            for(int e=0;e<=Stop;e++){
                t[r]=e;
                recurse(t,root,k<0?-1:k-(e!=base[r]),mult);
            }
            return;
        }
        total+=mass;
        if(r==-1){
            finite+=mass;
            if(sim.halttime>best)best=sim.halttime,win=encode(t)+" "+char(65+root);
            if(sim.score>most)most=sim.score,rich=encode(t)+" "+char(65+root);
            return;
        }
        nonhalt+=mass;
        if(r==-2||noexit(t,root))return;
        if(k==1&&free==1&&t[3]==Hole&&!gate)return;
        for(int a=1;a<=5;a++)if(gram.check(t,root,a,0,512))return;
        for(int gap:{0,80})for(int a:{6,8,10,12,16,20})
            if(gram.check(t,root,a,gap,3500))return;
        nonhalt-=mass;pending+=mass;
        cout<<encode(t)<<" "<<char(65+root)<<" "<<free<<" "<<k<<" "<<mass<<" "<<encode(sim.projection)<<"\n";
    }
    void start(int radius){
        if(radius>=0){
            assert(radius<=12);
            Table z;z.fill(Hole);
            expected=binomial(12,radius)*powi(24,radius);
            recurse(z,0,radius,1);
        }else{
            string t;char l,r;int mult,f,a,b,c;
            while(cin>>t>>l>>r>>mult>>f>>a>>b>>c){
                Table m=decode(t);
                assert(count(m.begin(),m.end(),Hole)==f && count(m.begin(),m.end(),Stop)==0);
                expected+=6*mult*(powi(25,f)-powi(24,f));
                for(int i=0;i<6;i++)recurse(m,i,-1,mult);
            }
            assert(cin.eof());
        }
        assert(finite+nonhalt+pending==total&&total==expected);
        cerr<<"total "<<total<<" nodes "<<visits<<" halts "<<finite<<" infinite "<<nonhalt<<" pending "<<pending<<"\n"
            <<"longest "<<best<<" "<<win<<"\nmost "<<most<<" "<<rich<<"\n";
    }
};
}
int main(int argc,char**argv){
    assert(argc==2);
    review::Audit a;a.start(std::stoi(argv[1]));
}
