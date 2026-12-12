// A bounded exact interval transducer. No hash is ever used as word equality.
// Input rows are "id transition_table start_state transition_budget".
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using S=int64_t; using U=uint64_t; using Id=uint32_t;
constexpr U maxClock=U(1)<<60;
static void guard(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
struct Act{int mark,dir,next;};
struct Node {Id l,r; U marks;};
struct Exit{Id word; int q,mask; U dt; S p,lo,hi; int made;};
struct Snap{Id l=0,r=0; int q=0;S p=0; U t=0;};
struct Limit{};
// All subintervals are bit strings of length 8 * 2^h.
// Word bits and spatial addresses increase from left to right.
class Evaluator {
    string code;
    Act table[12]{};
    vector<Node> words;
    unordered_map<U,Id> pairs;
    unordered_map<U,Exit> memo;
    array<Id,60> blank{};
    const size_t cap;
    const U workcap;
    U calls=0,ticks=0,hits=0,cached=0,loops=0,cross=0,saved=0;
    int serial=0;
    // Every key in this map has a completed first exit or a terminal halt.
    Id intern(Id l,Id r){
        U k=(U(l)<<32)|r;
        auto j=pairs.find(k);
        if(j!=pairs.end())return j->second;
        if(words.size()>=cap)throw Limit{};
        Id i=Id(words.size());
        words.push_back({l,r,words[l].marks+words[r].marks});
        pairs.emplace(k,i);return i;
    }
    template<class F> void repeat(Id l,Id r,int q,S p,U &t,U budget,Snap &s,U &until,F increment){
        if(t>s.t && l==s.l && r==s.r && q==s.q && p==s.p){
            U dt=t-s.t;
            U amount=(budget-t)/dt*dt;
            if(amount){t+=amount;loops+=amount;increment();}
        }
        if(t>=until){
            s={l,r,q,p,t};
            if(t<budget)until=min(budget,2*t+1);
        }
    }
    Exit solve(Id w,int h,int q,int side,U budget){
        if(++calls>workcap)throw Limit{};
        U key=(U(w)<<4)|(U(q)<<1)|side;
        auto j=memo.find(key);
        if(j!=memo.end() && j->second.dt<=budget){
            ++hits; cached+=j->second.dt;
            if(j->second.made<serial){++cross;saved+=j->second.dt;}
            return j->second;
        }
        bool exists=j!=memo.end();
        S width=S(8)<<h,p=side?width-1:0,lo=p,hi=p;
        int mask=0;
        U dt=0,at=1;
        Id z=w;
        if(!h){
            Snap snap{w,0,q,p,0};
            while(dt<budget && q!=6 && 0<=p && p<8){
                if(dt>=24){
                    repeat(z,0,q,p,dt,budget,snap,at,[](){});
                    if(dt==budget)break;
                }
                if(++ticks>workcap*8)throw Limit{};
                int slot=2*q+((z>>p)&1);
                mask|=1<<slot;
                Act a=table[slot];
                z=(z & ~(Id(1)<<p))|(Id(a.mark)<<p);
                q=a.next;p+=a.dir;++dt;
                lo=min(lo,p);hi=max(hi,p);
            }
        } else {
            Id l=words[w].l,r=words[w].r;
            S mid=width/2;
            Snap snap{l,r,q,p,0};
            while(dt<budget && q!=6 && 0<=p && p<width){
                if(dt>0){
                    repeat(l,r,q,p,dt,budget,snap,at,[](){});
                    if(dt==budget)break;
                }
                bool right=p>=mid;
                S off=right?mid:0;
                guard(p==off || p==off+mid-1,"interior entry");
                auto a=solve(right?r:l,h-1,q,p!=off,budget-dt);
                if(right)r=a.word;else l=a.word;
                q=a.q;p=off+a.p;dt+=a.dt;
                lo=min(lo,off+a.lo);hi=max(hi,off+a.hi);mask|=a.mask;
            }
            z=intern(l,r);
        }
        Exit ans{z,q,mask,dt,p,lo,hi,serial};
        if(!exists && (q==6 || p<0 || p>=width)){
            if(memo.size()>=cap)throw Limit{};
            memo.emplace(key,ans);
        }
        return ans;
    }
    int bit(Id u,int h,U p)const{
        while(h>0){
            U mid=U(4)<<h;
            if(p>=mid){u=words[u].r;p-=mid;}else u=words[u].l;
            --h;
        }
        return (u>>p)&1;
    }
public:
    explicit Evaluator(string t,size_t c,U work):code(t),cap(c),workcap(work){
        guard(c>512 && c<10000000 && work>0 && work<=1000000000,"bad resource limit");
        unsigned k=(t.size()+1)/7;
        guard(k>=1 && k<=6 && t.size()+1==7*k,"bad table length");
        for(unsigned i=0;i<k;i++){
            if(i)guard(t[7*i-1]=='_',"missing state separator");
            for(int b=0;b<2;b++){
                string x=t.substr(7*i+3*b,3);
                if(x=="---")x="1RZ";
                guard((x[0]=='0'||x[0]=='1')&&(x[1]=='L'||x[1]=='R')&&(x[2]=='Z'||(x[2]>='A'&&x[2]<'A'+int(k))),"bad transition");
                table[2*i+b]={x[0]-'0',x[1]=='R'?1:-1,x[2]=='Z'?6:x[2]-'A'};
            }
        }
        for(Id i=0;i<256;i++)words.push_back({0,0,U(__builtin_popcount(i))});
        blank[0]=0;
        for(int i=1;i<=58;i++)blank[i]=intern(blank[i-1],blank[i-1]);
    }
    string tableID()const{return code;}
    void query(const string& id,int q,U budget,bool full,bool mirrored){
        ++serial;
        calls=ticks=hits=cached=loops=cross=saved=0;
        guard(budget<=maxClock && q>=0 && q<int((code.size()+1)/7),"invalid query");
        int h=0;
        while((U(8)<<h)<=budget)++h;
        S width=S(8)<<h,lo=0,hi=0,p=0;
        U dt=0,at=1;
        int mask=0;
        Id l=blank[h],r=blank[h];
        Snap snap{l,r,q,p,0};
        try{
            while(dt<budget && q!=6){
                if(dt>0){
                    repeat(l,r,q,p,dt,budget,snap,at,[](){});
                    if(dt==budget)break;
                }
                guard(p==0||p==-1,"beyond root");
                bool left=p<0;S off=left?-width:0;
                auto a=solve(left?l:r,h,q,left,budget-dt);
                if(left)l=a.word;else r=a.word;
                dt+=a.dt;q=a.q;p=off+a.p;
                mask|=a.mask;lo=min(lo,off+a.lo);hi=max(hi,off+a.hi);
            }
        }catch(const Limit&){
            cout<<id<<"\tLIMIT\t"<<calls<<"\t"<<words.size()<<"\t"<<memo.size()<<'\n';
            return;
        }
        guard(ticks+cached+loops==dt,"time accounting");
        auto bits=[&](S a,S b){
            string s;
            for(S x=max(lo,a);x<=min(hi,b);++x)
                s+=char('0'+(x<0?bit(l,h,U(x+width)):bit(r,h,U(x))));
            return s;};
        guard(!full || hi-lo<10000000,"requested tape too long");
        string sample=hi-lo<192 || full?bits(lo,hi):bits(lo,lo+47)+".."+bits(p-48+mirrored,p+47+mirrored)+".."+bits(hi-47,hi);
        cout<<id<<'\t'<<dt<<'\t'<<char(q==6?'Z':'A'+q)<<'\t'<<p<<'\t'<<lo<<'\t'<<hi<<'\t'<<words[l].marks+words[r].marks
          <<'\t'<<mask<<'\t'<<sample<<'\t'<<calls<<'\t'<<ticks<<'\t'<<hits<<'\t'<<cached<<'\t'<<loops
          <<'\t'<<cross<<'\t'<<saved<<'\t'<<words.size()<<'\t'<<memo.size()<<'\n';
    }
};
int main(int argc,char**argv){
    try{
        size_t cap=argc>1?stoull(argv[1]):120000;
        U work=argc>2?stoull(argv[2]):3000000;
        bool full=argc>3 && string(argv[3])=="full";
        string t,id;char q;U budget;
        std::unique_ptr<Evaluator> sim;
        while(cin>>id>>t>>q>>budget){
            if(!sim||sim->tableID()!=t)sim=std::make_unique<Evaluator>(t,cap,work);
            bool flip=q>='a'&&q<='f';
            sim->query(id,q-(flip?'a':'A'),budget,full,flip);
        }
    }catch(const exception &e){cerr<<"INCONCLUSIVE: "<<e.what()<<"\n";return 2;}
}
