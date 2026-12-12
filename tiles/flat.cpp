// Exact first exits for literal 8, 16, 32 and 64 bit tiles.
// The memo table may evict any entry. Equality always checks the full key.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using S=int64_t;using U=uint64_t;
static void require(bool b,const char* s){if(!b)throw runtime_error(s);}
struct Limit{};
struct Act{int mark,dir,next;};
struct Answer{ U z,dt;uint16_t mask;int8_t q,p,lo,hi; };
struct Slot{
    Answer a;
    U word;
    uint32_t run,table;
    uint8_t part;
};
constexpr int bits=16, buckets=1<<bits;
class Window{
    vector<Slot> slots;
    string table;
    Act rules[12]{};
    uint32_t serial=0,graph=0;
    const U work;
    const size_t maxwords;
    U calls,ticks,hits,cache,loops,cross,saved,entries;
    template<int H>
    Slot &lookup(U word,int part){
        if constexpr(H==0)return slots[part*256+word];
        // Include both the entering state and the side it enters from.
        U mix=word+(U(part)+1)*0x9e3779b97f4a7c15ULL;
        mix^=mix>>32;
        U hash=(mix*0xbf58476d1ce4e5b9ULL)>>(64-bits);
        return slots[3072+(H-1)*buckets+hash];
    }
    template<int H> Answer visit(U w,int state,bool right,U budget){
        if(++calls>work)throw Limit{};
        constexpr int W=8<<H;
        int part=2*state+int(right);
        Slot &s=lookup<H>(w,part);
        if(s.table==graph && s.part==part && s.word==w && s.a.dt<=budget){
            ++hits;cache+=s.a.dt;
            if(s.run!=serial){++cross;saved+=s.a.dt;}
            return s.a;
        }
        int q=state,p=right?W-1:0,lo=p,hi=p,m=0;
        int sq=q,sp=p;
        U z=w,dt=0,sz=w,st=0,at=1;
        do{
            if constexpr(H==0){
                if(++ticks>8*work)throw Limit{};
                int k=2*q+int((z>>p)&1);
                const Act a=rules[k];
                z=(z & ~(U(1)<<p))|(U(a.mark)<<p);
                p+=a.dir;q=a.next;++dt;
                m|=1<<k;
                lo=min(lo,p);hi=max(hi,p);
            }else{
                constexpr int half=W/2;
                constexpr U mask=(U(1)<<half)-1;
                int off=p>=half?half:0;
                auto a=visit<H-1>((z>>off)&mask,q,p!=off,budget-dt);
                z=(z&~(mask<<off))|(a.z<<off);
                p=off+a.p;q=a.q;dt+=a.dt;m|=a.mask;
                lo=min(lo,off+a.lo);hi=max(hi,off+a.hi);
            }
            if(p<0 || p>=W || q==6 || dt==budget)break;
            if(z==sz && p==sp && q==sq){
                U period=dt-st,skip=(budget-dt)/period*period;
                dt+=skip;loops+=skip;
                if(dt==budget)break;
            }
            if(dt>=at){sz=z;sq=q;sp=p;st=dt;at=2*dt+1;}
        }while(dt<budget);
        Answer a{z,dt,uint16_t(m),int8_t(q),int8_t(p),int8_t(lo),int8_t(hi)};
        if(q==6 || p<0 || p>=W){
            if(s.table!=graph)++entries;
            s={a,w,serial,graph,uint8_t(part)};
        }
        return a;
    }
    public:
    Window(U worklimit,size_t cap):slots(3072+3*buckets),work(worklimit),maxwords(cap){
        require(work>0 && work<=1000000000ULL && cap>0 && cap<=10000000,"invalid resources");
    }
    void set(const string& t){
        if(t==table)return;
        table=t;entries=0;
        require(++graph!=0,"too many tables");
        int n=int(t.size()+1)/7;
        require(n>=1 && n<=6 && int(t.size()+1)==n*7,"invalid table length");
        for(int i=0;i<n;i++){
            if(i)require(t[7*i-1]=='_',"missing separator");
            for(int b=0;b<2;b++){
                string a=t.substr(7*i+3*b,3);
                if(a=="---")a="1RZ";
                require((a[0]=='0'||a[0]=='1') && (a[1]=='R'||a[1]=='L') &&
                    (a[2]=='Z'||(a[2]>='A' && a[2]<'A'+n)),"invalid table");
                rules[2*i+b]={a[0]-'0',a[1]=='R'?1:-1,a[2]=='Z'?6:a[2]-'A'};
            }
        }
    }
    template<int H> void run(const string& name,int q,U budget,bool full,bool mirror){
        require(++serial!=0,"too many queries");
        require(q>=0 && q<int((table.size()+1)/7) && budget<=(U(1)<<60),"invalid query");
        calls=ticks=hits=cache=loops=cross=saved=0;
        constexpr S W=8<<H;
        // A negative word index i lives at cell -1-i of tape[1].
        vector<U> tape[2];
        tape[0].push_back(0);
        S p=0,lo=0,hi=0,block=0,ones=0;
        U dt=0;int mask=0;
        try{
            while(dt<budget && q!=6){
                S origin=block*W;
                bool right=p!=origin;
                require(!right || p==origin+W-1,"bad entry");
                size_t i=size_t(block>=0?block:-1-block);
                vector<U> &v=tape[block<0];
                if(i==v.size()){
                    if(tape[0].size()+tape[1].size()>=maxwords)throw Limit{};
                    v.push_back(0);
                }
                U z=v[i];
                auto a=visit<H>(z,q,right,budget-dt);
                v[i]=a.z;
                ones+=__builtin_popcountll(a.z)-__builtin_popcountll(z);
                p=origin+a.p; q=a.q;dt+=a.dt;mask|=a.mask;
                lo=min(lo,origin+a.lo);hi=max(hi,origin+a.hi);
                block+=a.p<0?-1:1;
            }
        }catch(const Limit&){
            cout<<name<<"\tLIMIT\t"<<calls<<'\t'<<tape[0].size()+tape[1].size()<<'\t'<<entries<<'\n';return;
        }
        require(dt==ticks+cache+loops,"clock accounting");
        auto read=[&](S a,S b){
            string s;
            for(S x=max(lo,a);x<=min(hi,b);x++){
                size_t i=size_t(x>=0?x:-1-x)/W;
                const auto &v=tape[x<0];
                U z=i<v.size()?v[i]:0;
                s+=char('0'+((z>>(U(x)&(W-1)))&1));
            }
            return s;
        };
        require(!full || hi-lo<10000000,"tape too long");
        string sample=hi-lo<192||full? read(lo,hi) : read(lo,lo+47)+".."+read(p-48+mirror,p+47+mirror)+".."+read(hi-47,hi);
        cout<<name<<'\t'<<dt<<'\t'<<char(q==6?'Z':'A'+q)<<'\t'<<p<<'\t'<<lo<<'\t'<<hi<<'\t'<<ones
          <<'\t'<<mask<<'\t'<<sample<<'\t'<<calls<<'\t'<<ticks<<'\t'<<hits<<'\t'<<cache<<'\t'<<loops
          <<'\t'<<cross<<'\t'<<saved<<'\t'<<tape[0].size()+tape[1].size()<<'\t'<<entries<<'\n';
    }
};
int main(int argc,char**argv){
    try{
        size_t cap=argc>1?stoull(argv[1]):1000000;
        U work=argc>2?stoull(argv[2]):30000000;
        bool full=argc>3 && string(argv[3])=="full";
        int depth=argc>4?stoi(argv[4]):2;
        Window win(work,cap);
        string id,t;char q;U budget;
        while(cin>>id>>t>>q>>budget){
            win.set(t);
            bool m=q>='a'&&q<='f';
            int state=q-(m?'a':'A');
            switch(depth){
                case 0:win.run<0>(id,state,budget,full,m);break;
                case 1:win.run<1>(id,state,budget,full,m);break;
                case 2:win.run<2>(id,state,budget,full,m);break;
                case 3:win.run<3>(id,state,budget,full,m);break;
                default:throw runtime_error("depth out of range");
            }
        }
    }catch(const exception &e){cerr<<"INCONCLUSIVE: "<<e.what()<<"\n";return 2;}
}
