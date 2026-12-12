// Independent fast evaluator for the carry map of snapshot line 14.
// No big integer dependencies. A natural number is represented by maximal
// intervals of 1-bits. In particular both large left shifts and borrow
// chains across long blank intervals need no expansion.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using I=int64_t;
struct Bits {
    map<I,I> m;          // disjoint half-open 1-runs in absolute exponents
    I o=0;               // absolute exponent of bit zero
    I len()const{return m.empty()?0:m.rbegin()->second-o;}
    I first(I k=0)const{
        auto it=m.upper_bound(o+k);
        if(it!=m.begin()&&prev(it)->second>o+k)return k;
        assert(it!=m.end());
        return it->first-o;
    }
    I ones()const{
        if(m.empty()||m.begin()->first>o)return 0;
        return m.begin()->second-o;
    }
    void shr(I k){
        assert(k>=0);o+=k;
        while(!m.empty()&&m.begin()->second<=o)m.erase(m.begin());
        if(!m.empty()&&m.begin()->first<o){
            I h=m.begin()->second;m.erase(m.begin());m.emplace_hint(m.begin(),o,h);
        }
    }
    void place(I a,I b){
        if(a==b)return;
        assert(o<=a&&a<b);
        auto i=m.lower_bound(a);
        assert(i==m.end()||i->first>=b);
        if(i!=m.end()&&i->first==b){b=i->second;i=m.erase(i);}
        if(i!=m.begin()){
            auto j=prev(i);assert(j->second<=a);
            if(j->second==a){j->second=b;return;}
        }
        m.emplace_hint(i,a,b);
    }
    void add(I k=0){
        I x=k+o;
        auto i=m.upper_bound(x);
        if(i!=m.begin()&&prev(i)->second>x){
            auto j=prev(i);
            I y=j->second;
            if(j->first==x)m.erase(j);else j->second=x;
            x=y;
        }
        place(x,x+1);
    }
    void sub(I k=0){
        I x=k+o;
        auto i=m.upper_bound(x);
        if(i!=m.begin()&&prev(i)->second>x){
            auto j=prev(i);
            I y=j->second;
            if(j->first==x)m.erase(j);else j->second=x;
            if(x+1<y)m.emplace_hint(i,x+1,y);
        }else{
            assert(i!=m.end());
            auto [y,b]=*i;
            i=m.erase(i);
            if(y+1<b)m.emplace_hint(i,y+1,b);
            place(x,y);
        }
    }
    void minus(const Bits& b){
        for(auto [s,t]:b.m){
            add(s-b.o);sub(t-b.o);
        }
    }
    uint64_t part(I i=0)const{
        i+=o;
        uint64_t ret=0;
        auto j=m.upper_bound(i);
        if(j!=m.begin())--j;
        for(;j!=m.end()&&j->first<i+64;++j){
            I l=max(i,j->first),r=min(i+64,j->second);
            if(l<r)ret|=(~uint64_t(0)>>(64-(r-l)))<<(l-i);
        }
        return ret;
    }
    void val(uint64_t v){
        o=0;m.clear();
        while(v){add(__builtin_ctzll(v));v&=v-1;}
    }
};
// w = 2^a + 2^b + e with absent powers indicated by -1.
struct Orbit {
    Bits x,z; I d=12,h,n;
    char c='?';
    void step(I g,I a,I b,int e,char dest,I k=0){
        z.o-=g;d+=g;
        if(a>=0)z.add(a);
        if(b>=0)z.add(b);
        for(;e>=2;e-=2)z.add(1);
        if(e==1)z.add();
        for(;e<=-2;e+=2)z.sub(1);
        if(e==-1)z.sub();
        c=dest;h=k;
    }
    void reduce(){
        const I p=4*(h+1)/3, r=(h+1)%3;
        const I t=x.ones();
        if(c=='A'){step(0,h+1,-1,0,'D',h);return;}
        if(c=='F'){
            assert(!h);
            x.shr(t+1);
            if(t==0)step(2,2,-1,0,'D');
            else step(2,t+1,-1,0,'A',t);
            return;
        }
        if(c=='E'){
            assert(!h);
            if(t){x.shr(1);step(1,0,-1,0,'D');return;}
            if(!x.len()){step(1,1,-1,0,'T');x.val(4);return;}
            I k=x.first();x.shr(k+1);
            if(k==1)step(1,2,0,0,'D',1);
            else step(1,k+1,-1,-3,'A',k);
            return;
        }
        if(c=='B'){
            if(r==2){step(p,p-1,1,0,'E');return;}
            if(!x.len()){
                step(p,p-1,-1,r==0?0:1,'T');if(r==1)x.val(2);return;
            }
            if(r==1&&t){step(p+1,p,1,0,'T');x.add(1);x.add();return;}
            I k=x.first();x.shr(k+1);
            step(p,p-1,k+1,r==0?-1:-2,r==0?'B':'C',k);return;
        }
        if(c=='C'){
            if(r==1){step(p,p-1,0,0,'T');--x.o;x.add(2);return;}
            if(r==2){step(p,p-1,1,0,'D');x.add();return;}
            x.shr(t+1);
            step(p,p-1,t+1,-1,'C',t);return;
        }
        assert(c=='D');
        if(r==1){
            if(!x.len()){step(p,p-1,0,0,'T');x.val(4);return;}
            if(t){
                x.shr(t+1);step(p+1,p,t,0,'C',t-1);return;
            }
            I k=x.first();x.shr(k+1);
            if(k==1)step(p+2,p+1,2,0,'E');
            else step(p,p-1,k+1,-4,'B',k);
            return;
        }
        if(!t){x.shr(1);step(p,p-1,r==0?0:1,0,r==0?'D':'F');return;}
        if(x.len()==1){
            if(r==0){step(p+1,p,-1,-1,'T');x.val(0);}
            else step(p+2,p+1,0,0,'T');
            return;
        }
        I k=x.first(1)-1;x.shr(k+2);
        if(r==0)step(p+1,p,k+1,-2,'B',k);
        else step(p+2,p+1,k+1,-1,'A',k);
    }
    bool run(){
        if(!x.len()){z.val(1);x.val(2);c='T';}
        else if(x.ones()){z.val(2);x.shr(1);c='D';h=0;}
        else{h=x.first();z.val(0);z.add(h+1);z.sub(1);x.shr(h+1);c='A';}
        n=0;
        while(c!='T'){
            if(z.len()>=d)return false;
            ++n;assert(n<10000000);reduce();
        }
        if(z.len()>=d)return false;
        x.add(d-1);
        x.minus(z);
        return true;
    }
};
int main(int argc,char**argv){
    Orbit u;u.x.val(1620);
    const I iterations=argc>1?stoll(argv[1]):10000;
    const I maxd=argc>2?stoll(argv[2]):1000000000000000LL;
    const I stride=argc>3?stoll(argv[3]):1000;
    if(argc>5){u.d=stoll(argv[4]);u.x.val(stoull(argv[5]));}
    I j=8,gmax=0,under=0,surprise=0,total=0;
    for(;j<iterations+8&&u.d<maxd&&u.x.m.size()<1000000;++j){
        I d=u.d;
        if(!u.run()){
            cout<<"guard "<<j<<" "<<d<<" "<<u.d<<" "<<u.c<<" "<<u.h<<" "<<u.z.len()<<endl;
            return 2;
        }
        total+=u.n;
        I g=u.d-d;
        auto& x=u.x;
        bool low=x.len()<u.d;
        bool special=g%4!=3||x.len()>u.d;
        if(low)++under;if(special)++surprise;
        if(j%stride==0||g>gmax||low||special||j+1==8+iterations||u.d>=maxd){
            cout<<j+1<<" "<<u.d<<" "<<g<<" "<<x.len()<<" "<<x.part()<<" "<<x.part(max(I(0),u.d-64))<<" "<<x.m.size()<<" "<<u.n<<" "<<u.z.len()<<endl;
        }
        gmax=max(gmax,g);
    }
    cerr<<"after "<<j-8<<" width "<<u.d<<" maximum growth "<<gmax<<" below "<<under<<" irregular "<<surprise<<" carries "<<total<<" runs "<<u.x.m.size()<<"\n";
}
