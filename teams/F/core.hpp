#pragma once
#include <array>
#include <cassert>
#include <stdexcept>
#include <string>
#include <algorithm>
#include <iostream>
#include <map>
#include <vector>
#include <set>
#include <cstdint>
#include <unordered_set>
#include <unordered_map>
using namespace std;
using u64 = uint64_t;
using u8 = uint8_t;
constexpr int H=24, undef=25;
struct TM {
    // destinations 0..5 = A..F, right=bit1, write=bit0. 24 = halt writing 1.
    array<u8,12> e;
    TM(){e.fill(undef);}
    TM(string s){
        s.erase(remove(s.begin(),s.end(),'_'),s.end());
        if(s.size()!=36)throw runtime_error(s);
        for(int i=0;i<12;i++) {
            string a=s.substr(3*i,3);
            if (a=="???")e[i]=undef;
            else if(a=="---"||a=="HHH"||a[2]=='Z') e[i]=H;
            else {
                if(a[2]<'A'||a[2]>'F'||(a[0]!='0'&&a[0]!='1')||(a[1]!='R'&&a[1]!='L'))throw runtime_error(a);
                e[i]=4*(a[2]-'A')+(a[1]=='R'?2:0)+(a[0]=='1');
            }
        }
    }
    string str()const{
        string s;
        for(int i=0;i<12;i++){
            int t=e[i];
            if(i>0&&i%2==0)s+='_';
            if(t==H) s+="1RZ";
            else if(t==undef)s+="???";
            else { s+=char('0'+(t&1));s+=((t&2)?'R':'L');s+=char('A'+t/4);}
        }
        return s;
    }
};
const TM champ(string("1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE"));
struct Run {
    int t=0,p=0,q=0,l=0,r=0,n=0;
    int from=0,x=0,y=0,drift=0;
    string what;
};
struct Runner {
    vector<u8> tape,old;
    int lim;
    Runner(int size):tape(2*size+9),old(2*size+9),lim(size){}
    Run run(const TM& m,int state,int limit) {
        // Brent-style snapshots at times 0,1,2,4,... . All coordinates absolute.
        u8* a=tape.data()+lim+3,*b=old.data()+lim+3;
        int p=0,q=state,l=0,r=0,c=0,i=0,s=1,p0=0,q0=q,mn=0,mx=0,L=0,R=0;
        int t=0;
        auto finish=[&](const char* name){
            fill(a+l,a+r+1,0);fill(b+L,b+R+1,0);
            return Run{t,p,q,l,r,c,i,mn,mx,p-p0,name};
        };
        for(;t<limit;) {
            int e=m.e[2*q+a[p]];
            if (e>=H){
                if(e==undef){i=2*q+a[p];return finish("open");}
                c+=1-a[p];a[p]=1;t++;p++;q=6;
                return finish("halt");
            }
            c+=(e&1)-a[p];a[p]=e&1;q=e/4;p+=(e&2)?1:-1;
            t++;l=min(l,p);r=max(r,p);mn=min(mn,p);mx=max(mx,p);
            if (p>=lim || p<=-lim)return finish("space");
            if(q==q0){
                int d=p-p0;
                // Require agreement from the segment minimum to +infinity
                // for d>0, to its maximum from -infinity for d<0.
                int lo=d>=0?mn:min(L,l-d),hi=d<=0?mx:max(R,r-d);
                if(hi+d<lim && lo+d>=-lim && lo>=-lim && hi<lim &&
                   a[p]==b[p0] && equal(b+lo,b+hi+1,a+lo+d))
                        return finish(d?"translate":"cycle");
            }
            if(t==s) {
                i=t;s*=2;p0=p;q0=q;mx=mn=p;L=l;R=r;
                copy(a+L,a+R+1,b+L);
            }
        }
        return finish("time");
    }
};
inline bool nogate(const TM&m,int q){
    int reach=1<<q;
    for(int i=0;i<6;i++) for(int j=0;j<12;j++)if(reach&(1<<(j/2))){
        int t=m.e[j];
        if(t>=H) return false;
        reach|=1<<(t/4);
    }
    return true;
}
// N-gram CPS: left/right extensions have independent sets of (k+1)-grams.
// The first k bits of each stack, nearest first, accompany the current read and state.
struct CPS{
    struct Item {int l,j,r;};
    vector<Item> work;
    vector<u8> el,er;
    vector<int> cl,cr;
    vector<uint32_t> dense;
    unordered_set<u64> sparse;
    uint32_t serial=0;
    CPS():el(1<<20),er(1<<20),dense(12<<16){}
    bool prove(const TM&m,int state,int k,int bound=10000,int steps=0) {
        assert(k>0&&k<=20);
        int mask=(1<<k)-1;
        for(auto i:cl)el[i]=0;
        for(auto i:cr)er[i]=0;
        cl.clear();cr.clear();work.clear();
        sparse.clear();if(!(++serial)){fill(dense.begin(),dense.end(),0);serial++;}
        cl.push_back(0);cr.push_back(0);el[0]=1;er[0]=1;
        auto add=[&](int l,int j,int r) {
            u64 x=(((u64(j)<<k)+l)<<k)+r;
            if(k<=8){
                if(dense[x]==serial)return;
                dense[x]=serial;
            } else if(!sparse.insert(x).second)return;
            work.push_back({l,j,r});
        };
        auto push=[&](vector<u8>& ex,vector<int>& changed,int z,int w){
            int nx=(z*2+w)&mask;
            if(!ex[nx])changed.push_back(nx);
            int bits=ex[nx]|(1<<(z>>(k-1)));
            bool a=ex[nx]!=bits;
            ex[nx]=bits;
            return a;
        };
        if(steps) {
            vector<int> t(2*steps+5);int p=steps+2,q=state;
            for(int n=0;n<steps;n++){
                int e=m.e[2*q+t[p]];
                if(e>=H)return false;
                t[p]=e&1;q=e/4;p+=e&2?1:-1;
            }
            int l=0,r=0;
            for (int h=0;h<p;h++){push(el,cl,l,t[h]);l=(2*l+t[h])&mask;}
            for (int h=int(t.size())-1;h>p;h--){push(er,cr,r,t[h]);r=(2*r+t[h])&mask;}
            add(l,q*2+t[p],r);
        }else add(0,state*2,0);
        bool changed;
        do {
            changed=false;
            for(size_t i=0;i<work.size();i++){
                if(int(work.size())>bound)return false;
                auto [l,j,r]=work[i];
                int e=m.e[j];
                if(e>=H)return false;
                if(e&2){
                    changed|=push(el,cl,l,e&1);
                    int a=(l*2+(e&1))&mask,s=2*(e/4)+(r&1);
                    if(er[r]&1)add(a,s,r>>1);
                    if(er[r]&2)add(a,s,(r>>1)|(1<<(k-1)));
                }else{
                    changed|=push(er,cr,r,e&1);
                    int a=(r*2+(e&1))&mask,s=2*(e/4)+(l&1);
                    if(el[l]&1)add(l>>1,s,a);
                    if(el[l]&2)add((l>>1)|(1<<(k-1)),s,a);
                }
            }
        }while(changed);
        return true;
    }
};
