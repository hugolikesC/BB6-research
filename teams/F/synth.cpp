// Invert five exact, supported local computations. No bounds on running time.
#include "core.hpp"
#include <iomanip>
#include <sstream>
using i64=long long;
constexpr int R=2;
struct Reverse {
    // L shifts one unary cell to its right, scanning the cell just BEFORE 0
    // R shifts a digit to its left, scanning the cell just AFTER beta.
    int L,k,beta,spare,agates;
    int ord[5]={0,1,3,5,4};
    int fresh,alive,used=0,names;
    int card=1;
    TM M;
    struct Stats {i64 nodes=0,leaves=0,full=0; u64 longest=0;};
    Stats stats[8];
    static constexpr int tests=6;
    u64 runs[tests]={};
    u64 v=0;
    i64 solutions=0;
    int maxK;
    bool same;
    static i64 powi(int a,int b){i64 v=1;for(int i=0;i<b;i++)v*=a;return v;}
    static u64 U(int n){return (u64(1)<<n)-1;}
    // Each task stops at the *first* exit. Reading any outside symbol is disallowed.
    struct Job{int id,width,exit,qend;u64 goal;};
    void accept(const Job&j,u64 bits,u64 t){
        if(j.id==1){
            if(int(bits>>k)!=beta || (bits&U(k))==U(k))return;
            v=bits&U(k);
        }else if(bits!=j.goal)return;
        runs[j.id]=t;
        auto& s=stats[j.id];
        ++s.leaves;
        s.longest=max(s.longest,t);
        s.full+=card*(powi(25,12-used)-powi(24,12-used));
        switch(j.id) {
            case 0:
                // Make v from R's output. Any v except the unchanged digit is allowed.
                for(k=1;k<=maxK;k++) for(beta=0;beta<2;beta++){
                    launch({1,k+1,k+1,R,0},R,1,(U(k)<<1)+beta);
                }
                break;
            case 1:
                launch({2,k+1,k+1,R,U(k)+(u64(beta)<<k)},L,k-1,v);
                break;
            case 2:case 3:case 4: {
                int n=j.id-2, width=1+k+2+(n+1)*k+spare;
                assert(width<=60);
                // beta C u 00 u^n zeros -> E 0 u 00 u^(n+1) zeros
                launch({j.id+1,width,-1,L,(U(k)<<1)+(U(k*(n+1))<<(k+3))},R,1,
                       beta+(U(k)<<1)+(U(k*n)<<(k+3)));
                break;
            }
            default: {
                ++solutions;
                cout<<M.str()<<" "<<char('A'+L)<<" "<<char('A'+R)<<" "<<beta<<" ";
                for(int i=0;i<k;i++)cout<<((v>>i)&1);
                cout<<" "<<card<<" "<<12-used;
                for(u64 cost:runs)cout<<" "<<cost;
                cout<<endl;
            }
        }
    }
    void launch(const Job&j,int q,int p,u64 b) {
        walk(j,q,p,b,0);
    }
    void walk(const Job&j,int q,int p,u64 b,u64 t) {
        // Detect loops only between successive rule assignments. Repetition implies
        // the same whole configuration; assignments are monotone on a branch.
        int q0=q,p0=p;
        u64 b0=b,d=0,span=1;
        while(true){
            if(p<0||p>=j.width) {
                if(p==j.exit&&q==j.qend)accept(j,b,t);
                return;
            }
            int i=q*2+((b>>p)&1),e=M.e[i];
            if(e==undef){
                if(used==11)return; // the final free slot must allow halting
                ++used;
                for(int a=0;a<6;a++){
                    bool add=!(names&(1<<a));
                    if(add&&(fresh==alive||ord[fresh]!=a))continue;
                    if(add){
                        names|=1<<a;
                        card*=alive-fresh;
                        ++fresh;
                    }
                    for(int x=0;x<4;x++){
                        int next=p+((x&2)?1:-1);
                        if((next<0||next>=j.width)&&(next!=j.exit||a!=j.qend))continue;
                        ++stats[j.id].nodes;
                        M.e[i]=4*a+x;
                        walk(j,a,next,(b&~(u64(1)<<p))|(u64(x&1)<<p),t+1);
                    }
                    if(add){
                        --fresh;card/=alive-fresh;
                        names^=1<<a;
                    }
                }
                M.e[i]=undef;--used;return;
            }
            b=(b&~(u64(1)<<p))|(u64(e&1)<<p);
            p+=(e&2)?1:-1;q=e/4;t++;
            if(b0==b&&q0==q&&p0==p)return;
            if(++d==span){b0=b;p0=p;q0=q;span*=2;d=0;}
        }
    }
    void search(int limit,int workspace,bool eq){
        maxK=limit;spare=workspace;same=eq;
        assert(maxK>=1&&maxK<=11&&spare>=0&&spare<=12);
        L=same?R:4;
        names=(1<<L)|(1<<R);alive=same?5:4;fresh=0;
        // Bit i is tape position i; 10 is packed as 1 and 01 as 2.
        launch({0,2,-1,L,2},L,0,1);
        cerr<<"left="<<char('A'+L)<<" right="<<char('A'+R)<<" k<= "<<maxK<<" extra="<<spare<<" solutions="<<solutions<<"\n";
        for(int i=0;i<tests;i++){
            const auto&s=stats[i];
            cerr<<i<<" nodes="<<s.nodes<<" partial="<<s.leaves<<" full_with_gate="<<s.full<<" longest="<<s.longest<<"\n";
        }
    }
};
int main(int argc,char**argv) {
    for(int i=0;i<2;i++){
        Reverse searcher;
        searcher.search(argc>1?stoi(argv[1]):5,argc>2?stoi(argv[2]):6,i);
    }
}
