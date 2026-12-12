// Exhaust one Hamming shell by executing a partial table.
// A leaf with u undefined entries and d edits has C(u,k-d)*24^(k-d) completions.
// Reaching a new rule branches on its actual instruction. A cycle witness
// or a closed grammar avoiding undefined instructions applies to all completions.
#include "core.hpp"
#include <fstream>
struct Tree {
    Runner sim{10000};
    CPS cps;
    TM base=champ;
    int radius=4,root=0;
    u64 weight[13][13]={},nodes=0,leaves=0;
    map<string,u64> hist;
    int longest=-1,score=-1;
    TM win1,win2;
    void account(const string& name,int u,int left){
        hist[name]+=weight[u][left];
        leaves++;
    }
    void rec(TM m,int u,int left){
        if(left<0||left>u)return;
        nodes++;
        if(left==0){
            for(int i=0;i<12;i++)if(m.e[i]==undef)m.e[i]=base.e[i];
            u=0;
            if(find(m.e.begin(),m.e.end(),H)==m.e.end()){
                account("nogate",u,left);return;
            }
        }
        auto r=sim.run(m,root,160);
        if(r.what=="time"){
            if(nogate(m,root)){account("nogate",u,left);return;}
            for(int k:{1,2,3,4,5})if(cps.prove(m,root,k,512)){
                account("gram",u,left);return;
            }
            r=sim.run(m,root,4096);
        }
        if(r.what=="open"){
            int i=r.from;
            assert(m.e[i]==undef);
            for(int a=0;a<=H;a++){
                m.e[i]=a;
                rec(m,u-1,left-int(a!=base.e[i]));
            }
            return;
        }
        if(r.what=="halt"){
            if(longest<r.t){longest=r.t;win1=m;}
            if(score<r.n){score=r.n;win2=m;}
        }
        if(r.what=="time"){
            for(int delay:{0,80})for(int k:{6,8,10,12,16,20})if(cps.prove(m,root,k,3500,delay)){
                account("gram",u,left);return;
            }
            cout<<m.str()<<" "<<char('A'+root)<<" "<<u<<" "<<left<<" "<<weight[u][left]<<"\n";
        }
        if(r.what=="space")throw runtime_error("unexpected space limit");
        account(r.what,u,left);
    }
    void run(){
        weight[0][0]=1;
        for(int u=1;u<=12;u++)for(int k=0;k<=u;k++)weight[u][k]=weight[u-1][k]+(k?24*weight[u-1][k-1]:0);
        rec(TM(),12,radius);
        cerr<<"radius "<<radius<<" root "<<char('A'+root)<<" nodes "<<nodes<<" leaves "<<leaves<<"\n";
        u64 cnt=0;for(auto& [k,n]:hist){cerr<<k<<" "<<n<<"\n";cnt+=n;}
        cerr<<"total "<<cnt<<"\nlongest "<<longest<<" "<<win1.str()<<"\nscore "<<score<<" "<<win2.str()<<"\n";
        assert(cnt==weight[12][radius]);
    }
};
int main(int argc,char**argv){
    Tree t;
    if(argc>=2)t.radius=stoi(argv[1]);
    if(argc>=3)t.root=argv[2][0]-'A';
    if(argc>=4)t.base=TM(argv[3]);
    assert(t.radius>=0&&t.radius<=12&&t.root>=0&&t.root<=5);
    t.run();
}
