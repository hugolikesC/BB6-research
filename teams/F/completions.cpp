// Search each partial solution of the local rewrite constraints with every
// starting state and every filling of the unused entries containing >=1 halt.
// 'mult' expands the auxiliary-state symmetry used by the generating DFS.
#include "core.hpp"
struct Completions{
    Runner sim{10000};
    CPS cps;
    map<string,u64> hist;
    u64 weights[13][2]={},total=0,nodes=0,patterns=0;
    int best=-1,most=-1,root,mult;
    string timeTM,scoreTM;
    void search(TM m,int f,bool halt){
        u64 w=weights[f][halt]*mult;
        if(!w)return;
        ++nodes;
        if(f==1&&!halt){
            *find(m.e.begin(),m.e.end(),undef)=H;
            f=0;halt=true;
        }
        Run r=sim.run(m,root,160);
        if(r.what=="time"){
            if(nogate(m,root)){hist["nogate"]+=w;return;}
            for(int k=1;k<=5;k++)if(cps.prove(m,root,k,512)){hist["gram"]+=w;return;}
            r=sim.run(m,root,4096);
        }
        if(r.what=="open"){
            assert(m.e[r.from]==undef&&f>0);
            for(int a=0;a<=H;a++){
                m.e[r.from]=a;
                search(m,f-1,halt||a==H);
            }
            return;
        }
        if(r.what=="time"){
            for(int d:{0,80})for(int k:{6,8,10,12,16,20})if(cps.prove(m,root,k,3500,d)){
                hist["gram"]+=w;return;
            }
            cout<<m.str()<<" "<<char(65+root)<<" "<<f<<" -1 "<<w<<"\n";
        }
        if(r.what=="halt"){
            if(r.t>best)best=r.t,timeTM=m.str()+" "+char(65+root);
            if(r.n>most)most=r.n,scoreTM=m.str()+" "+char(65+root);
        }
        assert(r.what!="space");
        hist[r.what]+=w;
    }
    void run(){
        u64 a=1,b=1;
        for(int f=0;f<=12;f++){
            weights[f][1]=a;weights[f][0]=a-b;a*=25;b*=24;
        }
        string s;char l,r;int f,t0,t1,t2;
        while(cin>>s>>l>>r>>mult>>f>>t0>>t1>>t2){
            ++patterns;
            TM m(s);
            assert(count(m.e.begin(),m.e.end(),undef)==f&&count(m.e.begin(),m.e.end(),H)==0);
            total+=6*mult*weights[f][0];
            for(root=0;root<6;++root)search(m,f,false);
        }
        assert(cin.eof());
        cerr<<"patterns "<<patterns<<" nodes "<<nodes<<" total "<<total<<"\n";
        u64 cnt=0;for(auto& [k,n]:hist){cerr<<k<<" "<<n<<"\n";cnt+=n;}
        cerr<<"longest "<<best<<" "<<timeTM<<"\nscore "<<most<<" "<<scoreTM<<"\n";
        assert(cnt==total);
    }
};
int main(){Completions c;c.run();}
