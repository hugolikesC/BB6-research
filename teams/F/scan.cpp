#include "core.hpp"
Runner sim(1<<18);
CPS cps;
map<string,long long> counts;
TM best,most;
int bt=-1,bc=-1;
long long total=0;
int root=0,strength=0;
void test(const TM&m) {
    total++;
    if(nogate(m,root)){counts["nogate"]++;return;}
    auto t=sim.run(m,root,160);
    auto done=[&](){
        if(t.what=="time"||t.what=="space")return false;
        counts[t.what]++;
        if(t.what=="halt"){
            if(t.t>bt) {bt=t.t;best=m;}
            if(t.n>bc) {bc=t.n;most=m;}
        }
        return true;
    };
    if(done())return;
    for(int k:{1,2,3,4,5}) if(cps.prove(m,root,k,512)){counts["cps"+to_string(k)]++;return;}
    t=sim.run(m,root,4096);
    if(done())return;
    for(int off:{0,80})for(int k:{6,8,10,12,16,20})
        if(cps.prove(m,root,k,3500,off)){counts["cps+"]++;return;}
    if(strength){
        t=sim.run(m,root,2000000);
        if(done())return;
        for(int off:{0,1024}) for(int k:{8,12,16,20})
            if(cps.prove(m,root,k,40000,off)){counts["cps++"]++;return;}
    }
    counts["open"]++;
    cout<<m.str()<<" "<<char('A'+root)<<" "<<t.t<<" "<<t.l<<" "<<t.r<<" "<<t.n<<"\n";
}
void neighbors(TM m,int left,int at) {
    if(left==0){test(m);return;}
    for(int j=at;j<=12-left;j++){
        int old=m.e[j];
        for(int k=0;k<=H;k++)if(k!=old) {
            m.e[j]=k;neighbors(m,left-1,j+1);
        }
        m.e[j]=old;
    }
}
int main(int argc,char**argv) {
    if(argc<2) return 1;
    int rad=stoi(argv[1]);
    if(argc>=3)root=argv[2][0]-'A';
    if(argc>=4)strength=stoi(argv[3]);
    if(rad>=0) neighbors(champ,rad,0);
    else {
        string row;
        while(getline(cin,row)){
            if(row.size()>42)root=row[42]-'A';
            test(TM(row.substr(0,41)));
        }
    }
    cerr<<"total "<<total<<"\n";
    for(auto c:counts)cerr<<c.first<<" "<<c.second<<"\n";
    cerr<<"best "<<best.str()<<" "<<bt<<"\nmost "<<most.str()<<" "<<bc<<"\n";
}
