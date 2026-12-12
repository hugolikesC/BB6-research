// Search aid only. Group tables by the instructions actually seen in a finite prefix,
// canonicalized by first-use names and reflection. A proof of avoidance of ALL other
// instructions applies to every member. A halt on the projection needs a separate check.
#include "core.hpp"
#include <sstream>
int main(int argc,char**argv) {
    int depth=argc>1?stoi(argv[1]):4096;
    string line;
    vector<u8> tape(2*depth+2);
    map<string,pair<u64,u64>> keys;
    u64 nogates=0,halted=0,unknown=0,rows=0;
    while(getline(cin,line)){
        istringstream input(line);
        string s,q;int u,d;u64 w;
        input>>s>>q>>u>>d>>w;
        if(!input)throw runtime_error(line);
        TM m(s),to;to.e.fill(H);
        int state=q[0]-'A';
        rows++;
        if(d>=0&&u==1&&d==1&&m.e[3]==undef&&find(m.e.begin(),m.e.end(),H)==m.e.end()){
            nogates+=w;continue;
        }
        array<int,6> rename;rename.fill(-1);rename[state]=0;
        int pos=depth,l=pos,r=pos,next=1;
        int mask=m.e[2*state]&2?0:2;
        int t=0;
        for(;t<depth;t++){
            int b=tape[pos],a=m.e[2*state+b];
            if(a>=H){
                if(a==H)halted+=w;else unknown+=w;
                break;
            }
            if(rename[a/4]==-1)rename[a/4]=next++;
            to.e[2*rename[state]+b]=4*rename[a/4]+((a^mask)&3);
            tape[pos]=a&1;state=a/4;pos+=(a&2)?1:-1;l=min(l,pos);r=max(r,pos);
        }
        fill(tape.begin()+l,tape.begin()+r+1,0);
        if(t==depth){auto& p=keys[to.str()];p.first++;p.second+=w;}
    }
    for(const auto& [key,p]:keys)cout<<key<<" A "<<p.first<<" "<<p.second<<"\n";
    cerr<<"rows "<<rows<<" distinct "<<keys.size()<<" nogate "<<nogates<<" halt "<<halted<<" hit_unknown "<<unknown<<"\n";
}
