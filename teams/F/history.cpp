// Find cell-history saturation proofs. Inspired by BusyCoq NG_v1.v and
// CTL.v, independently replayed by cellhistory.py with explicit tuples.
#include "core.hpp"
#include <sstream>
#include <tuple>
namespace hist {
using Symbol=unsigned __int128;
struct Config{int a,b,s;};
struct Edge{int u;Symbol x;};
struct Job{Config c;Edge e;};
struct Abort{};
struct Hash {
    size_t operator()(const vector<Symbol>& p)const{
        u64 z=17;
        for(auto x:p)z=(z^(u64(x^(x>>64))+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2)))*1000003;
        return z;
    }
};
struct Solver {
    const TM& t;
    int k,near,tail,count,full,pref,limit;
    Symbol keep;
    vector<Job> jobs;
    unordered_set<u64> known;
    struct Bucket{vector<Symbol> top;vector<Edge> edges;vector<Config> pops;};
    struct Side {
        Solver& owner;
        unordered_map<vector<Symbol>,int,Hash> ix;
        vector<Bucket> nodes;
        Side(Solver&o):owner(o){
            ix[{}]=0;
            nodes.emplace_back();
            push(0,0);
        }
        int push(int u,Symbol x){
            auto h=nodes[u].top;
            if(u||x){
                if(int(h.size())==owner.k)h.pop_back();
                h.insert(h.begin(),x);
            }
            auto [it,newnode]=ix.emplace(h,int(ix.size()));
            int id=it->second;
            if(newnode){nodes.emplace_back();nodes.back().top=std::move(h);}
            Edge e{u,x};
            Bucket& node=nodes[id];
            for(auto a:node.edges)if(a.u==u&&a.x==x)return id;
            node.edges.push_back(e);
            for(auto c:node.pops)owner.schedule(c,e);
            return id;
        }
        void pop(int id,Config c){
            nodes[id].pops.push_back(c);
            for(auto e:nodes[id].edges)owner.schedule(c,e);
        }
    };
    Side left,right;
    Solver(const TM& m,array<int,6> par,int cap):t(m),k(par[0]),near(par[1]),tail(par[2]),count(par[3]),full(par[4]),pref(par[5]),limit(cap),left(*this),right(*this){
        assert(k>=1&&near>=0&&tail>=0&&count>0&&near+tail<=31&&limit<=10000000);
        keep=(Symbol(1)<<(4*(near+tail)))-1;
    }
    int checked=0;
    void schedule(Config c,Edge e){
        if(jobs.size()>=2000000)throw Abort{};
        jobs.push_back({c,e});
    }
    void add(Config c){
        assert(c.a>=0&&c.a<1<<28&&c.b>=0&&c.b<1<<28);
        u64 key=(((u64(c.a)<<28)+c.b)<<4)+c.s;
        if(!known.insert(key).second)return;
        if(int(known.size())>limit)throw Abort{};
        if(c.s&1)right.pop(c.b,c);
        else left.pop(c.a,c);
    }
    Symbol update(Symbol x,int slot,int write)const {
        Symbol h=((x>>1)<<4)+1+(full?slot:slot%2);
        u64 b=(h>>(4*near))&15;
        if(b){
            int c=0;
            for(int j=near+1;j<=near+tail;j++)if(((h>>(4*j))&15)==b&&++c==count){
                Symbol mask=(Symbol(1)<<(4*j))-1;
                h=(h&mask)|((h>>4)&~mask);
                break;
            }
        }
        return ((h&keep)<<1)+write;
    }
    bool prove(int state){
        assert(pref>=0&&pref<=100000);
        Config start{0,0,2*state+1};
        if(pref){
            vector<int> tape(2*pref+1);
            int p=pref,l=p,r=p;
            for(int i=0;i<pref;i++){
                int e=t.e[2*state+tape[p]];
                if(e>=H)return false;
                tape[p]=e&1;p+=(e&2)?1:-1;state=e/4;
                l=min(l,p);r=max(r,p);
            }
            for(int j=l;j<p;j++)start.a=left.push(start.a,tape[j]);
            for(int j=r;j>=p;j--)start.b=right.push(start.b,tape[j]);
            start.s=2*state+1;
        }
        add(start);
        while(!jobs.empty()){
            auto [c,e]=jobs.back();jobs.pop_back();++checked;
            if(checked>limit*30)return false;
            int slot=2*(c.s/2)+(e.x&1);
            int act=t.e[slot];
            if(act>=H)return false;
            Symbol w=update(e.x,slot,act&1);
            if(c.s&1)c.b=e.u;else c.a=e.u;
            c.s=act/2;
            if(c.s&1)c.a=left.push(c.a,w);
            else c.b=right.push(c.b,w);
            add(c);
        }
        return true;
    }
};
bool attempt(const TM& m,char q,array<int,6> p,int cap){
    try {
        Solver s(m,p,cap);
        if(s.prove(q-65)){
            cout<<m.str()<<" "<<q;
            for(int a:p)cout<<" "<<a;
            cout<<" "<<s.known.size()<<" "<<s.checked<<endl;
            return true;
        }
    }catch(Abort&){}
    return false;
}
bool solve(const TM&m,char q,int mode,int cap){
    for(int k:{2,3,4,1,5,6,8,10,12}){
        if(mode==1&&k>3)continue;
        if(mode==2&&k>6)continue;
        for(auto p:vector<array<int,4>>{{2,4,1,1},{0,6,1,1},{1,12,1,1},{1,4,1,1},{2,6,1,1},{0,8,1,1},{0,2,1,0},{1,3,1,0},{0,8,2,1},{1,10,2,0},{4,8,1,1}}){
            if(mode==1&&p[1]!=4&&p[1]!=6)continue;
            for(int t:{0,80,1001}){
                if(mode<=2&&t)continue;
                if(attempt(m,q,{k,p[0],p[1],p[2],p[3],t},cap))return true;
            }
        }
    }
    return false;
}
}
int main(int argc,char**argv){
    int mode=argc>1?stoi(argv[1]):1,cap=argc>2?stoi(argv[2]):3000;
    string row;int total=0,n=0;
    while(getline(cin,row)){
        istringstream in(row);
        string s;char q;
        in>>s>>q;
        assert(in&&q>='A'&&q<='F');
        TM m(s);bool ok;
        if(!mode){
            array<int,6> p;
            for(auto& x:p)in>>x;
            assert(in);
            ok=hist::attempt(m,q,p,cap);
        }else ok=hist::solve(m,q,mode,cap);
        ++total;n+=ok;
    }
    cerr<<"history "<<n<<" / "<<total<<"\n";
}
