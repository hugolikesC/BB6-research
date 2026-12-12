// A two-stack regular invariant search inspired by the block CPS/LRU decider in BusyCoq.
// Can start after any exact prefix with an independently chosen block alignment.
#include "core.hpp"
#include <deque>
#include <sstream>
#include <tuple>
struct Exit {int code,word;}; // -1 halt, -2 a closed loop INSIDE the block
struct Macro {
    int w,sz; TM m;
    vector<Exit> memo;
    Macro(const TM& M,int k):w(k),sz(1<<w),m(M),memo(sz*12,Exit{-3,0}){}
    int encode(u64 value) {return int(value);}
    Exit walk(int code,int b){
        int idx=code*sz+b;
        if(memo[idx].code!=-3)return memo[idx];
        int q=code>>1, p=code&1?0:w-1;
        for(int n=0;n<=6*w*sz;n++){
            int e=m.e[q*2+((b>>p)&1)];
            if(e>=H)return memo[idx]={-1,0};
            b=(b&~(1<<p))|((e&1)<<p);p+=(e&2)?1:-1;q=e/4;
            if(p<0||p>=w)return memo[idx]={2*q+(p>=w),b};
        }
        return memo[idx]={-2,0};
    }
};
struct Bounds{};
struct LRU {
    int far,near,mid,count,bound;
    // Stack labels start with the first 'far' blocks after the infinite zeros
    // in push order, then an exact near list and a bounded recency list.
    string push(string s,int x)const{
        if(s.empty()&&!x)return s;
        if(far<0){ // RWL: cap=-far, period=near, nearest=mid, outer=count-1
            if(!s.empty() && static_cast<u8>(s[0])==x){
                s[1]=char(min(int(s[1])+1,-far)); s[2]=char((s[2]+1)%near);
            }else {
                s.insert(s.begin(),{char(x),char(1),char(1%near)});
                if(int(s.size())>3*(mid+count-1))s.erase(3*mid,3);
            }
            return s;
        }
        if(int(s.size())<far){s+=char(x);return s;}
        s.insert(s.begin()+far,char(x));
        int t=far+near;
        if(int(s.size())>t){
            int n=0;
            for(int i=t+1;i<int(s.size());i++)if(s[i]==s[t]&&++n==count){
                s.erase(i,1);break;
            }
        }
        if(int(s.size())>t+mid)s.resize(t+mid);
        return s;
    }
    struct C {int l,z,r;};
    struct E {int from,sym;};
    struct Node {string label;vector<E> in;vector<C> pops;};
    struct Pending{C c;E e;};
    struct Stk {
        const LRU& cfg;
        vector<Node> nodes;
        unordered_map<string,int> index;
        unordered_map<int,int> transitions;
        vector<Pending>& todo;
        Stk(const LRU& a,vector<Pending>& t):cfg(a),todo(t){
            nodes.push_back({"",{},{}});
            index[""]=0;
            push(0,0);
        }
        int push(int i,int x) {
            int key=i*256+x;
            if(auto it=transitions.find(key);it!=transitions.end())return it->second;
            auto y=cfg.push(nodes[i].label,x);
            auto pair=index.emplace(y,int(nodes.size()));
            if(pair.second)nodes.push_back({y,{},{}});
            int j=pair.first->second;
            transitions[key]=j;
            nodes[j].in.push_back({i,x});
            for(auto c:nodes[j].pops)todo.push_back({c,{i,x}});
            return j;
        }
        void pop(int i,const C&c) {
            nodes[i].pops.push_back(c);
            for(auto e:nodes[i].in)todo.push_back({c,e});
        }
    };
    int cells=0,arcs=0;
    template<class Engine> bool prove(Engine& mac,int q0,int start,bool dir){
        assert(1<=mac.w&&mac.w<=64&&count>0);
        vector<Pending> todo;
        Stk left(*this,todo),right(*this,todo);
        unordered_set<u64> encountered;
        auto add=[&](C c){
            u64 key=(u64(c.l)<<32)|(u64(c.r)<<4)|c.z;
            if(!encountered.insert(key).second)return;
            if(c.z&1)right.pop(c.r,c); else left.pop(c.l,c);
        };
        int q=q0,p=0,u=0,v=0;
        vector<int> tape(2*start+19);int* a=tape.data()+start+9;
        for(int t=0;t<start;t++){
            int e=mac.m.e[2*q+a[p]];
            if(e>=H)return false;
            a[p]=e&1;q=e/4;p+=(e&2)?1:-1;
        }
        int cut=dir?p:p+1;
        auto block=[&](int x){
            u64 b=0;
            for(int i=0;i<mac.w;i++)if(abs(x+i)<=start)b|=u64(a[x+i])<<i;
            return mac.encode(b);
        };
        for(int i=(cut+start+mac.w-1)/mac.w;i>=1;i--)u=left.push(u,block(cut-i*mac.w));
        for(int i=(start-cut+mac.w)/mac.w-1;i>=0;i--)v=right.push(v,block(cut+i*mac.w));
        add({u,q*2+dir,v});
        size_t n=0;
        while(!todo.empty()){
            if(int(encountered.size())>bound||int(++n)>bound*12 ||int(todo.size())>bound*4)return false;
            auto [c,e]=todo.back();todo.pop_back();
            auto f=mac.walk(c.z,e.sym);
            if(f.code==-1)return false;
            if(f.code==-2)continue;
            if(c.z&1)c.r=e.from;else c.l=e.from;
            if(f.code&1)c.l=left.push(c.l,f.word);else c.r=right.push(c.r,f.word);
            c.z=f.code;add(c);
        }
        cells=int(encountered.size());arcs=int(n);
        return true;
    }
};

#ifndef LRU_ONLY
bool solve(const TM&m,int root,string& out,int depth){
    const vector<int> W={3,2,1,4,5,6,7,8};
    if(depth<0){
        for(int w:W){
            if((depth==-1 && w>3)||(depth==-2&&w>5))continue;
            Macro mac(m,w);
            for(auto v:vector<array<int,4>>{{2,3,4,1},{2,1,4,1},{2,2,4,1},{2,3,4,2},{2,1,4,2},{2,2,4,2},{1,3,5,1},{1,2,5,1},{1,1,6,1},{3,1,3,2},{3,3,3,2},{1,3,3,3},{1,1,3,3},{1,2,3,3}}){
                for(int oi=0;oi<=1+(depth<=-2?w:0);oi++)for(bool dir:{true,false}){
                    int start=oi==0?1001:(oi==1?0:99+oi);
                    LRU cfg{-v[0],v[1],v[2],v[3],depth==-1?6000:depth==-2?30000:100000};
                    if(cfg.prove(mac,root,start,dir)){
                        ostringstream os;
                        os<<w<<" "<<start<<" "<<int(dir)<<" "<<cfg.far<<" "<<cfg.near<<" "<<cfg.mid<<" "<<cfg.count<<" "<<cfg.cells<<" "<<cfg.arcs;
                        out=os.str();return true;
                    }
                }
            }
        }
        return false;
    }
    for(int phase=0;phase<=depth;phase++)for(int w:W) {
        if(w>3+2*phase&&phase<=2)continue;
        Macro mac(m,w);
        vector<array<int,4>> settings;
        if(phase==0)settings={{1,2,4,1},{0,2,3,1},{1,1,7,1},{2,1,9,1},{2,2,5,1},{1,2,5,2},{0,4,0,1}};
        if(phase==1)settings={{1,2,4,1},{0,3,6,1},{1,1,8,1},{2,1,9,1},{2,2,5,1},{1,3,6,2},{2,4,0,1},{1,1,12,2},{2,2,9,2},{4,2,6,1}};
        if(phase>=2)for(int far:{0,1,2,3,4})for(int near:{0,1,2,3,4})for(int count:{1,2})settings.push_back({far,near,9,count});
        vector<int> offsets={0,1001,512,43,100,800,192,66,63,26,15,32};
        for(int oi=0;oi<(phase==0?2:phase==1?w+1:int(offsets.size()));oi++)for(bool dir:{true,false}){
            if((phase==0&&oi==0&&!dir)||(phase==1&&oi>0&&!dir))continue;
            int start=phase==1?(oi?99+oi:0):offsets[oi];
            for(auto s:settings){
                LRU cfg{s[0],s[1],s[2],s[3],phase==0?1200:phase==1?3000:10000};
                if(cfg.prove(mac,root,start,dir)){
                    ostringstream os;os<<w<<" "<<start<<" "<<int(dir);
                    for(int x:s)os<<" "<<x;
                    os<<" "<<cfg.cells<<" "<<cfg.arcs;
                    out=os.str();return true;
                }
            }
        }
    }
    return false;
}
int main(int argc,char**argv){
    string row;int n=0,h=0,depth=argc>1?stoi(argv[1]):0;
    while(getline(cin,row)){
        TM m(row.substr(0,41));int root=row[42]-'A';
        string cert;
        if(solve(m,root,cert,depth)){
            cout<<m.str()<<" "<<row[42]<<" "<<cert<<endl;n++;
        }
        h++;
    }
    cerr<<"blocks "<<n<<" / "<<h<<"\n";
}

#endif
