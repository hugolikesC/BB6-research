// Try larger block widths by interning the symbols encountered. Overflow
// of the byte alphabet or simulation cap means a failed certificate search.
#define LRU_ONLY
#include "blocks.cpp"
struct Wide {
    const TM& m;
    int w;
    vector<u64> code;
    unordered_map<u64,int> ids;
    Exit memo[12][256];
    Wide(const TM& m,int n):m(m),w(n){
        assert(w>=1&&w<=64);
        encode(0);
    }
    int encode(u64 b){
        auto [it,added]=ids.emplace(b,int(ids.size()));
        if(added){
            if(code.size()==256)throw Bounds{};
            code.push_back(b);
            for(int a=0;a<12;a++)memo[a][it->second].code=-3;
        }
        return it->second;
    }
    Exit walk(int qd,int idx){
        auto& v=memo[qd][idx];if(v.code!=-3)return v;
        int p=qd&1?0:w-1,q=qd/2;
        u64 b=code[idx];
        for(int i=0;i<8192;i++){
            int e=m.e[2*q+((b>>p)&1)];
            if(e>=H)return v={-1,0};
            b=(b&~(u64(1)<<p))|(u64(e&1)<<p);q=e/4;p+=(e&2)?1:-1;
            if(p<0||p>=w)return v={q*2+(p>=w),encode(b)};
        }
        return v={-1,0};
    }
};
bool attempt(const TM& m,int state,int w,int start,int dir,int f,int n,int r,int count,int cap){
    try{
        Wide mac(m,w);
        LRU cfg{f,n,r,count,cap};
        if(cfg.prove(mac,state,start,dir)){
            cout<<m.str()<<" "<<char(65+state)<<" "<<w<<" "<<start<<" "<<dir<<" "<<f<<" "<<n<<" "<<r<<" "<<count<<" "<<cfg.cells<<" "<<cfg.arcs<<endl;
            return true;
        }
    }catch(Bounds&){}
    return false;
}
bool wide(const TM& m,int q,int mode,int cap){
    vector<int> widths={12,10,7,8,6,9,4,3,5,2,1,14,16,18,20,22,24,11,13,15,17,19,21,23,25,26,27,28,30,32,33,36,40,42,48};
    vector<array<int,4>> cfg;
    if(mode==1)cfg={{0,1,2,1},{0,1,3,1},{0,0,2,1},{1,1,3,1},{0,2,3,1},{1,2,5,1},{0,1,5,1},{2,1,2,1},{0,3,2,1},{0,1,3,2}};
    if(mode==2)cfg={{-2,1,2,1},{-2,2,2,1},{-2,3,2,1},{-2,1,3,1},{-2,2,3,1},{-2,3,3,1},{-3,2,2,1},{-3,1,3,1},{-3,2,4,1},{-3,1,4,1}};
    if(mode==3)cfg={{-2,1,3,2},{-2,2,4,2},{-2,1,6,1},{-2,2,7,1},{-3,1,6,1},{-3,2,8,1},{-3,1,12,1},{-3,2,16,1}};
    if(mode==4)cfg={{0,1,2,1},{0,1,3,1},{1,1,4,1},{-2,1,3,1},{-2,2,3,1},{-3,1,3,1}};
    if(mode==5)cfg={{0,2,2,1},{0,2,3,1},{0,3,2,1},{0,2,4,1},{0,1,5,1},{1,2,3,1},{1,3,1,2},{2,1,4,1}};
    for(int w:widths){
        if(mode>=4&&w>16)continue;
        vector<int> starts={1001,0};
        if(mode>=4)for(int i=0;i<w;i++)starts.push_back(101+i);
        for(int t:starts)for(int d:{1,0})for(auto [f,n,r,c]:cfg)
            if(attempt(m,q,w,t,d,f,n,r,c,cap))return true;
    }
    return false;
}
int main(int argc,char**argv){
    int mode=argc>1?stoi(argv[1]):1;
    int cap=argc>2?stoi(argv[2]):5000;
    string row;
    while(getline(cin,row)){
        istringstream in(row);string s;char q;
        in>>s>>q;TM m(s);
        bool ok=false;
        if(mode==0){
            int w,t,d,f,n,r,c;
            in>>w>>t>>d>>f>>n>>r>>c;
            assert(in);
            ok=attempt(m,q-'A',w,t,d,f,n,r,c,cap)||attempt(m,q-'A',w,t,1-d,f,n,r,c,cap);
        }else ok=wide(m,q-'A',mode,cap);
        cerr<<s<<" "<<ok<<endl;
    }
}
