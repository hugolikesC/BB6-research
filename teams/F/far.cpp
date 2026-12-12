#include "core.hpp"
struct Far {
    u64 go[62][2]={};
    int d[24]={};
    TM m; int state,n;
    bool avoids() {
        u64 seen=u64(1)<<state;
        while (true) {
            if(seen&(u64(1)<<(6*n)))return false;
            u64 next=seen;
            for (u64 q=seen;q;q&=q-1)next|=go[__builtin_ctzll(q)][0];
            if(seen==next)return true;
            seen=next;
        }
    }
    bool prove() {
        assert(n>=1&&n<=10);
        int HN=6*n;
        go[HN][0]=go[HN][1]=u64(1)<<HN;
        int t[12],len=0;
        for (int j=0;j<12;++j){
            int a=m.e[j];
            if(a<H && !(a&2))t[len++]=j;
            for(int i=0;i<n;i++)
                go[6*i+j/2][j%2]=(a>=H)?u64(1)<<HN:(a&2)?u64(1)<<(6*d[2*i+(a&1)]+a/4):0;
        }
        while(true) {
            bool changed=false;
            for(int k=0;k<len;k++){
                int j=t[k],a=m.e[j];
                for(int i=0;i<2*n;i++){
                    u64& x=go[6*d[i]+j/2][j%2];
                    u64 p=go[6*(i/2)+a/4][i%2],y=x;
                    while(p){y|=go[__builtin_ctzll(p)][a&1];p&=p-1;}
                    changed|=(x!=y);x=y;
                }
            }
            if(!avoids())return false;
            if(!changed)return true;
        }
    }
    bool find(int i,int next) {
        if(i==n*2)return next==n&&prove();
        if(i>=next*2 || next+n*2-i<n)return false;
        for(int v=0;v<n&&v<=next;v++){
            d[i]=v;
            if(find(i+1,max(next,v+1)))return true;
        }
        return false;
    }
    bool search(const TM&table,int st,int K,string& certificate){
        state=st;
        for(n=1;n<=K;n++)for(int mirror=0;mirror<=1;mirror++){
            m=table;
            if (mirror)for(auto& x:m.e)if(x<H)x^=2;
            if(find(1,1)) {
                certificate=mirror?"R":"L";
                for(int i=0;i<2*n;i++)certificate+='0'+d[i];
                return true;
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    Far f;
    string row;
    int k=(argc>1?stoi(argv[1]):5);
    int n=0;
    while(getline(cin,row)) {
        TM m(row.substr(0,41));
        int st=row[42]-'A';
        string cert;
        if(f.search(m,st,k,cert)){cout<<m.str()<<" "<<row[42]<<" "<<cert<<endl;n++;}
    }
    cerr<<"solved "<<n<<"\n";
}
