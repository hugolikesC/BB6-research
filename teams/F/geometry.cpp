// Enumerate *without* any end/reset tests. The only hypotheses are the
// three short tape rewrites of a single digit with touches confined to its
// indicated interval. All times are allowed (pigeonhole bounds).
#include "core.hpp"
struct Geometry{
    int left,right=2,width,headBit,digit;
    int count,root;
    u64 sizes[13]={},classes[13]={},named[13]={},nodes=0,full=0;
    int maxcost[3]={};
    TM t;
    static u64 power(int n,int k){u64 a=1;while(k--)a*=n;return a;}
    struct Job {int width,dst,exit,bits;};
    struct Head {int p,q,b;};
    Job goal[3];
    Head initial[3];
    static int score(int mask){return __builtin_popcount(unsigned(mask));}
    // Re-evaluate all jobs from scratch and intersect the immediate action
    // restrictions when several need the same currently unfilled slot.
    void solve(int n,int names,int mult){
        ++nodes;
        int boundary[3],mask[3],m=0,cost[3];
        for(int j=0;j<3;++j) {
            auto [len,dst,exit,bits]=goal[j];
            auto [p,q,b]=initial[j];
            int k=0;
            for(;;) {
                if(p<0||p>=len){
                    if(p!=exit||q!=dst||b!=bits)return;
                    cost[j]=k;break;
                }
                if(k>=6*len*(1<<len))return;
                int slot=q*2+((b>>p)&1),e=t.e[slot];
                if(e==undef){
                    if(n==11)return; // no slot left for an actual halt
                    // interior move, or an exactly matching final move
                    int allowed=0xffffff;
                    if(p==0||p==len-1){
                        int side=p==0?0:2;
                        allowed=side?0x333333:0xcccccc;
                        if(exit==(p==0?-1:len)&&((b^bits)&~(1<<p))==0)
                            allowed|=1<<(dst*4+side+((bits>>p)&1));
                    }
                    int u=0;while(u<m&&boundary[u]!=slot)u++;
                    if(u==m){boundary[m]=slot;mask[m++]=allowed;}
                    else mask[u]&=allowed;
                    if(!mask[u])return;
                    break;
                }
                ++k;
                b=(b&~(1<<p))|((e&1)<<p);p+=(e&2)?1:-1;q=e/4;
            }
        }
        if(m==0){
            int f=12-n;u64 ways=power(25,f)-power(24,f);
            sizes[f]+=ways*mult;classes[f]++;named[f]+=mult;
            full+=ways*mult;
            for(int j=0;j<3;j++)maxcost[j]=max(maxcost[j],cost[j]);
            cout<<t.str()<<" "<<char(65+left)<<" "<<char(65+right)<<" "<<mult<<" "<<f<<" "<<cost[0]<<" "<<cost[1]<<" "<<cost[2]<<"\n";
            return;
        }
        int r=0;for(int i=1;i<m;i++)if(score(mask[i])<score(mask[r]))r=i;
        int unused=(~names)&63;
        int reachable=names|(unused&-unused);
        int ix=boundary[r];
        for(int s=mask[r];s;s&=s-1){
            int a=__builtin_ctz(unsigned(s)),dest=1<<(a/4);
            if(!(reachable&dest))continue;
            t.e[ix]=a;
            solve(n+1,names|dest,mult*((names&dest)?1:score(unused)));
        }
        t.e[ix]=undef;
    }
    void start(int l,string word,int mark){
        left=l;width=int(word.size());headBit=mark;digit=0;
        assert(width>=1&&width<=10);
        for(int j=0;j<width;j++)digit+=(word[j]=='1')<<j;
        int u=(1<<width)-1;
        assert(u!=digit&&(mark==0||mark==1));
        initial[0]={0,left,1};goal[0]={2,left,-1,2};
        initial[1]={1,right,mark+2*u};goal[1]={width+1,right,width+1,digit+(mark<<width)};
        initial[2]={width-1,left,digit};goal[2]={width+1,right,width+1,u+(mark<<width)};
        solve(0,(1<<left)|(1<<right),1);
        cerr<<char(65+left)<<char(65+right)<<" "<<word<<" beta="<<mark<<" nodes="<<nodes<<" with_halt="<<full<<" costs="<<maxcost[0]<<" "<<maxcost[1]<<" "<<maxcost[2]<<"\n";
        for(int j=0;j<13;j++) if(sizes[j])cerr<<"free="<<j<<" partial="<<classes[j]<<" named="<<named[j]<<" with_halt="<<sizes[j]<<"\n";
    }
};
int main(int argc,char**argv) {
    string word=argc>=2?argv[1]:"100";int mark=argc>=3?stoi(argv[2]):1;
    for(int l:{4,2}){
        Geometry g;g.start(l,word,mark);
    }
}
