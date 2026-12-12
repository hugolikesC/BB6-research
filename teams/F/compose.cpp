// Invert compound increment rules. Variable right sweep, arbitrary
// local timing, no condition on the reset if mode==0. See COMPOSE.md.
#include "core.hpp"
#ifdef NDEBUG
#error enable assertions
#endif
namespace compound {
constexpr int Q=1,V=4;
int bits(const string& s){
    int b=0;
    for(int j=int(s.size())-1;j>=0;--j){assert(s[j]=='0'||s[j]=='1');b=2*b+s[j]-'0';}
    return b;
}
u64 power(int a,int k){u64 n=1;for(int i=0;i<k;i++)n*=a;return n;}
struct Job{
    int b,w,p,q,target,exit,dest,cap;
    Job(string s,int at,int name,string goal,bool right,int final):b(bits(s)),w(int(s.size())),p(at),q(name),
        target(bits(goal)),exit(right?w:-1),dest(final),cap(6*w*(1<<w)){
        assert(s.size()==goal.size()&&w<21&&p>=0&&p<w);
    }
};
struct Search{
    vector<Job> job;
    TM m;
    u64 nodes=0,patterns=0,mass=0,any=0,partial[13]={};
    int peak[8]={};
    int k,mode;
    void step(int used,int names,int mult){
        ++nodes;
        int slot[8],allow[8],cost[8],n=0;
        for(int l=0;l<int(job.size());++l){
            auto a=job[l];int p=a.p,q=a.q,b=a.b,x=p,y=q,z=b;
            for(int t=0;;){
                if(p<0||p>=a.w){
                    if(p!=a.exit||q!=a.dest||b!=a.target)return;
                    cost[l]=t;break;
                }
                if(t>=a.cap)return;
                int id=2*q+(b>>p&1),e=m.e[id];
                if(e==undef){
                    if(used==11)return;
                    int ok=0xffffff;
                    if(!p||p==a.w-1){
                        bool right=p>0;
                        ok=right?0x333333:0xcccccc;
                        if((a.exit<0)==!right&&((b^a.target)&~(1<<p))==0)
                            ok|=1<<(4*a.dest+2*int(right)+(a.target>>p&1));
                    }
                    int i=0;while(i<n&&slot[i]!=id)++i;
                    if(i==n)slot[n]=id,allow[n++]=ok;
                    else allow[i]&=ok;
                    if(!allow[i])return;
                    break;
                }
                b=(b&~(1<<p))|((e&1)<<p);p+=(e&2)?1:-1;q=e/4;++t;
                if(p==x&&q==y&&b==z)return;
                if(!(t&(t-1)))x=p,y=q,z=b;
            }
        }
        if(!n){
            int f=12-used;
            ++patterns;any+=mult;
            ++partial[f];mass+=mult*(power(25,f)-power(24,f));
            for(int i=0;i<int(job.size());i++)peak[i]=max(peak[i],cost[i]);
            cout<<m.str()<<" B E "<<mult<<" "<<f<<" "<<cost[0]<<" "<<cost[1]<<" "<<cost[3]<<"\n";
            return;
        }
        int i=0;
        for(int j=1;j<n;j++)
            if(__builtin_popcount(unsigned(allow[j]))<__builtin_popcount(unsigned(allow[i])))i=j;
        int fresh=(~names)&63,legal=names|(fresh&-fresh);
        for(int a=allow[i];a;a&=a-1){
            int e=__builtin_ctz(unsigned(a)),u=1<<(e/4);
            if(!(legal&u))continue;
            m.e[slot[i]]=e;
            step(used+1,names|u,mult*((names&u)?1:__builtin_popcount(unsigned(fresh))));
        }
        m.e[slot[i]]=undef;
    }
    void run(const string& d,int opt){
        mode=opt;k=int(d.size());
        assert(k>=1&&k<=9&&mode>=0&&mode<=1);
        string u(k,'1');assert(u!=d);
        m.e[2*Q+1]=4*Q+3;
        job.emplace_back("10",1,Q,"01",false,Q);
        job.emplace_back("110",1,V,"101",true,Q);
        job.emplace_back("1"+u,1,V,d+"1",true,V);
        job.emplace_back(d+"010",k-1,Q,u+"101",true,Q);
        job.emplace_back(d+"0"+u,k-1,Q,u+d+"1",true,V);
        if(mode){
            job.emplace_back("11101",1,V,"10001",true,Q);
            job.emplace_back(d+"01101",k-1,Q,u+"10001",true,Q);
        }
        step(1,(1<<Q)|(1<<V),1);
        cerr<<"digit "<<d<<" mode "<<mode<<" nodes "<<nodes<<" masks "<<patterns
            <<" labelled "<<any<<" count "<<mass<<" peaks";
        for(int i=0;i<int(job.size());i++)cerr<<" "<<peak[i];
        cerr<<" byhole";
        for(int i=1;i<=12;i++)if(partial[i])cerr<<" "<<i<<"="<<partial[i];
        cerr<<endl;
    }
};
}
int main(int argc,char**argv){
    assert(argc==3);
    compound::Search s;s.run(argv[1],stoi(argv[2]));
}
