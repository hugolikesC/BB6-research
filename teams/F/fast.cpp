// Any width. Assume only that R's pass on beta 1^k and the turn on v0
// take the minimum possible time. L's two-cell shift may take any time.
// For the proof k<=12 see RESULT.md. Encoding of a bit string is LSB first.
#include "core.hpp"
struct Fast {
    TM m;
    int R=2,L,limit;
    int width,mask,mark,digit,turn;
    int named,nrules=0,mult=1;
    u64 nodes=0,patterns=0,weight=0,shortest=0;
    u64 counts[13][13] = {};
    int longest[13]={};
    int tail=0;
    static u64 power(int a,int k){u64 v=1;while(k--)v*=a;return v;}
    template<class F> void choose(int slot,int options,F next) {
        ++nodes;
        if(m.e[slot]!=undef){
            if(options&(1<<m.e[slot]))next(int(m.e[slot]));
            return;
        }
        if(nrules==11)return;
        int u=(~named)&63;
        int n=__builtin_popcount(unsigned(u));
        int legal=named|(u&-u);
        int saved=mult,prev=named;
        ++nrules;
        for(;options;options&=options-1){
            int e=__builtin_ctz(unsigned(options)),name=1<<(e/4);
            if(!(name&legal))continue;
            if(!(prev&name))mult=saved*n;
            named=prev|name;
            m.e[slot]=e;
            next(e);
            mult=saved;named=prev;
        }
        m.e[slot]=undef;
        --nrules;
    }
    void found(int steps) {
        int f=12-nrules;
        u64 w=mult*(power(25,f)-power(24,f));
        ++patterns;++counts[width][f];weight+=w;
        if(steps==3)shortest+=w;
        longest[width]=max(longest[width],steps);
        cout<<m.str()<<" "<<char('A'+L)<<" "<<char('A'+R)<<" "<<mult<<" "<<f<<" "<<steps<<" "<<width<<" "<<2*(width-turn)<<"\n";
    }
    void left(int q,int p,int bits,int steps,u64 visited) {
        if(p<0||p>1){
            if(p==-1&&bits==2&&q==L)found(steps);
            return;
        }
        int index=8*q+4*p+bits;
        if(visited>>index&1)return;
        visited|=u64(1)<<index;
        // Enter the other cell, or perform the exact final left exit.
        int ops=p?0x333333:0xcccccc;
        if(p==0&&(bits&2))ops|=1<<(4*L);
        choose(2*q+((bits>>p)&1),ops,[&](int e){
            left(e/4,p+((e&2)?1:-1),(bits&~(1<<p))|((e&1)<<p),steps+1,visited);
        });
    }
    void flip(int q,int p,int bits,bool back){
        if(p==width+1){
            assert(q==R&&bits==(mask|(mark<<width)));
            left(L,0,1,0,0);return;
        }
        if(p==turn)back=false;
        int ops=back?0x333333:(p==width?1<<(4*R+2+mark):0x888888);
        choose(q*2+((bits>>p)&1),ops,[&](int e){
            flip(e/4,p+(back?-1:1),(bits&~(1<<p))|((e&1)<<p),back);
        });
    }
    void forward(int q,int p,int out){
        if(p==width){
            if(q!=R||out==mask)return;
            mark=out>>(width-1);
            digit=((out<<1)&mask)+mark;
            turn=__builtin_ctz(unsigned(mask^digit));
            flip(L,width-1,digit,true);
            return;
        }
        // All rightward transitions must be on a single directed cycle
        // containing R. At the last step the destination is prescribed.
        int ops=p+1==width?(12<<(4*R)):0xcccccc;
        choose(q*2+1,ops,[&](int e){forward(e/4,p+1,out+((e&1)<<p));});
    }
    void run(int l,int top){
        L=l;limit=top;
        named=(1<<R)|(1<<L);
        for(width=1;width<=limit;width++){
            mask=(1<<width)-1;
            forward(R,0,0);
            assert(nrules==0&&mult==1&&named==((1<<R)|(1<<L)));
        }
        cerr<<char(65+L)<<"C nodes "<<nodes<<" patterns "<<patterns<<" with_halt "<<weight<<" unary_cost3 "<<shortest<<"\n";
        for(int k=1;k<=limit;k++){
            cerr<<"k "<<k<<" max_left "<<longest[k]<<" by_free";
            for(int i=1;i<=12;i++)if(counts[k][i])cerr<<" "<<i<<"="<<counts[k][i];
            cerr<<"\n";
        }
    }
};
int main(int argc,char**argv){
    int top=argc>1?stoi(argv[1]):12;
    assert(top>=1&&top<=12);
    for(int l:{4,2}){Fast x;x.run(l,top);}
}
