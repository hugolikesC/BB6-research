// Exact stack sweeps for lines 136, 472 and 481. C++17 with __int128.
// See README.md for the rule proof. Rejects on the first unknown pattern.
#include <cstdint>
#include <string>
#include <list>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <chrono>
#include <algorithm>
#include <limits>
using std::string;
using I=std::int64_t;
using Time=__uint128_t;
constexpr I cap=I(1)<<56;
void need(bool ok,const char* msg){if(!ok) throw std::domain_error(msg);}
string dec(Time x) {
    string out;
    do {out+=char('0'+x%10);x/=10;}while(x);
    std::reverse(out.begin(),out.end());
    return out;
}
struct Run { I k,n; };
struct Word {
    // RLE of a nonempty list of positive integers, plus length and sum.
    std::list<Run> r;
    I n=0,s=0;
    explicit Word(I k=0,I m=1){if(k)push(k,m);}
    void push(I k,I m=1,bool front=false){
        need(k>0 && m>0 && Time(k)*m+Time(s)<cap,"word capacity");
        n+=m; s+=k*m;
        if(!r.empty()){
            auto &b=front?r.front():r.back();
            if(b.k==k){b.n+=m;return;}
        }
        if(front)r.push_front({k,m});else r.push_back({k,m});
    }
    I pop(bool front=false) {
        need(n>0,"empty word");
        auto &v=front?r.front():r.back();
        I k=v.k;--n;s-=k;
        if(!--v.n){if(front)r.pop_front();else r.pop_back();}
        return k;
    }
    void join(Word b){
        need(s+b.s<cap,"splice capacity");
        n+=b.n;s+=b.s;
        if(!r.empty() && !b.r.empty() && r.back().k==b.r.front().k){
            r.back().n+=b.r.front().n;
            b.r.pop_front();
        }
        r.splice(r.end(),b.r);
    }
};
// An ordinary word is read from left to right in physical tape order.
// A special left item stores (a,g). A special right item stores a count of
// tokens Y_0 if positive and a single 00 marker if negative.
struct Item {
    Word w;
    I a=0,g=0;
    explicit Item(Word x):w(std::move(x)){}
    explicit Item(I x,I y=0):a(x),g(y){}
};
struct Sweep {
    std::deque<Item> L,R;
    I p=0,n=0,batched=0,marker2=0;
    Time t=0;
    explicit Sweep(I id){
        if(id==136){t=10;zeros(1);}
        else if(id==472){t=13;p=1;zeros(2);}
        else if(id==481){t=15;p=1;zeros(3);}
        else throw std::invalid_argument("line must be 136, 472 or 481");
        group(3,2);
    }
    void advance(Time dt,I dx) {
        need(dt<(Time(1)<<126)-t && dx>-cap && dx<cap,"time or displacement capacity");
        t+=dt;p+=dx;
        need(p>-cap && p<cap,"position capacity");
    }
    void left(Word v) {
        if(!v.n)return;
        if(L.empty() || !L.back().w.n)L.emplace_back(std::move(v));
        else L.back().w.join(std::move(v));
    }
    void group(I a,I g) {
        need(a>=0 && a<cap && (g==1||g==2),"left group");
        if(g==2 && a%2==1) {
            if(!L.empty()&&L.back().w.n)L.back().w.push((a+1)/2);
            else L.emplace_back(Word((a+1)/2));
        } else L.emplace_back(a,g);
    }
    std::pair<I,I> ungroup(){
        if(L.empty())return {0,2};
        auto &v=L.back();
        if(v.w.n){
            I a=2*v.w.pop()-1;
            if(!v.w.n)L.pop_back();
            need(a<cap,"group capacity");
            return {a,2};
        }
        auto out=std::make_pair(v.a,v.g);
        L.pop_back();
        return out;
    }
    void right(Word v){
        if(!v.n)return;
        if(!R.empty() && R.front().w.n){
            v.join(std::move(R.front().w)); R.pop_front();
        }
        R.emplace_front(std::move(v));
    }
    void zeros(I m){
        if(!m)return;
        need(m>0 && m<cap,"zero capacity");
        if(!R.empty() && R.front().a>0){
            need(R.front().a+m<cap,"merged zero capacity");
            R.front().a+=m;
        }else R.emplace_front(m);
    }
    void put(I k,I m=1){
        need(k>=-1 && k<cap,"token capacity");
        if(k==-1)R.emplace_front(-1);
        else if(k==0)zeros(m);
        else if(!R.empty() && R.front().w.n)R.front().w.push(k,m,true);
        else R.emplace_front(Word(k,m));
    }
    I peek()const{
        need(!R.empty(),"empty right");
        const auto &v=R.front();
        return v.w.n?v.w.r.front().k:v.a<0?-1:0;
    }
    I get(){
        I k=peek();
        auto &v=R.front();
        if(k==0){if(!--v.a)R.pop_front();}
        else if(k<0)R.pop_front();
        else {v.w.pop(true); if(!v.w.n)R.pop_front();}
        return k;
    }
    // A complete round trip over arbitrary positive tokens. Only the two
    // ends of the sequence change. All intervening positions are untouched.
    I batch(I max_steps) {
        if(L.size()!=1 || L.back().w.n!=1 || L.back().w.s!=2 || R.empty())return 0;
        auto i=R.front().w.n?1u:0u;
        if(R.size()<=i || R[i].a<3)return 0;
        I m=std::min(max_steps,R[i].a/3);
        I s=R.front().w.s;
        advance(Time(m)*(12*Time(s)+19+12*Time(m-1)),-3*m);
        R[i].a-=3*m;
        if(!R[i].a){
            if(i==0)R.pop_front();
            else{
                Word a=std::move(R.front().w);R.pop_front();R.pop_front();right(std::move(a));
            }
        }
        put(1,2*m);n+=m;batched+=m;
        return m;
    }
    void turn(){
        bool pending=false;
        for(;;){
            auto [a,g]=ungroup();
            need(a>0,"missing D group");
            if(R.empty()){
                advance(a+10,-a-2);
                zeros(a+2);
                if(g==2)L.emplace_back(0,1);
                break;
            }
            if(R.front().w.n){
                need(a>=3,"small D left");
                Word v=std::move(R.front().w); R.pop_front();
                advance(5*Time(v.n)+2*Time(v.s),v.n+2*v.s);
                I k=v.pop();
                group(a-2,g);
                left(std::move(v));
                group(2*k+1,2);
                continue;
            }
            I k=get();
            if(k==-1){
                need(get()==0,"marker misses zero");
                I h=get();
                if(h==0){need(!R.empty() && peek()>=0,"short marker 0011");advance(12,4);++marker2;}
                else{
                    need(h==1 && peek()>=0,"marker not followed by 1,k");
                    advance(14,4);put(get()+1);
                }
                group(a+4,g);continue;
            }
            need(k==0,"token mismatch");
            if(R.empty()){
                need(a>=2,"terminal left");
                advance(19,1);group(a+1,g);zeros(3);continue;
            }
            if(peek()>=0){
                advance(1,-1);group(a,g);
                I h=get();
                need(h<=1,"unhandled 11(01)^k junction");
                pending=h==1; break;
            }
            need(a>=3,"marker left");
            advance(5,1);group(a-2,g);group(1,2);
        }
        for(;;){
            if(!pending && !L.empty() && L.back().w.n && !R.empty() && peek()==1){
                Word v=std::move(L.back().w); L.pop_back();
                advance(10*Time(v.s)-5*Time(v.n),-2*v.s-v.n);
                get();right(std::move(v));put(1);continue;
            }
            auto [a,g]=ungroup();
            I b=a/2;
            advance(10*Time(b),-2*b);
            if(b){
                if(pending){put(0);put(-1);put(b-1);pending=false;}
                else if(R.empty())put(b-1);
                else {need(peek()>=0,"unaligned marker");put(get()+b);}
            }
            need(!pending,"pending at stop");
            if(a%2==0){
                advance(3,3);
                if(g==2 || L.empty())group(3,L.empty()?2:1);
                else {auto [h,y]=ungroup();group(h+3,y);}
                break;
            }
            I h=0;
            if(g==1 && !L.empty()){
                auto prev=ungroup(); h=prev.first;
                if(prev.second==2 && !L.empty())L.emplace_back(0,1);
            }
            advance(h+5,-h-3);put(1);zeros(h);
        }
        ++n;
    }
    void run(I target,bool enabled=true){
        need(target>=n && target<cap,"turn capacity");
        while(n<target)if(!enabled || !batch(target-n))turn();
    }
    Time marks()const{
        Time total=0;
        for(auto &x:L)total+=x.w.n?2*x.w.s-x.w.n:x.a;
        for(auto &x:R)total+=x.w.n?x.w.s+x.w.n:std::max(I(0),x.a);
        return total;
    }
    void emit()const{
        need(marks()<=10000000,"tape display too large");
        string l,r;
        for(auto it=L.rbegin();it!=L.rend();++it){
            if(!it->w.n){l.append(it->a,'1');l.append(it->g,'0');}
            else for(auto j=it->w.r.rbegin();j!=it->w.r.rend();++j)
                for(I i=0;i<j->n;i++){l.append(2*j->k-1,'1');l+="00";}
        }
        for(auto &v:R){
            if(!v.w.n){if(v.a<0)r+="00";else r.append(v.a,'1');}
            else for(auto [k,m]:v.w.r)for(I i=0;i<m;i++){
                for(I j=0;j<k;j++)r+="10";
                r+='1';
            }
        }
        while(!l.empty() && l.back()=='0')l.pop_back();
        while(!r.empty() && r.back()=='0')r.pop_back();
        std::cout<<n<<' '<<dec(t)<<' '<<p<<' '<<l<<' '<<r<<'\n';
    }
};
#ifndef BELL136_LIBRARY
int main(int argc,char**argv){
    try{
        need(argc>=3,"usage: fast LINE TURNS [tape|trace|unbatched|sample]");
        I id=std::stoll(argv[1]),n=std::stoll(argv[2]);Sweep s(id);
        string mode=argc>3?argv[3]:"";
        auto start=std::chrono::steady_clock::now();
        if(mode=="trace" || mode=="sample"){
            s.emit();
            while(s.n<n){if(mode=="trace"||!s.batch(n-s.n))s.turn();s.emit();}
        }else{
            s.run(n,mode!="unbatched");
            if(mode=="tape")s.emit();
            else std::cout<<id<<" turns="<<s.n<<" steps="<<dec(s.t)<<" head="<<s.p
                <<" marks="<<dec(s.marks())<<" marker2="<<s.marker2<<" batched="<<s.batched<<"\n";
        }
        auto end=std::chrono::steady_clock::now();
        std::cerr<<"Elapsed seconds "<<std::chrono::duration<double>(end-start).count()<<'\n';
    }catch(const std::exception& e){
        std::cerr<<"INCONCLUSIVE: "<<e.what()<<'\n';return 2;
    }
}
#endif
