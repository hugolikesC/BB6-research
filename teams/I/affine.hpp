// Symbolic replay of a sequence of cursor shifts. Include after Run and Stack.
// Affine coefficients describe a whole episode with index i=0,1,... . Only
// a proved recurrence plus all the replay guards can justify a skip.
using Wide=__int128;
struct Form {
    Wide k=0,d=0;
    Wide at(Wide i) const { return k+d*i; }
    Form operator+(Form b) const { return {k+b.k,d+b.d}; }
    Form operator*(Wide b) const { return {k*b,d*b}; }
    Wide sum(Wide n) const { return n*(k+at(n-1))/2; }
};
constexpr int maxRuns=48, maxPeriod=4096;
struct Shape {
    Time epoch,jump;
    int q,side,size[2];
    Word w[2];
    Run tape[2][maxRuns];
    bool match(int state,int dir,const Word* a,const Stack* t) const {
        if (state!=q || side!=dir) return false;
        for (int j=0;j<2;++j) {
            if (a[j]!=w[j] || int(t[j].v.size())!=size[j]) return false;
            for (int i=0;i<size[j];++i)
                if (t[j].v[i].w!=tape[j][i].w) return false;
        }
        return true;
    }
    void set(Time e,Time index,int state,int dir,const Word* a,const Stack* t) {
        epoch=e; jump=index; q=state; side=dir;
        for (int j=0;j<2;++j) {
            size[j]=int(t[j].v.size()); w[j]=a[j];
            std::copy(t[j].v.begin(),t[j].v.end(),tape[j]);
        }
    }
};
struct AffineRun { Form n; Word w; };
struct Replay {
    struct Bounds { Form lo,hi; };
    std::vector<AffineRun> v[2];
    std::vector<Bounds> bounds;
    Form elapsed,cut;
    int mask;
    Wide count;
    static Form input(const Shape& prev,const Stack* tape,int j,int i) {
        Wide n=tape[j].v[i].n;
        return {n,n-prev.tape[j][i].n};
    }
    bool positive(Form n) {
        if (n.k<=0) return false;
        if (n.d<0) count=min(count,(n.k-1)/(-n.d)+1);
        return count>=2;
    }
    bool pop(int j,Word& front) {
        if (v[j].empty()) { front=0; return true; }
        auto& r=v[j].back();
        front=r.w;
        if (--r.n.k) return positive(r.n);
        if (r.n.d) return false;
        v[j].pop_back();
        return true;
    }
    void put(int j,Word w,Form n) {
        if (!v[j].empty() && v[j].back().w==w) {
            auto& r=v[j].back(); r.n=r.n+n;
        } else if (!v[j].empty() || w) v[j].push_back({n,w});
    }
    // Include all extrema of f(i) + cut.sum(i) for 0 <= i < count.
    Wide extreme(Form f,bool high) const {
        auto at=[&](Wide i) { return f.at(i)+cut.sum(i); };
        Wide best=at(0);
        auto test=[&](Wide i) {
            if (i>0 && i<count)
                best=high ? max(best,at(i)) : min(best,at(i));
        };
        test(count-1);
        if (cut.d) {
            // Successive difference f.d + cut.k + i*cut.d changes sign here.
            Wide k=-(f.d+cut.k)/cut.d;
            test(k-1); test(k); test(k+1);
        }
        return best;
    }
    template<class Solver>
    bool prove(Solver& sim,const Shape& prev,Stack* tape,Time period,Time remaining) {
        count=remaining;
        int q=prev.q,side=prev.side;
        Word w[2]={prev.w[0],prev.w[1]};
        bounds.clear(); elapsed=cut={}; mask=0;
        for (int j=0;j<2;++j) {
            v[j].clear();
            for (int i=0;i<prev.size[j];++i) {
                auto n=input(prev,tape,j,i);
                if (!positive(n)) return false;
                v[j].push_back({n,prev.tape[j][i].w});
            }
        }
        for (Time t=0;t<period;++t) {
            if (++sim.s.work>sim.cap) throw Limit{};
            ++sim.s.probe_work;
            Word entry=Word(2*q+side);
            auto& pc=sim.slot(w[0],w[1],entry);
            auto b=pc.c.a;
            if (pc.left!=w[0] || pc.right!=w[1] || pc.entry!=entry ||
                !sim.h.valid(pc.c.generation,b.mask) || b.q==halt) return false;
            int next=b.x>=sim.width;
            check(b.x==(next ? 2*sim.width : -1), "bad replay boundary");
            Word z[2]={b.w&sim.mask,b.w>>sim.width};
            Form n{1,0};
            if (side==next && q==b.q && z[side]==w[1-side]) {
                if (v[side].empty()) {
                    if (!w[side]) return false; // unbounded blank continuation
                } else if (v[side].back().w==w[side]) {
                    n=n+v[side].back().n;
                    v[side].pop_back();
                }
            }
            // Require at least two legal copies. Check before multiplying
            // lengths by durations so even rejected guesses cannot overflow.
            if (n.k>remaining/b.dt || n.at(1)>remaining/b.dt) return false;
            elapsed=elapsed+n*b.dt;
            if (elapsed.k>remaining || elapsed.at(1)>remaining) return false;
            mask|=b.mask;
            Form lo=cut+Form{b.lo-sim.width,0},hi=cut+Form{b.hi-sim.width,0};
            int step=next ? sim.width : -sim.width;
            Form drift=(n+Form{-1,0})*step;
            if (next) hi=hi+drift; else lo=lo+drift;
            bounds.push_back({lo,hi}); cut=cut+n*step;
            put(1-next,z[1-next],n);
            w[1-next]=z[next];
            if (!pop(next,w[next])) return false;
            q=b.q; side=next;
        }
        if (q!=prev.q || side!=prev.side) return false;
        for (int j=0;j<2;++j) {
            if (w[j]!=prev.w[j] || int(v[j].size())!=prev.size[j]) return false;
            for (int i=0;i<prev.size[j];++i) {
                auto n=input(prev,tape,j,i);
                auto r=v[j][i];
                if (r.w!=prev.tape[j][i].w || r.n.k!=n.at(1) || r.n.d!=n.d) return false;
            }
        }
        // Each copy costs a positive amount. Bound the last copy separately
        // before summing the arithmetic progression in signed 128 bits.
        if (elapsed.d>0) count=min(count,(remaining-elapsed.k)/elapsed.d+1);
        if (count<2) return false;
        if (elapsed.sum(count)>remaining) {
            Wide l=0,r=count;
            while (r-l>1) {
                Wide m=(l+r)/2;
                if (elapsed.sum(m)<=remaining) l=m; else r=m;
            }
            count=l;
        }
        return count>=2;
    }
    void apply(const Shape& prev,Stack* tape,Outcome& a,Pos& origin,Stats& stats) const {
        for (const auto& b:bounds) {
            a.lo=min(a.lo,origin+Pos(extreme(b.lo,false)));
            a.hi=max(a.hi,origin+Pos(extreme(b.hi,true)));
        }
        origin+=Pos(cut.sum(count)); a.p=origin-1+prev.side; a.mask|=mask;
        Time dt=Time(elapsed.sum(count));
        a.dt+=dt; stats.series+=dt; ++stats.batches; stats.periods+=Time(count);
        for (int j=0;j<2;++j) for (int i=0;i<prev.size[j];++i) {
            Wide n=input(prev,tape,j,i).at(count);
            check(n>0 && n<=max_time+1, "bad affine length");
            tape[j].v[i].n=Time(n);
        }
    }
};
struct Predictor {
    std::vector<Shape> shapes;
    Time epoch=0;
    bool audit=false;
    Replay replay;
    explicit Predictor(bool enabled) : shapes(enabled ? 1024 : 0) {}
    template<class Solver>
    bool attempt(Solver& sim,Outcome& a,int side,Word* w,Stack* tape,Pos& cut,Time left) {
        Word key=Word(2*a.q+side);
        for (int j=0;j<2;++j) {
            if (tape[j].v.size()>maxRuns) return false;
            key=key*65599u+w[j]+17u;
            for (auto r:tape[j].v) key=key*65599u+17u*r.w+Word(min(r.n,Time(4)));
        }
        auto& p=shapes[(key*0x9e3779b1u)>>22];
        Time n=sim.s.jumps-p.jump;
        if (epoch==p.epoch && n && n<=maxPeriod && p.match(a.q,side,w,tape)) {
            ++sim.s.probes;
            if (replay.prove(sim,p,tape,n,left)) {
                if (audit) {
                    std::clog<<"batch "<<a.dt<<' '<<n<<' '<<Time(replay.count);
                    for (int j=0;j<2;++j) for (int i=0;i<p.size[j];++i)
                        std::clog<<' '<<Pos(Replay::input(p,tape,j,i).d);
                    std::clog<<'\n';
                }
                replay.apply(p,tape,a,cut,sim.s);
                ++epoch; // Earlier observations span the newly inserted episodes.
                return true;
            }
        }
        p.set(epoch,sim.s.jumps,a.q,side,w,tape);
        return false;
    }
};
