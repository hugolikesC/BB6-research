// Prefix exploration to locate reads of new instructions. "hit" for a
// projected table has no halting implication for any of its completions.
#include "core.hpp"
#include <sstream>
int main(int argc,char**argv){
    int steps=argc>1?stoi(argv[1]):2000000;
    Runner sim(1<<18);
    string row;
    map<string,int> n;
    while(getline(cin,row)){
        istringstream in(row);
        string s;char c;
        in>>s>>c;
        assert(in&&c>='A'&&c<='F');
        TM m(s);
        auto r=sim.run(m,c-'A',steps);
        if(r.what=="halt")r.what="hit";
        cout<<s<<" "<<c<<" "<<r.what<<" "<<r.t<<" "<<r.n<<" "<<r.p<<" "<<r.q<<" "<<r.l<<" "<<r.r<<"\n";
        ++n[r.what];
    }
    for(auto& [name,count]:n)cerr<<name<<" "<<count<<"\n";
}
