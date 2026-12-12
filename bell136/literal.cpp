// Read the literal requested row from the 515-line list. Independently check
// the entire terminal tape claimed by a fast simulator, including zero tails.
#include <cstdint>
#include <vector>
#include <iostream>
#include <sstream>
#include <fstream>
#include <chrono>
#include <algorithm>
#include <stdexcept>
#include <string>
using namespace std;
using I=int64_t;
struct Action{unsigned char w;int dir,q;};
void check(bool ok,const char *m){if(!ok)throw runtime_error(m);}
int main(int argc,char**argv){
    try{
        check(argc==3,"literal 515.txt LINE < tape.txt");
        int line=stoi(argv[2]);string perm=line==136?"ABCDEF":line==472?"DEABCF":line==481?"CDEABF":"";
        check(perm.size()==6,"unknown line");
        ifstream source(argv[1]);
        string table;
        for(int i=0;i<line;i++)check(bool(getline(source,table)),"missing table");
        table.erase(remove(table.begin(),table.end(),'_'),table.end());
        check(table.size()==36,"transition count");
        Action act[12];
        for(int i=0;i<12;i++){
            string x=table.substr(3*i,3);
            if(x=="---")x="1RZ";
            check((x[0]=='0'||x[0]=='1')&&(x[1]=='R'||x[1]=='L')&&(x[2]=='Z'||(x[2]>='A'&&x[2]<='F')),"malformed action");
            act[i]={static_cast<unsigned char>(x[0]-'0'),x[1]=='R'?1:-1,x[2]-'A'};
        }
        I turn,goal,head;string l,r;
        check(bool(cin>>turn>>goal>>head>>l>>r) && turn>=0 && goal>=0 && goal<=100000000000LL,"invalid comparison point");
        // Cover exactly the proposed word with an expanding guard on each side.
        I p=0,origin=64;
        vector<unsigned char> cells(128);
        int state=0;
        auto begin=chrono::steady_clock::now();
        for(I i=0;i<goal;i++){
            if(state>=6)throw runtime_error("earlier halt");
            if(origin+p<0 || origin+p>=I(cells.size())){
                I off=cells.size()/2;
                vector<unsigned char> bigger(2*cells.size());
                copy(cells.begin(),cells.end(),bigger.begin()+off);
                origin+=off;cells.swap(bigger);
            }
            auto &here=cells[origin+p];
            Action a=act[2*state+here];
            here=a.w;p+=a.dir;state=a.q;
        }
        auto end=chrono::steady_clock::now();
        check(state<6 && perm[state]=='D' && head==p,"end state or head");
        I marks=0;
        for(I i=min(-origin,p-I(l.size()));i<max(I(cells.size())-origin,p+I(r.size()));i++){
            int seen=(origin+i>=0 && origin+i<I(cells.size()))? cells[origin+i]:0;
            int expected=i<p?(p-i-1<I(l.size())?l[p-i-1]-'0':0):(i-p<I(r.size())?r[i-p]-'0':0);
            check(seen==expected,"tape mismatch"); marks+=seen;
        }
        cout<<line<<" PASS turns="<<turn<<" steps="<<goal<<" head="<<head<<" marks="<<marks<<" raw_seconds="<<chrono::duration<double>(end-begin).count()<<"\n";
    }catch(exception &e){cerr<<e.what()<<"\n";return 2;}
}
