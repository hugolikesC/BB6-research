// Small raw comparisons independent of the large-number code.
// Build with c++ -std=c++17 -O3 raw_check.cpp -o scratch/raw
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

static void demand(bool ok, const char* why) { if (!ok) throw runtime_error(why); }
struct Action { char write; int move, next; };
using Table = array<Action,12>;
static Table load() {
    ifstream file("../../sources/515.txt");
    const string printed = "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---";
    string s = printed;
    if (file.is_open()) {
        for (int line=1; line<=295; ++line) demand(bool(file>>s), "missing table");
        demand(s==printed, "wrong line");
    } else {
        cout << "Using embedded table (optional snapshot absent).\n";
    }
    Table t{};
    for(int j=0;j<12;j++) {
        auto a=s.substr(7*(j/2)+3*(j%2),3);
        // Choose write-one, step-right on the final transition.
        t[j]=a=="---" ? Action{'1',1,6} : Action{a[0],a[1]=='R'?1:-1,a[2]-'A'};
    }
    return t;
}

struct S { int n; vector<int> q; int x; };
static int B(int n) {
    int a=0,b=1;
    for(int i=0;i<n;i++) { int c=a+b+2; a=b; b=c; }
    return a;
}
static int gateScore(const S& s) {
    const int n=s.n;
    const int q=accumulate(s.q.begin(),s.q.end(),0);
    demand(s.x==1 && n>=3 && s.q.front()>=2*B(n+2),"outside gate");
    return 16*q+int(s.q.size())-3*B(n)+B(n-1)+n+(n%2)+21;
}
static string repeat(const string& block,int k) {
    string s;
    for(int i=0;i<k;i++) s+=block;
    return s;
}
static string tail(int n) {
    if(!n) return "0001011";
    if(n==1) return "0000100010111011";
    return repeat("00001",B(n))+"00010111"+tail(n-2);
}
static string leftword(const S& s) {
    string v;
    for(auto p=s.q.rbegin();p!=s.q.rend();++p)
        v+=repeat("01101",*p)+"0111";
    v+=repeat("01101",s.x)+"00001"+tail(s.n);
    reverse(v.begin(),v.end());
    return v;
}

// Compare the entire nonblank support, not just the window near the head.
static uint64_t verify(const Table& table,string label,const S* start,const S* end,
                       uint64_t budget=200000000) {
    constexpr int space=150000;
    string tape(2*space,'0');
    int state=start?2:0, head=space;
    string in=start?leftword(*start):"";
    string out=end?leftword(*end):"";
    demand(in.size()<space && out.size()<space,"oversize test");
    tape.replace(head-in.size(),in.size(),in);
    int ones=count(in.begin(),in.end(),'1');
    const int expected=count(out.begin(),out.end(),'1');
    auto printInput=[&]() {
        if(start) {
            cout<<" | "<<start->n<<" "<<start->x;
            for(auto v : start->q) cout<<" "<<v;
        }
        cout<<"\n";
    };
    bool c11=false, lastTwo=false;
    for(uint64_t t=0;t<=budget;t++) {
        demand(head>=0 && head<2*space,"test tape too short");
        if(end && state==2 && tape[head]=='0' && ones==expected &&
           head>=int(out.size()) && tape.compare(head-out.size(),out.size(),out)==0) {
            cout<<label<<"  "<<t<<" steps  "<<ones<<" ones"; printInput();
            return t;
        }
        if(state==6) {
            demand(!end && start && lastTwo,"unexpected halt or wrong last gate");
            demand(ones==gateScore(*start),"unexpected final score");
            cout<<label<<"  "<<t<<" steps into Z  "<<ones<<" ones"; printInput();
            return t;
        }
        auto a=table.at(2*state+(tape[head]-'0'));
        lastTwo=(state==5 && tape[head]=='1' && c11);
        c11=(state==2 && tape[head]=='1' && tape.at(head+1)=='1');
        ones+=a.write-tape[head];
        tape[head]=a.write;
        head+=a.move;
        state=a.next;
    }
    throw runtime_error(label+" did not reach the expected checkpoint within test budget");
}

// A second finite difference in a queue member far from the front
// isolates the coefficient of q^2 while the level, x, front and length
// stay fixed. Test every complete row and the gate independently.
static void testCoefficient(const Table& t, string name, int x, int v, int coeff) {
    const int n=3,a=B(n-1),b=B(n),c=B(n+1),z=B(n+2);
    int64_t times[3];
    for(int y=5;y<=7;y++) {
        S in={n,{v,1,2,y},x};
        S out=in;
        int q=v+3+y;
        bool halt=false;
        if(x>=b+2) {
            out.q.push_back(q+x-1);
            out.n++;
            out.x=x-b-1;
        } else if(x==b+1) {
            out.q.erase(out.q.begin());
            out.q.push_back(q+z);
            out.x=v+b+3;
        } else if(x>=2) {
            int first=3*q+b+x-3;
            out.q.push_back(first);
            out.q.push_back(q+first+x+a+2);
            out.x=x+2;
        } else {
            out.q.front()=v+1;
            out.x=2;
            if(v<b) {
                int first=3*(q-v)+b+v-2;
                out.q.push_back(first);
                out.q.push_back(q+1+first+a+2);
            } else if(v>=b+2 && v<=z-2) {
                out.q.push_back(q);
                out.q.push_back(3*(2*q-v)+c+v-b-3);
            } else if(v>=z+1 && v<=2*z-2) {
                int q2=4*q-v-b-1, third=7*q2+b+3*v-6;
                out.q.push_back(q);
                out.q.push_back(2*q-b-1);
                out.q.push_back(third);
                out.q.push_back(q2+third+(v+1)+a+4);
                out.x=4;
            } else {
                demand(v>=2*z,"excluded zero test");
                halt=true;
            }
        }
        times[y-5]=verify(t,name+" y="+to_string(y),&in,halt?nullptr:&out);
    }
    const int64_t delta=times[0]-2*times[1]+times[2];
    cout<<"  "<<name<<" second difference = "<<delta<<'\n';
    demand(delta==2*coeff,"quadratic coefficient mismatch");
}

int main() {
    const Table t=load();
    S s1={1,{4,4,12,26},4}, s2={2,{4,4,12,26,49},2},
      s3={2,{4,4,12,26,49,287,387},4},s4={2,{4,12,26,49,287,387,780},10};
    demand(verify(t,"start",nullptr,&s1)==53561,"wrong start time");
    verify(t,"seed up",&s1,&s2);
    verify(t,"seed pair",&s2,&s3);
    verify(t,"seed take",&s3,&s4);
    for(int n : {2,3,4,5,6,7,8}) {
        int a=B(n-1),b=B(n);
        for(int x : {2,b,b+1,b+2}) {
            S in={n,{3,2,1,4},x},out=in;
            if(x>=b+2) {
                out.q.push_back(10+x-1); out.n++; out.x-=b+1;
            } else if(x==b+1) {
                out.q.erase(out.q.begin()); out.q.push_back(10+B(n+2));
                out.x=3+b+3;
            } else {
                out.q.push_back(30+b+x-3);
                out.q.push_back(10+out.q.back()+x+a+2);
                out.x+=2;
            }
            verify(t,"n="+to_string(n)+" x="+to_string(x),&in,&out);
        }
    }
    int n=3,a=B(2),b=B(3),c=B(4),z=B(5);
    for(int v : {1,b-1,b+2,2*b,2*b+1,2*b+2,2*b+3,2*b+4,z-2,z+1,2*z-2,2*z,2*z+1}) {
        S in={n,{v,1,1,1},1},out={n,{v+1,1,1,1},2};
        string label="zero v="+to_string(v);
        if(v>=2*z) {
            verify(t,label,&in,nullptr);
            continue;
        }
        auto sum=[&]() {return accumulate(out.q.begin(),out.q.end(),0);};
        if(v<b) {
            out.q.push_back(9+b+v-2);
            out.q.push_back(sum()+a+2);
        } else {
            out.q.push_back(v+3);
            int q1=sum()-(v+1);
            if(v<z) {
                out.q.push_back(3*q1+c+v-b-3);
            } else {
                out.q.push_back(q1+v-b-1);
                int q2=sum()-(v+1);
                out.q.push_back(7*q2+b+3*v-6);
                out.q.push_back(sum()+a+4);
                out.x=4;
            }
        }
        verify(t,label,&in,&out);
    }
    for(int m : {3,4,5,6}) {
        for(int excess : {0,7}) {
            S test={m,{2*B(m+2)+excess,2,1,4,3,5},1};
            verify(t,"halt n="+to_string(m)+" excess="+to_string(excess),&test,nullptr);
        }
    }
    testCoefficient(t,"upper",8,3,50);
    testCoefficient(t,"take",7,3,50);
    testCoefficient(t,"pair",3,3,1050);
    testCoefficient(t,"small",1,3,1050);
    testCoefficient(t,"mid",1,8,1050);
    testCoefficient(t,"large",1,20,68250);
    testCoefficient(t,"gate",1,38,1050);
    cout<<"PASS: 74 raw paths, 13 final scores, 7 quadratic coefficients.\n";
}
