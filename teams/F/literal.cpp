// Small independent brute-force stepper. Stop at first Z, memory cap, or
// specified check time. Exposes the exact physical tape projection.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    int space=argc>1?stoi(argv[1]):1000000;
    string s;char q;uint64_t limit;
    vector<char> buffer(2*space+3,'0');
    char* tape=&buffer[space+1];
    while(cin>>s>>q>>limit){
        string id=s;
        s.erase(remove(s.begin(),s.end(),'_'),s.end());
        assert(s.size()==36);
        int p=0,l=0,r=0,ones=0;uint64_t n=0;
        while(n<limit&&q!='Z'&&p>-space&&p<space){
            int j=6*(q-'A')+3*(tape[p]-'0');
            ones+=s[j]-tape[p];tape[p]=s[j];q=s[j+2];
            p+=s[j+1]=='L'?-1:1;n++;
            l=min(p,l);r=max(p,r);
        }
        cout<<id<<" "<<n<<" "<<q<<" "<<ones<<" "<<p<<" "<<l<<" "<<r;
        if(argc>2){
            cout<<" ";
            for(int x=p-1;x>=l;x--)cout<<tape[x];
            cout<<"|";
            for(int x=p;x<=r;x++)cout<<tape[x];
        }
        cout<<endl;
        fill(tape+l,tape+r+1,'0');
    }
}
