// Drive one exact grouped turn on synthetic word configurations.
// Reads (left run length, right word length, labels...) from stdin.
#define BELL136_LIBRARY
#include "fast.cpp"
#include <vector>
int main(){
    int a,k;
    while(std::cin>>a>>k){
        if(k<0 || k>200 || a<1 || a>100)return 1;
        std::vector<I> v(k);
        for(auto &x:v)if(!(std::cin>>x) || x< -1 || x>100)return 1;
        Sweep s(136); s.t=0;s.p=0;s.L.clear();s.R.clear();s.group(a,2);
        for(auto i=v.rbegin();i!=v.rend();++i)s.put(*i);
        try{s.turn();s.emit();}
        catch(const std::domain_error&){std::cout<<"reject\n";}
    }
}
