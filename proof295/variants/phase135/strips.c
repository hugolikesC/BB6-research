/*
 * Independent concrete checks for the extra old-front rows.
 * The head and tape use the literal line 135 orientation. Initial and
 * final words are compared cell-for-cell, including every new output.
 * These examples do not replace the all-parameter word-run proof.
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
static const char table[]="1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC1LZ";
static int B(int n){
    int a=0,b=1;
    while(n--){int z=a+b+2;a=b;b=z;}
    return a;
}
#define CAP 400000
static unsigned char tape[2*CAP],encoded[CAP];
static int length;
static void add(const char *s,int k){
    while(k--)for(int j=0;s[j];j++){
        assert(length<CAP);
        encoded[length++]=(unsigned char)(s[j]-'0');
    }
}
static void tail(int n){
    if(n==0){add("0001011",1);return;}
    if(n==1){add("0000100010111011",1);return;}
    add("00001",B(n));add("00010111",1);tail(n-2);
}
static int word(int n,int *q,int count,int x){
    length=0;
    for(int j=count-1;j>=0;j--){
        assert(q[j]>0);add("01101",q[j]);add("0111",1);
    }
    add("01101",x);add("00001",1);tail(n);
    int s=0;for(int i=0;i<length;++i)s+=encoded[i];return s;
}
static int sum(int *q,int size){
    int v=0;for(int j=0;j<size;j++)v+=q[j];return v;
}
static void check(int n,int v,int w,int extra,int branch){
    int q[32]={v,w,1,2},count=2+extra;
    int score=word(n,q,count,1);
    memset(tape,0,sizeof(tape));
    memcpy(tape+CAP+1,encoded,length);
    int a=B(n-1),b=B(n),c=B(n+1),z=B(n+2);
    int S=sum(q,count),P=2*S-v-w,x=2,stop=0;
    switch(branch){
    case 0: /* v=b, merge. */
        assert(v==b);
        memmove(q,q+1,(count-1)*sizeof(int));--count;
        q[0]+=v+1;q[count++]=S+b+a+4;break;
    case 1: /* v=b+1, direct shift. */
        assert(v==b+1 && w<c);
        ++q[1];q[count++]=S;q[count++]=3*P+c+w-2;break;
    case 2: /* v=b+1, shift by the third word turn. */
        assert(v==b+1 && c+2<=w && w<c+z);
        ++q[1];q[count++]=S;q[count++]=P+w;
        q[count++]=7*(2*P+w)+3*z+b+3*(w-c)-9;x=4;break;
    case 3:
        assert(v==b+1 && w>c+z);stop=1;break;
    case 4: /* v=z-1, merge. */
        assert(v==z-1);
        memmove(q,q+1,(count-1)*sizeof(int));--count;
        q[0]+=z;q[count++]=S;q[count++]=2*(P+w+z+c)+P+w+z+b+1;x=4;break;
    case 5:
        assert(v==z && w>=z);stop=1;break;
    case 6: /* v=2z-1, increment front. */
        assert(v==2*z-1);
        ++q[0];q[count++]=S;q[count++]=2*S-b-1;
        P+=w+2*S-b-1;
        q[count++]=P+z-2;q[count++]=2*P+z-3;q[count++]=4*P+4*z+b-8;
        x=4;break;
    default:abort();
    }
    if(x==4){q[count]=sum(q,count)+a+4;count++;}
    int want=stop?-1:word(n,q,count,x);
    char state='E';
    int i=CAP;
    uint64_t ticks=0;
    do{
        assert(i>0 && i<2*CAP-1 && ++ticks<3000000000ULL);
        int p=7*(state-'A')+3*tape[i];
        int written=table[p]-'0';
        score+=written-tape[i];tape[i]=(unsigned char)written;
        i+=(table[p+1]=='L'?-1:1);state=table[p+2];
    }while(state!='Z' && !(state=='E' && tape[i]==0 && score==want &&
        i+1+length<=2*CAP && memcmp(tape+i+1,encoded,length)==0));
    assert(stop==(state=='Z'));
    printf("%d,%d,%d,%d,%d,%llu,%d\n",branch,n,v,w,extra,(unsigned long long)ticks,score);
    fflush(stdout);
}
int main(int argc,char **argv){
    int n=argc>1?atoi(argv[1]):2,extra=argc>2?atoi(argv[2]):0;
    assert(2<=n && n<=5 && 0<=extra && extra<=2);
    int b=B(n),c=B(n+1),z=B(n+2);
    puts("branch,level,front,next,extra,steps,ones");
    check(n,b,1,extra,0);
    check(n,b+1,c-1,extra,1);
    check(n,b+1,c+2,extra,2);
    check(n,b+1,c+z+1,extra,3);
    check(n,z-1,1,extra,4);
    check(n,z,z,extra,5);
    check(n,2*z-1,1,extra,6);
}
