/* Literal line 135 through the first pending test. Check the whole
 * support after each row, reusing the tape encoding from strips.c. */
#define main exceptional_tests
#include "strips.c"
#undef main

int main(void) {
    int q[8]={3,6,12,28,53,309,417,832};
    int levels[4]={1,2,2,3},counts[4]={4,5,7,8},xs[4]={5,3,5,1};
    int head=CAP,ones=0;
    char state='A';
    uint64_t t=0;
    for(int row=0;row<4;row++) {
        int expected=word(levels[row],q,counts[row],xs[row]);
        do {
            assert(t<100000000ULL && head>0 && head<2*CAP-1 && state!='Z');
            int p=7*(state-'A')+3*tape[head];
            int w=table[p]-'0';
            ones+=w-tape[head];
            tape[head]=(unsigned char)w;
            head+=table[p+1]=='L'?-1:1;
            state=table[p+2];
            t++;
        } while(!(state=='E' && tape[head]==0 && ones==expected &&
                  head+1+length<=2*CAP && memcmp(tape+head+1,encoded,length)==0));
        printf("%d %llu %d %d\n",row,(unsigned long long)t,ones,head-CAP);
    }
    return 0;
}
