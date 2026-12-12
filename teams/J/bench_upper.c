/* Fixed inputs within each timing group. CPU time is diagnostic only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <string.h>
#include "upper7.h"

static void nine(mp_ptr p,mp_ptr t,mp_ptr a,mp_ptr b,mp_size_t l) {j_upper9(p,t,a,b,l);}
static void eight(mp_ptr p,mp_ptr t,mp_ptr a,mp_ptr b,mp_size_t l) {j_upper8(p,t,a,b,l);}

typedef void (*mul_fn)(mp_ptr,mp_ptr,mp_ptr,mp_ptr,mp_size_t);
static void ref(mp_ptr p,mp_ptr z,mp_ptr a,mp_ptr b,mp_size_t l) {
    mpn_zero(p,4*l);
    for(int i=0;i<4;i++)for(int j=3-i;j<4;j++){
        mpn_mul_n(z,a+i*l,b+j*l,l);
        long d=i+j-4;
        if(d<0)assert(!mpn_add(p,p,4*l,z+l,l));
        else assert(!mpn_add(p+d*l,p+d*l,(4-d)*l,z,2*l));
    }
}

static uint64_t seed=UINT64_C(0x641db0a98051b6c7);
static uint64_t word(void){
    seed ^= seed<<13;
    seed ^= seed>>7;
    seed ^= seed<<17;
    return seed;
}

static void check(mp_ptr p,mp_ptr tmp,mp_ptr a,mp_ptr b,mp_size_t l) {
    mp_ptr plain=malloc(sizeof(*plain)*8*l);
    mp_ptr exact=malloc(sizeof(*exact)*4*l);
    assert(plain&&exact);
    /* Independent full product, including all omitted terms. */
    mpn_mul_n(plain,a,b,4*l);
    ref(exact,tmp,a,b,l);
    j_upper9(p,tmp,a,b,l);
    assert(mpn_cmp(p,exact,4*l)==0);
    j_upper8(p,tmp,a,b,l);
    assert(!mpn_sub_n(exact,plain+4*l,p,4*l));
    assert(mpn_zero_p(exact+1,4*l-1)&&exact[0]<10);
    mp_ptr backup=malloc(sizeof(*backup)*8*l);
    assert(backup);
    mpn_copyi(backup,a,4*l);
    mpn_copyi(backup+4*l,b,4*l);
    j_upper7(p,tmp,a,b,l);
    assert(mpn_cmp(backup,a,4*l)==0 && mpn_cmp(backup+4*l,b,4*l)==0);
    assert(!mpn_sub_n(exact,plain+4*l,p,4*l));
    assert(mpn_zero_p(exact+1,4*l-1)&&exact[0]<10);
    free(backup);
    free(exact);
    free(plain);
}

static void fill(mp_ptr v,mp_size_t l,long trial) {
    for (long i=0;i<4*l;i++) {
        uint64_t x = word();
        switch (trial%6){
        case 0: v[i]=x; break;
        case 1: v[i]=x&1?~(mp_limb_t)0:0; break;
        case 2: v[i]=x%4; break;
        case 3: v[i]=~(mp_limb_t)(x%4);break;
        case 4: v[i]=((mp_limb_t)1)<<(x%64); break;
        default:v[i]=(i<l)?x:v[i-l];
        }
    }
    if (mpn_zero_p(v+3*l,l))v[3*l]=1;
}

static double measure(mul_fn f,mp_ptr p,mp_ptr tmp,mp_ptr a,
                      mp_ptr b,mp_size_t l,long reps) {
    clock_t t=clock();
    for(long i=0;i<reps;i++)f(p,tmp,a,b,l);
    return (double)(clock()-t)/CLOCKS_PER_SEC;
}

static int cmp(const void *x,const void *y){
    double a=*(const double*)x, b=*(const double*)y;
    return (a>b)-(a<b);
}

static void sample(long l,long trials,long reps) {
    assert(l>0 && 256*l<=2097152);
    mp_ptr a=malloc(sizeof(*a)*l*4), b=malloc(sizeof(*b)*l*4);
    mp_ptr p=malloc(sizeof(*p)*l*4), t=malloc(sizeof(*t)*l*2);
    assert(a&&b&&p&&t);
    for(long i=0;i<trials;i++){
        fill(a,l,i);
        fill(b,l,i/6);
        if(i%37==0)mpn_copyi(b,a,4*l);
        check(p,t,a,b,l);
    }
    if(reps) {
        mul_fn f[]={ref,nine,eight,j_upper7};
        double times[4][5];
        for(int j=0;j<5;j++) {
            fill(a,l,0);
            fill(b,l,0);
            check(p,t,a,b,l);
            for(int x=0;x<4;x++){
                int method=(x+j)%4;
                times[method][j]=measure(f[method],p,t,a,b,l,reps);
            }
        }
        for(int i=0;i<4;i++)qsort(times[i],5,sizeof(double),cmp);
        printf("%7ld %4ld %10.6f %10.6f %10.6f %10.6f %6.3f %6.3f %6.3f\n",
            l*256,reps,times[0][2],times[1][2],times[2][2],times[3][2],
            times[0][2]/times[1][2],times[0][2]/times[2][2],times[0][2]/times[3][2]);
        fflush(stdout);
    }
    free(t);free(p);free(a);free(b);
}

int upper_suite(void){
    /* Independently check all 64 ordered monomial identities. */
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int r=0;r<4;r++){
        long sum=0;
        for(int i=0;i<7;i++)sum+=j_eval7[i][a]*j_eval7[i][b]*j_inv7[i][r];
        assert(sum==(a+b==r?360:0));
    }
    printf("GMP %s. %s\n",gmp_version,"Five rotating groups. CPU median seconds.");
    for (long l=1;l<=12;l++)sample(l,4096,0);
    sample(29,512,0);sample(83,256,0);
    puts("   bits reps   stock10      same9     bound8     bound7   10/9   10/8   10/7");
    sample(48,80,512);
    sample(256,40,64);
    sample(1024,20,12);
    sample(4096,10,3);
    sample(8192,5,2);
    puts("PASS original product equality for 9, one-sided exact error for 8 and 7.");
    return 0;
}
#ifndef LOADABLE
int main(void){return upper_suite();}
#endif
