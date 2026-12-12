/*
 * Independent evaluation of line 135, using GMP with 64-bit limbs.
 * Compile in the normal way with -lgmp, or define LOADABLE for use
 * from a library loader. All mathematical operations are integral.
 */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>
#include <gmp.h>

#if defined(NDEBUG) || ULONG_MAX != 18446744073709551615UL
#error This program requires assertions and 64-bit unsigned long
#endif

#define CHECK_BITS 408502784UL
#define EXTRA 192UL
#define TOP_R 588414686UL
#define FIRST_K 272334777UL
#define BASE_E 4599UL

/* One-process guard. Keep large GMP allocations in releasable mappings. */
static size_t heap_now,heap_peak;
static const size_t big=1<<20, cap=566000000;
static void *reserve(size_t n) {
    if (n>cap-heap_now) {
        fprintf(stderr,"Allocation cap: %zu live bytes, %zu requested\n",heap_now,n);
        exit(70);
    }
    void *p;
    if (n<big) p=malloc(n);
    else p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if (p==0 || p==MAP_FAILED) exit(71);
    heap_now+=n;
    if (heap_now>heap_peak) heap_peak=heap_now;
    return p;
}
static void release(void *p,size_t n) {
    if (!p) return;
    assert(n<=heap_now);
    if (n<big) free(p);
    else assert(munmap(p,n)==0);
    heap_now-=n;
}
static void *resize(void *p,size_t n,size_t requested) {
    void *q=reserve(requested);
    if (p) {
        memcpy(q,p,n<requested?n:requested);
        release(p,n);
    }
    return q;
}
static void progress(const char *name,unsigned long index) {
    struct rusage usage;
    assert(!getrusage(RUSAGE_SELF,&usage));
    long rss=usage.ru_maxrss;
#ifndef __APPLE__
    rss*=1024;
#endif
    printf("%s %lu, CPU %.1f s, GMP peak %zu bytes, RSS peak %ld bytes\n",
           name,index,(double)clock()/CLOCKS_PER_SEC,heap_peak,rss);
    fflush(stdout);
    if (rss>600000000) exit(72);
    double load;
    if (getloadavg(&load,1)==1 && load>60) {
        printf("Pausing at load %.1f\n",load);
        fflush(stdout);
        do { sleep(10); } while (getloadavg(&load,1)==1 && load>32);
        printf("Continuing at load %.1f\n",load);
        fflush(stdout);
    }
}

static void inspect(const char *name,mpz_srcptr v) {
    mpz_t m,u;
    mpz_inits(m,u,NULL);
    mpz_setbit(m,251);
    mpz_sub_ui(m,m,9);
    mpz_mul_2exp(m,m,257);
    mpz_mod(u,v,m);
    gmp_printf("%s bits=%zu residue=%Zx\n",name,mpz_sizeinbase(v,2),u);
    mpz_clears(m,u,NULL);
}

/* Small exact widths only. */
static unsigned long width(unsigned long n) {
    assert(n<=40);
    unsigned long a=0,b=1;
    for (unsigned long j=0;j<n+3;j++) {
        unsigned long c=a+b;
        a=b; b=c;
    }
    return a-2;
}

/* Generate D from the original queue, with no external action list. */
static void original_sum(mpz_ptr q) {
    unsigned long old[32]={3,6,12,28},live=0;
    unsigned long i=4,n=1,x=5,e=0;
    long removed=0;
    mpz_set_ui(q,49);
    mpz_t s,z;
    mpz_inits(s,z,NULL);
    while (i<FIRST_K) {
        if (i==3076) assert(n==14 && e==BASE_E && mpz_sizeinbase(q,2)==4605);
        unsigned long b=width(n),a=width(n-1);
        assert(n>=1 && n<=38 && x && live<32);
        /* During the initial 32 items keep each individual output.
         * For subsequent pair rows use two geometric sums. */
        if (x>=b+2) {
            if (i<32) old[i]=mpz_get_ui(q)+x-1;
            mpz_mul_2exp(q,q,1);
            mpz_add_ui(q,q,x-1);
            ++i; ++e; ++n; x-=b+1;
        } else if (x==b+1) {
            assert(live<i);
            unsigned long v=old[live++],z0=width(n+2);
            if (i<32) old[i]=mpz_get_ui(q)+z0;
            mpz_mul_2exp(q,q,1);
            mpz_add_ui(q,q,z0);
            mpz_sub_ui(q,q,v);
            ++i; ++e; x+=v+2; removed+=(long)v;
        } else if (x==1) {
            assert(live<i && old[live]<b);
            unsigned long v=old[live]++;
            /* The only tests in this producer prefix are small. */
            if (i<32) old[i]=3*mpz_get_ui(q)+b-2*v-2;
            mpz_mul_2exp(q,q,2);
            mpz_add_ui(q,q,b);
            mpz_sub_ui(q,q,2*v+1);
            ++i;
            if (i<32) old[i]=mpz_get_ui(q)+a+2;
            mpz_mul_2exp(q,q,1);
            mpz_add_ui(q,q,a+2);
            ++i; e+=3; x=2; --removed;
        } else if (i<3076) {
            assert(i+2<=3076);
            if (i<32) old[i]=3*mpz_get_ui(q)+b+x-3;
            mpz_mul_2exp(q,q,2);
            mpz_add_ui(q,q,b+x-3);
            ++i;
            if (i<32) old[i]=mpz_get_ui(q)+x+a+2;
            mpz_mul_2exp(q,q,1);
            mpz_add_ui(q,q,x+a+2);
            ++i; e+=3; x+=2;
        } else {
            unsigned long k=1+(b-x)/2;
            if (2*k>FIRST_K-i) k=(FIRST_K-i)/2;
            assert(k>0);
            /* S=(8^k-1)/7, T=(S-k)/7. */
            mpz_set_ui(s,0);
            mpz_setbit(s,3*k);
            mpz_sub_ui(s,s,1);
            mpz_divexact_ui(s,s,7);
            mpz_sub_ui(z,s,k);
            mpz_divexact_ui(z,z,7);
            mpz_mul_2exp(q,q,3*k);
            mpz_addmul_ui(q,s,2*b+3*x+a-4);
            mpz_addmul_ui(q,z,6);
            i+=2*k; x+=2*k; e+=3*k;
        }
        if (i<=32) assert(mpz_sizeinbase(q,2)<63);
    }
    mpz_clears(s,z,NULL);
    assert(i==FIRST_K && e==BASE_E+408497534UL && n==38 && x==11222699);
    assert(live==16 && removed==6802196);
    mpz_add_ui(q,q,(unsigned long)removed);
    inspect("D",q);
}

/* Binary doubling, without calling a Fibonacci library routine. */
static void fib_top(mpz_ptr a) {
    unsigned long n=TOP_R+4;
    mpz_t b,c,d;
    mpz_inits(b,c,d,NULL);
    mpz_set_ui(a,0);
    mpz_set_ui(b,1);
    for (unsigned long mask=1UL<<29;mask;mask>>=1) {
        mpz_mul_2exp(c,b,1);
        mpz_sub(c,c,a);
        mpz_mul(c,c,a);
        mpz_mul(d,a,a);
        mpz_mul(b,b,b);
        mpz_add(d,d,b);
        if (mask & n) {
            mpz_add(b,c,d);
            mpz_swap(a,d);
        } else {
            mpz_swap(a,c);
            mpz_swap(b,d);
        }
    }
    mpz_clears(b,c,d,NULL);
    inspect("F",a);
}

static void exponent135(mpz_ptr E) {
    mpz_t z;
    mpz_init(z);
    original_sum(z);
    fib_top(E);
    mpz_sub(E,E,z);
    mpz_clear(z);
    mpz_mul_ui(E,E,3);
    mpz_sub_ui(E,E,27+TOP_R-1+4*FIRST_K+2*BASE_E);
    assert(mpz_even_p(E));
    mpz_divexact_ui(E,E,2);
    assert(mpz_sgn(E)>0 && mpz_sizeinbase(E,2)==408502139);
    inspect("E-4599",E);
    progress("exponent",FIRST_K);
}

/* Upward rounding at a common binary scale. The geometric operand
 * has another 2^h in its denominator, with h a power of two or 0. */
static void upper_mean(mpz_ptr B,unsigned long bits,unsigned long m,int phi) {
    mpz_t A,Z;
    mpz_init2(A,bits+64);
    mpz_init2(Z,2*bits+128);
    mpz_realloc2(B,bits+64);
    mpz_setbit(A,bits);
    if (phi) {
        mpz_set_ui(Z,5);
        mpz_mul_2exp(Z,Z,2*bits);
        mpz_sqrt(B,Z);
        mpz_add(B,B,A);
        mpz_fdiv_q_2exp(B,B,1);
        mpz_add_ui(B,B,1);
    } else mpz_set(B,A);

    unsigned long h=m,i=0;
    while (1) {
        assert(mpz_sizeinbase(A,2)>=bits-39);
        assert(mpz_sizeinbase(B,2)>=bits-39);
        if (!h) {
            assert(mpz_cmp(A,B)>=0);
            mpz_sub(Z,A,B);
            if (mpz_cmp_ui(Z,8)<=0) break;
        }
        assert(i++<120);
        mpz_mul(Z,A,B);
        mpz_fdiv_q_2exp(B,B,h);
        mpz_add(A,A,B);
        mpz_fdiv_q_2exp(A,A,1);
        mpz_add_ui(A,A,1);
        if (h==1) mpz_fdiv_q_2exp(Z,Z,1);
        else assert(!(h&1));
        mpz_sqrt(B,Z);
        mpz_add_ui(B,B,1);
        h/=2;
        if (bits>32000000 && i%4==0) progress(phi?"phi mean":"base mean",i);
    }
    mpz_clears(A,Z,NULL);
    progress(phi?"completed phi mean":"completed base mean",i);
    printf("mean low 64 bits %016lx\n",mpz_get_ui(B));
}

/* Get B and D=(m+2)(B-A), giving L approximately B/D.
 * The case A uses J(2^-m). The other uses J(phi 2^-m). */
static void quotient_inputs(mpz_ptr B,mpz_ptr D,unsigned long n) {
    unsigned long m=1,bits=n+EXTRA;
    while (m<n+256) m*=2;
    printf("Working precision %lu, common scale 2^%lu, auxiliary exponent %lu\n",
           n,bits,m);
    upper_mean(D,bits,m,0);
    FILE *save=tmpfile();
    assert(save && mpz_out_raw(save,D)>0);
    mpz_clear(D);mpz_init(D);
    upper_mean(B,bits,m,1);
    rewind(save);
    assert(mpz_inp_raw(D,save)>0);
    assert(fclose(save)==0);
    assert(mpz_cmp(B,D)>0);
    mpz_sub(D,B,D);
    mpz_mul_ui(D,D,m+2);
    assert(mpz_cmp(B,D)>0);
}

/* Reduce P modulo W in blocks of native limbs, using Horner's rule.
 * This avoids a full-length 2n by n division. */
static void reduce_large(mpz_ptr r,mpz_srcptr P,mpz_srcptr W) {
    assert(sizeof(mp_limb_t)==8 && GMP_NUMB_BITS==64);
    size_t chunk=mpz_size(W)/16+1;
    size_t left=mpz_size(P);
    mpz_t x;
    mpz_init2(x,64*chunk);
    mpz_set_ui(r,0);
    while (left>0) {
        size_t k=left<chunk ? left : chunk;
        left-=k;
        mpz_import(x,k,-1,8,0,0,mpz_limbs_read(P)+left);
        mpz_mul_2exp(r,r,64*k);
        mpz_add(r,r,x);
        mpz_mod(r,r,W);
    }
    mpz_clear(x);
}

static void phase_value(mpz_ptr E,mpz_ptr B,mpz_ptr D, int small) {
    /* Form product first, reduce modulo 6D, then divide. */
    mpz_t P,W,r;
    mpz_inits(P,W,r,NULL);
    mpz_mul(P,E,B);
    mpz_mul_ui(W,D,6);
    if (!small) {
        mpz_clear(B);mpz_init(B);
        mpz_clear(E);mpz_init(E);
    }
    reduce_large(r,P,W);
    if (small) {
        mpz_mod(P,P,W);
        assert(mpz_cmp(P,r)==0);
    }
    mpz_clears(P,W,NULL);
    mpz_mul_2exp(r,r,192);
    mpz_fdiv_q(r,r,D);
    gmp_printf("phase192=0x%Zx\n",r);
    mpz_fdiv_q_2exp(r,r,64);
    gmp_printf("phase128=0x%Zx\n",r);
    mpz_clear(r);
}

int independent135(unsigned long n,int mode) {
    assert(mode==0 || mode==1 || mode==2);
    assert(mode==2 ? n==CHECK_BITS : n>=1024 && n<=32000000);
    mp_set_memory_functions(reserve,resize,release);
    mpz_t E,B,D;
    mpz_inits(E,B,D,NULL);
    if (mode==1) {
        exponent135(E);
    } else {
        quotient_inputs(B,D,n);
        if (mode==2) exponent135(E);
        else {
            /* Test exact quotient and chunked reduction at a smaller scale. */
            mpz_mul_2exp(E,B,n);
            mpz_fdiv_q(E,E,D);
            if (n<=8192) gmp_printf("proxy=0x%Zx\n",E);
            printf("proxy low=%016lx\n",mpz_get_ui(E));
            mpz_set_ui(E,0);
            mpz_setbit(E,n-300);
            mpz_add_ui(E,E,105);
        }
        phase_value(E,B,D,mode==0);
    }
    mpz_clears(E,B,D,NULL);
    assert(heap_now==0);
    progress("completed",n);
    return 0;
}

#ifndef LOADABLE
int main(int argc,char **argv) {
    if (argc==2 && strcmp(argv[1],"--full")==0) return independent135(CHECK_BITS,2);
    if (argc==2 && strcmp(argv[1],"--exponent")==0) return independent135(1024,1);
    if (argc==3 && strcmp(argv[1],"--test")==0)
        return independent135(strtoul(argv[2],NULL,10),0);
    fprintf(stderr,"Use --full, --exponent or --test BITS\n");
    return 2;
}
#endif
