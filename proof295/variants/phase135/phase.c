/*
 * The single positional comparison for snapshot line 135.
 * Standard C with a 64-bit long and GMP. No floating-point arithmetic
 * participates in the calculation of a phase or a bound.
 */
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <gmp.h>
#include "program135.h"

#if defined(NDEBUG) || ULONG_MAX < 18446744073709551615UL
#error Assertions and a 64-bit unsigned long are required
#endif

/* Hard budget for all memory requested via the GMP allocation hooks. */
static size_t live,peak,limit;
static const size_t cut=256*1024;
static void *guard_alloc(size_t n) {
    if(n>limit-live) {
        fprintf(stderr,"GMP budget blocked %zu + %zu > %zu bytes\n",live,n,limit);
        exit(75);
    }
    void *p=n<cut?malloc(n):mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if(!p||p==MAP_FAILED) exit(76);
    live+=n;
    if(live>peak) peak=live;
    return p;
}
static void guard_free(void *p,size_t n) {
    if(p) {
        if(n<cut)free(p);else if(munmap(p,n))exit(77);
        assert(live>=n);live-=n;
    }
}
static void *guard_realloc(void *p,size_t oldsize,size_t newsize) {
    void *q=guard_alloc(newsize);
    if(p) {
        memcpy(q,p,oldsize<newsize?oldsize:newsize);
        guard_free(p,oldsize);
    }
    return q;
}
static void stamp(const char *s) {
    struct rusage u;
    getrusage(RUSAGE_SELF,&u);
    printf("%s CPU=%.2f peak=%zu live=%zu maxrss=%ld\n",
           s,clock()/(double)CLOCKS_PER_SEC,peak,live,u.ru_maxrss);
    fflush(stdout);
}

static void add(mpz_t v,long k) {
    if(k>=0)mpz_add_ui(v,v,(unsigned long)k);
    else mpz_sub_ui(v,v,(unsigned long)(-k));
}
static void exponent(mpz_t z) {
    /* z = 49q. Each line covers a singleton or a whole arithmetic run. */
    assert(mpz_set_str(z,q_hex,16)==0);
    mpz_mul_ui(z,z,49);
    for(size_t j=0;j<sizeof(actions)/sizeof(*actions);++j) {
        add(z,actions[j][0]);
        mpz_mul_2exp(z,z,actions[j][1]);
        add(z,actions[j][2]);
        assert(mpz_sgn(z)>0);
    }
    assert(mpz_divisible_ui_p(z,49));
    mpz_divexact_ui(z,z,49);
    mpz_add_ui(z,z,OFFSET);
    assert(mpz_get_ui(z)==D64);
    printf("D bits=%zu low=%016lx\n",mpz_sizeinbase(z,2),mpz_get_ui(z));
    stamp("sparse sum");
    mpz_t f;mpz_init(f);
    mpz_fib_ui(f,LEVEL+4);
    assert(mpz_get_ui(f)==F64);
    printf("F bits=%zu low=%016lx\n",mpz_sizeinbase(f,2),mpz_get_ui(f));
    mpz_sub(z,f,z);
    mpz_clear(f);
    mpz_sub_ui(z,z,9);
    mpz_mul_ui(z,z,3);
    mpz_sub_ui(z,z,LEVEL-1+4*ITEM);
    assert(mpz_even_p(z));
    mpz_fdiv_q_2exp(z,z,1);
    mpz_sub_ui(z,z,E0);
    assert(mpz_sgn(z)>0 && mpz_sizeinbase(z,2)<=408502200);
    printf("E-E0 bits=%zu low=%016lx\n",mpz_sizeinbase(z,2),mpz_get_ui(z));
    stamp("exponent");
}

/*
 * An entirely integral arithmetic-geometric mean. With scale S=2^bits,
 * successive values are a/S and b/(S*2^e). The extra exponent keeps
 * the initially tiny geometric operand at high relative precision.
 */
static void mean(mpz_t result,long bits,long m,int golden) {
    mpz_t a,b,g;
    mpz_init2(a,bits+128);mpz_init2(b,bits+128);mpz_init2(g,2*bits+256);
    mpz_setbit(a,bits);
    long e=m-2;
    if(!golden)mpz_set(b,a);
    else {
        mpz_setbit(g,2*bits+2);
        mpz_setbit(g,2*bits);
        mpz_sqrt(b,g);
        mpz_sub(b,b,a);mpz_fdiv_q_2exp(b,b,1);
    }
    long i=0;
    for(;;++i) {
        if(e==0) {
            mpz_sub(g,a,b);
            assert(mpz_sgn(g)>=0);
            if(mpz_cmp_ui(g,2)<=0)break;
        }
        assert(i<150 && e>=0);
        mpz_mul(g,a,b);
        if(e&1)mpz_mul_2exp(g,g,1);
        if(e)mpz_fdiv_q_2exp(b,b,e);
        mpz_add(a,a,b);mpz_fdiv_q_2exp(a,a,1);
        mpz_sqrt(b,g);
        e=(e+1)/2;
        if(e==1){mpz_fdiv_q_2exp(b,b,1);e=0;}
        assert(mpz_sizeinbase(a,2)>=(size_t)bits-39);
        assert(mpz_sizeinbase(b,2)>=(size_t)bits-39);
        if(bits>=30000000 && i%10==0)stamp("iteration");
    }
    printf("AGM %d iterations=%ld\n",golden+1,i);
    mpz_swap(result,a);
    mpz_clears(a,b,g,NULL);
}

static FILE *spill(mpz_t z) {
    FILE *f=tmpfile();
    assert(f!=NULL && mpz_out_raw(f,z)>0 && fflush(f)==0);
    mpz_clear(z);mpz_init(z);
    rewind(f);return f;
}
static void restore(mpz_t z,FILE *f) {
    assert(mpz_inp_raw(z,f)>0 && fclose(f)==0);
}
static void binary_log_ratio(mpz_t out,long n) {
    long bits=n+160,m=n+128;
    mpz_t a,b,c;
    mpz_inits(a,b,c,NULL);
    mean(a,bits,m,0);stamp("first mean");
    FILE *saved=spill(a);
    mean(b,bits,m,1);stamp("second mean");
    restore(a,saved);
    mpz_sub(a,a,b);mpz_mul_ui(a,a,m);
    /* Build floor(2^n*b/a) in chunks to limit division scratch space. */
    assert(mpz_sgn(a)>0 && mpz_cmp(b,a)>0);
    mpz_sub(b,b,a);assert(mpz_cmp(b,a)<0);
    mpz_realloc2(out,n+128);
    mpz_set_ui(out,1);
    long width=(n+15)/16;
    for(long left=n;left>0;) {
        long w=width<left?width:left;
        mpz_mul_2exp(b,b,w);
        mpz_tdiv_qr(c,b,b,a);
        mpz_mul_2exp(out,out,w);mpz_add(out,out,c);
        left-=w;
    }
    mpz_clears(a,b,c,NULL);
    printf("scaled L floor proxy low=%016lx\n",mpz_get_ui(out));
    stamp("division");
}

int phase135(long n,long budget,int full) {
    assert(n>=1000 && n<=408502400);
    assert(full==0||full==1);
    assert(full ? n==408502400 : n<=32000000);
    assert(0<budget && budget<=580000000);
    limit=(size_t)budget;
    mp_set_memory_functions(guard_alloc,guard_realloc,guard_free);
    mpz_t a,b;
    mpz_inits(a,b,NULL);
    stamp("begin");
    FILE *saved=NULL;
    if(full){exponent(b);saved=spill(b);}
    binary_log_ratio(a,n);
    if(full) {
        restore(b,saved);
        mpz_t z;mpz_init(z);
        mpz_mul(z,a,b);
        mpz_clears(a,b,NULL);
        mpz_init_set_ui(a,6);mpz_init(b);
        mpz_mul_2exp(a,a,128);
        mpz_fdiv_q_2exp(z,z,n-128);
        mpz_mod(b,z,a);
        mpz_clear(z);
        gmp_printf("phase128=0x%Zx\n",b);
    }
    mpz_clears(a,b,NULL);
    stamp("end");assert(live==0);
    return 0;
}
#ifndef BUILD_AS_BUNDLE
int main(int argc,char **argv) {
    if(argc==3&&!strcmp(argv[1],"--benchmark"))
        return phase135(strtol(argv[2],NULL,10),580000000,0);
    if(argc==2&&!strcmp(argv[1],"--evaluate"))return phase135(408502400,580000000,1);
    fprintf(stderr,"Choose --benchmark BITS or --evaluate\n");
    return 2;
}
#endif
