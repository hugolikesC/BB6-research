#ifndef BB6_J_UPPER7_H
#define BB6_J_UPPER7_H
#include "upper.h"

/* Four reversed coefficients (a3,a2,a1,a0). Work in W=2^(64*l).
 * In each row of the left table, one coordinate equals 1. Use that
 * input digit for the temporary sum, then restore it by subtraction.
 */
static const int j_eval7[7][4] = {
    {1,0,0,0}, {1,1,1,1}, {1,-1,1,-1}, {1,2,4,8}, {1,-2,4,-8},
    {8,4,2,1}, {0,0,0,1}
};
static const int j_inv7[7][4] = {
    {360,-720,-450,900}, {0,-240,240,540}, {0,-80,240,-140},
    {0,10,-15,-20}, {0,6,-15,0}, {0,16,0,-20}, {0,-720,1440,900}
};

static inline long j_weight(mp_ptr z, mp_srcptr a, long k, mp_size_t len) {
    if (k==1) return (long)mpn_add_n(z,z,a,len);
    if (k==-1) return -(long)mpn_sub_n(z,z,a,len);
    if (k>0) return (long)mpn_addmul_1(z,a,len,(mp_limb_t)k);
    if (k<0) return -(long)mpn_submul_1(z,a,len,(mp_limb_t)-k);
    return 0;
}

static inline long j_carry(mp_ptr p, long c, mp_size_t len) {
    if (!len || !c) return c;
    if (c>0) return (long)mpn_add_1(p,p,len,(mp_limb_t)c);
    return -(long)mpn_sub_1(p,p,len,(mp_limb_t)-c);
}

static long j_poly7(mp_ptr a, mp_size_t l, int j, int base, int sign) {
    long h=0;
    for(int i=0;i<4;i++)if(i!=base)
        h+=j_weight(a+(3-base)*l,a+(3-i)*l,sign*j_eval7[j][i],l);
    return h;
}

/* z + top*W^2 is a signed evaluation. Each action updates p modulo W^4,
 * maintaining its signed high coefficient separately in the return value.
 */
static long j_acc7(mp_ptr p, mp_size_t l, int j, mp_ptr z, long top) {
    const int *w=j_inv7[j];
    long carry=0;
    for(int i=0;i<3;i++) if(w[i]){
        mp_size_t h=(2-i)*l;
        long c=j_weight(p+h,z,w[i],2*l) + w[i]*top;
        carry+=j_carry(p+h+2*l,c,i*l);
    }
    if(w[3]){
        long k=w[3];
        long c=j_weight(p,z+l,k,l) + k*top;
        carry+=j_carry(p+l,c,3*l);
        /* Floor the signed weight times the low digit divided by W.
         * A negative exact multiple may lose one more numerator unit.
         */
        long q=(long)mpn_mul_1(z,z,l,(mp_limb_t)(k>0?k:-k));
        carry+=j_carry(p,k>0?q:-q-1,4*l);
    }
    return carry;
}

/* Seven W-by-W products. a and b must be writable and disjoint.
 * Their contents are restored exactly before return. p has 4*l limbs,
 * z has 2*l. No further digit vectors or recursion. */
static inline void j_upper7(mp_ptr p,mp_ptr z,mp_ptr a,mp_ptr b,mp_size_t l) {
    assert(l>0 && !mpn_zero_p(a+3*l,l) && !mpn_zero_p(b+3*l,l));
    long carry=0;
    mpn_zero(p,4*l);
    for(int j=0;j<7;j++) {
        int base=(j<5)?0:3;
        mp_ptr u=a+(3-base)*l, v=b+(3-base)*l;
        long h=j_poly7(a,l,j,base,1), k=j_poly7(b,l,j,base,1);
        mpn_mul_n(z,u,v,l);
        long top=h*k;
        top+=j_weight(z+l,u,k,l);
        top+=j_weight(z+l,v,h,l);
        j_poly7(a,l,j,base,-1);
        j_poly7(b,l,j,base,-1);
        carry+=j_acc7(p,l,j,z,top);
    }
    assert(carry>=0 && carry<360);
    /* Exact Euclidean division with a leading carry. Reuse z, avoiding
     * an extra limb in p and any reliance on private GMP functions. */
    mp_limb_t r=(mp_limb_t)carry;
    for(mp_size_t left=4*l;left>0;){
        mp_size_t take=left<2*l?left:2*l-1;
        left-=take;
        mpn_copyi(z,p+left,take);
        z[take]=r;
        r=mpn_divrem_1(z,0,z,take+1,360);
        assert(!z[take]);
        mpn_copyi(p+left,z,take);
    }
}
#endif
