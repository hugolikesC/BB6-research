#ifndef BB6_J_UPPER_H
#define BB6_J_UPPER_H
/*
 * Exact and bounded upper products for the integer AGM.
 * a and b each have 4*l limbs. p has 4*l and z has 2*l.
 * All four arrays must be disjoint, l>0. No additional digit arrays.
 * The uppermost base-W digits of a and b must be nonzero in upper8.
 * GMP_NUMB_BITS=64 as in the reference computation.
 */
#include <assert.h>
#include <gmp.h>
#if defined(NDEBUG) || GMP_NUMB_BITS != 64 || GMP_NAIL_BITS != 0
#error Keep assertions enabled and use 64-bit GMP limbs
#endif
static int j_diff(mp_ptr tmp, mp_srcptr x, mp_srcptr y, mp_size_t l) {
    if (mpn_cmp(x,y,l) < 0) {
        mpn_sub_n(tmp,y,x,l);
        return -1;
    }
    mpn_sub_n(tmp,x,y,l);
    return 1;
}

/* Return the sign and write the absolute product (ai-aj)(bi-bj).
 * The two difference buffers live in a currently unused half of p.
 */
static int j_cross(mp_ptr z, mp_ptr tmp, mp_srcptr a, mp_srcptr b,
                   mp_size_t l, int i, int j) {
    int sa = j_diff(tmp, a+i*l,a+j*l,l);
    int sb = j_diff(tmp+l,b+i*l,b+j*l,l);
    mpn_mul_n(z,tmp,tmp+l,l);
    return sa*sb;
}

static void j_top_add(mp_ptr p, mp_srcptr z, mp_size_t l, int i) {
    /* Wrap modulo W^4. All intermediate carries beyond W^4 are discarded. */
    (void)mpn_add(p+i*l,p+i*l,(4-i)*l,z,2*l);
}

static void j_outer(mp_ptr p, mp_ptr z, mp_srcptr a, mp_srcptr b, mp_size_t l) {
    mpn_mul_n(z,a+3*l,b,l);
    (void)mpn_add(p,p,4*l,z+l,l);
    mpn_mul_n(z,a,b+3*l,l);
    (void)mpn_add(p,p,4*l,z+l,l);
}

static void j_minus_cross32(mp_ptr p, mp_srcptr z, mp_size_t l, int s) {
    if (s > 0) (void)mpn_sub(p+l,p+l,3*l,z,2*l);
    else j_top_add(p,z,l,1);
}

/* Nine W-by-W products. Bit-identical to the original ten products. */
static inline void j_upper9(mp_ptr p, mp_ptr z, mp_srcptr a, mp_srcptr b, mp_size_t l) {
    assert(l>0);
    int s = j_cross(z,p,a,b,l,3,2);
    mpn_zero(p,4*l);
    j_minus_cross32(p,z,l,s);
    mpn_mul_n(z,a+3*l,b+3*l,l);
    j_top_add(p,z,l,2);
    j_top_add(p,z,l,1);
    mpn_mul_n(z,a+2*l,b+2*l,l);
    j_top_add(p,z,l,1);
    j_top_add(p,z,l,0);
    mpn_mul_n(z,a+l,b+3*l,l);
    j_top_add(p,z,l,0);
    mpn_mul_n(z,a+3*l,b+l,l);
    j_top_add(p,z,l,0);
    mpn_mul_n(z,a+l,b+2*l,l);
    (void)mpn_add(p,p,4*l,z+l,l);
    mpn_mul_n(z,a+2*l,b+l,l);
    (void)mpn_add(p,p,4*l,z+l,l);
    j_outer(p,z,a,b,l);
}

/* Eight W-by-W products. Same certified bound 0 <= a*b/W^4-p < 10.
 * Signed degree-three contributions round toward minus infinity.
 */
static inline void j_upper8(mp_ptr p, mp_ptr z, mp_srcptr a, mp_srcptr b, mp_size_t l) {
    assert(l>0 && !mpn_zero_p(a+3*l,l) && !mpn_zero_p(b+3*l,l));
    int sign = j_cross(z,p,a,b,l,3,1);
    long carry = 0;
    if (sign > 0) carry = -(long)mpn_neg(p,z,2*l);
    else mpn_copyi(p,z,2*l);
    sign = j_cross(z,p+2*l,a,b,l,2,1);
    if (sign > 0) {
        carry -= (long)mpn_sub(p,p,2*l,z+l,l);
        if (!mpn_zero_p(z,l)) carry -= (long)mpn_sub_1(p,p,2*l,1);
    } else carry += (long)mpn_add(p,p,2*l,z+l,l);
    /* p[0:2l] + carry*W^2 now equals -D31 + floor(-D21/W). */
    sign = j_cross(z,p+2*l,a,b,l,3,2);
    mpn_zero(p+2*l,2*l);
    if (carry < 0) (void)mpn_sub_1(p+2*l,p+2*l,2*l,(mp_limb_t)-carry);
    else p[2*l] = (mp_limb_t)carry;
    j_minus_cross32(p,z,l,sign);
    /* Add A(W^2+W+1) + B(W+1) + C + floor(B/W)+floor(C/W). */
    mpn_mul_n(z,a+3*l,b+3*l,l);
    j_top_add(p,z,l,2);
    j_top_add(p,z,l,1);
    j_top_add(p,z,l,0);
    mpn_mul_n(z,a+2*l,b+2*l,l);
    j_top_add(p,z,l,1);
    j_top_add(p,z,l,0);
    (void)mpn_add(p,p,4*l,z+l,l);
    mpn_mul_n(z,a+l,b+l,l);
    j_top_add(p,z,l,0);
    (void)mpn_add(p,p,4*l,z+l,l);
    j_outer(p,z,a,b,l);
}
#endif
