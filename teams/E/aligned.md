# Aligned block dictionaries without the Subspace Theorem

Continue the arithmetic orbit of 8. Let \(W_L\) be its first \(L\)
parities, \(q=2/3\), and \(G(w)=\sum_{j<|w|}w_j q^j/3\) as in
[the fixed-seed proof](proof.md). In particular
\(8-G(W_L)=q^L x_L\), and \(0\le G(w)<1\) for binary \(w\).

## A concrete finite exclusion

**Theorem A.** For every \(n\ge3\), at least three distinct binary
words occur among
\[
 W_{5n}[jn:(j+1)n],\quad j=0,1,2,3,4 .
\]
For \(n=2\) the third distinct block first occurs at block 7 counting
from 1. For \(n=1\) there are only two possible bits.

**Shifted version.** For \(n\ge1\) and any integer \(t\ge0\)
with \(x_{t+3n}\le 2^{2n}\), the five consecutive length-\(n\)
blocks beginning at \(t\) include at least three different words.
The [Lean proof](Aligned8.lean) checks this, the unshifted theorem
and the two-bit residue calculation using only Std.

### A direct proof by integer quotients

Set \(N=2^n,\ M=3^n,\ X_j=x_{t+jn}\). The block at \(j\)
is determined bijectively by \(X_j\bmod N\), by
[the residue test](Seed8.lean). If \(X_j=X_i+Nu\), then
\[
                         X_{j+1}=X_{i+1}+Mu
\]
by taking the \(n\) equal parity steps. For \(i<j\le3\), any
such \(u\) has \(0<u<N\) by \(X_3\le N^2\) and strict growth.
Thus the two successors must have different residues, since
\(N\) is coprime to \(M\).

The first two residues differ. Indeed \(H^2(x)-1\ge2(x-1)\)
for all \(x\ge1\), giving \(N(X_1-1)+1\le X_3\le N^2\)
and hence \(X_0<X_1\le N\). Denote these two residues by \(A,B\).
Suppose the five residues use only \(A,B\). The third repeats
some \(X_i\), \(i\in\{0,1\}\), with the residue of \(X_{i+1}\)
necessarily \(B\) in either case. The successor rule implies that
the fourth residue is \(A\), then that the fifth is also \(A\).
Write
\[
          X_2=X_i+Nu,\quad X_3=X_0+Nv .
\]
Here \(0<u<v<N\), by \(X_3>X_2,\ X_i\ge X_0\).
Applying the exact rule to both equalities gives
\[
           M(v-u)=(X_4-X_3)+(X_{i+1}-X_1).
\]
Both terms on the right are divisible by \(N\). This contradicts
\(0<v-u<N\), proving the shifted claim.

At \(t=0\) the size condition holds for all \(n\ge13\) since
\(8\cdot27^{13}\le32^{13}\) and \(x_{3n}\le8(3/2)^{3n}\).
For \(3\le n<13\) the first three residues are distinct except
at \(n=4\), where residues 0, 2, 3 in zero-based **block index**
give three different values. At \(n=2\) the initial residues
are \(0,2,0,2,2,2,1\). All these finite checks are in the
same Lean file. \(\square\)

### An independent polynomial proof for the unshifted statement

Suppose up to two length-\(n\) words suffice. Denote their
values under \(G\) by \(a,b\), repeating the word in case of just one.
Let \(S(Z)=\sum_{j=0}^4 s_j Z^j\), where \(s_j\) is 0 or 1 according
to which word occurs, \(U(Z)=(1-Z)S(Z)\), and \(z=q^n\). Put
\(Y=8(1-z)-a,\ V=b-a\). Then
\[
 Y-VU(z)=z^5((1-z)x_{5n}-a). \tag{26}
\]
Indeed the base contribution to \(G\) is
\(a(1-z^5)/(1-z)\), and the correction is \(VS(z)\).
Both \(3^nY,3^nV\) are integers.

Choose a nonzero integer polynomial \(Q\) of degree at most 2 whose
product with \(U\) has zero coefficients in degrees 3 and 4.
The two equations in three unknowns have coefficients in
\(\{-1,0,1\}\). The cross product of independent rows suffices. For
rank one use a two-entry perpendicular vector, and for rank zero use
1. Thus every coefficient of \(Q\) can be bounded by 2 in magnitude.
Put \(P=(QU)_{\le2}\). Its coefficients have magnitude at most 6,
and \(QU-P\) is divisible by \(Z^5\). With \(s=\operatorname{ord}_0 Q\)
divide both \(P,Q\) by \(Z^s\), calling the quotients \(P',Q'\).
Then \(P'(0)=s_0 Q'(0)\), and (26) gives
\[
 A=3^{(3-s)n}(YQ'(z)-VP'(z))\in\mathbb Z,\qquad
 2^{(5-s)n}\mid A.
\]
For \(n\ge20\) we have \(z<1/10\). The constant part of the
parenthesis (holding \(Y,V\) fixed) has magnitude at least \(7-8z\),
because \(a+s_0V\) is a binary word value. The remaining terms are
bounded by \(22z/(1-z)\) using \(|Y|\le8, |V|\le1\). Thus \(A\ne0\),
but
\[
 |A|\le 3^{(3-s)n}\frac{22}{1-z}
 <25\cdot 3^{(3-s)n}<2^{(5-s)n}.
\]
The last inequality follows from \(32^{20}>25\cdot27^{20}\)
and \((2^{5-s}/3^{3-s})=(32/27)(3/2)^s\). This contradiction
settles \(n\ge20\). For \(3\le n\le19\) the first three blocks
are distinct except at \(n=4\), where the first four are
0001, 0001, 0101, 1100. At \(n=2\) the first seven are checked in
[the finite verifier](check_aligned.py). \(\square\)

## Uniform exclusion for arbitrary fixed alphabet size

**Theorem B.** Given \(m\ge1\), there is a terminating algorithm
producing integers \(n_0,H\) such that for **every** \(n\ge n_0\),
the first \(H\) aligned length-\(n\) blocks include more than \(m\)
different words. The dictionary and its schedule may vary with \(n\).
This is effective in the computability sense. The algorithm below
is deliberately exhaustive. Theorem A gives an inexpensive explicit
alternative for \(m=2\).

The qualitative existence also follows from [the copy bound](proof.md)
by retaining only the first occurrence of each word. Here we give a
separate proof with a terminating finite-certificate search. The idea
of a dimension count with powers of a relation is inspired by
[Adamczewski and Faverjon, §2](https://arxiv.org/pdf/2210.14528).
There is no functional equation assumed for the schedule in this proof.

### A. A search using finite data

Use the polynomial ring \(R=\mathbb Q[Z,Y_1,\ldots,Y_m]\).
Suppose \(H\) blocks of length \(n\) are labeled by
\(s_j\in\{1,\ldots,m\}\) for \(0\le j<H\). Use \(z=q^n\)
and let \(y_i\) be the value under \(G\) of the word with label \(i\),
setting unused values to zero. For \(h\le H\), define
\[
 f_h=8-\sum_{j<h}Y_{s_j}Z^j .
\]
Then \(0\le y_i<1,\ 3^ny_i\in\mathbb Z\), and
\(|f_h(z,y)|_2\le2^{-nh}\). This holds for every initial portion
of the schedule. Assign to each polynomial the truth value of
“its evaluation is zero”.

Consider abstract infinite schedules and truth assignments to all
rational polynomials. Enumerate the following finite constraints.
Each constraint is sound for actual evaluations once \(H\) and \(n\)
exceed effectively computable bounds for that constraint.

1. The polynomials marked zero constitute a proper prime ideal \(I\).
   Enumerate the zero, unit, addition, multiplication, and product
   implication tests on individual polynomials or pairs.
2. No nonzero member of \(\mathbb Q[Z]\) is marked zero. For a fixed
   polynomial divide by its lowest power of \(Z\). Its constant term
   dominates the remaining terms for all sufficiently small \(z>0\),
   with an explicit threshold from the sum of absolute coefficients.
3. No polynomial \(8-Y_{s_0}+ZP\) with \(P\in R\) is marked zero.
   Indeed \(8-y_{s_0}\ge7\) and \(|zP(z,y)|\le z\|P\|_1\), where
   the norm is the sum of absolute coefficients.
4. For every \(D\ge1\), every polynomial \(Q\) of total degree at
   most \(D\), and all polynomial identities in \(R\) of the form
\[
 Q=U f_{2D}+VZ^{2D}+\sum_i C_i P_i, \tag{27}
\]
   if all \(P_i\) are marked zero then \(Q\) is marked zero.
   The identity uses just \(2D\) labels. Enumerate rational
   polynomials and check the identity by exact coefficient comparison.

To see soundness of rule 4, clear all rational coefficients in
(27) by a common positive integer \(A\), in particular making
\(AQ,AU,AV\) integral. If the premises hold, then
\(3^{Dn} A Q(z,y)\) is an integer divisible by \(2^{2Dn}\).
Its absolute value is at most \(3^{Dn}\|AQ\|_1\), which is strictly
smaller than \(2^{2Dn}\) whenever \((4/3)^{Dn}>\|AQ\|_1\).
This gives a computable threshold.

Enumerate these constraints fairly, for example by increasing total
encoding length. After each finite stage test all assignments to the
finitely many flags and labels mentioned. Stop when none survive.
Return the maximum of the length requirements and the maximum of
the sufficient thresholds for \(n\), increased by one if needed for
strict inequalities. If no finite stage failed, successive infinite
pigeonhole extractions on the countably many flags and labels would
give a single infinite assignment satisfying every constraint. We
rule this out next.

### B. An algebraic fact about bounded-coefficient series

Fix an infinite schedule and let
\(g_i(Z)=\sum_{j:s_j=i} Z^j\), \(K=\mathbb Q(Z)\),
\(F=K(g_1,\ldots,g_m)\subset\mathbb Q((Z))\).

**Claim.** Every element of \(F\) algebraic over \(K\) belongs to \(K\).

Indeed, write such an element as a ratio of integer series converging
on \(|Z|<1\), by clearing rational denominators in an expression in
the \(g_i\). Multiply by the leading coefficient of a nontrivial
polynomial equation over \(\mathbb Z[Z]\) to obtain an element \(u=A/B\)
satisfying a monic equation of degree \(d\) over \(\mathbb Z[Z]\).
Here \(A,B\in\mathbb Z[[Z]]\) converge on the open disk, \(B\ne0\).
A negative Laurent order would make the leading term of the monic
equation uniquely lowest, so \(u\in\mathbb Q[[Z]]\).

All \(B^{d-1}u^j\) for \(j\ge0\) have integer coefficients, using
the ratio for \(j<d\) and the monic recurrence afterwards. Induct on
the coefficients of \(u\). Subtract its already integral prefix
\(P\) of degree below \(k\). By the binomial theorem
\(B^{d-1}(u-P)^j\) is integral for every \(j\). At the lowest possible
degree \(\operatorname{ord}(B^{d-1})+kj\) its coefficient is a fixed
nonzero integer times \(u_k^j\). A rational number whose powers have
bounded denominators is integral. This proves \(u\in\mathbb Z[[Z]]\).

The quotient \(u\) is meromorphic in the unit disk. Its monic
polynomial equation bounds it uniformly there by the usual polynomial
root bound, since all coefficients are polynomials bounded in the
disk. Any apparent poles are removable. Integrating the squared
modulus on circles of radius \(\rho<1\) bounds
\(\sum |u_k|^2\rho^{2k}\) uniformly. Letting \(\rho\) increase to 1
shows only finitely many integral coefficients can be nonzero.
Thus \(u\) is a polynomial, proving the claim.

### C. Multiplication by the schedule relation is injective

Suppose a full assignment survives. Its prime ideal \(I\) misses the
nonzero elements of \(\mathbb Q[Z]\). Put
\[
 A=R/I,\quad A_K=A\otimes_{\mathbb Q[Z]}K,\quad
 S=\mathbb Q[[Z]][Y_1,\ldots,Y_m]/I\mathbb Q[[Z]][Y_1,\ldots,Y_m],
 \qquad f=8-\sum_iY_i g_i .
\]
We use the basic Hilbert basis theorem and the weak Nullstellensatz
over a field (equivalently Zariski's lemma for finitely generated
field algebras). Here are the details about extending scalars.

* \(A_K\) is a domain, being a localization of \(A\). The map
  \(S\longrightarrow A_K\otimes_K\mathbb Q((Z))\) is injective.
  Indeed \(\mathbb Q[[Z]]\) is torsion-free, hence flat, over the PID
  \(\mathbb Q[Z]\), so tensoring the inclusion \(A\hookrightarrow A_K\)
  preserves injectivity. One way to see this flatness is to write
  the module as the directed union of its finitely generated free
  submodules. Inverting nonzero polynomials in \(\mathbb Q[[Z]]\)
  gives \(\mathbb Q((Z))\).
* \(A_K\otimes_K F\) is a domain. First, for every finite extension
  \(E/K\), the tensor \(E\otimes_K F\) is a field. By the primitive
  element theorem in characteristic zero, use one irreducible
  polynomial over \(K\). A monic factor over \(F\) would have
  coefficients algebraic over \(K\), hence in \(K\) by the claim.
  Now suppose two nonzero elements of \(A_K\otimes_K F\) multiply to
  zero. Expand them in a \(K\)-basis of \(F\) and choose one nonzero
  \(A_K\)-coefficient from each. Localize \(A_K\) at their nonzero
  product. Take any maximal ideal of this finitely generated nonzero
  \(K\)-algebra. Its residue field \(E\) is finite over \(K\) by
  Zariski's lemma. Both elements remain nonzero in \(E\otimes_K F\)
  by the basis expansion, a contradiction.
* The image of \(f\) in \(S\) is nonzero. Otherwise reduction modulo
  \(Z\) gives \(8-Y_{s_0}\) in the image of \(I\) in \(\mathbb Q[Y]\).
  Lifting the polynomial multipliers of a finite ideal expression
  gives a member \(8-Y_{s_0}+ZP\in I\), forbidden by rule 3.
  Under the injection above \(f\) already belongs to the domain
  \(A_K\otimes_K F\). Multiplication by \(f\) is injective there.
  Extension from the field \(F\) to \(\mathbb Q((Z))\) preserves
  injectivity, hence multiplication by \(f\) is injective on \(S\).

### D. The finite-dimensional contradiction

Let \(h(D)\) be the dimension of the image of polynomials of total
degree at most \(D\) in \(A\). We have \(1\le h(D)\le(D+1)^{m+1}\).
Put \(J=5^{m+2}\). For arbitrarily large \(D\),
\(h(5D)\le J h(D)\), since eventual failure would contradict the
polynomial growth bound by iteration.

For each \(0\le j\le J\) there exists a constant \(c_j\) such that,
for \(s\ge c_j\) and \(v\in S\),
\[
 f^j v\in Z^s S\ \Longrightarrow\ v\in Z^{s-c_j} S. \tag{28}
\]
Indeed \(\mathbb Q[[Z]]\) is a DVR and \(S\) is Noetherian by the
Hilbert basis theorem. The increasing kernels of multiplication by
\(Z^\ell\) on \(S/f^jS\) stabilize at some \(c_j\).
Writing \(f^j v=Z^s w\) then gives \(Z^{c_j}w=f^j u\), and cancellation
of \(f^j\) proves (28).

Choose one of the above \(D\) larger than \(J\) and every \(c_j\).
Use a rational space of polynomial representatives of degree
at most \(D\) mapping isomorphically to the degree-\(D\) image in \(A\).
For \(Q_0,\ldots,Q_J\) from this space, truncate
\[
 \sum_{j=0}^{J} Q_j f^j
\]
at powers \(Z^{3D}\) and higher. The total degree of the result is at
most \(5D\) since its \(Y\)-degree is at most \(D+J\).
Mapping that truncation into \(A\) imposes at most \(h(5D)\)
linear constraints on \((J+1)h(D)\) parameters. Choose a nonzero
tuple with zero image, and let \(j_0\) be the least index with
\(Q_{j_0}\ne0\). In \(S\) the original sum lies in \(Z^{3D}S\).
By (28),
\[
 Q_{j_0}+\sum_{j>j_0}Q_j f^{j-j_0}\in Z^{2D} S.
\]
Modulo \(Z^{2D}\) the formal series ring reduces to the polynomial
ring modulo that power. Thus \(Q_{j_0}\) admits identity (27) with
premises in \(I\), since \(f\equiv f_{2D}\pmod{Z^{2D}}\). Rule 4
forces \(Q_{j_0}\in I\), impossible for a nonzero member of the
representative space. This rules out a full assignment and proves
termination. \(\square\)

The proof uses neither a distribution assumption nor an effective
version of the Subspace Theorem. The general search is a computability
result. Only the small two-label case is implemented here.

## Exclusion of exponentially growing substitutions

Let a substitution \(\sigma\) on a finite alphabet be prolongable
on a letter \(a\). Let \(\phi\) be a letter-to-word morphism giving an
infinite output, with \(L_j=|\phi(\sigma^j(a))|\) nondecreasing and
\(\limsup_j L_j^{1/j}>1\). This includes the standard case of a coding
of an exponentially growing fixed point. The continued parity word
of 8 cannot be this output, even after a finite prefix.

To prove it, discard unreachable letters. For each remaining \(b\)
fix \(c_b\) with \(b\) occurring in \(\sigma^{c_b}(a)\), and let
\(c_*=\max c_b\). Then
\(\sum_b|\phi(\sigma^j(b))|\le m L_{j+c_*}\) for \(m\) letters.
For any fixed \(h>c_*\), the prefix \(\phi(\sigma^{j+h}(a))\)
is a concatenation of at most \(|\sigma^h(a)|\) pieces from those
\(m\) words. The first occurrence of each costs at most
\(mL_{j+c_*}\) total and all later occurrences are backward copies.
A finite initial prefix adds a constant cost. By [Theorem 1](proof.md),
eventually \(L_{j+h}\le 4m L_{j+c_*}\). Iterating the inequality for
each fixed \(h\) gives \(\limsup_j L_j^{1/j}\le(4m)^{1/(h-c_*)}\).
Letting \(h\) grow gives the contradiction. This last corollary uses
the copy theorem for unequal piece lengths. It does not exclude
all substitutions of polynomial growth.
