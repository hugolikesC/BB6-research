# Can digit counts pay for Antihydra's long odd runs?

## A universal potential obstruction

Use the arithmetic map \(H(x)=\lfloor3x/2\rfloor\), starting from
any integer \(x\ge2\). Write
\[
 B_j(x)=\sum_{i=0}^{j-1}\bigl(2-3(H^i(x)\bmod 2)\bigr).
\]
The [blank-tape reduction](README.md) asks whether \(B_j(8)\ge0\)
for every \(j\ge0\). A natural approach would be to exhibit a
nonnegative potential \(V\) with \(V(8)=0\) and
\[
             V(H^j(x))\le V(x)+B_j(x).
 \tag{1}
\]
For even inputs one can check this on whole maximal pairs. If
\(r=v_2(x),\ y=3^r x/2^r,\ s=v_2(y-1)\), the first pair
ends at \(3^s(y-1)/2^s+1\) after \(j=r+s\) steps, with
\(B_j=2r-s\). Its minimum credit occurs at an endpoint.

This note rules out a class of such arguments even with adaptive
grouping and many exceptions. A potential is allowed to add scores
as it reads all the digits of a large integer. The total score can
be unbounded, in contrast to a finite automaton's acceptance bit.
[The aligned-digit theorem reported by Claire Wang](https://sciscape.io/p/b650d4b09a758821d98dec97b93a493556ed451a48101d5eab588b3b1263adc6)
and [the digit note](digit.md) concern acceptance tests on both
counters. For related finite-window score obstructions for a different
map, see [this Collatz study](https://rstation.ai/problems/collatz/papers/189/v1).
The argument here is specific to the arithmetic map above and the
allowed growth of the potential. It does not determine the sign of
the credit at seed 8.

### Permitted digit statistics

Take any finite family of complete deterministic finite automata.
Each has its own integer base \(b\ge2\) and reads the canonical
digit string of \(x\), either from the most significant or from
the least significant end. Record for each automaton the empirical
frequency of every edge, specified by a source state and a digit.
Thus an edge used \(m\) times on an input of length \(l\) has
frequency \(m/l\). Denote the vector of all such frequencies by
\(f(x)\).

For a continuous real function \(G\) on the product of the
frequency simplices, consider
\[
             V(x)=\log x\,(G(f(x))+o(1)).
 \tag{2}
\]
The error is uniform as \(x\) tends to infinity in the stated
domain. Logs in this note are natural. This includes counts of all
occurrences of any fixed digit words, arbitrary sums of fixed real
edge weights, and finite minima or maxima of such scores. The
conversion from digit length to \(\log x/\log b\) costs only
\(O(1)\). Bounded additive terms and arbitrary terms of size
\(o(\log x)\) are allowed.

### Theorem

One may use either of two clocks.

* In the ordinary clock each step is one application of \(H\).
* In the paired clock start at an even integer and take one whole
  maximal even run followed by one whole maximal odd run per step.

Let \(D\) be the whole domain for the chosen clock, or any infinite
ultimately periodic subset closed under the corresponding step.
For example one may restrict to the image of \(H^d\) for any
fixed \(d\), intersecting with the evens in the paired case. Indeed
\(H^d(2^d q+r)=3^d q+H^d(r)\), and the image is closed under
further applications of \(H\).

Let \(V\) be bounded below on \(D\) and of the form (2).
For any positive integer function \(k(x)=o(\log x)\) and any
\(0<\varepsilon<1\), there are
\[
                          X^{1-o(1)}
 \tag{3}
\]
distinct inputs \(x\le X\) in \(D\) such that, **for every**
choice of 1 through \(k(x)\) steps of the chosen clock,
\[
       V(H^j(x))-V(x)-B_j(x)>(1-\varepsilon)j .
 \tag{4}
\]
Here \(j\) always counts elapsed *ordinary* steps, including all
terms of every complete pair used. The meaning of (3) is that
the logarithm of the number of distinct inputs, divided by
\(\log X\), tends to 1. It need not be a positive proportion.

The theorem still holds for a countable family of automata and
continuous \(G\) in the product topology. In particular it covers
dependence on the frequencies of every finite word in every integer
base, provided the resulting functional is continuous.

So (1) cannot hold universally, even after removing
\(O(X^{1-\eta})\) exceptional inputs up to \(X\) for fixed
\(\eta>0\). A method that groups several steps can also fail
inside a group, but (4) already rules out even the endpoint
inequality. This does not preclude an estimate proved only on the
sparse orbit from 8, or a potential outside (2).

## 1. Typical behavior of a finite automaton

Call a strongly connected component of an automaton *closed* if
no digit edge leaves it. Each closed component \(A\) has a
canonical frequency vector \(\pi_A\) under independent uniform
digits. The state transition matrix \(T\) within \(A\) averages
over the digits. Its right eigenspace at 1 consists of constants,
by applying the maximum principle to a state where a harmonic
function has its maximum and then using strong connectivity.
A stationary probability vector exists by taking a limit point of
Cesàro averages of the state distributions. It is unique by the
dimension of the eigenspace, and each coordinate is positive by
connectivity. Give each edge probability equal to the stationary
mass of its source divided by the base. This is \(\pi_A\), with
zero entries outside the component.

For any fixed tolerance \(\xi>0\) call a word *good* for this
automaton if

1. from every state it enters a closed component by the end, and
2. from every state already in a closed component \(A\), its edge
   frequencies are within \(\xi\) of \(\pi_A\) in every coordinate.

For a uniform word of length \(l\) the probability of failure
is \(O(e^{-c l})\) for some \(c>0\). Indeed, from any state there
is a path of bounded length to a closed component. Independent
blocks thus give exponential decay of the first failure probability.

For the second claim, fix an edge indicator \(g(s,d)\) with
stationary mean \(\mu\), and let \(r(s)\) be its average over
digits from state \(s\). The equation
\[
                 (I-T)u=r-\mu
\]
has a solution by the stationary mean and the rank calculation
above. With \(s'\) the next state, the variable
\(g(s,d)-\mu+u(s')-u(s)\) is bounded and has conditional mean
zero. For any such variable \(Z\) with \(|Z|\le C\), Taylor's
formula gives
\(\mathbb E(e^{h Z}\mid\text{past})\le e^{C' h^2}\)
for \(|h|\le1\) and a fixed \(C'\). Iterating and using Markov's
inequality with sufficiently small fixed \(h\) of either sign
gives exponential bounds for the sum departing from zero by more
than \(\xi l/2\). The bounded telescoping error is absorbed for
large \(l\). Sum over the finitely many edges and starts.

If a digit string is divided into good blocks apart from a small
fraction of digits, the entire frequency vector is close to the mean
of a closed component. The first good block leads into a closed
component, and each further good block has the required frequencies.
The cost is at most \(\xi\) plus the fraction of omitted digits
and the relative length of the first good block. This works for
either reading direction by taking the blocks in that direction.

## 2. Forcing the least expensive initial components

For now there are finitely many automata. Call a tuple of closed
components attainable if some sufficiently large integer in \(D\)
ends in those components in all the automata. Fix once and for all
a cutoff above the onset of periodicity of \(D\) in this definition.
Such tuples exist. For each automaton the number of integers up to
\(X\) failing to reach any closed component is \(o(X)\), by
counting the exceptional words at each length using Section 1.
Removing finitely many such sets leaves integers in \(D\), since
\(D\) has positive density.

For a tuple \(A\) write \(\pi_A\) for its concatenated vector
of closed-component means. Choose a tuple minimizing \(G(\pi_A)\)
over the attainable tuples, let its value be \(\mu_*\), and
choose a witnessing integer \(z\in D\).

Fix a constant \(C\ge6\log2\). The construction below will use
integers \(x\) in an interval \(I_n\) with endpoints and length
all comparable to \(e^{Cn}\), and with
\[
                 x\equiv z\pmod M,\qquad M=2^l m,\quad m\text{ odd}.
 \tag{5}
\]
Include in \(M\) the period of \(D\) and, for each automaton reading
least significant digits first, the power of its base whose exponent
is the length of the representation of \(z\). Thus the input begins
with the prescribed digits in each such reading, placing it in the
desired closed component. The integer \(x\) also belongs to \(D\).

For the most-significant-first automata choose \(I_n\) to prescribe
the same starting words. Here is a simultaneous construction.
For the finitely many relevant bases \(b\), we can choose
\(t_n=Cn+O(1)\) within a fixed arbitrarily small \(\delta>0\)
of a multiple of each \(\log b\). Indeed, the closure of the
line \(t\mapsto(t\bmod\log b)_b\) in the product of circles is
compact. Cover it by finitely many radius-\(\delta\) balls around
points of the line. Subtract from \(Cn\) the parameter of a center
whose ball contains its image. This gives \(t_n\). Choose
\(\delta\) so that \(\log(z+1/2)\) has distance greater than
\(2\delta\) from both \(\log z\) and \(\log(z+1)\).
Take as \(I_n\) the interval whose logarithms are within
\(\delta\) of \(t_n+\log(z+1/2)\). For large \(n\) its integers
begin with the digits of \(z\) in all these bases. This choice
also works with no such automata by using \(t_n=Cn\).

## 3. A progression forcing a long odd run

Put \(j=\lfloor(\log_3 n)/3\rfloor\), so \(j\to\infty\)
and \(3^j\asymp n^{1/3}\). We impose
\[
  H^l(x)=\frac{2^j(1+2^n v)}{3^j}
 \tag{6}
\]
for a positive integer \(v\). To combine this with (5), let
\(a_0=H^l(z)\) and write
\[
 x=z+\frac{2^l}{3^{l+j}}(2^j-3^j a_0+2^{n+j}v).
 \tag{7}
\]
The expression in parentheses must be divisible by \(3^{l+j}m\). There is
one residue class for \(v\) modulo this odd number. Write
\(v=v_0+3^{l+j}m p\) with the least nonnegative representative
\(v_0\). Formula (7) is an arithmetic progression of step
\(2^{l+j+n}m\) in \(x\). Its terms in \(I_n\) correspond to a
consecutive interval of
\[
             N_n=\exp((C-\log 2)n+o(n))
 \tag{8}
\]
integers \(p\), all with \(v>0\) for large \(n\).
The identity \(H^l(z+2^l u)=H^l(z)+3^l u\) verifies (6).

After the first \(l\) arbitrary parities, the next \(j\) values are
even. The next \(n\) values are odd, since the value after
\(l+j+i\) steps for \(0\le i\le n\) is
\(1+3^i2^{n-i}v\). Put
\[
 y_0=1+3^n v,\qquad y_t=H^t(y_0),\qquad
 \rho=\log(3/2).
\]
The subscript zero here refers to the end of the forced run, which
need not be the end of a maximal odd run. Choose an integer \(T=T_n\)
with
\[
 \sqrt n\le T=o(n),\qquad
 T\ge 32\max_{2\le u\le\exp((C+\rho+1)n),\ u\in D} k(u).
 \tag{9}
\]
Such a choice is possible since \(k(u)=o(\log u)\). For all
\(0\le t\le2T\) the elementary growth bounds
\[
 1+(x-1)\lambda^r\le H^r(x)\le x\lambda^r,
 \qquad \lambda=3/2,
\]
give, uniformly,
\[
 \log x=Cn+O(1),\quad
 \log y_t=(C+\rho)n+o(n),\quad
 B_{l+j+n+t}(x)\le -n+o(n).
 \tag{10}
\]
The credit inequality uses only that each of the \(l+j+t\) other
steps earns at most two.

Choose \(p\) uniformly on the interval of (8). The parity word
of length \(2T\) starting at \(y_0\) differs from a uniform
binary word in total variation by \(o(1)\). Indeed \(y_0\) is
an affine function of \(p\) with odd coefficient, and
\(2^{2T}/N_n=o(1)\). Seeds modulo \(2^r\) and their first
\(r\) parities correspond bijectively. Increasing a seed by
\(2^i\) preserves its first \(i\) parities and increases the
next value by the odd number \(3^i\). Thus with probability tending
to one there are at least \(T/16\) transitions from odd to even
between \(y_T\) and \(y_{2T}\). It suffices to use disjoint
adjacent pairs of parities in that segment. Under the uniform
law their count of occurrences of 10 has mean
\(\lfloor T/2\rfloor/4\) and variance \(O(T)\).

## 4. Digit statistics of both endpoints

We prove the following simultaneous approximation, for every
fixed tolerance \(\eta>0\). With probability tending to one
over the choice of \(p\), all the digit readings of \(x\) and
**every** \(y_t\) with \(T\le t\le2T\) end in closed components.
The edge frequencies in each reading differ from the corresponding
closed-component means by at most \(\eta\) in each coordinate.
For \(x\) the components are the prescribed ones from Section 2.
The proof treats the two prime-power bases separately where forced
residues obstruct direct uniformity.

### 4.1. Random blocks away from prime-power restrictions

Write \(w=x\) or \(w=y_t\), and let \(q=2\) in the former
case and \(q=3\) in the latter. The integers \(w\) are in a
progression of step \(G=mq^{n+O(T+\log n)}\). For \(y_t\) we
first condition on \(p\) modulo \(2^t\), since
\(H^t(u+2^t r)=H^t(u)+3^t r\). In that case the step is
exactly \(m3^{l+j+n+t}\), and the number \(D_n\) of terms
is either \(\lfloor N_n/2^t\rfloor\) or
\(\lceil N_n/2^t\rceil\). For \(x\) the step is \(m2^{l+j+n}\)
and the number of terms is \(N_n\). In both cases
\[
 \log D_n=(C-\log2)n+o(n),\qquad
 \log(D_n G)=C_w n+O(T+\log n)
\]
where \(C_x=C\) and \(C_{y_t}=C+\rho\). The interval occupied
by the progression has length comparable to the magnitudes of
its terms, uniformly in the conditioning residue.

Fix an automaton and base \(b\), and a block length
\(u=\lceil A\log n\rceil\), with \(A\) chosen so that
Section 1 bounds the fraction of bad blocks by \(O(n^{-6})\)
for a tolerance \(\xi<\eta/4\). A block starting at position
\(s\) from the right, numbered from zero, is
\(\lfloor w/b^s\rfloor\bmod b^u\). Reversing its order for the
other reading convention preserves uniformity. Put
\(J=\lceil\sqrt{nT}\rceil\), so \(T=o(J)\) and \(J=o(n)\).
Work in the range
\[
               J\le s,\qquad s+u\le C_w n/\log b-J .
 \tag{11}
\]
This omits only \(o(n)\) digits. Two elementary estimates suffice.

* If \(b^{s+u}\le q^{2n}\), the residue of \(w\) modulo
  \(b^{s+u}\) differs from uniform on its coset modulo
  \(g=\gcd(G,b^{s+u})\) by at most
  \(b^{s+u}/D_n\) in total variation. This follows by counting
  complete periods. Projecting the coset to the block gives an
  additional total variation error at most \(g/b^s\), since
  each length-\(b^s\) interval has its coset count within one
  of the average. The first error is exponentially small since
  \(C-\log2\ge5\log2>2\log3\). If \(b=q^a b_0\)
  with \(b_0>1\), the second is at most
  \(m q^{au}/b_0^s\), smaller than every inverse power of
  \(n\) in (11). For \(b=q^a\) the same conclusion holds
  when \(s\log b\ge n\log q+J\), by \(g\le G\).
* If \(b^{s+u}>q^{2n}\), then \(G/b^s\) is exponentially
  small. Over each complete length-\(b^{s+u}\) period, the counts
  in the \(b^u\) block intervals differ by at most one. Allowing
  the two partial end periods gives total variation error
  \[
         O\bigl(G/b^s+b^{s+u}/(D_nG)+1/D_n\bigr).
  \]
  Again this is smaller than every inverse power in (11).

Thus except for the low digits when \(b\) is a power of the
indicated prime, all blocks in (11) outside a band of \(O(J)\)
digits around \(s\log b=n\log q\) are good with probability
\(1-O(n^{-6})\) per block. These bounds hold uniformly in the
conditioning, so they hold unconditionally.

### 4.2. Low ternary digits of every \(y_t\)

Let \(b=3^a\) and \((s+u)\log b\le n\log3-J\)
in (11). Iteration gives
\[
  2^t y_t=3^{n+t} v+c_t,\qquad 1\le c_t\le 3^t .
\]
For example \(c_0=1\) and
\(c_{t+1}=3c_t-2^t(y_t\bmod2)\). The lower bound follows
by induction from \(c_t\ge2^t\). The residue
\(c_t\bmod2^t\) is \(-3^{n+t}v\bmod2^t\), uniform up to
total variation error \(2^t/N_n\) under the **unconditioned**
choice of \(p\).

Set \(S=b^s\), let \(r=y_t\bmod S\), and put
\(d=(2^t r-c_t)/S\). This is an integer because
\(S\mid3^{n+t}\). Also \(0\le d<2^t\), since \(c_t<S\)
by \(s\ge J\). Modulo \(2^t\), the value of \(d\)
equals \(-S^{-1}c_t\). It is therefore nearly uniform on the
whole interval \([0,2^t)\). The block of interest satisfies
\[
       2^t\lfloor y_t/S\rfloor\equiv-d\pmod{b^u},
\]
since \(b^{s+u}\mid3^{n+t}\). Its total variation distance
from uniform is at most \(2^t/N_n+b^u/2^t\). This is smaller
than every inverse power of \(n\), because \(t\ge T\ge\sqrt n\).
In particular the low ternary blocks are good with the same
probability bound as the other random blocks. The additional
\(o(n)\) steps after the forced odd run were needed here.
Exactly at the end of that run the first \(n\) ternary digits
would have been fixed by \(y_0\equiv1\pmod{3^n}\).

### 4.3. Low binary digits of \(x\)

Let \(b=2^a\). By (7),
\[
 x\equiv c/Q\pmod{2^{n+j+l}},\qquad
 Q=3^{l+j},\qquad c=zQ+2^l(2^j-3^j a_0).
 \tag{12}
\]
Here \(a_0=H^l(z)\) is the initial value from (7). The numerator is a unit modulo 3,
and \(|c|=O(Q)\). Thus the low binary digits are fixed, but
we will show that the proportion of bad blocks of a sufficiently
large **fixed** length is as small as desired.

For clarity write the digit recursion for \(c/Q\) modulo
successive powers of \(b\). Begin with \(A_0=c\) and choose
\(0\le d_i<b\) with \(A_i\equiv Qd_i\pmod b\). Set
\[
                       A_{i+1}=(A_i-Qd_i)/b.
\]
For every \(i\), \(A_i\equiv b^{-i}c\pmod Q\).
Also \(-Q<A_i<0\) once \(i\gg\log Q\). Indeed
\[
 A_i=\frac{c-Q\sum_{h<i}b^h d_h}{b^i}
\]
is strictly between \(-Q-1\) and 1 for such \(i\), and
cannot be 0 or \(-Q\) by the unit property.

Take blocks of a fixed length \(u_0\) at successive positions
spaced by \(u_0\). The residues \(A_i\bmod Q\) now cycle
over a coset of the subgroup generated by \(b^{u_0}\).
This subgroup contains all residues congruent to 1 modulo \(3^r\)
for a fixed \(r\) independent of \(n\). Indeed put
\(r=v_3(b^{2u_0}-1)\ge1\). Cubing a number \(1+3^r d\)
with \(3\nmid d\) raises the valuation of its difference from
one by exactly one. The order of \(b^{2u_0}\) modulo
\(3^{l+j}\) is therefore \(3^{l+j-r}\) for \(l+j>r\),
exactly the number of residues congruent to 1 modulo \(3^r\).

In a complete cycle the values \(A_i\) in \((-Q,0)\)
therefore form a union of complete classes modulo \(3^r\).
The block value is \(Q^{-1}A_i\bmod b^{u_0}\).
Since \(3^r\) and \(b^{u_0}\) are coprime, its distribution
over the cycle tends to uniform as \(Q\to\infty\), by
counting within each class. The period is at most \(Q=o(n)\).
Hence in the entire low region
\((s+u_0)\log b\le n\log2-J\) of (11), using \(u_0\)
in place of \(u\), disjoint blocks of length \(u_0\) have
frequencies tending to the uniform ones. The conclusion is independent
of the starting block offset. By Section 1 choose \(u_0\) large
enough that the bad fraction is below \(\eta/4\) eventually.

### 4.4. Combining the blocks

For each reading, partition the indicated regions into disjoint
blocks, ignoring at most one incomplete block at each end of a
region. Their orientation is the chosen reading direction.
There are \(O(n^2)\) random blocks in total over all the readings
and times under consideration, with probability \(O(n^{-6})\)
of failure for each. A union bound suffices. The deterministic
low binary blocks on the input have at most the prescribed small
bad fraction. All lengths lost near the ends and at the regime
changes are \(o(n)\), and the block lengths are \(o(n)\).
Section 1 now proves the simultaneous approximation.

## 5. Forcing violations and counting distinct inputs

Fix \(0<\varepsilon<1\) and choose a small \(\tau>0\).
For finite families take the tolerance in Section 4 sufficiently
small for \(G\) to vary by at most \(\tau\) at that tolerance.
The growth assumption in (2) bounds the additional error in
\(V/\log x\) by \(\tau\) for large inputs. For a countable family,
first approximate its continuous function within \(\tau\) by one
using only finitely many automata. This follows by compactness
of the countable product of compact simplices, or by the metric
which sums coordinate distances truncated at one with weights
\(2^{-j}\). Fixing all but finitely many coordinates to any
chosen constants gives the required approximation. Make the
choices in Section 2 for this finite function.

By Sections 3–4 a fraction tending to one of the inputs constructed
there has both the asserted frequencies and the asserted number of
transitions from odd to even. For every such input and each
\(T\le t\le2T\) for which \(y_t\in D\), we have
\[
 \frac{V(x)}{\log x}\le\mu_*+3\tau,\qquad
 \frac{V(y_t)}{\log y_t}\ge\mu_*-3\tau .
\]
The first claim uses the forced components. The second uses that
the terminal tuple is attainable and \(\mu_*\) is the minimum.
Boundedness below of \(V\) on \(D\) gives \(\mu_*\ge-3\tau\)
by the first inequality at arbitrarily large \(x\). Consequently
(10) gives
\[
 \frac{V(y_t)-V(x)}{n}
 \ge \rho\mu_*-3\tau(2C+\rho)-o(1)
 \ge -6\tau(C+\rho)-o(1).
 \tag{13}
\]
Take \(6\tau(C+\rho)<\varepsilon/2\).

Now start at such an \(x\) and attempt to cross time
\(l+j+n+T\) in the ordinary arithmetic index. At each visited
clock point \(u\), if it does not satisfy (4) for every allowed
group, choose a group witnessing its failure. The time increases
by at least one and each new clock point lies in \(D\).

The first chosen endpoint at or after that time is necessarily
some \(y_t\) with \(T\le t\le2T\). In the ordinary clock this
follows from (9). In the paired clock every transition from odd
to even ends a full pair since the original input is even.
The last group starts before the target time and contains at
most \(T/32\) pairs by (9). It cannot extend past the at least
\(T/16\) full-pair boundaries within the terminal window. All
starting points used for this argument lie below the upper limit
in (9), by monotonicity and (10). This also justifies applying
the chosen bound on \(k\) without any assumption on the duration
of a single pair.

If this process reaches the target time, summing the failed strict
inequalities (4) gives
\[
 V(y_t)-V(x)
 \le B_{l+j+n+t}(x)+(1-\varepsilon)(l+j+n+t)
 \le -\varepsilon n+o(n),
\]
contrary to (13). Thus a point satisfying (4) for every allowed
group occurs before that time.

By (8), the number of good initial choices is
\(\exp((C-\log2)n+o(n))\). Each such choice produces a violation
at one of \(O(n)\) ordinary times. At any fixed time the map
from initial values to current values is injective, since \(H\)
is strictly increasing on integers. Hence the number of distinct
violating values is at least the same exponential expression,
absorbing the factor \(O(n)\) into its \(o(n)\) term.
Their magnitudes are at most \(\exp((C+\rho)n+o(n))\).

For any fixed \(C\ge6\log2\) take
\(n=\lfloor\log X/(C+\rho+1)\rfloor\). The lower limit
of the logarithmic counting exponent up to \(X\) is at least
\[
                    \frac{C-\log2}{C+\rho+1}.
\]
The estimate holds for every such \(C\). Letting \(C\) grow
proves (3). This finishes the proof.

## 6. Scope and checks

The theorem concerns a universal bound in the indicated domain.
The witnesses may all be different from every member of the blank
orbit. In particular this argument does not rule out the existence
of a potential defined by the actual infinite future of a point, and
does not give a negative balance on the orbit of 8.

[check_potentials.py](check_potentials.py) tests the input progression,
the forced parities and endpoints, the two prime-power block formulas,
finite examples of simultaneous normal-looking endpoints and both
clock conventions. Run it with Python 3.9 or later and assertions
enabled. The universal claims use the proof above.
