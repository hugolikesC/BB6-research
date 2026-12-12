# Short asynchronous certificates with other tests and growing credit

## What is excluded

This strengthens [the asynchronous obstruction](asynchronous.md).
The counter \(x_t=H^t(8)\), \(H(x)=\lfloor3x/2\rfloor\), continues
regardless of credit. For any \(x\) write
\[
       B_j(x)=\sum_{i=0}^{j-1}(2-3(H^i(x)\bmod2)).
\]
A certificate assigning credit \(A\) to \(x\) is safe when
\(A+B_j(x)\ge0\) for all \(j\).

Use a fixed base \(B\ge2\) for the canonical counter digits. Allow
a finite list of rational relations \(R_i\) with independent
asynchronous runs, requiring **all** \(R_i(x,z_i)\). Here \(z_i\)
are auxiliary words, and the counter tape may be read from either
end. Additional restrictions on the tuple \(\mathbf z=(z_i)_i\)
are arbitrary. In particular several tapes may have to encode the
same credit. One can use a finite union of such systems with the
same counter base. A negative relation test is included only
when its complement is itself supplied by a rational relation.

For each tuple allow an extra filter \(F_{\mathbf z}\) of positive
integers and a credit \(A(x,\mathbf z)\) for accepted pairs.
Require safety whenever the graph tests pass, the tuple is allowed
and \(x\in F_{\mathbf z}\). We count a witness at \(x\) only if it
has the following property. Choose \(1\le h\le\operatorname{len}_B x\)
and positive moduli \(P,D\). For all sufficiently large integers
\(y\) with

* the same first \(h\) most significant digits as \(x\),
* \(y\equiv x\bmod P\) and
  \(\operatorname{len}_B y\equiv\operatorname{len}_B x\bmod D\),

require one of the following two guarantees, chosen for the
witness before varying \(y\). The credit bound need only hold
when all graph tests pass.

1. **Bounded credit with phase tests.** For some finite list of
   real polynomials \(p_j\), \(\epsilon>0\), and finite \(A_0\),
   whenever \(\|p_j(y)-p_j(x)\|<\epsilon\) for every \(j\), then
   \(y\in F_{\mathbf z}\) and \(A(y,\mathbf z)\le A_0\).
   Here \(\|\cdot\|\) is distance to the nearest integer.
2. **Growing credit.** For some \(0\le\alpha<\kappa\) and finite
   \(A_0\), all such \(y\) lie in \(F_{\mathbf z}\), with
   \(A(y,\mathbf z)\le A_0+\alpha\log_2 y\).
   In even bases \(\kappa=v_2(B)/\log_2 B\), in particular
   \(\kappa=1\) in binary. In odd bases the proof below supplies
   a positive \(\kappa\) depending only on the graphs and base.

All parameters except \(\kappa\) may depend on the particular witness,
including the two moduli, polynomial degrees and coefficients, and
threshold of applicability. For example, the first case covers
arbitrary fixed-tuple congruence tests past their onset together
with open conditions on polynomial fractional parts, when the
credit is encoded by the tuple. The second allows a credit
depending on the entire counter with the indicated upper growth.
The conditions on \(y\) are essential. Arbitrary filters that can
isolate an individual integer are not covered in general.

The witness cost is \(h+\sum_i |z_i|\). Denote by \(l(x)\) the
least such cost, or \(+\infty\) if there is no counted witness.
For any fixed nonnegative \(G\) let
\[
           L_G(t)=\min_{0\le g\le G}l(x_{t+g}) .
\]

**Theorem F.** For all sufficiently large \(N\), uniformly in \(S\),
\[
 \sum_{t=S}^{S+N-1} \min\{N,L_G(t)\}\gg_{B,R_i,G} f_B(N),
 \quad f_B(N)=
 \begin{cases}
  N^{\log_2 3} & B=2^a3^d,\ a+d>0,\\
  N^{1+1/(8192\lceil\log_2 B\rceil)} & \gcd(B,6)>1
                      \quad\text{in the remaining bases},\\
  N\exp(\sqrt{\log(5/4)\log N}) & \gcd(B,6)=1 .
 \end{cases} \tag{65}
\]
Logs without a base are natural. Thus even with these extra tests
a cost \(O(\log(t+2))\) cannot cover the seed at checkpoints with
bounded gaps. A finite family with a common base works by taking
a marker containing the finitely many individual markers.

The argument adapts the insertion method of the project's
[digit note, Sections 2–4](../../dynamics/digit.md) and the
polynomial cancellation in the [mixed-phase note, §7](../../dynamics/mixed.md).
We give the necessary arguments below. The main new ingredients
here are applying the construction to **unmarked portions of
several independent paths**, controlling the size of the losing
alternatives even in odd bases, and transferring a common word
to all bounded future offsets.

## 1. A location permitting insertion

Reverse any transducer that reads the counter from the low end,
reversing its auxiliary word and changing tuple tests accordingly.
All runs now read the counter from the high end. On each graph
retain only edges silent on the auxiliary tape. The action of a
counter word on subsets of graph states, with closure under empty
moves, is deterministic. Include the empty subset and use the
product over all graphs. Thus every digit acts on a finite
nonempty set of states, with all transitions defined.

Call a strongly connected component closed if no digit leaves it.
There is a fixed word \(E\) sending every state to some closed
component. At each step append a path taking one current image
outside the closed components into one, strictly reducing the
number of distinct outside images. For each closed component \(C\),
choose a nonempty word \(W_C\) minimizing the size of \(C W_C\)
among all words, writing actions on the right. Concatenate \(E\)
and all \(W_C\)'s to form a fixed word \(Z\). If there are no
graphs take the one-state automaton.

Choose accepting runs for an alleged counted witness at \(x\).
Suppose \(Z\) occurs after the first \(h\) digits, and in every
run the portion from its first digit edge through its last digit
edge writes no auxiliary symbol. Start the corresponding subset
automaton in the empty-move closure of each actual entry state.
After \(E\), the image belongs to some closed component \(C\).
Hence the counter has a decomposition \(A W_C R\) with nonempty
prefix \(A\) containing the protected \(h\) digits and with state
\(s\in C\) just before \(W_C\) in this portion. Inserting any words
before \(W_C\) that leave the state **after** \(W_C\) unchanged
allows a new silent path between each original entry and exit
state. Each exit lies in its original final subset, by definition
of subset transitions. Everything outside the occurrence can be
kept. This reasoning needs no simultaneous alignment of the
auxiliary tapes.

Here is the insertion property with congruences. Enlarge \(C\)
by two finite coordinates recording the running numerical residue
modulo \(M\) prime to \(B\), and the length modulo \(D\). Each
digit \(j\) acts on these by \((r,l)\mapsto(Br+j,l+1)\), a
permutation. Use starting state \(s\) with the coordinates for
\(A\). Its reachable set is closed and strongly connected. Indeed
any path can be extended in the base component to return to \(s\),
then the whole loop repeated enough times to restore both
coordinates. For any word joining two base states, the reachable
fibres over those states map bijectively onto one another. There
is an injection and a return word gives the reverse size inequality.

For any prescribed \(V\) there exists a reachable state from
which \(V W_C\) gives the augmented state reached originally
after \(A W_C\). In the base component use
\(C V W_C=C W_C\) by containment and minimal image size, then
use the fibre bijection. A path \(U\) to this state gives
\[
                    A U V W_C R \tag{66}
\]
with the original graph outputs, the same residue modulo \(M\)
and the same length modulo \(D\). Its leading \(h\) digits are
unchanged. The length of \(U\) can be bounded in terms of this
augmented graph, independently of \(V\).

## 2. Forcing loss and controlling the new length

Split \(P=P_B M\) with all prime divisors of \(P_B\) dividing \(B\)
and \(\gcd(B,M)=1\). Write \(T_0=W_C R\). We use the fact that
each residue \(u\bmod 2^k\) refines to a residue modulo \(2^{k+j}\)
whose next \(j\) tests after the first \(k\) are odd. Indeed
\(H^k(u+2^k v)=H^k(u)+3^k v\) and \(3^k\) is invertible modulo
\(2^j\). Choose \(v\) giving 1 modulo \(2^j\) after \(k\) steps.
The formula \(H(z)-1=3(z-1)/2\) for odd \(z\) proves the claim.
The cumulative credit change by step \(k+j\) is at most \(2k-j\).

### Even counter base

Let \(a=v_2(B)>0\) and
\(k=v_2(\operatorname{lcm}(P_B,B^{|T_0|}))\). Refine \(x\bmod2^k\)
as above with \(j\) arbitrarily large, also keeping \(x\) fixed
modulo \(\operatorname{lcm}(P_B,B^{|T_0|})\) by the Chinese
remainder theorem. Choose \(V T_0\) to be the base-\(B\) digits
of this residue modulo \(B^L\), padded to length \(L\), where
\(L\ge |T_0|\) and \(B^L\) is divisible by both required moduli.
Here one takes any compatible lift to that modulus.
We may use \(L=j/a+O(1)\). Formula (66) then gives an integer
\(y\equiv x\bmod P\) with the required length congruence,
\[
        \log_2 y\le (j/a)\log_2 B+O(1),\qquad
        B_{k+j}(y)\le 2k-j.
\]
The constants are fixed at the chosen witness and independent
of \(j\). Thus \(y\to\infty\) and the second filter guarantee
would give an accepted losing pair for large \(j\).

### Odd counter base

First make a fixed insertion (66) with \(V T_0\) long enough
to preserve \(x\bmod P_B\), using that many low digits of \(x\)
with padding as necessary. We have a fixed \(x_*=\operatorname{val}_B(A T)\)
where \(T=U V T_0\), with both congruences and all graph outputs
preserved. Additional loops in \(C\) at \(s\) can now be inserted
between \(A\) and \(T\). They automatically preserve the residue
modulo \(P_B\).

We give a length bound for these loops. For each possible \(s\)
let \(p_s\) be the gcd of its positive return lengths in its
closed component. All sufficiently large multiples of \(p_s\)
are return lengths. Indeed finitely many lengths have that gcd.
After dividing by the gcd, their nonnegative sums occupy every
residue modulo the first one, since they generate the whole
finite cyclic group. Adding copies of the first length proves
the assertion. There exists a multiple \(J_s\) of \(p_s\) such
that from any state reached from \(s\) at a multiple of \(p_s\)
one can return in exactly \(J_s\) digits. Fix a return path from
each such state, necessarily of length divisible by \(p_s\),
and pad it at \(s\) using the preceding assertion.

Let \(J\) be the maximum of these finitely many \(J_s\), choose
\(C_0=2B^J,\ r=(2C_0)!\), and take \(\kappa=1/r\). These
constants depend only on the base and the graphs. For any large
multiple \(n\) of \(p_s\), at least \(B^{n-J}\) length-\(n\)
words are loops at \(s\), by completing arbitrary prefixes of
length \(n-J_s\).

Fix \(k\ge\max(v_2(P),\lceil\log_2(2C_0)\rceil)\) and set
\(M'=\operatorname{lcm}(M,2^{k+j})\), with \(j\to\infty\).
It is prime to \(B\). Let \(n\) be the least multiple of
\(p_s D\) at least \(\log_B M'\), so that
\(n\log_2 B=j+O(1)\). The residues of the length-\(n\) loop
values modulo \(M'\) form a set \(V_n\) of size at least
\(M'/C_0\). Indeed each residue has at most \(2B^n/M'\)
representatives in \([0,B^n)\).

After inserting \(r\) such loops, the possible prefix residues
through the last loop are
\[
 \mathcal Y=B^{nr}\operatorname{val}_B(A)
                    +\sum_{i=0}^{r-1} B^{ni} V_n
                 \quad\text{in }\mathbb Z/M'\mathbb Z.
\]
The sum is a set sum. Each summand has size \(|V_n|\).
Let \(d\) be the index of the translation stabilizer of
\(\mathcal Y\), a divisor of \(M'\). By
[Kneser's addition theorem, DeVos's notes, Theorem 7.1](https://www.sfu.ca/~mdevos/notes/comb_numb/notes6.pdf#page=1),
\[
        |\mathcal Y|\ge r M'/C_0-(r-1)M'/d.
\]
Indeed in the quotient by the stabilizer the whole sum has
trivial stabilizer, hence every partial sum also does.
The two-set inequality there at each addition gives the displayed
bound after lifting. It forces \(d<2C_0\), since otherwise the
right side exceeds \(M'\).

In particular \(\mathcal Y\) is a union of full residue classes
modulo \(d\). It includes the class of \(\operatorname{val}_B(A)\).
To see this, repeat any one loop word \(r\) times. Its action
modulo \(d\) is a permutation, and \(d!\mid r\).
Appending \(T\) is also a permutation modulo \(M'\), since \(B\)
is a unit there. Thus the final possible residues include the
whole class \(x_*\bmod d\). Among them we can preserve \(x_*\bmod M\)
and force \(j\) odd tests following the first \(k\), using the
refinement of \(x_*\bmod 2^k\). These congruences are compatible
since \(v_2(d),v_2(M)\le k\) and the odd part of \(d\) divides \(M\).
The digit length is congruent to the original one modulo \(D\).
We obtain arbitrarily large alternatives with
\[
          \log_2 y\le r j+O(1),\qquad B_{k+j}(y)\le 2k-j .
\]
This contradicts safety in the second case when \(\alpha<1/r\).
The small value of \(\kappa\) here is only a uniform existence
bound.

## 3. Keeping a finite list of polynomial phases

For the first filter guarantee fix \(A_0\). Write the nonconstant
coefficients of all \(p_j\) as rational combinations of a basis
\(1,\xi_1,\ldots,\xi_b\) of their rational span together with 1.
Divide the \(\xi_i\)'s by a common positive integer so their
multipliers are integral. Include the denominators of the
remaining rational parts as factors of \(P\). It suffices to
approximate the vector of phases \(\xi_i y^d\) modulo 1 to the
corresponding values at \(x\), for \(d\) from 1 to the largest
degree. Rational polynomial parts are fixed modulo 1 and constant
terms cancel.

Use §2 once with \(j>A_0+2k\). All alternatives with that
refinement lose from credit \(A_0\). Free an additional loop
word \(U'\) immediately after \(A\), preserving the state \(s\),
the length modulo \(D\), and the running residue through \(A\)
modulo \(M\) in even bases or \(M'\) in odd bases. These moduli
are prime to \(B\), so the augmented reachable component is
closed and strongly connected as in §1. The suffix preserves the
other required residues, including the losing refinement in
even bases. All graph tests still pass.

There are at least \(c B^n\) such loop words \(U'\) of length
\(n\) along an unbounded sequence of lengths for some \(c>0\).
Use the loop count in §2 in the augmented component. The positive
constant may depend on the witness. The final integer has the
form \(y=a_n+b_0 u\) where \(u\) is the numerical value of the
padded \(U'\), \(b_0\) a fixed positive integer, and \(a_n\)
depends on the length.

Here are the details of the needed cancellation, as in the
[project's proof of (16)](../../dynamics/mixed.md). If \(w_n(u)\)
is the indicator of any regular language on padded length-\(n\)
words and \(p(u)\) has positive degree with fixed irrational leading
coefficient, then uniformly in the lower real coefficients,
\[
   B^{-n}\sum_{0\le u<B^n} w_n(u)\exp(2\pi\mathrm i p(u))
                   \longrightarrow 0. \tag{67}
\]
In degree one put \(e(v)=\exp(2\pi\mathrm i v)\).
For a complete deterministic automaton use the matrices
\[
         M(t)_{ij}=B^{-1}\sum_{d:\ i\cdot d=j}e(td).
\]
The sum, up to a constant phase, is a sum of entries in
\(M(B^{n-1}\xi)\cdots M(\xi)\) for the leading coefficient
\(\xi\). Each factor has maximum absolute row sum at most one.
For \(B^h\) greater than the number of states, the product of
\(h\) successive factors ending at \(M(t)\) has this norm
strictly below 1 unless \(t\bmod1\) is rational of denominator
at most \(B^h\). Indeed from every state two distinct length-\(h\)
words end at the same state. Their phases differ unless their
value difference times \(t\) is integral.

The finite set of these rational points is forward invariant
under multiplication by \(B\). The distances of \(B^j\xi\)
to the set cannot tend to zero. Once sufficiently close at
every subsequent step, the nearest point is unique and its image
is the next nearest point, multiplying the distance by \(B\).
This would force an exact hit, impossible for irrational \(\xi\).
Thus infinitely many disjoint blocks have norm bounded away from
one by continuity and compactness, proving the linear case.

In higher degree write \(y_u=w_n(u)e(p(u))\) and \(M=B^n\),
extending by zero. Cauchy–Schwarz on sums of \(H\) consecutive
shifts and expansion of the square give
\[
 \left|\frac1M\sum y_u\right|^2\le
 \left(1+\frac{H-1}{M}\right)
 \left[\frac1H+\frac2H\sum_{h=1}^{H-1}
       \left|\frac1M\sum_{u=0}^{M-1-h}
               y_{u+h}\overline{y_u}\right|\right].
\]
At each fixed \(h\), testing \(u,u+h\) and no overflow is regular,
by low-end addition with finite carry and reversal. The difference
polynomial has degree one less with fixed irrational leading
coefficient. Induct, then let \(H\) increase, proving (67).

Every nontrivial integer combination of the required phases
on \(y=a_n+b_0 u\) has fixed irrational leading coefficient by
the chosen rational independence. Thus all nonconstant Fourier
averages vanish along the chosen lengths after division by the
number of loops. Arbitrary simultaneous approximation follows.
Indeed, for the phase differences \(\Delta_i\) use
\(\prod_i \cos^{2R}(\pi\Delta_i)\). For \(m_0\) coordinates
its constant Fourier coefficient is at least
\((2R+1)^{-m_0}\), since the middle binomial coefficient is
largest. Outside a prescribed neighborhood of zero on the
torus the product decays exponentially in \(R\). Choose \(R\)
large first and then take arbitrarily large lengths. We obtain
a losing alternative that the filter admits, a contradiction.

In both filter cases the supposition of an entirely silent
occurrence was impossible. Each occurrence after the first
\(h\) digits must therefore touch an auxiliary output in at
least one chosen run. As in [(52)](asynchronous.md), any one
edge can be charged at most \(|Z|\) times. Consequently
\[
                 \#Z(x)\le h+|Z|\sum_i |z_i| . \tag{68}
\]

## 4. Simultaneous occurrences at bounded future times

**Lemma.** For every \(B\ge2,\ G\ge0\) and nonempty target word
\(Z\), there is a fixed word \(V\) such that any occurrence of
\(V\) in \(x\) ensures for **every** \(0\le g\le G\) an occurrence
of \(Z\) in \(H^g(x)\) within the same digit positions from the
units end.

**Proof.** Write \(\lambda=3/2\). For each \(g\) and each
\(0\le j<2^g\), impose on \(\tau\in(0,1)\) the condition that
the fractional part of
\(\lambda^g\tau+j/2^g\) be in the interior of some base-\(B\)
cylinder whose word contains \(Z\). The union of all such
cylinder interiors is open and dense on the circle, since
one can append \(Z\) to any finite digit prefix. Each of the
finitely many conditions gives a dense open subset of \((0,1)\).
Their intersection is nonempty, by successively taking a smaller
open interval. Fix \(\tau\) there and a single cylinder for each
condition. Their margins are strictly positive.

Let \(V\) consist of the first \(L\) digits of \(\tau\), for \(L\)
at least the largest cylinder length and so large that
\(2\lambda^G B^{-L}\) is below every margin. Suppose the
occurrence is at positions \([k,k+L)\). Then
\(x/B^{k+L}=A+\tau+e\) for some integer \(A\) with
\(|e|\le B^{-L}\). Iterating the rounding error gives
\(0\le\lambda^g x-H^g(x)\le\lambda^g-1\).
Thus \(H^g(x)/B^{k+L}\) modulo 1 is within
\(2\lambda^G B^{-L}\) of
\(\lambda^g\tau+j/2^g\) for some \(j\), since \(\lambda^g A\)
has denominator dividing \(2^g\). The prescribed cylinder
forces \(Z\) in those positions. The states are nondecreasing,
so the positions remain in the unpadded word. \(\square\)

The word \(V\) is computable by rational intervals. One may
even arrange \(|V|=O_{B,Z}(G+1)\). To verify this, put
\(h_0=|Z|\) and choose an integer \(r\) so large that
\[
   2\left(\sum_{g=0}^G 2^g\right)
          (1-B^{-h_0})^r<1/4.
\]
Among length-\(r h_0\) prefixes the proportion missing \(Z\)
is at most \((1-B^{-h_0})^r\), by looking at \(r\) disjoint
blocks. Each map \(\tau\mapsto\lambda^g\tau+j/2^g\bmod1\)
takes uniform measure on \((0,1)\) to a measure of density at
most 2, by counting the inverse branches. Removing points
within \(B^{-r h_0}/(16\sum 2^g)\) of any level-\(r h_0\)
endpoint in any of these images costs at most another \(1/4\)
by the same density bound and a union bound. The stated choice
of \(L=O_{B,Z}(G+1)\) follows by taking \(r=O_{B,Z}(G+1)\).

## 5. Counting the required auxiliary cost

Apply the lemma to the marker \(Z\) and the chosen \(G\).
Each occurrence of \(V\) in \(x_t\) forces an occurrence of \(Z\)
in **each** candidate \(x_{t+g}\). A given output occurrence
can come from at most \(|V|\) input positions. For a minimizer
of the cost among those candidates, (68) therefore bounds the
number of inputs by \(|V|\,|Z|\, L_G(t)\). This is also true
when the minimum is infinite. The first \(N\) digits supply
at most \(N\) inputs in one row. Thus the total number of
occurrences within the first \(N\) digits of the \(N\) rows
is bounded above by
\[
               |V|\,|Z|\sum_{t=S}^{S+N-1}\min\{N,L_G(t)\}.
\]
The lower bound for this count follows from [Theorem B1](bands.md)
and the [translated triangle estimate](packing.md), with the
leading-digit cutoff justified in [§3 here](asynchronous.md).
This proves (65). \(\square\)

If a bounded-gap scheme with logarithmic cost existed on a
tail, apply (65) on \([N,2N)\) with the fixed gap bound \(G\).
The left side is then \(O(N\log N)\) while \(f_B(N)/(N\log N)\)
tends to infinity in all bases. More generally if costs on the
tail are \(o(f_B(t)/t)\), the same contradiction applies.
The result restricts the possible proof method, without deciding
the blank computation.

## Finite tests and attribution

[The script](check_filters.py) constructs actual losing insertions
while preserving endpoint, residue and length data in five even
bases. It checks the closed-component hypothesis explicitly, since
a set reached from a transient state need not be strongly connected.
For four odd bases it computes the long loop sumsets by binary
powering of their affine actions, including both trivial and
nontrivial quotient indices. The final test constructs simultaneous
words by exact rational margins and checks both ends of the
permitted trailing digit range. Run `python3 -B check_filters.py`
to reproduce [the counts](filters-output.json). The tests cover
finite arithmetic and combinatorics only. Polynomial cancellation
and the infinite conclusions are written proofs.

The insertion construction and the cancellation argument are
included for completeness with attribution to the shared
[digit](../../dynamics/digit.md) and
[mixed-phase](../../dynamics/mixed.md) proofs. Their hypotheses
on leading-coefficient exceptions are not used here. At an
individual witness the stated open-neighborhood implication
itself is required.
