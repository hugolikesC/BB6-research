# Limits on digit certificates for seed 8

Write \(H(x)=\lfloor3x/2\rfloor\). Allow the arithmetic state
\(x\ge0\) and credit \(a\ge0\). A relation \(S\) is **safe** if
every pair \((a,x)\in S\) obeys
\[
 a+\sum_{j=0}^{m-1}(2-3(H^j(x)\bmod2))\ \ge0
 \quad\text{for every }m\ge0 .
\]
No forward closure, determinism or completeness assumption is made.
Any sound inductive certificate on these states has this property.
Write \(x_t=H^t(8)\) for the continued orbit.

There are already exclusions for
[aligned finite automata](https://sciscape.io/p/b650d4b09a758821d98dec97b93a493556ed451a48101d5eab588b3b1263adc6)
and [context-free raw tape languages](https://sciscape.io/p/90992439fe136a418bde3ace170e684efc569ca51b625aff76f6bcada126ed75)
on Antihydra. Here the pushdown result concerns positional digits
of the counters. The regular result measures how **often** a safe set
can meet the orbit, allowing certificates at a subset of times.

**Theorem S.** Fix an integer base \(B\ge2\) for \(x\). Encode \(a\)
in any fixed integer base \(C\ge2\). Write the digits in parallel,
right aligned and padded on the left with zeros, with no simultaneous
leading zeros except for the representation of \((0,0)\). Either
reading direction is allowed.

1. If \(B\) is **odd**, every fixed-credit slice of a safe set which
   is context-free in the digits of \(x\) is finite. If the whole
   aligned relation is context-free, there is a constant \(c\)
   depending only on the grammar such that
   \[
     \operatorname{len}_B(x)\le c\,\operatorname{len}_C(a)
     \quad\text{on }S. \tag{33}
   \]
   In particular only finitely many \(t\) can have
   \((a,x_t)\in S\) with \(a\le 2t\).
2. For **every** base \(B\), if \(S\) is regular, there is
   \(\delta>0\) such that, uniformly over all intervals of \(N\)
   consecutive nonnegative times,
   \[
    \#\{t\text{ in the interval}:\exists\,0\le a\le2t,\
                           (a,x_t)\in S\}=O_S(N^{1-\delta}). \tag{34}
   \]
   Part 1 already gives \(O_S(1)\) in odd bases. The power saving in
   even bases uses a linear form in logarithms. There is also an
   elementary version with a logarithmic saving.

Consequently no finite family of these safe sets can cover even a
positive upper Banach density of times. In particular this excludes
any use at checkpoints of uniformly bounded spacing. Credit on the
actual orbit starting at 0 is at most \(2t\). The bounds apply even
if the scheme accepts an alternative, smaller nonnegative credit.

## 1. Any 2-adic ball admits arbitrarily large losses

For \(k,u,z\ge0\),
\[
 H^k(u+2^k z)=H^k(u)+3^k z
\]
by induction, and the first \(k\) parities are unchanged.
Take \(0\le u<2^k\) and choose
\[
 z\equiv(1-H^k(u))(3^k)^{-1}\pmod {2^m}.
\]
The next \(m\) parities are all odd, since \(H(y)-1=3(y-1)/2\)
on odd \(y\). A residue \(1\bmod 2^m\) includes the fixed point 1.
With \(m>a+2k\) the loss defeats initial credit \(a\), even if every
one of the first \(k\) tests contributes \(+2\). Every lift of this
refined residue loses. Thus the closure of any fixed-credit slice
of a safe set in \(\mathbb Z_2\) has empty interior. The same conclusion
holds if each slice has its own finite upper bound on future losses.

This also gives a direct falsification test for extrapolation from a
surviving finite prefix of 8. For any such prefix of length \(L\) with
ending credit \(D_L\), take
\[
 z\equiv(1-x_L)(3^L)^{-1}\pmod {2^{D_L+1}},\quad z>0 .
\]
The starting value \(8+2^L z\) survives the same prefix. It first
goes negative **exactly** at \(L+D_L+1\). For \(L=4\), \(z=9\) gives
seed 152. The state at time 4 is 769, followed by six odd tests,
with first negative credit at 10. Any fixed seed of this form still
obeys the asymptotic [copy theorem](proof.md) and its superlinear
factor bound. Thus those complexity conclusions and a finite prefix
by themselves cannot force survival.

## 2. A matrix obstruction at fixed credit

**Lemma S1.** Let \(A\) be a square integer matrix of odd determinant,
\(v\) an integer column, \(c\) a rational row, and
\(y_n=c A^n v\in\mathbb N\) for \(n\ge0\). If the values form an
infinite set, its 2-adic closure contains a ball. In particular they
cannot all lie in one fixed-credit slice of a safe set.

**Proof.** Take \(P\ge1\) with \(T=A^P\equiv I\bmod4\), possible
because \(A\) is invertible in a finite matrix group modulo 4.
Restrict to one progression on which the output is nonconstant.
After multiplying by a fixed integer \(d\ge1\), it has the form
\(d y_{r+Pn}=c' T^n v\) with integer \(c'\).
Put \(L_s=(T^{2^s}-I)/2^s\). These integer matrices are divisible
entrywise by 4, and
\[
 L_{s+1}=L_s+2^{s-1}L_s^2=L_s(I+2^{s-1}L_s).
\]
The formula also holds at \(s=0\). Over \(\mathbb Q_2\) this gives
a limit \(L=(T-I)V\), with \(V\) the convergent product of the
parenthesized factors. The \(s\)-th factor differs from \(I\) by a
multiple of \(2^{s+1}\). Thus \(V\equiv I\bmod2\) and is invertible.
Both \(V,V^{-1}\) lie in \(\mathbb Q_2[T]\), since this finite-dimensional
space is closed and Cayley–Hamilton expresses the inverse as a polynomial.

There exists \(j\ge0\) with \(c'T^jLv\ne0\). Otherwise the row would
annihilate \(\mathbb Q_2[T]Lv\), hence also
\(\mathbb Q_2[T](T-I)v\), contradicting a nonconstant progression.
Choose \(s\) large so \(h=c'T^j L_s v\ne0\) and \(v_2(h)\le s\).
One can search for this witness with integer arithmetic.
For every \(l\ge s\) and \(n=j+2^s k,\ k\ge0\),
\[
 c'T^nL_l v\equiv h\pmod{2^{s+1}},
\]
since \(L_l-L_s\) is divisible by \(2^{s+1}\) and
\(T^{2^s}\equiv I\bmod 2^{s+2}\).
So the difference of outputs at \(n+2^l,n\) on this progression
has valuation \(l+v_2(h)-v_2(d)\).
The same is true for an odd number of such consecutive increments,
by adding quantities of equal valuation. Consequently, writing
\(Y_k=y_{r+P(j+2^s k)}\), we have
\[
 v_2(Y_k-Y_{k'})=m+v_2(k-k'),\qquad
 m=s+v_2(h)-v_2(d)\ge0
\]
for \(k\ne k'\), with nonnegativity following from integrality.
For each \(b\ge1\), the first \(2^b\) values of \(Y\) therefore
give all \(2^b\) refinements modulo \(2^{m+b}\) of
\(Y_0\bmod 2^m\). Section 1 now proves the obstruction. \(\square\)

## 3. Pumping digits of an odd-base counter

Work most significant digit first. A grammar for reversed words may
be reversed by reversing the right sides of its productions. Use a
binary grammar with \(s\ge1\) variables and rules \(A\to BC\) or
\(A\to d\) for terminal pairs \(d\). This form for nonempty words
can be obtained by removing empty productions through nullable
subsets, closing single-variable rules transitively, introducing
variables for terminals in longer rules, and splitting long rules.

Consider an accepted pair of total length \(m\), and protect the
rightmost \(h=\operatorname{len}_C(a)\) leaves of a parse tree, using
length 1 for zero. All other leaves have zero credit digit.
A subtree with no protected leaf will be called free. If a variable
repeats on a descending path inside a free subtree, one can repeat
the intervening derivation as many times as desired. The resulting
words are \(U V^n W Y^n Z\), \(n\ge1\), with \(|V|+|Y|>0\)
and all inserted symbols strictly before the protected suffix.
The credit stays fixed.

Mark the nodes having at least one protected leaf below them,
including the protected leaves. Among marked nodes there are
\(h-1\) branching nodes. Suppressing the unary chains in the marked
tree leaves \(2h-1\) nodes, hence at most \(2h-1\) incoming chains
including a possible chain at the root. At each unary step the
other child is free. If a chain has more than \(s\) unary nodes,
a variable repeats and the intervening steps again pump only free
symbols. All inserted leaves are before the protected suffix because
the suffix is consecutive and ends the word.

In either pumping case the numerical value of \(x\) on the pumped
words is a fixed rational linear combination of
\(1,B^{n|Y|},B^{n(|V|+|Y|)}\), by the geometric sum for repeated
blocks, omitting empty repeats. All these values are integers. They
are unbounded by canonical encoding and fixed credit. Lemma S1
applies to the diagonal matrix with entries
\(1,B^{|Y|},B^{|V|+|Y|}\), shifting \(n\) by 1. Its determinant is
odd. This is impossible for a safe slice.

Hence each maximal free subtree has at most \(2^{s-1}\) leaves,
and there are at most \(s(2h-1)\) such subtrees, one at each unary
step. We obtain \(m\le h+s(2h-1)2^{s-1}\le(1+s2^s)h\).
This proves (33). A single context-free slice of canonical
\(x\)-digits also cannot be infinite, by the same free-subtree
pumping argument applied to a whole tree with no protected leaves.
Finally \(x_t\ge7(3/2)^t\) while \(\operatorname{len}_C(2t)=O(\log(t+2))\),
proving the finite-visit assertion. This argument does not settle
a pushdown language of **even**-base synchronized digits.

## 4. How often an even-base regular relation can apply

Let \(B\) be even. Read the digits from the low end with a
deterministic finite automaton, using reversal and the subset
construction if necessary. With the credit track fixed at zero
from now on, call a reachable state live if some finite continuation
on this track accepts, allowing the empty continuation. The other
states stay nonlive on the zero track.

Each live state admits a finite word of \(x\)-digits on the zero
track taking it to a nonlive state. To see this, reach that state
by any pair prefix of length \(l\), encoding low parts \(a,u\).
Higher digits now give credit \(a\) and counter \(u+B^l v\).
Write \(B^l=2^k w\), \(w\) odd. By §1 there is a losing refinement
of the residue of \(u\) modulo \(2^k\) to some \(2^{k+m}\).
As \(w\) is invertible modulo \(2^m\), choose \(v\bmod 2^m\) to
reach it. A sufficiently long low-digit prefix of \(v\) fixes that
residue since \(B\) is even. No further continuation on the zero
track can accept.

If there are \(s\) reachable states, each such exit takes at most
\(s\) symbols by taking a shortest path. Start with all live states
and successively append an exit for one of the remaining live images.
The number of live images strictly decreases. One word of length
at most \(s^2\) therefore kills **all** live states. If there are no
live states, the language is empty. Otherwise let \(w\) denote the
reverse of this nonempty word, of length \(l_0\). Every accepted
high part, above the credit digits, avoids \(w\) when read from the
top. In particular the number of possible leading \(j\)-digit
prefixes entirely in that high part is
\[
 \le (B^{l_0}-1)^{\lfloor j/l_0\rfloor}B^{j\bmod l_0}
 \ll_S B^{(1-\gamma)j},\qquad
 \gamma=-\log_B(1-B^{-l_0})/l_0>0 .
\]
This is a bound for all credits at once.

Put \(\theta=\log_B(3/2)\). We use
\(\|q\theta\|\gg_B q^{-\kappa}\) for some fixed \(\kappa\ge1\).
Indeed for a nearest integer \(p\), the expression
\((3/2)^q B^{-p}-1\ne0\) has a polynomial lower bound in \(q\)
by [Matveev's bound in the real field case, Theorem 2.1](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_50_from131to144.pdf#page=3).
The field is \(\mathbb Q\), both positive rational bases have
fixed heights, and \(|p|\le q+1\). The finitely many instances
\(p=0\) are immediate. The mean value theorem compares the absolute
value of this expression with \(\|q\theta\|\) up to a fixed factor.

Given \(N\), pigeonhole the first \(N+1\) multiples of \(\theta\)
on the circle to obtain coprime \(p,q\) with
\(1\le q\le N,\ |q\theta-p|\le1/N\), reducing the fraction if needed.
Then \(q\gg_B N^{1/\kappa}\). Set \(j=\lfloor\log_B q\rfloor\).
For sufficiently large \(N\), discard at most \(O_B(\log N)\)
initial times \(t\) so that for all remaining \(t\)
\[
 \operatorname{len}_B(x_t)\ge j+\operatorname{len}_C(2t),\qquad
 \log_B x_t=t\theta+\log_B\beta+O_B(1/N).
\]
Here \(\beta\) is the constant in [§1 of the counter proof](counter.md).
The required cutoff follows from exponential growth of \(x_t\).
In any \(q\) consecutive indices the fractional parts of the right
side are within \(O_B(1/N)\) of a translated grid of mesh \(1/q\),
by using \(p/q\) for the increments after the first index in that
block. A fixed leading \(j\)-digit word gives a log interval of length
\(O_B(B^{-j})=O_B(1/q)\), hence there are \(O_B(1)\) visits to it
per block. The same upper bound holds in a partial block.

Multiplying by the leading-word bound and the number of blocks gives
\[
 O_S(\log N+(N/q+1)q^{1-\gamma})=O_S(N^{1-\gamma/\kappa}+\log N).
\]
This proves (34), for example with \(\delta=\gamma/(2\kappa)\).
The interval can begin at any nonnegative time. To avoid a
linear-form theorem, use the elementary bound
\(|(3/2)^q B^{-p}-1|\ge 1/(2^q B^p)\) for \(p\ge0\).
It gives \(q\gg_B\log N\) in the same argument and hence
\(O_S(N/(\log N)^\gamma)\) visits. \(\square\)

The results apply to the continued arithmetic states. They limit
the scope of candidate certificates without deciding whether the
blank machine halts.
