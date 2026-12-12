# Safe sets combining digit automata, periodic predicates and irrational phases

The [aligned-digit result reported by Claire Wang](https://sciscape.io/p/b650d4b09a758821d98dec97b93a493556ed451a48101d5eab588b3b1263adc6)
already excludes synchronized digit automata as inductive certificates
for Antihydra. The argument here gives a quantitative bound on visits
and permits further tests in the *same* Boolean formula. It combines a
finite-state construction with [the rotation obstruction](rotations.md).
No claim of priority for the separate automaton obstruction is intended.

## Statement

Fix a base \(b\ge2\). Represent an integer pair \((x,a)\) in the usual
base \(b\), with leading zero padding to equal length, most significant
pair of digits first. Both numbers are nonnegative, with \(x\ge2\).
Write \(x_{i+1}=\lfloor3x_i/2\rfloor\), starting at any \(x_0\ge2\).
A point is safe if its credit never goes below zero under the \(+2,-1\)
rule of [the machine reduction](README.md).

Suppose a set \(S\) of safe points is described by a finite Boolean
combination of the following.

1. Tests by finite automata on the simultaneous digits of \((x,a)\)
   in base \(b\).
2. Tests which at fixed \(a\) are periodic in \(x\) beyond
   \(C(1+a)^C\). Their periods may depend on \(a\) without any
   bound.
3. Sign tests on real polynomials \(P(x,a,\{\alpha x\})\) as in
   [the rotation theorem](rotations.md), including equality. Each
   polynomial uses only one irrational slope. At most two distinct
   slopes may have infinite irrationality measure.

Then \(S\) cannot contain \((x_i,a_i)\) with bounded gaps on a tail
for any nonnegative integer sequence \(a_i=O(i+1)\) with bounded
increments. In particular no such combination gives an inductive safety
certificate for the blank orbit.

**Quantitative version without test 3.** If there are no rotation tests,
the number of visits in *any* interval of \(N\ge2\) consecutive indices
is \(O(N/(\log N)^\delta)\) for some \(\delta>0\). This only requires
\(a_i=O((i+1)^C)\), without any increment assumption. Constants may
depend on the tests and growth bound. Both conclusions extend to finite
unions of safe sets, each with its own base and tests, provided the
combined list of slopes still has at most two exceptional irrationals. A single formula
mixing different bases inside a conjunction is outside the theorem.

The proof of the quantitative version below is elementary. The proof
including rotations also uses Lemmas 1–3 of the earlier note and hence
the Subspace Theorem. Neither proves safety or failure at seed 8.

## 1. Refinement to an unsafe point

At each fixed credit \(a\), a residue class modulo \(2^l\) admits a
refinement modulo \(2^{a+3l+1}\) consisting entirely of unsafe points.
Indeed the class fixes the first \(l\) parities, and each further bit
of the starting residue can be used to prescribe the next parity. This
follows by induction since raising a seed by \(2^j\) fixes the first
\(j\) parities and raises the \(j\)-th iterate by the odd number \(3^j\).
Prescribe \(a+2l+1\) consecutive odd parities after the initial \(l\)
tests. They exhaust even the maximal possible remaining credit.

The purpose of the next sections is to carry out this refinement while
retaining the automaton state and all the other test outcomes.

## 2. One word permitting changes to the high digits

By taking a product and determinizing where necessary, combine the
automata for type 1 into a complete deterministic automaton \(\mathcal A\)
retaining all individual answers in its final state. Include a one-state
automaton when the list is empty. For now consider only edges with credit
digit zero. Thus each digit \(j\in\{0,\ldots,b-1\}\) acts by reading
\((j,0)\). Call a strongly connected component *closed* if no such edge
leaves it.

There is a digit word \(E\) taking every state into a closed component.
Indeed choose a state in the current image outside the closed components
and append a path taking it to a closed one. This reduces the number of
states in the image outside the closed components. Repeat finitely many
times. For each closed component \(C\) choose a nonempty word \(W_C\)
minimizing the size of the image of \(C\) under any word. Such a word
exists by finiteness, and a digit can be appended if an empty word was
chosen initially. Concatenate \(E\) and all the \(W_C\) in some fixed
order into one word \(Z\).

Suppose \(Z\) occurs in the leading digits of \(x\) aligned with zeros
of the credit, strictly after the first digit. Then the digit string of
\(x\) has a decomposition
\[
  A W_C R
\]
where \(A\) is nonempty, the state after \(A\) belongs to \(C\), and
all of \(A W_C\) are aligned with zeros. The state after \(E\)
determines which component to use. We will insert words between
\(A\) and \(W_C\), aligning all new positions with zeros, leaving
\(a\) unchanged.

**Keeping a coprime modulus.** Fix any modulus \(m\) prime to \(b\),
including \(m=1\). Augment the states in \(C\) by a running residue
modulo \(m\), updated by \(r\mapsto br+j\) on digit \(j\). Let \(s\)
be the resulting state after \(A\), and let \(B\) be the set of states
reachable from \(s\). It is a closed strongly connected component.
Indeed any path from \(s\) can be completed to a loop in \(C\), and
that loop acts by a permutation on residues. Repeating it sufficiently
many times gives a return to \(s\). Furthermore, any word taking
\(u\in C\) to \(v\in C\) maps the fiber \(B_u\) of residues over
\(u\) bijectively to \(B_v\). The map is injective by coprimality,
and a return path proves the opposite size inequality.

**A free word before the fixed suffix.** For *any* digit word \(V\)
there is a target state \(t\in B\) from which \(V W_C\) gives
the original augmented state after \(A W_C\). Indeed
\[
  C\cdot V W_C = C\cdot W_C ,
\]
since the left image is contained in the right one and its size cannot
be smaller by minimality. Thus one can choose the required starting
state in \(C\), and the fiber bijection selects its correct residue.
Every word \(U\) from \(s\) to this \(t\) gives a new number with
digits \(A U V W_C R\), the same automaton outputs and the same
residue as \(x\) modulo \(m\).

## 3. Preserving an arbitrary modulus and guaranteeing failure

Fix an arbitrary positive modulus \(P\). Write \(P=P_b m\), where
all prime factors of \(P_b\) divide \(b\) and \(m\) is coprime to
\(b\). Use this \(m\) in Section 2. Put \(S_0=W_C R\) and
\(k=|S_0|\). In both cases below we will obtain a family of numbers
\[
   x'=\operatorname{val}_b(A U V S_0)
   \tag{1}
\]
where \(U\) runs through the words joining two specified states in
a finite closed strongly connected automaton with all \(b\) digit choices available as outgoing transitions at every state.
All of them preserve the outputs and satisfy \(x'\equiv x\pmod P\).
All are unsafe at the given credit.

**Even base.** Let \(l=v_2(\operatorname{lcm}(P_b,b^k))\). By Section 1
choose an unsafe residue modulo \(2^N\), \(N=a+3l+1\), agreeing with
\(x\) modulo \(2^l\). By the Chinese remainder theorem choose an integer
\(z\) in this residue with \(z\equiv x\pmod{\operatorname{lcm}(P_b,b^k)}\).
Choose \(L\ge k\) such that both \(P_b,2^N\) divide \(b^L\).
The length-\(L\) digit string for \(z\bmod b^L\), padded on the left,
ends with \(S_0\). Write it as \(V S_0\). The family given by Section 2
now has all required properties.

**Odd base.** First choose \(L\ge k\) with \(P_b\mid b^L\), and
let \(V S_0\) be the padded length-\(L\) string for \(x\bmod b^L\).
Take any path word \(U_0\) from \(s\) to the corresponding \(t\).
Let \(x_*\) be the value of \(A U_0 V S_0\). This already gives the
desired residue and outputs.

At \(t\) there are two distinct loop words of the same length.
Take more equal-length words than there are states, find two with the
same endpoint, then append a common return path. Denote their common
length by \(h\), and their digit values by \(c_1,c_2\). Set
\(l=v_2(c_1-c_2)\) and \(N=a+3l+1\). Modulo \(2^N\) their actions
\(T_i(z)=b^h z+c_i\) are permutations. A positive number of repetitions
of the second loop realizes \(T_2^{-1}\), so appending the first loop
after it gives translation by \(c_1-c_2\). After the fixed suffix
\(V S_0\) this is translation by \(b^L(c_1-c_2)\). Repetitions reach
every lift of \(x_*\pmod{2^l}\) modulo \(2^N\). Choose a lift from
Section 1. This selects a path \(U_*\) obtained by extending \(U_0\)
by loops at \(t\).

To make all words in (1) unsafe, augment \(B\) by the running residue
modulo \(2^N\). Use the start after \(A\) and the endpoint after
\(A U_*\) in this enlarged automaton. Its reachable component from
that start is closed and strongly connected by the same permutation
argument as before. Every word joining these two states realizes the
chosen lift after the suffix. This proves (1) also in odd bases.

In each construction the family is unbounded. More precisely, in any
such component with \(D\) states and fixed start and target, at least
\(c b^n\) words of length \(n\) join them for an unbounded sequence
of lengths, with \(c>0\) independent of those lengths. Among all words
of any length \(q\), at least \(b^q/D\) end at one state. Append a
fixed path of length at most \(D\) from it to the target.

## 4. Preserving the irrational phases

The needed elementary cancellation holds in any finite complete
deterministic digit automaton. For fixed start and target, irrational
\(\xi\), and \(e(t)=\exp(2\pi i t)\),
\[
 b^{-n}\sum_{U:\ |U|=n,\ U\text{ joins them}}
 e(\xi\operatorname{val}_b(U))\longrightarrow0 .
 \tag{2}
\]
For a proof put
\[
 M(t)_{pq}=b^{-1}\sum_{j:\ p\cdot j=q}e(tj).
\]
The sum in (2) is an entry of
\(M(b^{n-1}\xi)\cdots M(\xi)\). All factors have maximum absolute
row sum at most 1. Choose \(h\) with \(b^h\) greater than the number
of states. The product of \(h\) consecutive factors ending at \(M(t)\)
has norm strictly less than 1 unless \(t\) modulo 1 is one of the
finitely many rational points of denominator at most \(b^h\).
Indeed from each starting state two length-\(h\) words have the
same endpoint but distinct integer values differing by less than
\(b^h\), so their phases cannot coincide outside that finite set.

Infinitely many \(b^j\xi\) modulo 1 stay at least some fixed positive
distance from this finite set. Otherwise the distance would tend to
zero. The finite set is forward invariant under multiplication by \(b\).
Once sufficiently close forever, the nearest point at the next step
would have to be the image of the previous nearest point, multiplying
the distance by exactly \(b\). That is impossible for an irrational
starting point. Compactness now yields infinitely many disjoint blocks
with norm bounded above by a fixed number below 1, proving (2).

Let \(\alpha\) be the vector of slopes. There is a common integer
\(D_0>0\) such that whenever \(u\in\mathbb Z^p\) and
\(u\cdot\alpha\in\mathbb Q\), its denominator divides \(D_0\).
To see this expand all slopes in a rational basis of the span of the
coordinates and 1 with 1 as the first basis element, and clear the
denominators of the coefficients. Include \(D_0\) as a factor of \(P\)
before constructing (1).

Along the unbounded sequence of lengths with at least \(c b^n\)
admissible words, the average of \(e((x'-x)u\cdot\alpha)\) is 1
for rational \(u\cdot\alpha\), and tends to zero otherwise. In
the latter case the dependence on \(U\) has frequency
\(b^{|V S_0|}u\cdot\alpha\), still irrational, so (2) applies.
It follows that every neighborhood of the original vector of phases
is attained arbitrarily far out in (1). One elementary verification
uses
\[
 \prod_{j=1}^{p}\cos^{2R}(\pi(x'-x)\alpha_j).
\]
The Fourier coefficients are nonnegative with constant coefficient
at least \((2R+1)^{-p}\), by the central binomial coefficient
bound. Its limiting mean for fixed \(R\) is at least that amount.
Outside a fixed neighborhood of the origin modulo 1 it decays
exponentially in \(R\), proving the assertion. Because \(x\) is
positive and all slopes irrational, the original fractional parts
lie away from their discontinuities.

## 5. Visits without the required word

Put \(\lambda=3/2\). The limit
\(A_0=\lim_i x_i\lambda^{-i}\) exists and is at least \(x_0-1\).
Indeed the scaled sequence decreases to its limit and
\[
 0\le x_i-A_0\lambda^i
 =\sum_{j=0}^{\infty}\frac{e_{i+j}}{2\lambda^{j+1}}\le1 .
\]
Thus \(\log_b x_i=\log_b A_0+i\theta+O(\lambda^{-i})\) with
\(\theta=\log_b\lambda\) irrational. Irrationality follows since
\(3^q\ne2^q b^p\) for integers \(q>0,p\ge0\).

For later use, the fractional parts of these logarithms have error
\(O(1/\log N)\) in interval frequencies uniformly in every segment
of \(N\) consecutive indices. Here are details. Put
\(Q=\lfloor\sqrt N\rfloor\) and choose coprime \(p,q\) with
\(1\le q\le Q\), \(|q\theta-p|\le 1/Q\), by pigeonholing and
reducing. Comparing the distinct positive integers \(3^q,2^q b^p\)
gives \(|q\theta-p|\ge c_b 3^{-q}\) for sufficiently large \(N\),
since their ratio lies between \(1/b\) and \(b\). Hence
\(q\gg\log N\). Split the interval into blocks of \(q\) consecutive
indices. In each block the linear progression is within \(1/Q\) of
a shifted grid of mesh \(1/q\). The remainder uses at most \(q\)
indices. Ignoring \(O(\log N)\) small indices and enlarging interval
ends by \(O(1/N)\) absorbs the error from the approximation to
\(\log_b x_i\). This proves the claimed frequency bound.

Let \(L=\lfloor\log_b\log N\rfloor\). Except at \(O(\log N)\)
small indices the first \(L\) digits of \(x_i\) lie above all
digits of \(a_i\), since the credit is at most polynomial and
\(x_i\) grows exponentially. Write \(h=|Z|\). Among the
\((b-1)b^{L-1}\) possible leading strings, at most the fraction
\[
 (1-b^{-h})^{\lfloor(L-1)/h\rfloor}
\]
avoid \(Z\) strictly after the first digit, by considering disjoint
blocks of \(h\) digits after that first one. Each leading string
specifies an interval of logarithmic fractional parts of length
\(O_b(b^{-L})\), so by the frequency bound it has at most
\(O_b(N/\log N)\) occurrences. Therefore the count of indices
without the required word in any length-\(N\) segment is
\[
 O(N/(\log N)^\delta),\qquad
 \delta=-\frac{\log(1-b^{-h})}{h\log b}>0.
 \tag{3}
\]

## 6. Completion

Consider a sufficiently late visit to the asserted safe set with the
required word. At the credit of the visit the original \(x\) exceeds
every periodicity threshold. Choose \(P\) a common multiple of the
periods and of \(D_0\) when necessary. Section 3 gives arbitrarily
large unsafe alternatives with the same automaton outputs and periodic
test values. Without rotation tests this contradicts safety immediately,
so (3) proves the quantitative assertion.

With rotations, if all nontrivial leading coefficient tests in the sense
of Section 4 of [the rotation note](rotations.md) have magnitude greater
than \(\exp(-c_0 i)\) for \(0<c_0<\log\lambda\), the sign at the
visit agrees with the leading sign. The same sign persists at all
sufficiently large alternatives with the same credit and sufficiently
close phases. Section 4 above produces such an unsafe alternative, again
contradicting safety. Thus every such visit forces an exponentially
small coefficient of the kind forbidden with bounded gaps by Lemma 3
of the rotation note.

Finally, suppose the union of finitely many permitted safe sets were
visited in every late interval of \(G\) indices. Apply (3) separately
to the word for each set. Choose a fixed large \(N\) so that in every
length-\(N\) interval, the total number missing any required word
is less than \(\lfloor N/G\rfloor\). Every such late interval
contains a visit with all the words present. This gives bounded gaps
for the exponentially small coefficient events, contradicting the
cited lemma. Here the combined list of slopes must satisfy its hypothesis
of at most two exceptional irrationals. For unions without rotations
the quantitative estimates add directly. This proves the assertions.
