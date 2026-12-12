# Asynchronous digit certificates require long auxiliary words

## Model and conclusions

Use \(H(x)=\lfloor3x/2\rfloor\) and \(x_t=H^t(8)\). A **rational
relation** is accepted by a finite directed graph with initial and
final states, in which each edge writes a symbol or the empty word
on each of two tapes. A pair is accepted when it is the pair of
labels of a path from an initial to a final state. Long fixed edge
labels may be split into single symbols. The machine can make
arbitrarily long runs writing on just one tape.

The first tape writes the base-\(B\) digits of \(x\), most or least
significant first in a fixed convention, \(B\ge2\). Leading zeros
may be allowed. The second tape writes a finite word \(z\) in any
fixed finite alphabet. Assign it a nonnegative integer \(a(z)\)
representing credit. No computational restriction on this function
is needed. Require every accepted pair to be safe, in the sense that
\[
    a(z)+\sum_{j=0}^{m-1}
       \big(2-3(H^j(x)\bmod 2)\big)\ \ge0\qquad(m\ge0).
\]
This includes an ordinary credit track in any integer base and
either direction, with any finite auxiliary information. Its
**whole** length counts, including any padding it actually writes.
A pause, when no symbol is written, costs zero. Any restrictions
on well-formed accepted pairs are part of the graph. The theorem
does not allow an external filter to reject unsafe outputs.

For each \(t\), let \(l(t)\) be the shortest length of \(z\)
accepted with \(x_t\), taking \(+\infty\) if none exists. The
credit in this minimum need not be the actual credit at time \(t\).

**Theorem R.** Put \(m=\lceil\log_2 B\rceil\). Uniformly in
\(S\ge0\), for all sufficiently large
\(N\) depending only on the relation and base,
\[
  \sum_{S\le t<S+N}\min\{N,1+l(t)\}\gg
   \begin{cases}
     N^2 & \text{for odd }B,\\
     N^{\log_2 3} & \text{for }B=2^a3^d,\ a\ge1,\ d\ge0,\\
     N^{1+1/(8192m)} & \text{for every }B .
   \end{cases} \tag{51}
\]
The implicit constants are positive and independent of \(S,N\).
For odd \(B\) one even has \(1+l(t)\gg1+t\).
For a finite family of graphs with the same counter base one
may take the minimum length over the family, by adding a tag
of bounded length and taking a disjoint union. Reverse paths and
auxiliary words first if the counter directions differ.

In particular **no safe asynchronous graph can certify the whole
orbit using \(O(\log(t+2))\) auxiliary symbols at time \(t\)**.
More generally, \(O(t^\gamma)\) symbols cannot suffice for all
times if \(\gamma<1/(8192m)\), or if \(\gamma<\log_2(3/2)\)
for binary counters. This rules out a safe invariant containing the blank seed and
preserved by successful steps on ordinary positional credit and
counter tapes, since the actual credit is at most \(2t\). The
same exclusion holds at checkpoints with bounded time gaps.
There is a quantitative gap statement in §4.

The [earlier aligned-automata obstruction](https://sciscape.io/p/b650d4b09a758821d98dec97b93a493556ed451a48101d5eab588b3b1263adc6)
uses the initial digits available in a synchronized high part.
Here a short auxiliary tape can be spent at arbitrary points,
including all leading counter positions. The argument instead
bounds occurrences of a single word **anywhere** in the counter
by the total number of auxiliary symbols, then uses the powers
of \(3/2\) inside the states. For the narrower aligned case
[Theorem S](certificates.md) has a stronger visit bound.

## 1. A word that always requires an auxiliary symbol

Read the counter from the low end. Reversal of all edges, starts,
ends and both words lets us do this, changing the naming function
to \(a(\operatorname{rev} z)\) if necessary. Trim the graph to the
vertices lying on accepting paths. If there are none, (51) is
immediate. Write \(s\ge1\) for the number remaining.

In an odd base, a cycle writing at least one counter digit and
no auxiliary symbol is impossible when the digit encodings are
canonical. Indeed, repeating it inside an accepting path gives
infinitely many counters at a fixed credit, the numerical values
of words \(U V^n W\) in a fixed base. This contradicts
[Lemma S1](certificates.md) applied to the geometric progression
with ratio \(B^{|V|}\), as in the proof of (33). If leading zeros
are allowed, pass first to an equivalent graph writing canonical
digits. A finite-state transducer erases a final all-zero suffix
after the last nonzero digit, writing the single digit 0 on an
all-zero representation. This can be done by guessing the last
nonzero digit and checking the rest. Composition preserves
rationality as detailed in §4 and does not change \(l(t)\).
Thus between successive auxiliary symbols, the number of digits
written is at most \(s-1\) after removing cycles that write nothing.
There are at most \(|z|\) more digits on edges writing auxiliary
symbols. Since \(\operatorname{len}_B(x_t)\gg_B t+1\), this proves
the odd-base assertion.

Suppose \(B\) is even. For a vertex \(q\), let \(L_q\) be the words
on the first tape realizable from \(q\) with no auxiliary output,
ending anywhere in the trimmed graph. This set is prefix closed.
For every finite digit word \(v\) there is a word \(v'\) such that
\(vv'\notin L_q\).

Indeed fix a path to \(q\), with auxiliary output \(z_0\). Fix from
each vertex \(r\) a path to a final vertex with auxiliary output
\(z_r\). The possible credits of these particular completions are
bounded by
\(A=\max_r a(z_0 z_r)\). Append \(v\) to the counter prefix on the
path to \(q\). Write \(h\) for its new length, \(u\) for its numerical
value and \(B^h=2^k w\) with \(w\) odd. By
[the losing-refinement construction](certificates.md), a refinement
of \(u\bmod2^k\) modulo \(2^{k+m}\), \(m>A+2k\), loses from
every initial credit at most \(A\). Choose \(c\bmod 2^m\) making
\(u+B^h c\) this residue. This is possible by invertibility of \(w\).
Take \(v'\) to write \(c\) in enough digits that
\(2^m\mid B^{|v'|}\). The residue is fixed from then on. Any path
on \(vv'\) from \(q\) writing nothing on the second tape would
therefore give, by one of the fixed completions, an accepted losing
pair. This proves the assertion even for nondeterministic graphs.

Starting with the empty word, successively extend it to leave each
\(L_q\). An extension never re-enters one of the earlier sets. Thus
there exists a nonempty word \(w\) occurring on **no** path that
writes no auxiliary symbol. Its length \(h_0\) may be bounded by
\(2^s-1\) by the subset construction on the subgraph with empty
auxiliary output, using all vertices as starts and closing under
empty moves. The first word with empty reachable set can be chosen
without repeating a subset. Reverse this word for the usual
most-significant-first notation.

On an accepting path, the subpath from the first digit of any
occurrence of \(w\) through its last digit must write at least one
auxiliary symbol. Each symbol can be charged at most \(h_0\)
times, as the edge writing it is either on one counter digit or
in one gap between consecutive digits. Consequently within the
ordinary unpadded digits
\[
                      \#w(x)\le h_0 |z|. \tag{52}
\]
No synchronization between the tapes was used.

## 2. Two ways to count leading occurrences

Fix any base \(B\ge2\) and nonempty word \(w\) of length \(\ell\).
For an interval \(I=[S,S+N)\) of times, let \(C_w(I)\) count its
occurrences wholly in the first \(N\) **most significant** digits
of the unpadded states, or in the entire state if shorter.
Overlaps count, but words may not cross between rows.
[Theorem B1](bands.md) proves \(C_w(I)\gg_{B,w} N^{1+1/(8192m)}\)
in all even bases by a sweep of intervals of near-integer cells.
This is enough for (51), without using the Subspace Theorem.

For comparison, here is an independent lower bound in every base
using [Lemma D](digits.md) and [the finite test (31)](counter.md).
It also supplies a count for each individual band after the
scaled counter first reaches its top index. Put
\(\theta=\log_B(3/2)\) and let \(D,M,K\) be the constants of (31)
and its rounding argument. Then
\[
 \liminf_{N\to\infty}\ \inf_{S\ge0}
     \frac{C_w([S,S+N))}
          {N\log_2 N\,\log_2\log_2 N}
       \ \ge\ \frac{\theta}{5(M+1)}. \tag{53}
\]

**Proof.** Write \(g_s=\beta(3/2)^s\), so \(7\le\beta\le8\) and
\(g_s\le x_s\le g_s+1\). Fix \(0<\epsilon<1\) and take the integer
top indices \(p\ge K\) satisfying
\[
       Dg_S < B^p \le Dg_{S+\lfloor(1-\epsilon)N\rfloor}.
\]
There are at least \(\theta(1-\epsilon)N-O_{B,w}(1)\) choices,
uniformly in \(S\). For each one, **reset the clock** to the first
time \(s_p>S\) when \(Dg_{s_p}\ge B^p\). Then
\(1\le Dg_{s_p}/B^p<3/2\). Let \(z_j\) be the nearest integer to
\(D x_{s_p+j}/B^p\). As in [§1 of the counter proof](counter.md)
we have
\[
  1\le z_j\le 3(3/2)^j,\qquad
  a_j=3z_j-2z_{j+1}\in\{-2,-1,0,1,2\}.
\]
The bound uses \(D/B^p\le1/16\). Whenever \(a_j\ne0\), at least
one row from \(s_p+j\) through \(s_p+j+M+1\) has the desired
word at a top index in \([p-M,p]\).

Use the dyadic intervals \([i,2i)\) in the reset clock with
\(i=2^t,\ i\ge i_0=\max\{1,\lceil\log_{3/2}D\rceil,4096(k+1)(M+1)\}\)
and \(2i\le\lfloor\epsilon N\rfloor\). All these rows are in \(I\).
The hits here fit in the unpadded row since \(g_{s_p+i}\ge B^p\).
In the \(4k\) bins of Lemma D mark only bins containing such a
hit. If at most \(k\) bins are marked, the nonzero \(a_j\)'s in
this interval obey its covering condition, with possible lookahead
\(M+1\) also at the right edge. The integers \(z_{i+j}\) satisfy
(20) with \(d=1\). Therefore, except on at most
\(B_k=2^{5k+110}(k+2)^{20}\) scales, there are at least \(k+1\)
distinct times with hits. Uniformly in \(p,S\) this gives at least
\[
 (k+1)\max\{0,\lfloor\log_2\lfloor\epsilon N\rfloor\rfloor
                   -\lceil\log_2 i_0\rceil-B_k\}
\]
hits for this top index. For any fixed \(0<\delta<1/5\), use
\(k=\lfloor(1/5-\delta)\log_2\log_2 N\rfloor\). Letting \(\delta\)
tend to zero gives a lower limit of at least \(1/5\) on division
by \(\log_2 N\log_2\log_2 N\).

Every hit used lies in the first \(N\) digits for large \(N\).
Indeed \(\operatorname{len}_B(x_s)-p+M+\ell\le\theta N+O_{B,w}(1)\)
for \(s\in I\) by \(B^p>Dg_S\) and \(x_s\le g_s+1\), and
\(\theta\le\log_2(3/2)<1\). Any single occurrence can be used by
at most \(M+1\) top indices. Sum over \(p\), then let \(\epsilon\)
tend to zero. This proves (53). \(\square\)

## 3. Proof of (51)

For \(B=2^a3^d\), the [translated packing proof](packing.md)
gives \(C_w([S,S+N))\gg_{B,w}N^{\log_2 3}\). To check the
restriction to the leading \(N\) positions in (53), note that
there \(p=P_0-t+k\), \(k>W+K+bt-W\), so \(p\ge P_0\), where
\(P_0=\lfloor\log_B g_S\rfloor\). Every resulting occurrence thus
lies within the leading \(\theta N+O_{B,w}(1)\) digits, exactly as
above. Use [Theorem B1](bands.md) for the remaining even bases.
In all bases the independent argument in (53) would already
exclude bounded-gap use with logarithmic auxiliary length.

In either case the number of hits counted in one row is at most
\(N\) and, by (52), at most \(h_0 l(t)\) when finite. This proves
(51) after dividing by \(h_0\), together with the earlier odd-base
argument. The empty graph and a graph accepting only finitely many
counters also satisfy these conclusions. \(\square\)

## 4. Checkpoints and lengths of gaps

Let \(C>0\) and \(G\ge0\) be fixed, \(G\) integral. Call a time
cheap if \(l(t)\le C\log(t+2)\). Count times \(t\in[S,S+N)\)
for which **none** of \(t,t+1,\ldots,t+G\) is cheap. Write
\(f_B(N)=N\) for odd \(B\), \(N^{\log_2 3-1}\) for even
\(B=2^a3^d\), and \(N^{1/(8192m)}\) otherwise.

**Corollary.** The number of these times is at least
\[
             c_G f_B(N)-1-C\log(S+N+G+2) \tag{54}
\]
for a constant \(c_G>0\) depending on the graph, \(B,G\), and
all sufficiently large \(N\), uniformly in \(S\). In particular
gaps in cheap checkpoints are unbounded. If \(B\) is even and
has no prime factor other than 2 and 3, every interval starting
at a sufficiently large \(S\) of length at least
\(C'(\log S)^{1/\log_2(3/2)}\) contains such a time, for a suitable
fixed \(C'\). In any base, length
\(\lceil C''(\log S)^{8192m}\rceil\) suffices for a suitable
fixed \(C''\). In an odd base all sufficiently late times already
fail to be cheap.

**Proof.** Compose the graph with the relation
\[
               (x,y),\qquad y=H^g(x),\quad 0\le g\le G
\]
on standard digit strings. This is a rational relation. For one
step, the equation \(3x-2y=e\) with \(e=0,1\) uses a bounded
carry \(c\) initialized to \(-e\) from the low end. For paired
digits \(u,v\), the next carry must be the integer
\((c+3u-2v)/B\). It stays in \([-3,3]\), and the final carry
must be zero. Shorter strings are padded with zeros at the high
end by transitions that read nothing after guessing the end
of a tape. Canonical representations can be checked by finite
states, and extra leading zeros can also be allowed if necessary.
This construction is exact by summing the carry identities
multiplied by successive powers of \(B\). Finite union and
composition suffice for \(0\le g\le G\). For composition take a
product of graph states and synchronize the transitions on each
nonempty intermediate symbol. A transition with empty intermediate
label may run by itself. Conversely any pair of matching finite
paths interleaves in this way by matching the intermediate symbols
in order.

The composite with the original graph accepts \((x,z)\) if
\((H^g(x),z)\) is accepted for some such \(g\). Give this graph
the credit \(a(z)+G\). It is safe because the initial \(g\) steps
can cost at most \(G\) in total and at any intermediate time.
For any \(t\) with a cheap time in \([t,t+G]\), this graph has
length at most \(C\log(S+N+G+2)\) at \(x_t\). If \(L\) times in
the interval lack such a certificate, the sum in (51) for the
composite is at most
\[
                NL+N(1+C\log(S+N+G+2)).
\]
Comparing with (51) proves (54). For the interval-length statements,
insert the indicated lengths into the right side and take the
fixed constants large enough for positivity. Larger intervals
contain the required initial segment. \(\square\)

A relation used as a true nonhalting invariant would have to
cover every successful successor from the blank seed under its
own safety guarantee. Formula (54) excludes even the weaker
bounded-gap use of these short certificates. It leaves open the
sign of the actual credit and the possibility of other kinds of
certificate.

## Finite tests

[The script](check_asynchronous.py) checks the charging implication
on all two-state binary graphs of silent edges, including empty
moves. Paid edges may write any digit and jump to any state in
this test. It also constructs losing extensions with different
credits for the possible completions, tests the carry relation
in six bases and checks translated clocks and their local hits in
three sample intervals. The finite endpoint \(x_E(2/3)^E\) serves
as an exact rational substitute for \(\beta\) through time \(E\),
as in [the packing tests](packing.md). Run
`python3 -B check_asynchronous.py` for [the counts](asynchronous-output.json).
The implementation tests the finite ingredients, with the universal
claims depending on the proofs.
