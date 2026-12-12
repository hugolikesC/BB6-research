# Effective superlinear factor complexity at seed 8

## Result and route

Let \(e_t=H^t(8)\bmod2,\ H(x)=\lfloor3x/2\rfloor\), continued
arithmetically regardless of credit. In the first \(L\) bits let
\(p_L(n)\) count the different factors of length \(n\) and
\(p_L^\pm(n)\) the number after identifying a word with its complement.

**Theorem E.** Given a positive integer \(K\), there is a terminating
algorithm to produce positive integers \(H_0,n_0\) for which
\[
        p^\pm_{H_0 n}(n)>K n \quad\text{for all } n\ge n_0. \tag{35}
\]
In particular the full word has \(p^\pm(n)/n\to\infty\) with a
computable rate of divergence. This is a computability result.
There is no practical claim about the size of the search.

The [copy bound](proof.md) already gives the qualitative conclusion
and a sharper relation between the required prefix length and \(K\).
Here both bounds in (35) can be sought by a terminating finite search.
The proof is independent of the Subspace Theorem. Its arithmetic
feature is that \(q=2/3\) contracts at **both** the real and the 2-adic
place, with irrational ratio of the logarithmic rates. An auxiliary
linear system will be underdetermined at one of these places, even
if its original rows are algebraically dependent.

Sections 1 and 2 reduce (35) to a statement about rational sums.
Sections 3–6 give a self-contained proof for these sums. Section 7
details how to search for finite bounds.

## 1. A statement about rational sums

Set \(b=\log_2 3,\ \lambda=b-1,\ c=1/b\). Thus \(1-c=\lambda/b\),
and \(c\) is irrational by unique factorization.

**Lemma E1.** Fix positive integers \(d,A,B\), with \(B\ge 8\).
There is an algorithm producing \(H_0,n_0\) such that the following
data cannot exist at any \(n\ge n_0\) with \(H\ge H_0\).

* There are \(d\) rationals \(y_i\) of absolute value at most \(B\),
  each with positive odd denominator at most \(3^{An}\).
* At each level \(j=0,\ldots,H-1\) there are at most \(B\) terms
  \(u q^a y_i\), with integer \(|u|\le B\) and integer
  \(jn\le a<(j+1)n\). Labels and shifts can vary between terms,
  including between appearances of the same \(y_i\).
* For every \(1\le h\le H\), writing
  \[
     f_h=8-\sum_{j<h}\sum_{\text{terms at }j}u q^a y_i ,
  \]
  one has
  \[
       |f_h|_\infty\ge 1/B,\qquad |f_h|_2\le2^{-hn}. \tag{36}
  \]

Only a finite number of labels is needed. There is no synchronization
condition on the exponents across levels. In particular their ratios
to \(n\) may have irrational limits, and two exponents may differ
by a bounded integer or by a quantity growing more slowly than \(n\).

## 2. From few factors to a bounded number of labels

Assume \(n\ge3,\ L=Hn,\ p_L(n)\le K' n\), where we will take \(K'=2K\).
For each \(m\) between \(\lfloor n/2\rfloor\) and \(n-1\), use the
directed graph with vertices the occurring length-\(m\) words.
Each distinct occurring length-\((m+1)\) word gives an edge from
its length-\(m\) prefix to its length-\(m\) suffix. Only the final
vertex of the observed walk can lack an outgoing edge. The number
of vertices with two outgoing edges is at most
\(p_L(m+1)-p_L(m)+1\). Summing the differences shows there is an
\(m\) with at most \(2K'+1\) such vertices. Also
\(p_L(m)\le p_L(n)+n-m\), by extending all but possibly the last
\(n-m\) starts.

Mark the branching vertices and the first and last vertices. There
are at most \(s=2K'+3\) marks. Cut the observed walk at **every**
visit to a marked vertex. Each piece between consecutive visits is
determined by its first edge, since all intervening vertices have
one outgoing edge. No unmarked vertex can repeat inside it, since
that would trap the walk before its next mark. There are at most
\(2s\) kinds of pieces and each has at most
\(p_L(m)\le(K'+1)n\) edges. A piece of \(l\) edges outputs the
first symbol of each successive vertex before its final vertex,
thus \(l\) bits. After the walk append the terminal length-\(m\)
word. This outputs the input word exactly.

Regard the pieces as edges between marks. Call an edge short if its
length is below \(n/(32s)\). Use the strongly connected components
of just the short-edge graph. The following observation deals with
arbitrarily many short edges in one component.

In any component containing a directed cycle, choose at each vertex
\(v\) a simple directed return walk. It outputs a nonempty word
\(P_v\) of length less than or equal to \(n/32\). The infinite
periodic word \(R_v=P_v^\infty\) starts with the whole vertex \(v\)
of length \(m\). This follows by the overlap of successive vertices,
even for concatenations of edges never seen together in the input.
For any short edge from \(v\) to \(w\) in this component, its output
followed by \(R_w\) also begins with \(v\). The tail of \(R_v\)
after that output and \(R_w\) agree for at least \(m-n/32\) bits.
This exceeds the sum of their periods. Two infinite periodic words
agreeing for the sum of their periods agree everywhere. Indeed if the
periods are \(a,b\), the first word agrees with its own \(b\)-shift
on \(a\) positions by the second word, hence everywhere, and the
first \(b\) positions then determine both words. Thus **every**
short path inside this component outputs the corresponding prefix
of \(R_v\), ending at the phase \(R_w\) of its final vertex.

For a finite or infinite binary word put
\(G(V)=\sum_{j<|V|} V_jq^j/3\), using the geometric series formula
for a periodic infinite word. A finite length-\(l\) word has
denominator dividing \(3^l\). For \(R_v\) it divides
\(3^{|P_v|}-2^{|P_v|}\). All these values lie in \([0,1]\) at
infinity and in \(\mathbb Z_2\) at 2.

* Assign each long edge or short edge between different components
  one label for the value of its output. When it starts at \(a\)
  include \(q^a\) times that label.
* Collapse each maximal nonempty path of consecutive short edges
  within a component to one piece. For such a piece from \(v\) to
  \(w\) occupying \([a,a+l)\), include
  \(q^a G(R_v)-q^{a+l} G(R_w)\). This identity follows by cutting
  the periodic word. Components without a cycle have no internal edge.
* Include one more label for the terminal word at its start.

At most \(d=3s+1\) labels are needed, with \(A=K'+2\) sufficient.
Pad by zeros. The number of terms in any shift interval
\([jn,(j+1)n)\) is at most \(B=1000(s+1)^2\). Indeed there are
at most \(32s+1\) long-edge starts there. Between long edges, the
path in the component graph visits at most \(s\) components,
so has at most \(s\) internal pieces and \(s-1\) crossing edges.
Even allowing one extra run at either end, two terms per piece,
and the terminal word gives the stated bound.

Truncating the sum to shifts below \(hn\) gives the value of a word
agreeing through the first \(hn\) bits. A finite piece is included
whole if its start is below the cut. An internal path crossing or
ending at the cut contributes its whole infinite periodic continuation
because the negative end term has not yet been included.
Earlier complete pieces telescope exactly. Thus the truncated value
lies in \([0,1]\), and agrees 2-adically with the value of the
actual prefix modulo \(2^{hn}\). By
[the seed identity](proof.md), (36) holds. Lemma E1 excludes
these data for all \(n\ge n_0,\ H\ge H_0\). Since
\(p_L(n)\le2p_L^\pm(n)\), this proves Theorem E subject to Lemma E1.

## 3. Formal shifts and normalized sizes

We first describe the limiting data that would result from arbitrarily
long lists in Lemma E1 at unbounded \(n\). Section 7 shows that failure
of a finite **computable** search gives the same data.

Use symbols for \(1,n\) and for the at most \(B\) exponents at each
level \(j\ge0\), padding with zero coefficients if needed. Fix all
coefficients and labels. Take the additive group \(G\) of integer
linear combinations of the symbols, identifying equal combinations.
It is totally ordered with least positive element 1. We require
\(n>m\) for every ordinary integer \(m\), and
\(jn\le a<(j+1)n\) for each exponent at level \(j\).
There is an order-preserving additive map
\(\sigma:G\to\mathbb R\) taking \(1\) to 0 and \(n\) to 1, with
“order-preserving” allowing equality. One may use the cut
\(\sup\{p/r:r>0,\ pn\le rg\}\) for \(\sigma(g)\).
Every \(g\) is bounded by a fixed multiple of \(n\) in magnitude.

For actual witnesses along a sequence these data follow by diagonal
subsequence selection on the countably many comparisons and bounded
labels, and taking limits of exponents divided by \(n\). Equivalently
one can start with the abstract data. A positive element bounded by
an ordinary integer is itself an ordinary integer by discreteness.
Hence \(\Gamma=G/\mathbb Z\) is totally ordered, and distinct classes
have representatives separated by more than any ordinary integer.
The map \(\sigma\) descends to \(\Gamma\). It need not be injective.

Use a ring \(R\) of finite formal rational sums of \(q^g,\ g\in G\),
with multiplication by adding exponents and the rule
\(q^{g+j}=q^j q^g\) with ordinary rational \(q^j\) for \(j\in\mathbb Z\).
There is one basis element per class of \(\Gamma\), after fixing any
representatives. Each multiplication of representatives includes the
rational correction if their sum differs from the chosen representative
by an integer. The group law makes the construction associative.
There is no assumption of a basis of \(G\) over \(\mathbb Z\).

Allow also the ring \(R^*\) of formal sums with only finitely many
nonzero classes below every fixed real bound on \(\sigma\).
Their supports are bounded below. Multiplication is well defined
because only finitely many pairs can contribute below any fixed bound.
A nonzero series has a least class in the order on \(\Gamma\), found
among the finitely many classes up to the scale of any one term.
The least term in a product comes from the pair of least terms and
cannot cancel. Thus both rings are domains. For a series \(P\)
write \(\nu(P)\) for the smallest \(\sigma\) in its support, with
\(\nu(0)=+\infty\). It is additive on products, is at least the
minimum on sums, and extends to the fraction field of \(R^*\).
Use the minimum of the entry values for vectors and matrices.

Let \(Y=(Y_1,\ldots,Y_d)\) and take a proper prime ideal \(I\)
in \(R[Y]\) with \(I\cap R=0\). It records exact zeros at the
witnesses. In the domain \(R[Y]/I\) suppose nonzero elements have
two real log sizes \(w_\infty,w_2\). Zero has sizes \(-\infty\).
Write bars for images in this domain. The following are the only
properties required.

1. Each size adds on products and is at most the maximum on sums.
   For \(0\ne P\in R\),
   \[
      w_\infty(P)=-\lambda\nu(P),\qquad w_2(P)=-\nu(P). \tag{37}
   \]
   The \(Y_i\) have sizes at most zero.
2. For \(P=\sum c_{g,\mu}q^g Y^\mu\) a finite expression of
   \(Y\)-degree at most \(D\), with \(\overline P\ne0\),
   \[
      w_\infty(\overline P)+w_2(\overline P)
       \ge -b(\max(0,\max_g\sigma(g))+dAD). \tag{38}
   \]
3. For \(f_h\) from (36) with \(Y_i\) in place of \(y_i\),
   \[
    w_\infty(\overline f_h)\ge0,\qquad w_2(\overline f_h)\le-h
       \quad(h\ge1). \tag{39}
   \]

For actual sequences use limits of base-two log absolute values divided
by \(n\), after fixing by diagonal selection whether each expression
is always zero or always nonzero. All expressions form a countable set.
The log sizes of any nonzero evaluation are bounded after normalization
by the exponent bounds and the following denominator argument. Multiply
\(P\) by a common denominator of its rational coefficients, by
\(3^{\max(0,\max g)}\), by \(2^{\max(0,\max(-g))}\) and by the
product of all \(y_i\)-denominators to power \(D\), interpreting
the exponents here as the integers at an actual witness.
The resulting nonzero integer has product of real and 2-adic norms
at least 1. The extra power of 2 cancels between the two places.
This proves (38) up to an error tending to zero from the fixed
coefficient denominator. For (37) combine terms of equal class.
The least representative then dominates at **both** places since
every gap to another class tends to infinity. The real triangle
inequality costs at most \(1/n\) in normalized log size for adding
two terms. This gives property 1. Property 3 follows from (36).

## 4. A dimension estimate for shifts

**Lemma E2.** Let \(P\) be a fixed \(r\)-by-\(s\) matrix over \(R^*\).
If \(0<a<1\) and \(r<as\), then for every sufficiently large integer
\(T\) there is a nonzero column \(V\in R^s\), supported in
\(0\le\sigma<aT\), with
\[
                           \nu(PV)\ge T. \tag{40}
\]
The empty system with \(r=0\) is allowed.

**Proof.** Let \(\tau\) be the class of \(n\) in \(\Gamma\), of
scale 1. Project to the additive group \(\Gamma/\mathbb Z\tau\).
Let \(S\) consist of 0 and the projections of all support classes
of \(P\) of scale below \(T\). This set is finite, with no required
bound on its size. Choose \(\epsilon>0\) with
\(r(1+\epsilon)<as\). There is a finite nonempty set \(U\) in
the quotient with
\[
           |U+S|\le(1+\epsilon)|U|.
\]
Indeed the \(j\)-fold sumsets of \(S\), starting with the singleton
0, have size at most \((j+1)^{|S|}\). They cannot grow by a factor
above \(1+\epsilon\) at every step. Use one of them for \(U\).

Lift each member of \(U\) to a class of scale in \([0,1)\) by adding
an integer multiple of \(\tau\). In each of \(s\) entries use all
these lifts plus \(j\tau\), \(0\le j<\lfloor aT\rfloor\), with
independent rational coefficients. There are
\(s|U|\lfloor aT\rfloor\) parameters. The support of the product below
\(T\) projects into \(U+S\), and its scale is bounded below by
\(-C\) for a fixed integer \(C\ge0\) depending only on \(P\).
Within any one coset successive available scales are spaced by 1.
Thus at most \(r|U+S|(T+C+1)\) rational linear equations make every
such coefficient zero. For \(T\) large the dimension inequality is
strict, independently of \(S,U\). This proves (40). \(\square\)

The normalization of each lift separately is important. The cost
in (38) is the largest actual shift. An arbitrarily complicated sum
of original exponents, shifted back into \([0,1)\) in scale, still
costs at most one unit in this argument.

## 5. Splitting the rank

Let \(K_0=\operatorname{Frac}(R)\), \(K_1=\operatorname{Frac}(R^*)\).
Localize \(R[Y]/I\) to a \(K_0\)-algebra \(\mathcal A\), then
extend scalars to \(K_1\), obtaining \(\mathcal A_1\).
The localization is injective because \(I\) is prime and misses
nonzero elements of \(R\). Scalar extension preserves vector-space
bases. We do **not** assume \(\mathcal A_1\) is a domain.

Let \(h_D\) be the dimension of the span of the monomials of
\(Y\)-degree at most \(D\) in \(\mathcal A\). Choose monomial
bases for these spaces. The same dimensions hold in \(\mathcal A_1\).
The coefficientwise limit \(f\) of \(f_h\) is a polynomial of
\(Y\)-degree at most 1 over \(R^*\), since terms at level \(j\)
have scale at least \(j\). Write \(r_D\) for the rank over \(K_1\)
of multiplication by its image in \(\mathcal A_1\), from the
degree-\(D\) space to the degree-\((D+1)\) space.

Both \(h_D\) and \(r_D\) are eventually polynomials in \(D\) with
rational coefficients. For \(r_D\), use the degree-\(D\) image
in the quotient of \(\mathcal A_1\) by the annihilator of \(f\).
Here is the elementary dimension argument for either quotient.
Order monomials first by total degree, then lexicographically.
The leading monomials of an ideal are closed under multiplication
by monomials. There are finitely many minimal ones by divisibility.
Indeed an infinite sequence of exponent vectors has a subsequence
nondecreasing in every coordinate, by successive extraction in each
coordinate of nonnegative integers. The complementary monomials of
degree at most \(D\) form a basis of the filtered image by leading-term
reduction and independence. Inclusion-exclusion over the finitely
many minimal forbidden multiples counts them by a sum of shifted
binomial polynomials for large \(D\).

We have \(1\le h_D,\ 0\le r_D\le h_D\). Thus \(h_{D+1}/h_D\to1\)
and \(r_D/h_D\) has a rational limit, possibly zero. Since \(1-c\)
is irrational, for a **fixed** \(D\) we obtain the following
strict alternative.
\[
 \begin{array}{ll}
   \text{real case} & r_D<(1-c)h_D,\\[2mm]
   \text{2-adic case} & h_{D+1}-r_D<c h_{D+1}.
 \end{array} \tag{41}
\]
There is no need to determine which case applies, or to locate
a formal component on which \(f\) vanishes.

Use the row \(E\) of the \(h_D\) basis monomials and the row \(E'\)
of the \(h_{D+1}\) basis monomials. There is a common
\(0\ne d_0\in R\) and fixed matrices \(B_i\) over \(R\) for
\(0\le i\le d\), with
\[
       d_0 Y_i E=E'B_i\quad\bmod I,\qquad Y_0=1.
\]
In fact one only clears denominators in the finitely many
\(K_0\)-linear expansions. Combine these matrices using the
coefficients of \(f_h\) to obtain \(M_h\) such that
\(d_0 f_h E= E'M_h\bmod I\). Write \(M\) for the corresponding
combination with \(f\). Then
\[
   \operatorname{rank}_{K_1}M=r_D,\qquad
   \nu(M_h-M)\ge h-C_0 ,
\]
for a fixed constant \(C_0\). All matrices \(M_h,M\) have \(\nu\)
bounded below uniformly.

## 6. Contradiction at one of the two places

The following estimates use constants independent of a large
auxiliary precision \(T\). For any vector \(V\) from Lemma E2,
evaluating \(E V\) or \(E'V\) in the corresponding basis gives a
nonzero class modulo \(I\), by independence over \(K_0\). Both
sizes are at most zero by (37) and the support condition, and their
sum is at least \(-b(aT+dA(D+1))\) by (38).

**Real case.** Write \(r=r_D\) and choose \(r/h_D<a<1-c\).
Apply Lemma E2 to \(r\) independent rows of \(M\) with \(s=h_D\).
All other rows are fixed \(K_1\)-linear combinations of them.
Hence \(\nu(MV)\ge T-O(1)\), also true for \(M_T V\).
Consequently
\[
 w_\infty(\overline{d_0 f_T E V})
     = w_\infty(\overline{E'M_T V})\le-\lambda T+O(1).
\]
Since \(d_0\) is fixed and \(w_\infty(\overline f_T)\ge0\),
the same upper bound holds for \(\overline{EV}\).
With \(w_2(\overline{EV})\le0\) this contradicts (38) for large
\(T\), because \(ba<\lambda\).

**2-adic case.** Write \(r=r_D,\ s=h_{D+1}\) and choose
\((s-r)/s<a<c\). Select \(r\) independent columns of \(M\) and
\(r\) rows on which they form an invertible square matrix \(J\).
Let \(C\) be the selected column matrix, \(\pi\) the projection
onto the selected rows and \(\pi'\) the projection onto the other
rows. Put
\[
 \Delta=\det J,\qquad P=\pi'(\Delta I_s-C\operatorname{adj}(J)\pi).
\]
These entries belong to \(R^*\). Apply Lemma E2 to \(P\) with
\(s-r\) rows. It gives \(V\) of length \(s\) with \(\nu(PV)\ge T\).
The selected rows of \((\Delta I_s-C\operatorname{adj}(J)\pi)V\)
vanish identically. Replace \(M\) throughout by \(M_T\), using
the same rows and columns and subscripting the resulting matrices
by \(T\). Every changed entry of these fixed polynomial expressions
differs by terms of scale at least \(T-O(1)\). Thus
\[
 \Delta_T V=C_T W_T+Z_T,\qquad
 W_T=\operatorname{adj}(J_T)\pi V,\qquad
 \nu(W_T)\ge-O(1),\quad \nu(Z_T)\ge T-O(1).
\]
Now \(\Delta_T\in R\) has \(\nu(\Delta_T)=\nu(\Delta)\)
for large \(T\), since \(\Delta\ne0\). In particular (37) gives
\(w_2(\Delta_T)=-\nu(\Delta)\). Multiply by \(E'\) on the left.
The columns of \(E'C_T\) equal the corresponding entries of
\(d_0 f_T E\) modulo \(I\). By (39) their 2-adic sizes are at
most \(-T+O(1)\). The \(Z_T\) term has the same bound by (37).
It follows that \(w_2(\overline{E'V})\le-T+O(1)\).
With real size at most zero this contradicts (38) since \(ba<1\).

This rules out the stated abstract data. In particular it gives
the ordinary finiteness assertion by subsequence selection. We next
justify effectivity, which does not follow from finiteness alone.

## 7. A terminating search for \(H_0,n_0\)

Here is an algorithm using finite Boolean assignments and rational
linear inequalities. It need not manipulate the rings of series
or compute any Hilbert polynomial. Fix \(d,A,B\).

Start with the countable free additive group on the symbols of §3,
and formal polynomials with rational coefficients, integer linear
combinations of symbols as exponents, and nonnegative powers of \(Y\).
Each is a finite list. Use the following countable list of flags
and real variables.

* Choose labels and bounded integer coefficients at each level,
  including padding to \(B\) terms. For each group expression \(g\)
  choose a sign (negative, zero or positive) and a real \(\sigma(g)\).
* For each finite polynomial expression \(P\) choose a zero flag and
  two real variables for its sizes. Use dummy values 0 for a
  flagged zero and interpret its sizes in the rules as \(-\infty\)
  by case splitting.

Enumerate the following tests fairly, for example by total encoding
length. Each test uses only finitely many flags, labels and reals.

1. Enforce the order and additive rules of §3. Explicitly, 0 has
   zero sign, opposite expressions have opposite signs, sums of
   nonnegative elements are nonnegative, and a sum of a positive
   and a nonnegative element is positive. Require \(1>0\),
   \(g>0\Rightarrow g\ge1\), \(n>j\) for each ordinary integer
   \(j\), and the indicated level bounds. These rules give the
   ordered group after quotienting by zero signs. Require \(\sigma\)
   additive, nonnegative on nonnegative elements, with the values
   on \(1,n\) as above.
2. The zero flags obey the proper prime ideal rules on formal
   expressions. Test 0, 1, addition of zeros, multiplication by
   arbitrary expressions, and the implication from a zero product
   to a zero factor. Use formal addition and multiplication of lists
   modulo ordinary polynomial identities. For each \(g-h=j\) with
   \(j\) ordinary, require \(q^g-q^j q^h\) flagged zero, using
   the rational constant \(q^j\) as in §3. Require equal sizes for
   expressions whose difference is flagged zero. This gives exactly
   the needed descent to the quotient. Include the product, sum
   and individual-label size bounds in property 1 of §3.
3. For \(P=\sum_{i=1}^m c_i q^{g_i}\) with nonzero rational
   coefficients, compute an integer \(L\ge1\) so large that
   \[
     \sum_{i>1}|c_i|q^L < |c_1|/2,\qquad
     \max_{i>1}|c_i|_2\,2^{-L}<|c_1|_2
   \]
   with the empty maximum interpreted as 0. Require that if
   \(g_i-g_1\ge L\) for all \(i>1\), then the expression is
   nonzero with sizes \(-\lambda\sigma(g_1),-\sigma(g_1)\).
   Every nonzero member of \(R\) has such a presentation after
   combining equivalent exponents, since distinct classes have
   gaps above all ordinary integers. This supplies (37) and
   injectivity on \(R\).
4. Include (38) on every nonzero finite expression and (39) for
   every \(h\), requiring \(f_h\) nonzero. For a size constraint
   involving a chosen label tuple, enumerate all finite tuples
   and condition the constraint on those flags.

At stage \(l=1,2,\ldots\) take the first \(l\) tests. Enforce all
Boolean rules exactly. For real equalities take both weak inequalities.
Replace each irrational coefficient in an inequality by a rational
approximation with total error at most \(1/l\) on the bounded variables
in that inequality. The only such constants required are \(b,\lambda\),
which can be bracketed to any precision by comparing integer powers.
Relax each resulting real inequality by \(2/l\). Maximum expressions
are finite disjunctions or conjunctions of inequalities. At each
stage also impose fixed compact boxes for every real variable involved.
For example an exponent expression with integer coefficients has
\(|g|/n\le C_g\) given by summing absolute coefficient times the
individual bounds \(1,1,j+1\) for \(1,n,a_j\). For a fixed polynomial
\(P=\sum c_{g,\mu}q^gY^\mu\) take \(C=\max C_g\),
\(D=\deg_Y P\), and let \(J\ge1\) clear the rational coefficients.
If \(P\) is a nonzero evaluation, then
\[
 J\,2^{Cn}3^{Cn}\left(\prod_i\operatorname{den}(y_i)\right)^D P
\]
is a nonzero integer of magnitude at most
\(J\,2^{Cn}3^{(C+dAD)n}2^{Cn}B^D\sum |c_{g,\mu}|\).
The numerator and displayed denominator bound both normalized
log sizes in magnitude, e.g. by the sum of their base-two log
upper bounds at \(n=1\), rounded up and increased by 1.
Use a dummy box for the zero polynomial. Thus all boxes are
effective and do not grow with the stage.

Enumerate the finitely many assignments of flags in this stage.
After splitting disjunctions, rational linear feasibility can be
decided by eliminating one variable at a time, comparing all pairs
of lower and upper bounds. If no assignment survives, stop.

For precision about the returned thresholds, let \(H_l\) be at
least 1 and large enough to include all levels and cuts mentioned
in the stage. An actual witness with \(H\ge H_l\) provides the
signs, exact zero flags, and real variables \(g/n\) and
\(n^{-1}\log_2|P|_v\) for its nonzero evaluations. All Boolean
rules hold when \(n\) exceeds the ordinary integers in the
requirements \(n>j\). In the exact real tests the discrepancies
are bounded by \(C_l/n\) for an explicitly computable \(C_l\).
One can use the maximum of the following numbers, rounding upward.

* Use 1 for \(\sigma(1)=0\) and the triangle inequality, and
  \(\log_2 B\) for the label sizes and (39).
* For test 3 use \(1+|\log_2|c_1||+|\log_2|c_1|_2|\), by the
  two displayed domination bounds. For (38) use \(\log_2 J\)
  for the coefficient denominator as in §3.
* All other listed real equalities and inequalities hold exactly.
  Safe integral upper bounds for the logarithms can be obtained
  from bit lengths of the relevant rational numerators and denominators.

Take \(n_l\) above the finitely many required ordinary integers
and at least \(l\max(1,C_l)\). The errors and the rational
approximations now fit the relaxation \(2/l\). Thus if the stage
fails, returning \(H_0=H_l,\ n_0=n_l\) is sound.

If no stage failed, pick a feasible point in every stage. After
discarding initial stages as needed, diagonal extraction stabilizes
every finite-valued flag and gives limits for every bounded real
variable. All the exact tests hold in the limit because the real
conditions, once flags are fixed, are closed with errors tending
to zero. We obtain precisely the data ruled out in Sections 3–6. This
proves termination and Lemma E1. \(\square\)

## What the argument uses

The two sizes are the normalized real and 2-adic logs of rational
evaluations. The product bound (38) is elementary. Lemma E2 is a
finite-dimensional shift count, motivated by the shifted forms in
[the qualitative proof](proof.md). The rank split lets one use
either smallness of \(f_h\) at 2 or its separation from zero at
infinity. In particular we did not assume rationality of a series
from a repeating schedule or effective bounds for solutions of
general subspace inequalities. The search in §7 is specified
mathematically and has no asserted feasible runtime. [The finite
tests](check_effective.py) target the graph reduction, the arithmetic
normalization and examples of the rank split.
