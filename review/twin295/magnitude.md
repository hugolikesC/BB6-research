# The final score and its exact binary scale

**Claim.** Let $\lambda(a)$ be the binary length of a positive integer. For line 295 and also its TM226 twin with terminal action 1RZ, the final number of 1s $\sigma$ satisfies
$$
 \lambda(\lambda(\sigma))=e+4605,
$$
where $e$ is the 251-digit exponent measured **after the 3,072-output anchor** in [audit.json](../orbit295/audit.json). [magnitude.log](magnitude.log) prints the full result. The same conclusion holds with any terminal write or direction since the margins below exceed one. The exact scores for the two displayed machines differ by one.

The proof assumes the [verified numerical trajectory](../orbit295/README.md) and the [queue rules](../../teams/G/BRIDGE.md) with their raw-table interpretation. It gives a bounded symbolic expression for the scores. It gives only a lower bound on the time for these machines. It does not improve the known six-state record.

## 1. Count every generated entry, including the unused tail

Write $B_n=F_{n+3}-2$, using $F_0=0,F_1=1$. Let $N$ be the final reader level, $I$ the zero-based index of the decisive output after the four seeds, and $K=I+4$. There are exactly $K$ permanent takes before the decisive item arrives at the front. Let $D$ be the sum of the **original**, unincremented, $K$ items consumed. This is 46 plus the sum of the first $I$ outputs. It is defined by at most $I$ applications of the queue table from the seed, keeping only those first $I$ outputs. A row writing multiple outputs may straddle this cut.

Let $A$ count pair rows, $S$ count successful special rows and $L_2$ count those special rows that return at 4. These counts end at the last S checkpoint, before the terminal test. There are exactly $N-1$ up rows, since only up changes the level in the grouped table. The register starts at 4 and ends at 1. The up rows subtract a total
$$
 W=\sum_{n=1}^{N-1}(B_n+1)=F_{N+4}-(N-1)-5 .
$$
Each pair adds 2. Each take adds the actual front value plus 2. The front values taken sum to $D+S$, since each prior test adds 1 and the final item has delay one, with no successful prior test on that item. Every successful special also adds 1 or 3 to the register. Thus
$$
 -3=-W+D+2(K+A+S+L_2).
$$
At each emitted item the queue sum is multiplied by $2^b$ plus an additive correction, where $b=1,2,3$ for multipliers 1, 3, 7 respectively. A pair and an ordinary special each emit two items and contribute three exponent units. A large special emits four and contributes six. Therefore the total output count $R$ and total exponent $E$ since the seed satisfy
$$
\begin{aligned}
 R &= N-1+K+2(A+S+L_2)=F_{N+4}-8-D-K,\\
 2E&=2(N-1+K)+6(A+S+L_2)=3(F_{N+4}-8-D)-(N-1)-4K .
\end{aligned}
$$
These are exact identities. In particular the input stream needed to predict the halt is a small fraction of the stream actually produced. Compute the live queue at the final test by at most $R$ row applications from the seed, stopping after exactly $R$ emitted items. This is a finite bound because every nonterminal row emits at least one item and the arithmetic proof locates the terminal test. Write $q_G$ for its sum and $L_G=4+R-K$ for its length.

## 2. Count the final tape

Let $\tau_0=3,\tau_1=7,\tau_{n+2}=B_{n+2}+4+\tau_n$. This counts the ones in baseT, since each r1 token has one, r2 has two and r3 has three. Put $b=B_N$, $z=B_{N+2}$ and $v$ for the decisive item. The final two preparatory outputs are $q_G$ and $2q_G-b-1$, withdrawing $v$ temporarily. The list entering M2 has sum $s=4q_G-v-b-1$, length $L_G+1$ and argument $x=v-z+1\ge z+1$.

Use the two explicit stacks of [gate_raw](../../proof295/Rows295.lean). On the auxiliary L side the initial (0,1) pair has two 1s. A Q token has two, a (2,0) token has one. The count on this side, including the scanned cell before the last two transitions, is
$$
 2+2(x-z-1)+(2s+L_G+1)+1+2(s+x-2).
$$
On the R side one extra 1 precedes the stack. A P token contains three 1s. The tail has $\tau_N-3$ by deletion of three r1 tokens. Its count including that extra 1 is
$$
 1+6z+2+1+15+3+\tau_N-3 .
$$
The last two transitions write 1 on existing ones. Adding the counts cancels $z$ and $v$, giving
$$
 \boxed{\sigma=16q_G-4B_N+L_G+17+\tau_N}.
$$
[The twin](Twin.lean) has score $\sigma-1$. The formula agrees with all eight synthetic terminal rows of the independent raw simulator.

## 3. Exponential growth of the sum

Between the seed and the last test, $q_G$ obeys
$$
 46\cdot 2^{E-3K}\le q_G<2^{E+N+11}.
$$
For the lower inequality an up or pair has at least its nominal growth. A take has sum $2q+z-v\ge q$ and loses at most one exponent unit. The first update of a small special has sum $4q+b-2v-1\ge2q$ and also loses at most one. A middle or large special starts with $2q-v\ge q$. All later updates within those specials have nonnegative corrections. There are $K$ takes and at most $2K$ successful tests. These inequalities also show that the sum never decreases at intermediate outputs.

For the upper inequality every consumed value including increments is less than $F_{N+5}$, by the strict next crossing $J_m>J_n+v+t$ and $m\le N$. All earlier tests are on these same items. From the register rules $x$ is at most $2F_{N+5}+3$. These bounds, $B_{n+2}<F_{N+5}$ and $F_j\le 2^{j-1}$ show that every additive term in a sum update has absolute value below $2^{N+10}$. Divide each update by its cumulative power of two. Since each exponent increment is at least 1, the normalized additive terms sum in absolute value to less than $2^{N+10}$. Adding the initial 46 proves the claim.

## 4. Locate the scale with integer inequalities

Set $U=2^{e+4603}$, $Q_*=q_*2^e$, with $q_*$ the anchor of [the second audit](../orbit295/README.md). Let $q_{\rm pre}$ be the sum immediately before producing the special multiplier-7 output, after the two preceding preparatory emissions in the same row. The producer has taken 561 entries and temporarily removed one. Thus $D-q_{\rm pre}$ is the sum of those 562 **original** entries. All previous increments belong to the permanently or temporarily removed entries. No other remaining entry has been incremented. Each removed original was already present or emitted by the anchor, hence bounded by $q_*$ by monotonicity. The certified sum error $|q_{\rm pre}/2^e-q_*|<4\cdot2^{850}$ gives
$$
 0.999Q_*<D<1.001Q_* .
$$

The [short checker](magnitude.py) uses $P,M,C$ from [Geo295.lean](../orbit295/Geo295.lean). The scaled log enclosures from the second audit show that $((N-1)M-C-eP)/P$ differs from $\log_2(\phi^{N+4}/(\sqrt5 Q_*))$ by less than $2^{-1380}$. It is strictly between 0.926 and 0.927. Raising rational endpoints to the thousandth power gives $1.891<2^{0.925}$ and $2^{0.928}<1.910$. Binet's correction is less than 1 in absolute size. Consequently
$$
 1.890 Q_* < F_{N+4}<1.911 Q_*,\qquad
 1.515U<Q_*<1.516U.
$$
In particular $2.010U<\frac32(F_{N+4}-D)<2.080U$. The subtracted terms in $E$ are below $4N+20$ and $1000(100N+50000)<2^{900}<U$. Hence $E-3K>2U$ and $E+N+20<4U-2$.

Finally $L_G\le q_G$ by positivity, $B_N<2^{N+3}$, and $\tau_N<2^{N+5}$ by induction. The two preceding sections imply
$$
 2^{2U}<\sigma-2\le\sigma<2^{4U-2}.
$$
Thus the binary length of either score lies strictly between $2U$ and $4U$. Its own binary length is exactly $e+4605$. A transition can add at most one 1, so the lower inequality holds also for the runtime. All decimal constants in the proof are terminating rationals.
