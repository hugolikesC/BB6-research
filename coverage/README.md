# Which tables still need a bound?

For any halting table capable of beating either certified lower bound, there is an equally good or better representative in a finite, reproducible candidate set. The filter below gives **1,075,243,006,656** representatives at depth 12. This is an intermediate coverage result. Many of these machines have already been handled elsewhere. No equivalence to a public holdout file is assumed here.

## Enumeration theorem

Use n ordinary states, two symbols, A fixed initially. Each entry offers 4n nonhalting actions and either one runtime stop or four literal stops. Only the action that actually stops the run affects its final score. Taking its write to be 1 can only increase the score. The final direction is immaterial to both objectives. For 6 states the two raw totals are therefore $25^{12}=59,604,644,775,390,625$ and $28^{12}=232,218,265,089,212,416$.

Start with no defined entries, one seen state, a blank tape and the initial head. Follow the deterministic transitions. On the first query of an entry, branch once for halt and once per nonhalting choice, restricting the first move to the right, and restricting targets to already seen states or the next new label. Keep the zero-write branches. Factor 2 for the first nonhalting move accounts for reflection since the tape is initially symmetric, and no such action is its own reflection. If there have been $k$ seen labels, factor $n-k$ for each new state, since all unused labels are interchangeable. A halt on the first query needs no reflection factor. Already assigned entries do not branch. Let $w$ be the product of these factors.

Every full table has a unique such history after fixing orientation and assigning labels in order of first entry. The weights count the disjoint original histories recovered by choosing that orientation and the original labels as they first occur. In particular neither unused states nor arbitrary unused table entries are divided out. A leaf with $u$ queried entries contributes $w(4n+1)^{2n-u}$ collapsed and $w(4n+4)^{2n-u}$ literal tables, the latter multiplied by 4 on a halt leaf. These formulas also apply before the time limit.

### Early stops

1. If all entries are assigned nonhalting actions, the entire machine cannot halt.
2. If the state and both infinite head-relative tape halves recur, translation invariance repeats the intervening positive-length path. This includes exact repetition. In the implementation the halves each include the scanned bit. The 64-bit window starts at 32 and the allowed limit is at most 31, so all visited cells fit and exterior bits really are zero.
3. If two heads with the same state are at $a<b$, all heads between those times are at least $a$, and the rays starting at $a$ and $b$ pointing right are respectively blank at the two endpoints, repeat that segment translated by $b-a$. Each read and write is confined to a translated copy of the initial blank ray. Its endpoint restores the same blank-ray condition. Induction gives arbitrarily many repetitions, all nonhalting. Reflect for leftward progress.

A halt is recorded on entering Z, including that transition. All other exits at the limit remain undecided. These proofs are uniform over arbitrary completions of unassigned actions.

## Measured partition at depth 12

| Exit | Canonical leaves | Collapsed tables | Literal tables |
|---|---:|---:|---:|
| Halt | 340,811,710 | 8,277,402,161,592,525 | 94,936,777,109,925,888 |
| Cycle or translate | 661,360,417 | 18,705,734,838,406,250 | 52,135,257,129,503,744 |
| Fresh ray | 673,786,970 | 28,039,943,550,078,750 | 76,699,046,809,104,384 |
| Fully nonhalting table | 2,000,125,440 | 480,030,105,600 | 480,030,105,600 |
| Frontier | 4,502,689,436 | 4,581,084,195,207,500 | 8,446,704,010,572,800 |

Each leaf represents many possible completions. In the frontier, 3,713,669,972,398,080 collapsed completions have no stop. These are also nonhalting.

## Reducing the remaining maximum search

A halting execution visits exactly one stop entry. Change that entry to 1RZ and replace any other stops by arbitrary ordinary actions. Every prior transition is unchanged, the runtime is preserved and the score is weakly increased. It therefore suffices to keep **exactly one** stop. If fewer than six states are reachable from A in the directed graph of all ordinary actions of the modified table, embed the accessible submachine in five states. The [verified five-state maximum](https://github.com/ccz181078/Coq-BB5) bounds the time by 47,176,870, which also bounds the score since a step can create at most one 1. This is an external theorem in this last reduction. The partition above is independent of it.

We can count the completions with a reachable six-state graph without expanding them. At a given frontier leaf, $k$ labels are already seen and all are reachable. The $u$ assigned actions point among these $k$. For a total alphabet of $n$ state labels containing them, let $P_n(z)$ count completions with every label reachable from A, each stop contributing $z$. Suppress the parameters $k,u$. Then
$$
P_n(z)=(4n+z)^{2n-u}-
\sum_{j=k}^{n-1}\binom{n-k}{j-k}P_j(z)(4n+z)^{2(n-j)} .
$$
Indeed any smaller reachable set is unique. Choose its additional labels, complete all actions originating in it so as to reach precisely it, and fill every outside action freely. This partitions all failures. The coefficient of $z$ gives exactly one stop.

For each $u<12$ recover the number of canonical leaves with exactly $k$ seen states by subtracting frontier leaf counts at $k-1$ states from those at $k$. The auxiliary depth-12 runs disable early termination for a fully assigned table. This makes the traces independent of ambient alphabet size until a new label would be requested. The six-state run stops early at $u=12$ only, which cannot remove a single-stop completion from this count. The check independently reconstructs both original weights from these differences at every size, using $2(n-1)!/(n-k)!$ embeddings per leaf.

Summing the weighted coefficients gives **258,058,321,597,440** oriented, labelled frontier tables of the specified kind. The state-permutation and reflection group acts freely on these accessible tables if all stop directions are canonically identified. Reflection changes A0, an ordinary action for these leaves. A relabelling fixing A and the table fixes each target of an already fixed state, hence all states by accessibility. The frontier condition is invariant under this group. Division by $2\cdot5!=240$ gives the stated **1,075,243,006,656**. A canonical finite definition of the representatives takes the lexicographically first element of each orbit, resetting the stop to 1RZ after every reflection. This count is neither a count of mathematical holdouts nor proof of an upper bound on their times.

## Reproduction

From the project root run

```sh
./build-cxx coverage/tree.cpp -o .tools/tree
for n in 1 2 3 4 5 6
do
  case "$n" in
    1) t=1 ;;
    2) t=6 ;;
    3) t=21 ;;
    4) t=31 ;;
    5) t=14 ;;
    6) t=12 ;;
  esac
  .tools/tree "$n" "$t" > ".tools/tree-$n.csv"
  diff -u "coverage/tree-$n.csv" ".tools/tree-$n.csv"
done
for n in 1 2 3 4 5
do
  .tools/tree "$n" 12 --complete > ".tools/all-$n.csv"
  diff -u "coverage/aux/all-$n.csv" ".tools/all-$n.csv"
done
python3 coverage/audit.py > .tools/audit.json
diff -u coverage/audit.json .tools/audit.json
```

The [independent checker](audit.py) directly enumerates every full literal table at one and two states without symmetry, using sets of occupied integer coordinates. At larger sizes it checks arithmetic consistency, the two independent weights, the auxiliary differences and graph counts. The six-state trace traversal itself still depends on the [C++ implementation](tree.cpp). Tables and counts are in the CSV files and [audit.json](audit.json). Do not enable --emit for a routine full run, as it would write billions of lines.
