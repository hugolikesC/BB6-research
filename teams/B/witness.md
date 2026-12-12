# A finite local error for any synchronized-digit invariant

The [automatic obstruction](automatic-bases.md) has a quantitative corollary. Let a complete deterministic digit automaton with $n$ states accept a nonempty set $C$ of positive counter pairs in base $g\ge2$. On some input of **fewer than $36(n+1)^2$ paired digits**, at least one of these checks fails:

* the accepted point avoids both stopping diagonals,
* its strict successor, when defined, is also accepted.

The same bound holds counting the digits of the output too, with leading zeroes to equalize lengths. It is an upper bound on a local failure of an invariant. It does not bound the halting time of an orbit or say the failing point is a prescribed start.

[The witness finder](digit_witness.py) constructs a shortest error in this common padded length. It searches the finite state graphs directly. Even without the general obstruction, an error it returns is an independently verifiable failure of the proposed set. The tool also recognizes an empty set on positive pairs.

## Why a short error suffices

Add one temporary start state to ignore simultaneous leading zero digits. The original automaton starts at the first digit pair different from $(0,0)$. Write $N=n+1$.

A diagonal witness uses the input automaton state, the difference of the two current prefixes (second minus first), and a bit recording whether the first prefix has become positive. A completion to difference 0 or 1 requires that every such prefix difference be 0 or 1. Indeed the two unread suffixes of length $k$ can change the difference $g^k D$ by at most $g^k-1$. This uses at most $4N$ states.

For an escape, work with two copies of the automaton, one on the input and the other on a guessed output. In the order appropriate for the branch, the input has smaller coordinate $u$ and larger coordinate $v$, while the output consists of $w=v-u$ and $t=3u+\epsilon$. Here $\epsilon=0$ on $A$ and 1 on $B$. In either case $u\ge1$ is required, and $w$ must be at least $1+\epsilon$.

Denote the current prefixes by $U,V,W,T$. At any position on a valid encoding,
$$
        r=V-U-W\in\{0,1\},\qquad s=T-3U\in\{0,1,2\}.
$$
The first range is the borrow from subtracting the remaining lower suffixes. For the second, with $k$ unread digits the carry equals $\lfloor(3(u\bmod g^k)+\epsilon)/g^k\rfloor$, in the indicated range. At the end require $r=0,\ s=\epsilon$. Each next pair of carries and the two next input digits determine both next output digits by the defining equations. Ignore digits outside $0,\dots,g-1$. These tests are necessary and sufficient by induction on the prefixes.

Track whether $U>0$ and the saturated value $\min(W,1+\epsilon)$. Require the input state accepting and the output state rejecting. The state counts are at most $24N^2$ on $A$ and $36N^2$ on $B$. A shortest path to an accepting vertex has no repeated vertex, proving the claimed length bound as soon as an error exists. Such an error must exist for every nonempty candidate by the automatic obstruction.

## Example

The input JSON uses the column order $gi+j$ for the most significant remaining digit pair $(i,j)$, first coordinate then second. All state numbers are zero-based. A binary automaton accepting exactly the positive pairs with unequal parities is

```json
{
  "base": 2,
  "initial": 0,
  "accept": [1],
  "transition": [[0,1,1,0],[0,1,1,0]]
}
```

Run `python3 digit_witness.py candidate.json` on such a file. The example accepts $(1,2)$ on the adjacent stopping diagonal. For a direct test with no input file use `python3 digit_witness.py --selftest`. It compares each branch search with independent short-input enumeration on 400 deterministic tables in four bases. It also constructs a finite language from the first 18 points of each assigned trajectory and checks that the returned failure is exactly the missing next update.
