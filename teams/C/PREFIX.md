# Converting large grouped counts to raw transition lower bounds

The full timing of any finite prefix is a finite sum of the costs in [RESULT.md](RESULT.md). Accumulating that sum would increase the cost of the long searches. The following conservative integer bound requires only a nonhalting checkpoint after n grouped returns and its size S. All conclusions about a recorded prefix depend on the correctness of that prefix. The bounds here are neither estimates of a halt time nor claims about the maximum over halting machines.

On 447 use size a+b, initial size 1 and maximum gain d=4 per return. On 32 use m+b+2k, initial size 2 and maximum gain d=5. All sizes throughout the prefix are at most U=initial size+dn. For the final L=min(n,floor(S/(3d))) returns, each input size s is at least V=S−dL. This uses only the upper bound on the one-step gain, so drops cause no trouble. Require V≥100. Let w be the bit length of U, so 2^w>U.

## 447

Call a pair central when both a and b are at least 3s/10. At a central pair each return costs at least min(a,b)^2/2. For b≥a this follows from Q((a−1)/2)≥a²/2. For 0<b<a use b≤2t+2 and the term 2t²+12t+5≥(2t+2)²/2 in the low cost.

When a<3s/10 the right branch doubles a or better. The new a is at most 0.6s+5≤0.7s', so it cannot jump directly to the other outer region. When b<3s/10 the low branch has a'≤2b+5≤0.7s', including b=0. Thus every w+2 consecutive inputs in the suffix contain a central pair. Otherwise, after at most one initial step there would be at least w consecutive doublings from a≥1, impossible since every count is at most U. The raw prefix includes at least

    floor(L/(w+2)) · floor(floor(3V/10)^2/2)

transitions.

## 32

Call a triple central when m≥3s/8 and b≥s/8. Its grouped sweep has t≥floor(s/8) and costs at least 6t².

When b<s/8 the exhausted-right rule holds because m=s−b−2k>3b. Then b'=4b+2k+2≥4b+2 and m'=m−3b+1>s/2−1≥3s'/8. Thus the next state cannot enter the opposite outer region. After one step b is positive.

When m<3s/8 the right count is large enough for the ordinary L case unless m is exceptional. The output m' is at most 4m/3+6, and b'≥s'/8 since s≥100, s'≥s−2 and k'≤1. The short exceptions have the same upper bound on m'. If m≥3 then the next k is 1 and m'≥6. With k=1 and m≥3 one has m'≥4m/3, by all three residues. For m≤2, the longest initial detour in this outer region is

    (m,k) = (1,0) → (0,0) → (2,1) → (0,1) → (4,1).

The case (2,0) with large b is the gate. Thus unless there is a central input within four steps, there is thereafter growth by at least 4/3 while in this region. Three such steps more than double a positive m.

Hence every 3w+8 consecutive inputs of the suffix contain a central triple. The raw prefix therefore includes at least

    floor(L/(3w+8)) · 6 floor(V/8)^2

transitions. Run `python3 -B prefix_bound.py` for the integer values at the most recent complete checkpoints. A GATE row would still describe n completed returns before the terminal segment.
