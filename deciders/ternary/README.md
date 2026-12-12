# Two six-state machines and a common arithmetic obstruction

The [proof and mathematical description](obstruction.md) covers mxdys 515-file lines 446 and 468. Both halting questions reduce to a two-coordinate arithmetic map. A **negative result about proof methods** rules out all nonempty semilinear safe inductive sets for the map, for every start. Neither blank orbit has been classified.

## Reproduction

From this directory, use a POSIX shell, Python 3.10 or newer and the Lean 4.19.0 release, with no third-party Python or Lean packages. If necessary set `LEAN` to the absolute executable path.

```sh
./check.sh
python3 verify.py --steps 1000000
python3 rays.py
```

The first command regenerates symbolic certificates in a fresh temporary directory, compares them against the supplied files byte for byte, compiles all nine Lean modules there, prints the main theorem axiom dependencies, and runs independent short checks. See [local output](checked.txt) and [extended finite runs](million.txt). The extended run checks the pre-update pair at each index $0$ through $999999$ and fingerprints the branch words. It demonstrates no forbidden hit in that prefix. This is finite evidence only.

## Formal claims

- `Machine.lean` contains the tables and transition semantics. Entry and sweep equalities in `Sweeps.lean` come from a symbolic search in `generate.py`. The Lean kernel checks each finite primitive and the inductions over arbitrary block lengths. The search code is outside the proof's trusted base.
- `Pair.lean` proves the halting equivalence for paired simulations with positive progress and handles sentinel arithmetic states. `Line446.lean` and `Line468.lean` establish halting equivalences from both blank tapes and for arbitrary indicated checkpoints. The local raw execution counts are detailed in the paper.
- `Vertical.lean` proves the return-residue lemma and the existence of arbitrarily late halters on every positive vertical progression. `Quadrant.lean` excludes two independent periods from a grid of safe points. `Narrow.lean` and `Invariant.lean` lift this to the theorem `Ternary.no_local_certificate`. The formal class permits finite unions of translated additive monoids without finite generation. This contains all standard semilinear sets.
- The cone-density, bounded-gap and context-free consequences are separately proved in the text.

## Adversarial checks and continuation

`verify.py` independently interprets the RLE strings using a sparse tape and checks 944 finite instances, including zero parameters, against symbolic costs. It also tests 25,600 checkpoint updates and 1,000 concrete halting points on rays in random cones and residues. The seeds have different arithmetic traces despite sharing the update function. In an early derivation the close branch $m=n+1$ appeared to need its own new rule. Splitting it into $A$ then $B$ gives the correct two-step update, tested even when the next checkpoint is terminal. Treating the boundary $n=m+1$ as an ordinary continuing branch in the original system would be incorrect.

The outstanding arithmetic obligation is to decide whether either particular orbit ever meets $n=m$ or $n=m+1$. `rays.py` is an explicit counterexample generator against proposed cone-and-residue safety certificates. A future attempt must use a stronger language or an argument avoiding such a certificate. One possibility is a nonperiodic coding of successive branches with a proof that a prescribed finite terminal word never matches the exact affine starting pair. No such coding has been proved here.
