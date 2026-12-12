# What is actually in the public snapshot?

The [holdouts index](https://wiki.bbchallenge.org/wiki/Holdouts_lists) links a [515-entry file](https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt) attributed to mxdys on 29 November 2026. All line numbers here are one-based in [that file](../sources/515.txt). Its SHA-256 is 7f61ecb4e75fc8f5a9daf2047dbf10c3c5cf1b9226fecf5cec9d4f4659728dca. It is a research list of representatives. Its provenance does not suffice for a proof covering all six-state machines.

[ledger.csv](ledger.csv) gives the literal table, number of undefined entries, observed family from the [shared tracker](https://docs.google.com/spreadsheets/d/1mMp8bAcTFT91j7azn72liX8NSTwc2E_ozKnOGTfRCfw/edit?gid=1330361301), extracted numeric mentions, candidate model, exact-ID proof references, remaining task and direct trace for each line. The external-claim column refers to the frozen inputs, independent of our later results. A source match alone can be a lemma, a reduction, an equivalence, a theorem in a different context or a mention. Numeric mentions are unverified and need not all be simulation times.

## External evidence

* [DeepMind](https://github.com/google-deepmind/cryptids/tree/9d864aa4dff943bd9f1265c2a1aae7835745a6d8/BusyBeaver/BB6) has 463 reduction matches on snapshot rows, and four matches in its verdict folders. In the inspected tree 693 relevant root filenames correspond to 692 distinct normalized table strings, because 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA has two reductions.
* [BusyCoq](https://github.com/ccz181078/busycoq/tree/b1156eacb98f0459a08bc48fb7f4505cd5a46afb) contains 188 exact matches in verification sources. The [pull request list](https://github.com/ccz181078/busycoq/pulls?q=is%3Apr) through number 155 contains 60 row matches by title or body. A match is tagged with an outcome only for hand-identified verdict requests naming the table in the title or both tables for request 60. State, link and head commit are recorded. The searches do not decide logical equivalence of different tables or verify the external builds.
* The union gives ten direct external halting claims and 24 nonhalting claims. Of 481 without an external verdict in this index, four now have local results and **477** have neither type. This is a count of the evidence indexed here. It can differ from the number of open machines today. Lines 354 and 478 have two unspecified entries. Reaching one would require treating every allowed continuation in a universal proof.

The refreshed count includes four proposed nonhalting proofs from FireflySentinel. The one-based snapshot rows are [474](https://github.com/ccz181078/busycoq/pull/152), [107](https://github.com/ccz181078/busycoq/pull/153), [380](https://github.com/ccz181078/busycoq/pull/154) and [387](https://github.com/ccz181078/busycoq/pull/155). These four open pull requests are counted once each as external claims. They concern different machines from 125, 135, 295 and 400.

The evidence file records pinned commit IDs, file checksums, exact source paths and per-machine matches. Running [index.py](index.py) uses the saved [evidence](../sources/evidence.json) and [raw sample file](tested.tsv). To reconstruct the initial searches, place the verification directory of the linked BusyCoq commit under .tools/busy/verify and pass --extract with the archived input metadata present.

## Interpreter and checks

[run.cpp](run.cpp) stores every visited cell in two expandable byte vectors. The left vector starts at position −1. The right vector starts at 0. The update reads, adjusts the population by new minus old, writes, moves, increments time and extends with one zero if needed. No shortcut is used. The sample in the last column gives the full visited tape up to 192 cells and three windows after that. The state, head, boundaries, population and time are exact even when the sample is abbreviated. The bit at index twice the state index plus the symbol in the visited mask records use of that transition. All stops are counted. An unspecified action is taken as 1RZ for these traces.

From the project root, with a C++17 compiler and Python 3.9 or later, run

~~~sh
mkdir -p .tools
./build-cxx frontier/run.cpp -o .tools/run
python3 frontier/check.py
.tools/run 10000000 <sources/515.txt >.tools/tested.tsv
diff -u frontier/tested.tsv .tools/tested.tsv
python3 frontier/index.py
~~~

The [test log](small.log) includes the five known maximum times, the separate three-state maximum-score example, all choices of a one-step stop, and physical checkpoints of line 295. For the latter checks the sampled cells and the score agree. The complete tape was compared separately in [direct.cpp](../review/twin295/direct.cpp). For all 515 entries, the direct run ended at 10,000,000 steps still live. This establishes a finite prefix only. Neither a priori proof of completeness nor a nonhalting inference enters these tests.
