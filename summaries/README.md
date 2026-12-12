# Six-state Busy Beaver findings

**19 summaries of 4,000 characters each.** The count includes each title, spaces and internal line breaks. Every individual UTF-8 text file has exactly 4,000 Unicode code points and 4,000 UTF-16 code units. Each file ends on its final punctuation. The combined file inserts two line breaks between entries.

[All summaries in one text file](all.txt) · [Download individual files in a ZIP](BB6-summaries.zip) · [Standalone reader source](reader.html) · [Research report](../REPORT.md)

The evidence ranges from formal blank-tape verdicts to finite searches and working mathematical arguments. Exact BB(6) and the maximum score remain unresolved. These summaries describe local results relative to the November list. They make no claim of publication priority.

| No. | Topic | Type |
|---:|---|---|
| 01 | [The first halt for line 295](01-line-295.txt) | Halting proof |
| 02 | [A second start on line 125](02-line-125.txt) | Halting proof |
| 03 | [Line 400 runs forever](03-line-400.txt) | Nonhalting proof |
| 04 | [A halting proof for line 135](04-line-135.txt) | Computer-assisted proof |
| 05 | [Canceling whole tape sweeps](05-sweep-accelerator.txt) | Acceleration |
| 06 | [The record holder’s exact clock](06-champion.txt) | Record analysis |
| 07 | [Antihydra and the parity balance](07-antihydra.txt) | Arithmetic |
| 08 | [Counting the final ones](08-score-sizes.txt) | Score analysis |
| 09 | [Searching near the record holder](09-champion-search.txt) | Enumeration |
| 10 | [Two-counter machines](10-two-counters.txt) | Obstruction |
| 11 | [Trillion-return searches](11-late-halters.txt) | Finite searches |
| 12 | [Accounting for the machine space](12-covering-the-search.txt) | Coverage |
| 13 | [The hidden binary countdown](13-binary-countdown.txt) | Acceleration |
| 14 | [Reusing tape calculations](14-reusing-tape.txt) | Acceleration |
| 15 | [Repeated sweeps on 88 machines](15-repeated-sweeps.txt) | Acceleration |
| 16 | [Three bits of two exact clocks](16-three-bits.txt) | Integer calculation |
| 17 | [Antihydra’s parity patterns](17-parity-patterns.txt) | Mathematical proof |
| 18 | [Checking 112 full tapes](18-paths-and-carries.txt) | Acceleration |
| 19 | [Matching digits in the time per marked cell](19-time-per-mark.txt) | Time and score |

Run `python3 summaries/build.py` from the repository root to check the lengths and reproduce the reader and bundles. The reader works offline. Open the saved HTML file in a browser to select or copy one entry at a time.
