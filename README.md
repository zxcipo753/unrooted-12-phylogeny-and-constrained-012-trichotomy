# Linear-Time Unrooted Binary (1,2)-Phylogeny and a Trichotomy for Constrained Persistent Phylogeny

Qian Peng and Peiwei Wu (2026). [Zenodo preprint, version 2.0.0](https://doi.org/10.5281/zenodo.25128855).

[Manuscript (PDF)](https://github.com/zxcipo753/unrooted-12-phylogeny-and-constrained-012-trichotomy/blob/v2.0.0/main.pdf) · [LaTeX source](https://github.com/zxcipo753/unrooted-12-phylogeny-and-constrained-012-trichotomy/blob/v2.0.0/main.tex)

## Results and reading guide

Each character has at most one region of ones and at most two regions of zeros in an unrooted tree. In the rooted model a character may be gained once and lost once. A pre-gain pin forbids acquisition along the path to the specified zero. A post-loss pin requires both events on that path.

Theorems 1 and 2 give recognition and construction in optimal deterministic worst-case time $\Theta(nm)$ on dense matrices with one word per cell, without extra prescriptions. The two one-sided algorithms use the order of an unpinned unrooted tree with one extra all-zero observation. The desired solution need not refine that tree. Theorem 2 also covers $q$ streamed clade prescriptions in $O(nm+nq)$ time and $O(nm)$ words for $n,m\ge1$. Display is tested before contracting event-free edges.

| Location | Argument |
| --- | --- |
| Sections 2 and 3, Appendix A | Split closure, retained intersections, charges, probe bound and the separate sparse zero-triple algorithm |
| Section 4 | One-sided extension, candidate clades, the two-interval order and the update of post-loss component counts |
| Section 5 | Hardness for one pin per column and at most one per row, and separately for exactly one pin of each type in every column |
| Section 6 and Table 1 | Exact factors, the subset recurrence, the empty-support case, spanning gains and the private-row lemma |
| Appendix B | Minimal infeasible dimensions, counts on labeled rows and infinite obstruction families |
| Appendix C | Loss and gain orders, parent maps for inclusion forests, and the one-row slices |
| Appendix D | Recursion weights by columns, sharing across changing complements and incidence bounds |
| Appendix E | Scope of the checks and selected counts |

For mixed pins put $N=n+m+2$. For $X=P,F$, write $k_X$ and $p_X$ for the numbers of columns and cells bearing pins of type $X$. The parameters in each row below are taken individually.

| Parameter | Constructive bound |
| --- | --- |
| Rows $n$ | $O(3^n N^3)$ time |
| Columns $m$ | $O(2^m N^{12})$ time and $O(N^5)$ words |
| Maximum support size $s$ | $O(3^{s+1}N^{11})$ time |
| $k$ chosen from $k_P,k_F,p_P,p_F$ | $2^{O(k\log(k+2))}N^{O(1)}$ time |
| No $K_{b,b}$ in the support incidence graph | $O(99^b N^{15})$ time and space |
| Treewidth $w$ of the support or nonfree incidence graph | $2^{O(w)}N^{O(1)}$ time |

Under ETH the exponential orders in $n,m,s,w$ are necessary. The lower bounds do not specify optimal bases. The case of two rows bearing pins of a given type remains unresolved in this paper.

## Reproduction

The manuscript is a self-contained LaTeX file with an inline bibliography. When the manuscript is present, run `tectonic main.tex` in its directory. The separate verification archive contains the same scripts and result files as the full package. Neither runner reads the PDF or requires network access. The two outputs can be reproduced independently from the directory containing `scripts`.

```sh
python3 -W error -I -B scripts/verify_all.py > base-local.json
python3 -W error -I -B scripts/verify_supplement.py > supplement-local.json
cmp results/base.json base-local.json
cmp results/supplement.json supplement-local.json
```

Run the same commands with `-O` after `python3` to compare optimized execution. On macOS with CPython 3.12.14 the files from both modes were byte-identical. Source digests include line endings. The code uses the Python standard library. The mixed solver reads `resource.getrusage` and checks a peak below 150 MiB in its own process. Use macOS or Linux for this check. Memory readings are environment-dependent. The detailed recount in `audit_index.py` is deliberately more expensive than recognition.

Use `shasum -a 256 -c SHA256SUMS.txt` to check the files as distributed, before recompiling the manuscript. PDF metadata can differ on a later build.

## Four base suites

[The base runner](scripts/verify_all.py) audits its source and the four modules and runs each in an isolated interpreter. It requires successful termination, empty standard error and a JSON success record. [Base results](results/base.json) contain the full counts, source hashes and hashes of the module outputs. Decision pairs are in `[NO, YES]` order.

- [Core](scripts/verify_core.py) compares 104,768 unrooted decisions and extensions, 12,774 instances per one-sided language, 2,614,946 fixed-tree post-loss tests and 3,000 mixed searches. It checks closure, compression, cycle repairs and the reductions. For the constructive cycle row of Table 2, two decisions and four deletion checks per index for lengths 4 through 10 give 210 tests.
- [Unrooted](scripts/verify_unrooted_linear.py) compares 1,219,494 dense instances with a topology index and 1,049,600 families of zero triples with matching tests on five and six rows. It replays positive witnesses and checks operation charges for the implemented routines.
- [One-sided and obstructions](scripts/verify_onesided_and_obstructions.py) provides shared closure, scheduling and validation routines. Its three comparison solvers use the same 22,850 inputs per pin direction. The functions `near` and `compact` are comparison algorithms. The two-interval implementation of Section 4 is in the second runner.
- [Mixed](scripts/verify_mixed_atlas.py) compares four solvers on the same 107,660 inputs. Among the tests is one representative per reachable intersection of topology masks through five rows. Multiple syntactic descriptions can have the same mask. The runner also tests ordered projections, one-row restrictions, updated queries and both one-pin constructions.

## Supplementary tests

[The supplementary runner](scripts/verify_supplement.py) runs each of the following programs in its own process and records the program digest and output in [supplementary results](results/supplement.json). A single script can also be run directly with the same Python flags.

| Program | What is checked |
| --- | --- |
| [Clade extensions](scripts/check_extensions.py) | 243,766 individual prescriptions on feasible branches, four through six rows. Each output line lists the row count, mode, number of branches and `[NO, YES]`. These tests reuse the mixed topology index. |
| [Bipartition oracle](scripts/adversarial.py) | Recursively enumerates binary hierarchies by root bipartitions. It tries loss supersets and pairs of zero sides on those hierarchies. It checks 5,930 instances in each of three categories and 143,533 clade queries on sampled branches, testing at most 20 branches per sampled order instance. |
| [Two-interval algorithm](scripts/linear_directed.py) | Constructs the outgroup order, projects endpoints, traverses a labeled graph and maintains component indicators. It replaces the one-sided solver callback only in its own process, using the same 45,700 base inputs and replaying accepted witnesses. |
| [Additional one-sided tests](scripts/test_linear.py) | 9,000 comparisons with the bipartition oracle, 540 planted inputs, 24 structured cases through 257 rows and 2,300 first-index comparisons. |
| [Forest coverage](scripts/check_forests.py) | Enumerates 1,441 labeled forests in total for one through five marks and checks 130,935 laminar tuples on four rows, including equal sets. |
| [Forest solver](scripts/forest_solver.py) | Enumerates parent maps, uses the mixed fixed-point and projection routines and replays solutions. The 3,000 comparisons cover at most two exceptional post-loss columns or three exceptional pre-gain columns. |
| [Private rows and weights](scripts/check_caps.py) | Enumerates 7,767 antichains on two through five rows, including empty families, and samples 6,300 further families. Checks private rows, deletion, the covering-pair exception, the sharp example and 137,947 arity inequalities. |
| [Pin-index audit](scripts/audit_index.py) | Repeats the additional one-sided input families and checks 7,006 snapshots by direct counting. The 286,703,891 target checks are internal operations on these repeated inputs. |

The tests overlap. An oracle comparison can reuse a witness validator or a closure routine. The programs provide finite checks, including negative controls and reconstruction. The proofs of correctness and complexity are mathematical arguments in the manuscript.
