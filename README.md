# Unrooted Binary (1,2)-Phylogeny in Polynomial Time and the Complexity Trichotomy of Constrained Persistent Phylogeny

Qian Peng (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and Peiwei Wu

December 12, 2026

[Manuscript source](main.tex) | [Repository](https://github.com/zxcipo753/unrooted-12-phylogeny-and-constrained-012-trichotomy) | [Citation metadata](CITATION.cff)

## Results

Given a binary matrix with $n$ rows and $m$ columns, we ask whether all columns can be realized on one tree. Each unrooted character may have at most one connected region of ones and at most two connected regions of zeros. In a directed history, an observed zero may precede the unique gain or follow the unique loss. A pin specifies which of these histories is required at a particular cell.

| Model | Decision | Construction or hardness restriction |
| --- | --- | --- |
| Unrooted binary $(1,2)$ | In P | $O(n^4m)$ time, at most $2m$ edges, explicit vertex labels and row placements |
| Directed, pre-gain pins only | In P | $O(n^3m^3)$ time, at most $2m$ single-event edges |
| Directed, post-loss pins only | In P | $O(n^3m^3)$ time, at most $2m$ single-event edges |
| Directed, both pin types available | NP-complete | Even with nonempty supports and at most one pre-gain and two post-loss pins per column |

Free zeros are allowed in all directed cases. The deterministic algorithms use $O(n^2+nm)$ words for $n,m\geq 1$. Directed output records the root, parent indices, events and row placements. A single vertex suffices when either dimension is zero.

The unrooted problem allows arbitrary ancestral vectors and internal or coincident row placements. There is no specified outgroup. The directed problem fixes the all-zero root and allows at most one gain and one subsequent loss per character in the entire tree. Forbidding persistence at selected zeros gives exactly the pre-gain case, the constrained persistent perfect phylogeny problem of [Bonizzoni et al.](https://doi.org/10.1186/1471-2164-15-S6-S10).

## Reading the proofs

- Sections 2 through 4 give the split criterion, prove when prescribed splits extend a feasible matrix, and derive the bound on pair trials. The projection at each node includes the outside branch.
- Section 5 separates the rooted and unrooted conventions on four rows and characterizes matrices with three zeros per column by a matching that hits every zero triple.
- Section 6 proves a common extension lemma for the two one-sided cases. A lowest common ancestor preserves pre-gain pins, while a branch graft preserves post-loss pins. A four-row obstruction and a reduction from 3-SAT explain the mixed case.
- Section 7 describes the independent finite checks. The general theorems have analytic proofs.

The companion preprint [A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure](https://doi.org/10.5281/zenodo.25116759) develops the rooted, unpinned closure method.

## Reproduction

Build the manuscript with `tectonic main.tex`. The bibliography is included in the source.

The standalone verifier `verify_unrooted_and_constrained_phylogeny.py` uses only the Python standard library. Run both modes from the directory containing the program.

```sh
python3 -W error -I -B verify_unrooted_and_constrained_phylogeny.py
python3 -O -W error -I -B verify_unrooted_and_constrained_phylogeny.py
```

Both modes reported `"status": "PASS"` on Python 3.8.10, 3.9.6 and 3.12.14. All six runs produced byte-identical standard output. Its SHA-256, including the final newline, is `3cdce1f18005298b56d76b6675dfaa7251acaf9936fd1ca914dff884a4bbe20a`.

All 33 negative controls were rejected. The AST counts were `0/0/0/0` for calls named `eval`, `exec`, `compile` or `__import__` combined, `pass` statements, assertions and exception handlers, in that order. The JSON count pairs use the order `[NO, YES]`.

| Comparison | Cases | Yes | No |
| --- | ---: | ---: | ---: |
| Unrooted decisions and extensions against binary topologies | 104,768 | 27,052 | 77,716 |
| Five-row reduced families with up to two prescriptions, included above | 57,344 | 3,036 | 54,308 |
| All six-row triple families against matchings | 1,048,576 | 52,276 | 996,300 |
| Pre-gain pins against directed topologies | 12,774 | 8,719 | 4,055 |
| Post-loss pins against directed topologies | 12,774 | 7,413 | 5,361 |
| Mixed event-set search against directed topologies | 3,000 | 1,921 | 1,079 |
| Reduced formulas against exhaustive event-set search | 170 | 166 | 4 |
| Single-variable clause with fixed orientation and path positions | 128 | 38 | 90 |

The forcing test covered 335,922 disjoint-piece and oriented-split combinations on one to seven rows, including 131,616 four-crossings. It found no discrepancy. All 1,216 trees constructed from assignments and chosen true positions passed event and cell replay and assignment decoding.

These suites overlap. The unrooted algorithm comparison replays every accepted tree. The six-row triple comparison independently indexes topologies and matchings. It does not run the constructive algorithm on all 1,048,576 families.
