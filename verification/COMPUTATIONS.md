# Reproducing the finite arguments

All paths in commands start in the release root. The [driver](../verify.py) creates a temporary directory, compiles from source, compares the results and removes the working files after a normal exit. The computations use exact integer, finite group, bit mask or symbolic cyclotomic arithmetic. Reported run times and memory are measurements only. The driver needs Python 3.10 or later with `lzma` and the standard library. The positive checks also use Node.js. The negative checks use GNU C++17 with libstdc++ and OpenMP. The programs use GNU built-ins, bitset scans and, for some smaller checks, `bits/stdc++.h`.

Do not use C++ `-DNDEBUG`, Python `-O` or a configuration that disables assertions. The driver supplies `-IB` for Python subprocesses and compiles with `-std=c++17 -O3` plus OpenMP and test flags where appropriate. `CXX` may name a GNU compiler executable. The reference environment used Linux x86-64, GCC 13.3.0, Python 3.12.3 and Node.js 18.19.1. No Python or Node modules need to be installed. No network connection is needed for these computations.

| Command using `python3 -IB verify.py` | What runs |
|---|---|
| `quick` | Exact examples, both positive verifiers, positive certificate regeneration, negative controls on the certificate, consistency of archived deletion hints, residual list and profile checks |
| `pairs` | All positive checks including the expansion of all finite classical inputs |
| `small` | Primary enumeration at orders 2 through 8 and the restricted tests at 9 through 11 |
| `small --cross` | Also the alternative small-order enumerations, catalog comparison and independent regular-action tests |
| `nine --threads 3` | Primary order-nine search from scratch and profile verification |
| `nine --cross --threads 3` | Also the alternative enumerations, controls, full regeneration and verification of deletion hints |
| `replay9 --threads 3` | Generate the catalog and check the archived proposed deletions by the separate column search, without repeating the primary reduction |
| `full --cross --threads 3` | Expanded positive verification, both sets of small-order checks and both order-nine paths, including regeneration of the hints |

A successful run ends with `PASS` and the mode. Inspect both standard output and exit status. These commands do not build Lean. A successful quick run checks the supplied residual cases and does **not** establish completeness of the order-nine reduction. The counts below are regression checks. Their mathematical significance follows from the arguments in the paper.

## Positive certificate

The two verifiers [check_certificate.js](../code/pairs/check_certificate.js) and [check_alt.py](../code/pairs/check_alt.py) use the same JSON proof. The latter implements separate parsing, rule evaluation, dependency and interval checks, and reconstructs classical witnesses. [INPUTS.md](INPUTS.md) gives the finite constructions, provenance and infinite induction. [build_certificate.py](../code/pairs/build_certificate.py) finds the certificate. Its accuracy as a search procedure is unnecessary for accepting a valid checked derivation.

Each proof record has form `[m,d,rule,...]` with ordinary size $m$ and hole size $d$. A zero hole denotes a complete array. Inspect the derivations for two finite targets and the latest progression start with

```sh
node code/pairs/check_certificate.js 1318 1382 4214
```

| Rule | Arguments after rule | Conclusion and earlier records required |
|---|---|---|
| `unit` | none | $(1,0)$ as filler |
| `layer` | $u,v,k,s$ | $(uvk,usk)$ subject to the classical inputs and the singleton restriction |
| `switch` | $a,b$ | $(ab,0)$ with one classical companion on the first factor and two on the second |
| `delete` | none | $(m,1)$ from $(m+1,0)$ |
| `scale` | $a,h,k$ | $(ak,hk)$ from $(a,h)$ and two classical squares at $k$ |
| `inflate` | $a,v,s$ | $(av,as)$ from $(a,0)$ and an incomplete classical pair |
| `weigh` | $a,k,W$ | $(ak,d)$ from the weight list and three classical squares at $k$ |
| `fill` | $a,h$ | $(a+h,0)$ from $(a,h)$ and $(h,0)$ |

$W$ is a list of pairs `[x,c]`. It uses $c$ copies of weight $x>0$ with earlier record $(a,x)$. The total weight must equal $d$. If fewer than $k$ slots are occupied, the verifier also requires $(a,0)$. Every earlier-record condition is checked in list order.

A separate [Lean proof](FORMAL.md#the-sufficient-pair-thresholds) derives all these constructions and checks the continuation to infinity. The command `python3 -IB code/pairs/formal.py` from the package root compares the supplied proof terms with the translation of the JSON records.

A progression entry `[k,h,W]` at index $j$ uses base 120. It requires a full base for padding, $k\ge11$, a filler record if $h>0$, and $h\equiv j\bmod120$. All orders at least 1,239 are checked by either a finite record below the corresponding start or a progression of difference 120. The largest start is 4,214. [test_explanations.js](../code/pairs/test_explanations.js) checks every order from 1,239 to 4,214 and all $120\cdot10^{100}+j$ for $0\le j<120$. It checks the dependency order and final inference, covering 539 finite targets and 2,557 progression targets. A separate [calculation](../code/pairs/coverage.py) establishes the coverage using sets of attainable sums and no JSON input. The mathematical continuation uses the unbounded master-order argument in the article.

[inputs.py](../code/pairs/inputs.py) checks data at 22 and 64 and the 215 nontrivial equality patterns of the three-factor argument. [pairs.py](../code/pairs/pairs.py) checks all unordered cell pairs at orders 27 and 32, as well as examples at 125 and 343. [check_cycle.py](../code/pairs/check_cycle.py) uses a separate character-sum calculation by polynomial reduction, checks the three-factor examples, and exhausts the small matching system in Appendix B. This last program illustrates steps in a proof that also works for unbounded factor sizes. [check_cubes.py](../code/pairs/check_cubes.py) and [check_layers.py](../code/pairs/check_layers.py) provide further exact tests described in [INPUTS.md](INPUTS.md).

## Ordinary supports through eight

The starting point is a necessary condition on two changes of basis. In a pair of rows the two unitary supports must be disjoint, avoid corresponding positions, have no repeated ray and have no singleton intersections of distinct rows or of distinct columns. Analogous conditions apply to intersecting lines after deleting their common cell.

- [supports.cpp](../code/small/supports.cpp) gives zero ordered labeled supports at 2 through 5, then 270 at 6 and 47,250 at 7. These last two counts are candidates for a pair of lines. They do not count squares.
- [obstruction8.cpp](../code/small/obstruction8.cpp) works with the remaining seven by seven masks at a crossing. It produces 679 initial normalized matrices, 827,960 row-sorted patterns, 585 types under row and column permutations and 171 after swap and transpose. Neighborhood checks leave one type and then none.
- The [alternative programs](../code/independent-small/) enumerate the masks directly, build permutation orbits using adjacent swaps, and compare the entire sorted pattern catalog and both partitions. The alternative extension search gives $171\to1\to0$.
- [regular.cpp](../code/small/regular.cpp) studies the common regular row action in Appendix A. Both orders 10 and 11 here require that symmetry. At order 10 the two groups give 204 and 1,532 labels. The alternative implementation rebuilds the labels, compares every compatibility entry, then uses a separate covering check. At order 11 only one pair of masks and its swap survive the first test. The rest of the exclusion is proved in the paper.

## Order nine

### Catalog and reserved class

Run the full primary computation directly from a temporary directory with this sequence from the release root.

```sh
root=$(pwd)
work=$(mktemp -d)
cd "$work"
g++ -std=c++17 -O3 -fopenmp -DCROSSCHECK "$root/code/nine/order9.cpp" -o order9
./order9 3 > run.log
grep -E '^(CASE |END )' run.log > residual.txt
cmp residual.txt "$root/code/nine/cases9.txt"
python3 -IB "$root/code/nine/profiles.py" residual.txt
```

The work directory retains the temporary products for inspection. The automated driver verifies the exit statuses and uses separate temporary storage.

[order9.cpp](../code/nine/order9.cpp) lists representatives of parallel line comparisons using the tests of Section 11. The first support of weight at most 36 gives 3,858 forms. The full catalog has 1,078,227 pairs of disjoint masks up to simultaneous row and column relabeling, simultaneous transposition and interchange of the two colors. Each comparison is sorted in the reference order and represented by 18 unsigned 16-bit integers, the nine row masks in each of two colors. Bit $j$ is column $j$, counted from zero. The scratch file `parallel-check.bin` uses the native byte order. It is generated and consumed locally. It is unnecessary to distribute the 38,816,172-byte binary file.

The auxiliary enumeration in [independent.cpp](../code/crosscheck/independent.cpp) checks first-support and product catalogs using a different normal form, and independently partitions the catalog into `active.dat` and its complement. The program includes the original source for comparison with the primary implementation. [compare.cpp](../code/crosscheck/compare.cpp) enumerates partner supports, indexes the primary list under a different equivalence test and checks exact coverage. There are 49 connected product forms through two steps of type $U$. The 179,767 comparisons reserved for the graph argument remain available during all subsequent passes. None of these reserved cases is pruned using the crossing-column searches.

### Deletion hints and verification

[deletions9.txt.xz](deletions9.txt.xz) decompresses to 4,402,265 bytes of ASCII. The five blocks begin with `ROUND 450`, `ROUND 1500`, `ROUND 6500`, `ROUND 9000` and `ROUND 32000`. One subsequent line corresponds to each active comparison, in input order. The first integer is a count $b$. With $b=0$ the comparison passes to the next round. Otherwise $b$ integers follow. Each $9i+j$ requests testing deletion of the match between $A_i$ and $E_j$. The next round lists only the retained comparisons, preserving their order.

| Pass | Input | Discarded | Individual deletions | Retained |
|---:|---:|---:|---:|---:|
| 1 | 898,460 | 883,498 | 974,204 | 14,962 |
| 2 | 14,962 | 13,775 | 17,521 | 1,187 |
| 3 | 1,187 | 755 | 912 | 432 |
| 4 | 432 | 166 | 229 | 266 |
| 5 | 266 | 24 | 35 | 242 |
| Total | | **898,218** | **992,901** | |

[columns.cpp](../code/crosscheck/columns.cpp) contains a separate implementation of the column tests. It includes no part of the primary solver. It takes the checked representatives and the indicated positions as inputs. It does not accept a hint as proof. At each step it requires an available common zero, searches the candidate words, and only on exhaustive failure deletes the position and its orbit under identical rows and columns. It requires a Hall obstruction by direct subset testing after the last deletion of that comparison.

- `Geometry` computes possible images through a unitary support using single-term expansions. `Column` generates four-mask words for the seven remaining members. `Item` and `Tally` implement obligations on the four supports and the two changes of basis.
- `enumerate` splits by multiplicity of the least remaining supplier of a chosen missing feature. Each support set limits the number of copies by dimension. The search keeps every admissible multiplicity. `possible` computes triangular minor bounds for unions of masks. `complete` checks all subsets of the seven extra members of size at least two, including the last member, as well as the dimension conditions in both directions.
- For the last two passes `Signatures` uses decimal digits for histograms excluding the two marked positions, and two more digits for the opposite corners. Both orientations and both color orders are recorded. Each pass uses the reserved comparisons together with **all** comparisons still present at its start. `DoubleTest` uses augmenting-path matchings to test simultaneous extension. Its 8,000-node secondary limit retains an unresolved possibility. The 3,000,000-node primary limit in this verifier causes the indicated deletion to fail verification. A work limit cannot prove an exclusion.
- [test_columns.cpp](../code/crosscheck/test_columns.cpp) supplies a feasible local configuration with repeated mask words, checks the treatment of resource limits, tests rejection of an omitted necessary deletion and compares matchings on all 512 three by three graphs. The feasible configuration only concerns the local tests. [checks.cpp](../code/crosscheck/checks.cpp) tests 12,140,544 mask transformations and compares signatures from 128 comparisons sampled with `std::mt19937` and fixed seed 1933. The sample is a diagnostic. The exhaustive exclusion does not depend on sampling.

### Final profiles

The regenerated [residual list](../code/nine/cases9.txt) contains 68 $UU$, 86 $TT$, 66 $TH$ and 22 $VH$ comparisons. [profiles.py](../code/nine/profiles.py) verifies the list and allowable small paths. An alternative partition enumeration in `independent.cpp` selects the same cases. Among the 66 $TH$ comparisons, 52 have no path and 14 have one. All 22 $VH$ comparisons have no such path. The graph and subspace arguments of Section 10 finish the proof. [test_profiles.py](../code/nine/test_profiles.py) tests seven malformed or altered inputs.

The logical dependencies are shared. Two implementations cannot check the validity of the same mistaken mathematical premise. In particular a human audit should examine the necessary conditions, the handling of equivalences, the basis-to-subspace arguments and all uses of induction. The finite computations are separate from the Lean proofs.
