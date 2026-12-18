# Orthogonal quantum Latin squares of maximal cardinality in every sufficiently large order

**Sergio Hernandez Lopez** (Independent researcher) · December 2026 · [How to cite](CITATION.cff) · External peer review pending

**Published:** [AIRR.SCIENCE ARR-2026-7GER0KBCHX86ATWM](https://airr.science/papers/ARR-2026-7GER0KBCHX86ATWM/), 17 December 2026 · DOI [10.5281/zenodo.25372802](https://doi.org/10.5281/zenodo.25372802)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Formal proof guide](verification/FORMAL.md) · [Finite computations](verification/COMPUTATIONS.md) · [Input provenance](verification/INPUTS.md)

A square of order $n$ contains $n^2$ unit vectors. Every row and column is an orthonormal basis. Maximal cardinality means that the $n^2$ rays are all different, separately in each square. Orthogonality of two squares means that the corresponding products give a basis of the complex tensor product.

The main assertion answers the second question of [Lv, Zhang and Cao, Section 5](https://arxiv.org/pdf/2609.29070#page=11) for every fixed family size. The least order of a pair remains open. This package contains the supporting materials for one research manuscript. Section 2 of the paper describes the scope of each check.

## Claims and evidence

| Claim in this version | Where to check |
|---|---|
| For each fixed $r\ge2$ every sufficiently large order admits such a family | Elementary argument in the article. Lean theorem [`QuantumLatin.eventual_hilbert`](formal/QuantumLatin/Eventual.lean) and [alternative statement](formal/SemanticChecks.lean) |
| Every $n\ge 2^{20}(2r)^{100}$ works for each $r\ge2$ | [Explicit construction in Lean](formal/QuantumLatin/SieveFamily.lean), including the [elementary sieve](formal/QuantumLatin/SieveFinite.lean) |
| The largest family has size at least $c n^{5/114}$ for all sufficiently large $n$ | Two-dimensional sieve in the paper. [Lean reduction](formal/QuantumLatin/EffectiveGrowth.lean) assuming the residue-avoidance lemma for this exponent |
| Necessary condition $5r<2(n-1)$ for $n\ge2$ | Paper and [Lean proof](formal/QuantumLatin/Overlap.lean) |
| Stronger bounds $3r\le n$ and $r\le(n/\log n)(\log\log n-\log\log\log n+O(1))$ | [Formal finite bound](formal/QuantumLatin/RankUpper.lean) and [formal logarithmic upper bound](formal/QuantumLatin/RankAsymptotic.lean) |
| Pairs of orders 27 and 32 | Explicit formulas, Lean proofs at [27](formal/QuantumLatin/Order27.lean) and [32](formal/QuantumLatin/Order32.lean), and exact calculations |
| $\lfloor(q+1)/2\rfloor$ outputs at order $q^3$ for prime powers $q\ge3$, $q\ne5$ | Construction and upper bound in the specified model, with finite [examples](code/pairs/check_cubes.py) |
| A pair at every $n\ge5639$ | [Short Lean proof](formal/QuantumLatin/PairInputs.lean) using ordinary size 80 and weights 0, 1, 40 |
| A pair at every $n\ge1239$ | [Complete Lean proof](formal/QuantumLatin/PairCertificate.lean), [certificate](code/pairs/certificate.json), two verifiers and [alternative arithmetic](code/pairs/coverage.py) |
| No maximal pair for orders 2 through 9 | Proofs and finite support calculations. The order-nine check includes the mathematical arguments in the paper and the complete replay |
| The least possible order is between 10 and 27 | The two endpoints come from different results. Appendix A imposes additional symmetry. Appendix B proves optimality of 27 under the three-factor constraint specified there |

The cutoff is sufficient. The work makes no claim of nonexistence at 1,238 or at any unrestricted order between 10 and 26.

## Reproduce the calculations

Use a fresh extraction. From this directory, the following commands test file integrity, run the short checks and print a proof of order 1,382.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py quick
node code/pairs/check_certificate.js 1382
```

The complete offline run requires Python 3.10 or later, Node.js and GNU C++17 with OpenMP. It creates a temporary work directory. There are no third-party Python packages. Expect tens of minutes on a multicore Linux machine.

```sh
python3 -IB verify.py full --cross --threads 3
```

Check for exit status zero and `PASS full`. For the positive result alone, run `python3 -IB verify.py pairs`. For intermediate modes and expected totals see [COMPUTATIONS.md](verification/COMPUTATIONS.md). The [reference log](verification/full.log) documents one complete run. The short check reads the archived residual cases. Proving the exclusion at order nine requires verifying that these cases exhaust the search.

## Reproduce the formal proof

The Lean project proves the threshold 1,239 from explicit classical designs and checked constructions. The independent [statement audit](formal/SemanticChecks.lean) uses orthonormality, full span and injectivity into complex subspaces. To compare the supplied proof terms with the [generator](code/pairs/formal.py), run `python3 -IB code/pairs/formal.py` from this directory. The Lean proof itself runs without that generator or the certificate. Use Git and the [Lean toolchain manager](https://github.com/leanprover/elan) or a local Lean 4.37.0 installation. Prepare the dependencies specified by [lake-manifest.json](formal/lake-manifest.json). The first command below after changing directory normally needs network access and several gigabytes for Mathlib. Keep the pinned versions.

```sh
cd formal
lake exe cache get
python3 -IB check.py
```

[check.py](formal/check.py) runs Lake, checks the Git revisions of the dependencies, asks Lean to verify [Audit.lean](formal/Audit.lean) and [SemanticChecks.lean](formal/SemanticChecks.lean), tests the reported assumptions and replays the project modules with `leanchecker`. Run this in a fresh source tree to avoid stale local build products. See [build](verification/build.log), [assumptions](verification/axioms.log), [alternative specification](verification/semantic.log) and [kernel replay](verification/replay.log). The archived clean build completed before an interruption to the kernel replay. Repeating the check on those same build products passed both audits and the complete kernel replay of 123 modules, with 315 distinct declarations in the axiom reports. The proof is in complex Hilbert spaces, with no numerical tolerance. The sharper sieve for the $5/114$ lower exponent, the general cube refinement and the exclusions at orders seven through nine require additional arguments in the paper.

## Build the paper

The LaTeX source is self-contained, including the bibliography and vector figures. With pdfLaTeX, Latin Modern and TikZ installed, run in a scratch directory to keep the archived PDF intact.

```sh
mkdir typeset
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=typeset paper/main.tex || exit 1
done
```

The release was typeset with TeX Live 2026. A different installation can change line and page breaks. See [data provenance](verification/INPUTS.md) for the external numerical constructions. Dependencies are obtained separately. 

## Provenance

The proofs, computations, formalization and draft were developed using AI under the direction of Sergio Hernandez Lopez. External peer review is pending.

## Licences

The manuscript is under [CC BY 4.0](LICENSE-PAPER) and the software under the [MIT licence](LICENSE), except for the files and data listed in [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).
