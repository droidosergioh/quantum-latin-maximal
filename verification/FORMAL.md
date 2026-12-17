# What the Lean proof establishes

For each fixed integer $r\ge 2$, there is an $N$ such that **every** $n\ge N$ admits $r$ pairwise orthogonal quantum Latin squares of order $n$, each with $n^2$ distinct complex rays. The public theorem is `QuantumLatin.eventual_hilbert` in `Eventual.lean`, lines 35–41. This proves the qualitative assertion of the paper's Theorem 1.1. Its explicit threshold $N=2^{20}(2r)^{100}$ is proved separately in [SieveFamily](../formal/QuantumLatin/SieveFamily.lean). Proposition 1.4, the strict bound $5r<2(n-1)$ for $n\ge2$, is also proved independently in `QuantumLatin.upper_strict`. Theorem 1.2 has Lean proofs for the explicit pairs at 27 and 32 and for every order from 1,239 onwards. The short proof starting at 5,639 is checked separately. For Theorem 1.3 the audit includes the bound $3r\le n$, a finite estimate with a binomial coefficient, and a deduction that the largest family has size $o(n)$. The [formal logarithmic rate](../formal/QuantumLatin/RankAsymptotic.lean) includes the iterated-logarithm correction in Theorem 1.3.

File references below start at `formal/QuantumLatin/`. Names such as `cycle_three` have the prefix `QuantumLatin.`. A *private* helper is named here for finding its proof in the source. It is local to its file. The paper references are to [the manuscript](../paper/main.pdf).

## Reading the conclusion

The following is the type of the family in the theorem.

```lean
v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n)
```

`Fin t` has the $t$ labels $0,\ldots,t-1$. The expression `v i (a,b)` is one vector in $\mathbb C^n$ at row $a$, column $b$ of square $i$. The order of choices is

$$
\forall r\ge2\quad \exists N\quad \forall n\ge N\quad \exists v\quad \mathrm{IsFamily}(v).
$$

Thus $N$ may depend on $r$. The squares may change with $n$. Once $v$ is chosen, **the same entries must pass every test**. For three outputs, for example, the tests for $(0,1)$ and $(0,2)$ both use the same first square at the same cell addresses. The separate explicit theorem gives the cutoff in the opening paragraph.

`Hilbert.lean` 21–31 spells out `IsFamily`. Each line and each pair may have its own basis witness. `IsBasis f` requires an orthonormal basis whose vector at *every index* equals the supplied `f`. Existence of an unrelated basis in the ambient space would be insufficient.

| Which indices vary | What must hold |
|---|---|
| Fix $i,a$ and vary $b$ | The entries are an orthonormal basis of $\mathbb C^n$. |
| Fix $i,b$ and vary $a$ | The entries are an orthonormal basis of the same space. |
| Fix $i\ne j$ and vary the cell $x=(a,b)$ | The $n^2$ vectors $v_i(x)\otimes v_j(x)$ form an orthonormal basis of the complex tensor square. |
| Fix $i$ and take any cells $x,y$ | For every $z\in\mathbb C$, $v_i(x)=zv_i(y)$ implies $x=y$. |

The line conditions imply norm one. Any scalar satisfying the displayed vector equality therefore has modulus one. Equivalently, $x\mapsto \mathbb C v_i(x)$ is injective. This counts rays **within each square**. There is no requirement that different squares use disjoint sets of rays, or that all $r$ outputs together form an $r$-fold tensor basis.

## Why the coordinate proof gives actual bases

Most of the proof uses the simpler data in `Core.lean` 26–47. Here $R$ labels the squares and $A$ labels rows, columns and vector coordinates. An element `Q` of `Maximal R A` supplies all the coordinates and proofs at once. `M R n` means that such an object exists for alphabet `Fin n`. For two cells write

$$
b_i(x,y)=\sum_{a\in A}\overline{Q_i(x)_a}\,Q_i(y)_a .
$$

`Maximal.unit` sets $b_i(x,x)=1$. `Maximal.row` and `Maximal.col` say that when $x,y$ share a row or column, $b_i(x,y)\ne0$ forces $x=y$. `Maximal.pair` says that for distinct $i,j$, if both $b_i(x,y)$ and $b_j(x,y)$ are nonzero then $x=y$. For different cells this means at least one factor vanishes. The vanishing factor can depend on the cells. `Maximal.ray` uses a single scalar for all coordinates of a vector.

In `Hilbert.lean` 33–87, `Maximal.state` puts these same coordinates in Euclidean space and `Maximal.inner_state` identifies the bracket with its inner product. The tensor identity used by `Maximal.as_family` is mathlib's `TensorProduct.inner_tmul`,

$$
\langle v_i(x)\otimes v_j(x),v_i(y)\otimes v_j(y)\rangle
=b_i(x,y)b_j(x,y).
$$

The diagonal is one and all off-diagonal entries are zero. The private `basis_of_full_size` uses linear independence and equality of the index count with the dimension to prove spanning. The two counts are $n$ on lines and $n^2$ on the tensor square, the latter by `Module.finrank_tensorProduct`. The ray test transfers by evaluating vector equality at each coordinate.

## Where the construction comes from

`Eventual.lean` 15–30 applies `arithmetic` to the proposition $P(n)=$ `M (Fin r) n`. Its three inputs are proved in the same library. These are the logical dependencies, with the hypotheses needed in this application.

| Input to `arithmetic` | How `eventual` proves it |
|---|---|
| $P(p^3)$ for prime $p>2r$ | `classical_prime` supplies $2r$ squares, then `cycle` specializes `cycle_three`. |
| $P(mk)$ from $m\ge2$, $P(m)$ and admissible $k$ | The private `master` uses `classical_of_factors`. Then `scale` uses the resulting classical family. |
| $P(mk+h)$ with the same inputs, $P(m+1)$, $h\le k$ and $h=0$ or $P(h)$ | `master` supplies the same kind of family and `adjacent` assembles the blocks. |

`eventual` proves the coordinate result. `eventual_hilbert` extracts a witness at each eligible $n$ and applies `Maximal.as_family`. The library root `formal/QuantumLatin.lean` imports the Eventual, Upper, Overlap, Order27, Order32, RankAsymptotic and SieveFamily modules. The upper bound is independent of the existence argument.

For example, set $r=2$ and $p=5$. The four nonzero slopes supply the four classical labels in each of three factors. `cycle` gives a maximal pair at $5^3=125$. The last two rules are what allow passage from such scattered orders to every sufficiently large integer.

### Classical inputs

`Latin` requires uniqueness from a row and symbol, a column and symbol, or the symbols in any two distinct outputs. On a finite alphabet these injections between equal finite sizes are bijections. `C R k` records existence at size $k$. In `Transport.lean`, `Latin.relabel` and `Maximal.relabel` move between equally sized alphabets. `C.on` and `M.on` unpack such witnesses. `Latin.certify` and `Maximal.certify` return to numerical orders.

`Fields.lean` 23–87 uses the forms $ax+y$ for distinct nonzero field elements $a$. The paper uses $x+ay$ with the coordinates interchanged. The private `classical_prime_power` uses a field of the specified size. `classical_of_factors` takes products using the *full* power of each prime in $k$. A divisor $p^e$ large enough for the desired number of slopes suffices, since the full power is at least as large. The empty product gives $k=1$.

### Three factors

`Cycle.lean` 297–314 proves `cycle_three` for any three orders at least two with the required classical inputs. `R × Bool` assigns two classical square labels to every output in each factor. Inside this file, the letters `p q r` name the three orders. The output count is the size of `R`. `ThreeFactors.wave` uses the next coordinate's nonzero bit to choose between them, exactly as in the paper. `ThreeFactors.entry` normalizes the wave. In `ThreeFactors.entry_ray` the zero coordinate fixes the common scalar. The three singleton coordinates and three adjacent pairs then recover both symbols per factor. Their classical orthogonality recovers each local cell. Sharing prime factors between orders causes no ambiguity.

The paper's §3 uses a trace of three matrices. Lean sums a four-term expansion. Fix two cells and one output. Write $a_\epsilon,b_\epsilon,c_\epsilon$ for the three local character sums at bit $\epsilon$. Each equals the local order on symbol agreement and zero otherwise. The unnormalized inner product `ThreeFactors.total` is

$$
a_1b_1c_1+(a_0-a_1)c_1+a_1(b_0-b_1)+b_1(c_0-c_1).
$$

Within `QuantumLatin.ThreeFactors` the lemmas `expand`, `sum_mix`, `sum_ratio` and `wave_bracket` derive this identity. A correction at one position requires the next coordinate to be zero, making the next correction vanish. On a three-cycle this rules out every double correction.

Call the two values at one factor its score. If each of two distinct outputs has a nonzero score at that factor, the two local cells agree, by `Detects` and `detect_pair`. By `Detects.constant`, if one score is nonzero, the other's two values are equal, either both zero or both the full order. Suppose both totals are nonzero but $a_0=a_1=0$ for the first output. Then $b_1\ne0$ and $c_0\ne c_1$. The second output has constant second score and zero third score, making its total zero. This proves the key step `first_ne_zero`. `detect_first` applies that argument in both output orders. `rotate` and `identify` recover all three cells. The line tests reuse that argument with one output twice and `detect_row` or `detect_col`.

### Building the square with blocks

In `Weighted.lean` 29–54 the master consists of $r+1$ mutually orthogonal classical squares of order $k$. `Option R` has a label `some i` for each output and one further label `none` for the paper's $H$. Select $h$ of its $k$ symbols via an injection $e:E\hookrightarrow K$, where $|E|=h$ and $|K|=k$. Write $L_i$ for the classical symbol belonging to `some i`. The global alphabet `Assembly.Place` is the disjoint union $(K\times A)\sqcup E$ with $|A|=m$. Its size is $km+h$. Each of the $k^2$ master cells specifies a local block. A selected $H$ symbol activates one extra position in that block.

1. **Prepare the blocks.** `Tile.full` pads a square of order $m$ with a zero coordinate. `Tile.delete` starts from order $m+1$. In each output `Motion.align` carries the corner vector to the extra coordinate axis. `Present` excludes that corner. This is a restriction on which addresses enter the proof. Values assigned to unused addresses cannot supply entries in the final square.
2. **Control the extra coordinate.** In `Tile.lean` 44–56 and 118–147, `Tile.nz` says that the ordinary projection of every present entry is nonzero. Otherwise it repeats the deleted ray. `Tile.hit` excludes a nonzero extra component on the deleted corner's row or column. `Tile.unique` permits at most one output with a nonzero extra component at a given present cell. Two such components would give two nonzero overlaps with the corner, contradicting `Maximal.pair`. These facts handle the one-dimensional space, where changing the phase alone cannot separate rays.
3. **Separate copies.** For a fixed output, `Motion.separate` chooses one motion per block, shared by every entry of that block. `Tile.distinguish` makes these choices for every output before assembly. `Tile.move` preserves the extra coordinate and all local inner products. When two pasted vectors are proportional, `Assembly.paste_left` forces matching ordinary labels and proportional ordinary projections. Separation then identifies the block and the local ray test identifies the cell. The filler is supported entirely on $E$, so it cannot collide with a pasted ray.
4. **Account for every address.** `Assembly.covered` in `Address.lean` handles the four ordinary/extra row and column combinations. For a mixed address, bijectivity of the relevant $H$ row or column supplies a master cell. Extra by extra uses the common filler. `Assembly.Plan.build` in `Glue.lean` 181–191 chooses one representative per address, shared by all outputs. The preceding lemmas work for every valid choice.
5. **Check simultaneous orthogonality.** For a nonzero inner product, `Assembly.paste_overlap` requires a common ordinary symbol or a common $H$ with nonzero extra component. Thus two nonzero output overlaps recover a master cell from $(L_i,L_j)$, $(L_i,H)$ or $(H,L_j)$. The fourth case $(H,H)$ violates `Tile.unique`. `Assembly.Plan.same_pair` reduces to local orthogonality after this recovery. `Assembly.Plan.same_row` and `Assembly.Plan.same_col` use `Tile.hit` in the analogous cases. `Assembly.Plan.row`, `Assembly.Plan.col` and `Assembly.Plan.pair` also handle comparisons with the filler. The final basis proof uses the global dimensions.

**How the proof differs from §4.** The paper proves coverage by direct sums of subspaces and separates rays by Fourier mixing and roots of unity. Lean proves the pair test directly from overlaps. For separation, `Motion.lean` 57–95 packages inner-product preservation and compatibility with scalar multiplication. These imply the injectivity and cancellation used here. The concrete maps in `Motion.turn` have the form $x\mapsto x+t\langle w,x\rangle w$.

`Motion.phase` rotates a single line by $z$ on the unit circle. The private `direction` in `Separate.lean` chooses a line neither perpendicular nor parallel to any relevant nonzero projection. Each such vector has nonzero parts along and perpendicular to the line. Its rotated ray determines $z$, so each forbidden ray excludes at most one phase. `Motion.avoid` uses finiteness of the exclusions. The proof makes no algebraic-entry claim.

The paper permits arbitrary weights and retained holes. Here `weighted` is private, uses only weights zero and one, and returns a **filled** family. An arbitrary total $h\le k$ is possible when the filler exists. `adjacent` requires $P(m+1)$ even if $h=0$. `scale` handles the empty selection without that input, using `empty_array` on the empty filler. It requires the spare classical square even for scaling, where the paper's more general rule only needs $r$ squares. The arithmetic supplies $r+1$ throughout.

### Why there are no missing large orders

In `Arithmetic.lean` 25–50 put $s=r+1$ and call a prime small if it is at most $s$. `Admissible s t` requires $t>0$ and, for every prime $p\mid t$, some $p^e\mid t$ with $p^e>s$. This is precisely the test used by `master`. Prime divisors greater than $s$ pass with $e=1$.

The following helpers are private to `Arithmetic.lean`. The Chinese remainder theorem solves both pairs of congruences since the two moduli in each pair are coprime.

- `smallModulus` sets $D=(s!)^{s+1}$. Thus $p^{s+1}\mid D$ for every prime $p\le s$. The paper uses smaller powers chosen prime by prime. `coprime_cube` first gives a prime cube $B$ coprime to $D$, then a prime cube $A$ coprime to $BD$. Each prime is chosen above both $2r$ and the modulus to avoid.
- `consecutive` solves $m\equiv0\pmod A$ and $m\equiv-1\pmod{BD}$. Then $m\ge2$, $m/A$ has no small prime divisor, and $(m+1)/B$ is a positive multiple of $D$. Scaling proves $P(m)$ and $P(m+1)$. Fix $N=(m+1)mBD$ **before choosing $n$**.
- Given $n\ge N$, `residue` takes $\delta=\prod_{p\le s,\ p\text{ prime},\ p\nmid n}p^{s+1}$. Since $\gcd(m,BD)=1$, `bounded_remainder` finds $0\le h<mBD$ with $h\equiv n\pmod m$ and $h\equiv B\delta\pmod{BD}$. This gives $h=By$ with $y\equiv\delta\pmod D$. In §5.1 the paper solves directly for $y$, using the residue $1$ at small primes dividing $n$. Lean only needs a unit there.
- For every small prime, $p\mid h$ exactly when $p\nmid n$. For $y>0$, any small prime dividing $y$ contributes its full chosen power through $y\equiv\delta\pmod D$. Thus $y$ passes the prime-power test, even when $y=1$, and scaling $B$ gives $P(h)$. The branch $h=0$ needs no positive multiplier. `quotient` gives $n=mk+h$. Since $(m+1)h<N\le n$, even at the threshold $k>h$. A small prime dividing $k$ would divide $n$ exactly when it divided $h$, a contradiction. Hence $k$ is admissible and `adjacent` applies.

### An explicit polynomial threshold

A second argument covers all $n\ge2^{20}(2r)^{100}$ for every $r\ge2$. The [endpoints](../formal/QuantumLatin/SieveFamily.lean) are `effective_bound` for coordinates, `effective_hilbert` for tensor-product bases and `effective_lower` for the maximum. The last gives

$$
Q_{\max}(n) \ge \tfrac14 (n/2^{20})^{1/100}\qquad(n\ge2^{220}).
$$

| File group | Checked statement |
|---|---|
| EffectiveAvoid | `Avoid z L` means that some $t<L$ avoids two specified residues modulo every odd prime up to $z$. The residues are arbitrary functions of the prime, with coincidences allowed. The affine lemma translates the interval and allows an invertible slope for each forbidden congruence. |
| EffectiveArithmetic and EffectiveParameters | Two applications yield consecutive orders and a representation $n=mk+h$. The choice of the parity and all length and factor estimates are verified over the natural numbers. |
| Effective and EffectiveHilbert | From `Avoid z L` with $z\ge2r$ and $L\ge1$ obtain the threshold $2^{20}z^{10}L^3$. |
| SieveProgression and SieveCounting | A single progression has error at most one. Excluding one prime subtracts the counts on the appropriate subprogressions. |
| SieveBlock and SieveCost | For primes above $\sqrt z$ the positive multiples up to $z$ are disjoint. The product bounds use two lower Taylor polynomials for the real exponential. |
| SieveError and SieveDepth | Truncation controls discrepancies uniformly in the initial modulus and residue. The relative error at level $t$ is at most $(99/100)2^{-10t}$ above length $z^{10t+30}$. |
| SieveFinite and SieveFamily | Strong induction gives `Brun.avoid` at $L=z^{30}$ for every $z\ge2$. Substitution of $z=2r$ proves the explicit result. |
| EffectiveGrowth | A different substitution with $L=\lceil z^{64/15}\rceil$ gives the lower exponent $5/114$ **conditional on** residue avoidance at this shorter length for all sufficiently large $z=2r+1$. The article uses the Diamond–Halberstam–Richert sieve for that input. |

## The separate upper bound

`Upper.lean` 18–70 assumes `IsFamily v`, finite labels and at least two rows. Fix a cell and expand each of its output vectors in another row of the same square. Each expansion needs at least two nonzero coefficients. Zero would contradict norm one, and one would repeat a ray. Column orthogonality excludes the original column. The supports for two outputs are disjoint by the tensor basis condition, so $2r\le n-1$. This gives a necessary condition, with no assertion of sharpness.

The stronger theorem QuantumLatin.upper_strict is in Overlap.lean. It fixes a single cell, forms the matrix of squared absolute inner products with the other cells off its two lines, and proves both sets of line sums by Parseval. The private lemma two_terms removes a specified coefficient in a two-term expansion. If its support position had degree two in both directions, the same residual vector would have to be proportional to two distinct entries. This establishes the endpoint-degree condition.

The abstract argument in Degrees.lean proves Overlap.degree_bound. It expresses twice the support size as the weighted sum of the endpoint degrees. If every positive edge had degree sum five, then every vertex would have degree two or three and the sum of its neighbors' degrees would be six. The unweighted count in equality_counts gives five times the support size equal to twelve times the number of rows. This contradicts equality in the weighted count. Applying this bound for each output, Overlap.lean sums the disjoint supports. The general upper bound needs no order cutoff, large-family assumption or classical design input.

## Rank bounds and the maximum

The argument is valid for an arbitrary finite family in the Hilbert-space specification. The 25 modules in this part have 120 public lemmas and theorems included in the axiom audit. Both [upper_rank](../formal/QuantumLatin/RankUpper.lean) and [upper_finite](../formal/QuantumLatin/RankFinite.lean) are also verified in the alternative specification below.

| Files | Content |
|---|---|
| RankEnergy and RankMass | The lower bound on mass orthogonal to a cell, its iteration in a subspace and the resulting plane count |
| RankProjectors and RankSupports | Flattened projections and matrix rank, a dimension budget from the line sums, and constraints on the supports in a chosen row basis |
| RankUpper | A count of vectors supported on two basis elements giving $3r\le n$ for $n\ge2$ |
| RankLocal, RankCoordinates and RankCover | Restricting to small supports, selecting coordinates at bounded rank cost, estimating the mass on each slice |
| RankEstimate and RankFinite | The power average, the choice of a coordinate and the finite binomial estimate |
| RankConsequences and RankMaximum | An explicit threshold for each fixed $k$, attainment of the maximum at every $n\ge2$ and convergence of its ratio to $n$ |
| RankDensity, RankLeverage, RankSeed | Projected dimensions, a triangular estimate and selection of the initial set of cells |
| RankStages and RankReduction | Removal of coordinates with an explicit size estimate and reduction to a small set of coordinates |
| RankFibers and RankTailEstimate | Counting supports by a binomial estimate followed by the mass bound on each support |
| RankTests, RankTail and RankReverse | Sampling probabilities as ratios of finite cardinalities, the tail estimate and reverse incidence |
| RankFrequency, RankAverages and RankAsymptotic | Cumulative frequencies, averaging with repeated values and inversion of the bound on $\log n$ |

For nonempty families put $p=(n-1)/r$, $q=n/(r+1)$. For an integer $k\ge2$ with $p<k+1$ put $C=k(p-1)(k-1)/(k+1-p)$. The checked inequality is

$$
n\le\frac{C}{k-1}\binom{\lceil C\rceil-2}{k-2}(q^{k-1}-1).
$$

If $p\le k$ then $C\le k(k-1)^2$ and $q<k$. The module RankConsequences shows that
$$
n\ge k(k-1)\binom{k(k-1)^2-2}{k-2}(k^{k-1}-1)
\quad\Longrightarrow\quad kr<n-1.
$$
This gives $3r<n-1$ for every $n\ge480$. The [maximum](../formal/QuantumLatin/RankMaximum.lean) is the natural-number supremum of all $r$ for which the predicate $M$ holds at order $n$ with index type Fin $r$. The empty family gives a member and the rank bound gives finiteness. Applying the implication for arbitrarily large fixed $k$ proves the limit.

The stronger logarithmic estimate uses the distribution of support sizes. The formal calculation optimizes over spans of finite subsets, which are closed under adjoining cell spans. It replaces integration of a tail probability by a sum of logarithms of cumulative counts, with ties included. The theorem upper_plogp gives $\log n\le p\log p+300000p$ when $\log p\ge1000000$. The theorem Rank.qmax_asymptotic gives

$$
Q_{\max}(n)\le\frac{n}{\log n}
\left(\log\log n-\log\log\log n+300001\right)
$$

for all sufficiently large $n$. The threshold in the intermediate estimate is very large. The constants record a proof of the rate and have little use at small orders.

## Explicit pairs

The formal statements in [Order27.lean](../formal/QuantumLatin/Order27.lean) and [Order32.lean](../formal/QuantumLatin/Order32.lean) use the same basis and ray conditions as the eventual theorem. The witness theorems are `order27` and `order32`. The existential forms `order27_hilbert` and `order32_hilbert` give an `IsFamily` on `Fin n` with two outputs. Each uses `Fintype.equivFinOfCardEq` to transport the explicit alphabet.

At 27, `point_J` and `exponent_eq` match the point lists and their phases. Lean verifies the kernel of the cell labeling and all four projection permutations over `ZMod 3`. Character orthogonality supplies the line bases. The product proof uses `ThreeFactors.sum_mix` and `first_ne_zero`.

At 32, `listed` records the two eight-point lists. The indexing changes coordinates and interchanges the first two positions on the second list together with their frequencies. The lemmas `point_index` and `wave_formula` verify the translation between formulas. The lemma `tiling` proves uniqueness and coverage of the 64 sums. The proofs `row_flip`, `col_flip` and `cancel_line` certify cancellation. Fourth powers distinguish the third-root factors in ray recovery.

## The sufficient pair thresholds

The theorem `QuantumLatin.pairs_hilbert` in [PairCertificate](../formal/QuantumLatin/PairCertificate.lean) takes just a natural number $n$ and a proof that $1239\le n$. Its conclusion is

```lean
∃ v : Fin 2 → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v
```

The second formulation `FormalAudit.pairs_exact` uses `PaperFamily` as in the other statement checks. Its conclusion also gives `FormalAudit.pair_member`, which puts two in the set of attainable sizes. The shorter construction is `QuantumLatin.pairs_short` with alternative formulation `FormalAudit.short_exact`.

- [HoleInterface](../formal/QuantumLatin/HoleInterface.lean) uses the disjoint sum of an ordinary and an extra alphabet. The extra by extra cells are blank. [HoleHilbert](../formal/QuantumLatin/HoleHilbert.lean) proves the equivalence `I.iff_hilbert` by augmenting a partial line with its missing coordinate axes and a partial tensor family with the missing coordinate tensors. [Holes](../formal/QuantumLatin/Holes.lean) gathers the proofs of deletion, fill, scaling, inflation and weighting. The proof of `I.weighted` allows different positive hole sizes and arbitrary repetitions.
- [Layers](../formal/QuantumLatin/Layers.lean) includes the exceptional singleton case for last orders 11 and 13. [SwitchCases](../formal/QuantumLatin/SwitchCases.lean) proves every switch needed in the certificate. [BasePairs](../formal/QuantumLatin/BasePairs.lean) and [BaseTen](../formal/QuantumLatin/BaseTen.lean) cover the 17 incomplete pairs, including the input for order ten.
- [PairInputs](../formal/QuantumLatin/PairInputs.lean) assembles the 22 explicit bases for four classical squares. In particular [BaseRosin](../formal/QuantumLatin/BaseRosin.lean) handles 22, [BaseVector](../formal/QuantumLatin/BaseVector.lean) handles 46 and [BaseSeventyFour](../formal/QuantumLatin/BaseSeventyFour.lean) removes seven points from the plane of order nine. See [the data notes](INPUTS.md) for sources. [ClassicalMasterFinite](../formal/QuantumLatin/ClassicalMasterFinite.lean) proves a recursive construction up to 487 and [ClassicalMasterTail](../formal/QuantumLatin/ClassicalMasterTail.lean) treats every larger order. This proves `complete4` at every order $n\ge5$ with $n\notin\{6,10\}$. No assumption about an infinite list of classical designs remains.
- [Cutoff](../formal/QuantumLatin/Cutoff.lean) proves the argument using weights $0,1,40$. For the stronger threshold, [PairSeries](../formal/QuantumLatin/PairSeries.lean) defines `Series a` to mean existence for every $a+120t$, $t\ge0$. The 1,285 certified deductions have proofs named `full_n` or `hole_m_d`. Each `tail_n` uses a weighted construction and padding. Each `line_n` prepends the individually checked orders in that residue, 539 in total. The starting points are then the 120 consecutive integers from 1,239 through 1,358. Division of $n-1239$ by 120 proves the conclusion.
- [formal.py](../code/pairs/formal.py) translates the compact records into Lean terms. Run `python3 -IB code/pairs/formal.py` from the package root to compare its output with the supplied source. The generator and the two arithmetic checkers lie outside the trusted proof. Lean reads the source directly, using kernel reduction on closed finite arithmetic and proofs of the design constructions. The claim is an existence theorem and gives no numerical amplitudes for a requested order.

## Source dependencies

An arrow means “imports”. Only the project's own modules are shown. Every module in the list belongs to `QuantumLatin`, except the two standalone audit files that import the library root.

```text
QuantumLatin → Eventual, Upper, Overlap, Order27, Order32, RankAsymptotic, SieveFamily, HoleHilbert, PairCertificate
PairCertificate → PairInputs
PairInputs → PairSeries, BaseTen, BaseTables, BaseFifteen, BaseRosin, BaseVector, BaseSeventyFour
BaseSeventyFour → BasePlane, BaseSmallDirections
BaseSmallDirections → BaseDirections
BasePlane → BaseDirections
BaseDirections → BaseRadix, BaseBlocks
BaseBlocks → Transport
BaseVector → BaseIncomplete, BaseFields
BaseRosin → BaseIncomplete, BaseFill
BaseFifteen → BaseColumns
BaseTables → BaseColumns, BaseFields
BaseFields → Fields, BaseFill
BaseColumns → BaseRadix
BaseRadix → BaseIncomplete
BaseTen → BasePairs, BaseFill
BaseFill → HoleTransport
BasePairs → BaseFourTwo, BaseIncomplete
BaseIncomplete → BaseReflection
BaseReflection → BaseDevelopment
BaseFourTwo → BaseDevelopment
BaseDevelopment → BaseWords
BaseWords → HoleTransport
PairSeries → Cutoff, ClassicalMaster, Holes, SwitchCases, Hilbert
SwitchCases → AsymmetricSwitch, SwitchPrimes, SwitchEight
SwitchEight → SwitchCompanion, LayerFourier
SwitchPrimes → SwitchGraph
SwitchGraph → SwitchCompanion, LayerFourier
AsymmetricSwitch → SwitchCompanion, SwitchWave, LayerGrid
SwitchWave → LayerFourier
SwitchCompanion → Transport
Holes → HoleFill, HoleScale, HoleInflate
HoleInflate → HoleLayout
HoleScale → HoleWeighted
ClassicalMaster → ClassicalMasterFinite
ClassicalMasterFinite → ClassicalMasterTail, ClassicalMasterTwo
ClassicalMasterTwo → ClassicalMasterOne
ClassicalMasterTail → ClassicalMasterOne, Fields
ClassicalMasterOne → ClassicalMasterJoin
ClassicalMasterJoin → ClassicalMasterCore
ClassicalMasterCore → Transport
Cutoff → CutoffArithmetic, CutoffProgression, Fields, Layers
Layers → LayerHoles, LayerSingleton, LayerSmallFields
LayerSmallFields → LayerDirections
LayerSingleton → LayerDirections
LayerDirections → LayerBlock
LayerHoles → LayerFull, LayerSum, HoleTransport
LayerSum → LayerBlock
LayerFull → LayerGrid
LayerGrid → LayerBlock
LayerBlock → LayerFourier
LayerFourier → Cycle
CutoffProgression → CutoffWeights
CutoffWeights → HoleFill
HoleFill → HoleWeighted, HoleDelete
HoleDelete → HoleTransport, Tile
HoleWeighted → HoleLayout
HoleLayout → HoleSeparation, HoleCoordinates
HoleCoordinates → HoleTransport
CutoffArithmetic → no project imports
HoleHilbert → HoleSeparation, Hilbert
HoleSeparation → HoleMotion
HoleMotion → HoleTransport, Separate
HoleTransport → HoleInterface, Transport
HoleInterface → Core
SieveFamily → SieveFinite, EffectiveGrowth, RankMaximum
EffectiveGrowth → EffectiveHilbert
EffectiveHilbert → Effective, Hilbert
Effective → EffectiveParameters, Fields, Cycle, Weighted
EffectiveParameters → EffectiveArithmetic
EffectiveArithmetic → EffectiveAvoid
EffectiveAvoid → no project imports
SieveFinite → SieveDepth
SieveDepth → SieveError
SieveError → SieveCost
SieveCost → SieveBlock
SieveBlock → SieveCounting
SieveCounting → SieveProgression
SieveProgression → no project imports
RankAsymptotic → RankAverages, RankMaximum
RankMaximum → RankConsequences
RankConsequences → RankFinite
RankFinite → RankUpper, RankCover, RankEstimate
RankCover → RankCoordinates, RankMass
RankCoordinates → RankLocal
RankUpper → RankMass, RankSupports
RankAverages → RankFrequency, RankReverse
RankReverse → RankTests
RankFrequency → RankTail
RankTail → RankTests, RankTailEstimate
RankTailEstimate → RankFibers
RankFibers → RankReduction, RankSeed
RankSeed → RankLeverage, RankEstimate
RankEstimate → Core
RankReduction → RankStages
RankStages → RankDensity
RankTests → RankLeverage
RankLeverage → RankDensity, RankMass
RankMass → RankEnergy
RankDensity → RankLocal
RankLocal → RankSupports
RankSupports → RankProjectors
RankProjectors → RankEnergy
RankEnergy → Hilbert
Order32 → Cycle, Hilbert
Order27 → Cycle, Hilbert
Overlap → Degrees
Degrees → Hilbert
Upper → Hilbert
Eventual → Arithmetic, Fields, Cycle, Weighted, Hilbert
Hilbert → Core
Weighted → Glue, Transport
Glue → Address
Address → Paste
Paste → Tile
Tile → Separate
Separate → Motion
Cycle → Transport, Motion
Motion → Core
Fields → Transport
Transport → Core
Core → no project imports
Arithmetic → no project imports
```

## A second specification

The standalone file [SemanticChecks.lean](../formal/SemanticChecks.lean) also checks an alternative mathematical statement, without assuming the coordinate encoding. Its predicate FormalAudit.PaperFamily requires orthonormality and full complex linear span separately. It requires the map from cells to their one-dimensional complex subspaces to be injective. Theorems agrees and coordinates prove equivalence with the two predicates used in the main proof. The tensor_size and kronecker lemmas check the dimension and the coordinate products in the complex tensor basis. In particular there is no complex conjugation of one of the vectors when forming this tensor.

Theorem FormalAudit.eventual_exact obtains a threshold of at least two, a witness for every larger order including the threshold, one-dimensional subspaces, exactly $n^2$ of them in each output, and distinct arrays of rays under the given cell labels. No claim is made about inequivalence after arbitrary relabeling. FormalAudit.upper_exact recovers the elementary bound and FormalAudit.upper_strict_exact gives Proposition 1.4.

The proof is noncomputable. It establishes existence but does not extract a program generating the arrays. FormalAudit.upper_rank_exact and FormalAudit.upper_finite_exact transfer both finite rank bounds. FormalAudit.exact_sizes identifies the full set of attainable sizes in this specification with those of the coordinate construction. FormalAudit.exact_greatest checks attainment. FormalAudit.effective_exact, FormalAudit.lower_exact and FormalAudit.exact_asymptotic give the explicit threshold and lower and upper bounds in this specification. The sharper residue estimate for exponent $64/15$, the general cube refinement and the exclusions at orders seven through nine have separate arguments outside the Lean proof. See the [reproduction guide](../README.md) for running both audits and the kernel check.
