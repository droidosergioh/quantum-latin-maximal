# Classical witnesses for the pairs certificate

The [Lean proof](FORMAL.md#the-sufficient-pair-thresholds) checks the finite inputs and the continuation to all orders. Its explicit bases use the same numerical designs documented here. Separate implementations of a common design are checks on its interpretation and correctness, with shared source data.

The [independent verifier](../code/pairs/check_alt.py) checks the classical designs used by the [certificate](../code/pairs/certificate.json) for the sufficient cutoff $n\ge 1239$. Every finite classical premise has a construction. For the unbounded sequence of master orders, a short induction extends the finite verification. Together these arguments dispense with any general existence table for mutually orthogonal Latin squares (MOLS) and with any classification of incomplete pairs.

## Reproduction

Run from the release root, the directory containing `code/` and `verification/`. Python 3 with the standard library suffices. The commands below use the options tested with Python 3.12.3. The verifier reads the JSON file and keeps its constructions in memory. It needs neither SageMath nor network access.

For a short run including sensitivity tests, use

```sh
python3 -IB code/pairs/check_alt.py --self-test
```

For a full run including the same tests and the expansion of one six-column witness at each of 481 orders, use

```sh
python3 -IB code/pairs/check_alt.py --self-test --expand code/pairs/certificate.json
```

The explicit argument names the same file that the first command locates beside the script. A successful run exits with status zero. The expected input SHA-256 is `3596dd8373547c955f7be5cae5cf0a5fec803e969e2d427f66ec6d0a705bf4de`. The program prints the digest for comparison and verifies the contents independently.

Both runs check the incomplete designs, the explicit base arrays, the recursive construction parameters, the small quantum inputs and the record dependencies. With `--expand`, the expected additional totals are **481 complete arrays, 38,618,934 words and 579,284,010 projected pairs**. The sensitivity tests exercise 53 targeted rejections, positive controls and 2,938 one-unit changes in memory. They test the verifier and supply no mathematical premises.

## What must be proved

Write $C_r(n)$ for the existence of $r$ MOLS of order $n$. An index-one orthogonal array of strength two with $b$ columns over $[n]=\{0,\ldots,n-1\}$ has $n^2$ words. Every two columns project bijectively onto $[n]^2$. Taking two columns as row and column addresses gives $C_{b-2}(n)$. Dropping columns preserves the projection property.

For a hole $H$ of size $s$, the target of **every** two-column projection is $[n]^2\setminus(H\times H)$. There are $n^2-s^2$ words. Thus equality of each projected set with its target proves multiplicity one as well. This is the test in `check_oa`. For the large complete arrays, `check_large` checks the length and alphabet and marks all $n^2$ possible pairs in each of 15 tables, one table at a time.

These counts concern the 1,285 finite records. The 120 progressions use further three-square masters as explained below.

| Premise | Record rules | Uses | Distinct parameters | Range |
| --- | --- | ---: | ---: | --- |
| $C_2(k)$ | `layer`, `scale` | 512 | 61 | $3\le k\le94$ |
| $C_3(k)$ | `weigh` | 466 | 36 | $4\le k\le46$ |
| $C_4(k)$ | `layer` | 295 | 38 | $5\le k\le166$ |
| Incomplete pair $(u,s)$ | `layer`, `inflate` | 84 | 16 | $3\le u\le13$, $1\le s\le6$ |

The predicate `mols` admits $C_r(k)$ for $r=2,3,4$ when $k\ge r+1$, excluding 6 throughout, 10 for $r\ge3$ and 22 for $r=4$. The predicate `imols` screens incomplete pairs. For comparison, see [Han, Zang, Zhang and Tian, arXiv:2507.20154v1, Lemma 1.1(3)–(5)](https://arxiv.org/pdf/2507.20154v1#page=1) and [Lemma 2.4(2)](https://arxiv.org/pdf/2507.20154v1#page=5). Their four-square bound leaves out 22. Their incomplete-pair parameters are total order and hole size, $(v,k)=(u+s,s)$, so $v\ge3k$ becomes $u\ge2s$ and the exception $(6,1)$ becomes $(5,1)$. The manuscript attributes the incomplete-pair result to [Heinrich and Zhu, *Discrete Mathematics* 59 (1986), 69–78](https://doi.org/10.1016/0012-365X(86)90070-1). The constructions checked in `constructive_inputs` supply all the required instances.

## Incomplete pairs

Here $u$ counts ordinary symbols and $s$ counts hole symbols. The verifier checks a key in `INCOMPLETE` for every distinct pair used in `layer` or `inflate`. The last row includes the extra input $(9,1)$ for $C_2(10)$.

| $u$ | Values of $s$ | $u$ | Values of $s$ |
| ---: | --- | ---: | --- |
| 3 | 1 | 10 | 3 |
| 4 | 1, 2 | 11 | 5 |
| 5 | 2 | 13 | 2, 3, 5, 6 |
| 6 | 2, 3 | 7 | 2, 3 |
| 8 | 2 | 9 | 1, 2 |

These cyclic starters were found by an independent exact cover search. Only the witnesses are needed for replay. In `INCOMPLETE` and `CLASSICAL` a digit denotes its zero-based index in `0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ`.

For a key $(u,s)$, the ordinary alphabet is $\mathbb Z/u\mathbb Z$. The symbols $u,\ldots,u+s-1$ are fixed under translation. The first field of the string gives $u-2s$ triples, each prefixed by zero to make a word. A single dash abbreviates the list $(0,i,2i,3i)$ modulo $u$ for $0\le i<u-2s$. The next four fields correspond in order to the four column positions. In field $j$, prefix each pair by zero and insert the fixed symbol $u+i$ at position $j$ for the $i$th pair, counting from zero.

Develop each of the $u+2s$ starters by all $u$ translations of its finite entries. In any two columns exactly $u$ starters are finite in both. The verifier checks that their differences run through all residues once. Each difference gives all $u$ ordered pairs with that difference. Each fixed symbol occurs once in each column of the starters and always faces a finite symbol, so translation also supplies every mixed pair once. No two fixed symbols meet. The word count is $u(u+2s)=(u+s)^2-s^2$. The verifier additionally checks all six projections of every developed array, with 2,211 words across the 17 designs.

This includes equality $u=2s$. Inflation requires no complete classical design on the hole. Adjoining the single word $(9,9,9,9)$ to the $(9,1)$ design gives $C_2(10)$. The separate hand bound uses $(4,2)$ with four first symbols and five last symbols to leave a hole of size 40 at ordinary size 80.

## Complete arrays

### Fields and products

For $q=p^e$, `field` represents residues of $\mathbb F_p[Z]/(Z^e-c(Z))$ by base-$p$ digits in increasing degree. It tries polynomials $c$ of degree less than $e$ with nonzero constant term. A candidate is accepted only when the powers of $Z$ starting at 1 visit all $q-1$ nonzero residues and return to 1. The quotient has exactly $q$ elements because the modulus is monic of degree $e$. The orbit test makes every nonzero residue a unit, proving that the quotient is a field and justifying the logarithm tables. Subtraction is coefficientwise.

For $(x,y)\in\mathbb F_q^2$, `affine` uses distinct forms $x-cy$, appending $y$ for width $q+1$. Any two determine $(x,y)$. This gives $C_2(3)$ and $C_3(4)$ directly, hence also $C_2(4)$ by projection. Taking two arrays of equal width and pairing their entries coordinatewise multiplies the orders, since each two-column problem separates into its two factors. Thus `primary` obtains width $b$ whenever every exact prime-power factor is at least $b-1$. Order one denotes the single constant word used as a filler.

### Twenty-two explicit bases

Nineteen arrays come from the normalized data in `CLASSICAL`, decoded below under [Numerical provenance](#numerical-provenance). The remaining three have short separate descriptions. All 22 receive the full six-column projection test.

**Order 22.** The arrays `ROSIN_R` and `ROSIN_F` are the six starters and five supplementary rows of [C. D. Rosin, arXiv:2611.16299v1, §8.1, pp. 13–14](https://arxiv.org/pdf/2611.16299v1#page=13), with 21 denoting infinity. Use each starter and its first two images under

$$
T(a,b,c,d,e,f)=16(c,a,b,f,d,e)
$$

modulo 21, fixing infinity. Append the supplementary rows. The resulting 23 rows have one infinity in each column. Each of the 15 finite difference lists is a permutation of $\mathbb Z/21\mathbb Z$. The 21 translates give 483 words missing precisely the infinity–infinity pair in every projection. Adding the all-infinity word gives 484 words and four MOLS. [Appendix B](https://arxiv.org/pdf/2611.16299v1#page=37) prints the four squares. The separate [inputs.py](../code/pairs/inputs.py) uses the one-based column order $(6,4,5,3,1,2)$ and replaces each finite entry $x$ of a starter by $x_6-x$ modulo 21. The verifier here develops the original coordinates.

No `layer` record calls for $C_4(22)$. The supplementary reconstruction uses the order-22 array for its projections to $C_2(22)$ and $C_3(22)$ and in the classical induction. The cited classical bounds already suffice for those two inputs.

**Order 46.** The vector $(0,1,3,2,8)$ was found by enumeration for the [standard $V(m,t)$ construction](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/orthogonal_arrays.py#L1993-L2056). Prepend an infinity and work modulo 37. For cyclic distances 1, 2 and 3, the finite forward differences are respectively $(1,2,-1,6)$, $(3,1,5,-8)$ and $(2,7,-2,-7)$. In each list the ninth powers give $\{1,6,31,36\}$. Thus the differences represent the four cosets of the subgroup of ninth roots of unity. Reversing the distances negates the differences. Use each root as multiplier with its own fixed infinity, all six rotations and all 37 finite translations. This supplies every mixed pair and every unequal finite pair once. The 37 constant words supply the finite diagonal. A field array of order nine fills the hole.

**Order 74.** Remove the points $(x,x^2)$ for the seven labels $x=0,\ldots,6$ in the affine plane over $\mathbb F_9$. A vertical line loses at most one point and any other line at most two, by the quadratic equation for intersection. The remaining blocks have sizes 7, 8 or 9. Two distinct surviving points lie on exactly one block. On a block of size $q$ the six field forms $x-cy$ give all constant words at $y=0$. Remove these words, use the others on the block and insert each global constant word once. This [pairwise balanced design construction](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/orthogonal_arrays.py#L2057-L2081) covers each projected pair exactly once.

### Recursive step and finite bound

Let $m\ge5$ and take an eight-column master of order $k$. Replace each symbol in the first six columns by a private group of $m$ ordinary symbols in its column. Select $s$ symbols in column seven and $t$ in column eight, with $1\le s\le k$ and $0\le t\le k$. Each selected symbol supplies one extra point shared by the first six columns. The two sets of extra points are disjoint.

For a master word meeting $e$ selected symbols, use a six-column array of order $m+e$. Choose $e$ words differing in every column. Relabel each column independently to make these words constant on their respective extra points, then remove them. For $e=2$ this is possible because after fixing one word, the number differing from it in all six coordinates is

$$
(m+2)^2-1-6(m+1)=(m+1)(m-3)>0.
$$

Indeed, distinct words agree in at most one coordinate. The one-group case $t=0$ only requires $e=0,1$.

In any two output columns, the corresponding two master columns specify the ordinary pairs. One ordinary column and the relevant selection column specify each mixed pair. The two selection columns specify pairs across the two extra sets, in either orientation. Within each set, distinct extra points never occur together locally, and deleting the constant words removed the diagonal. Fill the sets separately with arrays of orders $s$ and $t$, omitting the empty set. This gives $C_4(mk+s+t)$.

The routine `plan4` proceeds in increasing order. Its eight-column masters have every primary factor at least seven. The local arrays and positive fillers have earlier plans. For instance, $51=7\cdot7+1+1$ uses local orders 7, 8 and 9. The plan counts for $5\le n\le487$, omitting 6 and 10, are

| Primary factors | Explicit bases | Further products | One extra set | Two extra sets | Total |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 235 | 22 | 106 | 43 | 75 | 481 |

With `--expand`, the routines `expand4` and `remove_words` construct the arrays. The final test in `check_large` depends only on the resulting words and the order.

### All larger masters

For $n\ge488$, choose $k$ coprime to 30 in

$$
\left[\frac n8,\frac{n-11}{7}\right].
$$

The interval has length $(n-88)/56>6$. The units $1,7,11,13,17,19,23,29$ modulo 30 have maximum cyclic gap six. An eight-column master of order $k$ is given directly over $\mathbb Z/k\mathbb Z$ by $y$ and $x-cy$ for $0\le c\le6$. Every nonzero difference of two slopes is a unit. Set $m=7$, $s=n-7k$, $t=0$. Then $11\le s\le k<n$. The local orders 7 and 8 are field orders and the filler exists by strong induction. This proves $C_4(n)$ for every $n\ge11$.

The verifier checks the finite plans and the gap inequality. The induction is the mathematical step supplying $C_3(k_j+\ell)$ for every progression and every integer $\ell\ge0$, since $k_j\ge11$. Together with the small cases and column deletion, this accounts for all complete classical inputs. No nonexistence conclusion follows from an order omitted by a construction.

## Numerical provenance

The 19 entries of `CLASSICAL` are normalized numerical representatives derived from the [SageMath small-design database](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py) at commit `6a8ccf05caaac271b2da4cbd3f5403535e0292e6`. The SHA-256 of the [source file](https://raw.githubusercontent.com/sagemath/sage/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py) is `761494ddc5af3a79e16be01df9a03f6c8feda262edf6dd3767d18c40ec5db721`. The database credits Ian Wanless for the order-14 and order-15 squares. The links below identify the immediate sources of the numerical data.

| Order | SageMath entry | Order | SageMath entry |
| ---: | --- | ---: | --- |
| 12 | [`DM_12_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3219-L3256) | 33 | [`DM_33_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3387-L3427) |
| 14 | [`MOLS_14_4`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L164-L205) | 34 | [`QDM_33_6_1_1_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2267-L2308) |
| 15 | [`MOLS_15_4`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L208-L245) | 36 | [`DM_36_9_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3463-L3514) |
| 18 | [`OA_7_18`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L310-L362) | 38 | [`QDM_37_6_1_1_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2311-L2347) |
| 20 | [`QDM_19_6_1_1_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2097-L2129) | 39 | [`DM_39_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3517-L3559) |
| 21 | [`DM_21_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3259-L3292) | 42 | [`QDM_35_7_1_1_7`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2350-L2385) |
| 24 | [`DM_24_8_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3295-L3340) | 44 | [`DM_44_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3562-L3619) |
| 26 | [`QDM_21_6_1_1_5`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2180-L2218) | 48 | [`DM_48_9_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3679-L3726) |
| 28 | [`DM_28_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3343-L3384) | 52 | [`DM_52_6_1`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L3771-L3841) |
| 30 | [`QDM_25_6_1_1_5`](https://github.com/sagemath/sage/blob/6a8ccf05caaac271b2da4cbd3f5403535e0292e6/src/sage/combinat/designs/database.py#L2221-L2264) |  |  |

### Decoding the stored representatives

For moduli $(d_1,\ldots,d_r)$, let $G=\prod_i\mathbb Z/d_i\mathbb Z$ have order $q$. Labels $0,\ldots,q-1$ index group elements lexicographically, last coordinate fastest. Each string is a column of representatives. The first two columns are implicit. Read the remaining columns top to bottom and develop each row by adding a common element of $G$ to every moving entry.

- In the single-orbit case put $s=n-q$. The first column has $n$ zeros followed by $s$ dashes. The second has $0,\ldots,q-1$, then $s$ dashes, then $s$ zeros. In each column the successive dashes stand for the distinct fixed symbols $q,\ldots,n-1$. There are $q+2s$ representatives. When $s>0$, `finish_hole` checks the incomplete projections before filling with an array of order $s\in\{1,5,7\}$.
- At 14 and 18, $n=2q$. A label $bq+x$ keeps its orbit index $b$ and translates its group label $x$. The first column contains $n$ zeros then $n$ copies of $q$. The second runs twice through $0,\ldots,n-1$.
- At 15 only five columns move. The sixth is the zero-based index of the representative, constant on its orbit.

### Relating the data to the source tables

For the difference and quasi-difference matrices, apply the indicated source expansions to obtain their rows before common translation. Retain the first six coordinates when there are more. Use the group labels above. At 24 read the printed four digits in order as residues modulo $(3,2,2,2)$. At 28 and 52 encode $0,1,z,z+1$ by $0,1,2,3$ with $z^2=z+1$. At 48 use the binary polynomial encoding of $\mathbb F_{16}$ with $w^4=w+1$ and the constant coefficient as the low bit. For 18 retain the first six coordinates of the source construction, keeping the binary component as the orbit index and translating the two ternary components.

For 14 and 15 form words in the order row, column, then the four square entries. Index rows and columns from zero and read letters `a,b,...` as $0,1,\ldots$. For 14 the following strings give the old labels in new order, one string per coordinate. Thus the new label of an old symbol is its position in that string.

```text
06543217dcba98
06543217dcba98
0dcba981765432
0dcba981765432
0b867a21934c5d
06a51d428c973b
```

For 15 discard the first square coordinate and negate all five remaining labels modulo 15. The orbit index replaces the discarded coordinate.

Finally permute the six moving coordinates into one-based order $(2,4,5,1,3,6)$, omitting 6 for the five moving coordinates at 15. Subtract the group component of the first moving entry of each word from every moving entry, preserving orbit indices. Retain one representative per translation orbit. Sort lexicographically with dashes after the finite symbols, then suppress the first two columns described above. These normalizations explain the data source. Correctness follows from the projections of the resulting words, independently of the normalization procedure.

## Other premises and scope

The asymmetric switch has one classical companion on its first factor and two on its second. The nine distinct factor orders have the following checks.

- For $q=11,13,17,19,23,29,41$, `field_companion` checks the graph in the paper. For $U$ the nonzero squares and $a,b$ distinct in $U$, let $f(x)=ax$ on $U$ and $bx$ elsewhere. The verifier checks the origin, the permutation property, and spanning over the prime field. Alongside the two projections it uses $y-cx$ for two distinct nonzero slopes $c=(a-vb)/(1-v)$, with $v\in U\setminus\{1,a/b\}$. It checks both restrictions by enumeration.
- For orders 7 and 8, `check_companions` computes all rays and compares every pair in a common row, column or companion symbol class. The entries have a constant first coordinate. At 7 every phase difference on a line runs through all seven residues in the sum. At 8 the code verifies cancellation by equal counts of opposite sixth roots.

For singleton blocks in `layer`, `check_singletons` checks all four classical slopes at 11 and 13, all nonzero local cell differences, and both multipliers of the column index. A separate [exact test](../code/pairs/check_layers.py) evaluates 4,493,179 difference cases by reducing sums of roots of unity modulo cyclotomic polynomials. It covers the singleton parameters of the certificate and selected complete and incomplete examples. It includes a test with an incorrect column multiplier. This checks concrete instances of the general proof.

The routines `patterns`, `check27`, `check32` and `group64` check the cycle identities and small quantum seeds. They use polynomial coefficients for the 215 nontrivial agreement patterns, character differences at 27, exact reduction modulo $X^4-X^2+1$ at 32, and generation, projections and unique sums at 64. The lists `A,B` and the endomorphism at 64 are from [Lv, Zhang and Cao, arXiv:2609.29070v1, Lemma 4.3 and (4.1), p. 9](https://arxiv.org/pdf/2609.29070v1#page=9). The separate [pairs.py](../code/pairs/pairs.py) gives the cell formulas at 27 and 32.

The [cube test](../code/pairs/check_cubes.py) checks the arrangement of residue pairs for 766 moduli through 1,024 and evaluates the three-factor trace for all nonzero row and column differences in eight small fields. Neither these examples nor the separate pairs of orders 27, 32 and 64 are premises of the 1,239 certificate.

For each residue $j$ modulo 120, the certificate supplies a start $N_j=120k_j+h_j$ with $k_j\ge11$. The verifier checks the residue of the filler, its full record when positive, the weight sum, the slot bound and the complete base 120. That base supplies extra zero weights as $k_j$ increases. The largest start is 4,214, so the last possible omission by the progressions is $4214-120=4094$. The verifier checks the 539 orders at least 1,239 but below the start for their own residue. This proves a sufficient cutoff under the manuscript's quantum construction lemmas. The least cutoff remains unknown.
