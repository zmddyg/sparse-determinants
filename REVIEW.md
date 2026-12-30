# Reading the formal proof

The [manuscript](paper/sparse-determinants.pdf) fits on four pages. The [printed Lean statements](checks/statements.txt) make it possible to compare the claims and quantifiers before reading any proof code. The accompanying [replay record](checks/replay.json) is a local execution record, not an external attestation.

## What the statements mean

For a real square matrix indexed by two copies of $\mathrm{Fin}\ n$, [Binary](SparseDet/Definitions.lean) says that each entry equals zero or one. The weight is the sum of all entries. Neither side of the matrix has a degree bound. The affine inequality makes no assumption on the number of ones. The total-budget version needs only $w\le rn$. All logarithms are natural.

| Claim | Formal entry point | What to inspect |
|---|---|---|
| Theorem 1.1, formula (1.2) | [all_densities](SparseDet/Paper.lean) | The parameter is real. The statement uses the actual derivative of $\ell$. Its positivity and formula are in [Parameters](SparseDet/Parameters.lean). |
| Power bound and actual mean | [total_budget and mean_density](SparseDet/Paper.lean) | The power form writes out $r^2-r+1$. For the mean, set $r=w/n$ when this is at least three. |
| Equality, both directions | [equality_iff_designs and budget_equality_iff](SparseDet/Paper.lean) | The former specifies [isolated incidence designs](SparseDet/Incidence.lean). The latter uses the equivalent column description. [PlaneEquality](SparseDet/PlaneEquality.lean) proves attainment from those conditions. |
| Stability | [stability](SparseDet/Paper.lean) | For each integer $q\ge3$, a single positive constant is chosen before the order and the matrix. The [outside count](SparseDet/Loss.lean) includes the entire exceptional component. |
| Corollary 1.2 | [inverse_denominator](SparseDet/Denominator.lean) | [IsLeastDen](SparseDet/DenDefs.lean) uses the least positive integer clearing every entry. This corollary requires nonsingularity. |
| Explicit witnesses | [field_sharp and exact_614](SparseDet/Sharpness.lean) | A [finite-field model](SparseDet/FieldPlane.lean) and [disjoint copies](SparseDet/Copies.lean) prove attainment. The 614-dimensional example uses the ordinary matrix determinant and an explicit set of values. |

In the equality statement a block containing column $j$ must consist precisely of the columns sharing a row with $j$. Its row set is unique. Different blocks are disjoint on both sides. Every pair of points determines exactly one line and every pair of lines has exactly one common point. Thus the isolated design formulation is the incidence description of a direct sum up to independent row and column permutations. The code uses this description directly. It does not construct permutation matrices or invoke a separate library type for projective planes. For $n=0$ the determinant is one and the family of components is empty.

## Where the two proofs differ

The paper uses an improper integral and a resolvent expansion. [Pointwise](SparseDet/Pointwise.lean) first completes squares in a real orthogonal eigenbasis. [Comparison](SparseDet/Comparison.lean) then compares derivatives along $a+t(z-a)$ on the compact interval $[0,1]$. The scalar quotient named $f$ is used only above $a$. At the spectral value $z=a$ Lean uses the logarithmic remainder directly. No continuous extension of the quotient at $a$ is needed.

There are two deliberate relaxations in the lower bound for the loss in $2\log|\det C|$. The formal proof uses the positive coefficient

$$
\mu_0=\frac{3}{2(r+2)}-\frac{3r-2}{6(r-1)^2}
$$

in place of the paper's $\mu$. It retains the following part of the energy, with ordered pairs and $R=r^2$.

$$
\frac{1}{6aR^2}\sum_{j,k\,:\,b_j=b_k=r} M_{jk}
  \lVert H e_j-H e_k\rVert_2^2.
$$

[Flow](SparseDet/Flow.lean) bounds the moving denominators by $R$ on these pairs. [BadMass](SparseDet/BadMass.lean), [LocalPlane](SparseDet/LocalPlane.lean) and [Counting](SparseDet/Counting.lean) turn this weaker loss into a positive uniform penalty per exceptional column. See [Bound](SparseDet/Bound.lean) for the quantifiers on the constant.

## What verification does and does not establish

The proof concerns the determinant note, including its inverse-denominator corollary. The other results in the longer fractional-covers manuscript are outside this formalization. The in-repository checks do not prove priority, verify the historical literature, establish authorship or constitute peer review. Generative AI produced the mathematical derivation, code and drafting. Independent human review is pending.

[Tripodo's Theorem 1](https://hexagonmath.org/pdf/2610.00457v2#page=2) gives the affine bound at integer densities 3 through 14. The paper [mentions a separate proof at 16](https://hexagonmath.org/pdf/2610.00457v2#page=10). [Iyer's spectral lemma](https://github.com/srijitiyer/sparse-01-permanent-determinant/blob/339f9eeff2d9c8860a51b0699fbeb9ae006ec325/paper/main.tex#L205-L213) covers integer degrees under two-sided regularity. No claim of priority follows from a machine check.
