# On Douglas’ conjecture for $m$-Kronecker quivers

So Okada · [Preprint, version 2](https://arxiv.org/abs/2611.04862v2) · [Source snapshot](https://github.com/so-okada/kronecker-euler-sources/tree/726a0b7c766465478be05d4c2ce513de47a5f468)

The [manuscript PDF](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.pdf) and
[TeX source](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex) in `kronecker-euler-sources`
at commit `726a0b7c` give the statements and numbering for this project.
Page references follow the 219-page PDF at that commit. [arXiv v2](https://arxiv.org/pdf/2611.04862v2) has 218 pages.
Each heading below links to the corresponding TeX statement.

How fast can the Euler characteristic of a stable quiver moduli space grow
when the dimensions at both vertices increase? Theorem 1.1 identifies a
continuous exponential growth rate. It applies along every admissible
sequence approaching a given slope.

## The geometric input

Fix an integer $m\ge 3$. A representation consists of $m$ complex matrices
$M_j:\mathbb C^a\to\mathbb C^b$. A pair of subspaces $(U,V)$ defines a
subrepresentation if $M_j(U)\subseteq V$ for every $j$. Stability requires
$a\dim V-b\dim U>0$ for every nonzero proper subrepresentation. Lean
writes the equivalent inequality $b\dim U-a\dim V<0$.

The space $X_m(a,b)$ is the stable locus modulo simultaneous changes
of bases $M_j\mapsto g_1M_jg_0^{-1}$, with the quotient topology.
The six statements use the orbit space directly. For positive coprime
$a,b$, Section 2.1 of the preprint identifies it with the analytic moduli
space. In Lean, [`Reineke.King.familyPresentation`](KroneckerReinekePresentedFamily.lean)
presents the analytic stable image as a quotient with the same orbits as
fibers. [`Presentation.comparison`](KroneckerPublishedModuli.lean) gives the
homeomorphism. [`PalomarKronecker.analytic_comparison`](Solution.lean) proves
that the two spaces agree on nonemptiness and ordinary Euler characteristic.

One can also describe the complex points of King's projective scheme
as morphisms from $\mathrm{Spec}(\mathbb{C})$ over $\mathbb C$.
We equip these points with the analytic topology from
[AxiomMath/Weil](credits/axiommath-weil/PROVENANCE.md).
The homeomorphism [`Reineke.ProjPoints.stableEquiv`](KroneckerReinekeWeilStableBundle.lean)
identifies the stable locus in this space with the analytic stable image.
For positive coprime $a,b$, [`PalomarKronecker.weil_comparison`](Solution.lean)
proves that this locus has finite homology and agrees with $X_m(a,b)$
on nonemptiness and ordinary Euler characteristic.

With ordinary rational singular homology, put

$$
E_m(a,b)=\sum_{n\ge 0}(-1)^n\dim_{\mathbb Q} H_n(X_m(a,b);\mathbb Q).
$$

The finite homology condition requires finite dimension in each degree
and finite support of the Betti numbers. The dimensions in the joint
limit are positive coprime pairs with $X_m(a,b)\ne\emptyset$. For such
pairs $E_m(a,b)>0$, so the logarithm has its ordinary meaning. Among
positive coprime pairs, nonemptiness is equivalent to
$a^2+b^2-mab\le 1$ by (1.3) of the preprint.

## The results

**[Theorem 1.1](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L104).** Let $L=(m-\sqrt{m^2-4})/2$ and $U=(m+\sqrt{m^2-4})/2$.
For every $r\in[L,U]$ the joint limit

$$
F_m(r)=\lim_{\substack{a\to\infty,\ b/a\to r\\
(a,b)\ \mathrm{admissible}}}\frac{\log E_m(a,b)}{a}
$$

exists. The function is continuous on $[L,U]$, positive on $(L,U)$,
and zero at $L$ and $U$. Lean uses a function on $\mathbb R$ and
constrains its restriction to this interval. Every slope in the interval can be approximated by admissible pairs
with arbitrarily large first dimension. At an endpoint the approximating
slopes may lie outside the interval. See [Weist, Conjecture 6.1](https://arxiv.org/pdf/0903.5442v2#page=31) for Douglas' conjecture (and also [[14]](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2012.02.008/)).

Locally at
a finite slope, $a+b=a(1+b/a)$ and $1+b/a$ is bounded above and at
least one. Thus the source dimension and the sum of the dimensions
give equivalent thresholds.

**[Theorem 5.12](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L6349).** Let $p,q$ be coprime positive integers with $q\ge2$.
Assume $1<p/q<2$ if $m=3$ and $1<p/q<m-2$ if $m\ge4$. A period
$W$ consists of the $q$ run lengths
$\lfloor ip/q\rfloor-\lfloor(i-1)p/q\rfloor$ for $1\le i\le q$.
Write $A_j$ for the number of connected colored gradings of surplus
zero on $j$ copies of $W$ as in Section 2 of the preprint. Then

$$
F_m(p/q)=\frac1q\lim_{j\to\infty}\frac{\log A_j}{j}
        =\frac1q\sup_{j\ge1}\frac{\log A_j}{j+2}.
$$

The formal statement asks for the periodic limit and the joint limit
together. The proof takes the shifted supremum in Proposition 3.15,
Claim 2, with $n=j+2$, as its witness for growth per period. Dividing by
$q$ changes growth per period to growth per unit of source dimension.

The Challenge counts colorings by a stack. At each north step the stack
selects the last east step with unused capacity. By Lemma 2.9, Claims 3
and 4, this greedy rule is equivalent to the height formula in Definition 2.8.
[`validThrough_iff_height`](KroneckerPrecursorHeight.lean) proves the
equivalence on every prefix. In zero-based indices the selected east step
has index equal to the greatest eligible boundary.
[`PalomarKronecker.stack_iff_height`](Solution.lean) combines this rule
with the node balance conditions, the spanning node, and the prescribed
surplus in Definition 2.12. Grades above $m$ admit no colors.
[`connectedCount_eq_bounded`](KroneckerNaturalPathGradings.lean) and
[`connectedCount_eq_pathCount`](KroneckerPaperPathGradings.lean) identify
the count of colored gradings with the stack count, including each label.

**[Theorem 6.9](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L6930).** If $m\ge4$ and $1<r<m-2$ is irrational, the joint
limit exists in $\mathbb R$. The statement imposes no restriction on
the side from which the admissible slopes approach $r$.

**[Theorem 7.82, Claim 1](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L12400).** Set $\Xi=256/27$. There exist $c,q\in(0,1]$
independent of $a,k$ such that, for $k\ge2$, $a\ge100000k$, and
$\gcd(a,k)=1$,

$$
E_3(a,a+k)\ge c\,\Xi^a(k/a)^{5/2}q^{k-1}.
$$

The inequalities force both integer variables to be positive, so Lean
uses natural numbers.

**[Theorem 7.82, Claim 2](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L12410).** Suppose $a_n,k_n$ are positive integers for
$n\ge1$, with $k_n\ge2$, $\gcd(a_n,k_n)=1$, $a_n\to\infty$, and
$k_n/a_n\to0$. Then $E_3(a_n,a_n+k_n)>0$ eventually and

$$
\liminf_{n\to\infty}\frac{\log E_3(a_n,a_n+k_n)}{a_n}
\ge \log\Xi.
$$

The liminf takes values in the extended reals. The sequences in Lean
can have arbitrary values at index zero.

**[Corollary 10.12](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L15661).** Let $L<r<U$ and let $s$ be the principal slope
from Definition 10.1. To obtain $s$, start with $t=\max(r,1/r)$,
apply $x\mapsto1/(m-x)$ exactly

$$
N=\max\left(0,\left\lceil
\frac{\log((t-L)/((U-t)U))}{2\log U}\right\rceil\right)
$$

times, and replace the result $x$ by $m-x$ if $x>m/2$. This gives
$1\le s\le m/2$. With $H(x)=-x\log x-(1-x)\log(1-x)$, the bound is

$$
F_m(r)\le\frac{mH(s/m)+msH(1/(ms))}{\sqrt{ms-1-s^2}}
          \sqrt{(U-r)(r-L)}.
$$

## Manuscript coverage

The six declarations in [comparator.json](comparator.json) specify five numbered
results. Theorem 7.82 has separate targets for its two claims. The proof library
also supplies results used throughout Sections 1–10.

| Manuscript items | Count | Where to look |
| --- | ---: | --- |
| Theorems, propositions, lemmas, and corollaries | 119 | [Declarations by manuscript item](CurrentManuscriptCheck.lean), [supporting proof steps](CurrentManuscriptProofStepsCheck.lean), and [additional declaration checks](KroneckerManuscriptCurrentAudit.lean) |
| Definitions | 83 | The defining declarations and their docstrings, including [Definition 6.3](KroneckerFloorStability.lean) via Mathlib’s `Int.fract` |
| Examples | 11 | [Example proofs and checks](KroneckerManuscriptExampleAudit.lean) |

`CurrentManuscriptCheck.lean` has a heading for each of the 213 items. Some
headings point to checks in `KroneckerManuscriptCurrentAudit.lean`. A single
claim can require several declarations, as the following examples illustrate.

**[Lemma 4.2, Claim 1(c)](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L3944).**
[`descending`](KroneckerInsertionPrecursorHelpers.lean#L266) enumerates the active indices by reversing
the increasing enumeration. The lemmas `descending_mem`, `descending_antitone`,
and `descending_covers` give membership, strict decrease, and coverage.
For uniqueness, reverse the indices of any strictly decreasing enumeration.
The resulting order embedding into the same finite ordered set is unique by
[Mathlib’s `Finset.orderEmbOfFin_unique`](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Sort.lean#L271).
Reversing the indices back proves uniqueness. This last specialization is implicit.

**[Lemma 7.79, Claims 1 and 2](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L11967).**
[`fixed_localization_sum`](KroneckerArbitraryCoverLocalization.lean#L122) sums over the deck classes
with stable representatives. The set of these classes is finite by
[`stableClasses_finite`](KroneckerUniversalCoverStableIndex.lean#L189).
By [`hasStable_iff`](KroneckerManuscriptCoverStableCoordinates.lean#L38) and
[`nonempty_iff`](KroneckerCanonicalSupportOrbit.lean#L28), every other class has an empty moduli
space. Its Euler characteristic vanishes by
[`ordinaryEuler_empty`](KroneckerEmptySingularEuler.lean#L50). Including those zero terms gives the
sum over all classes printed in Claim 1. The displayed Lean equality uses
the finite index set.

For the run-slope interval in [Lemma 10.8](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L15378),
[`upsilon_joint`](KroneckerManuscriptProofDetails.lean#L279) specializes the joint limit of the profile
to $[1,2)$ for $m=3$ and $[1,m-2]$ for $m\ge 4$.

## Supplementary proofs

**[Lemma 4.5](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L4469), Claims 1 and 2, p. 60.**
Let `p` be the h-precursor for a grading `g` and let `v` be a vertical edge.
After deleting `v` and lowering the grade of `p v` by one,
[`KroneckerPrecursorDeletion.deleted_precursor`](KroneckerGeometricInsertionPrecursor.lean#L366)
gives an h-precursor `q` on the deleted path. For each surviving vertical
edge `w`, equation (4.14) reads `q (tauV v w) = tauH v (p w.val)`.
[`geometric_erasure`](KroneckerPrecursorDeletion.lean) proves the result in
compressed indices, and [`reindex_precursor`](KroneckerInsertionOccurrenceAssembly.lean)
transports it to the geometric edges.

**[Lemma 6.4](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L6515), Claims 1 and 2, pp. 87–88.**
Let $p,q$ be positive coprime integers, let $w,\sigma$ be real, and assume
$|\sigma-p/q|<2/q^2$. For the fractional parts of $w+j\sigma$ with $0\le j<q$,
[`ordered_gaps`](KroneckerFractionalPartEstimates.lean#L166) bounds every gap
in cyclic order by $5/q$, including the gap from $x_q$ to $x_1+1$.
For $0<\eta<1/4$, [`near_integer_count`](KroneckerFractionalPartEstimates.lean#L220)
bounds the number of indices with fractional part in
$[0,2\eta]\cup[1-2\eta,1)$ by $4\eta q+10$. The Lean count holds for every
$\eta\ge 0$. Neither result requires a separate spacing hypothesis.

**[Lemma 6.6](https://github.com/so-okada/kronecker-euler-sources/blob/726a0b7c766465478be05d4c2ce513de47a5f468/manuscript/kronecker-entropy.tex#L6707), p. 91.**
For irrational $r>1$ and $0<\eta<1/4$,
[`KroneckerManuscriptApproximation.irrational_approximation`](KroneckerManuscriptReconstruction.lean#L22)
gives positive coprime $p,q$ satisfying both inequalities in (6.1).

$$
q>20/\eta,\qquad |r-p/q|<1/q^2.
$$

The Lean proof uses Mathlib’s infinitude of reduced approximants and
derives the denominator threshold by a finiteness argument.

## Checking the Lean statements

The [Challenge](Challenge.lean) imports only Mathlib. Its six intentionally
unproved statements specify the targets listed in [comparator.json](comparator.json).
The [Solution](Solution.lean) supplies their proofs. In particular,
`PalomarKronecker.space_eq` identifies the quotient topologies and
`PalomarKronecker.euler_eq` identifies the Euler characteristics. The upper
bound applies to any joint limit at the given slope by uniqueness.

From the `lean/` directory, with the pinned Lean 4.37.0 toolchain, run

```sh
lake exe cache get
lake build Challenge
lake build Solution
```

The two builds are independent. Building Solution compiles the entire
proof library, including the supporting checks. The commands do not run
Comparator. The command `#check` reports the elaborated type of a declaration.
The command `#print axioms` reports its axiom dependencies. Assessing coverage
also requires comparing the hypotheses, definitions, and conclusions with the
manuscript, including the identifications above.

## Scope and credits

The selected results exclude the log-concavity conjecture in Section 11.
The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The Lean code developed for this project uses the Apache-2.0 license.
The [source inventory](origins.json) records the input paths and SHA-256
digests for all 2,190 modules. The author's development includes additional
proofs and checks beyond the published source snapshot. References follow
the 219-page published manuscript. The module headers, imports, and declaration
visibility allow the files to share definitions under Lean's module system. The cylinder chart in `CADProjection.lean` uses
the coordinate identities from Tau Ceti. The proofs in
`KroneckerSchofieldStable.lean`, `KroneckerReinekeRankAvoidance.lean`,
and `KroneckerReinekeTailAvoidance.lean` make the required instances of
completeness or properness explicit using finite dimensionality.
The source package includes modules from [AxiomMath/Weil](credits/axiommath-weil/PROVENANCE.md),
[Tau Ceti](credits/tauceti/PROVENANCE.md),
and [DifferentialGeometry](credits/differential-geometry/PROVENANCE.md).
Third-party sources retain their own terms and attribution.

The author formulated the initial questions, conducted the mathematical
discussions, prepared the manuscript, and organized the Lean
formalizations, using ChatGPT 6.x Astra and Claude Fable 5.x with MathBox,
as well as the third-party Lean modules mentioned above.
The author is responsible for the mathematical content and the
presentation of this work.

[The project metadata](formalization.yaml) lists the mathematical sources,
describes how the Palomar package was prepared, and records the review status.
