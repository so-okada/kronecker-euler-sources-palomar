module

public import KingWalterPositive
public import KroneckerWeistAdjacent
public import KroneckerWeistLocalization
public import KroneckerScopedPublishedAdjacent

@[expose] public section


/-! Sections 7 and 8. Localization, positivity, and the adjacent formula
concern stable representations. For the base quiver, a finite support
on the cover, or a complete bipartite quiver, the orbit space carries
the quotient topology from the stable complex matrices under changes
of basis at the vertices.

KroneckerWeistLocalization proves `weist_localization` in this namespace.
The theorem uses the ordinary Euler characteristic of the stable quotient
and the sum over translation classes on the word cover. It allows arbitrary
representatives and every nonzero dimension vector, including those with
a zero component. For three arrows, the proof in
`WeistLocalization.canonical_localization` starts with zero arrow weights,
restricts to occupied vertices, and applies `WeistLocalization.positive_support`.

The localization and positivity results together supply `Weist G`.
Both proofs are independent of finite enumeration. The adjacent
formula uses the primitive coefficient through finite enumeration.
The three proofs are imported separately.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerPublishedInputBoundary
open KroneckerScopedModuli
open KroneckerApplicationScope
open KroneckerScopedPublishedAdjacent
open scoped BigOperators

/-- The King–Walter bound used in Theorem 1.1 and Lemma 7.80. Under the
stated hypotheses, a nonempty stable orbit space has ordinary Euler
characteristic at least one. This includes the compatible finite
supports on the word cover. -/
theorem king_walter_positive (G : Geometry) :
  ∀ (D : Datum) [Covered D], Acyclic D → Nonzero D → Balanced D →
    Indivisible D → Nonempty (G.space D) → 1 ≤ G.euler D :=
  KingWalterExperiment.king_walter_positive G

/-- Weist, Theorem 6.6, first identity. The Euler characteristic for adjacent
dimensions (a, a + 1) with m ≥ 3 and a ≥ 1. The index a is Weist’s d. -/
theorem weist_adjacent (G : Geometry) (m a : ℕ) :
  3 ≤ m → 0 < a →
    (G.euler (KroneckerAllMPublishedDatum.datum m a (a+1)) : ℝ) =
      (m : ℝ) / (((a : ℝ)+1)*(((m-1 : ℕ) : ℝ)*a+m)) *
        ((((m-1)^2*a+(m-1)*m).choose a : ℕ) : ℝ) :=
  WeistAdjacent.weist_adjacent G m a

theorem localizationAndPositivity (G : Geometry) : Weist G where
  localization := weist_localization G
  positive := king_walter_positive G

theorem adjacent (G : Geometry) : Formula G where
  finite := weist_adjacent G

end KroneckerPublishedInputBoundary
