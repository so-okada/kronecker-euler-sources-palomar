module

public import Mathlib
public import DirectCoprimePositionCheck
public import Integration
public import KroneckerBLMMRTableChecks
public import KroneckerManuscriptCurrentAudit
public import KroneckerManuscriptFixedAxiomAudit
public import StructuredBipartitionsAudit

/-!
# On Douglas’ conjecture for m-Kronecker quivers

The six proofs correspond to Theorems 1.1, 5.12, and 6.9, Claims 1 and 2 of
Theorem 7.82, and Corollary 10.12 in the published manuscript at `726a0b7c`.
The imports include the proofs and manuscript checks for Sections 1–10.
The final three comparisons relate the orbit, analytic, and scheme models
and the stack and height descriptions. Only the six declarations named in
`comparator.json` are Challenge targets.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace PalomarKronecker

/- The quotient and Euler definitions specialize the Kronecker project files
KroneckerFiniteQuiverStableIso, KroneckerRingQuiverFamilies, KroneckerComplexFamilyBridge,
KroneckerCanonicalStableOrbit, KroneckerCanonicalKroneckerModuli, and
KroneckerOrdinarySingularEuler. The two vertices are numbered 0 (source) and 1 (target). -/

namespace Orbit

/-- Section 1. The dimensions of the source and target of K(m) are a and b, respectively. -/
def dim (a b : ℕ) (i : Fin 2) : ℕ := if i = 0 then a else b

/-- Equation (1.1). The weight (b, −a) uses the negative sign convention for stability. -/
def wt (a b : ℕ) (i : Fin 2) : ℤ := if i = 0 then b else -(a : ℤ)

/-- Section 1. A complex representation of K(m) with dimension vector (a, b), given by m
matrices from ℂᵃ to ℂᵇ. -/
abbrev Arrows (m a b : ℕ) := Fin m → Matrix (Fin (dim a b 1)) (Fin (dim a b 0)) ℂ

/-- Equation (1.1). The full weight is zero. For each nonzero proper pair of subspaces
invariant under all m arrows, the inequality b dim U₀ − a dim U₁ < 0 is equivalent to
the manuscript stability inequality. -/
def Stable (m a b : ℕ) (M : Arrows m a b) : Prop :=
  (∑ i, wt a b i * (dim a b i : ℤ)) = 0 ∧
  ∀ U : ∀ i : Fin 2, Submodule ℂ (Fin (dim a b i) → ℂ),
    (∀ j x, x ∈ U 0 → Matrix.toLin' (M j) x ∈ U 1) →
    0 < (∑ i, Module.finrank ℂ (U i)) →
    (∑ i, Module.finrank ℂ (U i)) < (∑ i, dim a b i) →
    (∑ i, wt a b i * (Module.finrank ℂ (U i) : ℤ)) < 0

/-- Section 2.1. The product of the two general linear groups acting at the vertices. -/
abbrev Gauge (a b : ℕ) :=
  ∀ i : Fin 2, (Matrix (Fin (dim a b i)) (Fin (dim a b i)) ℂ)ˣ

/-- Section 2.1. Two points of the given locus are equivalent if one simultaneous change of
bases sends every Mⱼ to g₁ Mⱼ g₀⁻¹. -/
def SameOrbit (m a b : ℕ) (P : Arrows m a b → Prop)
    (M N : {M // P M}) : Prop :=
  ∃ g : Gauge a b, (fun j : Fin m => (g 1).val * M.val j * ((g 0)⁻¹).val) = N.val

/-- Section 2.1. The orbit space of the locus P has the quotient topology induced by the
subspace topology on the locus in the product of complex matrix spaces. -/
def quotientSpace (m a b : ℕ) (P : Arrows m a b → Prop) : TopCat.{0} :=
  letI : TopologicalSpace (Arrows m a b) :=
    inferInstanceAs (TopologicalSpace (Fin m → Fin (dim a b 1) → Fin (dim a b 0) → ℂ))
  TopCat.of (Quot (SameOrbit m a b P))

end Orbit

/-- Section 2.1. The orbit space of stable complex representations. For positive coprime a
and b, this model gives the nonemptiness and ordinary Euler characteristic of the
analytic moduli space. -/
def space (m a b : ℕ) : TopCat.{0} :=
  Orbit.quotientSpace m a b (Orbit.Stable m a b)

/-- Section 2.1. Ordinary rational singular homology in degree n. -/
abbrev Homology (X : TopCat.{0}) (n : ℕ) : ModuleCat ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj X

/-- Section 2.1. The dimension of the nth rational singular homology group when it is
finite-dimensional. -/
def betti (X : TopCat.{0}) (n : ℕ) : ℕ := Module.finrank ℚ (Homology X n)

/-- Section 2.1. Every rational singular homology group is finite-dimensional, and only
finitely many Betti numbers are nonzero. -/
def FiniteHomology (X : TopCat.{0}) : Prop :=
  (∀ n, FiniteDimensional ℚ (Homology X n)) ∧ (Function.support (betti X)).Finite

/-- Section 1 and Section 2.1. The ordinary Euler characteristic Eₘ(a,b) in (1.2), given by
the alternating sum of the rational Betti numbers of the stable orbit space. -/
def euler (m a b : ℕ) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (betti (space m a b) n : ℤ)

/-- The lower endpoint λ₋(m) of the closed slope interval in Theorem 1.1. -/
def lower (m : ℕ) : ℝ := ((m : ℝ) - Real.sqrt ((m : ℝ)^2 - 4))/2

/-- The upper endpoint λ₊(m) of the closed slope interval in Theorem 1.1. -/
def upper (m : ℕ) : ℝ := ((m : ℝ) + Real.sqrt ((m : ℝ)^2 - 4))/2

/-- The domain 𝒜ₘ of Theorem 1.1 consists of positive coprime pairs for which the stable
orbit space is nonempty. -/
def Allowed (m a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a.Coprime b ∧ Nonempty (space m a b)

/-- Equation (1.2). For each ε > 0 the same slope tolerance and height threshold work for
all admissible pairs. At an endpoint, approximating slopes may also lie outside the
closed interval. -/
def JointLimit (m : ℕ) (r L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ a b : ℕ, Allowed m a b →
    N ≤ a → dist ((b : ℝ)/a) r < δ → dist (Real.log (euler m a b : ℝ)/a) L < ε

/-- Definition 10.1. Exchange vertices if needed, take the prescribed number
of steps, then fold the last slope into the fundamental interval. -/
def principal (m : ℕ) (r : ℝ) : ℝ :=
  let t := if 1 ≤ r then r else r⁻¹
  let ratio := (t - lower m) / (upper m - t)
  let n := (⌈Real.log (ratio / upper m) / (2 * Real.log (upper m))⌉ : ℤ).toNat
  let x := KroneckerRealReflectionIterates.orbit m t n
  if x ≤ (m : ℝ)/2 then x else (m : ℝ)-x

/-- Definition 10.11. Two normalized binomial entropy terms at slope s. -/
def entropy (m : ℕ) (s : ℝ) : ℝ :=
  (m : ℝ) * Real.binEntropy (s / m) +
    (m : ℝ) * s * Real.binEntropy (1 / ((m : ℝ) * s))

/-- Theorem 7.82. The ordinary Euler characteristic E₃(a,a+k) viewed as a real number. -/
noncomputable def centralEuler (a k : ℕ) : ℝ := (euler 3 a (a+k) : ℝ)

section GeometryTransfer
open KroneckerCanonicalKroneckerModuli (source target dimension character)
open KroneckerRingQuiverFamilies (toRepresentation)
open KroneckerScopedCanonicalPublishedEuler (family finiteHomology)
open KroneckerCitedGeometry (geometry)

/-- Equation (1.1). The condition on the two vertex subspaces agrees with the stability
predicate for the canonical matrix family. -/
theorem stable_eq (m a b : ℕ) :
    Orbit.Stable m a b =
      fun M => KroneckerFiniteQuiverHom.Stable (character a b)
        (toRepresentation (source m) (target m) (dimension a b) M) := by
  funext M
  apply propext
  constructor
  · intro h
    exact ⟨h.1, fun U => h.2 U.space U.invariant⟩
  · intro h
    exact ⟨h.1, fun U hU => h.2 ⟨U, hU⟩⟩

/-- Section 2.1. The stable orbit space and the canonical quotient agree as topological
spaces. -/
theorem space_eq (m a b : ℕ) : space m a b = (family geometry).space m a b := by
  unfold space
  rw [stable_eq]
  rfl

/-- Section 2.1. The stable orbit space has finite-dimensional rational homology with only
finitely many nonzero Betti numbers. -/
theorem finite_homology (m a b : ℕ) : FiniteHomology (space m a b) := by
  rw [space_eq]
  exact finiteHomology geometry m a b

/-- Equation (1.2). The two orbit space formulations give the same integer Euler
characteristic. -/
theorem euler_eq (m a b : ℕ) :
    euler m a b = KroneckerManuscriptTarget.euler (family geometry) m a b := by
  unfold euler
  rw [space_eq]
  rfl

end GeometryTransfer

section Transfer
open KroneckerScopedCanonicalPublishedEuler (family)
open KroneckerCitedGeometry (geometry)
open KroneckerManuscriptTarget (height slope value)

/-- The admissible pairs of Theorem 1.1 agree with the domain of the canonical family. -/
theorem allowed_iff (m a b : ℕ) :
    Allowed m a b ↔ KroneckerManuscriptTarget.Allowed (family geometry) m a b := by
  unfold Allowed
  rw [space_eq]
  rfl

/-- Equation (1.2). The joint limit over admissible pairs agrees with the limit over the
corresponding subtype. Both formulations allow approximation from either side. -/
theorem joint_iff (m : ℕ) (r L : ℝ) :
    JointLimit m r L ↔ KroneckerLogic.JointLimit
      (height (M := family geometry) (m := m)) slope value r L := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, N, hN⟩ := h ε hε
    refine ⟨δ, hδ, N, ?_⟩
    rintro ⟨⟨a,b⟩, hab⟩ ha hs
    have h' := hN a b ((allowed_iff m a b).mpr hab) ha hs
    rw [euler_eq] at h'
    exact h'
  · intro h ε hε
    obtain ⟨δ, hδ, N, hN⟩ := h ε hε
    refine ⟨δ, hδ, N, ?_⟩
    intro a b hab ha hs
    rw [euler_eq]
    exact hN ⟨(a,b), (allowed_iff m a b).mp hab⟩ ha hs
end Transfer

/-- Theorem 1.1. The joint limit on 𝒜ₘ defines a continuous profile, positive in the
interior and zero at the endpoints. The statement also includes finite homology, Euler
positivity on 𝒜ₘ, the criterion (1.3), and approximation at each slope as in Lemma 6.8. -/
theorem theorem_1_1 (m : ℕ) (hm : 3 ≤ m) :
    (∀ a b, FiniteHomology (space m a b)) ∧
    (∀ a b, Allowed m a b → 0 < euler m a b) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (Nonempty (space m a b) ↔ (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 1)) ∧
    (∀ r ∈ Set.Icc (lower m) (upper m), ∀ δ > 0, ∀ N : ℕ,
      ∃ a b, Allowed m a b ∧ N ≤ a ∧ dist ((b : ℝ)/a) r < δ) ∧
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc (lower m) (upper m)) ∧
      F (lower m) = 0 ∧ F (upper m) = 0 ∧
      (∀ r ∈ Set.Ioo (lower m) (upper m), 0 < F r) ∧
      (∀ r ∈ Set.Icc (lower m) (upper m), 0 ≤ F r ∧ JointLimit m r (F r)) := by
  obtain ⟨hall, hpos, hdom⟩ := KroneckerReadableMain.theorem_1_1
  refine ⟨finite_homology m, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [euler_eq]
    exact hpos m hm a b ((allowed_iff m a b).mp hab)
  · intro a b ha hb hc
    rw [space_eq]
    exact hdom m hm a b ha hb hc
  · intro r hr δ hδ N
    obtain ⟨⟨⟨a,b⟩, hab⟩, ha, hs⟩ :=
      KroneckerReadableMain.slope_approximable m hm r hr δ hδ N
    exact ⟨a, b, (allowed_iff m a b).mpr hab, ha, hs⟩
  · obtain ⟨F, hF, hL, hU, hi, h⟩ := hall m hm
    exact ⟨F, hF, hL, hU, hi, fun r hr =>
      ⟨(h r hr).1, (joint_iff m r _).mpr (h r hr).2⟩⟩

/-- Theorem 6.9. For m ≥ 4 the joint limit exists in ℝ at every irrational slope in (1, m −
2). -/
theorem theorem_6_9 (m : ℕ) (hm : 4 ≤ m) (r : ℝ)
    (hirr : Irrational r) (hr : 1 < r ∧ r < (m - 2 : ℕ)) :
    ∃ L : ℝ, JointLimit m r L := by
  obtain ⟨L, hL⟩ := KroneckerManuscriptLimitStatements.irrational_manuscript m hm r hirr hr
  exact ⟨L, (joint_iff m r L).mpr hL⟩

open Filter
open scoped Topology

/-- Theorem 5.12 and Definition 5.3(2). At a reduced noninteger slope p/q in the stated
range, the logarithmic count per period tends to L. The Euler growth rate is L/q since a
period has q east steps. -/
theorem theorem_5_12 (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (if m = 3 then 2 else m - 2 : ℕ)) :
    ∃ L : ℝ, Tendsto (fun j : ℕ =>
      KroneckerPeriodicLog.periodicLog m
        (KroneckerRationalWordRotation.rationalPeriod p q) j / (j : ℝ)) atTop (𝓝 L) ∧
      JointLimit m ((p : ℝ) / q) (L / q) := by
  refine ⟨KroneckerPeriodicTail.periodicGrowth m
    (KroneckerRationalWordRotation.rationalPeriod p q), ?_, ?_⟩
  · have hub : (↑(if m = 3 then 2 else m - 2 : ℕ) : ℝ) ≤ (↑(m - 1 : ℕ) : ℝ) := by
      exact Nat.cast_le.mpr (KroneckerCurrentMechanicalNotation.Mrun_le_sub_one m hm)
    exact KroneckerPeriodicLimit.periodicLog_limit m hm _
      (KroneckerRationalPeriodAlphabet.rationalPeriod_nonempty p q (by omega))
      (KroneckerRationalPeriodAlphabet.rationalPeriod_legal p q (m - 1)
        hlo.le (le_trans hhi.le hub))
  · apply (joint_iff m _ _).mpr
    exact KroneckerManuscriptLimitStatements.rational_manuscript m p q hm hq hc hlo
      (by simpa only [KroneckerCurrentMechanicalNotation.Mrun] using hhi)

private theorem centralEuler_eq :
    centralEuler = fun a k : ℕ =>
      (KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family KroneckerCitedGeometry.geometry)
        3 a (a+k) : ℝ) := by
  funext a k
  exact congrArg (fun z : ℤ => (z : ℝ)) (euler_eq 3 a (a+k))

/-- Theorem 7.82, Claim 1. For three arrows, one pair of constants in (0, 1] gives the lower
bound for every coprime a and k with k ≥ 2 and a ≥ 100000k. -/
theorem theorem_7_82_finite :
    ∃ C q : ℝ, 0 < C ∧ C ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧
      ∀ a k : ℕ, 2 ≤ k → 100000*k ≤ a → a.Coprime k →
        C * (256/27 : ℝ)^a * ((k : ℝ)/a)^(5/2 : ℝ) * q^(k-1) ≤
          centralEuler a k := by
  rw [centralEuler_eq]
  exact KroneckerCurrentLimitStatements.central_lower_finite

/-- Theorem 7.82, Claim 2. As a tends to infinity and k/a tends to zero, the Euler
characteristic is eventually positive and the extended real lower limit of its logarithm
divided by a is at least log(256/27). The pointwise assumptions start at n = 1. -/
theorem theorem_7_82_limit (a k : ℕ → ℕ)
    (ha_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hk_two : ∀ n : ℕ, 1 ≤ n → 2 ≤ k n)
    (hcoprime : ∀ n : ℕ, 1 ≤ n → (a n).Coprime (k n))
    (ha : Tendsto (fun n => (a n : ℝ)) atTop atTop)
    (hk : Tendsto (fun n => (k n : ℝ) / (a n : ℝ)) atTop (𝓝 0)) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < centralEuler (a n) (k n)) ∧
    (Real.log (256 / 27 : ℝ) : EReal) ≤
      Filter.liminf (fun n =>
        (Real.log (centralEuler (a n) (k n)) / (a n : ℝ) : EReal)) atTop := by
  rw [centralEuler_eq]
  exact KroneckerCurrentLimitStatements.central_lower_sequence
    a k ha_pos hk_two hcoprime ha hk

/-- Corollary 10.12. Every joint limit at an interior slope satisfies the upper bound in
terms of the principal slope of Definition 10.1 and the binomial entropy expression of
Definition 10.11. -/
theorem corollary_10_12 (m : ℕ) (hm : 3 ≤ m) (r L : ℝ)
    (hr : r ∈ Set.Ioo (lower m) (upper m)) (hL : JointLimit m r L) :
    let s := principal m r
    L ≤ entropy m s / Real.sqrt ((m : ℝ)*s - 1 - s^2) *
      Real.sqrt ((upper m - r) * (r - lower m)) := by
  have hm' : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hs : principal m r = KroneckerManuscriptCorollaries.reducedSlope m r := by
    unfold KroneckerManuscriptCorollaries.reducedSlope
    rw [KroneckerReductionWordHelpers.specified_slope m r hm' hr]
    unfold KroneckerRealFundamentalRepresentative.representative
    rw [← KroneckerReductionIndexHelpers.stopping_eq_firstHit m _ hm'
      (KroneckerRealFundamentalRepresentative.orient_interior hm' hr)]
    rfl
  have h := (joint_iff m r L).mp hL
  obtain ⟨x, ha, hx⟩ := KroneckerManuscriptCorollaries.dimension_sequence m hm r
    ⟨hr.1.le, hr.2.le⟩
  have hprof := KroneckerManuscriptCorollaries.profile_joint m hm r ⟨hr.1.le, hr.2.le⟩
  have heq : L = KroneckerManuscriptCorollaries.profile m hm r :=
    tendsto_nhds_unique (KroneckerLogic.jointLimit_sequence _ _ _ h x ha hx)
      (KroneckerLogic.jointLimit_sequence _ _ _ hprof x ha hx)
  dsimp only
  rw [heq, hs]
  exact KroneckerManuscriptCorollaries.profile_entropy_envelope m hm r hr

/-! ## Comparisons with the manuscript -/

/-- Section 2.1. For positive coprime dimensions the orbit space and the
analytic stable image agree on nonemptiness and ordinary Euler characteristic. -/
theorem analytic_comparison (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (Nonempty (space m a b) ↔ Nonempty (Reineke.King.family.space m a b)) ∧
    euler m a b = KroneckerManuscriptTarget.euler Reineke.King.family m a b := by
  rw [space_eq, euler_eq]
  exact Reineke.King.analytic_comparison m a b ha hb hc

section ComplexPoints
open KroneckerAllMPublishedDatum (datum)
open KroneckerOrdinarySingularEuler (Admissible ordinaryEuler)
open Reineke.ProjPoints (stablePoints)

/-- Supplement to Section 2.1. For positive coprime dimensions, stable complex points of
Proj viewed as scheme morphisms over ℂ with the AxiomMath/Weil topology have finite
homology. They agree with the orbit space on nonemptiness and ordinary Euler
characteristic. -/
theorem weil_comparison (m a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (Nonempty (space m a b) ↔ Nonempty (stablePoints (datum m a b))) ∧
    ∃ H : Admissible (stablePoints (datum m a b)),
      euler m a b = ordinaryEuler (stablePoints (datum m a b)) H := by
  rw [space_eq, euler_eq]
  exact Reineke.ProjPoints.weil_comparison m a b ha hb hc
end ComplexPoints

section HeightComparison
open KroneckerPredecessor KroneckerPaperTraceBridge KroneckerPaperConnected

/-- Definitions 2.6, 2.8, 2.10, and 2.12. For grades bounded by m, acceptance with surplus c
is equivalent to the height rule for each vertical edge, the node balance inequalities,
a spanning node, and final balance c + 1. The zero-based horizontal index equals the
greatest eligible boundary. -/
theorem stack_iff_height {E : ℕ → KroneckerStack.Edge} {n m c : ℕ}
    (hlegal : ∀ e ∈ wordList E n, e.grade ≤ m) :
    KroneckerStack.Connected m (wordList E n) c ↔
      (∃ p : Fin n → Fin n,
        ((∀ t ≤ n, 0 ≤ hPrecHeight (sample E n) t) ∧
          ∀ r : Fin n, r.val < n → ¬ IsHorizontal (sample E n) r →
            IsGreatest (heightBoundaries (sample E n) r) (p r).val) ∧
        OwnedBalance (sample E n) p ∧ FullRoot (sample E n) p) ∧
      KroneckerCompatibility.balance E n = (c : ℤ) + 1 := by
  exact KroneckerPaperConnected.stack_iff_height hlegal

end HeightComparison

end PalomarKronecker
end
