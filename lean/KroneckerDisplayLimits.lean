module

public import KroneckerCanonicalClaimDetails
public import KroneckerCurrentLimitStatements
public import KroneckerExplicitFiniteBound
public import KroneckerGeometricCounts
public import KroneckerManuscriptCorollaries
public import KroneckerManuscriptCurrentNotation
public import KroneckerManuscriptMarkedClasses

@[expose] public section


/-! Supplementary calculations for the manuscript. The canonical family here is
the stable orbit quotient. All dimensions in the limit statements belong to the
actual admissible domain. The last section concerns the denominators only. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerDisplayLimits
open Filter KroneckerManuscriptTarget KroneckerManuscriptCorollaries
open KroneckerScopedCanonicalPublishedEuler KroneckerReadableMain KroneckerEndpointRoots
open KroneckerManuscriptCanonicalFrame KroneckerMechanicalWords
open KroneckerPaperPathGradings KroneckerPaperPaths
open scoped Topology

/-- The two vertices and the arrows from source to target. -/
-- Published TeX, line 65
theorem quiver (m : ℕ) :
    Fintype.card (Fin 2) = 2 ∧ Fintype.card (Fin m) = m ∧
      ∀ i : Fin m, KroneckerCanonicalKroneckerModuli.source m i = 0 ∧
        KroneckerCanonicalKroneckerModuli.target m i = 1 :=
  ⟨Fintype.card_fin 2, Fintype.card_fin m, fun _ => ⟨rfl, rfl⟩⟩

/-- The quotient character is negative exactly when av − bu is positive. -/
-- Published TeX, line 84
theorem character_sign (a b : ℕ) (u v : ℤ) :
    KroneckerCanonicalKroneckerModuli.character a b 0 * u +
        KroneckerCanonicalKroneckerModuli.character a b 1 * v < 0 ↔
      (a : ℤ) * v - (b : ℤ) * u > 0 := by
  change (b : ℤ) * u + -(a : ℤ) * v < 0 ↔ _
  constructor <;> intro h <;> linarith

/-- The admissible pairs are the positive coprime pairs with a² + b² − mab ≤ 1. -/
-- Published TeX, line 119
theorem domain (m : ℕ) (hm : 3 ≤ m) (a b : ℕ) :
    Allowed (family geometry) m a b ↔ 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 1 := by
  constructor
  · rintro ⟨ha,hb,hc,h⟩
    exact ⟨ha,hb,hc,(nonempty_domain m hm a b ha hb hc).mp h⟩
  · rintro ⟨ha,hb,hc,h⟩
    exact ⟨ha,hb,hc,(nonempty_domain m hm a b ha hb hc).mpr h⟩

/-- All three assertions refer to the same real profile. -/
-- Published TeX, line 107
theorem boundary (m : ℕ) (hm : 3 ≤ m) :
    profile m hm (lowerRoot m) = 0 ∧ profile m hm (upperRoot m) = 0 ∧
      ∀ r ∈ interior m, 0 < profile m hm r :=
  ⟨KroneckerScopedDeleteMainAssembly.lower geometry localization adjacent counting m hm,
   KroneckerScopedDeleteMainAssembly.upper geometry localization adjacent counting m hm,
   profile_positive m hm⟩

/-- The strict positive threshold and absolute values in the paper. -/
-- Published TeX, line 126
theorem threshold_iff {X : Type*} (a : X → ℕ) (s f : X → ℝ) (r L : ℝ) :
    KroneckerLogic.JointLimit a s f r L ↔
    ∀ ε > 0, ∃ δ > 0, ∃ A : ℕ, 0 < A ∧
      ∀ x, A < a x → |s x - r| < δ → |f x - L| < ε := by
  constructor
  · intro h ε he
    obtain ⟨δ, hd, N, hN⟩ := h ε he
    refine ⟨δ, hd, N+1, by omega, ?_⟩
    intro x hx hs
    rw [← Real.dist_eq] at hs ⊢
    exact hN x (by omega) hs
  · intro h ε he
    obtain ⟨δ, hd, A, _, hA⟩ := h ε he
    refine ⟨δ, hd, A+1, ?_⟩
    intro x hx hs
    rw [Real.dist_eq] at hs ⊢
    exact hA x (by omega) hs

-- Published TeX, line 126
theorem main_neighborhood (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : r ∈ interval m) :
    ∀ ε > 0, ∃ δ > 0, ∃ A : ℕ, 0 < A ∧
      ∀ x : Dimension (family geometry) m, A < height x →
        |slope x - r| < δ → |value x - profile m hm r| < ε :=
  (threshold_iff _ _ _ _ _).mp (profile_joint m hm r hr)

/-- The two vanishing terms at an endpoint, including the positive part. -/
-- Published TeX, line 15622
theorem endpoint_terms (m : ℕ) (r : ℝ) (hr : (m : ℝ)*r-1-r^2 = 0)
    (x : ℕ → Dimension (family geometry) m)
    (ha : Tendsto (fun n => height (x n)) atTop atTop)
    (hs : Tendsto (fun n => slope (x n)) atTop (𝓝 r)) :
    Tendsto (fun n => max ((m : ℝ)*slope (x n)-1-slope (x n)^2) 0) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log ((2 : ℝ)^m / m) / (height (x n) : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (m : ℝ)*slope (x n)-1-slope (x n)^2) atTop (𝓝 0) := by
    simpa only [hr] using ((hs.const_mul (m : ℝ)).sub_const 1).sub (hs.pow 2)
  exact ⟨by simpa using h.max (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)),
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ha)⟩

/-- The normalized values tend to zero as the heights diverge and the slopes approach an endpoint. -/
-- Published TeX, line 15629
theorem endpoint_limit (m : ℕ) (hm : 3 ≤ m) (r : ℝ) (hr : (m : ℝ)*r-1-r^2 = 0)
    (x : ℕ → Dimension (family geometry) m)
    (ha : Tendsto (fun n => height (x n)) atTop atTop)
    (hs : Tendsto (fun n => slope (x n)) atTop (𝓝 r)) :
    Tendsto (fun n => value (x n)) atTop (𝓝 0) := by
  exact KroneckerLogic.endpoint_squeeze m r
    ((m : ℝ) * Real.log (2) * Real.sqrt (((m : ℝ)+2)/((m : ℝ)-2)))
    (Real.log ((2 : ℝ)^m / m)) (tendsto_natCast_atTop_atTop.comp ha) hs hr
    (Eventually.of_forall fun n => KroneckerExplicitFiniteBound.finite_endpoint m hm (x n))

-- Published TeX, line 15879
theorem adjacent_limit (m : ℕ) (hm : 3 ≤ m) :
    Tendsto (fun n => value (adjacentDimension m hm n)) atTop (𝓝 (profile m hm 1)) := by
  have h : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  exact KroneckerLogic.jointLimit_sequence _ _ _
    (profile_joint m hm 1 ⟨(lowerRoot_lt_one h).le, (one_lt_upperRoot h).le⟩)
    (adjacentDimension m hm) (adjacentDimension_height m hm) (adjacentDimension_slope m hm)

open KroneckerCurrentMechanicalNotation KroneckerManuscriptCurrentNotation
/-- The one-based rational run length is a floor difference bounded by ⌈p/q⌉ ≤ m − 1. -/
-- Published TeX, line 5611
theorem rational_ceiling (m p q i : ℕ) (hm : 3 ≤ m) (hi : 1 ≤ i)
    (hs : 1 < (p : ℝ)/q) (hb : (p : ℝ)/q < Mrun m) :
    (RatRunLen p q i : ℤ) = ⌊(i : ℝ) * ((p : ℝ)/q)⌋ - ⌊((i-1 : ℕ) : ℝ) * ((p : ℝ)/q)⌋ ∧
    (RatRunLen p q i : ℤ) ≤ ⌈(p : ℝ)/q⌉ ∧ ⌈(p : ℝ)/q⌉ ≤ (Mrun m : ℤ) ∧
    Mrun m ≤ m - 1 := by
  refine ⟨?_, ?_, Int.ceil_le.mpr (by simpa using hb.le), Mrun_le_sub_one m hm⟩
  · simpa only [RatRunLen, zero_add] using MechRunLen_formula ((p : ℝ)/q) 0 i hs.le hi
  · rw [RatRunLen, MechRunLen, natRun_cast _ _ _ (by linarith),
      KroneckerMechanicalBounds.mechanical_run_increment]
    exact (KroneckerMechanicalBounds.floor_increment_integer_bounds _ _ 1 _
      (by simpa using hs.le) (Int.le_ceil _)).2

section MarkedLimits
set_option maxHeartbeats 1200000
open KroneckerManuscriptMarkedCounts KroneckerAffineNaturalLimits
open KroneckerQuarticBinomialLog KroneckerSlotBinomialComparison

local notation "Ξ₀" => (256/27 : ℝ)
local notation "L₀" => Real.sqrt (2/(3*Real.pi))
local notation "L₁" => (Ξ₀/3 * L₀)
local notation "L₂" => ((32/27 : ℝ) * L₀)

/-- The normalized binomial coefficient common to the two marked counts.
The logarithmic identity retains all three Stirling remainders. -/
-- Published TeX, line 10175
theorem quartic_normalized_limit :
    Tendsto (fun j : ℕ => ((4*j).choose j : ℝ) / Ξ₀^j * Real.sqrt j) atTop (𝓝 L₀) := by
  have hs : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have h4 : Tendsto (fun j => Real.log (Stirling.stirlingSeq (4*j))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [Function.comp_def, Nat.add_zero] using hs.comp (affine_nat_atTop 4 0 (by decide))
  have h3 : Tendsto (fun j => Real.log (Stirling.stirlingSeq (3*j))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [Function.comp_def, Nat.add_zero] using hs.comp (affine_nat_atTop 3 0 (by decide))
  have hL : Real.log (Real.sqrt Real.pi) - Real.log (Real.sqrt Real.pi) -
      Real.log (Real.sqrt Real.pi) + (Real.log (2) - Real.log (3))/2 = Real.log L₀ := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_sqrt (by positivity),
      Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']
    ring
  have h := ((h4.sub hs).sub h3).add_const ((Real.log (2) - Real.log (3))/2)
  rw [hL] at h
  have he := (Real.continuous_exp.tendsto _).comp h
  rw [Real.exp_log (by positivity)] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hc : (0 : ℝ) < (4*j).choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ 4*j)
  have hp : 0 < ((4*j).choose j : ℝ) / Ξ₀^j * Real.sqrt j := by positivity
  change Real.exp (Real.log (Stirling.stirlingSeq (4*j)) - Real.log (Stirling.stirlingSeq j) -
    Real.log (Stirling.stirlingSeq (3*j)) + (Real.log (2) - Real.log (3))/2) =
      ((4*j).choose j : ℝ) / Ξ₀^j * Real.sqrt j
  rw [← Real.exp_log hp]
  apply congrArg Real.exp
  rw [Real.log_mul (show ((4*j).choose j : ℝ) / Ξ₀^j ≠ 0 by positivity) (by positivity),
    Real.log_div hc.ne' (by positivity),
    Real.log_pow, Real.log_sqrt hjR.le, quartic_binomial_log_identity j hj]
  ring

/-- The single-mark limit of Lemma 7.53 uses the binomial coefficient at j+1. -/
-- Published TeX, lines 10175, 10184
theorem single_mark_limit (d : Fin 3) :
    Tendsto (fun j : ℕ => (MarkCount j (fun _ : Fin 1 => d) : ℝ) / Ξ₀^j *
      (j : ℝ)^(3/2 : ℝ)) atTop (𝓝 L₁) := by
  have h3 : Tendsto (fun j : ℕ => (3*(j : ℝ)+4)/j) atTop (𝓝 (3 : ℝ)) := by
    simpa using affine_nat_ratio 3 4
  have h1 : Tendsto (fun j : ℕ => ((j : ℝ)+1)/j) atTop (𝓝 (1 : ℝ)) := by
    simpa using affine_nat_ratio 1 1
  have hf := ((tendsto_const_nhds (x := Ξ₀)).div h3 (by norm_num)).div h1.sqrt (by simp)
  rw [Real.sqrt_one, div_one] at hf
  change Tendsto (fun j : ℕ => Ξ₀ / ((3*(j : ℝ)+4)/j) / Real.sqrt (((j : ℝ)+1)/j))
    atTop (𝓝 (Ξ₀/3)) at hf
  apply (hf.mul (quartic_normalized_limit.comp (tendsto_add_atTop_nat 1))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hp : (P j d : ℝ) = ((4*j+4).choose (j+1) : ℝ)/(3*j+4) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (P_formula j d)
    simpa only [Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h
  simp only [Function.comp_apply, MarkCount_one_eq_P, hp, Nat.cast_add, Nat.cast_one]
  rw [show 4*(j+1)=4*j+4 by omega, pow_succ, Real.sqrt_div (by positivity),
    show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hjR, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp

/-- The exact factor multiplying the unshifted binomial in the same-color count. -/
-- Published TeX, line 10175
theorem equal_mark_factor (j : ℕ) (hj : 0 < j) (d : Fin 3) :
    (MarkCount j (fun _ : Fin 2 => d) : ℝ) =
      (2 * ((4*(j : ℝ)+2)/j) * ((4*(j : ℝ)+1)/j) /
        (((3*(j : ℝ)+3)/j) * ((3*(j : ℝ)+2)/j) * ((3*(j : ℝ)+1)/j))) *
      ((4*j).choose j : ℝ) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have h := shifted_pair_binomial_identity (j-1)
  rw [show 4*(j-1)+6=4*j+2 by omega, show 4*(j-1)+4=4*j by omega,
    Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one] at h
  have hr : 2 * ((4*(j : ℝ)+2)/j) * ((4*(j : ℝ)+1)/j) /
      (((3*(j : ℝ)+3)/j) * ((3*(j : ℝ)+2)/j) * ((3*(j : ℝ)+1)/j)) =
      2*(4*(j : ℝ)+2)*(4*j+1)*j / ((3*j+3)*(3*j+2)*(3*j+1)) := by
    field_simp
  rw [MarkCount_two_eq_Qeq, Qeq_formula j hj d, Nat.cast_mul, Nat.cast_ofNat, hr, div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination 2*h

/-- The two marks in the second limit of Lemma 7.53 are ordered, distinct
and of the same prescribed color. -/
-- Published TeX, lines 10175, 10184
theorem equal_mark_limit (d : Fin 3) :
    Tendsto (fun j : ℕ => (MarkCount j (fun _ : Fin 2 => d) : ℝ) / Ξ₀^j *
      (j : ℝ)^(1/2 : ℝ)) atTop (𝓝 L₂) := by
  have ha (a b : ℕ) : Tendsto (fun j : ℕ => ((a : ℝ)*j+b)/j) atTop (𝓝 (a : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using affine_nat_ratio a b
  have hn := ((ha 4 2).const_mul (2 : ℝ)).mul (ha 4 1)
  have hd := ((ha 3 3).mul (ha 3 2)).mul (ha 3 1)
  have hf := hn.div hd (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at hf
  rw [show (2*4*4 : ℝ)/(3*3*3) = 32/27 by norm_num] at hf
  change Tendsto (fun j : ℕ =>
    2 * ((4*(j : ℝ)+2)/j) * ((4*(j : ℝ)+1)/j) /
      (((3*(j : ℝ)+3)/j) * ((3*(j : ℝ)+2)/j) * ((3*(j : ℝ)+1)/j)))
    atTop (𝓝 (32/27 : ℝ)) at hf
  apply (hf.mul quartic_normalized_limit).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  rw [equal_mark_factor j hj d, ← Real.sqrt_eq_rpow]
  simp only [mul_div_assoc, mul_assoc]

/-- A single threshold greater than 256 works for both half-limit estimates. -/
-- Published TeX, line 10189
theorem marked_tail_bounds (d : Fin 3) :
    ∃ J : ℕ, 256 < J ∧ ∀ j ≥ J,
      L₁/2 ≤ (MarkCount j (fun _ : Fin 1 => d) : ℝ) / Ξ₀^j * (j : ℝ)^(3/2 : ℝ) ∧
      L₂/2 ≤ (MarkCount j (fun _ : Fin 2 => d) : ℝ) / Ξ₀^j * (j : ℝ)^(1/2 : ℝ) := by
  have h₁ := (single_mark_limit d).eventually (lt_mem_nhds (half_lt_self (by positivity : 0 < L₁)))
  have h₂ := (equal_mark_limit d).eventually (lt_mem_nhds (half_lt_self (by positivity : 0 < L₂)))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max 257 J, by omega, ?_⟩
  intro j hj
  have h := hJ j (by omega)
  exact ⟨h.1.le, h.2.le⟩

/-- The minimum of a positive tail bound and the normalized values before J
is a positive lower bound on the full range j ≥ 256. -/
-- Published TeX, line 10195
theorem marked_minimum (f : ℕ → ℝ) (L : ℝ) (J : ℕ) (hL : 0 < L)
    (hp : ∀ j, 256 ≤ j → j < J → 0 < f j) (ht : ∀ j ≥ J, L/2 ≤ f j) :
    let S := insert (L/2) ((Finset.Ico 256 J).image f)
    ∃ A, A ∈ S ∧ 0 < A ∧ (∀ x ∈ S, A ≤ x) ∧ ∀ j ≥ 256, A ≤ f j := by
  intro S
  have hhalf : L/2 ∈ S := Finset.mem_insert_self _ _
  have hpos : ∀ x ∈ S, 0 < x := by
    simp only [S, Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_Ico]
    exact ⟨half_pos hL, fun j hj => hp j hj.1 hj.2⟩
  have hS : S.Nonempty := ⟨L/2, hhalf⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image S (fun x : ℝ => x) hS
  refine ⟨A,hA,hpos A hA,hmin,?_⟩
  intro j hj
  by_cases hj' : j < J
  · have hm : f j ∈ (Finset.Ico 256 J).image f :=
      Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj,hj'⟩, rfl⟩
    exact hmin (f j) (Finset.mem_insert_of_mem hm)
  · exact (hmin (L/2) hhalf).trans (ht j (by omega))

/-- Both normalized counts have positive minima after adjoining their
half-limit bounds. The finite part uses positivity of the binomial counts. -/
-- Published TeX, line 10195
theorem marked_positive_minima (d : Fin 3) :
    let p := fun j : ℕ => (MarkCount j (fun _ : Fin 1 => d) : ℝ) / Ξ₀^j * (j : ℝ)^(3/2 : ℝ)
    let q := fun j : ℕ => (MarkCount j (fun _ : Fin 2 => d) : ℝ) / Ξ₀^j * (j : ℝ)^(1/2 : ℝ)
    ∃ J : ℕ, 256 < J ∧ ∃ A B : ℝ,
      IsLeast (↑(insert (L₁/2) ((Finset.Ico 256 J).image p) : Finset ℝ) : Set ℝ) A ∧
      IsLeast (↑(insert (L₂/2) ((Finset.Ico 256 J).image q) : Finset ℝ) : Set ℝ) B ∧
      0 < A ∧ 0 < B ∧ ∀ j ≥ 256, A ≤ p j ∧ B ≤ q j := by
  intro p q
  obtain ⟨J,hJ,ht⟩ := marked_tail_bounds d
  have hp (j : ℕ) (hj : 256 ≤ j) (_ : j < J) : 0 < p j := by
    have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hc : (0 : ℝ) < (4*j+4).choose (j+1) := by
      exact_mod_cast Nat.choose_pos (by omega : j+1 ≤ 4*j+4)
    have he : (P j d : ℝ) = ((4*j+4).choose (j+1) : ℝ)/(3*j+4) := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (P_formula j d)
      simpa only [Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using h
    simp only [p, MarkCount_one_eq_P, he]
    positivity
  have hq (j : ℕ) (hj : 256 ≤ j) (_ : j < J) : 0 < q j := by
    have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hc : (0 : ℝ) < (4*j+2).choose (j-1) := by
      exact_mod_cast Nat.choose_pos (by omega : j-1 ≤ 4*j+2)
    simp only [q, MarkCount_two_eq_Qeq, Qeq_formula j (by omega) d, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  obtain ⟨A,amem,apos,amin,abnd⟩ :=
    marked_minimum p L₁ J (by positivity) hp (fun j hj => (ht j hj).1)
  obtain ⟨B,bmem,bpos,bmin,bbnd⟩ :=
    marked_minimum q L₂ J (by positivity) hq (fun j hj => (ht j hj).2)
  exact ⟨J,hJ,A,B,⟨amem,fun _ hx => amin _ hx⟩,⟨bmem,fun _ hx => bmin _ hx⟩,
    apos,bpos,fun j hj => ⟨abnd j hj,bbnd j hj⟩⟩

end MarkedLimits

-- Published TeX, line 2090
theorem height_split {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    (FrameHeight a b : ℝ) = b + ((b : ℝ) * ((FrameWidth a b : ℝ) - a) - 1) / a := by
  have h : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [frameHeight_formula ha hab hc]
  field_simp
  ring

-- Published TeX, line 2015
theorem frame_lower_chain {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    ((a : ℝ)+1)/a - 1/((a : ℝ)*(a+1)) ≤ FrameSlope a b ∧
    ((a : ℝ)+1)/a - 1/((a : ℝ)*(a+1)) = 1+1/((a : ℝ)+1) := by
  have h : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have e : ((a : ℝ)+1)/a - 1/((a : ℝ)*(a+1)) = 1+1/((a : ℝ)+1) := by
    field_simp
    ring
  exact ⟨e.le.trans (frameSlope_lower ha hab hc), e⟩

-- Published TeX, lines 12680, 15512
theorem frame_strict {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    1 < FrameSlope a b ∧ FrameSlope a b < (b : ℝ)/a := by
  have hw := (dimensions ha hab hc).1
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hw' : (0 : ℝ) < FrameWidth a b := by exact_mod_cast (show 0 < FrameWidth a b by omega)
  refine ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (frameSlope_lower ha hab hc), ?_⟩
  rw [frameSlope_formula ha hab hc]
  exact sub_lt_self _ (by positivity)

/-- A common quantitative form of the frame error used in Sections 5, 6 and 9. -/
-- Published TeX, lines 5926, 6365
theorem frame_error {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) (r : ℝ) :
    |FrameSlope a b - r| ≤ |(b : ℝ)/a - r| + 1/((a : ℝ)*(FrameWidth a b)) ∧
    |FrameSlope a b - r| ≤ |(b : ℝ)/a - r| + 1/((a : ℝ)*(a+1)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hw : (a : ℝ)+1 ≤ FrameWidth a b := by
    exact_mod_cast (show a+1 ≤ FrameWidth a b from (dimensions ha hab hc).1)
  have e : |FrameSlope a b - r| ≤ |(b : ℝ)/a - r| + 1/((a : ℝ)*FrameWidth a b) := by
    rw [frameSlope_formula ha hab hc, sub_right_comm]
    simpa only [abs_of_nonneg (show (0:ℝ) ≤ 1 / ((a:ℝ)*FrameWidth a b) by positivity)]
      using abs_sub ((b : ℝ)/a - r) (1/((a : ℝ)*FrameWidth a b))
  exact ⟨e, e.trans (add_le_add le_rfl
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hw ha'.le)))⟩

/-- The sign computation immediately following Conjecture 11.1. -/
-- Published TeX, line 15942
theorem shift_quadratic (a k : ℕ) (ha : 5 ≤ a) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    (a : ℤ)^2 + ((a : ℤ)+k)^2 - 3*a*((a : ℤ)+k) = (k : ℤ)^2 - a*k - (a : ℤ)^2 ∧
    (k : ℤ)^2 - a*k - (a : ℤ)^2 < 0 := by
  have hap : (0 : ℤ) < a := by omega
  have hka : (k : ℤ) < a := by omega
  exact ⟨by ring, by nlinarith [mul_nonneg (sub_nonneg.mpr hka.le) (Int.natCast_nonneg k)]⟩

-- Published TeX, line 15942
theorem shift_coprime (a k : ℕ) (hc : a.Coprime 6) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    a.Coprime (a+k) := by
  have hd : k ∣ 6*6 := by interval_cases k <;> decide
  exact Nat.coprime_self_add_right.mpr (Nat.Coprime.of_dvd_right hd (hc.mul_right hc))

-- Published TeX, line 15942
theorem shift_allowed (a k : ℕ) (ha : 5 ≤ a) (hc : a.Coprime 6) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    Allowed (family geometry) 3 a (a+k) := by
  have h := shift_quadratic a k ha hk hk'
  refine (domain 3 (by decide) _ _).mpr ⟨by omega, by omega, shift_coprime a k hc hk hk', ?_⟩
  push_cast
  linarith [h.1, h.2]

-- Published TeX, line 15947
theorem shift_slope (a k : ℕ) (ha : 5 ≤ a) (hc : a.Coprime 6) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    1 < FrameSlope a (a+k) ∧ FrameSlope a (a+k) < ((a : ℝ)+k)/a ∧
    ((a : ℝ)+k)/a ≤ 9/5 ∧ (9 : ℝ)/5 < 2 := by
  have h := frame_strict (a:=a) (b:=a+k) (by omega) (by omega) (shift_coprime a k hc hk hk')
  have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h₁ : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (k : ℝ) ≤ 4 := by exact_mod_cast hk'
  rw [Nat.cast_add] at h
  exact ⟨h.1, h.2, (div_le_iff₀ hap).mpr (by linarith), by norm_num⟩

/-- Exact frame count, then the word bound, with the ceiling encoded by natural division. -/
-- Published TeX, line 15519
theorem word_estimate {m a b L : ℕ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hab : a < b)
    (hc : a.Coprime b) (hL : L ≤ m-1) (hs : FrameSlope a b ≤ (L : ℝ)) :
    (m : ℤ) * euler (family geometry) m a b = (connectedCount m (FrameRun a b) 0 : ℤ) ∧
    m^((a+1+1)/2) ≤ connectedCount m (FrameRun a b) 0 := by
  have h₁ := (frame_strict ha hab hc).1.le
  have hl : (1 : ℝ) ≤ L := h₁.trans hs
  have hn : 1 ≤ L := by exact_mod_cast hl
  refine ⟨(frame_count m a b hm ha hab hc).symm, ?_⟩
  rw [frameRun_formula ha hab hc]
  have h := geometric_word_bounds m L hm hL (mechanicalWord (FrameSlope a b) 0 0 a ++ [1]) 0
    (by simp) (by
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact mechanicalWord_legal _ _ _ _ L h₁ hs r h
      · have e : r = 1 := by simpa using h
        subst r
        exact ⟨le_rfl, hn⟩)
  simpa only [List.length_append, mechanicalWord_length, List.length_singleton] using h.1

-- Published TeX, line 15952
theorem shift_count (a k : ℕ) (ha : 5 ≤ a) (hc : a.Coprime 6) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    (3 : ℤ) * euler (family geometry) 3 a (a+k) = (connectedCount 3 (FrameRun a (a+k)) 0 : ℤ) ∧
    3^((a+1+1)/2) ≤ connectedCount 3 (FrameRun a (a+k)) 0 := by
  obtain ⟨_,h,h',h''⟩ := shift_slope a k ha hc hk hk'
  have hs : FrameSlope a (a+k) ≤ ((2:ℕ):ℝ) := by
    norm_num
    linarith
  have w := word_estimate (m:=3) (a:=a) (b:=a+k) (L:=2) (by decide) (by omega) (by omega)
    (shift_coprime a k hc hk hk') (by decide) hs
  exact w

-- Published TeX, line 15952
theorem shift_positive (a k : ℕ) (ha : 5 ≤ a) (hc : a.Coprime 6) (hk : 2 ≤ k) (hk' : k ≤ 4) :
    0 < euler (family geometry) 3 a (a+k) := by
  obtain ⟨eq,lo⟩ := shift_count a k ha hc hk hk'
  have h : 0 < connectedCount 3 (FrameRun a (a+k)) 0 :=
    lt_of_lt_of_le (by positivity) lo
  omega

-- Published TeX, line 15952
theorem ratio_denominators (a : ℕ) (ha : 5 ≤ a) (hc : a.Coprime 6) :
    0 < euler (family geometry) 3 a (a+2) ∧ 0 < euler (family geometry) 3 a (a+3) ∧
    0 < euler (family geometry) 3 a (a+4) :=
  ⟨shift_positive a 2 ha hc (by decide) (by decide), shift_positive a 3 ha hc (by decide) (by decide),
    shift_positive a 4 ha hc (by decide) (by decide)⟩

end KroneckerDisplayLimits
