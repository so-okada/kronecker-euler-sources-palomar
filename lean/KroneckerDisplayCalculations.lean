module

public import KroneckerManuscriptGradingSets
public import KroneckerManuscriptSupportEquivalence
public import KroneckerReflectedSourceGeneration
public import KroneckerDyck
public import KroneckerMechanicalWindows
public import KroneckerManuscriptExchangeDefinitions
public import KroneckerEntropyFiniteCount
public import KroneckerCoprimeKingNumerator
public import KingWalterPositive
public import KingWalterMayerVietoris
public import KroneckerRootCrossRatioOrbit
public import KroneckerManuscriptCurrentNotation
public import KroneckerIntegerSymmetries
public import KroneckerCurrentLimitStatements

@[expose] public section


/-! Calculations for Sections 2–10 of the Kronecker continuity manuscript.
The line numbers refer to the published kronecker-entropy.tex. A calculation
supplies an intermediate step. The local hypotheses specify its inputs. -/

set_option autoImplicit false
noncomputable section
namespace KroneckerDisplayCalculations

-- Published TeX, line 202
theorem common_divisor (m a b d : ℤ) (ha : d ∣ a) : d ∣ b ↔ d ∣ m*a-b := by
  have h : d ∣ m*a := dvd_mul_of_dvd_right ha _
  exact ⟨fun hb => dvd_sub h hb, fun hb => by simpa using dvd_sub h hb⟩

-- Published TeX, line 216
theorem integer_interval (a b j : ℤ) :
    j ∈ Set.Icc a b ↔ a ≤ j ∧ j ≤ b := Set.mem_Icc

-- Published TeX, lines 1069, 3046
theorem translated_difference (b c z : ℤ) : (b-z)-(c-z) = b-c := by ring

-- Published TeX, lines 1165, 1592
theorem balance_chain (b p r : ℤ) (h : p ≤ b) (h' : r ≤ p) : r ≤ b := h'.trans h

-- Published TeX, lines 1175, 1584
theorem horizontal_step (b r : ℤ) (h : r ≤ b) :
    r+1 ≤ b+1 ∧ r < r+1 := by omega

-- Published TeX, lines 1551, 1558
theorem first_crossing (p z : ℤ) (hp : p ≤ z) (hn : z < p+1) :
    z-p = 0 := by omega

-- Published TeX, lines 1600, 1607
theorem failed_balance (b z r : ℤ) (h : r ≤ b) (hz : z < r) :
    r-z ≤ b-z ∧ 0 < r-z ∧ z-b ≤ z-r ∧ z-r < 0 := by omega

-- Published TeX, line 1700
theorem one_based_residue (d i : ℕ) (hi : 1 ≤ i) (hd : i ≤ d) :
    1 + (i-1)%d = i := by
  rw [Nat.mod_eq_of_lt (by omega : i-1 < d)]
  omega

-- Published TeX, lines 1759, 1769
theorem cyclic_distances (i t l d j : ℕ) (hit : i < t) (ht : t ≤ l) (hl : l ≤ d) (hj : 0 < j) :
    0 < t-i ∧ t-i ≤ l-i ∧ l-i < l-i+j ∧ l-i ≤ d-i ∧ d-i < d-i+j := by omega

-- Published TeX, line 2150
theorem shifted_minimum (x c z : ℤ) (h : c ≤ x) : z ≤ x-c+z := by omega

-- Published TeX, line 2421
theorem vertical_strip (i y u v a b : ℤ) (ha : 0 ≤ a) (hy : u ≤ y) (hv : y+1 ≤ v)
    (lo : 0 ≤ i*b-v*a) (hi : (i-1)*b-u*a ≤ a-1) :
    a ≤ (i*b-v*a)+a ∧ (i*b-v*a)+a ≤ i*b-y*a ∧
    i*b-y*a ≤ b+((i-1)*b-u*a) ∧ b+((i-1)*b-u*a) ≤ a+b-1 := by
  have h₁ := mul_le_mul_of_nonneg_right hy ha
  have h₂ := mul_le_mul_of_nonneg_right hv ha
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

-- Published TeX, line 2522
theorem single_shadow (a b p w h : ℤ) (hd : b*w-a*h=1) (hh : 0 < h)
    (hp : a ≤ p) (hb : 1 ≤ b*w-p*h) :
    b*w-p*h = 1-(p-a)*h ∧ 1-(p-a)*h ≤ 1 ∧ p=a := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hp) hh.le
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra hn
  have h₂ := mul_pos (sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm hn))) hh
  linarith

-- Published TeX, line 2646
theorem determinant_coprime (a b w h : ℤ) (hd : b*w-a*h=1) (hc : Int.gcd a b = 1) :
    a*h-b*w = -1 ∧ a*h-b*w = -(Int.gcd a b : ℤ) := by
  rw [hc, Nat.cast_one]
  constructor <;> linarith

-- Published TeX, line 2745
theorem hyperplane (a b : ℝ) (hb : 0 < b) (hab : a < b) :
    a-1 < a*(b-1)/b := by
  apply (lt_div_iff₀ hb).mpr
  linarith

-- Published TeX, line 2936
theorem shell_grades (u v j e m : ℕ) (hu : u ≤ m-1) (hv : v ≤ m-1)
    (hj : j+1+e ≤ m) : max (max (u+1) (v-1)) (j+1+e) ≤ m := by omega

-- Published TeX, line 2961
theorem shell_tail (d v t : ℤ) (hd : 1 ≤ d) (ht : t ≤ v+1) :
    v+1-t ≤ d+v-t ∧ 0 ≤ v+1-t := by omega

/-- Consecutive boundary balances differ by the east count minus the north
grade sum of the new child. Here S is the sum of the earlier surpluses. -/
-- Published TeX, line 3014
theorem shell_balance_increment (i S E G a b : ℤ) (ha : a = 1+i+S)
    (hb : b = 1+(i+1)+(S+(E-1-G))) :
    b-a = E-G ∧ E-G = (E-1-G)+1 := by omega

-- Published TeX, line 3075
theorem shell_surplus (j : ℕ) (e g : Fin j → ℤ) (δ : ℤ) :
    (2 + ∑ i, e i) - 1 - ((∑ i, g i) + j + 1 + δ) =
      (∑ i, (e i - 1 - g i)) - δ := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

-- Published TeX, line 3517
theorem shell_counts (p s : ℕ) :
    (s ≤ p → p ≤ 2*s → 2*(p-s)+(2*s-p) = p ∧ (p-s)+(2*s-p) = s) ∧
    (p ≤ s → s ≤ 2*p → (s-p)+(2*p-s) = p ∧ 2*(s-p)+(2*p-s) = s) := by omega

-- Published TeX, line 3797
theorem reduction_bound (m u v : ℝ) (h₁ : 2*u ≤ m*v) (h₂ : 2*v ≤ m*u) :
    (m+2)*(m*u*v-u^2-v^2)-(m-2)*(u+v)^2=(m*v-2*u)*(m*u-2*v) ∧
    0 ≤ (m*v-2*u)*(m*u-2*v) :=
  ⟨by ring, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)⟩

-- Published TeX, lines 3839, 13755
theorem palette (m : ℕ) : (∑ j ∈ Finset.range (m+1), m.choose j) = 2^m :=
  Nat.sum_range_choose m

-- Published TeX, line 3874
theorem null_root (a b m : ℤ) (h : m*a*b-a^2-b^2=0) :
    (2*b-m*a)^2=(m^2-4)*a^2 := by linarith

-- Published TeX, line 3880
theorem discriminant_gap (m : ℤ) (h : 3 ≤ m) : (m-1)^2 < m^2-4 ∧ m^2-4 < m^2 := by
  constructor <;> linarith

-- Published TeX, lines 4130 (calculation), 4148
theorem last_debt (f n : ℤ) (h : n+1=f) : f-n=1 ∧ f-(n+1)=0 := by omega

-- Published TeX, lines 4528, 4540
theorem deleted_load (n r g : ℕ) :
    (n+1 ≤ r → r < g → n < g-1) ∧ (1 ≤ n → (n-1 < g-1 ↔ n < g)) := by omega

-- Published TeX, lines 4698, 4716
theorem deletion_credit (e s h : ℤ) : e-1-(s-h) = (e-1-s)+h := by ring

-- Published TeX, line 4852
theorem ordered_offsets (x y i j : ℤ) (h : i ≤ j) :
    y-x ≤ (y+j)-(x+i) := by omega

-- Published TeX, line 4861
theorem insertion_surplus (e s : ℤ) : (e+1)-1-(s+1) = e-1-s := by ring

-- Published TeX, line 4941
theorem spend_surplus (c j : ℤ) :
    max (c-j+1) 0 - (if j ≤ c then 1 else 0) = max (c-j) 0 := by
  split <;> omega

-- Published TeX, lines 5149, 5156
theorem surplus_budget (k m d n : ℕ) (f : Fin d → ℕ) (hf : ∀ i, f i ≤ m)
    (hn : k+m*d ≤ n) : k+(∑ i, f i) ≤ k+m*d ∧ k+(∑ i, f i) ≤ n := by
  have h : (∑ i, f i) ≤ m*d := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i))
  omega

-- Published TeX, line 5270
theorem two_palettes (m n d : ℕ) :
    (n+d).choose d * (2^m)^d * (2^m)^d = KroneckerManuscriptCurrentNotation.FibBound m n d := by
  rw [KroneckerManuscriptCurrentNotation.FibBound_formula, mul_assoc]
  simp only [← pow_mul]
  rw [← pow_add]
  rw [show m*d+m*d=2*m*d by ring]

-- Published TeX, lines 5465, 5511
theorem integer_budget (m A D Δ : ℕ) (h : A+D ≤ Δ) :
    A+(m+1)*D ≤ (m+1)*(A+D) ∧ (m+1)*(A+D) ≤ (m+1)*Δ ∧
    (m+1)*Δ ≤ (m+2)*Δ+1 := by
  refine ⟨?_, Nat.mul_le_mul_left _ h, ?_⟩
  · nlinarith
  · nlinarith

-- Published TeX, line 5753
theorem phase_error (s r i q : ℝ) (hi : 0 < i) (hiq : i < q)
    (h : |s-r| < 1/q^2) : |i*s-i*r| < i/q^2 ∧ i/q^2 < 1/q := by
  have hq := hi.trans hiq
  rw [← mul_sub, abs_mul, abs_of_pos hi]
  constructor
  · simpa only [← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left h hi
  · apply (div_lt_div_iff₀ (by positivity) hq).mpr
    nlinarith [mul_lt_mul_of_pos_right hiq hq]

-- Published TeX, line 5917
theorem scaled_frame_error (a b w p q : ℝ) (ha : 0 < a) (hw : 0 < w) (hq : 0 < q) :
    a*q*|(b/a-1/(a*w))-p/q| = |q*b-p*a-q/w| ∧ |q*b-p*a-q/w| ≤ |q*b-p*a|+q/w := by
  constructor
  · have e : a*q*((b/a-1/(a*w))-p/q)=q*b-p*a-q/w := by field_simp; ring
    rw [← e, abs_mul (a*q), abs_of_pos (mul_pos ha hq)]
  · simpa only [abs_of_pos (div_pos hq hw)] using abs_sub (q*b-p*a) (q/w)

-- Published TeX, lines 6633, 6637
theorem gap_ends (x y u q : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hg : x+1-y ≤ 5/q) :
    x-u ≤ x ∧ x ≤ x+1-y ∧ u-y < 1-y ∧ 1-y ≤ x+1-y ∧ x+1-y ≤ 5/q := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, hg⟩

-- Published TeX, line 6647
theorem intercept_error (u v i s t η : ℝ) (hi : 0 ≤ i) (hu : |u-v| < η)
    (hs : i*|s-t| < η/2) (he : η < 2/3) :
    |u+i*s-(v+i*t)| ≤ |u-v|+i*|s-t| ∧ |u-v|+i*|s-t| < 3*η/2 ∧ 3*η/2 < 1 := by
  refine ⟨?_, by linarith, by linarith⟩
  rw [show u+i*s-(v+i*t)=u-v+i*(s-t) by ring]
  simpa only [abs_mul, abs_of_nonneg hi] using abs_add_le (u-v) (i*(s-t))

-- Published TeX, lines 6800, 14109, 7217
theorem two_slopes (s t r δ : ℝ) (hs : |s-r| < δ) (ht : |t-r| < δ) :
    |s-t| ≤ |s-r|+|t-r| ∧ |s-r|+|t-r| < 2*δ :=
  ⟨by simpa only [show s-r-(t-r)=s-t by ring] using abs_sub (s-r) (t-r), by linarith⟩

-- Published TeX, lines 6871, 6898
theorem block_length (c h L l z T : ℤ) (hc : c=h*L+z) (ht : l+z ≤ T) :
    c+l-h*L=l+z ∧ c+l-h*L ≤ T ∧ z+(T-c-l+h*L)=T-l := by omega

-- Published TeX, line 6969
theorem insertion_count (C η ν P l : ℝ) :
    (ν-2*P-2)-l = 16*η*ν + 2*(C*η*ν-P) + ((1-(2*C+16)*η)*ν-l) - 2 := by ring

-- Published TeX, line 6977
theorem edit_budget (m z K I D P : ℝ) (hm : 3 ≤ m) (hz : 1 ≤ z)
    (hi : 0 ≤ I) (hk : K ≤ 17*z) (hd : I+D ≤ 13*z) (hp : 32*(m+1)*z-1 ≤ P) :
    K+I+(m+1)*D ≤ (17+13*(m+1))*z ∧ (17+13*(m+1))*z ≤ P := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ m+1 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ z by linarith)]

-- Published TeX, lines 7114, 14705
theorem reciprocal_gap (d : ℝ) (h : 0 < d) :
    1/d-d = (1-d)*(1+d)/d := by field_simp; ring

-- Published TeX, line 8251
theorem trivalent_count (n s : ℤ) (h : 3*n=n+s-1) : s=2*n+1 := by omega

-- Published TeX, line 8264
theorem reflected_tits {ι : Type*} [Fintype ι] (n : ℤ) (d : ι → ℤ)
    (h : (∑ i, (d i - 1)) = n-1) :
    n + (∑ i, ((d i-1)^2 - d i*(d i-1))) = n - (∑ i, (d i-1)) ∧
    n - (∑ i, (d i-1)) = 1 := by
  have e (i : ι) : (d i-1)^2-d i*(d i-1) = -(d i-1) := by ring
  simp only [e, Finset.sum_neg_distrib, h]
  constructor <;> ring

-- Published TeX, lines 8289, 8293
theorem reflected_weight (ν n u : ℤ) (hn : 0 < ν) :
    (n < ν → u ≤ n-1 → ν-n ≤ (ν-1)*n-ν*u ∧ 0 < ν-n) ∧
    (n=ν → u ≤ ν-2 → (ν-1)*n-ν*u=ν*(ν-1-u) ∧ ν ≤ ν*(ν-1-u)) := by
  constructor
  · intro h hu
    exact ⟨by nlinarith, by omega⟩
  · rintro rfl hu
    exact ⟨by ring, by nlinarith⟩

-- Published TeX, lines 8681, 8713
theorem weight_excess (y t u a : ℝ) (hy : 0 < y) (ht : u+1 ≤ t) (hu : u ≤ a) :
    y*(t-u)-u-(y-a)=y*(t-u-1)+(a-u) ∧ 0 ≤ y*(t-u-1)+(a-u) ∧
    (u < a → 0 < y*(t-u-1)+(a-u)) := by
  have he : 0 ≤ t-u-1 := by linarith
  refine ⟨by ring, add_nonneg (mul_nonneg hy.le he) (by linarith), ?_⟩
  intro h
  exact add_pos_of_nonneg_of_pos (mul_nonneg hy.le he) (sub_pos.mpr h)

-- Published TeX, lines 8848, 8883
theorem normalized_weight (a k t u : ℝ) (hk : 0 < k) :
    (a*t-(a+k)*u)/k=(a/k)*(t-u)-u := by field_simp; ring

-- Published TeX, line 8848
theorem weight_split {ι : Type*} [Fintype ι] (μ c : ℝ) (t u a : ι → ℝ) :
    μ*((∑ i, t i)-((∑ i, u i)+c))-((∑ i, u i)+c) =
      (∑ i, (μ-a i))-c*(μ+1)+(∑ i, (μ*(t i-u i-1)+(a i-u i))) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

-- Published TeX, line 9040
theorem chain_balance (a c μ : ℝ) (h : (c+1)*μ=a) :
    (2*c+1)*μ-(a-c)=c*(μ+1) := by linarith

-- Published TeX, line 9119
theorem cut_weight (a k u t f : ℝ) (hk : 0 < k) (h : (a/k)*(t-u)-u=f) :
    a*t-(a+k)*u=k*f := by
  rw [← normalized_weight a k t u hk] at h
  exact ((div_eq_iff hk.ne').mp h).trans (mul_comm _ _)

-- Published TeX, lines 9188, 9223
theorem relabel {α : Type*} (σ : Equiv.Perm α) (x y : α) :
    (x ≠ y ↔ σ x ≠ σ y) ∧ σ.symm (σ x) = x :=
  ⟨not_congr σ.injective.eq_iff.symm, σ.symm_apply_apply _⟩

-- Published TeX, line 9296
theorem relabel_inverse {α β : Type*} (σ : Equiv.Perm α) (f : β → α) :
    σ.symm ∘ (σ ∘ f) = f := by
  funext x
  exact σ.symm_apply_apply _

section BranchEdges
open KroneckerFiniteColoredTables KroneckerLeafDeletedSourceBranch KroneckerOutgoingSinkBranches
open KroneckerSourceBranchDegrees KroneckerSinkBranchSizes
attribute [local instance] Classical.propDecidable

variable {I J : Type} [Fintype I] [Fintype J] {T : ColoredTable I J} {d : Fin 3}

/-- A source root contributes two edges and every other source contributes three. -/
-- Published TeX, line 9406
theorem source_branch_edges {r : I} (h : IsSourceBranch T r d) :
    Fintype.card {p : I × J // Incidence T p.1 p.2} =
      (∑ i : I, Fintype.card {j // Incidence T i j}) ∧
    (∑ i : I, Fintype.card {j // Incidence T i j}) = 3 * Fintype.card I - 1 := by
  classical
  have hs := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (Incidence T))
  rw [Fintype.card_sigma] at hs
  refine ⟨hs, ?_⟩
  have hd : ∀ i, Fintype.card {j // Incidence T i j} + (if i = r then 1 else 0) = 3 := by
    intro i
    rw [source_branch_degrees h i]
    split_ifs <;> omega
  have ht := congrArg (fun f : I → ℕ => ∑ i, f i) (funext hd)
  simp only [Finset.sum_add_distrib] at ht
  simp at ht
  omega

/-- All sources of a sink-rooted branch have degree three. -/
-- Published TeX, line 9406
theorem sink_branch_edges {r : J} (h : IsSinkBranch T r d) :
    Fintype.card {p : I × J // Incidence T p.1 p.2} =
      (∑ i : I, Fintype.card {j // Incidence T i j}) ∧
    (∑ i : I, Fintype.card {j // Incidence T i j}) = 3 * Fintype.card I := by
  have hs := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (Incidence T))
  rw [Fintype.card_sigma] at hs
  refine ⟨hs, ?_⟩
  simp [sink_branch_source_degrees h, Nat.mul_comm]

end BranchEdges

-- Published TeX, lines 9414, 9422
theorem branch_size (s e v : ℤ) (ht : v=e+1) :
    (e=3*s-1 → v=3*s) ∧ (e=3*s → v=3*s+1) := by omega

-- Published TeX, lines 10091, 10094 (calculation), 10095
theorem derivative_system {R : Type*} [CommRing R] (s A B : R)
    (hA : (1+s)*A = 2*s*(A+B)) (hB : (1+s)^2*B=s+s*(1+s)*(A+3*B)) :
    (1-s)*A = 2*s*B ∧ (1+s)*((1-2*s)*B-s*A) = s ∧
    (1+s)*(1-3*s)*B = s*(1-s) ∧ (1+s)*(1-3*s)*A = 2*s^2 := by
  have e : (1-s)*A - 2*s*B = 0 := by linear_combination hA
  have f : (1+s)*((1-2*s)*B-s*A) = s := by linear_combination hB
  exact ⟨sub_eq_zero.mp e, f, by linear_combination (1-s) * f + s*(1+s) * e,
    by linear_combination 2*s * f + (1+s)*(1-2*s) * e⟩

-- Published TeX, line 10148
theorem color_ratio (j : ℝ) (h : 0 < j) :
    (1/2 : ℝ)*((3*j+3)/j-1)=(2*j+3)/(2*j) := by field_simp; ring

-- Published TeX, lines 10392, 10433
theorem leaf_range (μ l r : ℝ) (hm : 100000 ≤ μ) (hl : μ/256 ≤ l)
    (hl' : l < 2*μ/256) (hr : 0 < r) (hr' : r < μ/256) :
    256 < μ/256-1 ∧ μ/256-1 < l+r-1 ∧ l+r-1 < 3*μ/256-1 ∧ 3*μ/256-1 < μ ∧
    μ*(1-3/256)+1 < μ+1-l-r ∧ 0 < μ*(1-3/256)+1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

-- Published TeX, line 10437
theorem connector_range (μ f : ℝ) (hm : 100000 ≤ μ) (hf : 0 < f) (hf' : f < 3*μ/256) :
    256 < μ*(1-3/256) ∧ μ*(1-3/256) < μ-f ∧ μ-f < μ := by
  exact ⟨by linarith, by linarith, by linarith⟩

-- Published TeX, line 11311
theorem peak_neighbors (u h v : ℤ) (hu : u ≤ h) (hv : v ≤ h)
    (h₁ : |h-u| = 1) (h₂ : |h-v| = 1) : u=h-1 ∧ h-1=v := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hv)] at h₂
  omega

-- Published TeX, lines 11936, 12128
theorem weight_zero (a k : ℤ) : a*(a+k)-(a+k)*a=0 := by ring

-- Published TeX, line 12008
theorem slope_weight (a k u v : ℝ) (h : 0 < u+v) (h' : 0 < 2*a+k) :
    u/(u+v) < a/(2*a+k) ↔ 0 < a*v-(a+k)*u := by
  rw [div_lt_div_iff₀ h h']
  constructor <;> intro hh <;> linarith

-- Published TeX, line 12054
theorem translate_word {G : Type*} [Group G] (x y z : G) : x*z=(x*y⁻¹)*(y*z) := by
  simp [mul_assoc]

-- Published TeX, line 12128
theorem disconnected_weights (a k x y u v : ℤ) (hx : x+y=a) (hu : u+v=a+k) :
    ¬ (0 < a*u-(a+k)*x ∧ 0 < a*v-(a+k)*y) := by
  rintro ⟨h₁,h₂⟩
  have e : a*u-(a+k)*x+(a*v-(a+k)*y)=0 := by
    rw [show a*u-(a+k)*x+(a*v-(a+k)*y)=a*(u+v)-(a+k)*(x+y) by ring, hx, hu]
    ring
  linarith

-- Published TeX, line 12594
theorem adjacent_power (a : ℕ) :
    (3:ℝ)^a*(4/3:ℝ)^(4*a+6) = (4096/729:ℝ)*(256/27:ℝ)^a := by
  rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
  norm_num
  ring

-- Published TeX, line 13003
theorem balance_shift (a b c q δ : ℤ) (h : c ≤ a+δ) (hb : a ≤ b-q) :
    c ≤ a+δ ∧ a+δ ≤ b-q+δ ∧ b-q+δ=b+δ-q := by omega

-- Published TeX, line 13755
theorem three_colors : (∑ j ∈ Finset.range 4, Nat.choose 3 j) = 8 := palette 3

-- Published TeX, line 13889
theorem prefix_drop (x : ℤ) :
    (x ≤ -1 → |x+1|=|x|-1) ∧ (1 ≤ x → |x-1|=|x|-1) := by
  constructor
  · intro h
    rw [abs_of_nonpos (by omega : x+1 ≤ 0), abs_of_nonpos (by omega : x ≤ 0)]
    omega
  · intro h
    rw [abs_of_nonneg (by omega : 0 ≤ x-1), abs_of_nonneg (by omega : 0 ≤ x)]

-- Published TeX, line 14009
theorem missing_runs (x y u v L C : ℤ) (hx : x+y=L) (hu : u+v=L+C) :
    (u-x)+(v-y)=C := by omega

-- Published TeX, lines 14028 (calculation), 14031
theorem suffix_discrepancy (C r b y : ℤ) (hr : r ≤ C) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hy' : y ≤ C-r) : |y-min b (C-r)| ≤ C-r := by
  rw [abs_le]
  omega

-- Published TeX, line 14185
theorem completion_budget (z p c : ℝ) (hz : 0 ≤ z) (hp : p ≤ 11/2*z)
    (hc : c*(c+1) ≤ z) (hc' : 0 ≤ c) :
    p+c*(c-1)/2 ≤ 13/2*z ∧ 13/2*z ≤ 7*z := by constructor <;> nlinarith

-- Published TeX, line 14230 (calculation)
theorem final_deficits (c t s r x y : ℝ) :
    (t+c)*(r-1)+y-(t*(s-1)+x)=c*(r-1)+t*(r-s)+y-x ∧
    ((t+c)-((t+c)*(r-1)+y))-(t-(t*(s-1)+x))=c*(2-r)-t*(r-s)-y+x := by
  constructor <;> ring

-- Published TeX, line 14359
theorem total_insertions (l n t : ℕ) (h : l ≤ n) (h' : n ≤ t) :
    (n-l)+(t-n)=t-l := by omega

-- Published TeX, line 14615
theorem excess_length (η : ℝ) (h : 0 < η) :
    1-128*η-(1+η)*(1-144*η)=15*η+144*η^2 ∧ 0 < 15*η+144*η^2 :=
  ⟨by ring, by positivity⟩

-- Published TeX, line 14650 (calculation)
theorem binary_budget (K k P z : ℝ) (hz : 1 ≤ z) (hk : k ≤ 8*z)
    (hK : K ≤ 17*z) (hp : 64*z-1 ≤ P) :
    K+4*k ≤ (17+32)*z ∧ (17+32)*z ≤ 64*z-1 ∧ 64*z-1 ≤ P :=
  ⟨by linarith, by linarith, hp⟩

open KroneckerEndpointRoots KroneckerRootCrossRatio

-- Published TeX, line 14897
theorem ratio_difference (m u v : ℝ) (hu : lowerRoot m < u) (h : u < v) (hv : v < upperRoot m) :
    ratio m v - ratio m u =
      (upperRoot m-lowerRoot m)*(v-u)/((upperRoot m-v)*(upperRoot m-u)) ∧
    0 < (upperRoot m-lowerRoot m)*(v-u)/((upperRoot m-v)*(upperRoot m-u)) := by
  have a := sub_pos.mpr hv
  have b := sub_pos.mpr (h.trans hv)
  have c := sub_pos.mpr (hu.trans (h.trans hv))
  have d := sub_pos.mpr h
  constructor
  · unfold ratio
    field_simp
    ring
  · exact div_pos (mul_pos c d) (mul_pos a b)

-- Published TeX, line 14903
theorem ratio_values (m : ℝ) (hm : 2 < m) :
    ratio m 1 = lowerRoot m ∧ ratio m (m-1) = upperRoot m := by
  have hp := root_product hm.le
  have hs := root_sum m
  have hl := lowerRoot_lt_one hm
  have hu := one_lt_upperRoot hm
  unfold ratio
  constructor
  · apply (div_eq_iff (by linarith : upperRoot m-1 ≠ 0)).mpr
    linarith
  · rw [show m-1-lowerRoot m=upperRoot m-1 by linarith,
        show upperRoot m-(m-1)=1-lowerRoot m by linarith]
    apply (div_eq_iff (by linarith : 1-lowerRoot m ≠ 0)).mpr
    linarith

-- Published TeX, line 15069
theorem quadratic_symmetries (m x y : ℝ) :
    m*y*x-y^2-x^2=m*x*y-x^2-y^2 ∧ m*x*(m*x-y)-x^2-(m*x-y)^2=m*x*y-x^2-y^2 := by
  constructor <;> ring

-- Published TeX, line 15081
theorem quadratic_scale (m t c s : ℝ) (h : m*c*(c*s)-c^2-(c*s)^2=m*t-1-t^2) :
    c^2*(m*s-1-s^2)=m*t-1-t^2 := by linarith

-- Published TeX, lines 15238, 15257
theorem lower_radius (m : ℝ) (h : 2 < m) :
    0 < (m-2)/(2*m) ∧ 0 < (m-2)/4 ∧ 1-(m-2)/(2*m)=(m+2)/(2*m) ∧
    2/m < (m+2)/(2*m) ∧ 1+(m-2)/(2*m)=(3*m-2)/(2*m) ∧ (3*m-2)/(2*m) < m/2 := by
  have hm : 0 < m := by linarith
  have hn : 0 < m-2 := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; nlinarith
  · field_simp; ring
  · field_simp; nlinarith [mul_pos (show 0 < m-1 by linarith) hn]

-- Published TeX, lines 15269, 15274
theorem upper_radius (m t : ℝ) (hm : 2 < m) (hl : m/2-(m-2)/4 < t)
    (hu : t < m/2+(m-2)/4) :
    1 < (m+2)/4 ∧ (m+2)/4 < t ∧ t < (3*m-2)/4 ∧ (3*m-2)/4 < m-1 ∧
    1 < min t (m-t) ∧ min t (m-t) ≤ m/2 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    lt_min (by linarith) (by linarith), ?_⟩
  rcases le_total t (m/2) with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

-- Published TeX, lines 12837, 15369, 15418, 15547, 15581
theorem rescale (a b x : ℝ) (hb : 0 < b) : x/a=b/a*(x/b) := by
  by_cases h : a=0
  · simp [h]
  · field_simp

-- Published TeX, line 15444
theorem upper_sequence (M n : ℤ) (h : 2 ≤ M) (hn : 2 ≤ n) :
    n^2+(M*n-1)^2-(M+2)*n*(M*n-1)=(1-2*M)*n^2+(2-M)*n+1 ∧
    (1-2*M)*n^2+(2-M)*n+1 ≤ 1 := by
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (show 1-2*M ≤ 0 by omega) (sq_nonneg n)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (show 2-M ≤ 0 by omega) (show 0 ≤ n by omega)
  exact ⟨by ring, by linarith⟩

-- Published TeX, line 15502
theorem principal_tits (m a b : ℝ) (hm : 2 < m) (ha : 0 < a) (hab : a ≤ b) (hb : 2*b ≤ m*a) :
    a^2+b^2-m*a*b ≤ (2-m)*a^2 ∧ (2-m)*a^2 < 0 := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ m*a-a-b by linarith)
  exact ⟨by linarith, mul_neg_of_neg_of_pos (by linarith) (by positivity)⟩

-- Published TeX, line 15737 (calculation)
theorem entropy_arguments (m u v : ℝ) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) :
    v/(m*(u+1)) = (v/u)/(m*(1+1/u)) ∧ u/(m*v)=1/(m*(v/u)) := by
  constructor <;> field_simp

-- Published TeX, line 15760
theorem scale_sqrt (x y c : ℝ) (hy : 0 < y) (hc : 0 < c) (h : c^2*y=x) :
    c=Real.sqrt x/Real.sqrt y := by
  rw [← h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_cancel_right₀ _ (by positivity)]

-- Published TeX, line 15873
theorem adjacent_tits (m a : ℕ) (hm : 3 ≤ m) (ha : 1 ≤ a) :
    a.Coprime (a+1) ∧
    (a:ℤ)^2+((a:ℤ)+1)^2-(m:ℤ)*a*((a:ℤ)+1)=1-((m:ℤ)-2)*a*((a:ℤ)+1) ∧
    1-((m:ℤ)-2)*a*((a:ℤ)+1) < 0 := by
  have h₁ : (1:ℤ) ≤ (m:ℤ)-2 := by omega
  have h₂ : (1:ℤ) ≤ a := by omega
  have h₃ : (1:ℤ) ≤ ((m:ℤ)-2)*a := one_le_mul_of_one_le_of_one_le h₁ h₂
  exact ⟨by simp [Nat.coprime_self_add_right], by ring, by nlinarith⟩

section PaletteTotals
open KroneckerEntropyFiniteCount KroneckerColoring

-- Published TeX, line 15697
theorem binomial_polynomial {R : Type*} [CommSemiring R] (m k : ℕ) (z : R) :
    (∑ j ∈ Finset.range (m+1), (m.choose j : R)*z^j)^k = (1+z)^(m*k) := by
  rw [pow_mul, add_comm (1 : R), add_pow]
  simp only [one_pow, mul_one, mul_comm]

-- Published TeX, line 15702
theorem palette_surjective (m : ℕ) : Function.Surjective (@paletteSubset m) := by
  intro s
  have hs : s.card ≤ m := by simpa using Finset.card_le_univ s
  let v : {t : Finset (Fin m) // t.card = s.card} := ⟨s,rfl⟩
  refine ⟨⟨⟨s.card, Nat.lt_succ_of_le hs⟩, (subsetEquiv m s.card).symm v⟩, ?_⟩
  exact congrArg Subtype.val ((subsetEquiv m s.card).apply_symm_apply v)

-- Published TeX, line 15702
theorem all_subsets {α : Type} [Fintype α] (m : ℕ) :
    Function.Surjective (@selected α _ m) := by
  classical
  intro s
  let fiber (i : α) := Finset.univ.filter fun j : Fin m => (⟨i,j⟩ : Σ _ : α, Fin m) ∈ s
  choose g hg using (fun i => palette_surjective m (fiber i))
  refine ⟨g, ?_⟩
  ext ⟨i,j⟩
  simp [selected, hg, fiber]

-- Published TeX, line 15702
theorem binomial_convolution {α : Type} [Fintype α] [DecidableEq α] (m k : ℕ) :
    (∑ h : {h : α → Fin (m+1) // ∑ i, (h i).val = k},
      ∏ i, m.choose (h.val i).val) = (m * Fintype.card α).choose k := by
  classical
  let H := {h : α → Fin (m+1) // ∑ i, (h i).val = k}
  let C := {g : α → Palette m // ∑ i, grade (g i) = k}
  let S := {s : Finset (Σ _ : α, Fin m) // s.card = k}
  let p (h : H) := (i : α) → Fin (m.choose (h.val i).val)
  let e : C ≃ ((h : H) × p h) := {
    toFun := fun g => ⟨⟨fun i => (g.val i).1, g.property⟩, fun i => (g.val i).2⟩
    invFun := fun q => ⟨fun i => ⟨q.1.val i, q.2 i⟩, q.1.property⟩
    left_inv := by intro g; apply Subtype.ext; funext i; rfl
    right_inv := by rintro ⟨⟨h,hh⟩,c⟩; rfl }
  let f : C → S := fun g => ⟨selected g.val, (selected_card g.val).trans g.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro g h he
      exact Subtype.ext (selected_injective m (congrArg Subtype.val he))
    · intro s
      obtain ⟨g,hg⟩ := all_subsets m s.val
      have h : ∑ i, grade (g i) = k := by rw [← selected_card, hg, s.property]
      exact ⟨⟨g,h⟩,Subtype.ext hg⟩
  have eq := Fintype.card_congr (e.symm.trans (Equiv.ofBijective f hf))
  simpa only [H, S, p, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin,
    Fintype.card_finset_len, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using eq

-- Published TeX, line 5304
theorem binomial_probability (n d : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((n+d).choose d : ℝ)*t^d*(1-t)^n ≤ 1 := by
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h := Finset.single_le_sum
    (f := fun j : ℕ => t^j*(1-t)^(n+d-j)*((n+d).choose j : ℝ))
    (fun j (_ : j ∈ Finset.range (n+d+1)) => by positivity)
    (Finset.mem_range.mpr (show d < n+d+1 by omega))
  rw [← add_pow, show t+(1-t) = 1 by ring, one_pow, Nat.add_sub_cancel] at h
  convert h using 1; ring

-- Published TeX, lines 12588, 12704
theorem binomial_term (n d : ℕ) (hd : d ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (n.choose d : ℝ)*t^d ≤ (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*t^j) ∧
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*t^j) = (1+t)^n := by
  refine ⟨Finset.single_le_sum (f := fun j => (n.choose j : ℝ)*t^j)
    (fun j _ => by positivity) (Finset.mem_range.mpr (by omega)), ?_⟩
  simpa using binomial_polynomial n 1 t

-- Published TeX, line 12588
theorem one_third (a : ℕ) :
    ((4*a+6).choose a : ℝ)*(1/3 : ℝ)^a ≤ (4/3 : ℝ)^(4*a+6) := by
  obtain ⟨h,e⟩ := binomial_term (4*a+6) a (by omega) (1/3) (by norm_num)
  rw [e, show (1:ℝ)+1/3=4/3 by norm_num] at h
  exact h

end PaletteTotals


section Cohomology
open CategoryTheory Module KingWalterExperiment
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open KroneckerScopedModuli KroneckerStableOrbitEuler KroneckerAllMPublishedDatum
open KroneckerApplicationScope KroneckerRingQuiverFamilies
set_option maxHeartbeats 6500000

-- Published TeX, line 12288
theorem weight_corners {a k u v : ℕ} (hc : a.Coprime k)
    (hu : u ≤ a) (hv : v ≤ a+k) (hw : (a:ℤ)*v-((a:ℤ)+k)*u = 0) :
    (u,v) = (0,0) ∨ (u,v) = (a,a+k) := by
  have h : (a+k)*u = a*v := by exact_mod_cast (sub_eq_zero.mp hw).symm
  rcases KroneckerCoprimeKingNumerator.equality_zero_or_full
    (Nat.coprime_self_add_right.mpr hc) hu hv h with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
  · exact Or.inl (Prod.ext hu' hv')
  · exact Or.inr (Prod.ext hu' hv')

-- Published TeX, line 12295
theorem no_defect {ι : Type*} [Fintype ι] (d e : ι → ℕ) (hle : ∀ x, e x ≤ d x)
    (hs : ∑ x, e x = ∑ x, d x) : (∑ x, (d x-e x)) = 0 ∧ e = d := by
  have hz : (∑ x, (d x-e x)) = 0 := by
    have he : (∑ x, (d x-e x)) + (∑ x, e x) = ∑ x, d x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))
    omega
  refine ⟨hz, ?_⟩
  funext i
  have h := Finset.single_le_sum (f := fun x => d x-e x) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)
  exact le_antisymm (hle i) (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (h.trans hz.le)))

/-- Odd Betti numbers on the canonical stable quotient. The incidence argument
is the one in KingWalterExperiment.king_walter_positive, retained here before
the last Euler-characteristic comparison. The rigid locus is a point. -/
-- Published TeX, line 12322
theorem canonical_odd (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) (hneY : Nonempty (canonical D)) :
    ∀ n, Odd n → betti (canonical D) n = 0 := by
  by_cases hd : 0 < modelDimension D
  · let x := Classical.choice hneY
    obtain ⟨b,g,hB,n,u,w,hw,hc,hpoints,ψ,hψ⟩ :=
      incidence_relative_graph D ha hz hb hi hd hneY
    let Y := canonical D
    let T := Projectivization ℂ (Fin n → VertexSpace D)
    let r := 2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1))
    let : PathConnectedSpace (vertexBase D b) := vertexBase_pathConnected D b ⟨g x⟩
    obtain ⟨z,hz'⟩ := incidence_graph_cycle D ha hz hb hi n u x _ (hpoints x) ψ hψ
    have hf (y : Y) :
        pullDual (sliceInclusion Y T y) (pullDual (incidenceClassifier g T) w) r z = 1 := by
      rw [incidence_slice_constant g T w y x]
      exact hz'
    have hr : Even r := ⟨modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1),
      by dsimp [r]; omega⟩
    exact incidence_odd_vanishing g T r hr (canonical_finite D) hB w hw z hf hc
  · have hr : (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) <
        ∑ v, D.dimension v * D.dimension v := by
      unfold modelDimension at hd
      omega
    let : Nonempty (canonical D) := hneY
    let : Subsingleton (canonical D) :=
      KroneckerStableOrbitEuler.stableOrbit_subsingleton D.source D.target D.dimension D.weight hr
    intro n hn
    have hne : n ≠ 0 := by obtain ⟨j,hj⟩ := hn; omega
    simp [betti_singleton, hne]

-- Published TeX, line 12322
theorem odd_dual_zero (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) (hne : Nonempty (canonical D)) (j : ℕ)
    (f : Module.Dual ℚ (Homology (canonical D) (2*j+1))) : f = 0 := by
  classical
  have h := (evenDual_iff _ (canonical_finite D)).mpr (canonical_odd D ha hz hb hi hne)
  let w : TotalDual (canonical D) := Pi.single (2*j+1) f
  have hw : w ∈ evenDual (canonical D) := by rw [h]; exact Submodule.mem_top
  have e := hw (2*j+1) (show Odd (2*j+1) from ⟨j,rfl⟩)
  simpa [w] using e

-- Published TeX, line 12326
theorem even_sum (X : TopCat.{0}) (hx : KroneckerOrdinarySingularEuler.Admissible X)
    (ho : ∀ n, Odd n → betti X n = 0) (N : ℕ)
    (hb : ∀ n, 2*N < n → betti X n = 0) :
    ordinaryEuler X hx = ∑ j ∈ Finset.range (N+1), (betti X (2*j) : ℤ) := by
  have h : ordinaryEuler X hx = eulerPart X (2*N+1) := by
    unfold eulerPart ordinaryEuler
    apply finsum_eq_sum_of_support_subset
    intro n hn
    apply Finset.mem_range.mpr
    by_contra! hh
    exact hn (by simp [hb n (by omega)])
  rw [h]
  clear h hb
  induction N with
  | zero => simp [eulerPart]
  | succ N ih =>
    have ho' := ho (2*N+1) ⟨N,rfl⟩
    have hp : (-1:ℤ)^(2*N+2) = 1 := (show Even (2*N+2) from ⟨N+1,by omega⟩).neg_one_pow
    rw [show 2*(N+1)+1=2*N+1+1+1 by omega]
    change eulerPart X (2*N+1+1+1) = _
    unfold eulerPart at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (2*N+1), ih,
        Finset.sum_range_succ _ (N+1), ho', hp]
    simp [Nat.mul_succ]

-- Published TeX, line 12326
theorem canonical_even_euler (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) (hne : Nonempty (canonical D)) :
    ∃ b : ℕ, ∀ N ≥ b, canonicalEuler D =
      (∑ j ∈ Finset.range (N+1), (betti (canonical D) (2*j) : ℤ)) ∧
      (betti (canonical D) 0 : ℤ) ≤ canonicalEuler D ∧ 1 ≤ (betti (canonical D) 0 : ℤ) := by
  obtain ⟨b,hb'⟩ := euler_bound _ (canonical_finite D)
  refine ⟨b, fun N hN => ?_⟩
  have h := even_sum _ (canonical_finite D) (canonical_odd D ha hz hb hi hne) N
    (fun n hn => (hb' n (by omega)).2)
  refine ⟨h, ?_, ?_⟩
  · unfold canonicalEuler
    rw [h]
    simpa using Finset.single_le_sum (f := fun j => (betti (canonical D) (2*j) : ℤ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (show 0 < N+1 by omega))
  · have := betti_zero_pos _ (canonical_finite D) hne
    omega
end Cohomology

section LocalSteps

-- Published TeX, line 209
theorem reflected_form (m a b : ℤ) :
    m*a*(m*a-b)-a^2-(m*a-b)^2 = m*a*b-a^2-b^2 := by ring

-- Published TeX, line 2175
theorem starts_shadow (p q z : ℤ) (hq : 0 < q) (hz : z ≤ p) :
    p < p+q ∧ z ≤ p := ⟨by omega,hz⟩

-- Published TeX, lines 2182, 2217
theorem first_return (B : ℕ → ℤ) (r n : ℕ) (hr : r ≤ n)
    (hp : B (r-1) < B r) (hn : B n ≤ B (r-1))
    (hstep : ∀ i, r ≤ i → i < n → B i - 1 ≤ B (i+1)) :
    ∃ t, r < t ∧ t ≤ n ∧ B t = B (r-1) ∧ ∀ j, r ≤ j → j < t → B (r-1) < B j := by
  classical
  have he : ∃ t, r ≤ t ∧ t ≤ n ∧ B t ≤ B (r-1) := ⟨n,hr,le_rfl,hn⟩
  let t := Nat.find he
  obtain ⟨ht,ht',hB⟩ : r ≤ t ∧ t ≤ n ∧ B t ≤ B (r-1) := Nat.find_spec he
  have hrt : r < t := lt_of_le_of_ne ht (by intro h; rw [← h] at hB; exact hp.not_ge hB)
  have hj (j : ℕ) (h : r ≤ j) (hl : j < t) : B (r-1) < B j := by
    exact lt_of_not_ge (fun h' => (Nat.find_min he hl) ⟨h,le_trans hl.le ht',h'⟩)
  have hp' := hj (t-1) (by omega) (by omega)
  have hh := hstep (t-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hh
  exact ⟨t,hrt,ht',le_antisymm hB (by omega),hj⟩

-- Published TeX, line 2200
theorem minimum_no_open_shadow (B : ℕ → ℤ) (s : ℕ)
    (hmin : ∀ j, j ≤ s → B s ≤ B j) :
    ¬∃ r, 1 ≤ r ∧ r ≤ s ∧ B (r-1) < B s := by
  rintro ⟨r,_,hr,h⟩
  exact h.not_ge (hmin (r-1) (by omega))

-- Published TeX, line 2484
theorem coordinate_coprime (a b w h : ℕ) (hd : (b:ℤ)*w-(a:ℤ)*h=1) :
    Nat.gcd h (w+h) = Nat.gcd w h ∧ Nat.gcd w h = 1 := by
  have e : Nat.gcd w h = 1 := by
    simpa using KroneckerFrame.defect_one_coprime hd
  have hw : h.Coprime w := Nat.Coprime.symm (show w.Coprime h from e)
  have ht : h.Coprime (h+w) := Nat.coprime_self_add_right.mpr hw
  exact ⟨by rw [Nat.add_comm w h, e]; exact ht, e⟩

-- Published TeX, line 3385
theorem simple_run_surplus (t : ℕ) (g : Fin t → ℤ) (h : ∀ i, g i = 0) :
    1 - 1 - (∑ i, g i) = 0 := by simp [h]

/-- The insertion boundary q is internal and the increased grade fits the palette,
including the case m = 3. The length of the middle word is n. -/
-- Published TeX, line 4422
theorem shell_range (m M u v i n : ℕ) (hu : 1 ≤ u) (hu' : u ≤ M)
    (hM : M ≤ m-2) (hi : 1 ≤ i) (hi' : i ≤ n) :
    let q := u+1+i
    1 ≤ q ∧ q < u+1+n+(v+1) ∧ u+2 ≤ M+2 ∧ M+2 ≤ m := by
  dsimp only
  omega

section Insertion
open KroneckerWordCounts KroneckerInsertionPalette
open KroneckerInsertionColorConnected KroneckerInsertionColorRecovery

/-- The insertion map in the word model preserves connectedness and surplus
and is injective throughout the range of Lemma 4.4. -/
-- Published TeX, lines 4411, 4436, 4460
theorem insertion_map (m u v i c : ℕ) (hu : 1 ≤ u ∧ u ≤ m-2) (hv : 1 ≤ v ∧ v ≤ m-2)
    (U : List Bool) (hi : 1 ≤ i ∧ i ≤ U.length) :
    ∃ f : ConnectedColorings m U c → ConnectedColorings m (insertedPath u v i U) c,
      Function.Injective f ∧ ∀ g, (f g).val =
        insertionColoring u v i (by omega) (by omega) (by omega) hv.1 U g.val := by
  let f : ConnectedColorings m U c → ConnectedColorings m (insertedPath u v i U) c :=
    fun g => ⟨insertionColoring u v i (by omega) (by omega) (by omega) hv.1 U g.val,
      insertionColoring_connected u v i c (by omega) (by omega) (by omega) hv.1 U hi g.val g.property⟩
  refine ⟨f, ?_, fun _ => rfl⟩
  intro g g' h
  apply Subtype.ext
  apply insertionColoring_injective (m := m) u v i (by omega) (by omega) (by omega) hv.1 U hi.2
  exact congrArg Subtype.val h

end Insertion

-- Published TeX, line 3828
theorem half_ceiling (m : ℕ) (hm : 3 ≤ m) (x s : ℝ)
    (hs : 1 ≤ s) (hs' : s ≤ (m:ℝ)/2) :
    ⌊x+s⌋-⌊x⌋ ≤ ⌈s⌉ ∧ ⌈s⌉ ≤ ⌈(m:ℝ)/2⌉ ∧ ⌈(m:ℝ)/2⌉ ≤ (m:ℤ)-1 := by
  refine ⟨(KroneckerMechanicalBounds.floor_increment_integer_bounds x s 1 _
    (by simpa using hs) (Int.le_ceil s)).2, Int.ceil_mono hs', Int.ceil_le.mpr ?_⟩
  push_cast
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  linarith

-- Published TeX, lines 4661, 4669
theorem deletion_balance (x y h : ℤ) (i j q : ℕ) (hij : i ≤ j) (hh : 0 ≤ h) (hxy : x ≤ y) :
    0 ≤ y - x ∧ y - x ≤ (y + if q < j then h else 0) - (x + if q < i then h else 0) := by
  split_ifs <;> omega

-- Published TeX, lines 4809, 4813
theorem inserted_range (j q : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc (q+2) (q+1+j)).card = j ∧
    IsGreatest (Set.Icc (q+2) (q+1+j)) (q+1+j) := by
  refine ⟨?_, ⟨⟨by omega, le_rfl⟩,fun _ h => h.2⟩⟩
  rw [Nat.card_Icc]
  omega

-- Published TeX, line 5834
theorem floor_drift (x e : ℝ) (he : |e| ≤ 1) :
    (0 ≤ e → 0 ≤ ⌊x+e⌋-⌊x⌋ ∧ ⌊x+e⌋-⌊x⌋ ≤ 1) ∧
    (e < 0 → -1 ≤ ⌊x+e⌋-⌊x⌋ ∧ ⌊x+e⌋-⌊x⌋ ≤ 0) := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · intro h
    exact KroneckerMechanicalBounds.floor_increment_integer_bounds x e 0 1
      (by simpa using h) (by simpa using hu)
  · intro h
    exact KroneckerMechanicalBounds.floor_increment_integer_bounds x e (-1) 0
      (by simpa using hl) (by simpa using h.le)

-- Published TeX, lines 6540, 6549 (calculation)
theorem shifted_grid (j q w s p z : ℝ) (hj : 0 ≤ j) (hj' : j < q)
    (hσ : |s-p/q| < 2/q^2) :
    |w+j*s-z-(w+(j*p/q-z))| = j*|s-p/q| ∧ j*|s-p/q| < 2/q := by
  have hq := hj.trans_lt hj'
  constructor
  · rw [show w+j*s-z-(w+(j*p/q-z)) = j*(s-p/q) by ring, abs_mul, abs_of_nonneg hj]
  · calc
      _ ≤ j*(2/q^2) := mul_le_mul_of_nonneg_left hσ.le hj
      _ < q*(2/q^2) := mul_lt_mul_of_pos_right hj' (by positivity)
      _ = _ := by field_simp

-- Published TeX, line 6560
theorem near_integer_windows (x y η e : ℝ) (h : |x-y| < e)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hnear : x ≤ 2*η ∨ 1-2*η ≤ x) :
    y ∈ Set.Icc (-e) (2*η+e) ∪ Set.Icc (1-2*η-e) (1+e) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rcases hnear with h | h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

-- Published TeX, line 6628
theorem grid_gap (q η : ℝ) (he : 0 < η) (hq : 20/η < q) :
    5/q < η := by
  have h : 0 < q := lt_trans (by positivity) hq
  rw [div_lt_iff₀ h]
  nlinarith [(div_lt_iff₀ he).mp hq]

-- Published TeX, line 6723
theorem pigeonhole_difference (r i j : ℝ) :
    |(j-i)*r-((⌊j*r⌋:ℝ)-⌊i*r⌋)| = |Int.fract (j*r)-Int.fract (i*r)| := by
  unfold Int.fract
  congr 1
  ring

-- Published TeX, line 6728
theorem reduced_error (r p q p' q' N : ℝ) (hq' : 0 < q') (hq : q' ≤ q) (hn : q ≤ N)
    (h : |q*r-p| < 1/N) (hr : p/q=p'/q') :
    |r-p'/q'| < 1/(q*N) ∧ 1/(q*N) ≤ 1/q^2 ∧ 1/q^2 ≤ 1/q'^2 := by
  have hp := hq'.trans_le hq
  have hN := hp.trans_le hn
  rw [←hr, show r-p/q = (q*r-p)/q by field_simp, abs_div, abs_of_pos hp]
  refine ⟨?_,one_div_le_one_div_of_le (by positivity) ?_,one_div_le_one_div_of_le (by positivity) ?_⟩
  · rw [div_lt_iff₀ hp]
    convert h using 1
    field_simp
  · nlinarith [mul_le_mul_of_nonneg_left hn hp.le]
  · nlinarith

-- Published TeX, line 6785
theorem near_rational (s r p q : ℝ) (hs : |s-r| < 1/q^2) (hr : |r-p/q| < 1/q^2) :
    |s-p/q| < 2/q^2 := by
  have h := abs_add_le (s-r) (r-p/q)
  rw [sub_add_sub_cancel] at h
  linarith [show 2/q^2 = 1/q^2 + 1/q^2 by ring]

-- Published TeX, line 7470
theorem pruned_vertices (n l : ℕ) (hl : 2 ≤ l) (hlt : l < n) :
    1 ≤ n-l ∧ n-l ≤ n-2 := by omega

-- Published TeX, line 8206
theorem forest_defect (s c n u : ℤ) (hc : 1 ≤ c) (he : 3*n=n+s-c) (hu : u ≤ 3*n-s) :
    u ≤ n-c ∧ n-c ≤ n-1 := by omega

-- Published TeX, line 9011
theorem glued_graph_size {ι : Type} [Fintype ι] (v e : ι → ℤ) (c : ℤ)
    (h : ∀ i, e i = v i - 1) (hι : (Fintype.card ι:ℤ) = 2*c+1) :
    3*c+(∑ i, e i) = c+(∑ i, v i)-1 := by
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

-- Published TeX, line 9077
theorem block_weight (μ t u a : ℝ) (hμ : 0 ≤ μ) (ht : u+1 ≤ t) (ha : u ≤ a) :
    0 ≤ μ*(t-u-1)+(a-u) :=
  add_nonneg (mul_nonneg hμ (by linarith)) (sub_nonneg.mpr ha)

-- Published TeX, line 10408
theorem flow_remainders (μ t c a l r l' : ℝ) (h : (c+1)*μ=a) :
    μ-l = -(l-μ) ∧ μ-r=a-(r+c*μ) ∧
    l+r-1=(l-t*μ)+(r+t*μ)-1 ∧
    μ-r-l'= -(r+t*μ)-(l'-(t+1)*μ) := by
  exact ⟨by ring, by linarith, by ring, by ring⟩

-- Published TeX, line 10421
theorem flow_telescope (μ : ℝ) (l r : ℕ → ℝ) (n : ℕ) :
    (μ-l 0)+(μ-r n)+(∑ i ∈ Finset.range (n+1), (l i+r i-1))+
      (∑ i ∈ Finset.range n, (μ-r i-l (i+1))) = ((n:ℝ)+2)*μ-((n:ℝ)+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ (fun i => μ-r i-l (i+1)) n]
    push_cast
    linear_combination ih

-- Published TeX, line 11885
theorem support_size {ι : Type*} (s : Finset ι) (d : ι → ℕ) (h : ∀ i ∈ s, 0 < d i) :
    s.card ≤ ∑ i ∈ s, d i := by
  simpa using Finset.sum_le_sum (s:=s) (fun i hi => (show 1 ≤ d i from h i hi))

-- Published TeX, line 12448 (calculation)
theorem positive_constants (A B c t γ γ₀ X : ℝ) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (ht : 0 < t) (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hX : 0 < X) :
    0 < A^2/(8*B*c*t^2) ∧ 0 < 6*A*B*c*γ₀^2/X ∧ 6*A*B*c*γ₀^2/X ≤ 6*A*B*c*γ^2/X := by
  exact ⟨by positivity, by positivity, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) hX.le⟩

end LocalSteps

section Exchange
open KroneckerBoundaryListComparison

-- Published TeX, line 13153
theorem shell_position (u p x : ℕ) (h : p+2 ≤ x) :
    u+2 ≤ u+2+p ∧ u+2+p ≤ u+x := by omega

-- Published TeX, lines 13328, 13332
theorem repair_zero (b a : ℤ) (h : ℕ) (ha : a ≤ b) (hs : a ≤ b+1-h)
    (L : List ℤ) :
    a ≤ b - ((h-1 : ℕ):ℤ) ∧ (h - (h-1) : ℕ) ≤ 1 ∧
    execute [.H 0, .V h] ⟨b,a::L⟩ = some ⟨b+1-h,L⟩ ∧
    execute [.V (h-1), .H 0] ⟨b,a::L⟩ = some ⟨b+1-h+(↑(h-(h-1)) : ℤ),L⟩ := by
  have hu : a ≤ b - ((h-1 : ℕ):ℤ) := by omega
  have e : b+1-h+(↑(h-(h-1)) : ℤ) = b - ((h-1 : ℕ):ℤ) + 1 := by omega
  refine ⟨hu, by omega, ?_, ?_⟩
  · simp [execute,step,hs]
  · rw [e]
    simp [execute,step,hu]

-- Published TeX, lines 13345, 13349
theorem repair_north_first (b a : ℤ) (h s : ℕ) (ha : a ≤ b-h) (L : List ℤ) :
    execute [.V h,.H (s+1)] ⟨b,a::L⟩ =
      some ⟨b-h+1,List.replicate (s+1) (b-h+1) ++ L⟩ ∧
    execute [.H (s+1),.V 0] ⟨b,a::L⟩ =
      some ⟨b+1,List.replicate s (b+1) ++ a::L⟩ := by
  constructor <;> simp [execute, step, ha, List.replicate_succ]

-- Published TeX, lines 13359, 13362
theorem repair_east_first (b a : ℤ) (h s : ℕ) (ha : a ≤ b)
    (hc : b+1 ≤ b+1-(h:ℤ)) (L : List ℤ) :
    h = 0 ∧ execute [.H (s+1), .V h] ⟨b,a::L⟩ =
      some ⟨b+1,List.replicate s (b+1) ++ a::L⟩ ∧
    execute [.V h, .H (s+1)] ⟨b,a::L⟩ =
      some ⟨b+1,List.replicate (s+1) (b+1) ++ L⟩ := by
  have hz : h = 0 := by omega
  subst h
  simp [execute, step, ha, List.replicate_succ]

-- Published TeX, line 13400
theorem equal_credit (b g δ x r : ℤ) (hx : x ≤ b-g) (hr : r ≤ x) :
    b+δ-(g+δ) = b-g ∧ x ≤ b-g ∧ r ≤ x := by omega

-- Published TeX, line 14100
theorem block_thresholds (q c L η : ℝ) (h : max (q+c) (c*(c+1)) ≤ η*L) :
    q+c ≤ η*L ∧ c*(c+1) ≤ η*L := max_le_iff.mp h

-- Published TeX, lines 14144, 14231
theorem deficit_pos (c t x y u v e : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hu : |u| ≤ 2) (hv : |v| < 1)
    (he : 3+t*|x-y| < c*min (y-1) (2-y)) (hb : e = c*(y-1)+t*(y-x)+v-u) :
    0 < e ∧ 0 < c-e ∧ e+(c-e)=c := by
  have h₁ := he.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hc)
  have h₂ := he.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hc)
  have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) ht
  have h₄ := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) ht
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
  exact ⟨by linarith,by linarith,by ring⟩

-- Published TeX, line 14227
theorem complementary_counts (t c x y : ℕ) (hx : x ≤ t) (hy : y ≤ t+c) :
    (t-x)+x=t ∧ (t+c-y)+y=t+c ∧
    ((t+c-y:ℕ):ℤ)-((t-x:ℕ):ℤ) = (c:ℤ)-((y:ℤ)-x) := by omega

-- Published TeX, line 14248
theorem exchange_square (n : ℕ) (f : Fin n → ℤ) (h : ∀ i, |f i| ≤ n) :
    (∑ i, |f i|) ≤ (n:ℤ)^2 := by
  simpa [pow_two] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i))

-- Published TeX, line 14365
theorem exchange_blocks (k η η₀ h L l t c B : ℝ)
    (hh : 0 ≤ h*L) (he : η₀ ≤ η) (he' : 0 ≤ η)
    (hl : h*L ≤ l) (hb : (t+c)^2 ≤ B)
    (hk : k ≤ 7*η₀*h*L+(t+c)^2) : k ≤ 7*η*l+B := by
  linarith [mul_le_mul_of_nonneg_right he hh, mul_le_mul_of_nonneg_left hl he']

/-- Both end boundaries of the middle word are legal when both outer words are nonempty. -/
-- Published TeX, line 14440
theorem exchange_indices (l r i n : ℕ) (hi : i ≤ n) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    1 ≤ l+i ∧ l+i ≤ (l+n+r)-1 := by omega

/-- The exchange at s follows all exchanges with index strictly less than s. -/
-- Published TeX, line 14457
theorem exchange_number (X : Finset ℕ) (s : ℕ) (hs : s ∈ X) :
    1 ≤ 1 + (X.filter (fun t => t < s)).card ∧
      1 + (X.filter (fun t => t < s)).card ≤ X.card := by
  have hlt : X.filter (fun t => t < s) ⊂ X := by
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (lt_irrefl s) (Finset.mem_filter.mp (h hs)).2
  have hc := Finset.card_lt_card hlt
  omega

end Exchange

section ColorProducts
open KroneckerPaperPaths KroneckerNaturalPathGradings

-- Published TeX, line 813
theorem color_product (U : TNEPath) (g : Grading U) (m : ℕ) :
    Nonempty (Col U g m ≃ ((e : GeomEdge U) → Fin (m.choose (g e)))) := by
  let e : ((v : GeomEdge U) → Fin (m.choose (g v))) ≃ Col U g m :=
    Equiv.piCongrRight fun v => KroneckerPaper.paperColorEquiv (m.choose (g v))
  exact ⟨e.symm⟩

-- Published TeX, line 822
theorem color_product_count (U : TNEPath) (g : Grading U) (m : ℕ) [Fintype (GeomEdge U)] :
    Nat.card (Col U g m) = ∏ e : GeomEdge U, m.choose (g e) := by
  classical
  obtain ⟨e⟩ := color_product U g m
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]

end ColorProducts

section PrefixCalculations

-- Published TeX, line 884
theorem prefix_inclusions (S : Set ℕ) (k l : ℕ) (h : k ≤ l) :
    S ∩ Set.Icc 1 k ⊆ S ∩ Set.Icc 1 l ∧ S ∩ Set.Icc 1 l ⊆ S :=
  ⟨fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans h⟩,fun _ hx => hx.1⟩

-- Published TeX, line 2263
theorem translated_interval {α : Type*} (η : ℕ → α) (hi : Function.Injective η)
    (r s r' s' : ℕ) (hrs : r ≤ s) :
    η '' Set.Icc r s ⊆ η '' Set.Icc r' s' ↔ r' ≤ r ∧ s ≤ s' := by
  constructor
  · intro h
    have hr : η r ∈ η '' Set.Icc r' s' := h ⟨r,⟨le_rfl,hrs⟩,rfl⟩
    have hs : η s ∈ η '' Set.Icc r' s' := h ⟨s,⟨hrs,le_rfl⟩,rfl⟩
    obtain ⟨x,hx,e⟩ := hr
    obtain ⟨y,hy,f⟩ := hs
    rw [hi e] at hx
    rw [hi f] at hy
    exact ⟨hx.1,hy.2⟩
  · rintro ⟨hl,hu⟩ _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨hl.trans hx.1,hx.2.trans hu⟩,rfl⟩

-- Published TeX, lines 2954, 3251
theorem copied_heights (H D : ℕ → ℤ) (a n : ℕ) (h : H 0 = 0)
    (hs : ∀ k < n, D (a+k+1) - D (a+k) = H (k+1) - H k) :
    ∀ t ≤ n, D (a+t) - D a = H t := by
  intro t ht
  induction t with
  | zero => simp [h]
  | succ t ih =>
    rw [show a+t.succ=a+t+1 by omega]
    have hstep := hs t ht
    have hp := ih (Nat.le_of_succ_le ht)
    omega

-- Published TeX, line 3268
theorem copied_boundary (H D : ℕ → ℤ) (a k b : ℕ)
    (hc : ∀ t ≤ k, D (a+t) - D a = H t)
    (hb : IsGreatest {i : ℕ | i < k ∧ H i ≤ H k} b) :
    IsGreatest {i : ℕ | i < a+k ∧ D i ≤ D (a+k)} (a+b) := by
  obtain ⟨⟨hl,he⟩,hm⟩ := hb
  have hk := hc k le_rfl
  refine ⟨⟨by omega,?_⟩,?_⟩
  · have := hc b hl.le
    omega
  · intro i hi
    obtain ⟨hil,hid⟩ := hi
    by_cases h : i < a
    · omega
    have hq := hc (i-a) (by omega)
    rw [Nat.add_sub_of_le (by omega : a ≤ i)] at hq
    have : i-a ≤ b := hm ⟨by omega,by omega⟩
    omega

-- Published TeX, line 2989 (calculation)
theorem copied_debt {A B : Type*} (a b : ℕ) (hgrade : a = b)
    (assigned : A ≃ B) : a - Nat.card A = b - Nat.card B := by
  rw [hgrade,Nat.card_congr assigned]

-- Published TeX, lines 2969, 3002, 3028, 3038, 13166
theorem shell_debts (u v : ℕ) :
    (u+1)-u = 1 ∧ (v-1)-(v-1) = 0 ∧ (u+1)-(u+1) = 0 ∧ (∀ n : ℕ, 0-n=0) := by
  exact ⟨by omega,by omega,by omega,fun n => by omega⟩

-- Published TeX, lines 3021, 3063
theorem shell_end_balance (j : ℕ) (s ε : ℤ) (he : ε ≤ s) :
    (1+(j:ℤ)+s)-1 = s+j ∧
    (1+(j:ℤ)+s)+1-(j+1+ε) = 1+s-ε ∧ 1 ≤ 1+s-ε := by omega

-- Published TeX, line 3053
theorem zero_grade_run (B : ℕ → ℤ) (r n : ℕ)
    (hs : ∀ i < n, B (r+i+1) = B (r+i)-0) :
    ∀ i ≤ n, B (r+i) = B r := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show r+i.succ=r+i+1 by omega,hs i hi,sub_zero,ih (Nat.le_of_succ_le hi)]

-- Published TeX, line 5309
theorem loss_comparison (m B x ν d u v c : ℝ) (hm : 0 ≤ m)
    (hν : ν ≤ B) (hd : d ≤ x*B) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    d*u+ν*v+2*m*d*c ≤ x*B*u+B*v+2*m*x*B*c ∧
    x*B*u+B*v+2*m*x*B*c = B*(x*u+v+2*m*x*c) := by
  constructor
  · have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*m*c by positivity)
    linarith [mul_le_mul_of_nonneg_right hd hu, mul_le_mul_of_nonneg_right hν hv]
  · ring

-- Published TeX, line 13184
theorem adjacent_grade_zero (b : ℤ) (h : ℕ) (hle : b ≤ b-(h:ℤ)) : h = 0 := by omega

-- Published TeX, line 13454
theorem final_horizontal (c δ : ℤ) (v : ℕ) :
    KroneckerManuscriptExchangeDefinitions.HStep (v-1) ⟨c+2+δ,[1]⟩ =
      ⟨c+3+δ,List.replicate (v-1) (c+3+δ) ++ [1]⟩ := by
  simp only [KroneckerManuscriptExchangeDefinitions.HStep,show c+2+δ+1=c+3+δ by ring]

/-- A strictly increasing first mismatch cannot stay in [1,n] for n+1
successive misses. No condition is imposed on the mismatch after a hit. -/
-- Published TeX, line 13920
theorem first_arrival {α : Type*} (W : ℕ → α) (Y : α) (n : ℕ) (a : ℕ → ℕ)
    (h₀ : W 0 ≠ Y)
    (bounds : ∀ i ≤ n, W i ≠ Y → 1 ≤ a i ∧ a i ≤ n)
    (progress : ∀ i < n, W i ≠ Y → W (i+1) ≠ Y → a i < a (i+1)) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ W t = Y ∧ ∀ i < t, W i ≠ Y := by
  classical
  have hit : ∃ i, i ≤ n ∧ W i = Y := by
    by_contra h
    have miss : ∀ i ≤ n, W i ≠ Y := fun i hi e => h ⟨i,hi,e⟩
    have grows : ∀ i ≤ n, i+1 ≤ a i := by
      intro i
      induction i with
      | zero =>
        intro hi
        exact (bounds 0 hi (miss 0 hi)).1
      | succ i ih =>
        intro hi
        have h₁ := ih (by omega)
        have h₂ := progress i (by omega) (miss i (by omega)) (miss (i+1) hi)
        omega
    have h₁ := grows n le_rfl
    have h₂ := (bounds n le_rfl (miss n le_rfl)).2
    omega
  obtain ⟨j,hj,hY⟩ := hit
  have h : ∃ i, W i = Y := ⟨j,hY⟩
  have ht := Nat.find_spec h
  have hpos : Nat.find h ≠ 0 := fun e => h₀ (e ▸ ht)
  exact ⟨Nat.find h, by omega, (Nat.find_min' h hY).trans hj, ht, fun _ hi => Nat.find_min h hi⟩

-- Published TeX, line 13925
theorem exchange_list_length {α : Type*} (n : ℕ) (Ω : ℕ → List α) (a b : ℕ → ℕ)
    (hl : ∀ t < n, (Ω t).length = b t - a t) :
    ((List.range n).flatMap Ω).length = ∑ t ∈ Finset.range n, (b t-a t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,Finset.sum_range_succ]
    rw [ih (fun t ht => hl t (by omega))]
    simp [hl n (Nat.lt_succ_self n)]

-- Published TeX, line 13936
theorem exchange_length (A : ℕ → ℕ) (l : ℕ)
    (hs : ∀ i < l, A i = A (i+1)+1) (he : A l = 0) :
    l = A 0 - A l ∧ l = A 0 := by
  have hf (i : ℕ) (hi : i ≤ l) : A 0 = A i+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hs i hi
      have := ih (by omega)
      omega
  have := hf l le_rfl
  omega

end PrefixCalculations

section StructuralSteps

-- Published TeX, line 5105
theorem insertion_range (K A m M : ℕ) (hA : 0 < A)
    (hr : 0 < K+A → 4 ≤ m ∧ M ≤ m-2) : 4 ≤ m ∧ M ≤ m-2 := hr (by omega)

-- The absence of chords gives the stated adjacency rule on the path.
-- Maximal length excludes a neighbor outside the path at either end.
-- Published TeX, line 7458
theorem path_leaves {V : Type*} (adj : V → V → Prop) (p : ℕ → V) (l : ℕ)
    (hl : 2 ≤ l) (hi : Set.InjOn p (Set.Icc 0 l))
    (hc : ∀ i ≤ l, ∀ j ≤ l, adj (p i) (p j) ↔ i+1=j ∨ j+1=i)
    (he : ∀ i, i=0 ∨ i=l → ∀ v, adj (p i) v → ∃ j ≤ l, p j=v) :
    (∃! v, adj (p 0) v) ∧ (∃! v, adj (p l) v) ∧
    ∀ i, 0 < i → i < l → ¬ ∃! v, adj (p i) v := by
  refine ⟨⟨p 1,(hc 0 (by omega) 1 (by omega)).mpr (by omega),?_⟩,
    ⟨p (l-1),(hc l le_rfl (l-1) (by omega)).mpr (by omega),?_⟩,?_⟩
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := he 0 (Or.inl rfl) v hv
    have := (hc 0 (by omega) j hj).mp hv
    exact congrArg p (show j=1 by omega)
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := he l (Or.inr rfl) v hv
    have := (hc l le_rfl j hj).mp hv
    exact congrArg p (show j=l-1 by omega)
  · rintro i hi₁ hi₂ ⟨v,_,hv⟩
    have h₁ := hv _ ((hc i hi₂.le (i-1) (by omega)).mpr (by omega))
    have h₂ := hv _ ((hc i hi₂.le (i+1) (by omega)).mpr (by omega))
    have : i-1=i+1 := hi ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (h₁.trans h₂.symm)
    omega

open KroneckerManuscriptQuiverDefinitions
open KroneckerManuscriptQuiverDefinitions.Representation

-- Published TeX, lines 7840, 7844, 7886
theorem restriction_spaces {Q : KroneckerManuscriptQuiverDefinitions.Quiver} (U : Set Q.Vert)
    (R : KroneckerManuscriptQuiverDefinitions.Representation (Q.fullSubquiver U))
    (v : (Q.fullSubquiver U).Vert) :
    (∀ x, (extZeroAt U R v).symm (extZeroAt U R v x) = x) ∧
    (∀ y, extZeroAt U R v ((extZeroAt U R v).symm y) = y) :=
  ⟨fun x => (extZeroAt U R v).symm_apply_apply x,
   fun y => (extZeroAt U R v).apply_symm_apply y⟩

-- Published TeX, line 7902
theorem extension_commutes {Q : KroneckerManuscriptQuiverDefinitions.Quiver} (U : Set Q.Vert)
    (R : Supported U) (e : Q.Arrow) :
    ((supportedUnitInv U R).vertexMap (Q.target e)).comp ((ExtZero U (Res U R.rep)).arrow e) =
    (R.rep.arrowOverHom (Quiver.Hom.id Q) e).comp ((supportedUnitInv U R).vertexMap (Q.source e)) :=
  (supportedUnitInv U R).commutes e

-- Published TeX, lines 7872, 7919
theorem subrepresentation_inverses {Q : KroneckerManuscriptQuiverDefinitions.Quiver} (U : Set Q.Vert) (R : Supported U) :
    Function.LeftInverse (extendSubrep U R) (restrictSubrep U R.rep) ∧
    Function.RightInverse (extendSubrep U R) (restrictSubrep U R.rep) :=
  ⟨(subrepEquivalence U R).left_inv,(subrepEquivalence U R).right_inv⟩

-- Published TeX, lines 10591, 10605
theorem covering_fibers {Q T : KroneckerManuscriptQuiverDefinitions.Quiver} (p : Quiver.Covering Q T) (v : Q.Vert) :
    Function.Bijective (Quiver.sourceFiberMap p.toHom v) ∧
    Function.Bijective (Quiver.targetFiberMap p.toHom v) :=
  ⟨p.source_bijective v,p.target_bijective v⟩

-- Published TeX, lines 10600, 10614
theorem covering_endpoints {Q T : KroneckerManuscriptQuiverDefinitions.Quiver} (p : Quiver.Covering Q T)
    (e : Q.Arrow) (a : T.Arrow) (h : p.edge e = a) :
    p.vertex (Q.target e) = T.target a ∧ p.vertex (Q.source e) = T.source a :=
  ⟨(p.map_target e).symm.trans (congrArg T.target h),
   (p.map_source e).symm.trans (congrArg T.source h)⟩

end StructuralSteps

section Incidences
open KroneckerSelectedIncidenceForest KroneckerBipartiteIncidence

-- Published TeX, line 8196
theorem selected_edges {I J : Type*} [Fintype J] (R : I → J → Prop) (s : Finset I)
    (i : s) (j : neighbors R s) :
    (incidenceGraph (selectedRelation R s)).Adj (.inl i) (.inr j) ↔ R i.val j.val := Iff.rfl

-- Published TeX, line 8302
theorem zero_sum_coordinates {I : Type} [Fintype I] [DecidableEq I] (i j : I) (h : i ≠ j) :
    let v := fun k : I => (if k=i then (1:ℂ) else 0) - (if k=j then (1:ℂ) else 0)
    (∑ k, v k) = 0 ∧ v i = 1 := by
  simp [Finset.sum_sub_distrib,h]

end Incidences

section Bijections

-- Published TeX, line 9214
theorem recoloring_fiber {E V C : Type*} (t : E → V) (c : E → C)
    (σ : Equiv.Perm C) (v : V) (d : C) :
    {e | t e = v ∧ σ (c e) = σ d} = {e | t e = v ∧ c e = d} := by
  ext e
  exact and_congr Iff.rfl σ.injective.eq_iff

-- Published TeX, line 9542
theorem leaf_monomial {R : Type*} [CommMonoid R] (y : Fin 3 → R) (u v : Fin 3 → ℕ)
    (hv : ∀ e, u e = v e) :
    (∏ e, (y e)^(u e)) = ∏ e, (y e)^(v e) := by rw [funext hv]

-- Published TeX, line 9829
theorem retained_partition {V : Type*} (L : Set V) :
    (Set.univ : Set V) = Lᶜ ∪ L ∧ Disjoint Lᶜ L := by
  constructor
  · ext v
    simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
    exact or_comm.mp (Classical.em (v ∈ L))
  · exact Set.disjoint_left.mpr (fun _ h hl => h hl)

section LeafTransport
open KroneckerProperColoredReflection KroneckerColoredIncidenceIso
open KroneckerRetainedVacantSlots KroneckerRetainedBlockSupport KroneckerSlotIsoTransport
attribute [local instance] Classical.propDecidable

/-- Transport through the two slot-to-leaf bijections using q and its inverse
gives mutually inverse maps on the actual leaf sets. -/
-- Published TeX, line 9849
theorem leaf_inverse {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {R : I → J → Prop} {R' : I' → J' → Prop}
    {C : ProperColoring R} {C' : ProperColoring R'}
    (h3 : ∀ i, Fintype.card {j // R i j} = 3) (h3' : ∀ i, Fintype.card {j // R' i j} = 3)
    (q : ColoredIso (retainedColoring C) (retainedColoring C')) :
    let E := actualSlotLeafEquiv C h3
    let E' := actualSlotLeafEquiv C' h3'
    let η := E.symm.trans ((slotEquiv q).trans E')
    let η' := E'.symm.trans ((slotEquiv q.symm).trans E)
    (∀ x, η' (η x) = x) ∧ (∀ y, η (η' y) = y) := by
  let η := (actualSlotLeafEquiv C h3).symm.trans
    ((slotEquiv q).trans (actualSlotLeafEquiv C' h3'))
  exact ⟨η.symm_apply_apply, η.apply_symm_apply⟩

end LeafTransport

-- Published TeX, lines 9897, 9903
theorem coordinate_transport {A B : Type*} [Fintype A] [Fintype B] (q : A ≃ B) :
    ∃ h : {z : A → ℂ // ∑ i, z i = 0} ≃ {w : B → ℂ // ∑ j, w j = 0},
      (∀ z j, (h z).val j = z.val (q.symm j)) ∧
      (∀ w i, (h.symm w).val i = w.val (q i)) := by
  let h : {z : A → ℂ // ∑ i, z i = 0} ≃ {w : B → ℂ // ∑ j, w j = 0} := {
    toFun := fun z => ⟨fun j => z.val (q.symm j), (q.symm.sum_comp z.val).trans z.property⟩
    invFun := fun w => ⟨fun i => w.val (q i), (q.sum_comp w.val).trans w.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      funext i
      exact congrArg z.val (q.symm_apply_apply i)
    right_inv := by
      intro w
      apply Subtype.ext
      funext j
      exact congrArg w.val (q.apply_symm_apply j) }
  exact ⟨h,fun _ _ => rfl,fun _ _ => rfl⟩

-- Published TeX, line 14513
theorem three_budget (P K k s : ℕ) (hd : s ≤ K + 3*k) (hb : K + 4*k ≤ P) :
    0 ≤ s ∧ s ≤ K+3*k ∧ K+3*k ≤ P-k := by omega

end Bijections

end KroneckerDisplayCalculations
