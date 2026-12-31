module

public import Mathlib

/-!
# On Douglas’ conjecture for m-Kronecker quivers

The six statements specify Theorems 1.1, 5.12, and 6.9, Claims 1 and 2 of
Theorem 7.82, and Corollary 10.12. The numbering follows the published
manuscript at `726a0b7c`. The definitions use the stable orbit space of
Section 2.1 and the connected colored counts of Definition 2.12.
The proofs are in `Solution.lean`.
-/

@[expose] public section
set_option autoImplicit false

/- These two definitions and the periodic path model below reproduce the
published definitions under their original names. The Solution imports
them from the proof development. -/
namespace KroneckerRealReflectionDynamics
/-- Definition 10.1(1). The slope step t ↦ 1/(m−t) on the interior interval. -/
noncomputable def step (m r : ℝ) : ℝ := (m-r)⁻¹
end KroneckerRealReflectionDynamics

namespace KroneckerRealReflectionIterates
open KroneckerRealReflectionDynamics
/- The proof library puts orbit and repeatRuns in separate modules.
Scope this option to the noncomputable orbit so that repeatRuns gets
its own Nat matcher here too. -/
set_option bootstrap.genMatcherCode false in
/-- Definition 10.1(1). Iterate the slope step n times, starting at r for n = 0. -/
noncomputable def orbit (m r : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => step m (orbit m r n)
end KroneckerRealReflectionIterates

namespace KroneckerStack
/-- Definitions 2.2 and 2.4(2). A horizontal or vertical step with a nonnegative integer
grade. -/
inductive Edge where
  | H (grade : ℕ)
  | V (grade : ℕ)
  deriving DecidableEq, Repr
/-- Definition 2.4(2). The grade at this edge, independent of its orientation. -/
def Edge.grade : Edge → ℕ
  | .H g => g
  | .V g => g
/-- The stack record for Definition 2.10. A pending horizontal edge carries its unpaid debt
and the balance at its creation. -/
structure Node where
  debt : ℕ
  baseline : ℤ
  deriving DecidableEq, Repr
/-- Definitions 2.4(3) and 2.10. The boundary balance and the stack of pending horizontal
edges, with the most recent one first. -/
structure State where
  balance : ℤ
  stack : List Node
  deriving DecidableEq, Repr
/-- Every step fails on an empty stack. Otherwise an east step adds one to the
balance and opens a node if its grade is positive. A north step subtracts its
grade from the balance and pays one unit of the top node’s debt. It succeeds
exactly when that debt is positive and the new balance is at least the node’s
baseline. A fully paid node leaves the stack. -/
def step (s : State) (e : Edge) : Option State :=
  match s.stack with
  | [] => none
  | t :: ts =>
    match e with
    | .H g =>
      some ⟨s.balance + 1,
        if g = 0 then t :: ts else ⟨g, s.balance + 1⟩ :: t :: ts⟩
    | .V g =>
      if 0 < t.debt ∧ t.baseline ≤ s.balance - (g : ℤ) then
        some ⟨s.balance - (g : ℤ),
          if t.debt = 1 then ts else ⟨t.debt - 1, t.baseline⟩ :: ts⟩
      else none
/-- Read the edges left to right, failing on the first invalid step. -/
def execute : List Edge → State → Option State
  | [], s => some s
  | e :: es, s => (step s e).bind (execute es)
/-- Definition 2.12. Accept a word with grades at most m if its first edge is horizontal of
positive grade, execution succeeds, the stack closes at the end, and the final balance
is at least one. Return the final balance minus one. -/
def accept (m : ℕ) (es : List Edge) : Option ℕ := do
  if !(es.all fun e => e.grade ≤ m) then none
  else match es with
  | .H g :: rest =>
    if g = 0 then none else do
      let s ← execute rest ⟨1, [⟨g, 1⟩]⟩
      if s.stack = [] ∧ 1 ≤ s.balance then some (s.balance - 1).toNat else none
  | _ => none
/-- Definition 2.12(1)–(2) with grades bounded by m. Acceptance with surplus c agrees with
the height and node conditions by `PalomarKronecker.stack_iff_height` in the Solution. -/
def Connected (m : ℕ) (es : List Edge) (c : ℕ) : Prop := accept m es = some c
/-- Definition 2.2(4). The orientations of a simple run of positive length r are one east
step followed by r north steps. At r = 0 the list contains just the east step. -/
def runShape (r : ℕ) : List Bool := true :: List.replicate r false
end KroneckerStack

namespace KroneckerColoring
open KroneckerStack
/-- Definition 2.4(4). A grade g between 0 and m together with one of binomial(m,g) colors.
Adding one to the zero-based color index gives the manuscript label. -/
abbrev Palette (m : ℕ) := (g : Fin (m+1)) × Fin (Nat.choose m g.val)
/-- Definition 2.4(4). A grade and a color at each of the n edge positions. -/
abbrev Coloring (m n : ℕ) := Fin n → Palette m
/-- Forget the label of a colored grade. -/
def grade {m : ℕ} (x : Palette m) : ℕ := x.1.val
/-- Apply a grade to an orientation (true for east). -/
def paint {m : ℕ} (h : Bool) (x : Palette m) : Edge :=
  if h then Edge.H (grade x) else Edge.V (grade x)
/-- The graded edges in order, forgetting the labels. -/
def word {m n : ℕ} (shape : ℕ → Bool) (g : Coloring m n) : List Edge :=
  List.ofFn (fun i : Fin n => paint (shape i.val) (g i))
end KroneckerColoring

namespace KroneckerWordCounts
open KroneckerStack KroneckerColoring
/-- Orientations indexed from zero and extended by north steps beyond the path. -/
def pathShape (U : List Bool) (i : ℕ) : Bool := U.getD i false
/-- Definition 2.4. The graded word in the order of the edges of U, with the color labels
forgotten. -/
def pathWord {m : ℕ} (U : List Bool) (g : Coloring m U.length) : List Edge :=
  word (pathShape U) g
/-- Definition 2.12(3). `CtdColGr_{m,c}(U)` consists of the connected colored gradings of U with surplus c. -/
abbrev ConnectedColorings (m : ℕ) (U : List Bool) (c : ℕ) :=
  {g : Coloring m U.length // Connected m (pathWord U g) c}
/-- Definition 2.12(3). `CtdColCount_{m,c}(U)` counts these gradings, distinguishing their labels. -/
noncomputable def pathCount (m : ℕ) (U : List Bool) (c : ℕ) : ℕ :=
  Nat.card (ConnectedColorings m U c)
/-- Definition 2.2(3)–(4). The concatenation of the runs in order, represented by their
orientations. -/
def runWord (rs : List ℕ) : List Bool := rs.flatMap runShape
/-- Definition 2.12(3). The number of connected colored gradings of the run list with
surplus c. -/
noncomputable def runCount (m : ℕ) (rs : List ℕ) (c : ℕ) : ℕ :=
  pathCount m (runWord rs) c
end KroneckerWordCounts

namespace KroneckerPeriodicWords
open KroneckerWordCounts
/-- Definition 2.2(3). Concatenating j copies of the run list W gives the empty list at j =
0. -/
def repeatRuns (W : List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => repeatRuns W j ++ W
/-- Definition 5.3(2). The connected colored count of surplus zero for j copies of W. Taking
W to be the rational period gives the count used in Theorem 5.12. -/
noncomputable def periodicCount (m : ℕ) (W : List ℕ) (j : ℕ) : ℕ :=
  runCount m (repeatRuns W j) 0
end KroneckerPeriodicWords

namespace KroneckerPeriodicLog
open KroneckerPeriodicWords
/-- Theorem 5.12. The natural logarithm of the connected colored count of j periods, before
division by the number of periods. -/
noncomputable def periodicLog (m : ℕ) (W : List ℕ) (j : ℕ) : ℝ :=
  Real.log (periodicCount m W j : ℝ)
end KroneckerPeriodicLog


namespace KroneckerMechanicalRuns
/-- Definition 5.3(1). The floor of u + i · s at boundary i for slope s and intercept u. -/
noncomputable def mechanicalPrefix (s u : ℝ) (i : ℕ) : ℤ := ⌊u+(i : ℝ)*s⌋
/-- Definition 5.3(1). The floor difference at Lean index i is the run length at manuscript index i+1. -/
noncomputable def mechanicalRun (s u : ℝ) (i : ℕ) : ℤ := mechanicalPrefix s u (i+1)-mechanicalPrefix s u i
end KroneckerMechanicalRuns

namespace KroneckerMechanicalWords
open KroneckerMechanicalRuns
/-- Definition 5.3(1). The floor increment at zero-based index i as a natural number. For a
nonnegative slope the conversion preserves the increment. -/
noncomputable def natRun (s u : ℝ) (i : ℕ) : ℕ := (mechanicalRun s u i).toNat
/-- Definition 5.3(1). The n mechanical run lengths beginning at manuscript index start+1. -/
noncomputable def mechanicalWord (s u : ℝ) (start n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => natRun s u (start+i.val))
end KroneckerMechanicalWords

namespace KroneckerRationalWordRotation
open KroneckerMechanicalWords
/-- Definition 5.3(2). The q run lengths of `RatRun(p,q)` at slope p/q and intercept zero. -/
noncomputable def rationalPeriod (p q : ℕ) : List ℕ :=
  mechanicalWord ((p : ℝ)/(q : ℝ)) 0 0 q
end KroneckerRationalWordRotation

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
  sorry

/-- Theorem 6.9. For m ≥ 4 the joint limit exists in ℝ at every irrational slope in (1, m −
2). -/
theorem theorem_6_9 (m : ℕ) (hm : 4 ≤ m) (r : ℝ)
    (hirr : Irrational r) (hr : 1 < r ∧ r < (m - 2 : ℕ)) :
    ∃ L : ℝ, JointLimit m r L := by
  sorry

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
  sorry

/-- Theorem 7.82, Claim 1. For three arrows, one pair of constants in (0, 1] gives the lower
bound for every coprime a and k with k ≥ 2 and a ≥ 100000k. -/
theorem theorem_7_82_finite :
    ∃ C q : ℝ, 0 < C ∧ C ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧
      ∀ a k : ℕ, 2 ≤ k → 100000*k ≤ a → a.Coprime k →
        C * (256/27 : ℝ)^a * ((k : ℝ)/a)^(5/2 : ℝ) * q^(k-1) ≤
          centralEuler a k := by
  sorry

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
  sorry

/-- Corollary 10.12. Every joint limit at an interior slope satisfies the upper bound in
terms of the principal slope of Definition 10.1 and the binomial entropy expression of
Definition 10.11. -/
theorem corollary_10_12 (m : ℕ) (hm : 3 ≤ m) (r L : ℝ)
    (hr : r ∈ Set.Ioo (lower m) (upper m)) (hL : JointLimit m r L) :
    let s := principal m r
    L ≤ entropy m s / Real.sqrt ((m : ℝ)*s - 1 - s^2) *
      Real.sqrt ((upper m - r) * (r - lower m)) := by
  sorry

end PalomarKronecker
end
