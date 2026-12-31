module

public import KroneckerManuscriptSlotBounds

@[expose] public section


/-!
# Admissible marked-count bounds

Admissible accepts real sequences p and q. The application uses the one-slot and same-color
two-slot counts. The exponential base is 256/27; the threshold N is positive.

PDF references:
- Definition 7.52 (`def:admissible-pairs`, p. 137)
-/
noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptAdmissiblePairs
open KroneckerManuscriptSlotBounds
open KroneckerReflectedSingleSlotCounts KroneckerReflectedPairSlotCounts

/-- Definition 7.52. A positive pair gives both lower bounds on the prescribed sequences at
every integer index from the threshold onward. -/
def Admissible (p q : ℕ → ℝ) (N : ℕ+) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧
  (∀ j : ℕ, (N : ℕ) ≤ j → A * (256 / 27 : ℝ)^j * (j : ℝ)^(-3/2 : ℝ) ≤ p j) ∧
  (∀ j : ℕ, (N : ℕ) ≤ j → B * (256 / 27 : ℝ)^j * (j : ℝ)^(-1/2 : ℝ) ≤ q j)

/-- Definition 7.42(1). The real-valued count of single slots of a prescribed color in the
finite table model. Color zero gives the first sequence in the application of Definition
7.52. -/
def singleCount (d : Fin 3) (j : ℕ) : ℝ :=
  Fintype.card (SingleSlotClass (Fin (j+1)) (Fin (2*(j+1)+1)) d)

/-- Definition 7.42(2). The real-valued count of pairs of slots of the same prescribed color
in the finite table model. Color zero gives the second sequence in the application of
Definition 7.52. -/
def equalPairCount (d : Fin 3) (j : ℕ) : ℝ :=
  Fintype.card (PairSlotClass (Fin (j+1)) (Fin (2*(j+1)+1)) d d)

theorem admissible_iff_slotBounds (A B : ℝ) (d : Fin 3) :
    Admissible (singleCount d) (equalPairCount d) 256 A B ↔
      0 < A ∧ 0 < B ∧ SlotBounds256 A B := by
  constructor
  · rintro ⟨hA, hB, hp, hq⟩
    exact ⟨hA, hB, from_one_color A B d hp hq⟩
  · rintro ⟨hA, hB, hp, hq⟩
    exact ⟨hA, hB, fun j hj => hp j hj d, fun j hj => hq j hj d d⟩

end KroneckerManuscriptAdmissiblePairs

#print axioms KroneckerManuscriptAdmissiblePairs.Admissible
#print axioms KroneckerManuscriptAdmissiblePairs.singleCount
#print axioms KroneckerManuscriptAdmissiblePairs.equalPairCount
#print axioms KroneckerManuscriptAdmissiblePairs.admissible_iff_slotBounds
