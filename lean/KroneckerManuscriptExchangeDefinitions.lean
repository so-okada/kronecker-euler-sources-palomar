module

public import KroneckerBoundaryListComparison
public import KroneckerExchangeIntermediateLemma

@[expose] public section


/-!
# Lists and adjacent exchanges in a shell

Definitions 9.2 and 9.5 give the balance lists and the data for a shell exchange.
The prefix and suffix locate the pair, and `right` selects its orientation. The
index `RepairIdx` in `KroneckerManuscriptCurrentNotation` counts vertical edges.

PDF references:
- Definition 9.2 (`def:balance-operations`, p. 173)
- Definition 9.5 (`def:shell-adjacent-exchange`, p. 175)
-/

noncomputable section
set_option autoImplicit false
namespace KroneckerManuscriptExchangeDefinitions
open KroneckerDebtUnits KroneckerStack

/-- Definition 9.2. Finite ordered lists of integers, including the empty list. -/
abbrev IntList := List ℤ
/-- Definition 9.2. A balance state in the occurrence model. -/
abbrev BalState := UnitState

/-- Definition 9.2. The boundary balance list represented by a compressed stack state. -/
def BalList (z : State) : IntList := units z.stack

theorem flatten_stack (z : State) : (flatten z).stack = BalList z := rfl

/-- Definition 9.2(3). The horizontal step increases the balance by one and prepends `s`
copies of the new balance to the list. -/
def HStep (s : ℕ) (z : BalState) : BalState :=
  ⟨z.balance + 1, List.replicate s (z.balance + 1) ++ z.stack⟩
/-- Definition 9.2(4). The vertical step of grade `h` is defined when the list has a first
entry and that entry is at most the current balance minus `h`. -/
def VDomain (h : ℕ) (z : BalState) : Prop :=
  ∃ a L, z.stack = a :: L ∧ a ≤ z.balance - (h : ℤ)
/-- Definition 9.2(4). On its domain the vertical step subtracts `h` from the balance and
removes the first list entry. -/
def VStep (h : ℕ) (z : {z : BalState // VDomain h z}) : BalState :=
  ⟨z.val.balance - (h : ℤ), z.val.stack.tail⟩
/-- Definition 9.2(5). The lists have equal length, and each entry of `L'` is at most the
corresponding entry of `L` plus `δ`. The manuscript takes `δ` nonnegative. -/
def ListComparison (δ : ℤ) (L L' : IntList) : Prop :=
  List.Forall₂ (fun a a' => a' ≤ a + δ) L L'

theorem horizontal_step (s : ℕ) (z : BalState) :
    KroneckerBoundaryListComparison.step z (.H s) = some (HStep s z) := rfl

theorem vertical_step (h : ℕ) (z : {z : BalState // VDomain h z}) :
    KroneckerBoundaryListComparison.step z.val (.V h) = some (VStep h z) := by
  obtain ⟨a, L, hs, ha⟩ := z.property
  simp [KroneckerBoundaryListComparison.step, VStep, hs, ha]

theorem comparison_iff (δ : ℤ) (z z' : BalState) :
    KroneckerBoundaryListComparison.Compared δ z z' ↔
      z'.balance = z.balance + δ ∧ ListComparison δ z.stack z'.stack := Iff.rfl

/-- Definition 9.5. The step lists P and Q specify the prefix and suffix. The flag `right`
selects (EN, NE) when true and (NE, EN) when false. The two `Fin 2` indices encode shell
lengths 1 and 2. -/
structure AdjShellExch where
  P : List Bool
  Q : List Bool
  origin : KroneckerPaperPaths.LatticePoint
  u : Fin 2
  v : Fin 2
  right : Bool

/-- Definition 9.5. The adjacent exchange on step lists, with one added to each shell length
index in `Fin 2`. The input origin is kept separately. -/
def AdjShellExch.spec (ξ : AdjShellExch) :
    KroneckerWrappedExchangeWitness.ExchangeSpec 3 :=
  KroneckerAdjacentExchangeLemma.spec ξ.right ξ.P ξ.Q (ξ.u.val+1) (ξ.v.val+1)
    (by have := ξ.u.isLt; omega) (by have := ξ.v.isLt; omega)

/-- Definition 9.5(7). The zero-based index in the word model. For connected gradings with grades
at most three, `RepairIdx` is this index plus one. -/
abbrev repairIndex := KroneckerExchangeIntermediateLemma.changeIndex
abbrev repairIndex_horizontal := @KroneckerExchangeIntermediateLemma.changeIndex_sameDebt
abbrev balance_operations_comparison := @KroneckerBoundaryListComparison.execute_comparison
end KroneckerManuscriptExchangeDefinitions

#print axioms KroneckerManuscriptExchangeDefinitions.HStep
#print axioms KroneckerManuscriptExchangeDefinitions.BalList
#print axioms KroneckerManuscriptExchangeDefinitions.flatten_stack
#print axioms KroneckerManuscriptExchangeDefinitions.VDomain
#print axioms KroneckerManuscriptExchangeDefinitions.VStep
#print axioms KroneckerManuscriptExchangeDefinitions.ListComparison
#print axioms KroneckerManuscriptExchangeDefinitions.horizontal_step
#print axioms KroneckerManuscriptExchangeDefinitions.vertical_step
#print axioms KroneckerManuscriptExchangeDefinitions.comparison_iff
#print axioms KroneckerManuscriptExchangeDefinitions.AdjShellExch
#print axioms KroneckerManuscriptExchangeDefinitions.AdjShellExch.spec
#print axioms KroneckerManuscriptExchangeDefinitions.repairIndex
#print axioms KroneckerManuscriptExchangeDefinitions.repairIndex_horizontal
#print axioms KroneckerManuscriptExchangeDefinitions.balance_operations_comparison
