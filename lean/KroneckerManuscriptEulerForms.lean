module

public import KroneckerManuscriptQuiverDefinitions

@[expose] public section


/-!
# Euler and Tits forms

Define the integer-valued forms for a finite quiver and identify their values on the reflected
zero-sum blocks.

PDF references:
- Definition 7.22 (`def:euler-tits-forms`, p. 107)
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KroneckerManuscriptQuiverDefinitions.Quiver

/-- Definition 7.22(1). The Euler form on two integral vectors subtracts the
source-to-target sum over arrows from the sum of products at vertices. -/
def EulerForm (H : Quiver) [Fintype H.Vert] [Fintype H.Edge]
    (d δ : H.Vert → ℤ) : ℤ :=
  (∑ v, d v * δ v) - ∑ e, d (H.source e) * δ (H.target e)

/-- Definition 7.22(2). The Tits quadratic form evaluates the Euler form on two copies of
the same vector. -/
def TitsForm (H : Quiver) [Fintype H.Vert] [Fintype H.Edge]
    (d : H.Vert → ℤ) : ℤ := H.EulerForm d d

theorem tits_eq_euler (H : Quiver) [Fintype H.Vert] [Fintype H.Edge]
    (d : H.Vert → ℤ) : H.TitsForm d = H.EulerForm d d := rfl

end KroneckerManuscriptQuiverDefinitions.Quiver

namespace KroneckerManuscriptEulerForms
open KroneckerManuscriptQuiverDefinitions KroneckerLinearCoverBlocks
open KroneckerSparseBlockQuiver KroneckerCoverTitsForm

/-- Definition 7.22. The support quiver of a block on which the Euler and Tits forms are
evaluated. -/
@[reducible] def supportQuiver (B : LinearCoverBlock) : Quiver where
  Vert := Vertex B
  Edge := Arrow B
  delta a := (source B a,target B a)

instance (B : LinearCoverBlock) : Fintype (supportQuiver B).Vert :=
  inferInstanceAs (Fintype (Vertex B))
instance (B : LinearCoverBlock) : Fintype (supportQuiver B).Edge :=
  by classical exact inferInstanceAs (Fintype (Arrow B))

/-- Definition 7.22. The integral dimension vector of a block on its support quiver for
evaluating the Euler and Tits forms. -/
def dimension (B : LinearCoverBlock) (v : (supportQuiver B).Vert) : ℤ :=
  Module.finrank ℂ (vertexSpace B v)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem block_tits_eq (B : LinearCoverBlock) :
    (supportQuiver B).TitsForm (dimension B) = titsForm B := by
  simpa only [Quiver.TitsForm,Quiver.EulerForm,supportQuiver,dimension,
    Quiver.source,Quiver.target,pow_two] using sparse_euler_form B

theorem block_tits_one (B : LinearCoverBlock) (h : titsForm B = 1) :
    (supportQuiver B).TitsForm (dimension B) = 1 := (block_tits_eq B).trans h

end KroneckerManuscriptEulerForms

#print axioms KroneckerManuscriptQuiverDefinitions.Quiver.EulerForm
#print axioms KroneckerManuscriptQuiverDefinitions.Quiver.TitsForm
#print axioms KroneckerManuscriptQuiverDefinitions.Quiver.tits_eq_euler
#print axioms KroneckerManuscriptEulerForms.supportQuiver
#print axioms KroneckerManuscriptEulerForms.dimension
#print axioms KroneckerManuscriptEulerForms.block_tits_eq
#print axioms KroneckerManuscriptEulerForms.block_tits_one
