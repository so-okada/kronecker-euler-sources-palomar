module

public import KroneckerManuscriptNotation

/-!
Print axiom dependencies for flow sums, colored isomorphism classes, and morphisms of
marked colored representations in Section 7.
-/

@[expose] public section

open KroneckerManuscriptQuiverDefinitions
#print axioms Graph.FlowSumEquations
#print axioms Graph.FlowWithSums
#print axioms CIsomClass
#print axioms MarkedCIsom
#print axioms MarkedColRep.category
#print axioms MarkedColRep.Hom.comp
