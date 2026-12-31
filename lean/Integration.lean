module

public import CurrentManuscriptCheck
public import KroneckerManuscriptTreeBridge

/-!
Check the category instances for quiver representations and colored representations in
Section 7. Display the types of three results on source-trivalent trees and print axiom
dependencies for the fixed and general forms of the limit and continuity conclusion of
Theorem 1.1.
-/

@[expose] public section


open KroneckerManuscriptQuiverDefinitions
example (Q : Quiver) : CategoryTheory.Category (Representation Q) := inferInstance
example {C : Type} (Q : ColoredQuiver C) : CategoryTheory.Category (ColRep Q) := inferInstance
#check Graph.SourceTrivalentTree.source_dimension_bound
#check Graph.SourceTrivalentTree.coordinate_vanishes
#check Graph.SourceTrivalentTree.induced_forest
#print axioms KroneckerReadableMain.main
#print axioms KroneckerReadableMain.semantic_main
