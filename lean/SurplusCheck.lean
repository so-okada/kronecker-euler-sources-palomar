module

public import KroneckerSurplus
public import HPrecursorCheck

/-!
Print axiom dependencies for the surplus formula, nonnegativity for connected gradings,
and translation invariance in Section 2, and for the limit and continuity conclusion of
Theorem 1.1.
-/

@[expose] public section


#print axioms KroneckerPaperPathGradings.surp_formula
#print axioms KroneckerPaperPathGradings.connectedGrade_surp
#print axioms KroneckerPaperPathGradings.connectedGrade_surp_nonnegative
#print axioms KroneckerPaperPathGradings.surp_translate
#print axioms KroneckerReadableMain.semantic_main
