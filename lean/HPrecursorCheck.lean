module

public import KroneckerHPrecursor
public import InsertionConventionCheck
public import StatementAudit
public import KroneckerReadableMain

/-!
Print axiom dependencies for the Section 2 results on existence, uniqueness, node paths,
and debt of horizontal precursors, and for the limit and continuity conclusion of
Theorem 1.1.
-/

@[expose] public section


#print axioms KroneckerPaperPathGradings.isHPrecursor_iff
#print axioms KroneckerPaperPathGradings.hPrecursor_unique
#print axioms KroneckerPaperPathGradings.hPrecursor_exists_iff
#print axioms KroneckerPaperPathGradings.hPrecursor_nodePath_edges
#print axioms KroneckerPaperPathGradings.hPrecursor_debt_formula
#print axioms KroneckerReadableMain.semantic_main
