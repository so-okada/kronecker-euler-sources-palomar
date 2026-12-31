module

public import KroneckerManuscriptArrowOperators

/-!
Print the axiom dependencies of the Section 7 constructions for adding and deleting
arrows, gluing representations, and specifying the added maps.
-/

@[expose] public section

open KroneckerManuscriptQuiverDefinitions
#print axioms Quiver.underGIso
#print axioms ColoredQuiver.vacant_iff
#print axioms ColoredQuiver.added_mem
#print axioms Representation.AddArrow
#print axioms Representation.DelArrow
#print axioms GlueData.Glue
#print axioms GlueData.new_map_nonzero
#print axioms Graph.ColoredSourceTrivalentTree.ZS
#print axioms ZeroSumGlueData.Glue
#print axioms ZeroSumGlueData.block_map
#print axioms ZeroSumGlueData.new_map
