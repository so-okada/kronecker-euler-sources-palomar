module

public import KroneckerManuscriptGluingStability

/-!
Print axiom dependencies for the Section 7 comparison of subrepresentations, dimensions,
and stability of glued representations with the coordinate and positive flow criteria.
-/

@[expose] public section

open KroneckerManuscriptQuiverDefinitions
#print axioms nonzero_complex_map_mem
#print axioms ZeroSumGlueData.added_invariant_iff
#print axioms ZeroSumGlueData.subrepEquiv
#print axioms ZeroSumGlueData.group_source_dimension
#print axioms ZeroSumGlueData.group_sink_dimension
#print axioms ZeroSumGlueData.full_source_dimension
#print axioms ZeroSumGlueData.full_sink_dimension
#print axioms ZeroSumGlueData.stability_iff_old_model
#print axioms ZeroSumGlueData.coordinateSubrepEquiv
#print axioms ZeroSumGlueData.stability_iff_coordinate_block
#print axioms ZeroSumGlueData.stability_iff_positive_flow
#print axioms ZeroSumGlueData.stability_iff_positive_edge_flow
#print axioms ZeroSumGlueData.slope_matches_manuscript
#print axioms ZeroSumGlueData.total_dimension_pair
