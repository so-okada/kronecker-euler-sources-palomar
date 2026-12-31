module

public import KroneckerIntegerSlopeFamily

/-!
Display types and axiom dependencies for the frame edit cost and convergence of the
slopes of `(a, M * a + 1)` to `M` from above in Section 5.
-/

@[expose] public section


#check KroneckerIntegerSlopeFamily.edit_cost
#print axioms KroneckerIntegerSlopeFamily.edit_cost
#check KroneckerIntegerSlopeFamily.ratio_above
#print axioms KroneckerIntegerSlopeFamily.ratio_above
#check KroneckerIntegerSlopeFamily.ratio_limit
#print axioms KroneckerIntegerSlopeFamily.ratio_limit
