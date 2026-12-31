module

public import KroneckerManuscriptFurtherDefinitions

/-!
Print axiom dependencies for directed paths, traversals, colored branches, restriction,
and extension by zero in Section 7, and for prefix differences in Section 9.
-/

@[expose] public section

open KroneckerManuscriptQuiverDefinitions
#print axioms Quiver.DirectedPath
#print axioms Quiver.DirectedCycle.path
#print axioms Quiver.DirectedCycle
#print axioms Quiver.Acyclic
#print axioms Quiver.Traversal
#print axioms Quiver.Covering.unique_outgoing
#print axioms Quiver.Covering.unique_incoming
#print axioms ColoredBranch.Data
#print axioms ColoredBranch.parentColor
#print axioms ColoredBranch.IsSource
#print axioms ColoredBranch.IsSink
#print axioms ColoredBranch.sourceCount
#print axioms ColoredBranch.leafCount
#print axioms ColoredBranch.Iso
#print axioms Representation.Res
#print axioms Representation.res_dimension
#print axioms Representation.ResHom
#print axioms Representation.ExtZero
#print axioms Representation.ExtZeroHom
#print axioms Representation.extZero_off_support
#print axioms Representation.extZeroAt
#print axioms Representation.extZero_dimension
#print axioms PrefDiff
#print axioms PrefDiffAbsSum
#print axioms prefDiff_self
#print axioms prefDiffAbsSum_self
#print axioms prefDiff_swap
