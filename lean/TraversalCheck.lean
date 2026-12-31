module

public import KroneckerManuscriptFurtherDefinitions

/-!
Print the inductive definition of arrow traversals in Section 7 and check the type of
its recursor `Traversal.rec`.
-/

@[expose] public section

open KroneckerManuscriptQuiverDefinitions.Quiver
#print Traversal
#check Traversal.rec
