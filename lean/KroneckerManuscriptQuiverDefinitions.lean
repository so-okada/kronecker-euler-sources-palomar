module

public import KroneckerFiniteSupportDeckRepresentationTransport
public import KroneckerStablePositiveSupportConnected
public import KroneckerManuscriptGraphDefinitions
public import KroneckerProperBipartiteQuiver
public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section


/-!
# Graphs, quivers, and their representations

The graph endpoint map retains loops and parallel edges. A colored quiver is an uncolored
quiver together with its arrow-color map. Conversion maps identify these objects with the
typed-quiver and coordinate-representation models used in the proofs.

PDF references:
- Definition 7.14 (`def:colored-quivers`, p. 103)
- Definition 7.1 (`def:graphs`, p. 98)
- Definition 7.10 (`def:quivers`, p. 102)
- Definition 7.19 (`def:quiver-representations`, p. 105)
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerManuscriptQuiverDefinitions

open KroneckerAbelianCover
open KroneckerFiniteSupportDeckRepresentationTransport

/-! ## Graphs, endpoint maps, and bipartitions -/
/-- Definition 7.1. Vertices and edges with unordered pairs of endpoints. -/
structure Graph where
  Vert : Type
  Edge : Type
  boundary : Edge → Sym2 Vert

namespace Graph

/-- Definition 7.2(2). A simple graph has no loops, and distinct edges have distinct
unordered pairs of endpoints. -/
def IsSimple (G : Graph) : Prop :=
  (∀ e v, G.boundary e ≠ s(v, v)) ∧ Function.Injective G.boundary

/-- Definition 7.3. A graph isomorphism consists of bijections on vertices and edges
preserving the endpoint map. -/
structure Iso (G H : Graph) where
  vertexEquiv : G.Vert ≃ H.Vert
  edgeEquiv : G.Edge ≃ H.Edge
  map_boundary : ∀ e, H.boundary (edgeEquiv e) = Sym2.map vertexEquiv (G.boundary e)

/-- Definition 7.4(3). The degree counts each incident nonloop edge once and each loop
twice. -/
def degree (G : Graph) (v : G.Vert) : Cardinal :=
  Cardinal.mk {e : G.Edge // ∃ u, u ≠ v ∧ G.boundary e = s(v, u)} +
    2 * Cardinal.mk {e : G.Edge // G.boundary e = s(v, v)}

/-- Definition 7.4(4). A vertex is a leaf if its degree is one. -/
def Leaf (G : Graph) (v : G.Vert) : Prop := G.degree v = 1

def simpleGraph (G : Graph) (h : G.IsSimple) : SimpleGraph G.Vert where
  Adj u v := ∃ e, G.boundary e = s(u, v)
  symm := by
    constructor
    rintro u v ⟨e, he⟩
    exact ⟨e, he.trans Sym2.eq_swap⟩
  loopless := by
    constructor
    rintro v ⟨e, he⟩
    exact h.1 e v he

/-- Definition 7.2. A tree as a simple graph that is a tree in the underlying simple-graph model. -/
def IsTree (G : Graph) : Prop := ∃ h : G.IsSimple, (G.simpleGraph h).IsTree

/-- Definition 7.7(1). A partition into sources and sinks such that every edge joins the two
parts. -/
structure Bipartition (G : Graph) where
  sources : Set G.Vert
  sinks : Set G.Vert
  disjoint : Disjoint sources sinks
  exhaustive : sources ∪ sinks = Set.univ
  endpoints : ∀ e, ∃ u ∈ sources, ∃ v ∈ sinks, G.boundary e = s(u, v)

/-- Definition 7.7(1). The graph admits a bipartition into sources and sinks. -/
def IsBipartite (G : Graph) : Prop := Nonempty G.Bipartition

theorem iso_endpoints {G H : Graph} (f : G.Iso H) (e : G.Edge)
    (u v : G.Vert) (h : G.boundary e = s(u, v)) :
    H.boundary (f.edgeEquiv e) = s(f.vertexEquiv u, f.vertexEquiv v) := by
  rw [f.map_boundary, h]
  rfl

@[reducible] def ofSimpleGraph {V : Type} (G : SimpleGraph V) : Graph where
  Vert := V
  Edge := G.edgeSet
  boundary := Subtype.val

theorem ofSimpleGraph_simple {V : Type} (G : SimpleGraph V) :
    (ofSimpleGraph G).IsSimple := by
  refine ⟨?_, Subtype.val_injective⟩
  intro e v he
  have hv : s(v, v) ∈ G.edgeSet := he ▸ e.property
  exact G.loopless.irrefl v (G.mem_edgeSet.mp hv)

@[simp] theorem simpleGraph_ofSimpleGraph {V : Type} (G : SimpleGraph V) :
    (ofSimpleGraph G).simpleGraph (ofSimpleGraph_simple G) = G := by
  ext u v
  change (∃ e : G.edgeSet, e.val = s(u, v)) ↔ G.Adj u v
  simp

end Graph

/-! ## Quivers and the underlying undirected graph -/
/-- Definition 7.10. A set of vertices, a set of arrows, and the ordered pair of endpoints
of each arrow. -/
structure Quiver where
  Vert : Type
  Edge : Type
  delta : Edge → Vert × Vert

namespace Quiver

/-- Definition 7.10. The tail map of the quiver. -/
def source (Q : Quiver) (e : Q.Edge) : Q.Vert := (Q.delta e).1
/-- Definition 7.10. The head map of the quiver. -/
def target (Q : Quiver) (e : Q.Edge) : Q.Vert := (Q.delta e).2

@[simp] theorem delta_eq (Q : Quiver) (e : Q.Edge) :
    Q.delta e = (Q.source e, Q.target e) := rfl

/-- Definition 7.12(1). The underlying graph, with an unordered pair of endpoints for each arrow. -/
def underlyingGraph (Q : Quiver) : Graph where
  Vert := Q.Vert
  Edge := Q.Edge
  boundary e := Sym2.mk (Q.delta e).1 (Q.delta e).2

@[simp] theorem underlying_endpoints (Q : Quiver) (e : Q.Edge) :
    Q.underlyingGraph.boundary e = s(Q.source e, Q.target e) := rfl

/-- Definition 7.12(1). The degree of a vertex of a quiver of Definition 7.10 is its degree
in the underlying graph. -/
def degree (Q : Quiver) (v : Q.Vert) : Cardinal := Q.underlyingGraph.degree v

/-- Definition 7.10. The same quiver with separate source and target maps. -/
@[reducible] def toTyped (Q : Quiver) : TypedQuiver where
  V := Q.Vert
  A := Q.Edge
  source := Q.source
  target := Q.target

/-- Definition 7.10. The quiver with endpoint map given by the pair of source and target
maps. -/
def ofTyped (Q : TypedQuiver) : Quiver where
  Vert := Q.V
  Edge := Q.A
  delta e := (Q.source e, Q.target e)

@[simp] theorem ofTyped_toTyped (Q : Quiver) : ofTyped Q.toTyped = Q := by
  cases Q
  rfl

@[simp] theorem toTyped_ofTyped (Q : TypedQuiver) : (ofTyped Q).toTyped = Q := by
  cases Q
  rfl

/-- Definition 7.10. Equivalence between the paired and separate descriptions of the source
and target maps. -/
def typedEquiv : Quiver ≃ TypedQuiver where
  toFun := toTyped
  invFun := ofTyped
  left_inv := ofTyped_toTyped
  right_inv := toTyped_ofTyped

/-- Definition 7.12(2). An isomorphism of quivers of Definition 7.10, given by bijections on
vertices and arrows preserving sources and targets. -/
abbrev Iso (Q R : Quiver) := TypedQuiverIso Q.toTyped R.toTyped

/-- Definition 7.12(2). The identity isomorphism on the vertices and arrows of a quiver. -/
def Iso.refl (Q : Quiver) : Q.Iso Q where
  vertexEquiv := Equiv.refl _
  arrowEquiv := Equiv.refl _
  map_source _ := rfl
  map_target _ := rfl

/-- Definition 7.12(2). Composition of quiver isomorphisms on vertices and arrows. -/
def Iso.trans {Q R S : Quiver} (f : Q.Iso R) (g : R.Iso S) : Q.Iso S where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  arrowEquiv := f.arrowEquiv.trans g.arrowEquiv
  map_source a := by
    exact (g.map_source (f.arrowEquiv a)).trans
      (congrArg g.vertexEquiv (f.map_source a))
  map_target a := by
    exact (g.map_target (f.arrowEquiv a)).trans
      (congrArg g.vertexEquiv (f.map_target a))

theorem Iso.map_delta {Q R : Quiver} (f : Q.Iso R) (e : Q.Edge) :
    R.delta (f.arrowEquiv e) = (f.vertexEquiv (Q.source e), f.vertexEquiv (Q.target e)) :=
  Prod.ext (f.map_source e) (f.map_target e)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Definition 7.12(2). The isomorphism induced on the underlying graphs of the quivers. -/
def Iso.graphIso {Q R : Quiver} (f : Q.Iso R) : Q.underlyingGraph.Iso R.underlyingGraph where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := f.arrowEquiv
  map_boundary e := by
    change Sym2.mk (R.delta (f.arrowEquiv e)).1 (R.delta (f.arrowEquiv e)).2 = s(f.vertexEquiv (Q.source e), f.vertexEquiv (Q.target e))
    rw [f.map_delta]

/-- Definition 7.13(1). A partition of the vertices into sources and sinks with every arrow
directed from a source to a sink. -/
structure Bipartition (Q : Quiver) where
  sources : Set Q.Vert
  sinks : Set Q.Vert
  disjoint : Disjoint sources sinks
  exhaustive : sources ∪ sinks = Set.univ
  source_mem : ∀ e, Q.source e ∈ sources
  target_mem : ∀ e, Q.target e ∈ sinks

/-- Definition 7.13(1). The quiver admits a bipartition into sources and sinks. -/
def IsBipartite (Q : Quiver) : Prop := Nonempty Q.Bipartition

theorem Bipartition.endpoints_ne {Q : Quiver} (B : Q.Bipartition) (e : Q.Edge) :
    Q.source e ≠ Q.target e := by
  intro h
  exact Set.disjoint_left.mp B.disjoint (B.source_mem e) (h ▸ B.target_mem e)

/-- Definition 7.13(1). The induced bipartition of the underlying graph. -/
def Bipartition.underlying {Q : Quiver} (B : Q.Bipartition) :
    Q.underlyingGraph.Bipartition where
  sources := B.sources
  sinks := B.sinks
  disjoint := B.disjoint
  exhaustive := B.exhaustive
  endpoints e := ⟨Q.source e, B.source_mem e, Q.target e, B.target_mem e, rfl⟩

theorem Bipartition.underlying_simple {Q : Quiver} (B : Q.Bipartition)
    (h : Function.Injective Q.delta) : Q.underlyingGraph.IsSimple := by
  constructor
  · intro e v he
    rcases Sym2.eq_iff.mp he with hv | hv
    · exact B.endpoints_ne e (hv.1.trans hv.2.symm)
    · exact B.endpoints_ne e (hv.1.trans hv.2.symm)
  · intro e f hef
    rcases Sym2.eq_iff.mp hef with heq | hswap
    · exact h (Prod.ext heq.1 heq.2)
    · exfalso
      have hs : Q.source e = Q.target f := hswap.1
      have ht : Q.source e ∈ B.sinks := by simpa only [hs] using B.target_mem f
      exact Set.disjoint_left.mp B.disjoint (B.source_mem e) ht

/-- Definition 7.13(2). The condition that a quiver isomorphism preserves both parts of the
bipartition, as required in Definition 7.28(1). -/
def Bipartition.Iso {Q R : Quiver} (B : Q.Bipartition) (D : R.Bipartition)
    (f : Q.Iso R) : Prop :=
  (∀ v, f.vertexEquiv v ∈ D.sources ↔ v ∈ B.sources) ∧
    (∀ v, f.vertexEquiv v ∈ D.sinks ↔ v ∈ B.sinks)

/-- Definition 7.12(3). The full subquiver of a quiver of Definition 7.10 on the chosen
vertices, retaining all arrows with both endpoints in the subset. -/
def fullSubquiver (Q : Quiver) (U : Set Q.Vert) : Quiver where
  Vert := U
  Edge := {e : Q.Edge // Q.source e ∈ U ∧ Q.target e ∈ U}
  delta e := (⟨Q.source e.val, e.property.1⟩, ⟨Q.target e.val, e.property.2⟩)

end Quiver

/-- Definition 7.14. A quiver with a color assigned to each arrow. -/
def ColoredQuiver (C : Type) := Σ Q : Quiver, Q.Edge → C

namespace ColoredQuiver

/-- Definition 7.14. The arrow coloring whose restriction gives the subquiver coloring in
Definition 7.17. -/
def QCol {C : Type} (Q : ColoredQuiver C) : Q.1.Edge → C := Q.2

/-- Definition 7.17(2). The full subquiver on the specified vertices with the inherited
arrow colors. -/
def fullSubquiver {C : Type} (Q : ColoredQuiver C) (U : Set Q.1.Vert) : ColoredQuiver C :=
  ⟨Q.1.fullSubquiver U, fun e => Q.2 e.val⟩

/-- Definition 7.16. A quiver isomorphism preserving every arrow color. -/
structure Iso {C : Type} (Q R : ColoredQuiver C) where
  quiverIso : Q.1.Iso R.1
  preserves_color : ∀ e, R.QCol (quiverIso.arrowEquiv e) = Q.QCol e

/-- Definition 7.16. The identity color-preserving quiver isomorphism. -/
def Iso.refl {C : Type} (Q : ColoredQuiver C) : Q.Iso Q where
  quiverIso := Quiver.Iso.refl _
  preserves_color _ := rfl

/-- Definition 7.16. The inverse of a color-preserving quiver isomorphism. -/
def Iso.symm {C : Type} {Q R : ColoredQuiver C} (f : Q.Iso R) : R.Iso Q where
  quiverIso := f.quiverIso.symm
  preserves_color e := by
    have h := (f.preserves_color (f.quiverIso.arrowEquiv.symm e)).symm
    rw [Equiv.apply_symm_apply] at h
    exact h

/-- Definition 7.16. The composite of two color-preserving quiver isomorphisms. -/
def Iso.trans {C : Type} {Q R S : ColoredQuiver C} (f : Q.Iso R) (g : R.Iso S) :
    Q.Iso S where
  quiverIso := Quiver.Iso.trans f.quiverIso g.quiverIso
  preserves_color e := (g.preserves_color (f.quiverIso.arrowEquiv e)).trans (f.preserves_color e)

/-- Definition 7.16. The equivalence relation on colored quivers given by the existence of a
color-preserving isomorphism. -/
def isoSetoid (C : Type) : Setoid (ColoredQuiver C) where
  r Q R := Nonempty (Q.Iso R)
  iseqv := ⟨fun Q => ⟨Iso.refl Q⟩,
    fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Definition 7.18. The underlying quiver of the colored quiver admits a bipartition as in
Definition 7.13(1). -/
def IsBipartite {C : Type} (Q : ColoredQuiver C) : Prop := Q.1.IsBipartite

@[simp] theorem fullSubquiver_color {C : Type} (Q : ColoredQuiver C)
    (U : Set Q.1.Vert) (e : (Q.1.fullSubquiver U).Edge) :
    (Q.fullSubquiver U).QCol e = Q.QCol e.val := rfl

/-- Definition 7.18. The colored quiver obtained by retaining the arrows and colors of a
properly colored bipartite quiver. -/
def ofProperColoring {Q : TypedQuiver} (C : KroneckerProperBipartiteQuiver.Coloring Q) :
    ColoredQuiver KroneckerReducedColorWords.Color := ⟨Quiver.ofTyped Q, C.color⟩

/-- Definition 7.13(1). The bipartition of the colored quiver of Definition 7.18, with side
zero for sources and side one for sinks. -/
def properBipartition {Q : TypedQuiver} (C : KroneckerProperBipartiteQuiver.Coloring Q) :
    (ofProperColoring C).1.Bipartition where
  sources := {v | C.side v = 0}
  sinks := {v | C.side v = 1}
  disjoint := Set.disjoint_left.mpr (by intro v h0 h1; dsimp at h0 h1; omega)
  exhaustive := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h := C.side_lt v
    omega
  source_mem := C.source_side
  target_mem := C.target_side

@[simp] theorem ofProperColoring_color {Q : TypedQuiver}
    (C : KroneckerProperBipartiteQuiver.Coloring Q) (a : Q.A) :
    (ofProperColoring C).QCol a = C.color a := rfl

end ColoredQuiver

/-- Definition 7.19(1). A finite-dimensional complex vector space at each vertex and a
linear map from source to target for each arrow. -/
structure Representation (Q : Quiver) where
  Space : Q.Vert → Type
  [spaceAddCommGroup : ∀ v, AddCommGroup (Space v)]
  [spaceModule : ∀ v, Module ℂ (Space v)]
  [spaceFiniteDimensional : ∀ v, FiniteDimensional ℂ (Space v)]
  arrow : ∀ e, Space (Q.source e) →ₗ[ℂ] Space (Q.target e)

attribute [instance] Representation.spaceAddCommGroup Representation.spaceModule
attribute [instance] Representation.spaceFiniteDimensional

namespace Representation

/-- Definition 7.19(5). The entry of the dimension vector at a vertex is the complex
dimension of its space. -/
def dimension {Q : Quiver} (R : Representation Q) (v : Q.Vert) : ℕ :=
  Module.finrank ℂ (R.Space v)

/-- Definition 7.19(5). The vertices where the representation has nonzero dimension. -/
def support {Q : Quiver} (R : Representation Q) : Set Q.Vert :=
  {v | Nontrivial (R.Space v)}

theorem mem_support_iff_dimension_pos {Q : Quiver} (R : Representation Q) (v : Q.Vert) :
    v ∈ R.support ↔ 0 < R.dimension v := Module.finrank_pos_iff.symm

/-- Definition 7.19(5). The full subquiver on the vertices with nonzero representation
spaces. -/
def supportQuiver {Q : Quiver} (R : Representation Q) : Quiver :=
  Q.fullSubquiver R.support

/-- Definition 7.20(1). Restriction of the representation to the full subquiver on its
support from Definition 7.19(5). -/
def restrictToSupport {Q : Quiver} (R : Representation Q) : Representation R.supportQuiver where
  Space v := R.Space v.val
  arrow e := R.arrow e.val

@[simp] theorem restrictToSupport_arrow {Q : Quiver} (R : Representation Q)
    (e : R.supportQuiver.Edge) : (R.restrictToSupport).arrow e = R.arrow e.val := rfl

/-- Definition 7.19(1). The family of linear arrow maps on the specified vertex spaces. -/
def toRepresentationOn {Q : Quiver} (R : Representation Q) :
    KroneckerFiniteQuiverHom.RepresentationOn Q.source Q.target R.Space where
  arrow := R.arrow

/-- Definition 7.19(1) and (5). Coordinates on a vertex space with the corresponding entry
of the dimension vector. -/
def coordinates {Q : Quiver} (R : Representation Q) (v : Q.Vert) :
    R.Space v ≃ₗ[ℂ] KroneckerFiniteQuiverHom.Space (R.dimension v) :=
  (Module.finBasis ℂ (R.Space v)).equivFun

/-- Definition 7.19(1) and (5). The representation in coordinates with the same dimension
vector. -/
def toCoordinates {Q : Quiver} (R : Representation Q) :
    KroneckerFiniteQuiverHom.Representation Q.source Q.target R.dimension :=
  KroneckerFiniteQuiverHom.inCoordinates R.coordinates R.toRepresentationOn

theorem coordinate_arrow {Q : Quiver} (R : Representation Q) (e : Q.Edge)
    (x : R.Space (Q.source e)) :
    R.toCoordinates.arrow e (R.coordinates (Q.source e) x) =
      R.coordinates (Q.target e) (R.arrow e x) := by
  simp [toCoordinates, KroneckerFiniteQuiverHom.inCoordinates,
    toRepresentationOn, LinearMap.comp_apply]

/-- Definition 7.19(7). The bijection between subrepresentations in the given vertex spaces
and in coordinates. -/
def coordinateSubrepEquiv {Q : Quiver} (R : Representation Q) :
    KroneckerFiniteQuiverHom.SubrepOn R.toRepresentationOn ≃
      KroneckerFiniteQuiverHom.Subrep R.toCoordinates :=
  KroneckerFiniteQuiverHom.coordinateSubrepEquiv R.coordinates R.toRepresentationOn

/-- Definition 7.19(1). The representation with the prescribed coordinate spaces and arrow
maps. -/
def ofCoordinates {Q : Quiver} (d : Q.Vert → ℕ)
    (R : KroneckerFiniteQuiverHom.Representation Q.source Q.target d) : Representation Q where
  Space v := KroneckerFiniteQuiverHom.Space (d v)
  arrow := R.arrow

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem ofCoordinates_dimension {Q : Quiver} (d : Q.Vert → ℕ)
    (R : KroneckerFiniteQuiverHom.Representation Q.source Q.target d) (v : Q.Vert) :
    (ofCoordinates d R).dimension v = d v := by
  simp [dimension, ofCoordinates, KroneckerFiniteQuiverHom.Space]

/-- Definition 7.19(1). The linear identification of the vertex spaces at equal vertices. -/
def spaceCast {Q : Quiver} (R : Representation Q) {u v : Q.Vert} (h : u = v) :
    R.Space u ≃ₗ[ℂ] R.Space v := by
  subst v
  exact LinearEquiv.refl ℂ _

/-- Definition 7.19(2). The arrow map of the target representation transported to the images
of the two endpoints under a quiver isomorphism. -/
def arrowOver {Q T : Quiver} (R : Representation T) (f : Q.Iso T) (e : Q.Edge) :
    R.Space (f.vertexEquiv (Q.source e)) →ₗ[ℂ] R.Space (f.vertexEquiv (Q.target e)) :=
  (R.spaceCast (f.map_target e)).toLinearMap.comp
    ((R.arrow (f.arrowEquiv e)).comp (R.spaceCast (f.map_source e)).symm.toLinearMap)

/-- Definition 7.19(2) and (6). A family of linear isomorphisms compatible with the arrows
over a quiver isomorphism. Taking the identity on the quiver gives the fixed-quiver case
of part (6). -/
structure Iso {Q T : Quiver} (R : Representation Q) (S : Representation T)
    (f : Q.Iso T) where
  vertexIso : ∀ v, R.Space v ≃ₗ[ℂ] S.Space (f.vertexEquiv v)
  commutes : ∀ e, (vertexIso (Q.target e)).toLinearMap.comp (R.arrow e) =
    (S.arrowOver f e).comp (vertexIso (Q.source e)).toLinearMap

/-- Definition 7.19(6). The identity isomorphism of a representation over the identity
quiver map. -/
def Iso.refl {Q : Quiver} (R : Representation Q) : Iso R R (Quiver.Iso.refl Q) where
  vertexIso v := LinearEquiv.refl ℂ (R.Space v)
  commutes _ := rfl

/-- Definition 7.19(6). The representation isomorphism over the identity quiver map induced
by an isomorphism in coordinates. -/
def ofCoordinateIso {Q : Quiver} {d : Q.Vert → ℕ}
    {R S : KroneckerFiniteQuiverHom.Representation Q.source Q.target d}
    (f : KroneckerFiniteQuiverHom.Iso R S) :
    Iso (ofCoordinates d R) (ofCoordinates d S) (Quiver.Iso.refl Q) where
  vertexIso := f.map
  commutes e := by
    ext x
    exact f.commutes e x

end Representation

/-- Definition 7.23(1). A representation of a colored quiver is a representation of its
underlying quiver. -/
abbrev ColoredRepresentation {C : Type} (Q : ColoredQuiver C) := Representation Q.1

/-- Definition 7.23(2). The full colored subquiver on the support of the representation. -/
def ColoredRepresentation.supportQuiver {C : Type} {Q : ColoredQuiver C}
    (R : ColoredRepresentation Q) : ColoredQuiver C := Q.fullSubquiver R.support

/-- Definition 7.24(4). A representation isomorphism over a color-preserving quiver
isomorphism. Definition 7.28(1) also requires preservation of the specified
bipartitions. -/
structure ColoredRepresentationIso {C : Type} {Q T : ColoredQuiver C}
    (R : ColoredRepresentation Q) (S : ColoredRepresentation T) where
  coloredIso : Q.Iso T
  representationIso : R.Iso S coloredIso.quiverIso

end KroneckerManuscriptQuiverDefinitions
