module

public import KroneckerBoundaryListComparison
public import KroneckerExchangeIntermediateLemma
public import KroneckerBinaryFactorLemmas
public import KroneckerApproachingDimensionReduction
public import KroneckerFractionalPartEstimates
public import KroneckerCurrentMechanicalNotation
public import KroneckerBoundedMechanicalEdits
public import KroneckerMechanicalEditsStatement
public import KroneckerRestrictedIntegerLimits
public import KroneckerCompositionMap
public import KroneckerRecolCollars
public import KroneckerWitnessPreparedComparison
public import KroneckerManuscriptGradeRecovery
public import KroneckerManuscriptExplicitNotation
public import KroneckerExample25Classification
public import KroneckerExample25Count
public import KroneckerManuscriptBadFactors
public import KroneckerManuscriptCentralNotation
public import KroneckerManuscriptGradingSets
public import KroneckerExplicitShellGrading
public import KroneckerRecolorConstructions
public import KroneckerManuscriptRunEditList
public import KroneckerExchangeRecolor
public import KroneckerManuscriptOuterExtension
public import KroneckerManuscriptPeriodic
public import KroneckerManuscriptShell
public import KroneckerAmbientShadows
public import KroneckerManuscriptShadowNodes
public import KroneckerNaturalTightness
public import KroneckerNaturalShadowNodes
public import KroneckerCurrentDyckDefinitions
public import KroneckerCurrentShadowDefinitions
public import KroneckerEndpointDifferences
public import KroneckerManuscriptRun
public import KroneckerCurrentLimitStatements
public import InsertionConventionCheck

@[expose] public section


/-! Lemma 2.28, Claims 1(a), 1(b) and 1(d). For a first shadow, `NEReal_shadow_nodes`
constructs the predecessor map on the realized cyclic interval. Every
positive horizontal occurrence has a first closing node, and the initial
node covers the full interval. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerPaperPathGradings
open KroneckerPaperPaths KroneckerPredecessor KroneckerPaperTraceBridge

/-- Lemma 2.28 (`lem:compatibility`, p. 24), Claims 1(b) and 1(d). Every positive horizontal occurrence in NEReal has its first
closing node, and the initial node fills the realization. -/
theorem NEReal_shadow_nodes {m : ℕ} {P : TNEPath} (g : Grading m P)
    (u v : Edge P) (hs : AmbientFirstShadow g u v) :
    let U := sample (geometricTrace (NERealGrading g u v)) (cyclicLength u v)
    ∃ p : Fin (cyclicLength u v) → Fin (cyclicLength u v),
      ValidThrough U p (cyclicLength u v) ∧ KroneckerPaperConnected.FullRoot U p ∧
      ∀ x, KroneckerPredecessor.IsHorizontal U x → 0 < (U x).grade →
        ∃ z, KroneckerPredecessor.IsNode U p x z ∧
          intervalVerticalCount U x.val (z.val+1) = intervalHorizontalGrade U x.val (z.val+1) ∧
          ∀ k, x.val < k → k ≤ z.val →
            intervalVerticalCount U x.val k < intervalHorizontalGrade U x.val k :=
  firstShadow_all_nodes g u v ((ambientFirstShadow_iff g u v).mp hs)

end KroneckerPaperPathGradings
