import PhysicsLogic.Framework.HolographicRegionEntropy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Lewkowycz-Maldacena 2013

This module parses the original arXiv v1 paper `1304.4926`. It separates
Euclidean density-matrix preparation, the integer replica geometries, the
analytic-continuation assumptions, the scalar example, the near-defect
Einstein-equation argument for vanishing extrinsic-curvature traces, the
cone calculation of the area term, and the AdS/CFT subregion application.

The replica-symmetry extension and the controlled noninteger continuation are
explicit hypotheses. They are not hidden inside the conclusion that the
surface is minimal. The paper's time-dependent and higher-derivative
extensions remain open scope obligations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LewkowyczMaldacena2013

open PhysicsLogic.Framework

universe u

inductive Description where
  | boundaryQuantumTheory
  | classicalEuclideanGravity
deriving DecidableEq, Repr

inductive Regime where
  | classicalReplicaGravity
  | asymptoticallyAdSSubregion
  | timeDependentLorentzian
  | higherDerivativeGravity
deriving DecidableEq, Repr

structure LMTypes where
  Region : Type u
  RegionBoundary : Type u
  Surface : Type u
  Observable : Type u
  DensityMatrix : Type u
  ReplicaGeometry : Type u
  AreaValue : Type u
  EntropyValue : Type u
  PartitionValue : Type u

structure ReplicaGravityFramework (T : LMTypes) where
  selectedRegion : T.Region
  selectedRegionBoundary : T.RegionBoundary
  selectedReplicaSurface : T.Surface
  selectedAreaValue : T.AreaValue
  selectedEntropyValue : T.EntropyValue

  euclideanDensityMatrix : T.DensityMatrix
  normalizedDensityMatrix : T.DensityMatrix
  originalGeometry : T.ReplicaGeometry
  integerReplicaGeometry : Nat → T.ReplicaGeometry

  boundaryDescriptionValidAt : Regime → Prop
  bulkDescriptionValidAt : Regime → Prop
  physicallyDual : Description → Description → Regime → Prop
  observableIn : Description → T.Observable → Regime → Prop
  predicts :
    Description → T.Observable → T.EntropyValue → Regime → Prop
  translateObservable :
    Description → Description → T.Observable → T.Observable
  boundaryEntropyObservable : T.Region → T.Observable
  bulkAreaEntropyObservable : T.Surface → T.Observable

  boundaryOfRegion : T.Region → T.RegionBoundary → Prop
  surfaceAnchoredOn : T.Surface → T.RegionBoundary → Prop
  codimensionTwo : T.Surface → Prop
  surfaceSelectedForRegionAt :
    T.Region → T.Surface → Regime → Prop
  minimalOrExtremal : T.Surface → Prop
  surfaceArea : T.Surface → T.AreaValue
  regionEntropy : T.Region → T.EntropyValue
  entropyFromArea : T.AreaValue → T.EntropyValue

  producedByEuclideanEvolution : T.DensityMatrix → Prop
  normalizationOf : T.DensityMatrix → T.DensityMatrix → Prop
  vonNeumannEntropy : T.DensityMatrix → T.EntropyValue
  replicaEntropy : T.EntropyValue
  generalizedGravitationalEntropy : T.EntropyValue
  replicaPartitionValue : Nat → T.PartitionValue
  tracePowerValue : T.DensityMatrix → Nat → T.PartitionValue

  periodicBoundaryData : T.ReplicaGeometry → Prop
  circlePeriodMultiple : T.ReplicaGeometry → Nat → Prop
  smoothBulkGeometry : T.ReplicaGeometry → Prop
  computesClassicalActionForReplica :
    T.ReplicaGeometry → Nat → Prop
  computesTracePower :
    T.ReplicaGeometry → T.DensityMatrix → Nat → Prop
  replicaSymmetric : T.ReplicaGeometry → Nat → Prop
  fixedSurfaceOfReplica :
    T.ReplicaGeometry → T.Surface → Prop
  circleContractsAt : T.ReplicaGeometry → T.Surface → Prop

  analyticContinuationExistsNearOne : T.ReplicaGeometry → Prop
  continuationPreservesReplicaPeriodicModes : T.ReplicaGeometry → Prop
  continuationHasOnlyControlledMildSingularities :
    T.ReplicaGeometry → Prop
  nonintegerContinuationPhysicallyMeaningful : T.ReplicaGeometry → Prop

  nearDefectEinsteinEquationsSatisfied : T.Surface → Prop
  firstExtrinsicCurvatureTraceVanishes : T.Surface → Prop
  secondExtrinsicCurvatureTraceVanishes : T.Surface → Prop
  nontraceExtrinsicCurvatureVanishes : T.Surface → Prop

  coneActionLocalizedNearSurface : T.Surface → Prop
  coneBoundaryTermEqualsArea : T.Surface → Prop
  fieldTheoryReplicaBoundaryConstruction : T.Region → Prop
  gravityReplicaBoundaryTranslation : T.Region → Prop

  scalarBoundaryPerturbationBreaksUOne : T.ReplicaGeometry → Prop
  scalarReplicaActionCalculated : T.ReplicaGeometry → Prop
  scalarBackreactionCalculated : T.ReplicaGeometry → Prop
  scalarReplicaEntropyChange : T.EntropyValue
  scalarAreaEntropyChange : T.EntropyValue

  timeReflectionSymmetry : T.ReplicaGeometry → Prop
  bipartitePureStatePrepared : T.ReplicaGeometry → Prop
  densityMatrixObtainedByPartialTrace : T.DensityMatrix → Prop
  entanglementInterpretation : T.EntropyValue → Prop

  analyticContinuationJustifiedBeyondExample :
    T.ReplicaGeometry → Prop
  timeDependentCovariantDerivationEstablished : Regime → Prop
  higherDerivativeSurfaceRuleEstablished : Regime → Prop

namespace ReplicaGravityFramework

variable {T : LMTypes}

def validityContext
    (framework : ReplicaGravityFramework T) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ValidityContext
      Description Regime where
  validAt
    | .boundaryQuantumTheory, regime =>
        framework.boundaryDescriptionValidAt regime
    | .classicalEuclideanGravity, regime =>
        framework.bulkDescriptionValidAt regime

def toHolographicRegionEntropyContext
    (framework : ReplicaGravityFramework T) :
    HolographicRegionEntropyContext
      Description Regime T.Region T.RegionBoundary T.Surface
        T.AreaValue T.EntropyValue T.Observable where
  boundaryDescription := .boundaryQuantumTheory
  bulkDescription := .classicalEuclideanGravity
  selectedRegion := framework.selectedRegion
  selectedBoundary := framework.selectedRegionBoundary
  selectedSurface := framework.selectedReplicaSurface
  selectedRegime := .asymptoticallyAdSSubregion
  selectedAreaValue := framework.selectedAreaValue
  selectedEntropyValue := framework.selectedEntropyValue
  validity := framework.validityContext
  duality :=
    { observableIn := framework.observableIn
      predicts := framework.predicts
      translateObservable := framework.translateObservable
      physicallyDual := framework.physicallyDual }
  boundaryEntropyObservable := framework.boundaryEntropyObservable
  bulkAreaEntropyObservable := framework.bulkAreaEntropyObservable
  boundaryOfRegion := framework.boundaryOfRegion
  surfaceAnchoredOn := framework.surfaceAnchoredOn
  codimensionTwo := framework.codimensionTwo
  surfaceSelectedForRegionAt := framework.surfaceSelectedForRegionAt
  minimalOrExtremal := framework.minimalOrExtremal
  surfaceArea := framework.surfaceArea
  regionEntropy := framework.regionEntropy
  entropyFromArea := framework.entropyFromArea

def holographicEntropyModel
    (framework : ReplicaGravityFramework T) :
    HolographicEntropyModel
      Description Regime T.Region T.RegionBoundary T.Surface T.AreaValue
        T.EntropyValue T.Observable :=
  framework.toHolographicRegionEntropyContext.selectedModel

theorem holographic_entropy_model_retains_paper_semantics
    (framework : ReplicaGravityFramework T) :
    framework.toHolographicRegionEntropyContext
      |>.SelectedHolographicRegionEntropySemanticsAt
        framework.holographicEntropyModel :=
  rfl

def EuclideanDensityMatrixSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.producedByEuclideanEvolution
      framework.euclideanDensityMatrix ∧
    framework.normalizationOf
      framework.euclideanDensityMatrix
      framework.normalizedDensityMatrix

def IntegerReplicaConstruction
    (framework : ReplicaGravityFramework T) : Prop :=
  ∀ n,
    0 < n →
      framework.periodicBoundaryData
          (framework.integerReplicaGeometry n) ∧
        framework.circlePeriodMultiple
            (framework.integerReplicaGeometry n) n ∧
          framework.smoothBulkGeometry
              (framework.integerReplicaGeometry n) ∧
            framework.computesClassicalActionForReplica
                (framework.integerReplicaGeometry n) n ∧
              framework.computesTracePower
                (framework.integerReplicaGeometry n)
                framework.euclideanDensityMatrix n ∧
                framework.replicaPartitionValue n =
                  framework.tracePowerValue
                    framework.euclideanDensityMatrix n

def ReplicaEntropyCalculation
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.EuclideanDensityMatrixSetup →
    framework.IntegerReplicaConstruction →
      framework.analyticContinuationExistsNearOne
        framework.originalGeometry →
      framework.replicaEntropy =
        framework.vonNeumannEntropy
          framework.normalizedDensityMatrix

def ReplicaEntropyContinuationAssumption
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.analyticContinuationExistsNearOne
    framework.originalGeometry

def DensityMatrixEntropyResult
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.replicaEntropy =
    framework.vonNeumannEntropy framework.normalizedDensityMatrix

theorem integer_replicas_and_continuation_compute_density_matrix_entropy
    (framework : ReplicaGravityFramework T)
    (setup : framework.EuclideanDensityMatrixSetup)
    (replicas : framework.IntegerReplicaConstruction)
    (continuation : framework.ReplicaEntropyContinuationAssumption)
    (calculation : framework.ReplicaEntropyCalculation) :
    framework.DensityMatrixEntropyResult :=
  calculation setup replicas continuation

def ScalarExampleLocalSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.scalarBoundaryPerturbationBreaksUOne
    framework.originalGeometry

def ScalarExampleSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.DensityMatrixEntropyResult ∧
    framework.ScalarExampleLocalSetup

theorem density_entropy_and_scalar_local_setup_yield_scalar_example_setup
    (framework : ReplicaGravityFramework T)
    (densityEntropy : framework.DensityMatrixEntropyResult)
    (localSetup : framework.ScalarExampleLocalSetup) :
    framework.ScalarExampleSetup :=
  ⟨densityEntropy, localSetup⟩

def ScalarExampleCalculation
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.scalarReplicaActionCalculated framework.originalGeometry ∧
    framework.scalarBackreactionCalculated framework.originalGeometry ∧
    framework.scalarReplicaEntropyChange =
      framework.scalarAreaEntropyChange

def ScalarEntropyAreaAgreement
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.scalarReplicaEntropyChange =
    framework.scalarAreaEntropyChange

theorem scalar_example_matches_replica_entropy_change_to_area_change
    (framework : ReplicaGravityFramework T)
    (_setup : framework.ScalarExampleSetup)
    (calculation : framework.ScalarExampleCalculation) :
    framework.ScalarEntropyAreaAgreement :=
  calculation.2.2

def ReplicaSymmetricFixedSurfaceSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  ∀ n,
    1 < n →
      framework.replicaSymmetric
          (framework.integerReplicaGeometry n) n ∧
        framework.fixedSurfaceOfReplica
            (framework.integerReplicaGeometry n)
            framework.selectedReplicaSurface ∧
          framework.circleContractsAt
            (framework.integerReplicaGeometry n)
            framework.selectedReplicaSurface

def IntegerReplicaGeometrySetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.IntegerReplicaConstruction ∧
    framework.ReplicaSymmetricFixedSurfaceSetup

theorem integer_replicas_and_fixed_surface_local_setup_yield_geometry_setup
    (framework : ReplicaGravityFramework T)
    (replicas : framework.IntegerReplicaConstruction)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup) :
    framework.IntegerReplicaGeometrySetup :=
  ⟨replicas, fixedSurface⟩

def AnalyticContinuationAssumptions
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.analyticContinuationExistsNearOne
        framework.originalGeometry ∧
    framework.continuationPreservesReplicaPeriodicModes
        framework.originalGeometry ∧
      framework.continuationHasOnlyControlledMildSingularities
        framework.originalGeometry

def NearDefectEinsteinCalculation
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.ReplicaSymmetricFixedSurfaceSetup →
    framework.AnalyticContinuationAssumptions →
      framework.nearDefectEinsteinEquationsSatisfied
          framework.selectedReplicaSurface →
        framework.firstExtrinsicCurvatureTraceVanishes
            framework.selectedReplicaSurface ∧
          framework.secondExtrinsicCurvatureTraceVanishes
              framework.selectedReplicaSurface ∧
            framework.minimalOrExtremal
              framework.selectedReplicaSurface

def NearDefectEinsteinEquationAssumption
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.nearDefectEinsteinEquationsSatisfied
    framework.selectedReplicaSurface

def MinimalSurfaceCondition
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.firstExtrinsicCurvatureTraceVanishes
        framework.selectedReplicaSurface ∧
    framework.secondExtrinsicCurvatureTraceVanishes
        framework.selectedReplicaSurface ∧
      framework.minimalOrExtremal framework.selectedReplicaSurface

theorem replica_periodicity_and_einstein_equations_select_minimal_surface
    (framework : ReplicaGravityFramework T)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein : framework.NearDefectEinsteinEquationAssumption)
    (calculation : framework.NearDefectEinsteinCalculation) :
    framework.MinimalSurfaceCondition :=
  calculation fixedSurface continuation einstein

theorem
    integer_replica_geometry_continuation_einstein_and_calculation_select_minimal_surface
    (framework : ReplicaGravityFramework T)
    (geometry : framework.IntegerReplicaGeometrySetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein : framework.NearDefectEinsteinEquationAssumption)
    (calculation : framework.NearDefectEinsteinCalculation) :
    framework.MinimalSurfaceCondition :=
  framework.replica_periodicity_and_einstein_equations_select_minimal_surface
    geometry.2 continuation einstein calculation

def ConeAreaCalculation
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.AnalyticContinuationAssumptions →
    framework.minimalOrExtremal framework.selectedReplicaSurface →
      framework.coneActionLocalizedNearSurface
          framework.selectedReplicaSurface ∧
        framework.coneBoundaryTermEqualsArea
            framework.selectedReplicaSurface ∧
          framework.generalizedGravitationalEntropy =
            framework.entropyFromArea
              (framework.surfaceArea
                framework.selectedReplicaSurface)

def GeneralizedGravityAreaEntropy
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.coneActionLocalizedNearSurface
        framework.selectedReplicaSurface ∧
    framework.coneBoundaryTermEqualsArea
        framework.selectedReplicaSurface ∧
      framework.generalizedGravitationalEntropy =
        framework.entropyFromArea
          (framework.surfaceArea framework.selectedReplicaSurface)

theorem cone_method_computes_generalized_gravitational_entropy
    (framework : ReplicaGravityFramework T)
    (continuation : framework.AnalyticContinuationAssumptions)
    (minimal :
      framework.minimalOrExtremal framework.selectedReplicaSurface)
    (calculation : framework.ConeAreaCalculation) :
    framework.GeneralizedGravityAreaEntropy :=
  calculation continuation minimal

def AdSCFTSubregionSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.toHolographicRegionEntropyContext.HolographicRegionSetupAt
      framework.selectedRegion framework.selectedRegionBoundary
      framework.selectedReplicaSurface .asymptoticallyAdSSubregion ∧
    framework.fieldTheoryReplicaBoundaryConstruction
      framework.selectedRegion ∧
    framework.gravityReplicaBoundaryTranslation
      framework.selectedRegion

/-- The translated AdS/CFT subregion data select the shared setup. -/
theorem subregion_inputs_realize_selected_holographic_region_setup
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup) :
    framework.toHolographicRegionEntropyContext
      |>.SelectedHolographicRegionSetupAt
        framework.holographicEntropyModel :=
  framework.toHolographicRegionEntropyContext
    |>.selected_semantics_and_context_setup_establish_model_setup
      framework.holographic_entropy_model_retains_paper_semantics
      subregion.1

/--
The selected replica-area calculation as a model of the
Lewkowycz-Maldacena framework and represented boundary region.
-/
def toHolographicRegionEntropyInterpretation
    (framework : ReplicaGravityFramework T) :
    HolographicRegionEntropyInterpretation
      (ReplicaGravityFramework T) T.Region Description Regime T.Region
        T.RegionBoundary T.Surface T.AreaValue T.EntropyValue T.Observable where
  theoryUsesEntropyModel := fun theory _ =>
    theory = framework
  entropyModelRepresentsWorld := fun model world =>
    world = model.region
  theoryEntropyClaim := fun theory model claim =>
    theory.toHolographicRegionEntropyContext
      |>.HolographicEntropyClaimHoldsAt model claim
  physicalEntropyClaim := fun _world model claim =>
    framework.toHolographicRegionEntropyContext
      |>.HolographicEntropyClaimHoldsAt model claim

def AdSCFTEntropyInterpretationBridge
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.AdSCFTSubregionSetup →
    framework.regionEntropy framework.selectedRegion =
      framework.generalizedGravitationalEntropy

def AdSCFTOutputLocalData
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.surfaceArea framework.selectedReplicaSurface =
      framework.selectedAreaValue ∧
    framework.entropyFromArea framework.selectedAreaValue =
      framework.selectedEntropyValue

/--
Typed provenance for the replica fixed-surface, near-defect Einstein, cone,
and AdS/CFT subregion route. The token carries no proof.
-/
inductive LMHolographicEntropyDerivation where
  | replicaFixedSurfaceEinsteinConeAndSubregionBridge
deriving DecidableEq, Repr

/--
The source token obtains exactly when the full raw replica-gravity route is
available before any packaged minimal-surface or generalized-entropy output.
-/
def lmHolographicEntropyDerivationObtains
    (framework : ReplicaGravityFramework T) :
    LMHolographicEntropyDerivation -> Prop
  | .replicaFixedSurfaceEinsteinConeAndSubregionBridge =>
      framework.AdSCFTSubregionSetup /\
        framework.ReplicaSymmetricFixedSurfaceSetup /\
        framework.AnalyticContinuationAssumptions /\
        framework.nearDefectEinsteinEquationsSatisfied
          framework.selectedReplicaSurface /\
        framework.NearDefectEinsteinCalculation /\
        framework.ConeAreaCalculation /\
        framework.AdSCFTEntropyInterpretationBridge /\
        (framework.surfaceArea framework.selectedReplicaSurface =
          framework.selectedAreaValue) /\
        (framework.entropyFromArea framework.selectedAreaValue =
          framework.selectedEntropyValue)

theorem replica_derivation_realizes_shared_surface_selection
    (framework : ReplicaGravityFramework T)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein :
      framework.nearDefectEinsteinEquationsSatisfied
        framework.selectedReplicaSurface)
    (calculation : framework.NearDefectEinsteinCalculation) :
    framework.toHolographicRegionEntropyContext.SurfaceSelectionBridgeAt
      framework.holographicEntropyModel := by
  intro _setup
  exact
    (framework.replica_periodicity_and_einstein_equations_select_minimal_surface
      fixedSurface continuation einstein calculation).2.2

theorem cone_and_ads_cft_realize_shared_area_entropy_bridge
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (cone : framework.ConeAreaCalculation)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge) :
    framework.toHolographicRegionEntropyContext.AreaEntropyBridgeAt
      framework.holographicEntropyModel := by
  intro _setup minimal
  have gravityArea :=
    framework.cone_method_computes_generalized_gravitational_entropy
      continuation minimal cone
  exact (adsCft subregion).trans gravityArea.2.2

theorem replica_outputs_make_shared_holographic_entropy_calculation_applicable
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (minimal : framework.MinimalSurfaceCondition)
    (gravityArea : framework.GeneralizedGravityAreaEntropy)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.HolographicEntropyCalculationApplicableAt
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  have sharedSetup :
      shared.SelectedHolographicRegionSetupAt
        framework.holographicEntropyModel :=
    framework
      |>.subregion_inputs_realize_selected_holographic_region_setup subregion
  have selection :
      shared.SurfaceSelectionBridgeAt framework.holographicEntropyModel := by
    intro _setup
    exact minimal.2.2
  have areaBridge :
      shared.AreaEntropyBridgeAt framework.holographicEntropyModel := by
    intro _setup _selected
    exact (adsCft subregion).trans gravityArea.2.2
  exact
    ⟨shared.setup_and_bridges_make_entropy_route_applicable
        sharedSetup selection areaBridge,
      areaCalculation,
      normalization⟩

theorem
    replica_source_inputs_make_shared_holographic_entropy_calculation_applicable
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein :
      framework.nearDefectEinsteinEquationsSatisfied
        framework.selectedReplicaSurface)
    (nearDefectCalculation : framework.NearDefectEinsteinCalculation)
    (coneCalculation : framework.ConeAreaCalculation)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.HolographicEntropyCalculationApplicableAt
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  have sharedSetup :
      shared.SelectedHolographicRegionSetupAt
        framework.holographicEntropyModel :=
    framework
      |>.subregion_inputs_realize_selected_holographic_region_setup subregion
  have selection :
      shared.SurfaceSelectionBridgeAt framework.holographicEntropyModel :=
    framework.replica_derivation_realizes_shared_surface_selection
      fixedSurface continuation einstein nearDefectCalculation
  have areaBridge :
      shared.AreaEntropyBridgeAt framework.holographicEntropyModel :=
    framework.cone_and_ads_cft_realize_shared_area_entropy_bridge
      subregion continuation coneCalculation adsCft
  exact
    ⟨shared.setup_and_bridges_make_entropy_route_applicable
        sharedSetup selection areaBridge,
      areaCalculation, normalization⟩

/--
The replica fixed-point, Einstein, cone, and AdS/CFT calculations realize the
shared structural explanation without assuming a packaged minimal-surface
condition, generalized-gravity entropy output, or established shared result.
-/
theorem replica_calculations_realize_structural_holographic_entropy_explanation
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein :
      framework.nearDefectEinsteinEquationsSatisfied
        framework.selectedReplicaSurface)
    (nearDefectCalculation : framework.NearDefectEinsteinCalculation)
    (coneCalculation : framework.ConeAreaCalculation)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.RouteStructuralHolographicEntropyExplanationAt
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  apply shared.applicable_calculation_realizes_structural_holographic_entropy_explanation
  exact
    framework
      |>.replica_source_inputs_make_shared_holographic_entropy_calculation_applicable
        subregion fixedSurface continuation einstein nearDefectCalculation
          coneCalculation adsCft areaCalculation normalization

theorem
    lm_source_derivation_makes_shared_holographic_entropy_calculation_applicable
    (framework : ReplicaGravityFramework T)
    (derivation : LMHolographicEntropyDerivation)
    (source :
      framework.lmHolographicEntropyDerivationObtains derivation) :
    framework.toHolographicRegionEntropyContext
      |>.HolographicEntropyCalculationApplicableAt
        framework.holographicEntropyModel := by
  cases derivation
  rcases source with
    ⟨subregion, fixedSurface, continuation, einstein,
      nearDefectCalculation, coneCalculation, adsCft, areaCalculation,
      normalization⟩
  exact
    framework
      |>.replica_source_inputs_make_shared_holographic_entropy_calculation_applicable
        subregion fixedSurface continuation einstein nearDefectCalculation
          coneCalculation adsCft areaCalculation normalization

theorem
    replica_calculations_realize_source_structural_holographic_entropy_explanation
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (fixedSurface : framework.ReplicaSymmetricFixedSurfaceSetup)
    (continuation : framework.AnalyticContinuationAssumptions)
    (einstein :
      framework.nearDefectEinsteinEquationsSatisfied
        framework.selectedReplicaSurface)
    (nearDefectCalculation : framework.NearDefectEinsteinCalculation)
    (coneCalculation : framework.ConeAreaCalculation)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.RouteSourceStructuralHolographicEntropyExplanationAt
        framework.holographicEntropyModel
        LMHolographicEntropyDerivation.replicaFixedSurfaceEinsteinConeAndSubregionBridge
        framework.lmHolographicEntropyDerivationObtains := by
  let shared := framework.toHolographicRegionEntropyContext
  apply
    shared
      |>.source_derivation_and_applicable_calculation_realize_source_structural_holographic_entropy_explanation
        framework.holographicEntropyModel
        LMHolographicEntropyDerivation.replicaFixedSurfaceEinsteinConeAndSubregionBridge
        framework.lmHolographicEntropyDerivationObtains
  · exact
      ⟨subregion, fixedSurface, continuation, einstein,
        nearDefectCalculation, coneCalculation, adsCft, areaCalculation,
        normalization⟩
  · exact
      framework
        |>.replica_source_inputs_make_shared_holographic_entropy_calculation_applicable
          subregion fixedSurface continuation einstein nearDefectCalculation
            coneCalculation adsCft areaCalculation normalization

/--
The full AdS/CFT realization keeps the subregion translation premises
explicit, avoiding any appeal to choice or to a generic holography label.
-/
theorem replica_route_realizes_shared_holographic_region_entropy
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (minimal : framework.MinimalSurfaceCondition)
    (gravityArea : framework.GeneralizedGravityAreaEntropy)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.EstablishedHolographicRegionEntropyAt
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  exact
    shared.calculated_area_establishes_region_entropy
      (framework
        |>.replica_outputs_make_shared_holographic_entropy_calculation_applicable
          subregion minimal gravityArea adsCft areaCalculation normalization)

theorem replica_route_exhibits_nonvacuous_shared_holographic_region_entropy
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (minimal : framework.MinimalSurfaceCondition)
    (gravityArea : framework.GeneralizedGravityAreaEntropy)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
      framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  exact
    shared.established_entropy_exhibits_nonvacuous_holographic_region_entropy
      (framework.replica_route_realizes_shared_holographic_region_entropy
        subregion minimal gravityArea adsCft areaCalculation normalization)

/--
The replica route supplies an inhabited translated entropy observable and a
common selected entropy prediction.  It does not assert preservation of every
prediction made by the two descriptions.
-/
theorem replica_route_realizes_selected_mapped_entropy_prediction_agreement
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (minimal : framework.MinimalSurfaceCondition)
    (gravityArea : framework.GeneralizedGravityAreaEntropy)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.holographicEntropyModel
      |>.DirectSelectedMappedEntropyPredictionAgreementAt := by
  let shared := framework.toHolographicRegionEntropyContext
  exact
    shared.established_entropy_realizes_selected_mapped_prediction_agreement
      (framework.replica_route_realizes_shared_holographic_region_entropy
        subregion minimal gravityArea adsCft areaCalculation normalization)

theorem replica_entropy_model_inputs_establish_theory_model_grounding
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup) :
    framework.toHolographicRegionEntropyContext
      |>.TheoryModelGroundingAt
        framework.toHolographicRegionEntropyInterpretation
        framework framework.selectedRegion
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toHolographicRegionEntropyInterpretation
  · exact
      framework
        |>.subregion_inputs_realize_selected_holographic_region_setup subregion
  · rfl
  · rfl
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem replica_route_establishes_theory_model_grounded_holographic_entropy
    (framework : ReplicaGravityFramework T)
    (subregion : framework.AdSCFTSubregionSetup)
    (minimal : framework.MinimalSurfaceCondition)
    (gravityArea : framework.GeneralizedGravityAreaEntropy)
    (adsCft : framework.AdSCFTEntropyInterpretationBridge)
    (areaCalculation :
      framework.surfaceArea framework.selectedReplicaSurface =
        framework.selectedAreaValue)
    (normalization :
      framework.entropyFromArea framework.selectedAreaValue =
        framework.selectedEntropyValue) :
    framework.toHolographicRegionEntropyContext
      |>.TheoryModelGroundedHolographicRegionEntropyAt
        framework.toHolographicRegionEntropyInterpretation
        framework framework.selectedRegion
        framework.holographicEntropyModel := by
  let shared := framework.toHolographicRegionEntropyContext
  have established :=
    framework.replica_route_realizes_shared_holographic_region_entropy
      subregion minimal gravityArea adsCft areaCalculation normalization
  exact
    shared.established_entropy_and_grounding_establish_theory_model_grounded_entropy
      framework.toHolographicRegionEntropyInterpretation
      framework framework.selectedRegion framework.holographicEntropyModel
      established
      (framework.replica_entropy_model_inputs_establish_theory_model_grounding
        subregion)

theorem grounded_replica_entropy_transfers_every_shared_claim
    (framework : ReplicaGravityFramework T)
    (grounded :
      framework.toHolographicRegionEntropyContext
        |>.TheoryModelGroundedHolographicRegionEntropyAt
          framework.toHolographicRegionEntropyInterpretation
          framework framework.selectedRegion
          framework.holographicEntropyModel) :
    ∀ claim,
      (framework.toHolographicRegionEntropyContext.toTheoryModelContext
        framework.toHolographicRegionEntropyInterpretation
        |>.theoryEntails
          (framework.toHolographicRegionEntropyContext.entropyTheoryAt
            framework framework.holographicEntropyModel)
          claim ()) ∧
        (framework.toHolographicRegionEntropyContext.toTheoryModelContext
          framework.toHolographicRegionEntropyInterpretation
          |>.trueIn
            (framework.toHolographicRegionEntropyContext.entropyWorldAt
              framework.selectedRegion framework.holographicEntropyModel)
            claim ()) :=
  framework.toHolographicRegionEntropyContext
    |>.grounded_entropy_transfers_all_shared_claims
      framework.toHolographicRegionEntropyInterpretation grounded

def ReflectionEntanglementSetup
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.timeReflectionSymmetry framework.originalGeometry ∧
    framework.bipartitePureStatePrepared framework.originalGeometry ∧
      framework.densityMatrixObtainedByPartialTrace
        framework.normalizedDensityMatrix

def ReflectionEntanglementBridge
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.ReflectionEntanglementSetup →
    framework.entanglementInterpretation
      framework.generalizedGravitationalEntropy

theorem reflection_symmetric_euclidean_preparation_has_entanglement_interpretation
    (framework : ReplicaGravityFramework T)
    (setup : framework.ReflectionEntanglementSetup)
    (bridge : framework.ReflectionEntanglementBridge) :
    framework.entanglementInterpretation
      framework.generalizedGravitationalEntropy :=
  bridge setup

def ScopeAssessment
    (framework : ReplicaGravityFramework T) : Prop :=
  ¬framework.nonintegerContinuationPhysicallyMeaningful
      framework.originalGeometry ∧
    ¬framework.analyticContinuationJustifiedBeyondExample
        framework.originalGeometry ∧
      ¬framework.timeDependentCovariantDerivationEstablished
          .timeDependentLorentzian ∧
        ¬framework.higherDerivativeSurfaceRuleEstablished
            .higherDerivativeGravity ∧
          ¬framework.nontraceExtrinsicCurvatureVanishes
            framework.selectedReplicaSurface

def QualifiedDerivationScope
    (framework : ReplicaGravityFramework T) : Prop :=
  framework.MinimalSurfaceCondition ∧
    (framework.toHolographicRegionEntropyContext
      |>.EstablishedHolographicRegionEntropyAt
          framework.holographicEntropyModel) ∧
      ¬framework.nonintegerContinuationPhysicallyMeaningful
          framework.originalGeometry ∧
        ¬framework.analyticContinuationJustifiedBeyondExample
            framework.originalGeometry ∧
          ¬framework.timeDependentCovariantDerivationEstablished
              .timeDependentLorentzian ∧
            ¬framework.higherDerivativeSurfaceRuleEstablished
                .higherDerivativeGravity ∧
              ¬framework.nontraceExtrinsicCurvatureVanishes
                framework.selectedReplicaSurface

theorem paper_scope_retains_continuation_and_extension_obligations
    (framework : ReplicaGravityFramework T)
    (minimal : framework.MinimalSurfaceCondition)
    (holographic :
      framework.toHolographicRegionEntropyContext
        |>.EstablishedHolographicRegionEntropyAt
          framework.holographicEntropyModel)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedDerivationScope :=
  ⟨minimal, holographic, scope.1, scope.2.1, scope.2.2.1,
    scope.2.2.2.1, scope.2.2.2.2⟩

namespace Countermodels

noncomputable section

structure ReducedReplicaContinuationReadout where
  integerReplicaCountValue : Nat
  normalizedTraceValue : Real
  secondReplicaTraceValue : Real
  continuedEntropyDerivativeValue : Real
  selectedEntropyValue : Real
  analyticContinuationResidualValue : Real

def ReducedReplicaContinuationReadout.HasIntegerReplicaTraceData
    (readout : ReducedReplicaContinuationReadout) : Prop :=
  2 ≤ readout.integerReplicaCountValue ∧
    readout.normalizedTraceValue = 1 ∧
      0 < readout.secondReplicaTraceValue

def ReducedReplicaContinuationReadout.HasControlledAnalyticContinuation
    (readout : ReducedReplicaContinuationReadout) : Prop :=
  readout.analyticContinuationResidualValue = 0 ∧
    readout.continuedEntropyDerivativeValue = readout.selectedEntropyValue

def integerReplicasWithoutControlledContinuation :
    ReducedReplicaContinuationReadout where
  integerReplicaCountValue := 2
  normalizedTraceValue := 1
  secondReplicaTraceValue := 1 / 2
  continuedEntropyDerivativeValue := 0
  selectedEntropyValue := 1
  analyticContinuationResidualValue := 1

theorem integer_replica_traces_do_not_supply_analytic_continuation :
    integerReplicasWithoutControlledContinuation.HasIntegerReplicaTraceData ∧
      ¬ReducedReplicaContinuationReadout.HasControlledAnalyticContinuation
        integerReplicasWithoutControlledContinuation := by
  norm_num [ReducedReplicaContinuationReadout.HasIntegerReplicaTraceData,
    ReducedReplicaContinuationReadout.HasControlledAnalyticContinuation,
    integerReplicasWithoutControlledContinuation]

structure ReducedReplicaSurfaceReadout where
  replicaOrderValue : Nat
  replicaSymmetryResidualValue : Real
  fixedSurfaceResidualValue : Real
  firstExtrinsicCurvatureTraceValue : Real
  secondExtrinsicCurvatureTraceValue : Real
  nontraceExtrinsicCurvatureNormValue : Real
  nearDefectEinsteinResidualValue : Real

def ReducedReplicaSurfaceReadout.HasReplicaSymmetricFixedSurface
    (readout : ReducedReplicaSurfaceReadout) : Prop :=
  1 < readout.replicaOrderValue ∧
    readout.replicaSymmetryResidualValue = 0 ∧
      readout.fixedSurfaceResidualValue = 0

def ReducedReplicaSurfaceReadout.HasNearDefectEinsteinControl
    (readout : ReducedReplicaSurfaceReadout) : Prop :=
  readout.nearDefectEinsteinResidualValue = 0

def ReducedReplicaSurfaceReadout.HasMinimalSurface
    (readout : ReducedReplicaSurfaceReadout) : Prop :=
  readout.firstExtrinsicCurvatureTraceValue = 0 ∧
    readout.secondExtrinsicCurvatureTraceValue = 0

def ReducedReplicaSurfaceReadout.HasVanishingFullExtrinsicCurvature
    (readout : ReducedReplicaSurfaceReadout) : Prop :=
  readout.nontraceExtrinsicCurvatureNormValue = 0

def fixedSurfaceWithoutEinsteinControl : ReducedReplicaSurfaceReadout where
  replicaOrderValue := 2
  replicaSymmetryResidualValue := 0
  fixedSurfaceResidualValue := 0
  firstExtrinsicCurvatureTraceValue := 1
  secondExtrinsicCurvatureTraceValue := 0
  nontraceExtrinsicCurvatureNormValue := 1
  nearDefectEinsteinResidualValue := 1

def minimalSurfaceWithNonzeroShear : ReducedReplicaSurfaceReadout where
  replicaOrderValue := 2
  replicaSymmetryResidualValue := 0
  fixedSurfaceResidualValue := 0
  firstExtrinsicCurvatureTraceValue := 0
  secondExtrinsicCurvatureTraceValue := 0
  nontraceExtrinsicCurvatureNormValue := 1
  nearDefectEinsteinResidualValue := 0

theorem replica_fixed_surface_does_not_supply_einstein_equations :
    fixedSurfaceWithoutEinsteinControl.HasReplicaSymmetricFixedSurface ∧
      ¬fixedSurfaceWithoutEinsteinControl.HasNearDefectEinsteinControl := by
  norm_num [ReducedReplicaSurfaceReadout.HasReplicaSymmetricFixedSurface,
    ReducedReplicaSurfaceReadout.HasNearDefectEinsteinControl,
    fixedSurfaceWithoutEinsteinControl]

theorem replica_fixed_surface_without_einstein_control_is_not_minimal :
    fixedSurfaceWithoutEinsteinControl.HasReplicaSymmetricFixedSurface ∧
      ¬fixedSurfaceWithoutEinsteinControl.HasMinimalSurface := by
  norm_num [ReducedReplicaSurfaceReadout.HasReplicaSymmetricFixedSurface,
    ReducedReplicaSurfaceReadout.HasMinimalSurface,
    fixedSurfaceWithoutEinsteinControl]

theorem vanishing_curvature_traces_do_not_make_the_surface_totally_geodesic :
    minimalSurfaceWithNonzeroShear.HasMinimalSurface ∧
      ¬minimalSurfaceWithNonzeroShear.HasVanishingFullExtrinsicCurvature := by
  norm_num [ReducedReplicaSurfaceReadout.HasMinimalSurface,
    ReducedReplicaSurfaceReadout.HasVanishingFullExtrinsicCurvature,
    minimalSurfaceWithNonzeroShear]

structure ReducedScalarContinuationReadout where
  scalarReplicaEntropyChangeValue : Real
  scalarAreaEntropyChangeValue : Real
  scalarCalculationResidualValue : Real
  generalContinuationResidualValue : Real

def ReducedScalarContinuationReadout.HasCalculatedScalarAreaAgreement
    (readout : ReducedScalarContinuationReadout) : Prop :=
  readout.scalarReplicaEntropyChangeValue =
      readout.scalarAreaEntropyChangeValue ∧
    readout.scalarCalculationResidualValue = 0

def ReducedScalarContinuationReadout.HasGeneralContinuationJustification
    (readout : ReducedScalarContinuationReadout) : Prop :=
  readout.generalContinuationResidualValue = 0

def scalarAgreementWithoutGeneralContinuation :
    ReducedScalarContinuationReadout where
  scalarReplicaEntropyChangeValue := 1
  scalarAreaEntropyChangeValue := 1
  scalarCalculationResidualValue := 0
  generalContinuationResidualValue := 1

theorem scalar_example_agreement_does_not_justify_general_continuation :
    scalarAgreementWithoutGeneralContinuation.HasCalculatedScalarAreaAgreement ∧
      ¬ReducedScalarContinuationReadout.HasGeneralContinuationJustification
        scalarAgreementWithoutGeneralContinuation := by
  norm_num [ReducedScalarContinuationReadout.HasCalculatedScalarAreaAgreement,
    ReducedScalarContinuationReadout.HasGeneralContinuationJustification,
    scalarAgreementWithoutGeneralContinuation]

structure ReducedGravityEntropyReadout where
  surfaceAreaValue : Real
  newtonConstantValue : Real
  classicalGravityEntropyValue : Real
  coneCalculationResidualValue : Real
  boundaryEntropyValue : Real
  boundaryTranslationResidualValue : Real
  higherDerivativeEntropyValue : Real
  higherDerivativeCorrectionValue : Real
  higherDerivativeRuleResidualValue : Real
  lorentzianContinuationResidualValue : Real

def ReducedGravityEntropyReadout.HasClassicalConeAreaEntropy
    (readout : ReducedGravityEntropyReadout) : Prop :=
  0 < readout.surfaceAreaValue ∧
    0 < readout.newtonConstantValue ∧
      readout.classicalGravityEntropyValue =
          readout.surfaceAreaValue / (4 * readout.newtonConstantValue) ∧
        readout.coneCalculationResidualValue = 0

def ReducedGravityEntropyReadout.HasBoundaryEntanglementDerivation
    (readout : ReducedGravityEntropyReadout) : Prop :=
  readout.boundaryEntropyValue = readout.classicalGravityEntropyValue ∧
    readout.boundaryTranslationResidualValue = 0

def ReducedGravityEntropyReadout.HasHigherDerivativeEntropyRule
    (readout : ReducedGravityEntropyReadout) : Prop :=
  readout.higherDerivativeEntropyValue =
      readout.surfaceAreaValue / (4 * readout.newtonConstantValue) +
        readout.higherDerivativeCorrectionValue ∧
    readout.higherDerivativeRuleResidualValue = 0

def ReducedGravityEntropyReadout.HasCovariantLorentzianExtension
    (readout : ReducedGravityEntropyReadout) : Prop :=
  readout.lorentzianContinuationResidualValue = 0

def classicalConeWithoutFurtherBridges : ReducedGravityEntropyReadout where
  surfaceAreaValue := 4
  newtonConstantValue := 1
  classicalGravityEntropyValue := 1
  coneCalculationResidualValue := 0
  boundaryEntropyValue := 1
  boundaryTranslationResidualValue := 1
  higherDerivativeEntropyValue := 2
  higherDerivativeCorrectionValue := 1
  higherDerivativeRuleResidualValue := 1
  lorentzianContinuationResidualValue := 1

theorem classical_area_entropy_does_not_supply_boundary_entanglement_bridge :
    classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy ∧
      ¬classicalConeWithoutFurtherBridges.HasBoundaryEntanglementDerivation := by
  norm_num [ReducedGravityEntropyReadout.HasClassicalConeAreaEntropy,
    ReducedGravityEntropyReadout.HasBoundaryEntanglementDerivation,
    classicalConeWithoutFurtherBridges]

theorem classical_area_entropy_does_not_establish_higher_derivative_rule :
    classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy ∧
      ¬classicalConeWithoutFurtherBridges.HasHigherDerivativeEntropyRule := by
  norm_num [ReducedGravityEntropyReadout.HasClassicalConeAreaEntropy,
    ReducedGravityEntropyReadout.HasHigherDerivativeEntropyRule,
    classicalConeWithoutFurtherBridges]

theorem classical_area_entropy_does_not_establish_lorentzian_extension :
    classicalConeWithoutFurtherBridges.HasClassicalConeAreaEntropy ∧
      ¬classicalConeWithoutFurtherBridges.HasCovariantLorentzianExtension := by
  norm_num [ReducedGravityEntropyReadout.HasClassicalConeAreaEntropy,
    ReducedGravityEntropyReadout.HasCovariantLorentzianExtension,
    classicalConeWithoutFurtherBridges]

end

end Countermodels

end ReplicaGravityFramework

end PhysicsLogic.Papers.LewkowyczMaldacena2013
