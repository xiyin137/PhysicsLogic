import PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004
import PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for BBCKK 2004

Every source-map atom is interpreted by a proposition from the paper-local
semantic vocabulary. Every route has a compile-checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : PartitionZeroTypes) where
  framework : PartitionZeroFramework T

namespace SemanticContext

variable {T : PartitionZeroTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finiteRangeLatticeSetup =>
      context.framework.FiniteRangeLatticeSetup
        context.framework.selectedModel
  | .assumptionC =>
      context.framework.AssumptionCAt context.framework.selectedModel
  | .contourRepresentationCalculation =>
      context.framework.ContourRepresentationCalculation
  | .exactContourRepresentation =>
      context.framework.ContourRepresentationResult
        context.framework.selectedModel
  | .clusterExpansionCalculation =>
      context.framework.ClusterExpansionCalculation
  | .controlledClusterExpansion =>
      context.framework.ClusterExpansionResult
        context.framework.selectedModel
  | .metastableFreeEnergyCalculation =>
      context.framework.MetastableFreeEnergyCalculation
  | .controlledMetastableFreeEnergies =>
      context.framework.MetastableFreeEnergyResult
        context.framework.selectedModel
  | .selectedCoexistenceSetup =>
      context.framework.SelectedPhysicalCoexistenceSetup
  | .physicalPhaseInterpretationCalculation =>
      context.framework.PhysicalPhaseInterpretationCalculation
  | .physicalCoexistence =>
      context.framework.PhysicalCoexistenceResult
  | .torusPhaseSumCalculation =>
      context.framework.TorusPhaseSumCalculation
  | .controlledTorusPhaseSum =>
      context.framework.ControlledTorusPhaseSumResult
  | .importedPreviousZeroTheorem =>
      context.framework.ImportedPreviousZeroLocationTheorem
  | .partitionZeroControl =>
      context.framework.PartitionZeroControlResult
  | .physicalSingularityBoundaryBridge =>
      context.framework.PhysicalSingularityBoundaryBridge
  | .sharedBoundaryZeroCorrespondence =>
      context.framework.toPartitionZeroPhaseBoundaryContext
        |>.EstablishedPartitionZeroPhaseBoundaryAt
          context.framework.partitionZeroPhaseBoundaryModel
  | .standardIsingSetup =>
      context.framework.AssumptionCAt
          context.framework.standardIsingModel ∧
        context.framework.plusMinusSymmetryAt
          context.framework.standardIsingModel
  | .standardIsingCalculation =>
      context.framework.IsingApplicationCalculation
  | .standardIsingCircleAndDensity =>
      context.framework.allPeriodicZerosExactlyOnUnitCircle
          context.framework.standardIsingModel ∧
        context.framework.zerosSpacedAtInverseVolumeScaleAlongCoexistence
          context.framework.standardIsingModel context.framework.firstPhase
            context.framework.secondPhase ∧
        context.framework.zeroDensityDefinedAlongCoexistence
          context.framework.standardIsingModel context.framework.firstPhase
            context.framework.secondPhase
  | .perturbedIsingSetup =>
      context.framework.AssumptionCAt
        context.framework.perturbedIsingModel
  | .perturbedIsingCalculation =>
      context.framework.PerturbedIsingApplicationCalculation
  | .perturbedIsingLocalization =>
      context.framework.everyPeriodicZeroNearCoexistenceSet
          context.framework.perturbedIsingModel ∧
        (context.framework.plusMinusSymmetryAt
            context.framework.perturbedIsingModel →
          context.framework.allPeriodicZerosExactlyOnUnitCircle
            context.framework.perturbedIsingModel)
  | .blumeCapelSetup =>
      context.framework.AssumptionCAt context.framework.blumeCapelModel ∧
        context.framework.blumeCapelHasThreeStablePhasesAtMultiplePoint
          context.framework.selectedControl
  | .blumeCapelCalculation =>
      context.framework.BlumeCapelApplicationCalculation
  | .blumeCapelZeroCurves =>
      context.framework.blumeCapelZerosConcentrateOnTwoCurves
          context.framework.blumeCapelModel ∧
        context.framework.blumeCapelCurvesMeetAtBifurcationPoints
          context.framework.blumeCapelModel ∧
        context.framework.zeroMultiplicityBoundedByStablePhaseCount
          context.framework.blumeCapelModel
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopeConclusion =>
      context.framework.theoremAppliesOnlyAtLowTemperature
          context.framework.selectedModel ∧
        context.framework.exactCircleNeedsSymmetry
          context.framework.perturbedIsingModel ∧
        ¬context.framework.provesAllTemperaturePottsZeroControl
          context.framework.pottsFieldModel ∧
        ¬context.framework.resolvesMultiplePointZerosToExponentialPrecision
          context.framework.blumeCapelModel

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem assumptions_and_contours_route_is_semantically_realized
    (context : SemanticContext T)
    (assumptionC :
      context.framework.AssumptionCAt context.framework.selectedModel)
    (calculation :
      context.framework.ContourRepresentationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .assumptionsAndContours := by
  apply certifyIndependentRoute context .assumptionsAndContours
    assumptionsAndContoursRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [assumptionsAndContoursRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelSetup
        .modelSetup .finiteRangeLatticeSetup (by decide) (by rfl)
          assumptionC.1
    · exact certifyPremiseFreeAtomStep context .stateAssumptionC
        .assumptionC .assumptionC (by decide) (by rfl) assumptionC
    · exact certifyPremiseFreeAtomStep context .supplyContourCalculation
        .contourCalculation .contourRepresentationCalculation
        (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveContourResult
        [.assumptionC, .contourCalculation]
        .contourResult .exactContourRepresentation (by decide) (by rfl)
      intro premises
      have selectedAssumption :=
        atomOfPremise context premises .assumptionC .assumptionC
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .contourCalculation
          .contourRepresentationCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.assumption_c_and_contour_calculation_give_exact_contour_model
            context.framework.selectedModel selectedAssumption
              selectedCalculation
  · rfl
  · rfl
  · rfl

theorem cluster_and_metastability_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (clusterCalculation :
      context.framework.ClusterExpansionCalculation)
    (metastableCalculation :
      context.framework.MetastableFreeEnergyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .clusterExpansionAndMetastability := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          clusterExpansionAndMetastabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact contourCertificate
  apply certifyDependentRoute context .clusterExpansionAndMetastability
    clusterExpansionAndMetastabilityRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [clusterExpansionAndMetastabilityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyClusterCalculation
        .clusterCalculation .clusterExpansionCalculation
        (by decide) (by rfl) clusterCalculation
    · apply certifyPremiseAwareStep context .deriveClusterResult
        [.assumptionC, .contourResult, .clusterCalculation]
        .clusterResult .controlledClusterExpansion (by decide) (by rfl)
      intro premises
      have selectedAssumption :=
        atomOfPremise context premises .assumptionC .assumptionC
          (by simp) (by rfl)
      have selectedContours :=
        atomOfPremise context premises .contourResult
          .exactContourRepresentation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .clusterCalculation
          .clusterExpansionCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.contour_representation_and_cluster_expansion_control_all_contours
            context.framework.selectedModel selectedAssumption
              selectedContours selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyMetastableCalculation .metastableCalculation
        .metastableFreeEnergyCalculation (by decide) (by rfl)
          metastableCalculation
    · apply certifyPremiseAwareStep context .deriveMetastableResult
        [.assumptionC, .clusterResult, .metastableCalculation]
        .metastableResult .controlledMetastableFreeEnergies
          (by decide) (by rfl)
      intro premises
      have selectedAssumption :=
        atomOfPremise context premises .assumptionC .assumptionC
          (by simp) (by rfl)
      have selectedClusters :=
        atomOfPremise context premises .clusterResult
          .controlledClusterExpansion (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .metastableCalculation
          .metastableFreeEnergyCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.cluster_expansion_constructs_controlled_metastable_free_energies
            context.framework.selectedModel selectedAssumption
              selectedClusters selectedCalculation
  · rfl
  · rfl
  · rfl

theorem physical_coexistence_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastableCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (setup : context.framework.SelectedPhysicalCoexistenceSetup)
    (calculation :
      context.framework.PhysicalPhaseInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalCoexistence := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalCoexistenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.clusterExpansionAndMetastability, .assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact metastableCertificate
    · exact contourCertificate
  apply certifyDependentRoute context .physicalCoexistence
    physicalCoexistenceRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [physicalCoexistenceRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCoexistenceSetup
        .coexistenceSetup .selectedCoexistenceSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyPhaseInterpretation
        .phaseInterpretation .physicalPhaseInterpretationCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveCoexistenceResult
        [.metastableResult, .coexistenceSetup, .phaseInterpretation]
          .coexistenceResult .physicalCoexistence (by decide) (by rfl)
      intro premises
      have selectedMetastable :=
        atomOfPremise context premises .metastableResult
          .controlledMetastableFreeEnergies (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context premises .coexistenceSetup
          .selectedCoexistenceSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .phaseInterpretation
          .physicalPhaseInterpretationCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.distinguishable_stable_phases_realize_physical_coexistence
            selectedMetastable selectedSetup selectedCalculation
  · rfl
  · rfl
  · rfl

theorem periodic_torus_phase_sum_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastableCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (calculation : context.framework.TorusPhaseSumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicTorusPhaseSum := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds periodicTorusPhaseSumRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.clusterExpansionAndMetastability, .assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact metastableCertificate
    · exact contourCertificate
  apply certifyDependentRoute context .periodicTorusPhaseSum
    periodicTorusPhaseSumRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [periodicTorusPhaseSumRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyTorusCalculation
        .torusCalculation .torusPhaseSumCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveTorusResult
        [.assumptionC, .metastableResult, .torusCalculation]
          .torusResult .controlledTorusPhaseSum (by decide) (by rfl)
      intro premises
      have selectedAssumption :=
        atomOfPremise context premises .assumptionC .assumptionC
          (by simp) (by rfl)
      have selectedMetastable :=
        atomOfPremise context premises .metastableResult
          .controlledMetastableFreeEnergies (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .torusCalculation
          .torusPhaseSumCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.metastable_weights_control_the_periodic_torus_partition_function
            selectedAssumption selectedMetastable selectedCalculation
  · rfl
  · rfl
  · rfl

theorem zero_location_and_phase_boundary_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastableCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (coexistenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalCoexistence)
    (torusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicTorusPhaseSum)
    (imported :
      context.framework.ImportedPreviousZeroLocationTheorem)
    (bridge : context.framework.PhysicalSingularityBoundaryBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroLocationAndPhaseBoundary := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          zeroLocationAndPhaseBoundaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.physicalCoexistence, .periodicTorusPhaseSum,
          .clusterExpansionAndMetastability, .assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact coexistenceCertificate
    · exact torusCertificate
    · exact metastableCertificate
    · exact contourCertificate
  apply certifyDependentRoute context .zeroLocationAndPhaseBoundary
    zeroLocationAndPhaseBoundaryRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [zeroLocationAndPhaseBoundaryRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .importPreviousZeroTheorem
        .importedZeroTheorem .importedPreviousZeroTheorem
          (by decide) (by rfl) imported
    · apply certifyPremiseAwareStep context .deriveZeroResult
        [.coexistenceSetup, .torusResult, .importedZeroTheorem]
          .zeroResult .partitionZeroControl (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .coexistenceSetup
          .selectedCoexistenceSetup (by simp) (by rfl)
      have selectedPhaseSum :=
        atomOfPremise context premises .torusResult
          .controlledTorusPhaseSum (by simp) (by rfl)
      have selectedImported :=
        atomOfPremise context premises .importedZeroTheorem
          .importedPreviousZeroTheorem (by simp) (by rfl)
      exact
        context.framework
          |>.controlled_phase_sum_and_imported_zero_theorem_locate_zeros
            selectedPhaseSum selectedSetup selectedImported
    · exact certifyPremiseFreeAtomStep context
        .supplySingularityBoundaryBridge .singularityBoundaryBridge
        .physicalSingularityBoundaryBridge (by decide) (by rfl) bridge
    · apply certifyPremiseAwareStep context .deriveSharedCorrespondence
        [.torusResult, .coexistenceSetup, .coexistenceResult,
          .zeroResult, .singularityBoundaryBridge]
        .sharedCorrespondence .sharedBoundaryZeroCorrespondence
          (by decide) (by rfl)
      intro premises
      have selectedPhaseSum :=
        atomOfPremise context premises .torusResult
          .controlledTorusPhaseSum (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context premises .coexistenceSetup
          .selectedCoexistenceSetup (by simp) (by rfl)
      have selectedCoexistence :=
        atomOfPremise context premises .coexistenceResult
          .physicalCoexistence (by simp) (by rfl)
      have selectedControl :=
        atomOfPremise context premises .zeroResult
          .partitionZeroControl (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .singularityBoundaryBridge
          .physicalSingularityBoundaryBridge (by simp) (by rfl)
      exact
        context.framework
          |>.bbckk_route_realizes_shared_partition_zero_correspondence
            selectedPhaseSum selectedSetup.1 selectedSetup.2.1
              selectedControl selectedBridge selectedCoexistence.2.2.2
  · rfl
  · rfl
  · rfl

theorem standard_ising_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastableCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (coexistenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalCoexistence)
    (torusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicTorusPhaseSum)
    (zeroCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroLocationAndPhaseBoundary)
    (assumptionC :
      context.framework.AssumptionCAt context.framework.standardIsingModel)
    (symmetry :
      context.framework.plusMinusSymmetryAt
        context.framework.standardIsingModel)
    (calculation : context.framework.IsingApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .standardIsing := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds standardIsingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.zeroLocationAndPhaseBoundary, .physicalCoexistence,
          .periodicTorusPhaseSum, .clusterExpansionAndMetastability,
          .assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact zeroCertificate
    · exact coexistenceCertificate
    · exact torusCertificate
    · exact metastableCertificate
    · exact contourCertificate
  apply certifyDependentRoute context .standardIsing standardIsingRoute
    (by rfl) dependencies
  · intro stepId stepMem
    simp [standardIsingRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateIsingSetup
        .isingSetup .standardIsingSetup (by decide) (by rfl)
          ⟨assumptionC, symmetry⟩
    · exact certifyPremiseFreeAtomStep context .supplyIsingCalculation
        .isingCalculation .standardIsingCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveIsingResult
        [.isingSetup, .zeroResult, .isingCalculation]
          .isingResult .standardIsingCircleAndDensity (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .isingSetup .standardIsingSetup
          (by simp) (by rfl)
      have selectedControl :=
        atomOfPremise context premises .zeroResult .partitionZeroControl
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .isingCalculation
          .standardIsingCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.ising_symmetry_and_low_temperature_control_give_circle_and_density
            selectedControl selectedSetup.1 selectedSetup.2
              selectedCalculation
  · rfl
  · rfl
  · rfl

theorem perturbed_ising_and_blume_capel_route_is_semantically_realized
    (context : SemanticContext T)
    (contourCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastableCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (coexistenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalCoexistence)
    (torusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicTorusPhaseSum)
    (zeroCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroLocationAndPhaseBoundary)
    (perturbedAssumption :
      context.framework.AssumptionCAt context.framework.perturbedIsingModel)
    (perturbedCalculation :
      context.framework.PerturbedIsingApplicationCalculation)
    (blumeAssumption :
      context.framework.AssumptionCAt context.framework.blumeCapelModel)
    (threePhase :
      context.framework.blumeCapelHasThreeStablePhasesAtMultiplePoint
        context.framework.selectedControl)
    (blumeCalculation :
      context.framework.BlumeCapelApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbedIsingAndBlumeCapel := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          perturbedIsingAndBlumeCapelRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.zeroLocationAndPhaseBoundary, .physicalCoexistence,
          .periodicTorusPhaseSum, .clusterExpansionAndMetastability,
          .assumptionsAndContours]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact zeroCertificate
    · exact coexistenceCertificate
    · exact torusCertificate
    · exact metastableCertificate
    · exact contourCertificate
  apply certifyDependentRoute context .perturbedIsingAndBlumeCapel
    perturbedIsingAndBlumeCapelRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [perturbedIsingAndBlumeCapelRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePerturbedSetup
        .perturbedSetup .perturbedIsingSetup (by decide) (by rfl)
          perturbedAssumption
    · exact certifyPremiseFreeAtomStep context
        .supplyPerturbedCalculation .perturbedCalculation
        .perturbedIsingCalculation (by decide) (by rfl)
          perturbedCalculation
    · apply certifyPremiseAwareStep context .derivePerturbedResult
        [.perturbedSetup, .zeroResult, .perturbedCalculation]
          .perturbedResult .perturbedIsingLocalization
            (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .perturbedSetup
          .perturbedIsingSetup (by simp) (by rfl)
      have selectedControl :=
        atomOfPremise context premises .zeroResult .partitionZeroControl
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .perturbedCalculation
          .perturbedIsingCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.perturbed_ising_keeps_localization_but_circle_needs_symmetry
            selectedControl selectedSetup selectedCalculation
    · exact certifyPremiseFreeAtomStep context .stateBlumeSetup
        .blumeSetup .blumeCapelSetup (by decide) (by rfl)
          ⟨blumeAssumption, threePhase⟩
    · exact certifyPremiseFreeAtomStep context .supplyBlumeCalculation
        .blumeCalculation .blumeCapelCalculation
          (by decide) (by rfl) blumeCalculation
    · apply certifyPremiseAwareStep context .deriveBlumeResult
        [.blumeSetup, .zeroResult, .blumeCalculation]
          .blumeResult .blumeCapelZeroCurves (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .blumeSetup .blumeCapelSetup
          (by simp) (by rfl)
      have selectedControl :=
        atomOfPremise context premises .zeroResult .partitionZeroControl
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .blumeCalculation
          .blumeCapelCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.blume_capel_three_phase_point_produces_two_zero_curves
            selectedControl selectedSetup.1 selectedSetup.2
              selectedCalculation
  · rfl
  · rfl
  · rfl

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  apply certifyIndependentRoute context .scope scopeRoute
    (by rfl) (by rfl)
  · intro stepId stepMem
    simp [scopeRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment (by decide) (by rfl) assessment
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.scopeAssessment] .scopeResult .scopeConclusion
          (by decide) (by rfl)
      intro premises
      have selectedAssessment :=
        atomOfPremise context premises .scopeAssessment .scopeAssessment
          (by simp) (by rfl)
      exact
        context.framework
          |>.scope_preserves_low_temperature_and_multiple_point_qualifications
            selectedAssessment
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (contours :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .assumptionsAndContours)
    (metastability :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .clusterExpansionAndMetastability)
    (coexistence :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .physicalCoexistence)
    (torus :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicTorusPhaseSum)
    (zeros :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroLocationAndPhaseBoundary)
    (ising :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .standardIsing)
    (applications :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbedIsingAndBlumeCapel)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004
