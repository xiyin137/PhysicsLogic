import PhysicsLogic.Logic.Semantics
import PhysicsLogic.Papers.GarwinLedermanWeinrich1957
import PhysicsLogic.Papers.GarwinLedermanWeinrich1957.SourceMap

/-!
# Semantic Coverage for Garwin, Lederman, and Weinrich 1957

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked realization theorem. Dependent routes
recover predecessor results from certified route outputs; they do not accept
those conclusions again as unrelated assumptions.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace PhysicsLogic.Papers.GarwinLedermanWeinrich1957

open PhysicsLogic.Logic

structure SemanticContext (T : Garwin1957Types) where
  framework : GarwinExperimentFramework T

namespace SemanticContext

variable {T : Garwin1957Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .decayProposalSetup => context.framework.DecayProposalSetup
  | .decayProposalCalculation => context.framework.DecayProposalCalculation
  | .decayProposalResult => context.framework.DecayProposalResult
  | .stoppedMuonApparatusSetup =>
      context.framework.StoppedMuonApparatusSetup
  | .delayedDetectionCalculation =>
      context.framework.DelayedDetectionCalculation
  | .stoppedMuonApparatusResult =>
      context.framework.StoppedMuonApparatusResult
  | .precessionScanSetup => context.framework.PrecessionScanSetup
  | .precessionScanCalculation => context.framework.PrecessionScanCalculation
  | .polarizationInterpretationCalculation =>
      context.framework.PolarizationInterpretationCalculation
  | .precessionScanResult => context.framework.PrecessionScanResult
  | .stoppedPionControlSetup => context.framework.StoppedPionControlSetup
  | .stoppedPionControlCalculation =>
      context.framework.StoppedPionControlCalculation
  | .stoppedPionControlInterpretation =>
      context.framework.StoppedPionControlInterpretation
  | .stoppedPionControlScope => context.framework.StoppedPionControlScope
  | .stoppedPionControlResult => context.framework.StoppedPionControlResult
  | .performedPrecessionInfluenceResult =>
      context.framework.PerformedPrecessionInfluenceResult
  | .parityInferenceSetup => context.framework.ParityInferenceSetup
  | .parityConservationPredictionCalculation =>
      context.framework.ParityConservationPredictionCalculation
  | .parityViolationInterpretationCalculation =>
      context.framework.ParityViolationInterpretationCalculation
  | .parityViolationResult => context.framework.ParityViolationResult
  | .importedChargeConjugationTheorem =>
      context.framework.ImportedChargeConjugationTheorem
  | .discreteSymmetryScopeAssessment =>
      context.framework.DiscreteSymmetryScopeAssessment
  | .chargeConjugationResult => context.framework.ChargeConjugationResult
  | .angularFitSetup => context.framework.AngularFitSetup
  | .angularFitCalculation => context.framework.AngularFitCalculation
  | .angularFitScopeAssessment => context.framework.AngularFitScopeAssessment
  | .angularFitResult => context.framework.AngularFitResult
  | .magneticMomentSetup => context.framework.MagneticMomentSetup
  | .fieldIntervalMomentCalculation =>
      context.framework.FieldIntervalMomentCalculation
  | .transitMomentCalculation => context.framework.TransitMomentCalculation
  | .momentPrecisionScope => context.framework.MomentPrecisionScope
  | .magneticMomentResult => context.framework.MagneticMomentResult
  | .rotationCheckSetup => context.framework.RotationCheckSetup
  | .rotationCheckCalculation => context.framework.RotationCheckCalculation
  | .spinAssessment => context.framework.SpinAssessment
  | .rotationAndSpinResult => context.framework.RotationAndSpinResult
  | .modelComparisonSetup => context.framework.ModelComparisonSetup
  | .modelComparisonCalculation => context.framework.ModelComparisonCalculation
  | .proofNoteModelAssessment => context.framework.ProofNoteModelAssessment
  | .modelComparisonResult => context.framework.ModelComparisonResult
  | .extensionSetup => context.framework.ExtensionSetup
  | .extensionCalculation => context.framework.ExtensionCalculation
  | .extensionScopeAssessment => context.framework.ExtensionScopeAssessment
  | .extensionResult => context.framework.ExtensionResult
  | .completePaperResult => context.framework.CompletePaperResult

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
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
      (by decide) lookup rule

private theorem certifyRoute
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

/-! Independent inputs added by each dependent route. -/

def ApparatusRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.experimentalRegime ∧
    framework.preparesAt
      framework.forwardDecayPreparation framework.forwardPositiveMuonBeam
        framework.transportedPolarizedState framework.experimentalRegime ∧
    framework.beamFormedByForwardPionDecayInFlightAt
      framework.forwardPositiveMuonBeam framework.positivePionBeam
        framework.positivePionDecay framework.experimentalRegime ∧
    framework.beamStoppedInTargetAt
      framework.forwardPositiveMuonBeam framework.carbonTarget
        framework.experimentalRegime ∧
    framework.stopTaggedByCoincidenceAt
      framework.forwardPositiveMuonBeam framework.stopCoincidence
        framework.experimentalRegime ∧
    framework.delayedGateSelectsAfterStopAt
      framework.delayedGate framework.stopCoincidence
        framework.experimentalRegime ∧
    framework.gateWindowMicrosecondsAt
      framework.delayedGate 0.75 2.0 framework.experimentalRegime ∧
    framework.detectorThresholdSelectsElectronsAt
      framework.electronEnergyThreshold framework.selectedApparatus
        framework.experimentalRegime ∧
    framework.thresholdMeVAt
      framework.electronEnergyThreshold 25 framework.experimentalRegime

def PrecessionRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.gNearTwoMaintainsPolarizationDuringTransportAt
      framework.forwardPositiveMuonBeam framework.experimentalRegime ∧
    framework.slowingStoppingAndWaitingPreservePolarizationAt
      framework.forwardPositiveMuonBeam framework.carbonTarget
        framework.experimentalRegime ∧
    (framework.angularDistributionHasOnePlusACosThetaFormAt
        framework.selectedAngularDistribution framework.asymmetryCoefficient
          framework.experimentalRegime ∧
      framework.SelectedObservedAngularFormulaAt) ∧
    framework.zeroFieldSamplesSelectedAngleAt
      framework.zeroVerticalField framework.zeroFieldConfiguration
        framework.experimentalRegime ∧
    framework.verticalFieldPrecessesSpinAt
      framework.verticalPrecessionField framework.selectedMuonSpin
        framework.experimentalRegime ∧
    framework.magnetizingCurrentControlsFieldAt
      framework.selectedMagnetizingCurrent framework.verticalPrecessionField
        framework.experimentalRegime

def ControlRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.preparesAt
      framework.stoppedPionControlPreparation framework.stoppedPionMuonBeam
        framework.isotropicControlState framework.experimentalRegime ∧
    framework.absorberReductionStopsPionsAtTargetAt
      framework.carbonTarget framework.experimentalRegime ∧
    framework.beamStoppedInTargetAt
      framework.stoppedPionMuonBeam framework.carbonTarget
        framework.experimentalRegime ∧
    framework.selectedFieldCountingAlternativeConsideredAt
      framework.experimentalRegime

def ParityRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.physicalTransformation framework.spaceReflection ∧
    framework.configurationTransformsTo
      framework.spaceReflection framework.forwardConfiguration
        framework.reflectedConfiguration ∧
    framework.parityMapsSelectedConfigurationsAt
      framework.spaceReflection framework.forwardConfiguration
        framework.reflectedConfiguration framework.experimentalRegime ∧
    framework.configurationAdmissibleAt
      framework.forwardConfiguration framework.experimentalRegime ∧
    framework.configurationAdmissibleAt
      framework.reflectedConfiguration framework.experimentalRegime

def FitRouteInputs (framework : GarwinExperimentFramework T) : Prop :=
  (framework.theoreticalCurveUsesOneMinusThirdCosAt
      framework.fittedAngularDistribution framework.experimentalRegime ∧
    framework.SelectedTheoreticalFitFormulaAt) ∧
    framework.fittedCurveUsesGTwoAt
      framework.fittedAngularDistribution framework.experimentalRegime ∧
    framework.detectorBreadthFoldedIntoFitAt
      framework.fittedAngularDistribution framework.experimentalRegime ∧
    framework.gateSmearingAndDecayFoldedIntoFitAt
      framework.fittedAngularDistribution framework.experimentalRegime ∧
    framework.residualFieldFoldedIntoFitAt
      framework.fittedAngularDistribution framework.residualCyclotronField
        framework.experimentalRegime

def MomentRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.peakValleyFieldIntervalObservedAt
      framework.precessionScanRecord framework.experimentalRegime ∧
    framework.finiteGateMomentCorrectionAppliedAt
      framework.gateWidthCorrection framework.precessionScanRecord
        framework.experimentalRegime ∧
    framework.correctionApproximatelyAt
      framework.gateWidthCorrection 1.06 framework.experimentalRegime

def RotationRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.detectorShiftedByAngleAt
      framework.rotatedDetectorConfiguration framework.detectorRotationAngle
        framework.experimentalRegime ∧
    framework.angleApproximatelyDegreesAt
      framework.detectorRotationAngle 35 framework.experimentalRegime ∧
    framework.precessionCurveShiftObservedAt
      framework.rotatedCounterRecord framework.precessionShiftAngle
        framework.experimentalRegime

def ModelRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.twoComponentNeutrinoModelProposedAt framework.highEnergyRegime ∧
    framework.highEnergyThresholdSelectedAt
      framework.highEnergyElectronThreshold framework.highEnergyRegime ∧
    framework.thresholdMeVAt
      framework.highEnergyElectronThreshold 35 framework.highEnergyRegime

def ExtensionRouteInputs
    (framework : GarwinExperimentFramework T) : Prop :=
  framework.beamStoppedInTargetAt
      framework.negativeMuonBeam framework.carbonTarget
        framework.negativeMuonRegime ∧
    framework.beamStoppedInTargetAt
      framework.forwardPositiveMuonBeam framework.polyethyleneTarget
        framework.materialComparisonRegime ∧
    framework.beamStoppedInTargetAt
      framework.forwardPositiveMuonBeam framework.calciumTarget
        framework.materialComparisonRegime ∧
    framework.beamStoppedInTargetAt
      framework.forwardPositiveMuonBeam framework.emulsionTarget
        framework.materialComparisonRegime

theorem decay_proposal_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DecayProposalSetup)
    (calculation : context.framework.DecayProposalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .decayProposal := by
  have setupClaim := atomClaim context .proposalSetup
    .decayProposalSetup (by rfl) setup
  have calculationClaim := atomClaim context .proposalCalculation
    .decayProposalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom proposalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProposalSetup, .supplyProposalCalculation,
        .deriveProposalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProposalSetup
        .proposalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyProposalCalculation
        .proposalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveProposalResult
        [.proposalSetup, .proposalCalculation] .proposalResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.proposalSetup, .proposalCalculation]
          premises .proposalSetup .decayProposalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.proposalSetup, .proposalCalculation]
          premises .proposalCalculation .decayProposalCalculation
            (by simp) (by rfl)
      exact atomClaim context .proposalResult .decayProposalResult
        (by rfl)
          (context.framework
            |>.lee_yang_proposal_selects_pion_muon_polarization_test
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds proposalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .decayProposal
    proposalRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem stopped_muon_apparatus_route_is_semantically_realized
    (context : SemanticContext T)
    (inputs : ApparatusRouteInputs context.framework)
    (calculation : context.framework.DelayedDetectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stoppedMuonApparatus := by
  have setup : context.framework.StoppedMuonApparatusSetup :=
    inputs
  have setupClaim := atomClaim context .apparatusSetup
    .stoppedMuonApparatusSetup (by rfl) setup
  have calculationClaim := atomClaim context .delayedCalculation
    .delayedDetectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom apparatusRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApparatusSetup, .supplyDelayedCalculation,
        .deriveApparatusResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApparatusSetup
        .apparatusSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDelayedCalculation
        .delayedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveApparatusResult
        [.apparatusSetup, .delayedCalculation] .apparatusResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.apparatusSetup, .delayedCalculation]
          premises .apparatusSetup .stoppedMuonApparatusSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.apparatusSetup, .delayedCalculation]
          premises .delayedCalculation .delayedDetectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .apparatusResult
        .stoppedMuonApparatusResult (by rfl)
          (context.framework
            |>.stopped_muon_coincidence_and_delayed_gate_establish_selected_record
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds apparatusRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .stoppedMuonApparatus
    apparatusRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem precession_scan_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (inputs : PrecessionRouteInputs context.framework)
    (calculation : context.framework.PrecessionScanCalculation)
    (interpretation : context.framework.PolarizationInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .precessionScan := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have setup : context.framework.PrecessionScanSetup :=
    inputs
  have setupClaim := atomClaim context .precessionSetup
    .precessionScanSetup (by rfl) setup
  have calculationClaim := atomClaim context .precessionCalculation
    .precessionScanCalculation (by rfl) calculation
  have interpretationClaim := atomClaim context .polarizationInterpretation
    .polarizationInterpretationCalculation (by rfl) interpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds precessionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom precessionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePrecessionSetup, .supplyPrecessionCalculation,
        .supplyPolarizationInterpretation, .derivePrecessionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePrecessionSetup
        .precessionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPrecessionCalculation
        .precessionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyPolarizationInterpretation
        .polarizationInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .derivePrecessionResult
        [.apparatusResult, .precessionSetup, .precessionCalculation,
          .polarizationInterpretation] .precessionResult
          (by decide)
      intro premises
      have apparatusFromPremises :=
        atomOfPremise context
          [.apparatusResult, .precessionSetup, .precessionCalculation,
            .polarizationInterpretation]
          premises .apparatusResult .stoppedMuonApparatusResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.apparatusResult, .precessionSetup, .precessionCalculation,
            .polarizationInterpretation]
          premises .precessionSetup .precessionScanSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.apparatusResult, .precessionSetup, .precessionCalculation,
            .polarizationInterpretation]
          premises .precessionCalculation .precessionScanCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.apparatusResult, .precessionSetup, .precessionCalculation,
            .polarizationInterpretation]
          premises .polarizationInterpretation
            .polarizationInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .precessionResult .precessionScanResult
        (by rfl)
          (context.framework
            |>.polarization_preservation_and_precession_scan_establish_strong_muon_polarization
              apparatusFromPremises setupFromPremises
                calculationFromPremises interpretationFromPremises)
  exact certifyRoute context .precessionScan
    precessionRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem stopped_pion_control_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (inputs : ControlRouteInputs context.framework)
    (calculation : context.framework.StoppedPionControlCalculation)
    (interpretation : context.framework.StoppedPionControlInterpretation)
    (scope : context.framework.StoppedPionControlScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stoppedPionControl := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have setup : context.framework.StoppedPionControlSetup :=
    inputs
  have setupClaim := atomClaim context .controlSetup
    .stoppedPionControlSetup (by rfl) setup
  have calculationClaim := atomClaim context .controlCalculation
    .stoppedPionControlCalculation (by rfl) calculation
  have interpretationClaim := atomClaim context .controlInterpretation
    .stoppedPionControlInterpretation (by rfl) interpretation
  have scopeClaim := atomClaim context .controlScope
    .stoppedPionControlScope (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds controlRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom controlRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateControlSetup, .supplyControlCalculation,
        .supplyControlInterpretation, .retainControlScope,
        .deriveControlResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateControlSetup
        .controlSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyControlCalculation
        .controlCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyControlInterpretation
        .controlInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context .retainControlScope
        .controlScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveControlResult
        [.apparatusResult, .controlSetup, .controlCalculation,
          .controlInterpretation,
          .controlScope] .controlResult (by decide)
      intro premises
      have apparatusFromPremises :=
        atomOfPremise context
          [.apparatusResult, .controlSetup, .controlCalculation,
            .controlInterpretation, .controlScope]
          premises .apparatusResult .stoppedMuonApparatusResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.apparatusResult, .controlSetup, .controlCalculation,
            .controlInterpretation, .controlScope]
          premises .controlSetup .stoppedPionControlSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.apparatusResult, .controlSetup, .controlCalculation,
            .controlInterpretation, .controlScope]
          premises .controlCalculation .stoppedPionControlCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.apparatusResult, .controlSetup, .controlCalculation,
            .controlInterpretation, .controlScope]
          premises .controlInterpretation .stoppedPionControlInterpretation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.apparatusResult, .controlSetup, .controlCalculation,
            .controlInterpretation, .controlScope]
          premises .controlScope .stoppedPionControlScope
            (by simp) (by rfl)
      exact atomClaim context .controlResult .stoppedPionControlResult
        (by rfl)
          (context.framework
            |>.stopped_pion_null_scan_excludes_only_the_selected_field_alternative
              apparatusFromPremises setupFromPremises
                calculationFromPremises interpretationFromPremises
                  scopeFromPremises)
  exact certifyRoute context .stoppedPionControl
    controlRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem performed_precession_influence_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stoppedMuonApparatus)
    (precessionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .precessionScan)
    (controlCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stoppedPionControl) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .performedPrecessionInfluence := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds causalInfluenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.precessionScan, .stoppedPionControl, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact precessionCertificate
    · exact controlCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        causalInfluenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.derivePerformedCausalInfluence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .derivePerformedCausalInfluence
      [.apparatusResult, .precessionResult, .controlResult]
        .causalInfluenceResult (by decide)
    intro premises
    have apparatusFromPremises :=
      atomOfPremise context
        [.apparatusResult, .precessionResult, .controlResult]
        premises .apparatusResult .stoppedMuonApparatusResult
          (by simp) (by rfl)
    have precessionFromPremises :=
      atomOfPremise context
        [.apparatusResult, .precessionResult, .controlResult]
        premises .precessionResult .precessionScanResult
          (by simp) (by rfl)
    have controlFromPremises :=
      atomOfPremise context
        [.apparatusResult, .precessionResult, .controlResult]
        premises .controlResult .stoppedPionControlResult
          (by simp) (by rfl)
    exact atomClaim context .causalInfluenceResult
      .performedPrecessionInfluenceResult (by rfl)
        (context.framework
          |>.precession_scan_and_stopped_pion_control_realize_performed_influence
            apparatusFromPremises precessionFromPremises
              controlFromPremises)
  exact certifyRoute context .performedPrecessionInfluence
    causalInfluenceRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem parity_violation_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (controlInputs : ControlRouteInputs context.framework)
    (controlCalculation : context.framework.StoppedPionControlCalculation)
    (controlInterpretation :
      context.framework.StoppedPionControlInterpretation)
    (controlScope : context.framework.StoppedPionControlScope)
    (inputs : ParityRouteInputs context.framework)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (interpretation :
      context.framework.ParityViolationInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityViolation := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have controlCertificate :=
    stopped_pion_control_route_is_semantically_realized
      context apparatusInputs delayedCalculation controlInputs
        controlCalculation
          controlInterpretation controlScope
  have setup : context.framework.ParityInferenceSetup :=
    inputs
  have setupClaim := atomClaim context .paritySetup
    .parityInferenceSetup (by rfl) setup
  have predictionClaim := atomClaim context .parityPrediction
    .parityConservationPredictionCalculation (by rfl) prediction
  have interpretationClaim := atomClaim context .parityInterpretation
    .parityViolationInterpretationCalculation (by rfl) interpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.precessionScan, .stoppedPionControl, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact precessionCertificate
    · exact controlCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom parityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParitySetup, .supplyParityPrediction,
        .supplyParityInterpretation, .deriveParityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParitySetup
        .paritySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyParityPrediction
        .parityPrediction (by decide) predictionClaim
    · exact certifyPremiseFreeStep context .supplyParityInterpretation
        .parityInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveParityResult
        [.precessionResult, .controlResult, .paritySetup,
          .parityPrediction, .parityInterpretation]
          .parityResult (by decide)
      intro premises
      have precessionFromPremises :=
        atomOfPremise context
          [.precessionResult, .controlResult, .paritySetup,
            .parityPrediction, .parityInterpretation]
          premises .precessionResult .precessionScanResult
            (by simp) (by rfl)
      have controlFromPremises :=
        atomOfPremise context
          [.precessionResult, .controlResult, .paritySetup,
            .parityPrediction, .parityInterpretation]
          premises .controlResult .stoppedPionControlResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.precessionResult, .controlResult, .paritySetup,
            .parityPrediction, .parityInterpretation]
          premises .paritySetup .parityInferenceSetup (by simp) (by rfl)
      have predictionFromPremises :=
        atomOfPremise context
          [.precessionResult, .controlResult, .paritySetup,
            .parityPrediction, .parityInterpretation]
          premises .parityPrediction .parityConservationPredictionCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.precessionResult, .controlResult, .paritySetup,
            .parityPrediction, .parityInterpretation]
          premises .parityInterpretation
            .parityViolationInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .parityResult .parityViolationResult
        (by rfl)
          (context.framework
            |>.controlled_precession_asymmetry_refutes_parity_invariance
              precessionFromPremises controlFromPremises
                setupFromPremises predictionFromPremises
                  interpretationFromPremises)
  exact certifyRoute context .parityViolation
    parityRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem charge_conjugation_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (controlInputs : ControlRouteInputs context.framework)
    (controlCalculation : context.framework.StoppedPionControlCalculation)
    (controlInterpretation :
      context.framework.StoppedPionControlInterpretation)
    (controlScope : context.framework.StoppedPionControlScope)
    (parityInputs : ParityRouteInputs context.framework)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (imported : context.framework.ImportedChargeConjugationTheorem)
    (scope : context.framework.DiscreteSymmetryScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeConjugation := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have controlCertificate :=
    stopped_pion_control_route_is_semantically_realized
      context apparatusInputs delayedCalculation controlInputs
        controlCalculation
          controlInterpretation controlScope
  have parityCertificate :=
    parity_violation_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation controlInputs controlCalculation
            controlInterpretation controlScope parityInputs prediction
              parityInterpretation
  have importedClaim := atomClaim context .importedChargeTheorem
    .importedChargeConjugationTheorem (by rfl) imported
  have scopeClaim := atomClaim context .discreteScope
    .discreteSymmetryScopeAssessment (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chargeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parityViolation, .precessionScan, .stoppedPionControl,
        .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact parityCertificate
    · exact precessionCertificate
    · exact controlCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom chargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateImportedChargeTheorem, .retainDiscreteScope,
        .deriveChargeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateImportedChargeTheorem
        .importedChargeTheorem (by decide) importedClaim
    · exact certifyPremiseFreeStep context .retainDiscreteScope
        .discreteScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveChargeResult
        [.parityResult, .importedChargeTheorem, .discreteScope]
          .chargeResult (by decide)
      intro premises
      have parityFromPremises :=
        atomOfPremise context
          [.parityResult, .importedChargeTheorem, .discreteScope]
          premises .parityResult .parityViolationResult (by simp) (by rfl)
      have importedFromPremises :=
        atomOfPremise context
          [.parityResult, .importedChargeTheorem, .discreteScope]
          premises .importedChargeTheorem
            .importedChargeConjugationTheorem (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.parityResult, .importedChargeTheorem, .discreteScope]
          premises .discreteScope .discreteSymmetryScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .chargeResult .chargeConjugationResult
        (by rfl)
          (context.framework
            |>.lee_oehme_yang_theorem_adds_charge_conjugation_violation
              parityFromPremises importedFromPremises scopeFromPremises)
  exact certifyRoute context .chargeConjugation
    chargeRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem angular_fit_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (inputs : FitRouteInputs context.framework)
    (calculation : context.framework.AngularFitCalculation)
    (scope : context.framework.AngularFitScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularFit := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have setup : context.framework.AngularFitSetup :=
    inputs
  have setupClaim := atomClaim context .fitSetup
    .angularFitSetup (by rfl) setup
  have calculationClaim := atomClaim context .fitCalculation
    .angularFitCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .fitScope
    .angularFitScopeAssessment (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.precessionScan, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact precessionCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom fitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFitSetup, .supplyFitCalculation, .retainFitScope,
        .deriveFitResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFitSetup
        .fitSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFitCalculation
        .fitCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainFitScope
        .fitScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveFitResult
        [.precessionResult, .fitSetup, .fitCalculation, .fitScope]
          .fitResult (by decide)
      intro premises
      have precessionFromPremises :=
        atomOfPremise context
          [.precessionResult, .fitSetup, .fitCalculation, .fitScope]
          premises .precessionResult .precessionScanResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.precessionResult, .fitSetup, .fitCalculation, .fitScope]
          premises .fitSetup .angularFitSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.precessionResult, .fitSetup, .fitCalculation, .fitScope]
          premises .fitCalculation .angularFitCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.precessionResult, .fitSetup, .fitCalculation, .fitScope]
          premises .fitScope .angularFitScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .fitResult .angularFitResult (by rfl)
        (context.framework
          |>.fitted_curve_yields_only_a_polarization_scoped_asymmetry_coefficient
            precessionFromPremises setupFromPremises
              calculationFromPremises scopeFromPremises)
  exact certifyRoute context .angularFit
    fitRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem magnetic_moment_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (inputs : MomentRouteInputs context.framework)
    (fieldCalculation : context.framework.FieldIntervalMomentCalculation)
    (transitCalculation : context.framework.TransitMomentCalculation)
    (scope : context.framework.MomentPrecisionScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticMoment := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have setup : context.framework.MagneticMomentSetup :=
    inputs
  have setupClaim := atomClaim context .momentSetup
    .magneticMomentSetup (by rfl) setup
  have fieldClaim := atomClaim context .fieldMomentCalculation
    .fieldIntervalMomentCalculation (by rfl) fieldCalculation
  have transitClaim := atomClaim context .transitMomentCalculation
    .transitMomentCalculation (by rfl) transitCalculation
  have scopeClaim := atomClaim context .momentScope
    .momentPrecisionScope (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.precessionScan, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact precessionCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom momentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMomentSetup, .supplyFieldMomentCalculation,
        .supplyTransitMomentCalculation, .retainMomentScope,
        .deriveMomentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMomentSetup
        .momentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFieldMomentCalculation
        .fieldMomentCalculation (by decide) fieldClaim
    · exact certifyPremiseFreeStep context .supplyTransitMomentCalculation
        .transitMomentCalculation (by decide) transitClaim
    · exact certifyPremiseFreeStep context .retainMomentScope
        .momentScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveMomentResult
        [.precessionResult, .momentSetup, .fieldMomentCalculation,
          .transitMomentCalculation, .momentScope] .momentResult
          (by decide)
      intro premises
      have precessionFromPremises :=
        atomOfPremise context
          [.precessionResult, .momentSetup, .fieldMomentCalculation,
            .transitMomentCalculation, .momentScope]
          premises .precessionResult .precessionScanResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.precessionResult, .momentSetup, .fieldMomentCalculation,
            .transitMomentCalculation, .momentScope]
          premises .momentSetup .magneticMomentSetup (by simp) (by rfl)
      have fieldFromPremises :=
        atomOfPremise context
          [.precessionResult, .momentSetup, .fieldMomentCalculation,
            .transitMomentCalculation, .momentScope]
          premises .fieldMomentCalculation .fieldIntervalMomentCalculation
            (by simp) (by rfl)
      have transitFromPremises :=
        atomOfPremise context
          [.precessionResult, .momentSetup, .fieldMomentCalculation,
            .transitMomentCalculation, .momentScope]
          premises .transitMomentCalculation .transitMomentCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.precessionResult, .momentSetup, .fieldMomentCalculation,
            .transitMomentCalculation, .momentScope]
          premises .momentScope .momentPrecisionScope (by simp) (by rfl)
      exact atomClaim context .momentResult .magneticMomentResult
        (by rfl)
          (context.framework
            |>.field_interval_and_transit_precession_give_two_finite_accuracy_moment_routes
              precessionFromPremises setupFromPremises fieldFromPremises
                transitFromPremises scopeFromPremises)
  exact certifyRoute context .magneticMoment
    momentRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem detector_rotation_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (momentInputs : MomentRouteInputs context.framework)
    (fieldCalculation : context.framework.FieldIntervalMomentCalculation)
    (transitCalculation : context.framework.TransitMomentCalculation)
    (momentScope : context.framework.MomentPrecisionScope)
    (inputs : RotationRouteInputs context.framework)
    (calculation : context.framework.RotationCheckCalculation)
    (assessment : context.framework.SpinAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .detectorRotation := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have momentCertificate :=
    magnetic_moment_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation momentInputs fieldCalculation
            transitCalculation momentScope
  have setup : context.framework.RotationCheckSetup :=
    inputs
  have setupClaim := atomClaim context .rotationSetup
    .rotationCheckSetup (by rfl) setup
  have calculationClaim := atomClaim context .rotationCalculation
    .rotationCheckCalculation (by rfl) calculation
  have assessmentClaim := atomClaim context .spinAssessment
    .spinAssessment (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rotationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.magneticMoment, .precessionScan, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact momentCertificate
    · exact precessionCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom rotationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRotationSetup, .supplyRotationCalculation, .assessSpin,
        .deriveRotationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRotationSetup
        .rotationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRotationCalculation
        .rotationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .assessSpin
        .spinAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveRotationResult
        [.momentResult, .rotationSetup, .rotationCalculation,
          .spinAssessment]
          .rotationResult (by decide)
      intro premises
      have momentFromPremises :=
        atomOfPremise context
          [.momentResult, .rotationSetup, .rotationCalculation,
            .spinAssessment]
          premises .momentResult .magneticMomentResult (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.momentResult, .rotationSetup, .rotationCalculation,
            .spinAssessment]
          premises .rotationSetup .rotationCheckSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.momentResult, .rotationSetup, .rotationCalculation,
            .spinAssessment]
          premises .rotationCalculation .rotationCheckCalculation
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.momentResult, .rotationSetup, .rotationCalculation,
            .spinAssessment]
          premises .spinAssessment .spinAssessment (by simp) (by rfl)
      exact atomClaim context .rotationResult .rotationAndSpinResult
        (by rfl)
          (context.framework
            |>.rotated_counter_checks_periodicity_and_sign_without_proving_spin
              momentFromPremises setupFromPremises
                calculationFromPremises assessmentFromPremises)
  exact certifyRoute context .detectorRotation
    rotationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem neutrino_model_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (fitInputs : FitRouteInputs context.framework)
    (fitCalculation : context.framework.AngularFitCalculation)
    (fitScope : context.framework.AngularFitScopeAssessment)
    (inputs : ModelRouteInputs context.framework)
    (calculation : context.framework.ModelComparisonCalculation)
    (assessment : context.framework.ProofNoteModelAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutrinoModelComparison := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have fitCertificate :=
    angular_fit_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation fitInputs fitCalculation fitScope
  have setup : context.framework.ModelComparisonSetup :=
    inputs
  have setupClaim := atomClaim context .modelSetup
    .modelComparisonSetup (by rfl) setup
  have calculationClaim := atomClaim context .modelCalculation
    .modelComparisonCalculation (by rfl) calculation
  have assessmentClaim := atomClaim context .proofNoteAssessment
    .proofNoteModelAssessment (by rfl) assessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modelRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.angularFit, .precessionScan, .stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fitCertificate
    · exact precessionCertificate
    · exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom modelRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelSetup, .supplyModelCalculation, .assessProofNote,
        .deriveModelResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateModelSetup
        .modelSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyModelCalculation
        .modelCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .assessProofNote
        .proofNoteAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveModelResult
        [.fitResult, .modelSetup, .modelCalculation,
          .proofNoteAssessment]
          .modelResult (by decide)
      intro premises
      have fitFromPremises :=
        atomOfPremise context
          [.fitResult, .modelSetup, .modelCalculation,
            .proofNoteAssessment]
          premises .fitResult .angularFitResult (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.fitResult, .modelSetup, .modelCalculation,
            .proofNoteAssessment]
          premises .modelSetup .modelComparisonSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fitResult, .modelSetup, .modelCalculation,
            .proofNoteAssessment]
          premises .modelCalculation .modelComparisonCalculation
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.fitResult, .modelSetup, .modelCalculation,
            .proofNoteAssessment]
          premises .proofNoteAssessment .proofNoteModelAssessment
            (by simp) (by rfl)
      exact atomClaim context .modelResult .modelComparisonResult
        (by rfl)
          (context.framework
            |>.high_energy_ratios_give_approximate_not_unique_model_support
              fitFromPremises setupFromPremises
                calculationFromPremises assessmentFromPremises)
  exact certifyRoute context .neutrinoModelComparison
    modelRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem negative_muon_and_materials_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (inputs : ExtensionRouteInputs context.framework)
    (calculation : context.framework.ExtensionCalculation)
    (scope : context.framework.ExtensionScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .negativeMuonAndMaterials := by
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have setup : context.framework.ExtensionSetup :=
    inputs
  have setupClaim := atomClaim context .extensionSetup
    .extensionSetup (by rfl) setup
  have calculationClaim := atomClaim context .extensionCalculation
    .extensionCalculation (by rfl) calculation
  have scopeClaim := atomClaim context .extensionScope
    .extensionScopeAssessment (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds extensionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.stoppedMuonApparatus]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact apparatusCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom extensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExtensionSetup, .supplyExtensionCalculation,
        .retainExtensionScope, .deriveExtensionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExtensionSetup
        .extensionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyExtensionCalculation
        .extensionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainExtensionScope
        .extensionScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveExtensionResult
        [.apparatusResult, .extensionSetup, .extensionCalculation,
          .extensionScope]
          .extensionResult (by decide)
      intro premises
      have apparatusFromPremises :=
        atomOfPremise context
          [.apparatusResult, .extensionSetup, .extensionCalculation,
            .extensionScope]
          premises .apparatusResult .stoppedMuonApparatusResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.apparatusResult, .extensionSetup, .extensionCalculation,
            .extensionScope]
          premises .extensionSetup .extensionSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.apparatusResult, .extensionSetup, .extensionCalculation,
            .extensionScope]
          premises .extensionCalculation .extensionCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.apparatusResult, .extensionSetup, .extensionCalculation,
            .extensionScope]
          premises .extensionScope .extensionScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .extensionResult .extensionResult (by rfl)
        (context.framework
          |>.negative_muons_and_materials_retain_target_dependent_scope
            apparatusFromPremises setupFromPremises
              calculationFromPremises scopeFromPremises)
  exact certifyRoute context .negativeMuonAndMaterials
    extensionRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (proposalSetup : context.framework.DecayProposalSetup)
    (proposalCalculation : context.framework.DecayProposalCalculation)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (controlInputs : ControlRouteInputs context.framework)
    (controlCalculation : context.framework.StoppedPionControlCalculation)
    (controlInterpretation :
      context.framework.StoppedPionControlInterpretation)
    (controlScope : context.framework.StoppedPionControlScope)
    (parityInputs : ParityRouteInputs context.framework)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (imported : context.framework.ImportedChargeConjugationTheorem)
    (discreteScope : context.framework.DiscreteSymmetryScopeAssessment)
    (fitInputs : FitRouteInputs context.framework)
    (fitCalculation : context.framework.AngularFitCalculation)
    (fitScope : context.framework.AngularFitScopeAssessment)
    (momentInputs : MomentRouteInputs context.framework)
    (fieldCalculation : context.framework.FieldIntervalMomentCalculation)
    (transitCalculation : context.framework.TransitMomentCalculation)
    (momentScope : context.framework.MomentPrecisionScope)
    (rotationInputs : RotationRouteInputs context.framework)
    (rotationCalculation : context.framework.RotationCheckCalculation)
    (spinAssessment : context.framework.SpinAssessment)
    (modelInputs : ModelRouteInputs context.framework)
    (modelCalculation : context.framework.ModelComparisonCalculation)
    (proofNoteAssessment : context.framework.ProofNoteModelAssessment)
    (extensionInputs : ExtensionRouteInputs context.framework)
    (extensionCalculation : context.framework.ExtensionCalculation)
    (extensionScope : context.framework.ExtensionScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have proposalCertificate :=
    decay_proposal_route_is_semantically_realized
      context proposalSetup proposalCalculation
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have controlCertificate :=
    stopped_pion_control_route_is_semantically_realized
      context apparatusInputs delayedCalculation controlInputs
        controlCalculation
          controlInterpretation controlScope
  have causalInfluenceCertificate :=
    performed_precession_influence_route_is_semantically_realized
      context apparatusCertificate precessionCertificate controlCertificate
  have parityCertificate :=
    parity_violation_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation controlInputs controlCalculation
            controlInterpretation controlScope parityInputs prediction
              parityInterpretation
  have chargeCertificate :=
    charge_conjugation_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation controlInputs controlCalculation
            controlInterpretation controlScope parityInputs prediction
              parityInterpretation imported discreteScope
  have fitCertificate :=
    angular_fit_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation fitInputs fitCalculation fitScope
  have momentCertificate :=
    magnetic_moment_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation momentInputs fieldCalculation
            transitCalculation momentScope
  have rotationCertificate :=
    detector_rotation_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation momentInputs fieldCalculation
            transitCalculation momentScope rotationInputs
              rotationCalculation spinAssessment
  have modelCertificate :=
    neutrino_model_comparison_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation fitInputs fitCalculation fitScope
            modelInputs modelCalculation proofNoteAssessment
  have extensionCertificate :=
    negative_muon_and_materials_route_is_semantically_realized
      context apparatusInputs delayedCalculation extensionInputs
        extensionCalculation extensionScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.decayProposal, .stoppedMuonApparatus, .precessionScan,
        .stoppedPionControl, .performedPrecessionInfluence, .parityViolation,
        .chargeConjugation, .angularFit, .magneticMoment, .detectorRotation,
        .neutrinoModelComparison, .negativeMuonAndMaterials]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
    · exact proposalCertificate
    · exact apparatusCertificate
    · exact precessionCertificate
    · exact controlCertificate
    · exact causalInfluenceCertificate
    · exact parityCertificate
    · exact chargeCertificate
    · exact fitCertificate
    · exact momentCertificate
    · exact rotationCertificate
    · exact modelCertificate
    · exact extensionCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.proposalResult, .apparatusResult, .precessionResult, .controlResult,
        .causalInfluenceResult, .parityResult, .chargeResult, .fitResult,
        .momentResult, .rotationResult, .modelResult, .extensionResult]
        .completeResult (by decide)
    intro premises
    have proposalFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .proposalResult .decayProposalResult (by simp) (by rfl)
    have apparatusFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .apparatusResult .stoppedMuonApparatusResult
          (by simp) (by rfl)
    have precessionFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .precessionResult .precessionScanResult
          (by simp) (by rfl)
    have controlFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .controlResult .stoppedPionControlResult
          (by simp) (by rfl)
    have causalInfluenceFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .causalInfluenceResult .performedPrecessionInfluenceResult
          (by simp) (by rfl)
    have parityFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .parityResult .parityViolationResult (by simp) (by rfl)
    have chargeFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .chargeResult .chargeConjugationResult
          (by simp) (by rfl)
    have fitFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .fitResult .angularFitResult (by simp) (by rfl)
    have momentFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .momentResult .magneticMomentResult (by simp) (by rfl)
    have rotationFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .rotationResult .rotationAndSpinResult (by simp) (by rfl)
    have modelFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .modelResult .modelComparisonResult (by simp) (by rfl)
    have extensionFromPremises :=
      atomOfPremise context
        [.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult]
        premises .extensionResult .extensionResult (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
        (context.framework
          |>.independent_routes_establish_complete_qualified_assessment
            proposalFromPremises apparatusFromPremises
              precessionFromPremises controlFromPremises
                causalInfluenceFromPremises parityFromPremises
                  chargeFromPremises fitFromPremises momentFromPremises
                    rotationFromPremises modelFromPremises
                      extensionFromPremises)
  exact certifyRoute context .completeAssessment
    completeRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (proposalSetup : context.framework.DecayProposalSetup)
    (proposalCalculation : context.framework.DecayProposalCalculation)
    (apparatusInputs : ApparatusRouteInputs context.framework)
    (delayedCalculation : context.framework.DelayedDetectionCalculation)
    (precessionInputs : PrecessionRouteInputs context.framework)
    (precessionCalculation : context.framework.PrecessionScanCalculation)
    (polarizationInterpretation :
      context.framework.PolarizationInterpretationCalculation)
    (controlInputs : ControlRouteInputs context.framework)
    (controlCalculation : context.framework.StoppedPionControlCalculation)
    (controlInterpretation :
      context.framework.StoppedPionControlInterpretation)
    (controlScope : context.framework.StoppedPionControlScope)
    (parityInputs : ParityRouteInputs context.framework)
    (prediction :
      context.framework.ParityConservationPredictionCalculation)
    (parityInterpretation :
      context.framework.ParityViolationInterpretationCalculation)
    (imported : context.framework.ImportedChargeConjugationTheorem)
    (discreteScope : context.framework.DiscreteSymmetryScopeAssessment)
    (fitInputs : FitRouteInputs context.framework)
    (fitCalculation : context.framework.AngularFitCalculation)
    (fitScope : context.framework.AngularFitScopeAssessment)
    (momentInputs : MomentRouteInputs context.framework)
    (fieldCalculation : context.framework.FieldIntervalMomentCalculation)
    (transitCalculation : context.framework.TransitMomentCalculation)
    (momentScope : context.framework.MomentPrecisionScope)
    (rotationInputs : RotationRouteInputs context.framework)
    (rotationCalculation : context.framework.RotationCheckCalculation)
    (spinAssessment : context.framework.SpinAssessment)
    (modelInputs : ModelRouteInputs context.framework)
    (modelCalculation : context.framework.ModelComparisonCalculation)
    (proofNoteAssessment : context.framework.ProofNoteModelAssessment)
    (extensionInputs : ExtensionRouteInputs context.framework)
    (extensionCalculation : context.framework.ExtensionCalculation)
    (extensionScope : context.framework.ExtensionScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have proposalCertificate :=
    decay_proposal_route_is_semantically_realized
      context proposalSetup proposalCalculation
  have apparatusCertificate :=
    stopped_muon_apparatus_route_is_semantically_realized
      context apparatusInputs delayedCalculation
  have precessionCertificate :=
    precession_scan_route_is_semantically_realized
      context apparatusInputs delayedCalculation precessionInputs
        precessionCalculation
          polarizationInterpretation
  have controlCertificate :=
    stopped_pion_control_route_is_semantically_realized
      context apparatusInputs delayedCalculation controlInputs
        controlCalculation
          controlInterpretation controlScope
  intro routeId routeMem
  cases routeId with
  | decayProposal =>
      exact proposalCertificate
  | stoppedMuonApparatus =>
      exact apparatusCertificate
  | precessionScan =>
      exact precessionCertificate
  | stoppedPionControl =>
      exact controlCertificate
  | performedPrecessionInfluence =>
      exact performed_precession_influence_route_is_semantically_realized
        context apparatusCertificate precessionCertificate controlCertificate
  | parityViolation =>
      exact parity_violation_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation controlInputs controlCalculation
              controlInterpretation controlScope parityInputs prediction
                parityInterpretation
  | chargeConjugation =>
      exact charge_conjugation_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation controlInputs controlCalculation
              controlInterpretation controlScope parityInputs prediction
                parityInterpretation imported discreteScope
  | angularFit =>
      exact angular_fit_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation fitInputs fitCalculation fitScope
  | magneticMoment =>
      exact magnetic_moment_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation momentInputs fieldCalculation
              transitCalculation momentScope
  | detectorRotation =>
      exact detector_rotation_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation momentInputs fieldCalculation
              transitCalculation momentScope rotationInputs
                rotationCalculation spinAssessment
  | neutrinoModelComparison =>
      exact neutrino_model_comparison_route_is_semantically_realized
        context apparatusInputs delayedCalculation precessionInputs
          precessionCalculation
            polarizationInterpretation fitInputs fitCalculation fitScope
              modelInputs modelCalculation proofNoteAssessment
  | negativeMuonAndMaterials =>
      exact negative_muon_and_materials_route_is_semantically_realized
        context apparatusInputs delayedCalculation extensionInputs
          extensionCalculation
            extensionScope
  | completeAssessment =>
      exact complete_assessment_route_is_semantically_realized
        context proposalSetup proposalCalculation apparatusInputs
          delayedCalculation precessionInputs precessionCalculation
            polarizationInterpretation controlInputs controlCalculation
              controlInterpretation controlScope parityInputs prediction
                parityInterpretation imported discreteScope fitInputs
                  fitCalculation fitScope momentInputs fieldCalculation
                    transitCalculation momentScope rotationInputs
                      rotationCalculation spinAssessment modelInputs
                        modelCalculation proofNoteAssessment extensionInputs
                          extensionCalculation extensionScope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.GarwinLedermanWeinrich1957
