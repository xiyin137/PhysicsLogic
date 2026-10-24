import PhysicsLogic.Papers.Einstein1911
import PhysicsLogic.Papers.Einstein1911.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Einstein 1911

Every source-map atom has paper-local proposition-valued semantics. Dependent
routes consume certified outputs from earlier routes instead of accepting
duplicated conclusions as fresh assumptions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1911

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LightGravityTypes) where
  framework : LightGravityFramework T
  mass : T.Mass
  potentialDifference : T.PotentialDifference

namespace SemanticContext

variable {T : LightGravityTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .equivalenceSetup =>
      context.framework.EquivalenceSetup
  | .mechanicalEquivalenceCalculation =>
      context.framework.MechanicalEquivalenceCalculation
  | .fullProcessEquivalenceHypothesis =>
      context.framework.FullProcessEquivalenceHypothesis
  | .equivalenceScopeLimitation =>
      ¬context.framework.arbitraryGravitationalFieldEliminableByOneFrame
        context.framework.firstOrderRegime
  | .scopedEquivalence =>
      context.framework.physicallyEquivalentForAllProcesses
          context.framework.gravitationalFrame
            context.framework.acceleratedFrame
              context.framework.firstOrderRegime ∧
        ¬context.framework.arbitraryGravitationalFieldEliminableByOneFrame
          context.framework.firstOrderRegime
  | .energyTransferSetup =>
      context.framework.EnergyTransferSetup
        context.mass context.potentialDifference
  | .energyWeightCalculation =>
      context.framework.EnergyWeightCalculation
        context.mass context.potentialDifference
  | .energyHasEqualGravitationalMass =>
      context.framework.radiationEnergyChangesAcrossPotential
          context.framework.selectedEnergy context.framework.lowerLocation
            context.framework.upperLocation
              context.framework.firstOrderRegime ∧
        context.framework.cyclicEnergyBalanceSatisfied
          context.framework.selectedEnergy context.framework.lowerLocation
            context.framework.upperLocation
              context.framework.firstOrderRegime ∧
        context.framework.gravitationalMassOfEnergy
          context.framework.selectedEnergy context.mass ∧
        context.framework.inertialAndGravitationalMassEqualForEnergy
          context.framework.selectedEnergy
  | .frequencyComparisonSetup =>
      context.framework.FrequencyComparisonSetup
  | .frequencyShiftCalculation =>
      context.framework.FrequencyShiftCalculation
  | .frequencyFormulaPackage =>
      context.framework.FrequencyFormulaPackageAt
  | .fractionalGravitationalRedshiftIdentity =>
      let readout := context.framework.firstOrderOpticalFormulaReadout
      (readout.emittedFrequencyValue - readout.receivedFrequencyValue) /
          readout.emittedFrequencyValue =
        -(readout.potentialDifferenceValue /
          readout.referenceLightSpeedValue ^ 2)
  | .frequencyClockAndSpectrumResult =>
      context.framework.frequencyShiftRelativeToLocalClocks
          context.framework.selectedSignal context.framework.lowerLocation
            context.framework.upperLocation
              context.framework.firstOrderRegime ∧
        context.framework.localClockRatesDiffer
          context.framework.lowerLocation context.framework.upperLocation
            context.framework.firstOrderRegime ∧
        context.framework.spectralShiftPredicted
          context.framework.solarRedshift context.framework.selectedSignal
            context.framework.lowerLocation context.framework.upperLocation
              context.framework.firstOrderRegime
  | .spectralTestConfounded =>
      context.framework.SolarSpectralEvidenceStatus
  | .coordinateLightSpeedCalculation =>
      context.framework.CoordinateLightSpeedCalculation
  | .coordinateLightSpeedFormulaPackage =>
      context.framework.CoordinateLightSpeedFormulaPackageAt
  | .coordinateLightSpeedVaries =>
      context.framework.coordinateLightSpeedDependsOnPotential
          context.framework.firstOrderRegime ∧
        ¬context.framework.constantCoordinateLightSpeedGlobally
          context.framework.firstOrderRegime
  | .lightDeflectionSetup =>
      context.framework.transverseLightRayInField
          context.framework.selectedRay context.framework.firstOrderRegime ∧
        context.framework.huygensConstructionApplied
          context.framework.selectedRay context.framework.firstOrderRegime
  | .lightDeflectionCalculation =>
      context.framework.LightDeflectionCalculation
  | .lightDeflectionFormulaPackage =>
      context.framework.DeflectionFormulaPackageAt
  | .solarDeflectionPrediction =>
      context.framework.rayCurvesTowardLowerPotential
          context.framework.selectedRay context.framework.firstOrderRegime ∧
        context.framework.deflectionPredictedAt
          context.framework.solarDeflection context.framework.selectedRay
            solarDeflection1911 context.framework.firstOrderRegime ∧
        context.framework.eclipseObservationCanTest
          context.framework.solarDeflection context.framework.firstOrderRegime
  | .firstOrderTheoryScope =>
      context.framework.validity.validAt
          context.framework.firstOrderDescription
            context.framework.firstOrderRegime ∧
        ¬context.framework.fullTheoryEstablished
          context.framework.firstOrderRegime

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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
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

theorem equivalence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EquivalenceSetup)
    (mechanics :
      context.framework.MechanicalEquivalenceCalculation)
    (extension :
      context.framework.FullProcessEquivalenceHypothesis)
    (limitation :
      ¬context.framework.arbitraryGravitationalFieldEliminableByOneFrame
        context.framework.firstOrderRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equivalence := by
  have setupClaim :=
    atomClaim context .equivalenceSetup .equivalenceSetup
      (by rfl) setup
  have mechanicsClaim :=
    atomClaim context .mechanicalCalculation
      .mechanicalEquivalenceCalculation (by rfl) mechanics
  have extensionClaim :=
    atomClaim context .processHypothesis
      .fullProcessEquivalenceHypothesis (by rfl) extension
  have limitationClaim :=
    atomClaim context .equivalenceLimitation
      .equivalenceScopeLimitation (by rfl) limitation
  have stepsSound :
      argument.StepsSound context.interpretAtom equivalenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquivalenceSetup, .supplyMechanicalCalculation,
        .stateProcessHypothesis, .retainEquivalenceLimitation,
        .deriveScopedEquivalence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEquivalenceSetup
        .equivalenceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMechanicalCalculation
        .mechanicalCalculation (by decide) mechanicsClaim
    · exact certifyPremiseFreeStep context .stateProcessHypothesis
        .processHypothesis (by decide) extensionClaim
    · exact certifyPremiseFreeStep context .retainEquivalenceLimitation
        .equivalenceLimitation (by decide) limitationClaim
    · apply certifyPremiseAwareStep context .deriveScopedEquivalence
        [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
          .equivalenceLimitation] .equivalenceResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
          .equivalenceLimitation]
          premises .equivalenceSetup .equivalenceSetup (by simp) (by rfl)
      have mechanicsFromPremises := atomOfPremise context
        [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
          .equivalenceLimitation]
          premises .mechanicalCalculation .mechanicalEquivalenceCalculation
            (by simp) (by rfl)
      have extensionFromPremises := atomOfPremise context
        [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
          .equivalenceLimitation]
          premises .processHypothesis .fullProcessEquivalenceHypothesis
            (by simp) (by rfl)
      have limitationFromPremises := atomOfPremise context
        [.equivalenceSetup, .mechanicalCalculation, .processHypothesis,
          .equivalenceLimitation]
          premises .equivalenceLimitation .equivalenceScopeLimitation
            (by simp) (by rfl)
      exact atomClaim context .equivalenceResult .scopedEquivalence
        (by rfl)
        (context.framework
          |>.scoped_equivalence_retains_nonuniform_field_limitation
            setupFromPremises mechanicsFromPremises extensionFromPremises
              limitationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equivalenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .equivalence equivalenceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem energy_weight_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute))
    (setup :
      context.framework.EnergyTransferSetup
        context.mass context.potentialDifference)
    (calculation :
      context.framework.EnergyWeightCalculation
        context.mass context.potentialDifference) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .energyWeight := by
  have setupClaim :=
    atomClaim context .energySetup .energyTransferSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .energyCalculation .energyWeightCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom energyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEnergySetup, .supplyEnergyCalculation, .deriveEnergyWeight]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEnergySetup
        .energySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEnergyCalculation
        .energyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEnergyWeight
        [.equivalenceResult, .energySetup, .energyCalculation] .energyResult
          (by decide)
      intro premises
      have equivalenceFromPremises := atomOfPremise context
        [.equivalenceResult, .energySetup, .energyCalculation]
          premises .equivalenceResult .scopedEquivalence
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equivalenceResult, .energySetup, .energyCalculation]
          premises .energySetup .energyTransferSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equivalenceResult, .energySetup, .energyCalculation]
          premises .energyCalculation .energyWeightCalculation
            (by simp) (by rfl)
      exact atomClaim context .energyResult
        .energyHasEqualGravitationalMass (by rfl)
        (context.framework
          |>.equivalence_and_energy_balance_give_energy_equal_gravitational_mass
            context.mass context.potentialDifference
              equivalenceFromPremises.1 setupFromPremises
                calculationFromPremises)
  exact
    certifyRoute context .energyWeight energyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem frequency_shift_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds frequencyRoute))
    (setup : context.framework.FrequencyComparisonSetup)
    (calculation : context.framework.FrequencyShiftCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frequencyShift := by
  have setupClaim :=
    atomClaim context .frequencySetup .frequencyComparisonSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .frequencyCalculation .frequencyShiftCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom frequencyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFrequencySetup, .supplyFrequencyCalculation,
        .deriveFrequencyResult,
        .retainFrequencyFormula, .deriveFractionalRedshiftIdentity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFrequencySetup
        .frequencySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFrequencyCalculation
        .frequencyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFrequencyResult
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          .frequencyResult
          (by decide)
      intro premises
      have equivalenceFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .equivalenceResult .scopedEquivalence
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .frequencySetup .frequencyComparisonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .frequencyCalculation .frequencyShiftCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.accelerated_frame_frequency_comparison_yields_redshift_and_clock_rate
            equivalenceFromPremises.1 setupFromPremises
              calculationFromPremises
      exact atomClaim context .frequencyResult
        .frequencyClockAndSpectrumResult (by rfl)
        result
    · apply certifyPremiseAwareStep context .retainFrequencyFormula
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          .frequencyFormula (by decide)
      intro premises
      have equivalenceFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .equivalenceResult .scopedEquivalence
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .frequencySetup .frequencyComparisonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equivalenceResult, .frequencySetup, .frequencyCalculation]
          premises .frequencyCalculation .frequencyShiftCalculation
            (by simp) (by rfl)
      exact atomClaim context .frequencyFormula .frequencyFormulaPackage
        (by rfl)
        (context.framework
          |>.frequency_shift_calculation_retains_printed_formula_package
            equivalenceFromPremises.1 setupFromPremises
              calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveFractionalRedshiftIdentity
        [.frequencyFormula] .fractionalRedshiftIdentity (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.frequencyFormula] premises .frequencyFormula
          .frequencyFormulaPackage (by simp) (by rfl)
      obtain ⟨_emitted, _received, _acceleration, _potential,
        _lightSpeed, _solar, domain, _equationTwo, equationTwoA,
        _reportedSolar⟩ := formulaFromPremises
      exact atomClaim context .fractionalRedshiftIdentity
        .fractionalGravitationalRedshiftIdentity (by rfl)
        (context.framework.firstOrderOpticalFormulaReadout
          |>.equation_two_a_derives_fractional_gravitational_redshift
            domain equationTwoA)
  exact
    certifyRoute context .frequencyShift frequencyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem solar_spectral_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (spectralStatus : context.framework.SolarSpectralEvidenceStatus) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .solarSpectralAssessment := by
  have statusClaim := atomClaim context .redshiftStatus .spectralTestConfounded
    (by rfl) spectralStatus
  have stepsSound : argument.StepsSound context.interpretAtom spectralEvidenceRoute.steps := by
    change argument.StepsSound context.interpretAtom [.retainRedshiftStatus]
    intro step membership
    have selected : step = .retainRedshiftStatus := by simpa using membership
    subst step
    exact certifyPremiseFreeStep context .retainRedshiftStatus .redshiftStatus
      (by decide) statusClaim
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds spectralEvidenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro route membership
    cases membership
  exact certifyRoute context .solarSpectralAssessment spectralEvidenceRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem coordinate_light_speed_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lightSpeedRoute))
    (calculation : context.framework.CoordinateLightSpeedCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coordinateLightSpeed := by
  have calculationClaim :=
    atomClaim context .lightSpeedCalculation
      .coordinateLightSpeedCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom lightSpeedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyLightSpeedCalculation, .deriveVariableLightSpeed,
        .retainLightSpeedFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyLightSpeedCalculation
        .lightSpeedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveVariableLightSpeed
        [.frequencyResult, .lightSpeedCalculation] .lightSpeedResult
          (by decide)
      intro premises
      have frequencyFromPremises := atomOfPremise context
        [.frequencyResult, .lightSpeedCalculation] premises
          .frequencyResult .frequencyClockAndSpectrumResult
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.frequencyResult, .lightSpeedCalculation] premises
          .lightSpeedCalculation .coordinateLightSpeedCalculation
            (by simp) (by rfl)
      exact atomClaim context .lightSpeedResult .coordinateLightSpeedVaries
        (by rfl)
        (context.framework
          |>.unequal_local_clock_rates_make_coordinate_light_speed_position_dependent
            frequencyFromPremises.2.1 calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainLightSpeedFormula
        [.frequencyResult, .lightSpeedCalculation] .lightSpeedFormula
          (by decide)
      intro premises
      have frequencyFromPremises := atomOfPremise context
        [.frequencyResult, .lightSpeedCalculation] premises
          .frequencyResult .frequencyClockAndSpectrumResult
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.frequencyResult, .lightSpeedCalculation] premises
          .lightSpeedCalculation .coordinateLightSpeedCalculation
            (by simp) (by rfl)
      exact atomClaim context .lightSpeedFormula
        .coordinateLightSpeedFormulaPackage (by rfl)
        (context.framework
          |>.coordinate_light_speed_calculation_retains_printed_equation_three
            frequencyFromPremises.2.1 calculationFromPremises)
  exact
    certifyRoute context .coordinateLightSpeed lightSpeedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem light_deflection_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deflectionRoute))
    (transverse :
      context.framework.transverseLightRayInField
        context.framework.selectedRay context.framework.firstOrderRegime)
    (huygens :
      context.framework.huygensConstructionApplied
        context.framework.selectedRay context.framework.firstOrderRegime)
    (calculation : context.framework.LightDeflectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightDeflection := by
  have setup : context.interpretAtom .lightDeflectionSetup :=
    ⟨transverse, huygens⟩
  have setupClaim :=
    atomClaim context .deflectionSetup .lightDeflectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .deflectionCalculation
      .lightDeflectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom deflectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDeflectionSetup, .supplyDeflectionCalculation,
        .deriveSolarDeflection, .retainDeflectionFormula,
        .retainFirstOrderScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDeflectionSetup
        .deflectionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDeflectionCalculation
        .deflectionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSolarDeflection
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation] .deflectionResult
          (by decide)
      intro premises
      have frequencySetupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .frequencySetup .frequencyComparisonSetup
            (by simp) (by rfl)
      have lightSpeedFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .lightSpeedResult .coordinateLightSpeedVaries
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionSetup .lightDeflectionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionCalculation .lightDeflectionCalculation
            (by simp) (by rfl)
      have fullResult :=
        context.framework
          |>.variable_coordinate_light_speed_and_huygens_yield_first_order_deflection
            frequencySetupFromPremises.1 lightSpeedFromPremises.1
              setupFromPremises.1 setupFromPremises.2
                calculationFromPremises
      exact atomClaim context .deflectionResult .solarDeflectionPrediction
        (by rfl) ⟨fullResult.1, fullResult.2.1, fullResult.2.2.1⟩
    · apply certifyPremiseAwareStep context .retainDeflectionFormula
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation] .deflectionFormula (by decide)
      intro premises
      have frequencySetupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .frequencySetup .frequencyComparisonSetup
            (by simp) (by rfl)
      have lightSpeedFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .lightSpeedResult .coordinateLightSpeedVaries
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionSetup .lightDeflectionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionCalculation .lightDeflectionCalculation
            (by simp) (by rfl)
      exact atomClaim context .deflectionFormula
        .lightDeflectionFormulaPackage (by rfl)
        (context.framework
          |>.light_deflection_calculation_retains_printed_formula_package
            frequencySetupFromPremises.1 lightSpeedFromPremises.1
              setupFromPremises.1 setupFromPremises.2
                calculationFromPremises)
    · apply certifyPremiseAwareStep context .retainFirstOrderScope
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation] .theoryScope (by decide)
      intro premises
      have frequencySetupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .frequencySetup .frequencyComparisonSetup
            (by simp) (by rfl)
      have lightSpeedFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .lightSpeedResult .coordinateLightSpeedVaries
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionSetup .lightDeflectionSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.frequencySetup, .lightSpeedResult, .deflectionSetup,
          .deflectionCalculation]
          premises .deflectionCalculation .lightDeflectionCalculation
            (by simp) (by rfl)
      have fullResult :=
        context.framework
          |>.variable_coordinate_light_speed_and_huygens_yield_first_order_deflection
            frequencySetupFromPremises.1 lightSpeedFromPremises.1
              setupFromPremises.1 setupFromPremises.2
                calculationFromPremises
      exact atomClaim context .theoryScope .firstOrderTheoryScope
        (by rfl) ⟨frequencySetupFromPremises.1, fullResult.2.2.2⟩
  exact
    certifyRoute context .lightDeflection deflectionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (equivalenceSetup : context.framework.EquivalenceSetup)
    (mechanics :
      context.framework.MechanicalEquivalenceCalculation)
    (extension :
      context.framework.FullProcessEquivalenceHypothesis)
    (limitation :
      ¬context.framework.arbitraryGravitationalFieldEliminableByOneFrame
        context.framework.firstOrderRegime)
    (energySetup :
      context.framework.EnergyTransferSetup
        context.mass context.potentialDifference)
    (energyCalculation :
      context.framework.EnergyWeightCalculation
        context.mass context.potentialDifference)
    (frequencySetup : context.framework.FrequencyComparisonSetup)
    (frequencyCalculation : context.framework.FrequencyShiftCalculation)
    (spectralStatus : context.framework.SolarSpectralEvidenceStatus)
    (lightSpeedCalculation :
      context.framework.CoordinateLightSpeedCalculation)
    (transverse :
      context.framework.transverseLightRayInField
        context.framework.selectedRay context.framework.firstOrderRegime)
    (huygens :
      context.framework.huygensConstructionApplied
        context.framework.selectedRay context.framework.firstOrderRegime)
    (deflectionCalculation : context.framework.LightDeflectionCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have equivalenceCertificate :=
    equivalence_route_is_semantically_realized
      context equivalenceSetup mechanics extension limitation
  have energyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds energyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.equivalence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact equivalenceCertificate
  have energyCertificate :=
    energy_weight_route_is_semantically_realized
      context energyDependencies energySetup energyCalculation
  have frequencyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds frequencyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.equivalence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact equivalenceCertificate
  have frequencyCertificate :=
    frequency_shift_route_is_semantically_realized
      context frequencyDependencies frequencySetup frequencyCalculation
  have spectralCertificate :=
    solar_spectral_assessment_route_is_semantically_realized context spectralStatus
  have lightSpeedDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lightSpeedRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.frequencyShift, .equivalence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact frequencyCertificate
    · exact equivalenceCertificate
  have lightSpeedCertificate :=
    coordinate_light_speed_route_is_semantically_realized
      context lightSpeedDependencies lightSpeedCalculation
  have deflectionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deflectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.frequencyShift, .coordinateLightSpeed, .equivalence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact frequencyCertificate
    · exact lightSpeedCertificate
    · exact equivalenceCertificate
  have deflectionCertificate :=
    light_deflection_route_is_semantically_realized
      context deflectionDependencies transverse huygens deflectionCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.equivalence, .energyWeight, .frequencyShift,
      .solarSpectralAssessment, .coordinateLightSpeed, .lightDeflection]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact equivalenceCertificate
  · exact energyCertificate
  · exact frequencyCertificate
  · exact spectralCertificate
  · exact lightSpeedCertificate
  · exact deflectionCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Einstein1911
