import PhysicsLogic.Papers.FeynmanTwoFluid1954
import PhysicsLogic.Papers.FeynmanTwoFluid1954.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Feynman 1954

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization. Route
constructors consume calculation contracts, while inherited route outputs
are recovered from proof-free established results.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanTwoFluid1954

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : FeynmanTypes) where
  framework : AtomicTwoFluidFramework T

namespace SemanticContext

variable {T : FeynmanTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .excitedStateAnsatz => context.framework.ExcitedStateAnsatz
  | .feynmanVariationalCalculation =>
      context.framework.FeynmanVariationalCalculation
  | .establishedVariationalSpectrum =>
      context.framework.EstablishedVariationalSpectrum
  | .spectrumInterpretationCalculation =>
      context.framework.SpectrumInterpretationCalculation
  | .establishedPhononRotonInterpretation =>
      context.framework.EstablishedPhononRotonInterpretation
  | .multipleExcitationCalculation =>
      context.framework.MultipleExcitationCalculation
  | .establishedDiluteExcitationPicture =>
      context.framework.EstablishedDiluteExcitationPicture
  | .thermodynamicCalculation =>
      context.framework.ThermodynamicCalculation
  | .establishedLowTemperatureThermodynamics =>
      context.framework.EstablishedLowTemperatureThermodynamics
  | .thermodynamicFormulaPackage =>
      context.framework.SelectedThermodynamicFormulaPackageAt
  | .movingFluidCalculation =>
      context.framework.MovingFluidCalculation
  | .establishedTwoFluidDescription =>
      context.framework.EstablishedTwoFluidDescription
  | .movingFluidFormulaPackage =>
      context.framework.SelectedMovingFluidFormulaPackageAt
  | .currentConservationDiagnosis =>
      context.framework.CurrentConservationDiagnosis
  | .establishedNeedForBackflow =>
      context.framework.EstablishedNeedForBackflow
  | .impurityTrialSetup =>
      context.framework.impurityBackflowTrialConstructedAt
        context.framework.heliumThreeImpurity context.framework.groundState
          context.framework.helium context.framework.impurityRegime
  | .impurityCalculation => context.framework.ImpurityCalculation
  | .establishedImpurityMassEstimate =>
      context.framework.EstablishedImpurityMassEstimate
  | .qualifiedScope => context.framework.QualifiedScope
  | .completeScopedResult => context.framework.CompleteScopedResult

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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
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

theorem variational_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (ansatz : context.framework.ExcitedStateAnsatz)
    (calculation : context.framework.FeynmanVariationalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSpectrum := by
  have ansatzClaim :=
    atomClaim context .ansatz .excitedStateAnsatz (by rfl) ansatz
  have calculationClaim :=
    atomClaim context .variationalCalculation
      .feynmanVariationalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom variationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExcitedStateAnsatz, .calculateVariationalSpectrum,
        .deriveVariationalSpectrum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExcitedStateAnsatz
        .ansatz (by decide) ansatzClaim
    · exact certifyPremiseFreeStep context .calculateVariationalSpectrum
        .variationalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveVariationalSpectrum
        [.ansatz, .variationalCalculation] .variationalSpectrum
          (by decide)
      intro premises
      have ansatzFromPremises := atomOfPremise context
        [.ansatz, .variationalCalculation] premises .ansatz
          .excitedStateAnsatz (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.ansatz, .variationalCalculation] premises
          .variationalCalculation .feynmanVariationalCalculation
            (by simp) (by rfl)
      exact atomClaim context .variationalSpectrum
        .establishedVariationalSpectrum (by rfl)
        (context.framework
          |>.ansatz_and_variation_establish_feynman_spectrum
            ansatzFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .variationalSpectrum variationalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem phonon_roton_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute))
    (calculation : context.framework.SpectrumInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phononRotonInterpretation := by
  have calculationClaim :=
    atomClaim context .spectrumInterpretation
      .spectrumInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom spectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateSpectrumInterpretation, .derivePhononRotonInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateSpectrumInterpretation .spectrumInterpretation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .derivePhononRotonInterpretation
        [.variationalSpectrum, .spectrumInterpretation]
          .phononRotonResult (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.variationalSpectrum, .spectrumInterpretation] premises
          .variationalSpectrum .establishedVariationalSpectrum
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.variationalSpectrum, .spectrumInterpretation] premises
          .spectrumInterpretation .spectrumInterpretationCalculation
            (by simp) (by rfl)
      exact atomClaim context .phononRotonResult
        .establishedPhononRotonInterpretation (by rfl)
        (context.framework
          |>.spectrum_and_structure_factor_establish_phonon_roton_interpretation
            spectrumFromPremises calculationFromPremises)
  exact certifyRoute context .phononRotonInterpretation spectrumRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem multiple_excitation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds multipleRoute))
    (calculation : context.framework.MultipleExcitationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleExcitations := by
  have calculationClaim :=
    atomClaim context .multipleCalculation .multipleExcitationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom multipleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateMultipleExcitations, .deriveDiluteExcitationPicture]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateMultipleExcitations
        .multipleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveDiluteExcitationPicture
        [.phononRotonResult, .multipleCalculation] .dilutePicture
          (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.phononRotonResult, .multipleCalculation] premises
          .phononRotonResult .establishedPhononRotonInterpretation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.phononRotonResult, .multipleCalculation] premises
          .multipleCalculation .multipleExcitationCalculation
            (by simp) (by rfl)
      exact atomClaim context .dilutePicture
        .establishedDiluteExcitationPicture (by rfl)
        (context.framework
          |>.localized_packets_establish_dilute_excitation_picture
            spectrumFromPremises calculationFromPremises)
  exact certifyRoute context .multipleExcitations multipleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem thermodynamic_result_retains_equations_twenty_five_and_twenty_six_formula_package
    (context : SemanticContext T)
    (thermodynamics :
      context.framework.EstablishedLowTemperatureThermodynamics) :
    context.framework.SelectedThermodynamicFormulaPackageAt :=
  thermodynamics.2.2

theorem thermodynamic_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute))
    (calculation : context.framework.ThermodynamicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowTemperatureThermodynamics := by
  have calculationClaim :=
    atomClaim context .thermodynamicCalculation .thermodynamicCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateThermodynamics, .deriveLowTemperatureThermodynamics,
        .retainThermodynamicFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateThermodynamics
        .thermodynamicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveLowTemperatureThermodynamics
        [.dilutePicture, .thermodynamicCalculation]
          .thermodynamicResult (by decide)
      intro premises
      have pictureFromPremises := atomOfPremise context
        [.dilutePicture, .thermodynamicCalculation] premises
          .dilutePicture .establishedDiluteExcitationPicture
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.dilutePicture, .thermodynamicCalculation] premises
          .thermodynamicCalculation .thermodynamicCalculation
            (by simp) (by rfl)
      exact atomClaim context .thermodynamicResult
        .establishedLowTemperatureThermodynamics (by rfl)
        (context.framework
          |>.dilute_bose_calculation_establishes_low_temperature_thermodynamics
            pictureFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainThermodynamicFormulaPackage
        [.thermodynamicResult] .thermodynamicFormula (by decide)
      intro premises
      have thermodynamicsFromPremises := atomOfPremise context
        [.thermodynamicResult] premises .thermodynamicResult
          .establishedLowTemperatureThermodynamics (by simp) (by rfl)
      exact atomClaim context .thermodynamicFormula
        .thermodynamicFormulaPackage (by rfl)
        (thermodynamic_result_retains_equations_twenty_five_and_twenty_six_formula_package
          context thermodynamicsFromPremises)
  exact certifyRoute context .lowTemperatureThermodynamics
    thermodynamicRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem two_fluid_result_retains_equations_thirty_nine_through_forty_three_formula_package
    (context : SemanticContext T)
    (twoFluid : context.framework.EstablishedTwoFluidDescription) :
    context.framework.SelectedMovingFluidFormulaPackageAt :=
  twoFluid.2.2.1

theorem two_fluid_result_atom_retains_the_printed_density_response_boundary
    (context : SemanticContext T)
    (twoFluid : context.interpretAtom .establishedTwoFluidDescription) :
    context.framework.movingFluidFormulaReadout.PrintedNormalDensityResponseBoundaryAt :=
  context.framework.the_two_fluid_result_retains_the_printed_density_response_boundary twoFluid

theorem two_fluid_result_atom_retains_shared_phase_winding_circulation
    (context : SemanticContext T)
    (twoFluid : context.framework.EstablishedTwoFluidDescription) :
    context.framework.toPhaseWindingCirculationContext
      |>.ScopedPhaseWindingCirculationAt :=
  context.framework
    |>.two_fluid_result_realizes_shared_phase_winding_circulation
      twoFluid.2.1

theorem two_fluid_result_atom_retains_nonzero_permanent_ring_circulation
    (context : SemanticContext T)
    (twoFluid : context.framework.EstablishedTwoFluidDescription) :
    context.framework.ringCirculationValue ≠ 0 :=
  context.framework
    |>.permanent_ring_winding_forces_nonzero_circulation twoFluid.2.1

theorem two_fluid_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoFluidRoute))
    (calculation : context.framework.MovingFluidCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoFluidDescription := by
  have calculationClaim :=
    atomClaim context .movingFluidCalculation .movingFluidCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom twoFluidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateMovingFluid, .deriveTwoFluidDescription,
        .retainMovingFluidFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateMovingFluid
        .movingFluidCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTwoFluidDescription
        [.thermodynamicResult, .movingFluidCalculation]
          .twoFluidResult (by decide)
      intro premises
      have thermodynamicsFromPremises := atomOfPremise context
        [.thermodynamicResult, .movingFluidCalculation] premises
          .thermodynamicResult .establishedLowTemperatureThermodynamics
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thermodynamicResult, .movingFluidCalculation] premises
          .movingFluidCalculation .movingFluidCalculation
            (by simp) (by rfl)
      exact atomClaim context .twoFluidResult
        .establishedTwoFluidDescription (by rfl)
        (context.framework
          |>.moving_excitation_calculation_establishes_two_fluid_description
            thermodynamicsFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainMovingFluidFormulaPackage
        [.twoFluidResult] .movingFluidFormula (by decide)
      intro premises
      have twoFluidFromPremises := atomOfPremise context
        [.twoFluidResult] premises .twoFluidResult
          .establishedTwoFluidDescription (by simp) (by rfl)
      exact atomClaim context .movingFluidFormula
        .movingFluidFormulaPackage (by rfl)
        (two_fluid_result_retains_equations_thirty_nine_through_forty_three_formula_package
          context twoFluidFromPremises)
  exact certifyRoute context .twoFluidDescription twoFluidRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem backflow_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds backflowRoute))
    (diagnosis : context.framework.CurrentConservationDiagnosis) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .currentConservationAndBackflow := by
  have diagnosisClaim :=
    atomClaim context .currentDiagnosis .currentConservationDiagnosis
      (by rfl) diagnosis
  have stepsSound :
      argument.StepsSound context.interpretAtom backflowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.diagnoseCurrentConservation, .deriveNeedForBackflow]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .diagnoseCurrentConservation
        .currentDiagnosis (by decide) diagnosisClaim
    · apply certifyPremiseAwareStep context .deriveNeedForBackflow
        [.twoFluidResult, .currentDiagnosis] .backflowResult
          (by decide)
      intro premises
      have twoFluidFromPremises := atomOfPremise context
        [.twoFluidResult, .currentDiagnosis] premises
          .twoFluidResult .establishedTwoFluidDescription
            (by simp) (by rfl)
      have diagnosisFromPremises := atomOfPremise context
        [.twoFluidResult, .currentDiagnosis] premises
          .currentDiagnosis .currentConservationDiagnosis
            (by simp) (by rfl)
      exact atomClaim context .backflowResult .establishedNeedForBackflow
        (by rfl)
        (context.framework
          |>.continuity_failure_establishes_need_for_backflow
            twoFluidFromPremises diagnosisFromPremises)
  exact certifyRoute context .currentConservationAndBackflow backflowRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem impurity_route_is_semantically_realized
    (context : SemanticContext T)
    (trial :
      context.framework.impurityBackflowTrialConstructedAt
        context.framework.heliumThreeImpurity context.framework.groundState
          context.framework.helium context.framework.impurityRegime)
    (calculation : context.framework.ImpurityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .impurityEffectiveMass := by
  have trialClaim :=
    atomClaim context .impuritySetup .impurityTrialSetup (by rfl) trial
  have calculationClaim :=
    atomClaim context .impurityCalculation .impurityCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom impurityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateImpurityTrial, .calculateImpurityMass, .deriveImpurityMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateImpurityTrial
        .impuritySetup (by decide) trialClaim
    · exact certifyPremiseFreeStep context .calculateImpurityMass
        .impurityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveImpurityMass
        [.impuritySetup, .impurityCalculation] .impurityResult
          (by decide)
      intro premises
      have trialFromPremises := atomOfPremise context
        [.impuritySetup, .impurityCalculation] premises .impuritySetup
          .impurityTrialSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.impuritySetup, .impurityCalculation] premises
          .impurityCalculation .impurityCalculation
            (by simp) (by rfl)
      exact atomClaim context .impurityResult
        .establishedImpurityMassEstimate (by rfl)
        (context.framework
          |>.impurity_backflow_establishes_effective_mass_estimate
            trialFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds impurityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .impurityEffectiveMass impurityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem qualified_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have scopeClaim :=
    atomClaim context .scope .qualifiedScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .retainQualifiedScope
      .scope (by decide) scopeClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .qualifiedScope scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      .completeResult (by decide)
    intro premises
    have variationalFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .variationalSpectrum .establishedVariationalSpectrum
        (by simp) (by rfl)
    have spectrumFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .phononRotonResult .establishedPhononRotonInterpretation
        (by simp) (by rfl)
    have multipleFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .dilutePicture .establishedDiluteExcitationPicture
        (by simp) (by rfl)
    have thermodynamicsFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .thermodynamicResult .establishedLowTemperatureThermodynamics
        (by simp) (by rfl)
    have twoFluidFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .twoFluidResult .establishedTwoFluidDescription
        (by simp) (by rfl)
    have backflowFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .backflowResult .establishedNeedForBackflow
        (by simp) (by rfl)
    have impurityFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .impurityResult .establishedImpurityMassEstimate
        (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.variationalSpectrum, .phononRotonResult, .dilutePicture,
        .thermodynamicResult, .twoFluidResult, .backflowResult,
        .impurityResult, .scope]
      premises .scope .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.all_routes_establish_complete_scoped_result
          variationalFromPremises spectrumFromPremises
            multipleFromPremises thermodynamicsFromPremises
              twoFluidFromPremises backflowFromPremises
                impurityFromPremises scopeFromPremises)
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (ansatz : context.framework.ExcitedStateAnsatz)
    (variationalCalculation :
      context.framework.FeynmanVariationalCalculation)
    (spectrumCalculation :
      context.framework.SpectrumInterpretationCalculation)
    (multipleCalculation :
      context.framework.MultipleExcitationCalculation)
    (thermodynamicCalculation :
      context.framework.ThermodynamicCalculation)
    (movingCalculation : context.framework.MovingFluidCalculation)
    (diagnosis : context.framework.CurrentConservationDiagnosis)
    (impurityTrial :
      context.framework.impurityBackflowTrialConstructedAt
        context.framework.heliumThreeImpurity context.framework.groundState
          context.framework.helium context.framework.impurityRegime)
    (impurityCalculation : context.framework.ImpurityCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have variationalCertificate :=
    variational_spectrum_route_is_semantically_realized context
      ansatz variationalCalculation
  have spectrumDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.variationalSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact variationalCertificate
  have spectrumCertificate :=
    phonon_roton_route_is_semantically_realized context
      spectrumDependencies spectrumCalculation
  have multipleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds multipleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.phononRotonInterpretation, .variationalSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact spectrumCertificate
    · exact variationalCertificate
  have multipleCertificate :=
    multiple_excitation_route_is_semantically_realized context
      multipleDependencies multipleCalculation
  have thermodynamicDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.multipleExcitations, .phononRotonInterpretation,
        .variationalSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact multipleCertificate
    · exact spectrumCertificate
    · exact variationalCertificate
  have thermodynamicCertificate :=
    thermodynamic_route_is_semantically_realized context
      thermodynamicDependencies thermodynamicCalculation
  have twoFluidDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoFluidRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowTemperatureThermodynamics, .multipleExcitations,
        .phononRotonInterpretation, .variationalSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact thermodynamicCertificate
    · exact multipleCertificate
    · exact spectrumCertificate
    · exact variationalCertificate
  have twoFluidCertificate :=
    two_fluid_route_is_semantically_realized context
      twoFluidDependencies movingCalculation
  have backflowDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds backflowRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.twoFluidDescription, .lowTemperatureThermodynamics,
        .multipleExcitations, .phononRotonInterpretation,
        .variationalSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact twoFluidCertificate
    · exact thermodynamicCertificate
    · exact multipleCertificate
    · exact spectrumCertificate
    · exact variationalCertificate
  have backflowCertificate :=
    backflow_route_is_semantically_realized context
      backflowDependencies diagnosis
  have impurityCertificate :=
    impurity_route_is_semantically_realized context
      impurityTrial impurityCalculation
  have scopeCertificate :=
    qualified_scope_route_is_semantically_realized context scope
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.variationalSpectrum, .phononRotonInterpretation,
        .multipleExcitations, .lowTemperatureThermodynamics,
        .twoFluidDescription, .currentConservationAndBackflow,
        .impurityEffectiveMass, .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact variationalCertificate
    · exact spectrumCertificate
    · exact multipleCertificate
    · exact thermodynamicCertificate
    · exact twoFluidCertificate
    · exact backflowCertificate
    · exact impurityCertificate
    · exact scopeCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.variationalSpectrum, .phononRotonInterpretation,
      .multipleExcitations, .lowTemperatureThermodynamics,
      .twoFluidDescription, .currentConservationAndBackflow,
      .impurityEffectiveMass, .qualifiedScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact variationalCertificate
  · exact spectrumCertificate
  · exact multipleCertificate
  · exact thermodynamicCertificate
  · exact twoFluidCertificate
  · exact backflowCertificate
  · exact impurityCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (ansatz : context.framework.ExcitedStateAnsatz)
    (variationalCalculation :
      context.framework.FeynmanVariationalCalculation)
    (spectrumCalculation :
      context.framework.SpectrumInterpretationCalculation)
    (multipleCalculation :
      context.framework.MultipleExcitationCalculation)
    (thermodynamicCalculation :
      context.framework.ThermodynamicCalculation)
    (movingCalculation : context.framework.MovingFluidCalculation)
    (diagnosis : context.framework.CurrentConservationDiagnosis)
    (impurityTrial :
      context.framework.impurityBackflowTrialConstructedAt
        context.framework.heliumThreeImpurity context.framework.groundState
          context.framework.helium context.framework.impurityRegime)
    (impurityCalculation : context.framework.ImpurityCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context ansatz
    variationalCalculation spectrumCalculation multipleCalculation
      thermodynamicCalculation movingCalculation diagnosis impurityTrial
        impurityCalculation scope

end SemanticContext

end PhysicsLogic.Papers.FeynmanTwoFluid1954
