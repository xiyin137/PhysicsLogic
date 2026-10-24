import PhysicsLogic.Papers.CallenWelton1951
import PhysicsLogic.Papers.CallenWelton1951.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Callen-Welton 1951

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallenWelton1951

open PhysicsLogic.Logic

structure SemanticContext (T : CallenWeltonTypes) where
  framework : GeneralizedNoiseFramework T

namespace SemanticContext

variable {T : CallenWeltonTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .dissipationSetup =>
      context.framework.DissipationSetup
  | .perturbativeDissipationCalculation =>
      context.framework.PerturbativeDissipationCalculation
  | .establishedDissipation =>
      context.framework.EstablishedPerturbativeDissipation
  | .equilibriumFluctuationSetup =>
      context.framework.equilibriumAt
          context.framework.generalSystem context.framework.selectedTemperature
            context.framework.equilibriumRegime ∧
        context.framework.noAppliedForceAt
          context.framework.generalSystem context.framework.selectedForce
            context.framework.equilibriumRegime ∧
          context.framework.generalizedForceFor
            context.framework.selectedForce context.framework.generalSystem
  | .equilibriumFluctuationCalculation =>
      context.framework.EquilibriumFluctuationCalculation
  | .establishedEquilibriumFluctuation =>
      context.framework.EstablishedEquilibriumFluctuation
  | .generalizedRelationCalculation =>
      context.framework.GeneralizedRelationCalculation
  | .establishedGeneralizedRelation =>
      context.framework.EstablishedGeneralizedNoiseDissipation
  | .generalizedNyquistFormulaPackage =>
      context.framework.SelectedGeneralizedNyquistFormulaPackageAt
  | .sharedNoiseDissipation =>
      context.framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          context.framework.equilibriumNoiseDissipationModel
  | .brownianSetup =>
      context.framework.validity.validAt
          context.framework.brownianSystem context.framework.equilibriumRegime ∧
        context.framework.equilibriumAt
          context.framework.brownianSystem context.framework.selectedTemperature
            context.framework.equilibriumRegime ∧
          context.framework.viscousDragPresentAt
            context.framework.brownianSystem context.framework.frictionValue
              context.framework.equilibriumRegime
  | .brownianCalculation =>
      context.framework.BrownianApplicationCalculation
  | .brownianResult =>
      ∀ frequency,
        context.framework.selectedFrequencySector frequency →
          context.framework.brownianForceNoiseCalculatedAt
              context.framework.brownianSystem
                context.framework.brownianForce frequency ∧
            (context.framework.highTemperatureOrLowFrequencyAt
                context.framework.selectedTemperature frequency →
              context.framework.classicalBrownianRelationRecoveredAt
                context.framework.brownianSystem frequency) ∧
              (context.framework.highFrequencyAt frequency →
                ¬context.framework.classicalBrownianWhiteSpectrumValidAt
                  context.framework.brownianSystem frequency) ∧
                (context.framework.originalApplicationReadout
                  |>.HasOriginalNonwhiteBrownianNoise)
  | .vacuumRadiationSetup =>
      context.framework.validity.validAt
          context.framework.dipoleRadiationSystem
            context.framework.equilibriumRegime ∧
        context.framework.electricDipoleRadiatesAt
          context.framework.dipoleRadiationSystem
            context.framework.equilibriumRegime
  | .vacuumRadiationCalculation =>
      context.framework.VacuumRadiationCalculation
  | .vacuumRadiationResult =>
      ∀ frequency,
        context.framework.selectedFrequencySector frequency →
          context.framework.vacuumElectricFieldFluctuationCalculatedAt
              context.framework.dipoleRadiationSystem
                context.framework.vacuumFieldValue frequency ∧
            context.framework.isotropicFieldEnergyDensityCalculatedAt
                context.framework.vacuumFieldValue
                  context.framework.vacuumEnergyDensityValue frequency ∧
              context.framework.vacuumEnergyDensityContainsZeroPointAt
                  context.framework.vacuumEnergyDensityValue ∧
                context.framework.vacuumEnergyDensityContainsPlanckTermAt
                    context.framework.vacuumEnergyDensityValue ∧
                  (context.framework.originalApplicationReadout
                    |>.HasOriginalDipoleResistanceAndSplitVacuumDensity)
  | .acousticSetup =>
      context.framework.validity.validAt
          context.framework.acousticRadiationSystem
            context.framework.equilibriumRegime ∧
        context.framework.acousticSphereRadiatesAt
          context.framework.acousticRadiationSystem
            context.framework.equilibriumRegime
  | .acousticCalculation =>
      context.framework.AcousticApplicationCalculation
  | .acousticResult =>
      ∀ frequency,
        context.framework.selectedFrequencySector frequency →
          context.framework.volumePressureFluctuationCalculatedAt
              context.framework.acousticRadiationSystem
                context.framework.volumePressureValue frequency ∧
            context.framework.directAcousticModeCalculationAgreesAt
                context.framework.acousticRadiationSystem
                  context.framework.volumePressureValue frequency ∧
              context.framework.wallPressureFluctuationCalculatedAt
                  context.framework.acousticRadiationSystem
                    context.framework.wallPressureValue frequency ∧
                context.framework.wallPressureIsTwiceVolumePressureAt
                    context.framework.wallPressureValue
                      context.framework.volumePressureValue frequency ∧
                  (context.framework.highFrequencyAt frequency →
                    context.framework.acousticPressureExpressedThermodynamicallyAt
                      context.framework.volumePressureValue
                        context.framework.acousticThermodynamicValue frequency) ∧
                    (context.framework.originalApplicationReadout
                      |>.HasOriginalVolumeWallNodeAndAdiabaticSound)
  | .coherentSource =>
      context.framework.CoherentPeriodicSourceSetup
  | .sourceDissipativeCoupling =>
      context.framework.sourceProvidesPeriodicForceTo
          context.framework.sourceSystem context.framework.generalSystem
            context.framework.selectedForce ∧
        context.framework.sourceLaterCoupledToDissipativeSystem
          context.framework.sourceSystem context.framework.generalSystem
  | .coherenceInterpretationCalculation =>
      context.framework.CoherenceInterpretationCalculation
  | .futureTheoryAssessment =>
      context.framework.FutureTheoryAssessment
  | .interpretationAndScopeResult =>
      context.framework.CompleteInterpretationAndScope

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The checked generalized-relation atom retains the selected equations
(4.8)-(4.11) package before the source map projects it as a distinct output.
-/
theorem generalized_relation_atom_retains_selected_nyquist_formula_package
    (context : SemanticContext T)
    (relation : context.interpretAtom .establishedGeneralizedRelation) :
    context.framework.SelectedGeneralizedNyquistFormulaPackageAt := by
  change context.framework.EstablishedGeneralizedNoiseDissipation at relation
  exact context.framework
    |>.generalized_relation_retains_selected_nyquist_formula_package relation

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

theorem perturbative_dissipation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DissipationSetup)
    (calculation :
      context.framework.PerturbativeDissipationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeDissipation := by
  have setupClaim :=
    atomClaim context .dissipationSetup .dissipationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .dissipationCalculation
      .perturbativeDissipationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dissipationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDissipationSetup, .supplyDissipationCalculation,
        .deriveDissipationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDissipationSetup
        .dissipationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDissipationCalculation
        .dissipationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDissipationResult
        [.dissipationSetup, .dissipationCalculation]
          .dissipationResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.dissipationSetup, .dissipationCalculation]
        premises .dissipationSetup .dissipationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.dissipationSetup, .dissipationCalculation]
        premises .dissipationCalculation
          .perturbativeDissipationCalculation (by simp) (by rfl)
      exact atomClaim context .dissipationResult .establishedDissipation
        (by rfl)
        (context.framework
          |>.quantum_transition_calculation_establishes_linear_dissipation
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dissipationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .perturbativeDissipation dissipationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem equilibrium_fluctuation_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.generalSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (noForce :
      context.framework.noAppliedForceAt
        context.framework.generalSystem context.framework.selectedForce
          context.framework.equilibriumRegime)
    (force :
      context.framework.generalizedForceFor
        context.framework.selectedForce context.framework.generalSystem)
    (calculation :
      context.framework.EquilibriumFluctuationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumFluctuation := by
  have localSetup : context.interpretAtom .equilibriumFluctuationSetup :=
    ⟨equilibrium, noForce, force⟩
  have setupClaim :=
    atomClaim context .fluctuationSetup .equilibriumFluctuationSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .fluctuationCalculation
      .equilibriumFluctuationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fluctuationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluctuationSetup, .supplyFluctuationCalculation,
        .deriveFluctuationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFluctuationSetup
        .fluctuationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFluctuationCalculation
        .fluctuationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFluctuationResult
        [.dissipationResult, .fluctuationSetup, .fluctuationCalculation]
          .fluctuationResult (by decide)
      intro premises
      have selectedDissipation := atomOfPremise context
        [.dissipationResult, .fluctuationSetup, .fluctuationCalculation]
        premises .dissipationResult .establishedDissipation
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.dissipationResult, .fluctuationSetup, .fluctuationCalculation]
        premises .fluctuationSetup .equilibriumFluctuationSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.dissipationResult, .fluctuationSetup, .fluctuationCalculation]
        premises .fluctuationCalculation
          .equilibriumFluctuationCalculation (by simp) (by rfl)
      have selectedSetup :
          context.framework.EquilibriumFluctuationSetup :=
        ⟨selectedDissipation, selectedLocalSetup.1,
          selectedLocalSetup.2.1, selectedLocalSetup.2.2⟩
      exact atomClaim context .fluctuationResult
        .establishedEquilibriumFluctuation (by rfl)
        (context.framework
          |>.zero_force_matrix_sum_establishes_spontaneous_force_noise
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fluctuationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dissipationCertificate
  exact certifyRoute context .equilibriumFluctuation fluctuationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem generalized_noise_dissipation_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumFluctuation)
    (calculation : context.framework.GeneralizedRelationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedNoiseDissipation := by
  have calculationClaim :=
    atomClaim context .relationCalculation .generalizedRelationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom relationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRelationCalculation, .deriveRelationResult,
        .retainRelationFormulaPackage, .realizeSharedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRelationCalculation
        .relationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRelationResult
        [.dissipationResult, .fluctuationResult, .relationCalculation]
          .relationResult (by decide)
      intro premises
      have selectedDissipation := atomOfPremise context
        [.dissipationResult, .fluctuationResult, .relationCalculation]
        premises .dissipationResult .establishedDissipation
          (by simp) (by rfl)
      have selectedFluctuation := atomOfPremise context
        [.dissipationResult, .fluctuationResult, .relationCalculation]
        premises .fluctuationResult .establishedEquilibriumFluctuation
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.dissipationResult, .fluctuationResult, .relationCalculation]
        premises .relationCalculation .generalizedRelationCalculation
          (by simp) (by rfl)
      exact atomClaim context .relationResult
        .establishedGeneralizedRelation (by rfl)
        (context.framework
          |>.common_spectral_sums_establish_generalized_quantum_noise_relation
            selectedDissipation selectedFluctuation selectedCalculation)
    · apply certifyPremiseAwareStep context .retainRelationFormulaPackage
        [.relationResult] .relationFormula (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult] premises .relationResult
          .establishedGeneralizedRelation (by simp) (by rfl)
      exact atomClaim context .relationFormula
        .generalizedNyquistFormulaPackage (by rfl)
          (generalized_relation_atom_retains_selected_nyquist_formula_package
            context selectedRelation)
    · apply certifyPremiseAwareStep context .realizeSharedResult
        [.relationResult] .sharedResult (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult] premises .relationResult
          .establishedGeneralizedRelation (by simp) (by rfl)
      exact atomClaim context .sharedResult .sharedNoiseDissipation
        (by rfl)
        (context.framework
          |>.callen_welton_relation_realizes_shared_noise_dissipation
            selectedRelation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.equilibriumFluctuation, .perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .generalizedNoiseDissipation relationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem brownian_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumFluctuation)
    (relationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedNoiseDissipation)
    (valid :
      context.framework.validity.validAt
        context.framework.brownianSystem context.framework.equilibriumRegime)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.brownianSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (drag :
      context.framework.viscousDragPresentAt
        context.framework.brownianSystem context.framework.frictionValue
          context.framework.equilibriumRegime)
    (calculation : context.framework.BrownianApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brownianMotion := by
  have localSetup : context.interpretAtom .brownianSetup :=
    ⟨valid, equilibrium, drag⟩
  have setupClaim :=
    atomClaim context .brownianSetup .brownianSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .brownianCalculation .brownianCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom brownianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBrownianSetup, .supplyBrownianCalculation,
        .deriveBrownianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBrownianSetup
        .brownianSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBrownianCalculation
        .brownianCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBrownianResult
        [.relationResult, .brownianSetup, .brownianCalculation]
          .brownianResult
          (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult, .brownianSetup, .brownianCalculation]
        premises .relationResult .establishedGeneralizedRelation
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.relationResult, .brownianSetup, .brownianCalculation]
        premises .brownianSetup .brownianSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.relationResult, .brownianSetup, .brownianCalculation]
        premises .brownianCalculation .brownianCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.BrownianApplicationSetup :=
        ⟨selectedRelation, selectedLocalSetup.1, selectedLocalSetup.2.1,
          selectedLocalSetup.2.2⟩
      exact atomClaim context .brownianResult .brownianResult (by rfl)
        (by
          intro frequency inSector
          have result := context.framework
            |>.viscous_drag_implies_qualified_brownian_force_noise
              selectedSetup selectedCalculation frequency inSector
          exact ⟨result.1, result.2.1, result.2.2,
            context.framework
              |>.brownian_route_retains_original_friction_and_nonwhite_quantum_spectrum
                selectedSetup selectedCalculation frequency inSector⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds brownianRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedNoiseDissipation, .equilibriumFluctuation,
          .perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relationCertificate
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .brownianMotion brownianRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem vacuum_radiation_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumFluctuation)
    (relationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedNoiseDissipation)
    (valid :
      context.framework.validity.validAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (radiates :
      context.framework.electricDipoleRadiatesAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (calculation : context.framework.VacuumRadiationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumRadiation := by
  have localSetup : context.interpretAtom .vacuumRadiationSetup :=
    ⟨valid, radiates⟩
  have setupClaim :=
    atomClaim context .vacuumSetup .vacuumRadiationSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .vacuumCalculation .vacuumRadiationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom vacuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVacuumSetup, .supplyVacuumCalculation,
        .deriveVacuumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateVacuumSetup
        .vacuumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyVacuumCalculation
        .vacuumCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveVacuumResult
        [.relationResult, .vacuumSetup, .vacuumCalculation] .vacuumResult
          (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult, .vacuumSetup, .vacuumCalculation]
        premises .relationResult .establishedGeneralizedRelation
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.relationResult, .vacuumSetup, .vacuumCalculation]
        premises .vacuumSetup .vacuumRadiationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.relationResult, .vacuumSetup, .vacuumCalculation]
        premises .vacuumCalculation .vacuumRadiationCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.VacuumRadiationSetup :=
        ⟨selectedRelation, selectedLocalSetup.1, selectedLocalSetup.2⟩
      exact atomClaim context .vacuumResult .vacuumRadiationResult
        (by rfl)
        (by
          intro frequency inSector
          have result := context.framework
            |>.radiation_resistance_yields_vacuum_field_and_planck_spectrum
              selectedSetup selectedCalculation frequency inSector
          exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2,
            context.framework
              |>.vacuum_route_retains_original_dipole_resistance_and_split_energy_density
                selectedSetup selectedCalculation frequency inSector⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vacuumRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedNoiseDissipation, .equilibriumFluctuation,
          .perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relationCertificate
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .vacuumRadiation vacuumRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem acoustic_pressure_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumFluctuation)
    (relationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedNoiseDissipation)
    (valid :
      context.framework.validity.validAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (radiates :
      context.framework.acousticSphereRadiatesAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (calculation : context.framework.AcousticApplicationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .acousticPressure := by
  have localSetup : context.interpretAtom .acousticSetup :=
    ⟨valid, radiates⟩
  have setupClaim :=
    atomClaim context .acousticSetup .acousticSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .acousticCalculation .acousticCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom acousticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAcousticSetup, .supplyAcousticCalculation,
        .deriveAcousticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAcousticSetup
        .acousticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAcousticCalculation
        .acousticCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAcousticResult
        [.relationResult, .acousticSetup, .acousticCalculation]
          .acousticResult
          (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult, .acousticSetup, .acousticCalculation]
        premises .relationResult .establishedGeneralizedRelation
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.relationResult, .acousticSetup, .acousticCalculation]
        premises .acousticSetup .acousticSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.relationResult, .acousticSetup, .acousticCalculation]
        premises .acousticCalculation .acousticCalculation
          (by simp) (by rfl)
      have selectedSetup : context.framework.AcousticApplicationSetup :=
        ⟨selectedRelation, selectedLocalSetup.1, selectedLocalSetup.2⟩
      exact atomClaim context .acousticResult .acousticResult (by rfl)
        (by
          intro frequency inSector
          have result := context.framework
            |>.acoustic_impedance_yields_volume_wall_and_thermodynamic_pressure_noise
              selectedSetup selectedCalculation frequency inSector
          exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
            result.2.2.2.2,
            context.framework
              |>.acoustic_route_retains_original_double_wall_noise_and_adiabatic_sound
                selectedSetup selectedCalculation frequency inSector⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds acousticRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedNoiseDissipation, .equilibriumFluctuation,
          .perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relationCertificate
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .acousticPressure acousticRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem interpretation_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeDissipation)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .equilibriumFluctuation)
    (relationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedNoiseDissipation)
    (coherent : context.framework.CoherentPeriodicSourceSetup)
    (sourceProvidesForce :
      context.framework.sourceProvidesPeriodicForceTo
        context.framework.sourceSystem context.framework.generalSystem
          context.framework.selectedForce)
    (coupled :
      context.framework.sourceLaterCoupledToDissipativeSystem
        context.framework.sourceSystem context.framework.generalSystem)
    (calculation : context.framework.CoherenceInterpretationCalculation)
    (scope : context.framework.FutureTheoryAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationScope := by
  have localCoupling : context.interpretAtom .sourceDissipativeCoupling :=
    ⟨sourceProvidesForce, coupled⟩
  have coherentClaim :=
    atomClaim context .coherentSource .coherentSource (by rfl) coherent
  have couplingClaim :=
    atomClaim context .coupling .sourceDissipativeCoupling
      (by rfl) localCoupling
  have calculationClaim :=
    atomClaim context .interpretationCalculation
      .coherenceInterpretationCalculation (by rfl) calculation
  have scopeClaim :=
    atomClaim context .futureAssessment .futureTheoryAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCoherentSource, .stateCoupling,
        .supplyInterpretationCalculation, .stateFutureAssessment,
        .deriveInterpretationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCoherentSource
        .coherentSource (by decide) coherentClaim
    · exact certifyPremiseFreeStep context .stateCoupling
        .coupling (by decide) couplingClaim
    · exact certifyPremiseFreeStep context .supplyInterpretationCalculation
        .interpretationCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateFutureAssessment
        .futureAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .deriveInterpretationResult
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        .interpretationResult (by decide)
      intro premises
      have selectedRelation := atomOfPremise context
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        premises .relationResult .establishedGeneralizedRelation
          (by simp) (by rfl)
      have selectedCoherent := atomOfPremise context
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        premises .coherentSource .coherentSource (by simp) (by rfl)
      have selectedCoupling := atomOfPremise context
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        premises .coupling .sourceDissipativeCoupling (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        premises .interpretationCalculation
          .coherenceInterpretationCalculation (by simp) (by rfl)
      have selectedScope := atomOfPremise context
        [.relationResult, .coherentSource, .coupling,
          .interpretationCalculation, .futureAssessment]
        premises .futureAssessment .futureTheoryAssessment
          (by simp) (by rfl)
      have selectedSourceCoupling :
          context.framework.SourceDissipativeCouplingSetup :=
        ⟨selectedRelation.1.1.2.2.2.2.1, selectedCoupling.1,
          selectedCoupling.2⟩
      exact atomClaim context .interpretationResult
        .interpretationAndScopeResult (by rfl)
        (context.framework
          |>.coherence_interpretation_does_not_complete_future_irreversibility_theory
            selectedRelation selectedCoherent selectedSourceCoupling
              selectedCalculation selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalizedNoiseDissipation, .equilibriumFluctuation,
          .perturbativeDissipation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact relationCertificate
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .interpretationScope interpretationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (dissipationSetup : context.framework.DissipationSetup)
    (dissipationCalculation :
      context.framework.PerturbativeDissipationCalculation)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.generalSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (noForce :
      context.framework.noAppliedForceAt
        context.framework.generalSystem context.framework.selectedForce
          context.framework.equilibriumRegime)
    (force :
      context.framework.generalizedForceFor
        context.framework.selectedForce context.framework.generalSystem)
    (fluctuationCalculation :
      context.framework.EquilibriumFluctuationCalculation)
    (relationCalculation : context.framework.GeneralizedRelationCalculation)
    (brownianValid :
      context.framework.validity.validAt
        context.framework.brownianSystem context.framework.equilibriumRegime)
    (brownianEquilibrium :
      context.framework.equilibriumAt
        context.framework.brownianSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (drag :
      context.framework.viscousDragPresentAt
        context.framework.brownianSystem context.framework.frictionValue
          context.framework.equilibriumRegime)
    (brownianCalculation :
      context.framework.BrownianApplicationCalculation)
    (vacuumValid :
      context.framework.validity.validAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (dipoleRadiates :
      context.framework.electricDipoleRadiatesAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (vacuumCalculation : context.framework.VacuumRadiationCalculation)
    (acousticValid :
      context.framework.validity.validAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (acousticRadiates :
      context.framework.acousticSphereRadiatesAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (acousticCalculation : context.framework.AcousticApplicationCalculation)
    (coherent : context.framework.CoherentPeriodicSourceSetup)
    (sourceProvidesForce :
      context.framework.sourceProvidesPeriodicForceTo
        context.framework.sourceSystem context.framework.generalSystem
          context.framework.selectedForce)
    (coupled :
      context.framework.sourceLaterCoupledToDissipativeSystem
        context.framework.sourceSystem context.framework.generalSystem)
    (interpretationCalculation :
      context.framework.CoherenceInterpretationCalculation)
    (scope : context.framework.FutureTheoryAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have dissipationCertificate :=
    perturbative_dissipation_route_is_semantically_realized
      context dissipationSetup dissipationCalculation
  have fluctuationCertificate :=
    equilibrium_fluctuation_route_is_semantically_realized
      context dissipationCertificate equilibrium noForce force
        fluctuationCalculation
  have relationCertificate :=
    generalized_noise_dissipation_route_is_semantically_realized
      context dissipationCertificate fluctuationCertificate
        relationCalculation
  have brownianCertificate :=
    brownian_motion_route_is_semantically_realized
      context dissipationCertificate fluctuationCertificate
        relationCertificate brownianValid brownianEquilibrium drag
          brownianCalculation
  have vacuumCertificate :=
    vacuum_radiation_route_is_semantically_realized
      context dissipationCertificate fluctuationCertificate
        relationCertificate vacuumValid dipoleRadiates vacuumCalculation
  have acousticCertificate :=
    acoustic_pressure_route_is_semantically_realized
      context dissipationCertificate fluctuationCertificate
        relationCertificate acousticValid acousticRadiates acousticCalculation
  have interpretationCertificate :=
    interpretation_scope_route_is_semantically_realized
      context dissipationCertificate fluctuationCertificate
        relationCertificate coherent sourceProvidesForce coupled
          interpretationCalculation scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.perturbativeDissipation, .equilibriumFluctuation,
      .generalizedNoiseDissipation, .brownianMotion, .vacuumRadiation,
      .acousticPressure, .interpretationScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dissipationCertificate
  · exact fluctuationCertificate
  · exact relationCertificate
  · exact brownianCertificate
  · exact vacuumCertificate
  · exact acousticCertificate
  · exact interpretationCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (dissipationSetup : context.framework.DissipationSetup)
    (dissipationCalculation :
      context.framework.PerturbativeDissipationCalculation)
    (equilibrium :
      context.framework.equilibriumAt
        context.framework.generalSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (noForce :
      context.framework.noAppliedForceAt
        context.framework.generalSystem context.framework.selectedForce
          context.framework.equilibriumRegime)
    (force :
      context.framework.generalizedForceFor
        context.framework.selectedForce context.framework.generalSystem)
    (fluctuationCalculation :
      context.framework.EquilibriumFluctuationCalculation)
    (relationCalculation : context.framework.GeneralizedRelationCalculation)
    (brownianValid :
      context.framework.validity.validAt
        context.framework.brownianSystem context.framework.equilibriumRegime)
    (brownianEquilibrium :
      context.framework.equilibriumAt
        context.framework.brownianSystem context.framework.selectedTemperature
          context.framework.equilibriumRegime)
    (drag :
      context.framework.viscousDragPresentAt
        context.framework.brownianSystem context.framework.frictionValue
          context.framework.equilibriumRegime)
    (brownianCalculation :
      context.framework.BrownianApplicationCalculation)
    (vacuumValid :
      context.framework.validity.validAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (dipoleRadiates :
      context.framework.electricDipoleRadiatesAt
        context.framework.dipoleRadiationSystem
          context.framework.equilibriumRegime)
    (vacuumCalculation : context.framework.VacuumRadiationCalculation)
    (acousticValid :
      context.framework.validity.validAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (acousticRadiates :
      context.framework.acousticSphereRadiatesAt
        context.framework.acousticRadiationSystem
          context.framework.equilibriumRegime)
    (acousticCalculation : context.framework.AcousticApplicationCalculation)
    (coherent : context.framework.CoherentPeriodicSourceSetup)
    (sourceProvidesForce :
      context.framework.sourceProvidesPeriodicForceTo
        context.framework.sourceSystem context.framework.generalSystem
          context.framework.selectedForce)
    (coupled :
      context.framework.sourceLaterCoupledToDissipativeSystem
        context.framework.sourceSystem context.framework.generalSystem)
    (interpretationCalculation :
      context.framework.CoherenceInterpretationCalculation)
    (scope : context.framework.FutureTheoryAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context dissipationSetup
    dissipationCalculation equilibrium noForce force fluctuationCalculation
      relationCalculation brownianValid brownianEquilibrium drag
        brownianCalculation vacuumValid dipoleRadiates vacuumCalculation
          acousticValid acousticRadiates acousticCalculation coherent
            sourceProvidesForce coupled interpretationCalculation scope

end SemanticContext

end PhysicsLogic.Papers.CallenWelton1951
