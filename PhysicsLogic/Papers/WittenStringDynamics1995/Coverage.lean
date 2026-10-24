import PhysicsLogic.Papers.WittenStringDynamics1995
import PhysicsLogic.Papers.WittenStringDynamics1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Witten 1995

Every source-map atom has proposition-valued paper semantics, and every route
is realized by applying independent contracts to certified predecessor output.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenStringDynamics1995

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom -> Prop
  | .iibSetup => context.framework.TypeIIBDualitySetup
  | .iibConjecture => context.framework.TypeIIBDualityConjecture
  | .iibCalculation => context.framework.TypeIIBDualityCalculation
  | .iibResult => context.framework.ConditionalTypeIIBAndUDuality
  | .rrChargeSetup => context.framework.RRTowerSetup
  | .rrSeedAssumption => context.framework.RRSeedExistenceAssumption
  | .rrChargeCalculation => context.framework.RRChargeQuantizationCalculation
  | .rrCompletionExpectation => context.framework.RRAllChargeTowerExpectation
  | .rrChargeResult => context.framework.EstablishedRRChargeProvenance
  | .rrTowerCalculation => context.framework.RRTowerCalculation
  | .rrTowerResult => context.framework.EstablishedRRTower
  | .rrTowerFormulaPackage =>
      context.framework.SelectedRRBPSMassFormulaPackageAt
  | .spectrumCalculation => context.framework.StrongCouplingSpectrumCalculation
  | .spectrumInterpretation =>
      context.framework.StrongCouplingSpectrumInterpretation
  | .spectrumResult =>
      context.framework.EstablishedStrongCouplingSpectrumAssessment
  | .kaluzaKleinLocalSetup =>
      context.framework.KaluzaKleinIdentificationLocalSetup
  | .kaluzaKleinCalculation =>
      context.framework.KaluzaKleinTowerMatchingCalculation
  | .kaluzaKleinInterpretation =>
      context.framework.KaluzaKleinOriginInterpretation
  | .kaluzaKleinResult =>
      context.framework.SupportedElevenDimensionalTowerOrigin
  | .radiusLocalSetup => context.framework.RadiusCalculationLocalSetup
  | .radiusCalculation => context.framework.RadiusAndMassCalculation
  | .radiusInterpretation =>
      context.framework.StrongCouplingDecompactificationInterpretation
  | .radiusResult => context.framework.ConditionalTypeIIAStrongCouplingLimit
  | .lowerUDualityLocalSetup =>
      context.framework.LowerDimensionalUDualityLocalSetup
  | .lowerDynamicsAssumption =>
      context.framework.LowerDimensionalDynamicsAssumption
  | .lowerUDualityCalculation =>
      context.framework.LowerDimensionalUDualityCalculation
  | .lowerUDualityResult =>
      context.framework.EstablishedLowerDimensionalUDualityFramework
  | .infinityCalculation => context.framework.ModuliInfinityCalculation
  | .infinityResult => context.framework.EstablishedModuliInfinityReduction
  | .sevenTypeIICalculation =>
      context.framework.SevenDimensionalTypeIICalculation
  | .sevenTypeIIResult =>
      context.framework.EstablishedSevenDimensionalTypeIIClassification
  | .partiallySaturatedLocalSetup =>
      context.framework.PartiallySaturatedStatesLocalSetup
  | .partiallySaturatedCalculation =>
      context.framework.PartiallySaturatedStatesCalculation
  | .partiallySaturatedResult =>
      context.framework.EstablishedPartiallySaturatedStatesAssessment
  | .generalTypeIICalculation =>
      context.framework.LowerDimensionalTypeIICalculation
  | .generalTypeIIResult => context.framework.ClassifiedTypeIIDegenerations
  | .heteroticPuzzleSetup => context.framework.HeteroticFivePuzzleSetup
  | .heteroticPuzzleCalculation =>
      context.framework.HeteroticFivePuzzleCalculation
  | .heteroticPuzzleAssessment =>
      context.framework.HeteroticFivePuzzleAssessment
  | .heteroticPuzzleResult => context.framework.EstablishedHeteroticFivePuzzle
  | .sixDualitySetup => context.framework.SixDimensionalDualitySetup
  | .sixDualityConjecture => context.framework.SixDimensionalDualityConjecture
  | .sixDualityCalculation =>
      context.framework.SixDimensionalDualityCalculation
  | .sixDualityResult =>
      context.framework.ConditionalSixDimensionalStringDuality
  | .fiveScalingLocalSetup => context.framework.HeteroticFiveScalingLocalSetup
  | .fiveScalingCalculation =>
      context.framework.HeteroticFiveScalingCalculation
  | .fiveScalingResult => context.framework.ConditionalHeteroticFiveScaling
  | .fiveStateLocalSetup =>
      context.framework.HeteroticFiveStateMatchingLocalSetup
  | .fiveStateCalculation =>
      context.framework.HeteroticFiveStateMatchingCalculation
  | .fiveStateResult => context.framework.EstablishedHeteroticFiveStateMatch
  | .fiveResolutionInterpretation =>
      context.framework.HeteroticFiveResolutionInterpretation
  | .fiveResolutionResult =>
      context.framework.ConditionalHeteroticFiveResolution
  | .fourSDualityLocalSetup =>
      context.framework.FourDimensionalSDualityLocalSetup
  | .fourSDualityCalculation =>
      context.framework.FourDimensionalSDualityCalculation
  | .fourSDualityResult =>
      context.framework.ConditionalFourDimensionalSDuality
  | .gaugeLocalSetup => context.framework.EnhancedGaugeSymmetryLocalSetup
  | .gaugeCalculation => context.framework.EnhancedGaugeSymmetryCalculation
  | .gaugeLimitOrder =>
      ¬context.framework.weakCouplingAndOrbifoldLimitsCommute .typeIIAOnK3
  | .gaugeMechanismOpen =>
      ¬context.framework.masslessChargedStateMechanismEstablished .ade
  | .gaugeResult => context.framework.QualifiedEnhancedGaugeSymmetryMatch
  | .sevenProposalSetup => context.framework.HeteroticSevenProposalSetup
  | .sevenActionCalculation => context.framework.HeteroticSevenActionCalculation
  | .sevenProposalResult => context.framework.ConditionalHeteroticSevenProposal
  | .sevenLimitLocalSetup => context.framework.HeteroticSevenLimitLocalSetup
  | .scaledK3Assumption =>
      context.framework.ScaledK3StrongCouplingApplicabilityAssumption
  | .sevenLimitCalculation => context.framework.HeteroticSevenCalculation
  | .sevenLimitResult => context.framework.ConditionalHeteroticSevenLimit
  | .typeISetup => context.framework.HeteroticTypeISetup
  | .typeIConjecture => context.framework.HeteroticTypeIConjecture
  | .typeICalculation => context.framework.HeteroticTypeICalculation
  | .typeISpinorOpen =>
      ¬context.framework.typeISpinorStatesAccountedFor .typeI
  | .typeIE8Open =>
      ¬context.framework.e8xE8TenDimensionalDualIdentified .e8xE8Heterotic
  | .typeIResult => context.framework.QualifiedHeteroticTypeIProposal
  | .scopeAssessment => context.framework.EstablishedScopeAssessment
  | .completeResult => context.framework.CompleteResult

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The checked RR-tower result retains the selected BPS mass formula package
before the source map projects it as a distinct route output.
-/
theorem rr_tower_result_atom_retains_selected_bps_mass_formula_package
    (context : SemanticContext)
    (tower : context.interpretAtom .rrTowerResult) :
    context.framework.SelectedRRBPSMassFormulaPackageAt := by
  change context.framework.EstablishedRRTower at tower
  exact context.framework.rr_tower_retains_selected_bps_mass_formulae tower

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext)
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

private theorem certifyRoute
    (context : SemanticContext)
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

theorem type_iib_duality_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.TypeIIBDualitySetup)
    (conjecture : context.framework.TypeIIBDualityConjecture)
    (calculation : context.framework.TypeIIBDualityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typeIIBDuality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom iibRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIIBSetup, .assumeIIBConjecture,
        .supplyIIBCalculation, .deriveIIBResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateIIBSetup
        .iibSetup .iibSetup (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context .assumeIIBConjecture
        .iibConjecture .iibConjecture
          (by native_decide) (by native_decide) conjecture
    · exact certifyPremiseFreeAtomStep context .supplyIIBCalculation
        .iibCalculation .iibCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveIIBResult
        [.iibSetup, .iibConjecture, .iibCalculation]
          .iibResult .iibResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.conjectured_type_iib_sl2z_and_t_duality_generate_conditional_u_duality
                  (atomOfPremise context premises .iibSetup
                    .iibSetup (by simp) (by native_decide))
                  (atomOfPremise context premises .iibConjecture
                    .iibConjecture (by simp) (by native_decide))
                  (atomOfPremise context premises .iibCalculation
                    .iibCalculation (by simp) (by native_decide))
  exact certifyIndependentRoute context .typeIIBDuality iibRoute
    (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem ramond_ramond_charge_provenance_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.RRTowerSetup)
    (seed : context.framework.RRSeedExistenceAssumption)
    (calculation : context.framework.RRChargeQuantizationCalculation)
    (completion : context.framework.RRAllChargeTowerExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ramondRamondChargeProvenance := by
  have stepsSound :
      argument.StepsSound context.interpretAtom rrChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRRChargeSetup, .assumeRRSeed,
        .supplyRRChargeCalculation, .retainRRCompletionExpectation,
        .deriveRRChargeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRRChargeSetup
        .rrChargeSetup .rrChargeSetup
          (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context .assumeRRSeed
        .rrSeedAssumption .rrSeedAssumption
          (by native_decide) (by native_decide) seed
    · exact certifyPremiseFreeAtomStep context .supplyRRChargeCalculation
        .rrChargeCalculation .rrChargeCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context
        .retainRRCompletionExpectation .rrCompletionExpectation
          .rrCompletionExpectation
            (by native_decide) (by native_decide) completion
    · exact certifyPremiseAwareStep context .deriveRRChargeResult
        [.rrChargeSetup, .rrSeedAssumption,
          .rrChargeCalculation, .rrCompletionExpectation]
          .rrChargeResult .rrChargeResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.dilaton_independence_and_black_hole_expectation_establish_rr_charge_provenance
                  (atomOfPremise context premises .rrChargeSetup
                    .rrChargeSetup (by simp) (by native_decide))
                  (atomOfPremise context premises .rrSeedAssumption
                    .rrSeedAssumption (by simp) (by native_decide))
                  (atomOfPremise context premises .rrChargeCalculation
                    .rrChargeCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .rrCompletionExpectation
                    .rrCompletionExpectation (by simp) (by native_decide))
  exact
    certifyIndependentRoute context .ramondRamondChargeProvenance
      rrChargeRoute (by rfl) rfl stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem ramond_ramond_tower_route_is_semantically_realized
    (context : SemanticContext)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (calculation : context.framework.RRTowerCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ramondRamondTower := by
  have stepsSound :
      argument.StepsSound context.interpretAtom rrTowerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRRTowerCalculation, .deriveRRTowerResult,
        .retainRRTowerFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyRRTowerCalculation
        .rrTowerCalculation .rrTowerCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveRRTowerResult
        [.rrChargeResult, .rrTowerCalculation]
          .rrTowerResult .rrTowerResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.assumed_rr_bps_states_and_protected_mass_formula_supply_the_tower
                  (atomOfPremise context premises .rrChargeResult
                    .rrChargeResult (by simp) (by native_decide))
                  (atomOfPremise context premises .rrTowerCalculation
                    .rrTowerCalculation (by simp) (by native_decide))
    · exact certifyPremiseAwareStep context .retainRRTowerFormulaPackage
        [.rrTowerResult] .rrTowerFormulaPackage .rrTowerFormulaPackage
          (by native_decide) (by native_decide) fun premises =>
            rr_tower_result_atom_retains_selected_bps_mass_formula_package
              context
              (atomOfPremise context premises .rrTowerResult
                .rrTowerResult (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rrTowerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact chargeCertificate
  exact certifyRoute context .ramondRamondTower rrTowerRoute
    (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem strong_coupling_spectrum_route_is_semantically_realized
    (context : SemanticContext)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (calculation : context.framework.StrongCouplingSpectrumCalculation)
    (interpretation :
      context.framework.StrongCouplingSpectrumInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingSpectrum := by
  have stepsSound :
      argument.StepsSound context.interpretAtom spectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySpectrumCalculation, .supplySpectrumInterpretation,
        .deriveSpectrumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplySpectrumCalculation
        .spectrumCalculation .spectrumCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplySpectrumInterpretation .spectrumInterpretation
          .spectrumInterpretation
            (by native_decide) (by native_decide) interpretation
    · exact certifyPremiseAwareStep context .deriveSpectrumResult
        [.rrTowerResult, .spectrumCalculation, .spectrumInterpretation]
          .spectrumResult .spectrumResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.protected_tower_yields_sparse_spin_two_strong_coupling_spectrum
                  (atomOfPremise context premises .rrTowerResult
                    .rrTowerResult (by simp) (by native_decide))
                  (atomOfPremise context premises .spectrumCalculation
                    .spectrumCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .spectrumInterpretation
                    .spectrumInterpretation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.ramondRamondTower, .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact towerCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .strongCouplingSpectrum spectrumRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem kaluza_klein_identification_route_is_semantically_realized
    (context : SemanticContext)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (localSetup : context.framework.KaluzaKleinIdentificationLocalSetup)
    (calculation : context.framework.KaluzaKleinTowerMatchingCalculation)
    (interpretation : context.framework.KaluzaKleinOriginInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kaluzaKleinIdentification := by
  have stepsSound :
      argument.StepsSound context.interpretAtom kaluzaKleinRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKaluzaKleinLocalSetup, .supplyKaluzaKleinCalculation,
        .supplyKaluzaKleinInterpretation, .deriveKaluzaKleinResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateKaluzaKleinLocalSetup .kaluzaKleinLocalSetup
          .kaluzaKleinLocalSetup
            (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyKaluzaKleinCalculation .kaluzaKleinCalculation
          .kaluzaKleinCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context
        .supplyKaluzaKleinInterpretation .kaluzaKleinInterpretation
          .kaluzaKleinInterpretation
            (by native_decide) (by native_decide) interpretation
    · exact certifyPremiseAwareStep context .deriveKaluzaKleinResult
        [.rrTowerResult, .spectrumResult, .kaluzaKleinLocalSetup,
          .kaluzaKleinCalculation, .kaluzaKleinInterpretation]
          .kaluzaKleinResult .kaluzaKleinResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.sparse_rr_tower_supports_eleven_dimensional_origin_only_through_identification
                  ⟨atomOfPremise context premises .rrTowerResult
                      .rrTowerResult (by simp) (by native_decide),
                    atomOfPremise context premises .spectrumResult
                      .spectrumResult (by simp) (by native_decide),
                    atomOfPremise context premises .kaluzaKleinLocalSetup
                      .kaluzaKleinLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .kaluzaKleinCalculation
                    .kaluzaKleinCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .kaluzaKleinInterpretation
                    .kaluzaKleinInterpretation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kaluzaKleinRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.ramondRamondTower, .strongCouplingSpectrum,
        .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .kaluzaKleinIdentification
      kaluzaKleinRoute (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem strong_coupling_radius_route_is_semantically_realized
    (context : SemanticContext)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (localSetup : context.framework.RadiusCalculationLocalSetup)
    (calculation : context.framework.RadiusAndMassCalculation)
    (interpretation :
      context.framework.StrongCouplingDecompactificationInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingRadius := by
  have stepsSound :
      argument.StepsSound context.interpretAtom radiusRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRadiusLocalSetup, .supplyRadiusCalculation,
        .supplyRadiusInterpretation, .deriveRadiusResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRadiusLocalSetup
        .radiusLocalSetup .radiusLocalSetup
          (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context .supplyRadiusCalculation
        .radiusCalculation .radiusCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context .supplyRadiusInterpretation
        .radiusInterpretation .radiusInterpretation
          (by native_decide) (by native_decide) interpretation
    · exact certifyPremiseAwareStep context .deriveRadiusResult
        [.kaluzaKleinResult, .radiusLocalSetup,
          .radiusCalculation, .radiusInterpretation]
          .radiusResult .radiusResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.weyl_reduction_and_radius_scaling_conditionally_establish_decompactification
                  ⟨atomOfPremise context premises .kaluzaKleinResult
                      .kaluzaKleinResult (by simp) (by native_decide),
                    atomOfPremise context premises .radiusLocalSetup
                      .radiusLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .radiusCalculation
                    .radiusCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .radiusInterpretation
                    .radiusInterpretation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds radiusRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kaluzaKleinIdentification, .ramondRamondTower,
        .strongCouplingSpectrum, .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact certifyRoute context .strongCouplingRadius radiusRoute
    (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem lower_dimensional_u_duality_route_is_semantically_realized
    (context : SemanticContext)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (localSetup : context.framework.LowerDimensionalUDualityLocalSetup)
    (dynamics : context.framework.LowerDimensionalDynamicsAssumption)
    (calculation : context.framework.LowerDimensionalUDualityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerDimensionalUDuality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom lowerUDualityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowerUDualityLocalSetup, .assumeLowerDynamics,
        .supplyLowerUDualityCalculation, .deriveLowerUDualityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateLowerUDualityLocalSetup .lowerUDualityLocalSetup
          .lowerUDualityLocalSetup
            (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context .assumeLowerDynamics
        .lowerDynamicsAssumption .lowerDynamicsAssumption
          (by native_decide) (by native_decide) dynamics
    · exact certifyPremiseFreeAtomStep context
        .supplyLowerUDualityCalculation .lowerUDualityCalculation
          .lowerUDualityCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveLowerUDualityResult
        [.iibResult, .radiusResult, .lowerUDualityLocalSetup,
          .lowerDynamicsAssumption, .lowerUDualityCalculation]
          .lowerUDualityResult .lowerUDualityResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.u_duality_and_bps_mass_formula_establish_lower_dimensional_framework
                  ⟨atomOfPremise context premises .iibResult
                      .iibResult (by simp) (by native_decide),
                    atomOfPremise context premises .radiusResult
                      .radiusResult (by simp) (by native_decide),
                    atomOfPremise context premises .lowerUDualityLocalSetup
                      .lowerUDualityLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .lowerDynamicsAssumption
                    .lowerDynamicsAssumption (by simp) (by native_decide))
                  (atomOfPremise context premises .lowerUDualityCalculation
                    .lowerUDualityCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lowerUDualityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.typeIIBDuality, .strongCouplingRadius,
        .kaluzaKleinIdentification, .ramondRamondTower,
        .strongCouplingSpectrum, .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iibCertificate
    · exact radiusCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .lowerDimensionalUDuality
      lowerUDualityRoute (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem moduli_infinity_reduction_route_is_semantically_realized
    (context : SemanticContext)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (calculation : context.framework.ModuliInfinityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .moduliInfinityReduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom infinityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyInfinityCalculation, .deriveInfinityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyInfinityCalculation
        .infinityCalculation .infinityCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveInfinityResult
        [.lowerUDualityResult, .infinityCalculation]
          .infinityResult .infinityResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.maximally_split_reduction_makes_ns_ns_boundaries_exhaustive
                  (atomOfPremise context premises .lowerUDualityResult
                    .lowerUDualityResult (by simp) (by native_decide))
                  (atomOfPremise context premises .infinityCalculation
                    .infinityCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds infinityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowerDimensionalUDuality, .typeIIBDuality,
        .strongCouplingRadius, .kaluzaKleinIdentification,
        .ramondRamondTower, .strongCouplingSpectrum,
        .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lowerCertificate
    · exact iibCertificate
    · exact radiusCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .moduliInfinityReduction infinityRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem seven_dimensional_type_ii_route_is_semantically_realized
    (context : SemanticContext)
    (infinityCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .moduliInfinityReduction)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (calculation : context.framework.SevenDimensionalTypeIICalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sevenDimensionalTypeII := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sevenTypeIIRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySevenTypeIICalculation, .deriveSevenTypeIIResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplySevenTypeIICalculation .sevenTypeIICalculation
          .sevenTypeIICalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveSevenTypeIIResult
        [.infinityResult, .sevenTypeIICalculation]
          .sevenTypeIIResult .sevenTypeIIResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.sl5_weight_analysis_yields_two_maximal_and_two_partial_limits
                  (atomOfPremise context premises .infinityResult
                    .infinityResult (by simp) (by native_decide))
                  (atomOfPremise context premises .sevenTypeIICalculation
                    .sevenTypeIICalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sevenTypeIIRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.moduliInfinityReduction, .lowerDimensionalUDuality,
        .typeIIBDuality, .strongCouplingRadius,
        .kaluzaKleinIdentification, .ramondRamondTower,
        .strongCouplingSpectrum, .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact infinityCertificate
    · exact lowerCertificate
    · exact iibCertificate
    · exact radiusCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .sevenDimensionalTypeII sevenTypeIIRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem partially_saturated_states_route_is_semantically_realized
    (context : SemanticContext)
    (sevenCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sevenDimensionalTypeII)
    (infinityCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .moduliInfinityReduction)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (localSetup : context.framework.PartiallySaturatedStatesLocalSetup)
    (calculation : context.framework.PartiallySaturatedStatesCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partiallySaturatedStates := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        partiallySaturatedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePartiallySaturatedLocalSetup,
        .supplyPartiallySaturatedCalculation,
        .derivePartiallySaturatedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .statePartiallySaturatedLocalSetup .partiallySaturatedLocalSetup
          .partiallySaturatedLocalSetup
            (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyPartiallySaturatedCalculation .partiallySaturatedCalculation
          .partiallySaturatedCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .derivePartiallySaturatedResult
        [.sevenTypeIIResult, .partiallySaturatedLocalSetup,
          .partiallySaturatedCalculation] .partiallySaturatedResult
          .partiallySaturatedResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.half_bps_states_remain_stringy_but_decouple_in_the_eleven_dimensional_limit
                  ⟨atomOfPremise context premises .sevenTypeIIResult
                      .sevenTypeIIResult (by simp) (by native_decide),
                    atomOfPremise context premises
                      .partiallySaturatedLocalSetup
                        .partiallySaturatedLocalSetup
                          (by simp) (by native_decide)⟩
                  (atomOfPremise context premises
                    .partiallySaturatedCalculation
                      .partiallySaturatedCalculation
                        (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds partiallySaturatedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sevenDimensionalTypeII, .moduliInfinityReduction,
        .lowerDimensionalUDuality, .typeIIBDuality,
        .strongCouplingRadius, .kaluzaKleinIdentification,
        .ramondRamondTower, .strongCouplingSpectrum,
        .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sevenCertificate
    · exact infinityCertificate
    · exact lowerCertificate
    · exact iibCertificate
    · exact radiusCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .partiallySaturatedStates
      partiallySaturatedRoute (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem lower_dimensional_type_ii_route_is_semantically_realized
    (context : SemanticContext)
    (infinityCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .moduliInfinityReduction)
    (sevenCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sevenDimensionalTypeII)
    (partiallySaturatedCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .partiallySaturatedStates)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (calculation : context.framework.LowerDimensionalTypeIICalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowerDimensionalTypeII := by
  have stepsSound :
      argument.StepsSound context.interpretAtom generalTypeIIRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyGeneralTypeIICalculation, .deriveGeneralTypeIIResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyGeneralTypeIICalculation .generalTypeIICalculation
          .generalTypeIICalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveGeneralTypeIIResult
        [.infinityResult, .sevenTypeIIResult,
          .partiallySaturatedResult, .generalTypeIICalculation]
          .generalTypeIIResult .generalTypeIIResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.u_duality_and_bps_masses_classify_maximal_type_ii_degenerations
                  ⟨atomOfPremise context premises .infinityResult
                      .infinityResult (by simp) (by native_decide),
                    atomOfPremise context premises .sevenTypeIIResult
                      .sevenTypeIIResult (by simp) (by native_decide),
                    atomOfPremise context premises .partiallySaturatedResult
                      .partiallySaturatedResult
                        (by simp) (by native_decide)⟩
                  (atomOfPremise context premises
                    .generalTypeIICalculation .generalTypeIICalculation
                      (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalTypeIIRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.moduliInfinityReduction, .sevenDimensionalTypeII,
        .partiallySaturatedStates, .lowerDimensionalUDuality,
        .typeIIBDuality, .strongCouplingRadius,
        .kaluzaKleinIdentification, .ramondRamondTower,
        .strongCouplingSpectrum, .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact infinityCertificate
    · exact sevenCertificate
    · exact partiallySaturatedCertificate
    · exact lowerCertificate
    · exact iibCertificate
    · exact radiusCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact
    certifyRoute context .lowerDimensionalTypeII
      generalTypeIIRoute (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_five_puzzle_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.HeteroticFivePuzzleSetup)
    (calculation : context.framework.HeteroticFivePuzzleCalculation)
    (assessment : context.framework.HeteroticFivePuzzleAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFivePuzzle := by
  have stepsSound :
      argument.StepsSound context.interpretAtom heteroticPuzzleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHeteroticPuzzleSetup, .supplyHeteroticPuzzleCalculation,
        .assessHeteroticPuzzle, .deriveHeteroticPuzzleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHeteroticPuzzleSetup
        .heteroticPuzzleSetup .heteroticPuzzleSetup
          (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyHeteroticPuzzleCalculation .heteroticPuzzleCalculation
          .heteroticPuzzleCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context .assessHeteroticPuzzle
        .heteroticPuzzleAssessment .heteroticPuzzleAssessment
          (by native_decide) (by native_decide) assessment
    · exact certifyPremiseAwareStep context .deriveHeteroticPuzzleResult
        [.heteroticPuzzleSetup, .heteroticPuzzleCalculation,
          .heteroticPuzzleAssessment] .heteroticPuzzleResult
          .heteroticPuzzleResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.central_charge_formula_exposes_but_does_not_solve_the_heterotic_puzzle
                  (atomOfPremise context premises .heteroticPuzzleSetup
                    .heteroticPuzzleSetup (by simp) (by native_decide))
                  (atomOfPremise context premises .heteroticPuzzleCalculation
                    .heteroticPuzzleCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .heteroticPuzzleAssessment
                    .heteroticPuzzleAssessment (by simp) (by native_decide))
  exact certifyIndependentRoute context .heteroticFivePuzzle
    heteroticPuzzleRoute (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem six_dimensional_string_duality_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.SixDimensionalDualitySetup)
    (conjecture : context.framework.SixDimensionalDualityConjecture)
    (calculation : context.framework.SixDimensionalDualityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sixDimensionalStringDuality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sixDualityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSixDualitySetup, .assumeSixDualityConjecture,
        .supplySixDualityCalculation, .deriveSixDualityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSixDualitySetup
        .sixDualitySetup .sixDualitySetup
          (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context
        .assumeSixDualityConjecture .sixDualityConjecture
          .sixDualityConjecture
            (by native_decide) (by native_decide) conjecture
    · exact certifyPremiseFreeAtomStep context
        .supplySixDualityCalculation .sixDualityCalculation
          .sixDualityCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveSixDualityResult
        [.sixDualitySetup, .sixDualityConjecture, .sixDualityCalculation]
          .sixDualityResult .sixDualityResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.low_energy_map_supports_but_does_not_prove_string_string_duality
                  (atomOfPremise context premises .sixDualitySetup
                    .sixDualitySetup (by simp) (by native_decide))
                  (atomOfPremise context premises .sixDualityConjecture
                    .sixDualityConjecture (by simp) (by native_decide))
                  (atomOfPremise context premises .sixDualityCalculation
                    .sixDualityCalculation (by simp) (by native_decide))
  exact certifyIndependentRoute context .sixDimensionalStringDuality
    sixDualityRoute (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_five_scaling_route_is_semantically_realized
    (context : SemanticContext)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFivePuzzle)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (localSetup : context.framework.HeteroticFiveScalingLocalSetup)
    (calculation : context.framework.HeteroticFiveScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveScaling := by
  have stepsSound :
      argument.StepsSound context.interpretAtom fiveScalingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiveScalingLocalSetup, .supplyFiveScalingCalculation,
        .deriveFiveScalingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateFiveScalingLocalSetup .fiveScalingLocalSetup
          .fiveScalingLocalSetup
            (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyFiveScalingCalculation .fiveScalingCalculation
          .fiveScalingCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveFiveScalingResult
        [.heteroticPuzzleResult, .sixDualityResult,
          .fiveScalingLocalSetup, .fiveScalingCalculation]
          .fiveScalingResult .fiveScalingResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.six_dimensional_duality_and_t_duality_yield_large_type_iib_circle
                  ⟨atomOfPremise context premises .sixDualityResult
                      .sixDualityResult (by simp) (by native_decide),
                    atomOfPremise context premises .heteroticPuzzleResult
                      .heteroticPuzzleResult (by simp) (by native_decide),
                    atomOfPremise context premises .fiveScalingLocalSetup
                      .fiveScalingLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .fiveScalingCalculation
                    .fiveScalingCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fiveScalingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.heteroticFivePuzzle, .sixDimensionalStringDuality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact puzzleCertificate
    · exact sixCertificate
  exact certifyRoute context .heteroticFiveScaling
    fiveScalingRoute (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_five_state_matching_route_is_semantically_realized
    (context : SemanticContext)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveScaling)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFivePuzzle)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (localSetup : context.framework.HeteroticFiveStateMatchingLocalSetup)
    (calculation : context.framework.HeteroticFiveStateMatchingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveStateMatching := by
  have stepsSound :
      argument.StepsSound context.interpretAtom fiveStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiveStateLocalSetup, .supplyFiveStateCalculation,
        .deriveFiveStateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFiveStateLocalSetup
        .fiveStateLocalSetup .fiveStateLocalSetup
          (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context .supplyFiveStateCalculation
        .fiveStateCalculation .fiveStateCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveFiveStateResult
        [.fiveScalingResult, .fiveStateLocalSetup, .fiveStateCalculation]
          .fiveStateResult .fiveStateResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.three_charge_sectors_match_with_instanton_and_winding_exchanged
                  ⟨atomOfPremise context premises .fiveScalingResult
                      .fiveScalingResult (by simp) (by native_decide),
                    atomOfPremise context premises .fiveStateLocalSetup
                      .fiveStateLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .fiveStateCalculation
                    .fiveStateCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fiveStateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.heteroticFiveScaling, .heteroticFivePuzzle,
        .sixDimensionalStringDuality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact scalingCertificate
    · exact puzzleCertificate
    · exact sixCertificate
  exact certifyRoute context .heteroticFiveStateMatching
    fiveStateRoute (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_five_resolution_route_is_semantically_realized
    (context : SemanticContext)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveScaling)
    (stateCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveStateMatching)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFivePuzzle)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (interpretation : context.framework.HeteroticFiveResolutionInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticFiveResolution := by
  have stepsSound :
      argument.StepsSound context.interpretAtom fiveResolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyFiveResolutionInterpretation, .deriveFiveResolutionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyFiveResolutionInterpretation .fiveResolutionInterpretation
          .fiveResolutionInterpretation
            (by native_decide) (by native_decide) interpretation
    · exact certifyPremiseAwareStep context .deriveFiveResolutionResult
        [.fiveScalingResult, .fiveStateResult,
          .fiveResolutionInterpretation] .fiveResolutionResult
          .fiveResolutionResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.six_dimensional_duality_and_t_duality_resolve_the_five_dimensional_limit
                  (atomOfPremise context premises .fiveScalingResult
                    .fiveScalingResult (by simp) (by native_decide))
                  (atomOfPremise context premises .fiveStateResult
                    .fiveStateResult (by simp) (by native_decide))
                  (atomOfPremise context premises .fiveResolutionInterpretation
                    .fiveResolutionInterpretation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fiveResolutionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.heteroticFiveScaling, .heteroticFiveStateMatching,
        .heteroticFivePuzzle, .sixDimensionalStringDuality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact scalingCertificate
    · exact stateCertificate
    · exact puzzleCertificate
    · exact sixCertificate
  exact certifyRoute context .heteroticFiveResolution
    fiveResolutionRoute (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem four_dimensional_s_duality_route_is_semantically_realized
    (context : SemanticContext)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (localSetup : context.framework.FourDimensionalSDualityLocalSetup)
    (calculation : context.framework.FourDimensionalSDualityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalSDuality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom fourSDualityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFourSDualityLocalSetup, .supplyFourSDualityCalculation,
        .deriveFourSDualityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateFourSDualityLocalSetup .fourSDualityLocalSetup
          .fourSDualityLocalSetup
            (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyFourSDualityCalculation .fourSDualityCalculation
          .fourSDualityCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveFourSDualityResult
        [.sixDualityResult, .fourSDualityLocalSetup,
          .fourSDualityCalculation] .fourSDualityResult
          .fourSDualityResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.exchanged_s_and_t_moduli_transfer_known_t_duality_to_conditional_s_duality
                  ⟨atomOfPremise context premises .sixDualityResult
                      .sixDualityResult (by simp) (by native_decide),
                    atomOfPremise context premises .fourSDualityLocalSetup
                      .fourSDualityLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .fourSDualityCalculation
                    .fourSDualityCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fourSDualityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sixDimensionalStringDuality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact sixCertificate
  exact certifyRoute context .fourDimensionalSDuality
    fourSDualityRoute (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem enhanced_gauge_symmetry_route_is_semantically_realized
    (context : SemanticContext)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (localSetup : context.framework.EnhancedGaugeSymmetryLocalSetup)
    (calculation : context.framework.EnhancedGaugeSymmetryCalculation)
    (limitOrder :
      ¬context.framework.weakCouplingAndOrbifoldLimitsCommute .typeIIAOnK3)
    (mechanismOpen :
      ¬context.framework.masslessChargedStateMechanismEstablished .ade) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .enhancedGaugeSymmetry := by
  have stepsSound :
      argument.StepsSound context.interpretAtom gaugeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaugeLocalSetup, .supplyGaugeCalculation,
        .retainGaugeLimitOrder, .retainGaugeMechanismOpen,
        .deriveGaugeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateGaugeLocalSetup
        .gaugeLocalSetup .gaugeLocalSetup
          (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context .supplyGaugeCalculation
        .gaugeCalculation .gaugeCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context .retainGaugeLimitOrder
        .gaugeLimitOrder .gaugeLimitOrder
          (by native_decide) (by native_decide) limitOrder
    · exact certifyPremiseFreeAtomStep context .retainGaugeMechanismOpen
        .gaugeMechanismOpen .gaugeMechanismOpen
          (by native_decide) (by native_decide) mechanismOpen
    · exact certifyPremiseAwareStep context .deriveGaugeResult
        [.sixDualityResult, .gaugeLocalSetup, .gaugeCalculation,
          .gaugeLimitOrder, .gaugeMechanismOpen] .gaugeResult
          .gaugeResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.lattice_and_k3_singularity_match_retains_the_missing_state_mechanism
                  ⟨atomOfPremise context premises .sixDualityResult
                      .sixDualityResult (by simp) (by native_decide),
                    atomOfPremise context premises .gaugeLocalSetup
                      .gaugeLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .gaugeCalculation
                    .gaugeCalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .gaugeLimitOrder
                    .gaugeLimitOrder (by simp) (by native_decide))
                  (atomOfPremise context premises .gaugeMechanismOpen
                    .gaugeMechanismOpen (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sixDimensionalStringDuality]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact sixCertificate
  exact certifyRoute context .enhancedGaugeSymmetry gaugeRoute
    (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_seven_proposal_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.HeteroticSevenProposalSetup)
    (calculation : context.framework.HeteroticSevenActionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticSevenProposal := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sevenProposalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSevenProposalSetup, .supplySevenActionCalculation,
        .deriveSevenProposalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSevenProposalSetup
        .sevenProposalSetup .sevenProposalSetup
          (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context
        .supplySevenActionCalculation .sevenActionCalculation
          .sevenActionCalculation
            (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveSevenProposalResult
        [.sevenProposalSetup, .sevenActionCalculation]
          .sevenProposalResult .sevenProposalResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.moduli_and_action_scaling_support_heterotic_seven_k3_proposal
                  (atomOfPremise context premises .sevenProposalSetup
                    .sevenProposalSetup (by simp) (by native_decide))
                  (atomOfPremise context premises .sevenActionCalculation
                    .sevenActionCalculation (by simp) (by native_decide))
  exact certifyIndependentRoute context .heteroticSevenProposal
    sevenProposalRoute (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_seven_limit_route_is_semantically_realized
    (context : SemanticContext)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticSevenProposal)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (towerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (chargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (localSetup : context.framework.HeteroticSevenLimitLocalSetup)
    (applicability :
      context.framework.ScaledK3StrongCouplingApplicabilityAssumption)
    (calculation : context.framework.HeteroticSevenCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticSevenLimit := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sevenLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSevenLimitLocalSetup, .assumeScaledK3Applicability,
        .supplySevenLimitCalculation, .deriveSevenLimitResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSevenLimitLocalSetup
        .sevenLimitLocalSetup .sevenLimitLocalSetup
          (by native_decide) (by native_decide) localSetup
    · exact certifyPremiseFreeAtomStep context
        .assumeScaledK3Applicability .scaledK3Assumption
          .scaledK3Assumption
            (by native_decide) (by native_decide) applicability
    · exact certifyPremiseFreeAtomStep context .supplySevenLimitCalculation
        .sevenLimitCalculation .sevenLimitCalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseAwareStep context .deriveSevenLimitResult
        [.sixDualityResult, .radiusResult, .sevenProposalResult,
          .sevenLimitLocalSetup, .scaledK3Assumption,
          .sevenLimitCalculation] .sevenLimitResult
          .sevenLimitResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.action_reduction_and_ordered_duality_limit_support_eleven_dimensions_on_k3
                  ⟨atomOfPremise context premises .sixDualityResult
                      .sixDualityResult (by simp) (by native_decide),
                    atomOfPremise context premises .radiusResult
                      .radiusResult (by simp) (by native_decide),
                    atomOfPremise context premises .sevenProposalResult
                      .sevenProposalResult (by simp) (by native_decide),
                    atomOfPremise context premises .sevenLimitLocalSetup
                      .sevenLimitLocalSetup (by simp) (by native_decide)⟩
                  (atomOfPremise context premises .scaledK3Assumption
                    .scaledK3Assumption (by simp) (by native_decide))
                  (atomOfPremise context premises .sevenLimitCalculation
                    .sevenLimitCalculation (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sevenLimitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sixDimensionalStringDuality, .strongCouplingRadius,
        .heteroticSevenProposal, .kaluzaKleinIdentification,
        .ramondRamondTower, .strongCouplingSpectrum,
        .ramondRamondChargeProvenance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sixCertificate
    · exact radiusCertificate
    · exact proposalCertificate
    · exact originCertificate
    · exact towerCertificate
    · exact spectrumCertificate
    · exact chargeCertificate
  exact certifyRoute context .heteroticSevenLimit sevenLimitRoute
    (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem heterotic_type_i_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.HeteroticTypeISetup)
    (conjecture : context.framework.HeteroticTypeIConjecture)
    (calculation : context.framework.HeteroticTypeICalculation)
    (spinorOpen : ¬context.framework.typeISpinorStatesAccountedFor .typeI)
    (e8Open :
      ¬context.framework.e8xE8TenDimensionalDualIdentified .e8xE8Heterotic) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heteroticTypeIProposal := by
  have stepsSound :
      argument.StepsSound context.interpretAtom typeIRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTypeISetup, .assumeTypeIConjecture, .supplyTypeICalculation,
        .retainTypeISpinorOpen, .retainTypeIE8Open, .deriveTypeIResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTypeISetup
        .typeISetup .typeISetup (by native_decide) (by native_decide) setup
    · exact certifyPremiseFreeAtomStep context .assumeTypeIConjecture
        .typeIConjecture .typeIConjecture
          (by native_decide) (by native_decide) conjecture
    · exact certifyPremiseFreeAtomStep context .supplyTypeICalculation
        .typeICalculation .typeICalculation
          (by native_decide) (by native_decide) calculation
    · exact certifyPremiseFreeAtomStep context .retainTypeISpinorOpen
        .typeISpinorOpen .typeISpinorOpen
          (by native_decide) (by native_decide) spinorOpen
    · exact certifyPremiseFreeAtomStep context .retainTypeIE8Open
        .typeIE8Open .typeIE8Open
          (by native_decide) (by native_decide) e8Open
    · exact certifyPremiseAwareStep context .deriveTypeIResult
        [.typeISetup, .typeIConjecture, .typeICalculation,
          .typeISpinorOpen, .typeIE8Open] .typeIResult
          .typeIResult
            (by native_decide) (by native_decide) fun premises =>
              context.framework
                |>.action_scaling_supports_only_the_qualified_heterotic_type_i_proposal
                  (atomOfPremise context premises .typeISetup
                    .typeISetup (by simp) (by native_decide))
                  (atomOfPremise context premises .typeIConjecture
                    .typeIConjecture (by simp) (by native_decide))
                  (atomOfPremise context premises .typeICalculation
                    .typeICalculation (by simp) (by native_decide))
                  (atomOfPremise context premises .typeISpinorOpen
                    .typeISpinorOpen (by simp) (by native_decide))
                  (atomOfPremise context premises .typeIE8Open
                    .typeIE8Open (by simp) (by native_decide))
  exact certifyIndependentRoute context .heteroticTypeIProposal typeIRoute
    (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem scope_route_is_semantically_realized
    (context : SemanticContext)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.recordScopeAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .recordScopeAssessment
      .scopeAssessment .scopeAssessment
        (by native_decide) (by native_decide)
          (context.framework
            |>.paper_scope_retains_unresolved_foundations_and_dynamics scope)
  exact certifyIndependentRoute context .scope scopeRoute
    (by rfl) rfl stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (rrChargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (rrTowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (infinityCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .moduliInfinityReduction)
    (sevenTypeIICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sevenDimensionalTypeII)
    (partiallySaturatedCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .partiallySaturatedStates)
    (generalTypeIICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalTypeII)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFivePuzzle)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (fiveScalingCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveScaling)
    (fiveStateCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveStateMatching)
    (fiveResolutionCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveResolution)
    (fourCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .fourDimensionalSDuality)
    (gaugeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .enhancedGaugeSymmetry)
    (sevenProposalCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticSevenProposal)
    (sevenLimitCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticSevenLimit)
    (typeICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticTypeIProposal)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .scope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .assembleCompleteResult
      [.iibResult, .rrChargeResult, .rrTowerResult,
        .spectrumResult, .kaluzaKleinResult, .radiusResult,
        .lowerUDualityResult, .infinityResult, .sevenTypeIIResult,
        .partiallySaturatedResult, .generalTypeIIResult,
        .heteroticPuzzleResult, .sixDualityResult, .fiveScalingResult,
        .fiveStateResult, .fiveResolutionResult, .fourSDualityResult,
        .gaugeResult, .sevenProposalResult, .sevenLimitResult,
        .typeIResult, .scopeAssessment]
      .completeResult .completeResult
        (by native_decide) (by native_decide) fun premises =>
          context.framework.complete_witten_1995_logic
            (atomOfPremise context premises .iibResult
              .iibResult (by simp) (by native_decide))
            (atomOfPremise context premises .rrChargeResult
              .rrChargeResult (by simp) (by native_decide))
            (atomOfPremise context premises .rrTowerResult
              .rrTowerResult (by simp) (by native_decide))
            (atomOfPremise context premises .spectrumResult
              .spectrumResult (by simp) (by native_decide))
            (atomOfPremise context premises .kaluzaKleinResult
              .kaluzaKleinResult (by simp) (by native_decide))
            (atomOfPremise context premises .radiusResult
              .radiusResult (by simp) (by native_decide))
            (atomOfPremise context premises .lowerUDualityResult
              .lowerUDualityResult (by simp) (by native_decide))
            (atomOfPremise context premises .infinityResult
              .infinityResult (by simp) (by native_decide))
            (atomOfPremise context premises .sevenTypeIIResult
              .sevenTypeIIResult (by simp) (by native_decide))
            (atomOfPremise context premises .partiallySaturatedResult
              .partiallySaturatedResult (by simp) (by native_decide))
            (atomOfPremise context premises .generalTypeIIResult
              .generalTypeIIResult (by simp) (by native_decide))
            (atomOfPremise context premises .heteroticPuzzleResult
              .heteroticPuzzleResult (by simp) (by native_decide))
            (atomOfPremise context premises .sixDualityResult
              .sixDualityResult (by simp) (by native_decide))
            (atomOfPremise context premises .fiveScalingResult
              .fiveScalingResult (by simp) (by native_decide))
            (atomOfPremise context premises .fiveStateResult
              .fiveStateResult (by simp) (by native_decide))
            (atomOfPremise context premises .fiveResolutionResult
              .fiveResolutionResult (by simp) (by native_decide))
            (atomOfPremise context premises .fourSDualityResult
              .fourSDualityResult (by simp) (by native_decide))
            (atomOfPremise context premises .gaugeResult
              .gaugeResult (by simp) (by native_decide))
            (atomOfPremise context premises .sevenProposalResult
              .sevenProposalResult (by simp) (by native_decide))
            (atomOfPremise context premises .sevenLimitResult
              .sevenLimitResult (by simp) (by native_decide))
            (atomOfPremise context premises .typeIResult
              .typeIResult (by simp) (by native_decide))
            (atomOfPremise context premises .scopeAssessment
              .scopeAssessment (by simp) (by native_decide))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.typeIIBDuality, .ramondRamondChargeProvenance,
        .ramondRamondTower, .strongCouplingSpectrum,
        .kaluzaKleinIdentification, .strongCouplingRadius,
        .lowerDimensionalUDuality, .moduliInfinityReduction,
        .sevenDimensionalTypeII, .partiallySaturatedStates,
        .lowerDimensionalTypeII, .heteroticFivePuzzle,
        .sixDimensionalStringDuality, .heteroticFiveScaling,
        .heteroticFiveStateMatching, .heteroticFiveResolution,
        .fourDimensionalSDuality, .enhancedGaugeSymmetry,
        .heteroticSevenProposal, .heteroticSevenLimit,
        .heteroticTypeIProposal, .scope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact iibCertificate
    · exact rrChargeCertificate
    · exact rrTowerCertificate
    · exact spectrumCertificate
    · exact originCertificate
    · exact radiusCertificate
    · exact lowerCertificate
    · exact infinityCertificate
    · exact sevenTypeIICertificate
    · exact partiallySaturatedCertificate
    · exact generalTypeIICertificate
    · exact puzzleCertificate
    · exact sixCertificate
    · exact fiveScalingCertificate
    · exact fiveStateCertificate
    · exact fiveResolutionCertificate
    · exact fourCertificate
    · exact gaugeCertificate
    · exact sevenProposalCertificate
    · exact sevenLimitCertificate
    · exact typeICertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (iibCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .typeIIBDuality)
    (rrChargeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondChargeProvenance)
    (rrTowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .ramondRamondTower)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingSpectrum)
    (originCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .kaluzaKleinIdentification)
    (radiusCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .strongCouplingRadius)
    (lowerCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalUDuality)
    (infinityCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .moduliInfinityReduction)
    (sevenTypeIICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sevenDimensionalTypeII)
    (partiallySaturatedCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .partiallySaturatedStates)
    (generalTypeIICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .lowerDimensionalTypeII)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFivePuzzle)
    (sixCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .sixDimensionalStringDuality)
    (fiveScalingCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveScaling)
    (fiveStateCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveStateMatching)
    (fiveResolutionCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticFiveResolution)
    (fourCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .fourDimensionalSDuality)
    (gaugeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .enhancedGaugeSymmetry)
    (sevenProposalCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticSevenProposal)
    (sevenLimitCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticSevenLimit)
    (typeICertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .heteroticTypeIProposal)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .scope)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        .completeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | typeIIBDuality => exact iibCertificate
  | ramondRamondChargeProvenance => exact rrChargeCertificate
  | ramondRamondTower => exact rrTowerCertificate
  | strongCouplingSpectrum => exact spectrumCertificate
  | kaluzaKleinIdentification => exact originCertificate
  | strongCouplingRadius => exact radiusCertificate
  | lowerDimensionalUDuality => exact lowerCertificate
  | moduliInfinityReduction => exact infinityCertificate
  | sevenDimensionalTypeII => exact sevenTypeIICertificate
  | partiallySaturatedStates => exact partiallySaturatedCertificate
  | lowerDimensionalTypeII => exact generalTypeIICertificate
  | heteroticFivePuzzle => exact puzzleCertificate
  | sixDimensionalStringDuality => exact sixCertificate
  | heteroticFiveScaling => exact fiveScalingCertificate
  | heteroticFiveStateMatching => exact fiveStateCertificate
  | heteroticFiveResolution => exact fiveResolutionCertificate
  | fourDimensionalSDuality => exact fourCertificate
  | enhancedGaugeSymmetry => exact gaugeCertificate
  | heteroticSevenProposal => exact sevenProposalCertificate
  | heteroticSevenLimit => exact sevenLimitCertificate
  | heteroticTypeIProposal => exact typeICertificate
  | scope => exact scopeCertificate
  | completeAssessment => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.WittenStringDynamics1995
