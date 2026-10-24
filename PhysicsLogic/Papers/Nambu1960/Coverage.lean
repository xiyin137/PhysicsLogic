import PhysicsLogic.Papers.Nambu1960
import PhysicsLogic.Papers.Nambu1960.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Nambu 1960

Every source-map atom is interpreted using paper-local self-energy, vertex,
response, collective-mode, interaction, and spectrum semantics. The semantic
certificates preserve the distinction between the ladder pair spectrum and
the Coulomb-coupled plasma spectrum.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nambu1960

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : NambuTypes) where
  framework : SuperconductivityFramework T

namespace SemanticContext

variable {T : NambuTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .selfConsistentGapSetup =>
      context.framework.SelfConsistentGapSetup
  | .nonperturbativeGapCalculation =>
      context.framework.NonperturbativeGapCalculation
  | .gapInterpretationBridge =>
      context.framework.GapInterpretationBridge
  | .anomalousNonperturbativeSolution =>
      context.framework.anomalousPairingSelfEnergy
          context.framework.anomalousSelfEnergy ∧
        context.framework.nonperturbativeSelfEnergySolution
            context.framework.anomalousSelfEnergy ∧
          ¬context.framework.generatedByFinitePerturbationSeries
            context.framework.anomalousSelfEnergy
  | .finiteQuasiparticleGap =>
      context.framework.gapEquationSatisfied context.framework.selectedGap
          context.framework.weakCouplingRegime ∧
        context.framework.finiteEnergyGap context.framework.selectedGap ∧
          context.framework.quasiparticleSpectrumGappedBy
            context.framework.selectedQuasiparticle
              context.framework.selectedGap ∧
            context.framework.EquationTwoFifteenQuasiparticleGapFormulaAt
  | .twoComponentMatrixFormulas =>
      context.framework.EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt
  | .quasiparticleGapFormula =>
      context.framework.EquationTwoFifteenQuasiparticleGapFormulaAt

  | .gaugePhaseFamilySetup =>
      context.framework.GaugePhaseFamilySetup
  | .foundationBreaking =>
      context.framework.toBreakingContext.SpontaneouslyBrokenIn
        context.framework.selectedConstantPhaseSymmetry
          context.framework.superconductingPhase
  | .selectedGaugeRepresentatives =>
      context.framework.SelectedGaugeRepresentatives
  | .correctedResponseInvariant =>
      context.framework.toRepresentationContext.InvariantQuantity
        context.framework.correctedMeissnerResponse
  | .gaugeRepresentativeAgreement =>
      context.framework.responseValue
          context.framework.correctedMeissnerResponse
            context.framework.quasiparticleVacuum =
        context.framework.responseValue
          context.framework.correctedMeissnerResponse
            context.framework.gaugeTransformedVacuum
  | .gaugePhaseFormula =>
      context.framework.EquationTwoTwentyGaugePhaseFamilyFormulaAt

  | .wardIdentityLocalSetup =>
      context.framework.WardIdentityLocalSetup
  | .wardIdentitySetup =>
      context.framework.WardIdentitySetup
  | .wardIdentityCalculation =>
      context.framework.WardIdentityCalculation
  | .exactWardSolution =>
      context.framework.exactWardIdentitySolution
          context.framework.chargeVertex context.framework.anomalousSelfEnergy ∧
        context.framework.EquationFourFourChargeWardFormulaAt
  | .conservingQuasiparticleCurrent =>
      context.framework.currentSatisfiesContinuityEquation
          context.framework.correctedChargeCurrent
            context.framework.staticLinearRegime ∧
        context.framework.quasiparticleChargeConservedThrough
          context.framework.selectedQuasiparticle
            context.framework.correctedChargeCurrent
              context.framework.staticLinearRegime
  | .chargeWardFormula =>
      context.framework.EquationFourFourChargeWardFormulaAt

  | .gaugeInvariantMeissnerLocalSetup =>
      context.framework.GaugeInvariantMeissnerLocalSetup
  | .gaugeInvariantMeissnerSetup =>
      context.framework.GaugeInvariantMeissnerSetup
  | .meissnerResponseCalculation =>
      context.framework.MeissnerResponseCalculation
  | .longitudinalCollectiveCancellation =>
      context.framework.longitudinalCollectiveTermCancelsSpuriousResponse
        context.framework.zeroMomentumPairMode
          context.framework.correctedMeissnerResponse
            context.framework.staticLinearRegime ∧
        context.framework.EquationFiveNineLongitudinalCancellationFormulaAt
  | .pureGaugeResponseVanishes =>
      context.framework.longitudinalPureGaugeResponseVanishes
        context.framework.correctedMeissnerResponse
          context.framework.staticLinearRegime
  | .transverseResponseRetained =>
      context.framework.transverseBCSResponseRetained
          context.framework.correctedMeissnerResponse
            context.framework.staticLinearRegime ∧
        context.framework.inducedTransverseCurrentCalculated
          context.framework.correctedMeissnerResponse
            context.framework.inducedTransverseCurrent
              context.framework.staticTransverseVectorPotential
                context.framework.staticLinearRegime ∧
          context.framework.longWavelengthCurrentOpposesField
            context.framework.inducedTransverseCurrent
              context.framework.staticTransverseVectorPotential
                context.framework.staticLinearRegime
  | .transverseScreeningInterpretationBridge =>
      context.framework.TransverseMeissnerInterpretationBridge
  | .gaugeInvariantMeissnerResponse =>
      context.framework.fieldExpelledFromBulk
          context.framework.superconductor
            context.framework.staticTransverseVectorPotential
              context.framework.staticLinearRegime ∧
        context.framework.meissnerCalculationGaugeInvariant
          context.framework.correctedMeissnerResponse
            context.framework.staticLinearRegime ∧
          context.framework.toRepresentationContext.InvariantQuantity
            context.framework.correctedMeissnerResponse
  | .longitudinalCancellationFormula =>
      context.framework.EquationFiveNineLongitudinalCancellationFormulaAt

  | .zeroMomentumCollectiveLocalSetup =>
      context.framework.ZeroMomentumCollectiveLocalSetup
  | .zeroMomentumCollectiveSetup =>
      context.framework.ZeroMomentumCollectiveSetup
  | .zeroMomentumPairCalculation =>
      context.framework.ZeroMomentumPairCalculation
  | .sharedLadderSpectrumBridge =>
      context.framework.brokenSymmetrySpectrumModel
        |>.GoldstoneSpectrumBridgeAt
  | .zeroEnergyPairInLadderSpectrum =>
      context.framework.ZeroMomentumPairResult

  | .finiteMomentumCollectiveLocalSetup =>
      context.framework.FiniteMomentumCollectiveLocalSetup
  | .finiteMomentumCollectiveSetup =>
      context.framework.FiniteMomentumCollectiveSetup
  | .finiteMomentumDispersionCalculation =>
      context.framework.FiniteMomentumDispersionCalculation
  | .gaplessCollectiveBranch =>
      context.framework.finiteMomentumContinuationOf
          context.framework.zeroMomentumPairMode
            context.framework.finiteMomentumPairMode ∧
        context.framework.collectiveDispersionDerived
            context.framework.finiteMomentumPairMode
              context.framework.weakCouplingRegime ∧
          context.framework.modeInSpectrum
              context.framework.finiteMomentumPairMode
                context.framework.ladderPairSpectrum ∧
            context.framework.continuumStartsAtZeroEnergy
              context.framework.ladderPairSpectrum ∧
              context.framework.EquationSixElevenCollectiveDispersionFormulaAt
  | .collectiveDispersionFormula =>
      context.framework.EquationSixElevenCollectiveDispersionFormulaAt

  | .chargeCloudLocalSetup =>
      context.framework.QuasiparticleChargeCloudLocalSetup
  | .chargeCloudSetup =>
      context.framework.QuasiparticleChargeCloudSetup
  | .chargeCloudCalculation =>
      context.framework.ChargeCloudCalculation
  | .nonlocalChargeExchange =>
      ¬context.framework.quasiparticleIsChargeEigenstate
          context.framework.selectedQuasiparticle ∧
        context.framework.currentSatisfiesContinuityEquation
            context.framework.correctedChargeCurrent
              context.framework.staticLinearRegime ∧
          context.framework.currentHasQuasiparticleCore
              context.framework.correctedChargeCurrent
                context.framework.selectedQuasiparticle ∧
            context.framework.currentHasCollectiveCloud
                context.framework.correctedChargeCurrent
                  context.framework.zeroMomentumPairMode ∧
              context.framework.accelerationExchangesChargeWithMedium
                  context.framework.selectedQuasiparticle
                    context.framework.superconductor ∧
                ¬context.framework.finiteRegionChargeConstant
                  context.framework.selectedQuasiparticle
                    context.framework.staticLinearRegime

  | .coulombPlasmaLocalSetup =>
      context.framework.CoulombPlasmaLocalSetup
  | .coulombPlasmaSetup =>
      context.framework.CoulombPlasmaSetup
  | .coulombPlasmaCalculation =>
      context.framework.CoulombPlasmaCalculation
  | .sharedCoulombConversionBridge =>
      context.framework.toBrokenSymmetryModeConversionContext
        |>.ModeConversionCalculationAt
          context.framework.selectedConstantPhaseSymmetry
            context.framework.superconductingPhase
              context.framework.zeroMomentumPairMode
                context.framework.plasmaMode
                  context.framework.ladderPairSpectrum
                    context.framework.coulombCoupledSpectrum
                      context.framework.coulombInteraction
                        context.framework.superconductor
  | .plasmaFrequencyShift =>
      context.framework.collectiveModeShiftedToPlasmaFrequency
          context.framework.zeroMomentumPairMode context.framework.plasmaMode
            context.framework.coulombInteraction ∧
        context.framework.finiteFrequencyMode context.framework.plasmaMode ∧
          context.framework.modeInSpectrum context.framework.plasmaMode
            context.framework.coulombCoupledSpectrum ∧
            context.framework.EquationEightElevenPlasmaFrequencyFormulaAt
  | .zeroFrequencyPoleRemoved =>
      ¬context.framework.zeroFrequencyPolePresentIn
        context.framework.zeroMomentumPairMode
          context.framework.coulombCoupledSpectrum
  | .totalChargeEigenstateLimit =>
      context.framework.chargeCorrelationHasTotalChargeEigenstateLimit
        context.framework.correctedMeissnerResponse
          context.framework.weakCouplingRegime
  | .plasmaFrequencyFormula =>
      context.framework.EquationEightElevenPlasmaFrequencyFormulaAt

  | .approximationScope =>
      context.framework.ApproximationScope
  | .higherFieldOrdersOpen =>
      ¬context.framework.higherExternalFieldOrdersAnalyzedIn
        context.framework.staticLinearRegime
  | .neglectedTermsUncontrolled =>
      ¬context.framework.neglectedTermsControlledIn
        context.framework.weakCouplingRegime
  | .beyondHartreeFockOpen =>
      ¬context.framework.correctionsBeyondHartreeFockAssessedIn
        context.framework.weakCouplingRegime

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

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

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

theorem self_consistent_gap_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelfConsistentGapSetup)
    (calculation : context.framework.NonperturbativeGapCalculation)
    (interpretation : context.framework.GapInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selfConsistentGap := by
  have setupClaim :=
    atomClaim context .gapSetup .selfConsistentGapSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .gapCalculation .nonperturbativeGapCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .gapBridge .gapInterpretationBridge
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        selfConsistentGapRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGapSetup, .retainTwoComponentFormulas,
        .supplyGapCalculation, .retainGapFormula,
        .supplyGapInterpretation, .deriveNonperturbativeSolution,
        .deriveFiniteGap]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGapSetup .gapSetup
        (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainTwoComponentFormulas
          [.gapSetup] .twoComponentFormulas (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .gapSetup
          .selfConsistentGapSetup (by simp) (by rfl)
      exact atomClaim context .twoComponentFormulas
        .twoComponentMatrixFormulas (by rfl)
          (context.framework
            |>.self_consistent_gap_setup_retains_equations_two_fourteen_and_sixteen
              selectedSetup)
    · exact certifyPremiseFreeStep context .supplyGapCalculation
        .gapCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainGapFormula
          [.gapSetup, .gapCalculation] .gapFormula
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .gapSetup
          .selfConsistentGapSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .gapCalculation
          .nonperturbativeGapCalculation (by simp) (by rfl)
      exact atomClaim context .gapFormula .quasiparticleGapFormula
        (by rfl)
          (context.framework
            |>.gap_calculation_retains_equation_two_fifteen
              selectedSetup selectedCalculation)
    · exact certifyPremiseFreeStep context .supplyGapInterpretation
        .gapBridge (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonperturbativeSolution
          [.gapSetup, .gapCalculation] .nonperturbativeSolution
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .gapSetup
          .selfConsistentGapSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .gapCalculation
          .nonperturbativeGapCalculation (by simp) (by rfl)
      exact atomClaim context .nonperturbativeSolution
        .anomalousNonperturbativeSolution (by rfl)
          (context.framework
            |>.self_consistent_gap_calculation_establishes_nonperturbative_solution
              selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFiniteGap
          [.gapSetup, .gapCalculation, .gapBridge] .finiteGap
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .gapSetup
          .selfConsistentGapSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .gapCalculation
          .nonperturbativeGapCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremiseIn context premises .gapBridge
          .gapInterpretationBridge (by simp) (by rfl)
      exact atomClaim context .finiteGap .finiteQuasiparticleGap
        (by rfl)
          (context.framework
            |>.self_consistent_gap_inputs_establish_finite_quasiparticle_gap
              selectedSetup selectedCalculation selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds selfConsistentGapRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .selfConsistentGap selfConsistentGapRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem gauge_phase_family_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GaugePhaseFamilySetup)
    (representatives : context.framework.SelectedGaugeRepresentatives) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugePhaseFamily := by
  have setupClaim :=
    atomClaim context .phaseSetup .gaugePhaseFamilySetup
      (by rfl) setup
  have representativesClaim :=
    atomClaim context .representatives .selectedGaugeRepresentatives
      (by rfl) representatives
  have stepsSound :
      argument.StepsSound context.interpretAtom
        gaugePhaseFamilyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGaugePhaseSetup, .retainGaugePhaseFormula,
        .realizeBrokenPhase, .stateSelectedRepresentatives]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGaugePhaseSetup
        .phaseSetup (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainGaugePhaseFormula
          [.phaseSetup] .phaseFormula (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .phaseSetup
          .gaugePhaseFamilySetup (by simp) (by rfl)
      exact atomClaim context .phaseFormula .gaugePhaseFormula
        (by rfl)
          (context.framework
            |>.gauge_phase_setup_retains_equation_two_twenty
              selectedSetup)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeBrokenPhase
          [.phaseSetup] .brokenPhase (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .phaseSetup
          .gaugePhaseFamilySetup (by simp) (by rfl)
      exact atomClaim context .brokenPhase .foundationBreaking
        (by rfl)
          (context.framework
            |>.gauge_phase_family_realizes_foundation_breaking
              selectedSetup)
    · exact certifyPremiseFreeStep context .stateSelectedRepresentatives
        .representatives (by decide) representativesClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugePhaseFamilyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .gaugePhaseFamily gaugePhaseFamilyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem ward_identity_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds wardIdentityRoute))
    (localSetup : context.framework.WardIdentityLocalSetup)
    (calculation : context.framework.WardIdentityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wardIdentity := by
  have localSetupClaim :=
    atomClaim context .wardLocalSetup .wardIdentityLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .wardCalculation .wardIdentityCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom wardIdentityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWardLocalSetup, .assembleWardSetup,
        .supplyWardCalculation, .deriveWardIdentity,
          .retainWardFormula, .deriveConservingCurrent]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWardLocalSetup
        .wardLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleWardSetup
          [.nonperturbativeSolution, .wardLocalSetup] .wardSetup
          (by decide) (by decide)
      intro premises
      have nonperturbative :=
        atomOfPremiseIn context premises .nonperturbativeSolution
          .anomalousNonperturbativeSolution (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .wardLocalSetup
          .wardIdentityLocalSetup (by simp) (by rfl)
      exact atomClaim context .wardSetup .wardIdentitySetup (by rfl)
        (context.framework
          |>.ward_local_setup_and_nonperturbative_solution_make_ward_setup
            nonperturbative selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyWardCalculation
        .wardCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveWardIdentity
          [.wardSetup, .wardCalculation] .wardIdentity
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .wardSetup .wardIdentitySetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .wardCalculation
          .wardIdentityCalculation (by simp) (by rfl)
      have result :=
        context.framework
          |>.matched_vertex_equation_establishes_conserving_current
            selectedSetup selectedCalculation
      exact atomClaim context .wardIdentity .exactWardSolution
        (by rfl) ⟨result.1, result.2.2.2⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainWardFormula
          [.wardSetup, .wardCalculation] .wardFormula
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .wardSetup .wardIdentitySetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .wardCalculation
          .wardIdentityCalculation (by simp) (by rfl)
      exact atomClaim context .wardFormula .chargeWardFormula
        (by rfl)
          (context.framework
            |>.ward_result_retains_equation_four_four
              (selectedCalculation selectedSetup))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConservingCurrent
          [.wardSetup, .wardCalculation] .conservingCurrent
          (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .wardSetup .wardIdentitySetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .wardCalculation
          .wardIdentityCalculation (by simp) (by rfl)
      have result :=
        context.framework
          |>.matched_vertex_equation_establishes_conserving_current
            selectedSetup selectedCalculation
      exact atomClaim context .conservingCurrent
        .conservingQuasiparticleCurrent (by rfl)
          ⟨result.2.1, result.2.2.1⟩
  exact
    certifyRoute context .wardIdentity wardIdentityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem gauge_invariant_meissner_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugeInvariantMeissnerRoute))
    (localSetup : context.framework.GaugeInvariantMeissnerLocalSetup)
    (calculation : context.framework.MeissnerResponseCalculation)
    (interpretation :
      context.framework.TransverseMeissnerInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugeInvariantMeissner := by
  have localSetupClaim :=
    atomClaim context .meissnerLocalSetup
      .gaugeInvariantMeissnerLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .meissnerCalculation .meissnerResponseCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .meissnerBridge
      .transverseScreeningInterpretationBridge
        (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        gaugeInvariantMeissnerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeissnerLocalSetup, .assembleMeissnerSetup,
        .supplyMeissnerCalculation, .deriveLongitudinalCancellation,
          .retainCancellationFormula, .deriveVanishingGaugeResponse,
          .retainTransverseResponse, .stateMeissnerBridge,
          .deriveGaugeInvariantMeissner, .retainCorrectedResponseInvariance,
          .deriveRepresentativeAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeissnerLocalSetup
        .meissnerLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleMeissnerSetup
          [.wardSetup, .wardIdentity, .conservingCurrent,
            .meissnerLocalSetup]
          .meissnerSetup (by decide) (by decide)
      intro premises
      have wardSetup :=
        atomOfPremiseIn context premises .wardSetup .wardIdentitySetup
          (by simp) (by rfl)
      have identity :=
        atomOfPremiseIn context premises .wardIdentity .exactWardSolution
          (by simp) (by rfl)
      have current :=
        atomOfPremiseIn context premises .conservingCurrent
          .conservingQuasiparticleCurrent (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .meissnerLocalSetup
          .gaugeInvariantMeissnerLocalSetup (by simp) (by rfl)
      exact atomClaim context .meissnerSetup
        .gaugeInvariantMeissnerSetup (by rfl)
          (context.framework
            |>.ward_outputs_and_local_inputs_make_meissner_setup
              wardSetup identity current selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyMeissnerCalculation
        .meissnerCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLongitudinalCancellation
          [.meissnerSetup, .meissnerCalculation]
          .longitudinalCancellation (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .meissnerSetup
          .gaugeInvariantMeissnerSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .meissnerCalculation
          .meissnerResponseCalculation (by simp) (by rfl)
      exact atomClaim context .longitudinalCancellation
        .longitudinalCollectiveCancellation (by rfl)
          (context.framework
            |>.meissner_calculation_establishes_longitudinal_cancellation
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainCancellationFormula
          [.meissnerSetup, .meissnerCalculation]
          .cancellationFormula (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .meissnerSetup
          .gaugeInvariantMeissnerSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .meissnerCalculation
          .meissnerResponseCalculation (by simp) (by rfl)
      exact atomClaim context .cancellationFormula
        .longitudinalCancellationFormula (by rfl)
          (context.framework
            |>.meissner_calculation_retains_equation_five_nine
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVanishingGaugeResponse
          [.meissnerSetup, .longitudinalCancellation,
            .meissnerCalculation]
          .vanishingGaugeResponse (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .meissnerSetup
          .gaugeInvariantMeissnerSetup (by simp) (by rfl)
      have cancellation :=
        atomOfPremiseIn context premises .longitudinalCancellation
          .longitudinalCollectiveCancellation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .meissnerCalculation
          .meissnerResponseCalculation (by simp) (by rfl)
      exact atomClaim context .vanishingGaugeResponse
        .pureGaugeResponseVanishes (by rfl)
          (context.framework
            |>.meissner_calculation_establishes_vanishing_pure_gauge_response
              setup selectedCalculation cancellation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainTransverseResponse
          [.meissnerSetup, .meissnerCalculation]
          .retainedTransverseResponse (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .meissnerSetup
          .gaugeInvariantMeissnerSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .meissnerCalculation
          .meissnerResponseCalculation (by simp) (by rfl)
      exact atomClaim context .retainedTransverseResponse
        .transverseResponseRetained (by rfl)
          (context.framework
            |>.meissner_calculation_retains_transverse_response
              setup selectedCalculation)
    · exact certifyPremiseFreeStep context .stateMeissnerBridge
        .meissnerBridge (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGaugeInvariantMeissner
          [.meissnerSetup, .meissnerCalculation,
            .vanishingGaugeResponse, .retainedTransverseResponse,
            .meissnerBridge]
          .invariantMeissner (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .meissnerSetup
          .gaugeInvariantMeissnerSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .meissnerCalculation
          .meissnerResponseCalculation (by simp) (by rfl)
      have vanishing :=
        atomOfPremiseIn context premises .vanishingGaugeResponse
          .pureGaugeResponseVanishes (by simp) (by rfl)
      have transverse :=
        atomOfPremiseIn context premises .retainedTransverseResponse
          .transverseResponseRetained (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremiseIn context premises .meissnerBridge
          .transverseScreeningInterpretationBridge (by simp) (by rfl)
      exact atomClaim context .invariantMeissner
        .gaugeInvariantMeissnerResponse (by rfl)
          (context.framework
            |>.meissner_outputs_and_bridge_establish_gauge_invariant_response
              setup selectedCalculation vanishing transverse selectedBridge)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainCorrectedResponseInvariance
          [.invariantMeissner] .responseInvariant
          (by decide) (by decide)
      intro premises
      have invariant :=
        atomOfPremiseIn context premises .invariantMeissner
          .gaugeInvariantMeissnerResponse (by simp) (by rfl)
      exact atomClaim context .responseInvariant
        .correctedResponseInvariant (by rfl) invariant.2.2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRepresentativeAgreement
          [.representatives, .responseInvariant]
          .representativeAgreement (by decide) (by decide)
      intro premises
      have representatives :=
        atomOfPremiseIn context premises .representatives
          .selectedGaugeRepresentatives (by simp) (by rfl)
      have invariant :=
        atomOfPremiseIn context premises .responseInvariant
          .correctedResponseInvariant (by simp) (by rfl)
      exact atomClaim context .representativeAgreement
        .gaugeRepresentativeAgreement (by rfl)
          (context.framework
            |>.invariant_response_agrees_on_selected_gauge_representatives
              representatives invariant)
  exact
    certifyRoute context .gaugeInvariantMeissner
      gaugeInvariantMeissnerRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem zero_momentum_collective_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeroMomentumCollectiveRoute))
    (localSetup : context.framework.ZeroMomentumCollectiveLocalSetup)
    (calculation : context.framework.ZeroMomentumPairCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroMomentumCollective := by
  have localSetupClaim :=
    atomClaim context .zeroModeLocalSetup
      .zeroMomentumCollectiveLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .zeroModeCalculation .zeroMomentumPairCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        zeroMomentumCollectiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateZeroModeLocalSetup, .assembleZeroModeSetup,
        .supplyZeroModeCalculation, .realizeLadderSpectrumBridge,
          .deriveZeroModeSpectrum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateZeroModeLocalSetup
        .zeroModeLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleZeroModeSetup
          [.phaseSetup, .wardSetup, .zeroModeLocalSetup]
          .zeroModeSetup (by decide) (by decide)
      intro premises
      have phaseSetup :=
        atomOfPremiseIn context premises .phaseSetup
          .gaugePhaseFamilySetup (by simp) (by rfl)
      have wardSetup :=
        atomOfPremiseIn context premises .wardSetup .wardIdentitySetup
          (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .zeroModeLocalSetup
          .zeroMomentumCollectiveLocalSetup (by simp) (by rfl)
      exact atomClaim context .zeroModeSetup
        .zeroMomentumCollectiveSetup (by rfl)
          (context.framework
            |>.phase_ward_and_local_inputs_make_zero_momentum_setup
              phaseSetup wardSetup selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyZeroModeCalculation
        .zeroModeCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeLadderSpectrumBridge
          [.zeroModeSetup, .zeroModeCalculation] .ladderBridge
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .zeroModeSetup
          .zeroMomentumCollectiveSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .zeroModeCalculation
          .zeroMomentumPairCalculation (by simp) (by rfl)
      exact atomClaim context .ladderBridge .sharedLadderSpectrumBridge
        (by rfl)
          (context.framework
            |>.zero_momentum_pair_calculation_realizes_shared_spectral_bridge
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveZeroModeSpectrum
          [.zeroModeSetup, .zeroModeCalculation] .zeroModeSpectrum
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .zeroModeSetup
          .zeroMomentumCollectiveSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .zeroModeCalculation
          .zeroMomentumPairCalculation (by simp) (by rfl)
      exact atomClaim context .zeroModeSpectrum
        .zeroEnergyPairInLadderSpectrum (by rfl)
          (context.framework
            |>.zero_momentum_pair_calculation_establishes_specific_ladder_mode
              setup selectedCalculation)
  exact
    certifyRoute context .zeroMomentumCollective
      zeroMomentumCollectiveRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem finite_momentum_dispersion_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteMomentumDispersionRoute))
    (localSetup : context.framework.FiniteMomentumCollectiveLocalSetup)
    (calculation : context.framework.FiniteMomentumDispersionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteMomentumDispersion := by
  have localSetupClaim :=
    atomClaim context .dispersionLocalSetup
      .finiteMomentumCollectiveLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .dispersionCalculation
      .finiteMomentumDispersionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteMomentumDispersionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDispersionLocalSetup, .assembleDispersionSetup,
        .supplyDispersionCalculation, .deriveCollectiveBranch,
        .retainDispersionFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDispersionLocalSetup
        .dispersionLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleDispersionSetup
          [.zeroModeSpectrum, .dispersionLocalSetup]
          .dispersionSetup (by decide) (by decide)
      intro premises
      have zeroResult :=
        atomOfPremiseIn context premises .zeroModeSpectrum
          .zeroEnergyPairInLadderSpectrum (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .dispersionLocalSetup
          .finiteMomentumCollectiveLocalSetup (by simp) (by rfl)
      exact atomClaim context .dispersionSetup
        .finiteMomentumCollectiveSetup (by rfl)
          (context.framework
            |>.zero_momentum_result_and_local_inputs_make_dispersion_setup
              zeroResult selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyDispersionCalculation
        .dispersionCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCollectiveBranch
          [.dispersionSetup, .dispersionCalculation]
          .collectiveBranch (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .dispersionSetup
          .finiteMomentumCollectiveSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .dispersionCalculation
          .finiteMomentumDispersionCalculation (by simp) (by rfl)
      exact atomClaim context .collectiveBranch
        .gaplessCollectiveBranch (by rfl)
          (context.framework
            |>.perturbative_continuation_yields_gapless_collective_branch
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainDispersionFormula
          [.dispersionSetup, .dispersionCalculation]
          .dispersionFormula (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .dispersionSetup
          .finiteMomentumCollectiveSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .dispersionCalculation
          .finiteMomentumDispersionCalculation (by simp) (by rfl)
      exact atomClaim context .dispersionFormula
        .collectiveDispersionFormula (by rfl)
          (context.framework
            |>.collective_dispersion_retains_equation_six_eleven
              setup selectedCalculation)
  exact
    certifyRoute context .finiteMomentumDispersion
      finiteMomentumDispersionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem quasiparticle_charge_cloud_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiparticleChargeCloudRoute))
    (localSetup : context.framework.QuasiparticleChargeCloudLocalSetup)
    (calculation : context.framework.ChargeCloudCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiparticleChargeCloud := by
  have localSetupClaim :=
    atomClaim context .cloudLocalSetup .chargeCloudLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .cloudCalculation .chargeCloudCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quasiparticleChargeCloudRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargeCloudLocalSetup, .assembleChargeCloudSetup,
        .supplyChargeCloudCalculation, .deriveNonlocalChargeExchange]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChargeCloudLocalSetup
        .cloudLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleChargeCloudSetup
          [.conservingCurrent, .zeroModeSpectrum, .cloudLocalSetup]
          .cloudSetup (by decide) (by decide)
      intro premises
      have current :=
        atomOfPremiseIn context premises .conservingCurrent
          .conservingQuasiparticleCurrent (by simp) (by rfl)
      have zeroResult :=
        atomOfPremiseIn context premises .zeroModeSpectrum
          .zeroEnergyPairInLadderSpectrum (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .cloudLocalSetup
          .chargeCloudLocalSetup (by simp) (by rfl)
      exact atomClaim context .cloudSetup .chargeCloudSetup (by rfl)
        (context.framework
          |>.current_zero_mode_and_local_inputs_make_charge_cloud_setup
            current zeroResult selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyChargeCloudCalculation
        .cloudCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonlocalChargeExchange
          [.cloudSetup, .cloudCalculation] .chargeCloud
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .cloudSetup .chargeCloudSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .cloudCalculation
          .chargeCloudCalculation (by simp) (by rfl)
      exact atomClaim context .chargeCloud .nonlocalChargeExchange
        (by rfl)
          (context.framework
            |>.conserved_current_uses_nonlocal_collective_charge_cloud
              setup selectedCalculation)
  exact
    certifyRoute context .quasiparticleChargeCloud
      quasiparticleChargeCloudRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem coulomb_plasma_shift_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coulombPlasmaShiftRoute))
    (localSetup : context.framework.CoulombPlasmaLocalSetup)
    (calculation : context.framework.CoulombPlasmaCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombPlasmaShift := by
  have localSetupClaim :=
    atomClaim context .plasmaLocalSetup .coulombPlasmaLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .plasmaCalculation .coulombPlasmaCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        coulombPlasmaShiftRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePlasmaLocalSetup, .assemblePlasmaSetup,
        .supplyPlasmaCalculation, .realizePlasmaBridge,
        .derivePlasmaShift, .retainPlasmaFormula,
          .removeZeroFrequencyPole, .deriveChargeEigenstateLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePlasmaLocalSetup
        .plasmaLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assemblePlasmaSetup
          [.zeroModeSpectrum, .plasmaLocalSetup] .plasmaSetup
          (by decide) (by decide)
      intro premises
      have zeroResult :=
        atomOfPremiseIn context premises .zeroModeSpectrum
          .zeroEnergyPairInLadderSpectrum (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .plasmaLocalSetup
          .coulombPlasmaLocalSetup (by simp) (by rfl)
      exact atomClaim context .plasmaSetup .coulombPlasmaSetup
        (by rfl)
          (context.framework
            |>.zero_mode_result_and_local_coulomb_inputs_make_plasma_setup
              zeroResult selectedLocalSetup)
    · exact certifyPremiseFreeStep context .supplyPlasmaCalculation
        .plasmaCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizePlasmaBridge
          [.plasmaSetup, .plasmaCalculation] .plasmaBridge
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .plasmaSetup
          .coulombPlasmaSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .plasmaCalculation
          .coulombPlasmaCalculation (by simp) (by rfl)
      exact atomClaim context .plasmaBridge
        .sharedCoulombConversionBridge (by rfl)
          (context.framework
            |>.coulomb_calculation_realizes_shared_mode_conversion_calculation
              setup.2 selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePlasmaShift
          [.plasmaSetup, .plasmaCalculation, .plasmaBridge] .plasmaShift
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .plasmaSetup
          .coulombPlasmaSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .plasmaCalculation
          .coulombPlasmaCalculation (by simp) (by rfl)
      have bridge :=
        atomOfPremiseIn context premises .plasmaBridge
          .sharedCoulombConversionBridge (by simp) (by rfl)
      exact atomClaim context .plasmaShift .plasmaFrequencyShift
        (by rfl)
          (context.framework
            |>.plasma_setup_and_conversion_bridge_establish_plasma_shift
              setup selectedCalculation bridge)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainPlasmaFormula
          [.plasmaSetup, .plasmaCalculation] .plasmaFormula
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .plasmaSetup
          .coulombPlasmaSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .plasmaCalculation
          .coulombPlasmaCalculation (by simp) (by rfl)
      exact atomClaim context .plasmaFormula .plasmaFrequencyFormula
        (by rfl)
          (context.framework
            |>.coulomb_calculation_retains_equation_eight_eleven
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .removeZeroFrequencyPole
          [.plasmaSetup, .plasmaCalculation] .zeroPoleRemoval
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .plasmaSetup
          .coulombPlasmaSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .plasmaCalculation
          .coulombPlasmaCalculation (by simp) (by rfl)
      exact atomClaim context .zeroPoleRemoval
        .zeroFrequencyPoleRemoved (by rfl)
          (context.framework
            |>.coulomb_calculation_removes_zero_frequency_pole
              setup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveChargeEigenstateLimit
          [.plasmaSetup, .plasmaCalculation] .chargeLimit
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .plasmaSetup
          .coulombPlasmaSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .plasmaCalculation
          .coulombPlasmaCalculation (by simp) (by rfl)
      exact atomClaim context .chargeLimit .totalChargeEigenstateLimit
        (by rfl)
          (context.framework
            |>.coulomb_calculation_establishes_total_charge_limit
              setup selectedCalculation)
  exact
    certifyRoute context .coulombPlasmaShift
      coulombPlasmaShiftRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem approximation_boundary_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ApproximationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationBoundary := by
  have scopeClaim :=
    atomClaim context .scope .approximationScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        approximationBoundaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApproximationScope, .retainHigherFieldScope,
        .retainNeglectedTermScope, .retainBeyondHartreeFockScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApproximationScope
        .scope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainHigherFieldScope
          [.scope] .higherFieldScope (by decide) (by decide)
      intro premises
      have selectedScope :=
        atomOfPremiseIn context premises .scope .approximationScope
          (by simp) (by rfl)
      exact atomClaim context .higherFieldScope .higherFieldOrdersOpen
        (by rfl)
          (context.framework
            |>.approximation_scope_preserves_open_corrections
              selectedScope).2.2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainNeglectedTermScope
          [.scope] .neglectedTermScope (by decide) (by decide)
      intro premises
      have selectedScope :=
        atomOfPremiseIn context premises .scope .approximationScope
          (by simp) (by rfl)
      exact atomClaim context .neglectedTermScope
        .neglectedTermsUncontrolled (by rfl)
          (context.framework
            |>.approximation_scope_preserves_open_corrections
              selectedScope).2.2.2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainBeyondHartreeFockScope
          [.scope] .hartreeFockScope (by decide) (by decide)
      intro premises
      have selectedScope :=
        atomOfPremiseIn context premises .scope .approximationScope
          (by simp) (by rfl)
      exact atomClaim context .hartreeFockScope .beyondHartreeFockOpen
        (by rfl)
          (context.framework
            |>.approximation_scope_preserves_open_corrections
              selectedScope).2.2.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds approximationBoundaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .approximationBoundary approximationBoundaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (gapSetup : context.framework.SelfConsistentGapSetup)
    (gapCalculation : context.framework.NonperturbativeGapCalculation)
    (gapInterpretation : context.framework.GapInterpretationBridge)
    (phaseSetup : context.framework.GaugePhaseFamilySetup)
    (representatives : context.framework.SelectedGaugeRepresentatives)
    (wardLocalSetup : context.framework.WardIdentityLocalSetup)
    (wardCalculation : context.framework.WardIdentityCalculation)
    (meissnerLocalSetup : context.framework.GaugeInvariantMeissnerLocalSetup)
    (meissnerCalculation : context.framework.MeissnerResponseCalculation)
    (meissnerInterpretation :
      context.framework.TransverseMeissnerInterpretationBridge)
    (zeroModeLocalSetup : context.framework.ZeroMomentumCollectiveLocalSetup)
    (zeroModeCalculation : context.framework.ZeroMomentumPairCalculation)
    (dispersionLocalSetup :
      context.framework.FiniteMomentumCollectiveLocalSetup)
    (dispersionCalculation :
      context.framework.FiniteMomentumDispersionCalculation)
    (cloudLocalSetup : context.framework.QuasiparticleChargeCloudLocalSetup)
    (cloudCalculation : context.framework.ChargeCloudCalculation)
    (plasmaLocalSetup : context.framework.CoulombPlasmaLocalSetup)
    (plasmaCalculation : context.framework.CoulombPlasmaCalculation)
    (scope : context.framework.ApproximationScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have gap := context.self_consistent_gap_route_is_semantically_realized
    gapSetup gapCalculation gapInterpretation
  have phase := context.gauge_phase_family_route_is_semantically_realized
    phaseSetup representatives
  have wardDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds wardIdentityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.selfConsistentGap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact gap
  have ward := context.ward_identity_route_is_semantically_realized
    wardDependencies wardLocalSetup wardCalculation
  have meissnerDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gaugeInvariantMeissnerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gaugePhaseFamily, .wardIdentity, .selfConsistentGap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact phase
    · exact ward
    · exact gap
  have meissner :=
    context.gauge_invariant_meissner_route_is_semantically_realized
      meissnerDependencies meissnerLocalSetup meissnerCalculation
        meissnerInterpretation
  have zeroModeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeroMomentumCollectiveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gaugePhaseFamily, .wardIdentity, .selfConsistentGap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact phase
    · exact ward
    · exact gap
  have zeroMode :=
    context.zero_momentum_collective_route_is_semantically_realized
      zeroModeDependencies zeroModeLocalSetup zeroModeCalculation
  have dispersionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteMomentumDispersionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.zeroMomentumCollective, .gaugePhaseFamily, .wardIdentity,
        .selfConsistentGap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact zeroMode
    · exact phase
    · exact ward
    · exact gap
  have dispersion :=
    context.finite_momentum_dispersion_route_is_semantically_realized
      dispersionDependencies dispersionLocalSetup dispersionCalculation
  have cloudDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quasiparticleChargeCloudRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.wardIdentity, .zeroMomentumCollective, .selfConsistentGap,
        .gaugePhaseFamily]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact ward
    · exact zeroMode
    · exact gap
    · exact phase
  have cloud :=
    context.quasiparticle_charge_cloud_route_is_semantically_realized
      cloudDependencies cloudLocalSetup cloudCalculation
  have plasmaDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coulombPlasmaShiftRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.zeroMomentumCollective, .gaugePhaseFamily, .wardIdentity,
        .selfConsistentGap]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact zeroMode
    · exact phase
    · exact ward
    · exact gap
  have plasma := context.coulomb_plasma_shift_route_is_semantically_realized
    plasmaDependencies plasmaLocalSetup plasmaCalculation
  have scopeCertificate :=
    context.approximation_boundary_route_is_semantically_realized scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.selfConsistentGap, .gaugePhaseFamily, .wardIdentity,
      .gaugeInvariantMeissner, .zeroMomentumCollective,
      .finiteMomentumDispersion, .quasiparticleChargeCloud,
      .coulombPlasmaShift, .approximationBoundary]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap
  · exact phase
  · exact ward
  · exact meissner
  · exact zeroMode
  · exact dispersion
  · exact cloud
  · exact plasma
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Nambu1960
