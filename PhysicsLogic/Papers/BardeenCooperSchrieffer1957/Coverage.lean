import PhysicsLogic.Papers.BardeenCooperSchrieffer1957
import PhysicsLogic.Papers.BardeenCooperSchrieffer1957.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bardeen-Cooper-Schrieffer 1957

Every source-map atom is interpreted by paper-local superconductivity
semantics. Each route is certified from explicit setup, calculation, physical
bridge, evidence, or open-scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BardeenCooperSchrieffer1957

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BCSTypes) where
  framework : SuperconductivityFramework T

namespace SemanticContext

variable {T : BCSTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .attractivePairingSetup =>
      context.framework.AttractivePairingSetup
  | .effectiveAttractionCalculation =>
      context.framework.EffectiveAttractionCalculation
  | .netAttractivePairChannel =>
      context.framework.SelectedPairChannelResult
  | .pairedGroundStateLocalSetup =>
      context.framework.PairedGroundStateLocalSetup
  | .pairedGroundStateSetup =>
      context.framework.PairedGroundStateSetup
  | .variationalGroundStateCalculation =>
      context.framework.VariationalGroundStateCalculation
  | .coherentLowerEnergyPairedState =>
      context.framework.SelectedPairChannelResult ∧
        context.framework.linearCombinationOfPairConfigurations
            context.framework.pairedGroundState
              context.framework.oppositeMomentumSpinPair ∧
          context.framework.fixedParticleNumberState
              context.framework.pairedGroundState ∧
            context.framework.totalSpinZeroState
                context.framework.pairedGroundState ∧
              context.framework.pairedStateEnergyLowerThanNormal
                  context.framework.pairedGroundState
                    context.framework.normalFermiSea ∧
                context.framework.stateEnergy
                    context.framework.pairedGroundState <
                    context.framework.stateEnergy
                      context.framework.normalFermiSea ∧
                  context.framework.coherentPairingCondensationEnergyCalculated
                      context.framework.pairedGroundState ∧
                    ¬context.framework.generatedAtFinitePerturbativeOrder
                      context.framework.pairedGroundState
  | .persistentCurrentLocalSetup =>
      context.framework.PersistentCurrentLocalSetup
  | .persistentCurrentSetup =>
      context.framework.PersistentCurrentSetup
  | .persistentCurrentCalculation =>
      context.framework.PersistentCurrentCalculation
  | .collectiveCurrentBarrier =>
      context.framework.PersistentCurrentBarrierResult
  | .macroscopicRearrangementRarity =>
      context.framework.MacroscopicRearrangementRarityAssumption
  | .persistentCurrentInterpretationBridge =>
      context.framework.PersistentCurrentInterpretationBridge
  | .qualifiedPersistentCurrent =>
      context.framework.QualifiedPersistentCurrentResult
  | .zeroTemperatureGapLocalSetup =>
      context.framework.ZeroTemperatureGapLocalSetup
  | .zeroTemperatureGapSetup =>
      context.framework.ZeroTemperatureGapSetup
  | .zeroTemperatureGapCalculation =>
      context.framework.ZeroTemperatureGapCalculation
  | .gapInterpretationBridge =>
      context.framework.GapInterpretationBridge
  | .nontrivialZeroTemperatureGap =>
      context.framework.nontrivialGapSolutionAt
        context.framework.pairedGroundState
          context.framework.zeroTemperatureGap
            context.framework.weakCouplingRegime ∧
        context.framework.EquationTwoFortyGapSolutionFormulaAt ∧
          0 < context.framework.gapMagnitude
            context.framework.zeroTemperatureGap
  | .finiteQuasiparticleGap =>
      context.framework.finitePositiveGap
          context.framework.zeroTemperatureGap ∧
        context.framework.spectrumGappedBy
            context.framework.superconductingSpectrum
              context.framework.zeroTemperatureGap ∧
          context.framework.EquationTwoFortyGapSolutionFormulaAt ∧
            context.framework.quasiparticleDispersionDerived
                context.framework.selectedQuasiparticle
                  context.framework.zeroTemperatureGap
                    context.framework.weakCouplingRegime ∧
              context.framework.EquationTwoFiftyQuasiparticleDispersionFormulaAt ∧
                context.framework.pairBreakingThresholdEqualsTwiceGap
                  context.framework.selectedPairBreakingExcitation
                    context.framework.zeroTemperatureGap ∧
                  context.framework.EquationTwoFortyNinePairBreakingThresholdFormulaAt ∧
                    0 < context.framework.gapMagnitude
                        context.framework.zeroTemperatureGap ∧
                      context.framework.gapMagnitude
                          context.framework.zeroTemperatureGap ≤
                        context.framework.quasiparticleEnergyValue
                          context.framework.selectedQuasiparticle ∧
                        0 < context.framework.pairBreakingThresholdEnergyValue
                            context.framework.selectedPairBreakingExcitation ∧
                          context.framework.PairBreakingThresholdIsAttainedMinimumAt
  | .finiteTemperatureLocalSetup =>
      context.framework.FiniteTemperatureLocalSetup
  | .finiteTemperatureSetup =>
      context.framework.FiniteTemperatureSetup
  | .finiteTemperatureCalculation =>
      context.framework.FiniteTemperatureCalculation
  | .zeroTemperatureGapFamilyLimit =>
      context.framework.ZeroTemperatureGapFamilyLimit
  | .gapLimitingExplanation =>
      context.framework.GapLimitingExplanation
  | .positiveSubcriticalGap =>
      context.framework.positiveGapSolutionExistsBelow
          context.framework.finiteTemperatureGap
            context.framework.selectedSubcriticalTemperature
              context.framework.criticalTemperature ∧
        context.framework.freeEnergyMinimizedBy
          context.framework.finiteTemperaturePairedState
            context.framework.selectedSubcriticalTemperature
  | .secondOrderTransition =>
      context.framework.noPositiveGapSolutionAtOrAbove
          context.framework.criticalTemperature
            context.framework.criticalTemperature ∧
        context.framework.gapVanishesAt context.framework.zeroGap
            context.framework.criticalTemperature ∧
          context.framework.CriticalGapSquareRootAsymptotic ∧
            context.framework.gapFamilyClosesContinuouslyAt
              context.framework.temperatureDependentGap
                context.framework.zeroGap
                  context.framework.criticalTemperature ∧
              context.framework.normalStateRecoveredAt
                context.framework.normalMetal
                  context.framework.criticalTemperature ∧
                context.framework.secondOrderTransitionAt
                  context.framework.superconductingMetal
                    context.framework.criticalTemperature
  | .thermodynamicSetup =>
      context.framework.ThermodynamicSetup
  | .thermodynamicCalculation =>
      context.framework.ThermodynamicCalculation
  | .thermodynamicRelations =>
      context.framework.WeakCouplingGapRatio ∧
        context.framework.ConditionalTransitionTemperatureHasIsotopeScaling ∧
          context.framework.CriticalFieldFromFreeEnergyDifference ∧
            context.framework.SpecificHeatJumpRatio ∧
              context.framework.ActivatedLowTemperatureSpecificHeat
  | .equilibriumEvidenceBridge =>
      context.framework.EquilibriumEvidenceBridge
  | .equilibriumAgreement =>
      context.framework.thermodynamicPredictionsAgreeWith
        context.framework.superconductingMetal
          context.framework.equilibriumDataset
  | .coherenceFactorLocalSetup =>
      context.framework.CoherenceFactorLocalSetup
  | .coherenceFactorSetup =>
      context.framework.CoherenceFactorSetup
  | .coherenceFactorCalculation =>
      context.framework.CoherenceFactorCalculation
  | .coherenceFactorResults =>
      context.framework.CoherenceFactorResult
  | .coherenceEvidenceBridge =>
      context.framework.CoherenceEvidenceBridge
  | .coherenceEvidenceAgreement =>
      context.framework.coherencePredictionsSupportedBy
        context.framework.equilibriumDataset
  | .meissnerLocalSetup =>
      context.framework.MeissnerLocalSetup
  | .meissnerSetup =>
      context.framework.MeissnerSetup
  | .electromagneticResponseCalculation =>
      context.framework.ElectromagneticResponseCalculation
  | .meissnerInterpretationBridge =>
      context.framework.MeissnerInterpretationBridge
  | .meissnerAndNonlocalResponse =>
      context.framework.MeissnerAndNonlocalResponseResult
  | .longWavelengthMeissnerFormulaPackage =>
      context.framework.SelectedLongWavelengthMeissnerFormulaPackageAt
  | .penetrationEvidenceBridge =>
      context.framework.PenetrationEvidenceBridge
  | .penetrationDepthAgreement =>
      context.framework.penetrationDepthAgreesWith
        context.framework.superconductingMetal
          context.framework.equilibriumDataset
  | .approximationScope =>
      context.framework.ApproximationScope
  | .unresolvedExtensions =>
      context.framework.UnresolvedExtensionsResult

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

theorem attractive_pairing_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AttractivePairingSetup)
    (calculation : context.framework.EffectiveAttractionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .attractivePairing := by
  have setupClaim :=
    atomClaim context .attractionSetup .attractivePairingSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .attractionCalculation
      .effectiveAttractionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom attractivePairingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAttractionSetup, .supplyAttractionCalculation,
        .derivePairChannel]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAttractionSetup
        .attractionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAttractionCalculation
        .attractionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePairChannel
        [.attractionSetup, .attractionCalculation]
        .pairChannel (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.attractionSetup, .attractionCalculation]
          premises .attractionSetup .attractivePairingSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.attractionSetup, .attractionCalculation]
          premises .attractionCalculation .effectiveAttractionCalculation
            (by simp) (by rfl)
      exact atomClaim context .pairChannel .netAttractivePairChannel
        (by rfl)
          (context.framework
            |>.phonon_exchange_and_screening_select_net_attractive_pair_channel
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds attractivePairingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .attractivePairing attractivePairingRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem paired_ground_state_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (localSetup : context.framework.PairedGroundStateLocalSetup)
    (calculation : context.framework.VariationalGroundStateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairedGroundState := by
  have localSetupClaim :=
    atomClaim context .groundLocalSetup .pairedGroundStateLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .groundCalculation
      .variationalGroundStateCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom pairedGroundStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGroundLocalSetup, .assembleGroundSetup,
        .supplyGroundCalculation, .deriveLowerPairedState]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGroundLocalSetup
        .groundLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleGroundSetup
        [.pairChannel, .groundLocalSetup]
        .groundSetup (by decide)
      intro premises
      have pairChannel :=
        atomOfPremise context
          [.pairChannel, .groundLocalSetup]
          premises .pairChannel .netAttractivePairChannel
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.pairChannel, .groundLocalSetup]
          premises .groundLocalSetup .pairedGroundStateLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .groundSetup .pairedGroundStateSetup
        (by rfl) ⟨selectedLocalSetup, pairChannel⟩
    · exact certifyPremiseFreeStep context .supplyGroundCalculation
        .groundCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLowerPairedState
        [.groundSetup, .groundCalculation]
        .lowerPairedState (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.groundSetup, .groundCalculation]
          premises .groundSetup .pairedGroundStateSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.groundSetup, .groundCalculation]
          premises .groundCalculation .variationalGroundStateCalculation
            (by simp) (by rfl)
      exact atomClaim context .lowerPairedState
        .coherentLowerEnergyPairedState (by rfl)
          (context.framework
            |>.coherent_variational_pairing_lowers_ground_state_energy
              setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds pairedGroundStateRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact attractionCertificate
  exact
    certifyRoute context .pairedGroundState
      pairedGroundStateRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem persistent_current_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (localSetup : context.framework.PersistentCurrentLocalSetup)
    (calculation : context.framework.PersistentCurrentCalculation)
    (rarity : context.framework.MacroscopicRearrangementRarityAssumption)
    (bridge : context.framework.PersistentCurrentInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .persistentCurrent := by
  have localSetupClaim :=
    atomClaim context .persistentLocalSetup .persistentCurrentLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .persistentCalculation .persistentCurrentCalculation
      (by rfl) calculation
  have rarityClaim :=
    atomClaim context .rearrangementRarity .macroscopicRearrangementRarity
      (by rfl) rarity
  have bridgeClaim :=
    atomClaim context .persistentBridge
      .persistentCurrentInterpretationBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound
        context.interpretAtom persistentCurrentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePersistentCurrentLocalSetup, .assemblePersistentCurrentSetup,
        .supplyPersistentCurrentCalculation, .deriveCollectiveCurrentBarrier,
          .stateMacroscopicRearrangementRarity,
          .statePersistentCurrentBridge,
          .deriveQualifiedPersistentCurrent]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .statePersistentCurrentLocalSetup .persistentLocalSetup
          (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context
        .assemblePersistentCurrentSetup
        [.pairChannel, .persistentLocalSetup]
        .persistentSetup (by decide)
      intro premises
      have pairChannel :=
        atomOfPremise context
          [.pairChannel, .persistentLocalSetup]
          premises .pairChannel .netAttractivePairChannel
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.pairChannel, .persistentLocalSetup]
          premises .persistentLocalSetup .persistentCurrentLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .persistentSetup .persistentCurrentSetup
        (by rfl) ⟨selectedLocalSetup, pairChannel⟩
    · exact certifyPremiseFreeStep context
        .supplyPersistentCurrentCalculation .persistentCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveCollectiveCurrentBarrier
        [.persistentSetup, .persistentCalculation]
        .currentBarrier (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.persistentSetup, .persistentCalculation]
          premises .persistentSetup .persistentCurrentSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.persistentSetup, .persistentCalculation]
          premises .persistentCalculation .persistentCurrentCalculation
            (by simp) (by rfl)
      exact atomClaim context .currentBarrier .collectiveCurrentBarrier
        (by rfl)
          (context.framework
            |>.persistent_current_calculation_establishes_barrier
              setup selectedCalculation)
    · exact certifyPremiseFreeStep context
        .stateMacroscopicRearrangementRarity .rearrangementRarity
          (by decide) rarityClaim
    · exact certifyPremiseFreeStep context .statePersistentCurrentBridge
        .persistentBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveQualifiedPersistentCurrent
        [.currentBarrier, .rearrangementRarity, .persistentBridge]
        .persistentConclusion (by decide)
      intro premises
      have barrier :=
        atomOfPremise context
          [.currentBarrier, .rearrangementRarity, .persistentBridge]
          premises .currentBarrier .collectiveCurrentBarrier
            (by simp) (by rfl)
      have selectedRarity :=
        atomOfPremise context
          [.currentBarrier, .rearrangementRarity, .persistentBridge]
          premises .rearrangementRarity .macroscopicRearrangementRarity
            (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context
          [.currentBarrier, .rearrangementRarity, .persistentBridge]
          premises .persistentBridge .persistentCurrentInterpretationBridge
            (by simp) (by rfl)
      exact atomClaim context .persistentConclusion
        .qualifiedPersistentCurrent (by rfl)
          (context.framework
            |>.barrier_rarity_and_bridge_establish_qualified_persistent_current
              barrier selectedRarity selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds persistentCurrentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact attractionCertificate
  exact
    certifyRoute context .persistentCurrent
      persistentCurrentRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem zero_temperature_gap_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (groundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairedGroundState)
    (localSetup : context.framework.ZeroTemperatureGapLocalSetup)
    (calculation : context.framework.ZeroTemperatureGapCalculation)
    (bridge : context.framework.GapInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroTemperatureGap := by
  have localSetupClaim :=
    atomClaim context .gapLocalSetup .zeroTemperatureGapLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .gapCalculation .zeroTemperatureGapCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .gapBridge .gapInterpretationBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound
        context.interpretAtom zeroTemperatureGapRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGapLocalSetup, .assembleGapSetup, .supplyGapCalculation,
        .deriveGapSolution, .stateGapBridge, .deriveFiniteGap]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGapLocalSetup
        .gapLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleGapSetup
        [.lowerPairedState, .gapLocalSetup]
        .gapSetup (by decide)
      intro premises
      have lowerPairedState :=
        atomOfPremise context
          [.lowerPairedState, .gapLocalSetup]
          premises .lowerPairedState .coherentLowerEnergyPairedState
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.lowerPairedState, .gapLocalSetup]
          premises .gapLocalSetup .zeroTemperatureGapLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .gapSetup .zeroTemperatureGapSetup
        (by rfl) ⟨selectedLocalSetup, lowerPairedState.2.2.2.2.1⟩
    · exact certifyPremiseFreeStep context .supplyGapCalculation
        .gapCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGapSolution
        [.gapSetup, .gapCalculation]
        .gapSolution (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.gapSetup, .gapCalculation]
          premises .gapSetup .zeroTemperatureGapSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.gapSetup, .gapCalculation]
          premises .gapCalculation .zeroTemperatureGapCalculation
            (by simp) (by rfl)
      exact atomClaim context .gapSolution
        .nontrivialZeroTemperatureGap (by rfl)
          ⟨context.framework
              |>.zero_temperature_calculation_establishes_gap_solution
                setup selectedCalculation,
            context.framework
              |>.zero_temperature_calculation_retains_equation_two_forty_formula
                setup selectedCalculation,
            (context.framework
              |>.zero_temperature_calculation_derives_attained_pair_breaking_minimum
                setup selectedCalculation).1⟩
    · exact certifyPremiseFreeStep context .stateGapBridge .gapBridge
        (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveFiniteGap
        [.gapSolution, .gapSetup, .gapCalculation, .gapBridge]
        .finiteGap (by decide)
      intro premises
      have solution :=
        atomOfPremise context
          [.gapSolution, .gapSetup, .gapCalculation, .gapBridge]
          premises .gapSolution .nontrivialZeroTemperatureGap
            (by simp) (by rfl)
      have setup :=
        atomOfPremise context
          [.gapSolution, .gapSetup, .gapCalculation, .gapBridge]
          premises .gapSetup .zeroTemperatureGapSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.gapSolution, .gapSetup, .gapCalculation, .gapBridge]
          premises .gapCalculation .zeroTemperatureGapCalculation
            (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context
          [.gapSolution, .gapSetup, .gapCalculation, .gapBridge]
          premises .gapBridge .gapInterpretationBridge
            (by simp) (by rfl)
      exact atomClaim context .finiteGap .finiteQuasiparticleGap
        (by rfl)
          (context.framework
            |>.gap_solution_setup_calculation_and_bridge_establish_finite_quasiparticle_gap
              solution.1 setup selectedCalculation selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeroTemperatureGapRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pairedGroundState, .attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact groundCertificate
    · exact attractionCertificate
  exact
    certifyRoute context .zeroTemperatureGap
      zeroTemperatureGapRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem finite_temperature_transition_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (groundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairedGroundState)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroTemperatureGap)
    (localSetup : context.framework.FiniteTemperatureLocalSetup)
    (calculation : context.framework.FiniteTemperatureCalculation)
    (limit : context.framework.ZeroTemperatureGapFamilyLimit) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureTransition := by
  have localSetupClaim :=
    atomClaim context .temperatureLocalSetup .finiteTemperatureLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .temperatureCalculation
      .finiteTemperatureCalculation (by rfl) calculation
  have limitClaim :=
    atomClaim context .temperatureLimit .zeroTemperatureGapFamilyLimit
      (by rfl) limit
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteTemperatureTransitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTemperatureLocalSetup, .assembleTemperatureSetup,
        .supplyTemperatureCalculation, .supplyTemperatureFamilyLimit,
          .deriveSubcriticalGap, .deriveTransition,
          .deriveGapLimitingExplanation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTemperatureLocalSetup
        .temperatureLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleTemperatureSetup
        [.finiteGap, .temperatureLocalSetup]
        .temperatureSetup (by decide)
      intro premises
      have finiteGap :=
        atomOfPremise context
          [.finiteGap, .temperatureLocalSetup]
          premises .finiteGap .finiteQuasiparticleGap
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.finiteGap, .temperatureLocalSetup]
          premises .temperatureLocalSetup .finiteTemperatureLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .temperatureSetup .finiteTemperatureSetup
        (by rfl) ⟨selectedLocalSetup, finiteGap.1⟩
    · exact certifyPremiseFreeStep context .supplyTemperatureCalculation
        .temperatureCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyTemperatureFamilyLimit
        .temperatureLimit (by decide) limitClaim
    · apply certifyPremiseAwareStep context .deriveSubcriticalGap
        [.temperatureSetup, .temperatureCalculation]
        .subcriticalGap (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.temperatureSetup, .temperatureCalculation]
          premises .temperatureSetup .finiteTemperatureSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.temperatureSetup, .temperatureCalculation]
          premises .temperatureCalculation .finiteTemperatureCalculation
            (by simp) (by rfl)
      exact atomClaim context .subcriticalGap .positiveSubcriticalGap
        (by rfl)
          (context.framework
            |>.finite_temperature_calculation_establishes_subcritical_gap
              setup selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveTransition
        [.temperatureSetup, .temperatureCalculation]
        .transition (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.temperatureSetup, .temperatureCalculation]
          premises .temperatureSetup .finiteTemperatureSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.temperatureSetup, .temperatureCalculation]
          premises .temperatureCalculation .finiteTemperatureCalculation
            (by simp) (by rfl)
      exact atomClaim context .transition .secondOrderTransition
        (by rfl)
          (context.framework
            |>.finite_temperature_calculation_establishes_transition
              setup selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveGapLimitingExplanation
        [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
          .temperatureCalculation, .temperatureLimit]
        .limitingExplanation (by decide)
      intro premises
      have selectedGapSetup :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .gapSetup .zeroTemperatureGapSetup
            (by simp) (by rfl)
      have selectedGapCalculation :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .gapCalculation .zeroTemperatureGapCalculation
            (by simp) (by rfl)
      have selectedGapBridge :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .gapBridge .gapInterpretationBridge
            (by simp) (by rfl)
      have selectedTemperatureSetup :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .temperatureSetup .finiteTemperatureSetup
            (by simp) (by rfl)
      have selectedTemperatureCalculation :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .temperatureCalculation .finiteTemperatureCalculation
            (by simp) (by rfl)
      have selectedLimit :=
        atomOfPremise context
          [.gapSetup, .gapCalculation, .gapBridge, .temperatureSetup,
            .temperatureCalculation, .temperatureLimit]
          premises .temperatureLimit .zeroTemperatureGapFamilyLimit
            (by simp) (by rfl)
      exact atomClaim context .limitingExplanation
        .gapLimitingExplanation (by rfl)
          (context.framework
            |>.zero_temperature_limit_and_subcritical_calculation_realize_limiting_gap_explanation
              selectedGapSetup selectedGapCalculation selectedGapBridge
                selectedTemperatureSetup selectedTemperatureCalculation
                  selectedLimit)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          finiteTemperatureTransitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.zeroTemperatureGap, .pairedGroundState, .attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact gapCertificate
    · exact groundCertificate
    · exact attractionCertificate
  exact
    certifyRoute context .finiteTemperatureTransition
      finiteTemperatureTransitionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem thermodynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (groundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairedGroundState)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroTemperatureGap)
    (temperatureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteTemperatureTransition)
    (calculation : context.framework.ThermodynamicCalculation)
    (evidence : context.framework.EquilibriumEvidenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamics := by
  have calculationClaim :=
    atomClaim context .thermoCalculation .thermodynamicCalculation
      (by rfl) calculation
  have evidenceClaim :=
    atomClaim context .equilibriumBridge .equilibriumEvidenceBridge
      (by rfl) evidence
  have stepsSound :
      argument.StepsSound context.interpretAtom thermodynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleThermoSetup, .supplyThermoCalculation,
        .deriveThermoRelations, .stateEquilibriumBridge,
        .deriveEquilibriumAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .assembleThermoSetup
        [.gapSolution, .transition]
        .thermoSetup (by decide)
      intro premises
      have gapSolution :=
        atomOfPremise context
          [.gapSolution, .transition]
          premises .gapSolution .nontrivialZeroTemperatureGap
            (by simp) (by rfl)
      have transition :=
        atomOfPremise context
          [.gapSolution, .transition]
          premises .transition .secondOrderTransition
            (by simp) (by rfl)
      exact atomClaim context .thermoSetup .thermodynamicSetup
        (by rfl) ⟨gapSolution.1, transition.2.2.2.2.2⟩
    · exact certifyPremiseFreeStep context .supplyThermoCalculation
        .thermoCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveThermoRelations
        [.thermoSetup, .thermoCalculation]
        .thermoRelations (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.thermoSetup, .thermoCalculation]
          premises .thermoSetup .thermodynamicSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.thermoSetup, .thermoCalculation]
          premises .thermoCalculation .thermodynamicCalculation
            (by simp) (by rfl)
      exact atomClaim context .thermoRelations .thermodynamicRelations
        (by rfl)
          (context.framework
            |>.thermodynamic_calculation_establishes_relations
              setup selectedCalculation)
    · exact certifyPremiseFreeStep context .stateEquilibriumBridge
        .equilibriumBridge (by decide) evidenceClaim
    · apply certifyPremiseAwareStep context .deriveEquilibriumAgreement
        [.thermoRelations, .equilibriumBridge]
        .equilibriumAgreement (by decide)
      intro premises
      have relations :=
        atomOfPremise context
          [.thermoRelations, .equilibriumBridge]
          premises .thermoRelations .thermodynamicRelations
            (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremise context
          [.thermoRelations, .equilibriumBridge]
          premises .equilibriumBridge .equilibriumEvidenceBridge
            (by simp) (by rfl)
      exact atomClaim context .equilibriumAgreement
        .equilibriumAgreement (by rfl)
          (context.framework
            |>.thermodynamic_relations_and_evidence_establish_agreement
              relations selectedEvidence)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteTemperatureTransition, .zeroTemperatureGap,
        .pairedGroundState, .attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact temperatureCertificate
    · exact gapCertificate
    · exact groundCertificate
    · exact attractionCertificate
  exact
    certifyRoute context .thermodynamics thermodynamicsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem coherence_factors_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (groundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairedGroundState)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroTemperatureGap)
    (localSetup : context.framework.CoherenceFactorLocalSetup)
    (calculation : context.framework.CoherenceFactorCalculation)
    (evidence : context.framework.CoherenceEvidenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coherenceFactors := by
  have localSetupClaim :=
    atomClaim context .coherenceLocalSetup .coherenceFactorLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .coherenceCalculation
      .coherenceFactorCalculation (by rfl) calculation
  have evidenceClaim :=
    atomClaim context .coherenceBridge .coherenceEvidenceBridge
      (by rfl) evidence
  have stepsSound :
      argument.StepsSound context.interpretAtom
        coherenceFactorsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCoherenceLocalSetup, .assembleCoherenceSetup,
        .supplyCoherenceCalculation, .deriveCoherenceResults,
          .stateCoherenceBridge, .deriveCoherenceAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCoherenceLocalSetup
        .coherenceLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleCoherenceSetup
        [.finiteGap, .coherenceLocalSetup]
        .coherenceSetup (by decide)
      intro premises
      have finiteGap :=
        atomOfPremise context
          [.finiteGap, .coherenceLocalSetup]
          premises .finiteGap .finiteQuasiparticleGap
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.finiteGap, .coherenceLocalSetup]
          premises .coherenceLocalSetup .coherenceFactorLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .coherenceSetup .coherenceFactorSetup
        (by rfl) ⟨selectedLocalSetup, finiteGap.2.1⟩
    · exact certifyPremiseFreeStep context .supplyCoherenceCalculation
        .coherenceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCoherenceResults
        [.coherenceSetup, .coherenceCalculation]
        .coherenceResults (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.coherenceSetup, .coherenceCalculation]
          premises .coherenceSetup .coherenceFactorSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.coherenceSetup, .coherenceCalculation]
          premises .coherenceCalculation .coherenceFactorCalculation
            (by simp) (by rfl)
      exact atomClaim context .coherenceResults .coherenceFactorResults
        (by rfl)
          (context.framework
            |>.coherence_calculation_establishes_results
              setup selectedCalculation)
    · exact certifyPremiseFreeStep context .stateCoherenceBridge
        .coherenceBridge (by decide) evidenceClaim
    · apply certifyPremiseAwareStep context .deriveCoherenceAgreement
        [.coherenceResults, .coherenceBridge]
        .coherenceAgreement (by decide)
      intro premises
      have results :=
        atomOfPremise context
          [.coherenceResults, .coherenceBridge]
          premises .coherenceResults .coherenceFactorResults
            (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremise context
          [.coherenceResults, .coherenceBridge]
          premises .coherenceBridge .coherenceEvidenceBridge
            (by simp) (by rfl)
      exact atomClaim context .coherenceAgreement
        .coherenceEvidenceAgreement (by rfl)
          (context.framework
            |>.coherence_results_and_evidence_establish_agreement
              results selectedEvidence)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coherenceFactorsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.zeroTemperatureGap, .pairedGroundState, .attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact gapCertificate
    · exact groundCertificate
    · exact attractionCertificate
  exact
    certifyRoute context .coherenceFactors coherenceFactorsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem response_result_retains_printed_long_wavelength_formula_package
    (context : SemanticContext T)
    (response : context.framework.MeissnerAndNonlocalResponseResult) :
    context.framework.SelectedLongWavelengthMeissnerFormulaPackageAt :=
  response.2.2.2.2.2

theorem electromagnetic_response_route_is_semantically_realized
    (context : SemanticContext T)
    (attractionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .attractivePairing)
    (groundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairedGroundState)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroTemperatureGap)
    (coherenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coherenceFactors)
    (localSetup : context.framework.MeissnerLocalSetup)
    (calculation : context.framework.ElectromagneticResponseCalculation)
    (bridge : context.framework.MeissnerInterpretationBridge)
    (evidence : context.framework.PenetrationEvidenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticResponse := by
  have localSetupClaim :=
    atomClaim context .responseLocalSetup .meissnerLocalSetup
      (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .responseCalculation
      .electromagneticResponseCalculation (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .meissnerBridge .meissnerInterpretationBridge
      (by rfl) bridge
  have evidenceClaim :=
    atomClaim context .penetrationBridge .penetrationEvidenceBridge
      (by rfl) evidence
  have stepsSound :
      argument.StepsSound context.interpretAtom
        electromagneticResponseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResponseLocalSetup, .assembleResponseSetup,
        .supplyResponseCalculation, .stateMeissnerBridge,
          .deriveResponseResults, .retainResponseFormulaPackage,
          .statePenetrationBridge,
          .derivePenetrationAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateResponseLocalSetup
        .responseLocalSetup (by decide) localSetupClaim
    · apply certifyPremiseAwareStep context .assembleResponseSetup
        [.coherenceResults, .responseLocalSetup]
        .responseSetup (by decide)
      intro premises
      have coherenceResults :=
        atomOfPremise context
          [.coherenceResults, .responseLocalSetup]
          premises .coherenceResults .coherenceFactorResults
            (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremise context
          [.coherenceResults, .responseLocalSetup]
          premises .responseLocalSetup .meissnerLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .responseSetup .meissnerSetup (by rfl)
        ⟨selectedLocalSetup,
          context.framework
            |>.coherence_result_retains_transverse_case_II
              coherenceResults,
          context.framework
            |>.coherence_result_supplies_case_II_factor
              coherenceResults⟩
    · exact certifyPremiseFreeStep context .supplyResponseCalculation
        .responseCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateMeissnerBridge
        .meissnerBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveResponseResults
        [.responseSetup, .responseCalculation, .meissnerBridge]
        .responseResults (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.responseSetup, .responseCalculation, .meissnerBridge]
          premises .responseSetup .meissnerSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.responseSetup, .responseCalculation, .meissnerBridge]
          premises .responseCalculation .electromagneticResponseCalculation
            (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context
          [.responseSetup, .responseCalculation, .meissnerBridge]
          premises .meissnerBridge .meissnerInterpretationBridge
            (by simp) (by rfl)
      exact atomClaim context .responseResults
        .meissnerAndNonlocalResponse (by rfl)
          (context.framework
            |>.response_calculation_and_bridge_establish_meissner_and_nonlocal_response
              setup selectedCalculation selectedBridge)
    · apply certifyPremiseAwareStep context
        .retainResponseFormulaPackage
        [.responseResults] .responseFormula (by decide)
      intro premises
      have response :=
        atomOfPremise context
          [.responseResults] premises .responseResults
          .meissnerAndNonlocalResponse (by simp) (by rfl)
      exact atomClaim context .responseFormula
        .longWavelengthMeissnerFormulaPackage (by rfl)
          (response_result_retains_printed_long_wavelength_formula_package
            context response)
    · exact certifyPremiseFreeStep context .statePenetrationBridge
        .penetrationBridge (by decide) evidenceClaim
    · apply certifyPremiseAwareStep context
        .derivePenetrationAgreement
        [.responseResults, .penetrationBridge]
        .penetrationAgreement (by decide)
      intro premises
      have results :=
        atomOfPremise context
          [.responseResults, .penetrationBridge]
          premises .responseResults .meissnerAndNonlocalResponse
            (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremise context
          [.responseResults, .penetrationBridge]
          premises .penetrationBridge .penetrationEvidenceBridge
            (by simp) (by rfl)
      exact atomClaim context .penetrationAgreement
        .penetrationDepthAgreement (by rfl)
          (context.framework
            |>.response_results_and_penetration_evidence_establish_agreement
              results selectedEvidence)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          electromagneticResponseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.coherenceFactors, .zeroTemperatureGap,
        .pairedGroundState, .attractivePairing]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact coherenceCertificate
    · exact gapCertificate
    · exact groundCertificate
    · exact attractionCertificate
  exact
    certifyRoute context .electromagneticResponse
      electromagneticResponseRoute (by rfl) dependencies stepsSound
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
      [.stateApproximationScope, .retainOpenExtensions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateApproximationScope
        .scope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainOpenExtensions
        [.scope] .openExtensions (by decide)
      intro premises
      have selectedScope :=
        atomOfPremise context [.scope] premises .scope
          .approximationScope (by simp) (by rfl)
      exact atomClaim context .openExtensions .unresolvedExtensions
        (by rfl)
          (context.framework
            |>.approximation_scope_preserves_unresolved_extensions
              selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds approximationBoundaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .approximationBoundary
    approximationBoundaryRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every BCS route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (attractionSetup : context.framework.AttractivePairingSetup)
    (attractionCalculation :
      context.framework.EffectiveAttractionCalculation)
    (groundSetup : context.framework.PairedGroundStateLocalSetup)
    (groundCalculation :
      context.framework.VariationalGroundStateCalculation)
    (persistentSetup : context.framework.PersistentCurrentLocalSetup)
    (persistentCalculation : context.framework.PersistentCurrentCalculation)
    (rearrangementRarity :
      context.framework.MacroscopicRearrangementRarityAssumption)
    (persistentBridge :
      context.framework.PersistentCurrentInterpretationBridge)
    (gapSetup : context.framework.ZeroTemperatureGapLocalSetup)
    (gapCalculation : context.framework.ZeroTemperatureGapCalculation)
    (gapBridge : context.framework.GapInterpretationBridge)
    (temperatureSetup : context.framework.FiniteTemperatureLocalSetup)
    (temperatureCalculation :
      context.framework.FiniteTemperatureCalculation)
    (temperatureLimit : context.framework.ZeroTemperatureGapFamilyLimit)
    (thermoCalculation : context.framework.ThermodynamicCalculation)
    (thermoEvidence : context.framework.EquilibriumEvidenceBridge)
    (coherenceSetup : context.framework.CoherenceFactorLocalSetup)
    (coherenceCalculation : context.framework.CoherenceFactorCalculation)
    (coherenceEvidence : context.framework.CoherenceEvidenceBridge)
    (responseSetup : context.framework.MeissnerLocalSetup)
    (responseCalculation :
      context.framework.ElectromagneticResponseCalculation)
    (meissnerBridge : context.framework.MeissnerInterpretationBridge)
    (penetrationEvidence : context.framework.PenetrationEvidenceBridge)
    (scope : context.framework.ApproximationScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have attraction :=
    attractive_pairing_route_is_semantically_realized
      context attractionSetup attractionCalculation
  have ground :=
    paired_ground_state_route_is_semantically_realized
      context attraction groundSetup groundCalculation
  have persistent :=
    persistent_current_route_is_semantically_realized
      context attraction persistentSetup persistentCalculation
        rearrangementRarity persistentBridge
  have gap :=
    zero_temperature_gap_route_is_semantically_realized
      context attraction ground gapSetup gapCalculation gapBridge
  have temperature :=
    finite_temperature_transition_route_is_semantically_realized
      context attraction ground gap temperatureSetup temperatureCalculation
        temperatureLimit
  have thermo :=
    thermodynamics_route_is_semantically_realized
      context attraction ground gap temperature
        thermoCalculation thermoEvidence
  have coherence :=
    coherence_factors_route_is_semantically_realized
      context attraction ground gap
        coherenceSetup coherenceCalculation coherenceEvidence
  have response :=
    electromagnetic_response_route_is_semantically_realized
      context attraction ground gap coherence responseSetup
        responseCalculation meissnerBridge penetrationEvidence
  have boundary :=
    approximation_boundary_route_is_semantically_realized context scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact attraction
  · exact ground
  · exact persistent
  · exact gap
  · exact temperature
  · exact thermo
  · exact coherence
  · exact response
  · exact boundary

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.BardeenCooperSchrieffer1957
