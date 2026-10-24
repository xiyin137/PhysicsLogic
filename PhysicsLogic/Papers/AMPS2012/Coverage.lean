import PhysicsLogic.Papers.AMPS2012
import PhysicsLogic.Papers.AMPS2012.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for AMPS 2012

Every source-map atom is interpreted by the primary AMPS semantics. Each
named route has a checked certificate for all of its declared outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AMPS2012

open PhysicsLogic.Logic

universe u v

structure SemanticContext (Mode : Type u) (Observer : Type v) where
  framework : Framework Mode Observer

namespace SemanticContext

variable {Mode : Type u} {Observer : Type v}

def interpretAtom
    (context : SemanticContext Mode Observer) : Atom → Prop
  | .postulate1UnitarySMatrix =>
      context.framework.Postulate1
  | .postulate2SemiclassicalExterior =>
      context.framework.Postulate2
  | .postulate3FiniteStateCount =>
      context.framework.Postulate3
  | .postulate4NoDrama =>
      context.framework.Postulate4
  | .blackHoleIsOlderThanPageTime =>
      context.framework.IsOldBlackHole
  | .selectedModeIsLowPartialWave =>
      context.framework.SelectedModeIsLowPartialWave
  | .lowModeIsAccessibleLateRadiation =>
      context.framework.SelectedModeIsAccessibleLateRadiation
  | .oldUnitaryRadiationHasDecreasingEntropy =>
      context.framework.entropy.DecreasesAfterEmission
  | .semiclassicalNoDramaMakesInteriorPairPure =>
      context.framework.entropy.InteriorPairIsPure
  | .pureInteriorPairSeparatesFromEarlyRadiation =>
      context.framework.entropy.PurePairSeparatesFromEarly
  | .outgoingModeIsThermal =>
      context.framework.entropy.LateModeIsThermal
  | .outgoingModeEntropyIsNonnegative =>
      context.framework.entropy.LateModeEntropyIsNonnegative
  | .strongSubadditivityHolds =>
      context.framework.entropy.StrongSubadditivity
  | .entropyRouteExcludesCorePostulates =>
      ¬(context.framework.Postulate1 ∧
        context.framework.Postulate2 ∧ context.framework.Postulate4)
  | .typicalHawkingStateAssumption =>
      context.framework.TypicalHawkingState
  | .observerKnowsInitialStateAndSMatrix =>
      context.framework.ObserverKnowledge
  | .earlyRadiationProjectionRepresentsLateNumber =>
      context.framework.EarlyRadiationProjectionRepresentsSelectedMode
  | .earlyRadiationPredictsLateNumber =>
      context.framework.EarlyRadiationPredictsSelectedMode
  | .postulate2EvolvesModeBackward =>
      context.framework.SelectedModeEvolvesSemiclassically
  | .selectedObserverHasNonzeroMass =>
      context.framework.SelectedObserverHasNonzeroMass
  | .observerFallInIncreasesBlackHoleMassAndEntropy =>
      context.framework.SelectedObserverFallInIncreasesBlackHoleMassAndEntropy
  | .selectedWavepacketSeparatedBeforeObserverMerge =>
      context.framework.SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge
  | .stretchedHorizonDynamicsIsCausal =>
      context.framework.SelectedModeHasCausalStretchedHorizonDynamics
  | .observerMergeDoesNotAffectSeparatedMode =>
      context.framework.SelectedModeUnaffectedByObserverMerge
  | .selectedModeHasNonzeroTransmission =>
      context.framework.SelectedModeHasNonzeroTransmission
  | .outgoingModeHasBogoliubovExpansion =>
      context.framework.SelectedModeHasBogoliubovExpansion
  | .bogoliubovTransformationMixesCreationOperators =>
      context.framework.SelectedModeHasBogoliubovMixing
  | .creationMixingNormIsPositive =>
      context.framework.SelectedCreationMixingStrengthIsPositive
  | .lateNumberStateIsFixed =>
      context.framework.SelectedLateNumberStateIsFixed
  | .fixedLateNumberStateHasZeroEigenstateDefect =>
      context.framework.FixedLateNumberHasZeroEigenstateDefect
  | .infallingVacuumBogoliubovDefectIsCalculated =>
      context.framework.InfallingVacuumBogoliubovDefectCalculation
  | .fixedLateNumberStateIsNotInfallingVacuum =>
      ¬context.framework.InfallingObserverSeesVacuum
  | .unperformedEarlyMeasurementStillExcludesInfallingVacuum =>
      context.framework.UnperformedEarlyMeasurementStillExcludesInfallingVacuum
  | .infallingObserverEncountersHighEnergyQuantum =>
      context.framework.InfallingObserverEncountersHighEnergyQuantum
  | .modeRouteExcludesCorePostulates =>
      context.framework.CausallyScopedModeIncompatibility
  | .selectedModeIsHighPartialWave =>
      context.framework.MinedModeIsHighPartialWave
  | .highModeIsExtractableByMining =>
      context.framework.extractableByMining
        context.framework.minedMode
  | .miningBackreactionIsControlled =>
      context.framework.miningBackreactionControlled
        context.framework.minedMode
  | .miningRecordJoinsLateRadiation =>
      context.framework.miningRecordIncludedInLateRadiation
        context.framework.minedMode
  | .miningMakesHighModeAccessible =>
      context.framework.MinedModeIsAccessibleLateRadiation
  | .miningExtensionExcludesNoDrama =>
      ¬context.framework.Postulate4
  | .blackHoleIsAfterScramblingBeforePageTime =>
      context.framework.IsAfterScramblingBeforePage
  | .sampledSubsystemIsExpectedToBeIntrinsicallyOld =>
      context.framework.SampledSubsystemIsIntrinsicallyOld
  | .earlyBlackHoleRequiresDramaOrNovelExteriorPhysics =>
      ¬context.framework.Postulate2 ∨ ¬context.framework.Postulate4
  | .contradictionLeavesThreeResolutionBranches =>
      context.framework.InformationLossResolution ∨
        context.framework.NovelExteriorDynamicsResolution ∨
          context.framework.FirewallResolution
  | .rindlerHorizonIsOutsideArgumentScope =>
      context.framework.RindlerCoreArgumentDoesNotApply
  | .deSitterApplicationIsLeftOpen =>
      context.framework.DeSitterApplicationRemainsOpen

def interpretFormula
    (context : SemanticContext Mode Observer)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Mode Observer) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Mode Observer) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

theorem complementarity_setup_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (postulate1 : context.framework.Postulate1)
    (postulate2 : context.framework.Postulate2)
    (postulate3 : context.framework.Postulate3)
    (postulate4 : context.framework.Postulate4)
    (old : context.framework.IsOldBlackHole)
    (low : context.framework.SelectedModeIsLowPartialWave)
    (radiated :
      context.framework.naturallyRadiated
        context.framework.selectedMode)
    (accessibility : context.framework.NaturalLowModeAccessibility) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complementaritySetup := by
  have accessible :=
    context.framework.natural_low_mode_supplies_access
      low radiated accessibility
  have postulate1Claim :
      argument.ClaimHolds context.interpretAtom .postulate1 :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .postulate1
        (.atom .postulate1UnitarySMatrix) (by rfl) postulate1
  have postulate2Claim :
      argument.ClaimHolds context.interpretAtom .postulate2 :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .postulate2
        (.atom .postulate2SemiclassicalExterior) (by rfl) postulate2
  have postulate3Claim :
      argument.ClaimHolds context.interpretAtom .postulate3 :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .postulate3
        (.atom .postulate3FiniteStateCount) (by rfl) postulate3
  have postulate4Claim :
      argument.ClaimHolds context.interpretAtom .postulate4 :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .postulate4
        (.atom .postulate4NoDrama) (by rfl) postulate4
  have oldClaim :
      argument.ClaimHolds context.interpretAtom .oldBlackHole :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .oldBlackHole
        (.atom .blackHoleIsOlderThanPageTime) (by rfl) old
  have lowClaim :
      argument.ClaimHolds context.interpretAtom .lowPartialWave :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .lowPartialWave
        (.atom .selectedModeIsLowPartialWave) (by rfl) low
  have accessibleClaim :
      argument.ClaimHolds context.interpretAtom .naturalLowModeAccess :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .naturalLowModeAccess
        (.atom .lowModeIsAccessibleLateRadiation) (by rfl) accessible
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        complementaritySetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePostulate1, .statePostulate2, .statePostulate3,
       .statePostulate4, .selectOldBlackHole, .selectLowPartialWave,
       .identifyNaturalLowMode]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePostulate1
          .postulate1 stepIdsNodup (by decide) postulate1Claim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePostulate2
          .postulate2 stepIdsNodup (by decide) postulate2Claim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePostulate3
          .postulate3 stepIdsNodup (by decide) postulate3Claim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePostulate4
          .postulate4 stepIdsNodup (by decide) postulate4Claim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .selectOldBlackHole
          .oldBlackHole stepIdsNodup (by decide) oldClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .selectLowPartialWave
          .lowPartialWave stepIdsNodup (by decide) lowClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyNaturalLowMode
          [.lowPartialWave] .naturalLowModeAccess
          stepIdsNodup (by decide)
      intro premises
      have selectedLowMode :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lowPartialWave
            (.atom .selectedModeIsLowPartialWave)
            (by rfl) (premises .lowPartialWave (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .naturalLowModeAccess
          (.atom .lowModeIsAccessibleLateRadiation)
          (by rfl)
          (accessibility selectedLowMode radiated)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .complementaritySetup
      complementaritySetupRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument complementaritySetupRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem entropy_contradiction_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (unitaryEntropy :
      context.framework.OldUnitaryRadiationEntropyPrinciple)
    (noDramaPair :
      context.framework.SemiclassicalNoDramaInteriorPairPrinciple)
    (pairFactorization :
      context.framework.PureInteriorPairFactorization)
    (thermality : context.framework.SemiclassicalExteriorThermality)
    (strongSubadditivity :
      context.framework.entropy.StrongSubadditivity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyContradiction := by
  have strongSubadditivityClaim :
      argument.ClaimHolds
        context.interpretAtom .strongSubadditivity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .strongSubadditivity
        (.atom .strongSubadditivityHolds)
        (by rfl) strongSubadditivity
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        entropyContradictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.inferEntropyDecrease, .inferPureInteriorPair,
       .separatePurePairFromEarlyRadiation,
       .establishThermalLateMode, .deriveLateModeEntropyNonnegative,
       .invokeStrongSubadditivity,
       .deriveEntropyIncompatibility]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferEntropyDecrease
          [.postulate1, .oldBlackHole, .naturalLowModeAccess]
          .entropyDecrease stepIdsNodup (by decide)
      intro premises
      have postulate1 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate1
            (.atom .postulate1UnitarySMatrix) (by rfl)
            (premises .postulate1 (by simp))
      have oldBlackHole :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .oldBlackHole
            (.atom .blackHoleIsOlderThanPageTime) (by rfl)
            (premises .oldBlackHole (by simp))
      have modeAccessible :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation) (by rfl)
            (premises .naturalLowModeAccess (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .entropyDecrease
          (.atom .oldUnitaryRadiationHasDecreasingEntropy)
          (by rfl)
          (unitaryEntropy postulate1 oldBlackHole modeAccessible)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferPureInteriorPair
          [.postulate2, .postulate4] .pureInteriorPair
          stepIdsNodup (by decide)
      intro premises
      have postulate2 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate2
            (.atom .postulate2SemiclassicalExterior) (by rfl)
            (premises .postulate2 (by simp))
      have postulate4 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate4
            (.atom .postulate4NoDrama) (by rfl)
            (premises .postulate4 (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .pureInteriorPair
          (.atom .semiclassicalNoDramaMakesInteriorPairPure)
          (by rfl) (noDramaPair postulate2 postulate4)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .separatePurePairFromEarlyRadiation
          [.pureInteriorPair] .pairSeparation stepIdsNodup (by decide)
      intro premises
      have purePair :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .pureInteriorPair
            (.atom .semiclassicalNoDramaMakesInteriorPairPure) (by rfl)
            (premises .pureInteriorPair (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .pairSeparation
          (.atom .pureInteriorPairSeparatesFromEarlyRadiation)
          (by rfl) (pairFactorization purePair)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishThermalLateMode
          [.postulate2, .naturalLowModeAccess]
          .thermalLateMode stepIdsNodup (by decide)
      intro premises
      have postulate2 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate2
            (.atom .postulate2SemiclassicalExterior) (by rfl)
            (premises .postulate2 (by simp))
      have modeAccessible :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation) (by rfl)
            (premises .naturalLowModeAccess (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .thermalLateMode
          (.atom .outgoingModeIsThermal)
          (by rfl) (thermality postulate2 modeAccessible)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLateModeEntropyNonnegative
          [.thermalLateMode] .nonnegativeLateModeEntropy
          stepIdsNodup (by decide)
      intro premises
      have selectedThermal :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .thermalLateMode
            (.atom .outgoingModeIsThermal)
            (by rfl) (premises .thermalLateMode (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nonnegativeLateModeEntropy
          (.atom .outgoingModeEntropyIsNonnegative)
          (by rfl)
          (EntropyData.thermal_late_mode_has_nonnegative_entropy
            context.framework.entropy selectedThermal)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .invokeStrongSubadditivity
          .strongSubadditivity stepIdsNodup (by decide)
            strongSubadditivityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEntropyIncompatibility
          [.entropyDecrease, .pureInteriorPair, .pairSeparation,
            .nonnegativeLateModeEntropy, .strongSubadditivity]
          .entropyIncompatibility stepIdsNodup (by decide)
      intro premises
      have decrease :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .entropyDecrease
            (.atom .oldUnitaryRadiationHasDecreasingEntropy)
            (by rfl) (premises .entropyDecrease (by simp))
      have purePair :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .pureInteriorPair
            (.atom .semiclassicalNoDramaMakesInteriorPairPure)
            (by rfl) (premises .pureInteriorPair (by simp))
      have separation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .pairSeparation
            (.atom .pureInteriorPairSeparatesFromEarlyRadiation)
            (by rfl) (premises .pairSeparation (by simp))
      have selectedNonnegativeEntropy :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonnegativeLateModeEntropy
            (.atom .outgoingModeEntropyIsNonnegative)
            (by rfl)
            (premises .nonnegativeLateModeEntropy (by simp))
      have entropyInequality :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strongSubadditivity
            (.atom .strongSubadditivityHolds)
            (by rfl) (premises .strongSubadditivity (by simp))
      have contradiction : False :=
        EntropyData.strong_subadditivity_conflict context.framework.entropy
          decrease purePair separation selectedNonnegativeEntropy
            entropyInequality
      exact False.elim contradiction
  have dependencyIds :
      routedArgument.routeDependencyIds entropyContradictionRoute =
        [.complementaritySetup] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .entropyContradiction
      entropyContradictionRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact setup
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem mode_contradiction_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (typical : context.framework.TypicalHawkingState)
    (knowledge : context.framework.ObserverKnowledge)
    (expansion :
      context.framework.SelectedModeHasBogoliubovExpansion)
    (transmissionPrinciple :
      context.framework.LowPartialWaveHasNonzeroTransmission)
    (mixingPrinciple :
      context.framework.BogoliubovExpansionHasCreationMixing)
    (projectionConstruction :
      context.framework.EarlyProjectionConstructionPrinciple)
    (prediction : context.framework.EarlyProjectionYieldsPrediction)
    (fixesNumber :
      context.framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      context.framework.SemiclassicalBackwardEvolutionPrinciple)
    (massive : context.framework.SelectedObserverHasNonzeroMass)
    (massiveBackreaction :
      context.framework.MassiveObserverBackreactionPrinciple)
    (separated :
      context.framework.SelectedModeSeparatedFromStretchedHorizonBeforeObserverMerge)
    (causal :
      context.framework.SelectedModeHasCausalStretchedHorizonDynamics)
    (backreaction :
      context.framework.SeparatedWavepacketBackreactionPrinciple)
    (eigenstateDefect :
      context.framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm :
      context.framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      context.framework.InfallingVacuumBogoliubovDefectCalculation)
    (noDramaVacuum : context.framework.NoDramaVacuumPrinciple)
    (highEnergy :
      context.framework.NonvacuumMeansHighEnergyEncounter) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modeContradiction := by
  have typicalClaim :
      argument.ClaimHolds context.interpretAtom .typicality :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .typicality
        (.atom .typicalHawkingStateAssumption) (by rfl) typical
  have knowledgeClaim :
      argument.ClaimHolds context.interpretAtom .observerKnowledge :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .observerKnowledge
        (.atom .observerKnowsInitialStateAndSMatrix) (by rfl) knowledge
  have physicalObserverMassClaim :
      argument.ClaimHolds context.interpretAtom .physicalObserverMass :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .physicalObserverMass
        (.atom .selectedObserverHasNonzeroMass)
        (by rfl) massive
  have separatedWavepacketClaim :
      argument.ClaimHolds context.interpretAtom .separatedWavepacket :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .separatedWavepacket
        (.atom .selectedWavepacketSeparatedBeforeObserverMerge)
        (by rfl) separated
  have causalHorizonClaim :
      argument.ClaimHolds context.interpretAtom .causalStretchedHorizon :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .causalStretchedHorizon
        (.atom .stretchedHorizonDynamicsIsCausal)
        (by rfl) causal
  have expansionClaim :
      argument.ClaimHolds context.interpretAtom .bogoliubovExpansion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bogoliubovExpansion
        (.atom .outgoingModeHasBogoliubovExpansion) (by rfl) expansion
  have zeroDefectClaim :
      argument.ClaimHolds context.interpretAtom .zeroEigenstateDefect :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .zeroEigenstateDefect
        (.atom .fixedLateNumberStateHasZeroEigenstateDefect)
        (by rfl) eigenstateDefect
  have vacuumCalculationClaim :
      argument.ClaimHolds context.interpretAtom .vacuumBogoliubovDefect :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .vacuumBogoliubovDefect
        (.atom .infallingVacuumBogoliubovDefectIsCalculated)
        (by rfl) vacuumCalculation
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modeContradictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTypicalityAssumption, .stateObserverKnowledge,
       .constructEarlyProjection, .predictLateNumberFromEarlyRadiation,
       .evolveModeBackward,
       .statePhysicalObserverMass, .inferObserverBackreaction,
       .selectSeparatedWavepacket, .assumeCausalStretchedHorizon,
       .closeObserverBackreactionLoophole,
       .establishModeTransmission, .stateBogoliubovExpansion,
       .invokeBogoliubovMixing, .calculateCreationMixingNorm,
       .fixLateNumberState, .identifyZeroEigenstateDefect,
       .calculateVacuumBogoliubovDefect,
       .excludeInfallingVacuum, .establishMeasurementIndependence,
       .inferHighEnergyEncounter,
       .deriveModeIncompatibility]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateTypicalityAssumption
          .typicality stepIdsNodup (by decide) typicalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateObserverKnowledge
          .observerKnowledge stepIdsNodup (by decide) knowledgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructEarlyProjection
          [.postulate1, .oldBlackHole, .typicality,
            .observerKnowledge, .naturalLowModeAccess]
          .earlyProjection stepIdsNodup (by decide)
      intro premises
      have selectedPostulate1 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate1
            (.atom .postulate1UnitarySMatrix)
            (by rfl) (premises .postulate1 (by simp))
      have selectedOldBlackHole :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .oldBlackHole
            (.atom .blackHoleIsOlderThanPageTime)
            (by rfl) (premises .oldBlackHole (by simp))
      have selectedTypicality :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .typicality
            (.atom .typicalHawkingStateAssumption)
            (by rfl) (premises .typicality (by simp))
      have selectedKnowledge :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerKnowledge
            (.atom .observerKnowsInitialStateAndSMatrix)
            (by rfl) (premises .observerKnowledge (by simp))
      have selectedAccess :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation)
            (by rfl) (premises .naturalLowModeAccess (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .earlyProjection
          (.atom .earlyRadiationProjectionRepresentsLateNumber)
          (by rfl)
          (projectionConstruction selectedPostulate1 selectedOldBlackHole
            selectedTypicality selectedKnowledge selectedAccess)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .predictLateNumberFromEarlyRadiation
          [.earlyProjection] .earlyPrediction stepIdsNodup (by decide)
      intro premises
      have selectedProjection :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .earlyProjection
            (.atom .earlyRadiationProjectionRepresentsLateNumber)
            (by rfl) (premises .earlyProjection (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .earlyPrediction
          (.atom .earlyRadiationPredictsLateNumber)
          (by rfl) (prediction selectedProjection)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .evolveModeBackward
          [.postulate2, .naturalLowModeAccess] .backwardEvolution
          stepIdsNodup (by decide)
      intro premises
      have selectedPostulate2 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate2
            (.atom .postulate2SemiclassicalExterior)
            (by rfl) (premises .postulate2 (by simp))
      have selectedAccess :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation)
            (by rfl) (premises .naturalLowModeAccess (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .backwardEvolution
          (.atom .postulate2EvolvesModeBackward)
          (by rfl) (backwardEvolution selectedPostulate2 selectedAccess)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePhysicalObserverMass
          .physicalObserverMass stepIdsNodup (by decide)
            physicalObserverMassClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferObserverBackreaction
          [.physicalObserverMass] .observerBackreaction
          stepIdsNodup (by decide)
      intro premises
      have selectedMass :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .physicalObserverMass
            (.atom .selectedObserverHasNonzeroMass)
            (by rfl) (premises .physicalObserverMass (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .observerBackreaction
          (.atom .observerFallInIncreasesBlackHoleMassAndEntropy)
          (by rfl) (massiveBackreaction selectedMass)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .selectSeparatedWavepacket
          .separatedWavepacket stepIdsNodup (by decide)
            separatedWavepacketClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeCausalStretchedHorizon
          .causalStretchedHorizon stepIdsNodup (by decide)
            causalHorizonClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .closeObserverBackreactionLoophole
          [.observerBackreaction, .postulate2, .naturalLowModeAccess,
            .separatedWavepacket, .causalStretchedHorizon]
          .observerBackreactionScope stepIdsNodup (by decide)
      intro premises
      have selectedObserverBackreaction :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerBackreaction
            (.atom .observerFallInIncreasesBlackHoleMassAndEntropy)
            (by rfl) (premises .observerBackreaction (by simp))
      have selectedPostulate2 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate2
            (.atom .postulate2SemiclassicalExterior)
            (by rfl) (premises .postulate2 (by simp))
      have selectedAccess :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation)
            (by rfl) (premises .naturalLowModeAccess (by simp))
      have selectedSeparation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .separatedWavepacket
            (.atom .selectedWavepacketSeparatedBeforeObserverMerge)
            (by rfl) (premises .separatedWavepacket (by simp))
      have selectedCausality :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .causalStretchedHorizon
            (.atom .stretchedHorizonDynamicsIsCausal)
            (by rfl) (premises .causalStretchedHorizon (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .observerBackreactionScope
          (.atom .observerMergeDoesNotAffectSeparatedMode)
          (by rfl)
          (backreaction selectedObserverBackreaction selectedPostulate2
            selectedAccess selectedSeparation selectedCausality)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishModeTransmission
          [.lowPartialWave] .modeTransmission
          stepIdsNodup (by decide)
      intro premises
      have selectedLowMode :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lowPartialWave
            (.atom .selectedModeIsLowPartialWave)
            (by rfl) (premises .lowPartialWave (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .modeTransmission
          (.atom .selectedModeHasNonzeroTransmission)
          (by rfl) (transmissionPrinciple selectedLowMode)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateBogoliubovExpansion
          .bogoliubovExpansion stepIdsNodup (by decide) expansionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .invokeBogoliubovMixing
          [.bogoliubovExpansion] .bogoliubovMixing
          stepIdsNodup (by decide)
      intro premises
      have selectedExpansion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovExpansion
            (.atom .outgoingModeHasBogoliubovExpansion)
            (by rfl) (premises .bogoliubovExpansion (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .bogoliubovMixing
          (.atom .bogoliubovTransformationMixesCreationOperators)
          (by rfl) (mixingPrinciple selectedExpansion)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateCreationMixingNorm
          [.bogoliubovExpansion, .bogoliubovMixing]
          .positiveCreationMixingNorm stepIdsNodup (by decide)
      intro premises
      have selectedExpansion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovExpansion
            (.atom .outgoingModeHasBogoliubovExpansion)
            (by rfl) (premises .bogoliubovExpansion (by simp))
      have selectedMixing :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovMixing
            (.atom .bogoliubovTransformationMixesCreationOperators)
            (by rfl) (premises .bogoliubovMixing (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .positiveCreationMixingNorm
          (.atom .creationMixingNormIsPositive)
          (by rfl) (mixingNorm selectedExpansion selectedMixing)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .fixLateNumberState
          [.earlyProjection] .fixedLateNumber
          stepIdsNodup (by decide)
      intro premises
      have selectedProjection :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .earlyProjection
            (.atom .earlyRadiationProjectionRepresentsLateNumber)
            (by rfl) (premises .earlyProjection (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .fixedLateNumber
          (.atom .lateNumberStateIsFixed)
          (by rfl) (fixesNumber selectedProjection)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyZeroEigenstateDefect
          .zeroEigenstateDefect stepIdsNodup (by decide) zeroDefectClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .calculateVacuumBogoliubovDefect
          .vacuumBogoliubovDefect stepIdsNodup (by decide)
            vacuumCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .excludeInfallingVacuum
          [.backwardEvolution, .modeTransmission, .bogoliubovExpansion,
            .positiveCreationMixingNorm, .fixedLateNumber,
            .zeroEigenstateDefect,
            .vacuumBogoliubovDefect]
          .nonvacuum stepIdsNodup (by decide)
      intro premises
      have selectedEvolution :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .backwardEvolution
            (.atom .postulate2EvolvesModeBackward)
            (by rfl) (premises .backwardEvolution (by simp))
      have selectedTransmission :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .modeTransmission
            (.atom .selectedModeHasNonzeroTransmission)
            (by rfl) (premises .modeTransmission (by simp))
      have selectedExpansion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovExpansion
            (.atom .outgoingModeHasBogoliubovExpansion)
            (by rfl) (premises .bogoliubovExpansion (by simp))
      have selectedMixingStrength :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positiveCreationMixingNorm
            (.atom .creationMixingNormIsPositive)
            (by rfl)
            (premises .positiveCreationMixingNorm (by simp))
      have selectedNumberState :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedLateNumber
            (.atom .lateNumberStateIsFixed)
            (by rfl) (premises .fixedLateNumber (by simp))
      have selectedZeroDefect :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .zeroEigenstateDefect
            (.atom .fixedLateNumberStateHasZeroEigenstateDefect)
            (by rfl) (premises .zeroEigenstateDefect (by simp))
      have selectedVacuumCalculation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .vacuumBogoliubovDefect
            (.atom .infallingVacuumBogoliubovDefectIsCalculated)
            (by rfl) (premises .vacuumBogoliubovDefect (by simp))
      have notVacuum :
          ¬context.framework.InfallingObserverSeesVacuum := by
        intro vacuum
        have positiveDefect :=
          selectedVacuumCalculation selectedExpansion selectedEvolution
            selectedTransmission selectedMixingStrength vacuum.1 vacuum.2
        have defectZero := selectedZeroDefect selectedNumberState
        rw [defectZero] at positiveDefect
        linarith
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nonvacuum
          (.atom .fixedLateNumberStateIsNotInfallingVacuum)
          (by rfl) notVacuum
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishMeasurementIndependence
          [.nonvacuum] .measurementIndependence
          stepIdsNodup (by decide)
      intro premises
      have selectedNonvacuum :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonvacuum
            (.atom .fixedLateNumberStateIsNotInfallingVacuum)
            (by rfl) (premises .nonvacuum (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .measurementIndependence
          (.atom .unperformedEarlyMeasurementStillExcludesInfallingVacuum)
          (by rfl)
          (context.framework.nonvacuum_establishes_measurement_independence
            selectedNonvacuum)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferHighEnergyEncounter
          [.nonvacuum] .highEnergyEncounter stepIdsNodup (by decide)
      intro premises
      have selectedNonvacuum :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonvacuum
            (.atom .fixedLateNumberStateIsNotInfallingVacuum)
            (by rfl) (premises .nonvacuum (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .highEnergyEncounter
          (.atom .infallingObserverEncountersHighEnergyQuantum)
          (by rfl) (highEnergy selectedNonvacuum)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveModeIncompatibility
          [.postulate4, .nonvacuum, .observerBackreaction,
            .observerBackreactionScope]
          .modeIncompatibility
          stepIdsNodup (by decide)
      intro premises
      have selectedPostulate4 :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate4
            (.atom .postulate4NoDrama)
            (by rfl) (premises .postulate4 (by simp))
      have selectedNonvacuum :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonvacuum
            (.atom .fixedLateNumberStateIsNotInfallingVacuum)
            (by rfl) (premises .nonvacuum (by simp))
      have selectedObserverBackreaction :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerBackreaction
            (.atom .observerFallInIncreasesBlackHoleMassAndEntropy)
            (by rfl) (premises .observerBackreaction (by simp))
      have selectedScope :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerBackreactionScope
            (.atom .observerMergeDoesNotAffectSeparatedMode)
            (by rfl) (premises .observerBackreactionScope (by simp))
      have contradiction : False :=
        selectedNonvacuum (noDramaVacuum selectedPostulate4)
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .modeIncompatibility
          (.atom .modeRouteExcludesCorePostulates)
          (by rfl)
          ⟨selectedObserverBackreaction, selectedScope,
            fun _ => False.elim contradiction⟩
  have dependencyIds :
      routedArgument.routeDependencyIds modeContradictionRoute =
        [.complementaritySetup] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .modeContradiction
      modeContradictionRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact setup
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem mining_extension_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (modeContradiction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modeContradiction)
    (high : context.framework.MinedModeIsHighPartialWave)
    (extractable :
      context.framework.extractableByMining
        context.framework.minedMode)
    (controlled :
      context.framework.miningBackreactionControlled
        context.framework.minedMode)
    (record :
      context.framework.miningRecordIncludedInLateRadiation
        context.framework.minedMode)
    (expansion :
      context.framework.MinedModeHasBogoliubovExpansion)
    (transmission :
      context.framework.MinedModeHasNonzeroTransmission)
    (mixing : context.framework.MinedModeHasBogoliubovMixing)
    (mining : context.framework.MiningAccessibilityPrinciple)
    (projectionConstruction :
      context.framework.EarlyProjectionConstructionForModePrinciple
        context.framework.minedMode)
    (fixesNumber :
      context.framework.ProjectionPossibilityFixesLateNumberStateForMode
        context.framework.minedMode)
    (backwardEvolution :
      context.framework.SemiclassicalBackwardEvolutionForMode
        context.framework.minedMode)
    (eigenstateDefect :
      context.framework.FixedLateNumberHasZeroEigenstateDefectForMode
        context.framework.minedMode)
    (mixingNorm :
      context.framework.CreationMixingNormCalculationForMode
        context.framework.minedMode)
    (vacuumCalculation :
      context.framework.InfallingVacuumBogoliubovDefectCalculationForMode
        context.framework.minedMode)
    (noDramaVacuum :
      context.framework.NoDramaVacuumForModePrinciple
        context.framework.minedMode) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .miningExtension := by
  have highClaim :
      argument.ClaimHolds context.interpretAtom .highPartialWave :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .highPartialWave
        (.atom .selectedModeIsHighPartialWave) (by rfl) high
  have extractableClaim :
      argument.ClaimHolds context.interpretAtom .miningExtractability :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .miningExtractability
        (.atom .highModeIsExtractableByMining) (by rfl) extractable
  have controlledClaim :
      argument.ClaimHolds context.interpretAtom .miningBackreaction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .miningBackreaction
        (.atom .miningBackreactionIsControlled) (by rfl) controlled
  have recordClaim :
      argument.ClaimHolds context.interpretAtom .miningRecord :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .miningRecord
        (.atom .miningRecordJoinsLateRadiation) (by rfl) record
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        miningExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectHighPartialWave, .establishMiningExtractability,
       .controlMiningBackreaction, .includeMiningRecord,
       .establishMiningAccess, .extendFailureOfNoDrama]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .selectHighPartialWave
          .highPartialWave stepIdsNodup (by decide) highClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .establishMiningExtractability
          .miningExtractability stepIdsNodup (by decide) extractableClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .controlMiningBackreaction
          .miningBackreaction stepIdsNodup (by decide) controlledClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .includeMiningRecord
          .miningRecord stepIdsNodup (by decide) recordClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishMiningAccess
          [.highPartialWave, .miningExtractability,
            .miningBackreaction, .miningRecord]
          .miningAccess stepIdsNodup (by decide)
      intro premises
      have selectedHigh :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .highPartialWave
            (.atom .selectedModeIsHighPartialWave)
            (by rfl) (premises .highPartialWave (by simp))
      have canExtract :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .miningExtractability
            (.atom .highModeIsExtractableByMining)
            (by rfl) (premises .miningExtractability (by simp))
      have controlledBackreaction :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .miningBackreaction
            (.atom .miningBackreactionIsControlled)
            (by rfl) (premises .miningBackreaction (by simp))
      have includedRecord :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .miningRecord
            (.atom .miningRecordJoinsLateRadiation)
            (by rfl) (premises .miningRecord (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .miningAccess
          (.atom .miningMakesHighModeAccessible) (by rfl)
          (mining selectedHigh canExtract controlledBackreaction
            includedRecord)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .extendFailureOfNoDrama
          [.postulate1, .postulate2, .oldBlackHole,
            .typicality, .observerKnowledge, .miningAccess]
          .miningNoDramaFailure stepIdsNodup (by decide)
      intro premises
      have unitary :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate1
            (.atom .postulate1UnitarySMatrix)
            (by rfl) (premises .postulate1 (by simp))
      have semiclassical :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate2
            (.atom .postulate2SemiclassicalExterior)
            (by rfl) (premises .postulate2 (by simp))
      have oldHole :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .oldBlackHole
            (.atom .blackHoleIsOlderThanPageTime)
            (by rfl) (premises .oldBlackHole (by simp))
      have typicalState :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .typicality
            (.atom .typicalHawkingStateAssumption)
            (by rfl) (premises .typicality (by simp))
      have observerKnows :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerKnowledge
            (.atom .observerKnowsInitialStateAndSMatrix)
            (by rfl) (premises .observerKnowledge (by simp))
      have accessibleMode :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .miningAccess
            (.atom .miningMakesHighModeAccessible)
            (by rfl) (premises .miningAccess (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .miningNoDramaFailure
          (.atom .miningExtensionExcludesNoDrama) (by rfl)
          (context.framework.mined_access_excludes_no_drama
            unitary semiclassical oldHole typicalState observerKnows
              accessibleMode expansion transmission mixing
              projectionConstruction fixesNumber backwardEvolution
              eigenstateDefect mixingNorm vacuumCalculation noDramaVacuum)
  have dependencyIds :
      routedArgument.routeDependencyIds miningExtensionRoute =
        [.modeContradiction, .complementaritySetup] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .miningExtension
      miningExtensionRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact modeContradiction
    · exact setup
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem scrambling_extension_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (modeContradiction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modeContradiction)
    (afterScrambling :
      context.framework.IsAfterScramblingBeforePage)
    (expectation : context.framework.ScramblingTypicalityExpectation)
    (projectionConstruction :
      context.framework.IntrinsicOldnessProjectionPrinciple)
    (fixesNumber :
      context.framework.ProjectionPossibilityFixesLateNumberState)
    (backwardEvolution :
      context.framework.SemiclassicalBackwardEvolutionPrinciple)
    (eigenstateDefect :
      context.framework.FixedLateNumberHasZeroEigenstateDefect)
    (mixingNorm :
      context.framework.CreationMixingNormCalculation)
    (vacuumCalculation :
      context.framework.InfallingVacuumBogoliubovDefectCalculation)
    (noDramaVacuum : context.framework.NoDramaVacuumPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scramblingExtension := by
  have afterClaim :
      argument.ClaimHolds context.interpretAtom .afterScrambling :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .afterScrambling
        (.atom .blackHoleIsAfterScramblingBeforePageTime)
        (by rfl) afterScrambling
  have expectationClaim :
      argument.ClaimHolds
        context.interpretAtom .intrinsicOldnessExpectation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .intrinsicOldnessExpectation
        (.atom .sampledSubsystemIsExpectedToBeIntrinsicallyOld)
        (by rfl) (expectation afterScrambling)
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scramblingExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.movePastScramblingTime, .expectIntrinsicOldness,
       .extendToEarlyBlackHole]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .movePastScramblingTime
          .afterScrambling stepIdsNodup (by decide) afterClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .expectIntrinsicOldness
          [.afterScrambling] .intrinsicOldnessExpectation
          stepIdsNodup (by decide)
      intro premises
      have afterTime :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .afterScrambling
            (.atom .blackHoleIsAfterScramblingBeforePageTime)
            (by rfl) (premises .afterScrambling (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .intrinsicOldnessExpectation
          (.atom .sampledSubsystemIsExpectedToBeIntrinsicallyOld)
          (by rfl) (expectation afterTime)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .extendToEarlyBlackHole
          [.postulate1, .intrinsicOldnessExpectation,
            .observerKnowledge, .naturalLowModeAccess,
            .bogoliubovExpansion, .modeTransmission, .bogoliubovMixing]
          .earlyBlackHoleAlternative stepIdsNodup (by decide)
      intro premises
      have unitary :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .postulate1
            (.atom .postulate1UnitarySMatrix)
            (by rfl) (premises .postulate1 (by simp))
      have intrinsicOld :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .intrinsicOldnessExpectation
            (.atom .sampledSubsystemIsExpectedToBeIntrinsicallyOld)
            (by rfl)
            (premises .intrinsicOldnessExpectation (by simp))
      have observerKnows :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .observerKnowledge
            (.atom .observerKnowsInitialStateAndSMatrix)
            (by rfl) (premises .observerKnowledge (by simp))
      have accessibleMode :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .naturalLowModeAccess
            (.atom .lowModeIsAccessibleLateRadiation)
            (by rfl) (premises .naturalLowModeAccess (by simp))
      have selectedExpansion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovExpansion
            (.atom .outgoingModeHasBogoliubovExpansion)
            (by rfl) (premises .bogoliubovExpansion (by simp))
      have selectedTransmission :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .modeTransmission
            (.atom .selectedModeHasNonzeroTransmission)
            (by rfl) (premises .modeTransmission (by simp))
      have selectedMixing :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bogoliubovMixing
            (.atom .bogoliubovTransformationMixesCreationOperators)
            (by rfl) (premises .bogoliubovMixing (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .earlyBlackHoleAlternative
          (.atom .earlyBlackHoleRequiresDramaOrNovelExteriorPhysics)
          (by rfl)
          (context.framework.after_scrambling_extension
            unitary intrinsicOld observerKnows accessibleMode
              selectedExpansion selectedTransmission selectedMixing
              projectionConstruction fixesNumber
              backwardEvolution eigenstateDefect mixingNorm
              vacuumCalculation noDramaVacuum)
  have dependencyIds :
      routedArgument.routeDependencyIds scramblingExtensionRoute =
        [.modeContradiction, .complementaritySetup] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .scramblingExtension
      scramblingExtensionRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact modeContradiction
    · exact setup
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem resolutions_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (entropyContradiction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyContradiction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resolutions := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        resolutionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateResolutionTrilemma]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .stateResolutionTrilemma
        [.entropyIncompatibility] .resolutionTrilemma
        (by decide) (by decide)
    intro premises
    have contradiction :=
      PaperArgument.formula_eval_of_claimHolds
        argument context.interpretAtom .entropyIncompatibility
          (.atom .entropyRouteExcludesCorePostulates)
          (by rfl) (premises .entropyIncompatibility (by simp))
    exact PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .resolutionTrilemma
        (.atom .contradictionLeavesThreeResolutionBranches)
        (by rfl) (context.framework.resolution_trilemma contradiction)
  have dependencyIds :
      routedArgument.routeDependencyIds resolutionsRoute =
        [.entropyContradiction, .complementaritySetup] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .resolutions resolutionsRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact entropyContradiction
    · exact setup
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem horizon_scope_route_is_semantically_realized
    (context : SemanticContext Mode Observer)
    (rindlerInfiniteEntropy :
      ¬context.framework.finiteEntropy .rindler)
    (rindlerDoesNotEvaporate :
      ¬context.framework.evaporates .rindler)
    (rindlerExcluded :
      context.framework.horizonArgumentStatus .rindler = .excluded)
    (deSitterFinite : context.framework.finiteEntropy .deSitter)
    (deSitterDoesNotEvaporate :
      ¬context.framework.evaporates .deSitter)
    (deSitterOpen :
      context.framework.horizonArgumentStatus .deSitter = .open) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .horizonScope := by
  have rindler :=
    context.framework.rindler_is_outside_evaporation_scope
      rindlerInfiniteEntropy rindlerDoesNotEvaporate rindlerExcluded
  have deSitter : context.framework.DeSitterApplicationRemainsOpen :=
    ⟨deSitterFinite, deSitterDoesNotEvaporate, deSitterOpen⟩
  have rindlerClaim :
      argument.ClaimHolds context.interpretAtom .rindlerExclusion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .rindlerExclusion
        (.atom .rindlerHorizonIsOutsideArgumentScope)
        (by rfl) rindler
  have deSitterClaim :
      argument.ClaimHolds context.interpretAtom .deSitterOpenProblem :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .deSitterOpenProblem
        (.atom .deSitterApplicationIsLeftOpen)
        (by rfl) deSitter
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        horizonScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.delimitRindlerScope, .leaveDeSitterOpen]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .delimitRindlerScope
          .rindlerExclusion stepIdsNodup (by decide) rindlerClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .leaveDeSitterOpen
          .deSitterOpenProblem stepIdsNodup (by decide) deSitterClaim
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .horizonScope horizonScopeRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument horizonScopeRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (entropy :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyContradiction)
    (mode :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modeContradiction)
    (mining :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .miningExtension)
    (scrambling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scramblingExtension)
    (resolutions :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .resolutions)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .horizonScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.AMPS2012
