import PhysicsLogic.Papers.SeibergWitten1994
import PhysicsLogic.Papers.SeibergWitten1994.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Seiberg-Witten 1994

Every source-map atom receives proposition-valued paper-local semantics.
Every route has a checked realization theorem whose physical and mathematical
inputs remain explicit parameters.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : SWTypes) where
  framework : Framework T
  monopolePatch : MonopolePatch T.Value
  monopoleVacuum : MonopoleVacuum T.Value

namespace SemanticContext

variable {T : SWTypes}
variable [AddCommGroup T.Period] [Norm T.Period]
variable [CommRing T.Value] [IsDomain T.Value]

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .theoryScope =>
      context.framework.PureN2SU2YangMills
  | .asymptoticFreedomCalculation =>
      context.framework.PureTheoryAsymptoticFreedomCalculation
  | .asymptoticFreedom =>
      context.framework.AsymptoticallyFree
  | .quantumZ2Calculation =>
      context.framework.PureTheoryQuantumZ2Calculation
  | .quantumZ2Symmetry =>
      context.framework.HasQuantumZ2Symmetry
  | .electricMetricObstructionCalculation =>
      context.framework.PureTheoryElectricMetricObstructionCalculation
  | .electricMetricObstruction =>
      context.framework.GlobalElectricMetricObstruction
  | .electromagneticChargeDictionary =>
      Framework.PaperChargeDictionary
  | .quantumCentralChargeFormula =>
      context.framework.QuantumCentralChargeFormula
  | .bpsMassPrinciple =>
      context.framework.BPSMassPrinciple
  | .minimalSingularityAssumption =>
      context.framework.MinimalSingularityHypothesis
  | .masslessMonopoleDyonAssumption =>
      context.framework.MasslessMonopoleDyonHypothesis
  | .monopolePointElectricPeriodNonzero =>
      context.framework.MonopolePointHasNonzeroElectricPeriod
  | .noMasslessSelectedElectron =>
      context.framework.NoMasslessSelectedElectronAtMonopolePoint
  | .originalElectricPhotonObstructionPrinciple =>
      context.framework.OriginalElectricPhotonObstructionPrinciple
  | .originalElectricPhotonObstruction =>
      context.framework.OriginalElectricPhotonMonopoleObstruction
  | .vanishingPeriodConclusion =>
      context.framework.VanishingPeriodConditions
  | .mutualLocalityRequiredForCommonDescription =>
      context.framework.MutualLocalityRequiredForCommonDescription
  | .localDescriptionObstruction =>
      context.framework.NoCommonLocalDescriptionForMonopoleAndDyon
  | .infinityWittenEffectCalculation =>
      context.framework.InfinityWittenEffectCalculation
  | .infinityWittenEffectOrigin =>
      context.framework.InfinityWittenEffectOrigin
  | .infinityMonodromyFromAsymptoticFreedom =>
      context.framework.InfinityMonodromyFromAsymptoticFreedom
  | .infinityMonodromyCalculation =>
      context.framework.monodromyDerivedFromAsymptoticFreedom
          (context.framework.monodromyAt .infinity) ∧
        context.framework.monodromyAt .infinity =
          ElectromagneticMonodromy.infinity
  | .masslessMonopoleMonodromyPrinciple =>
      context.framework.MasslessMonopoleMonodromyPrinciple
  | .monopoleMonodromyCalculation =>
      context.framework.monodromyGeneratedByCharge
          ElectromagneticCharge.monopole
            (context.framework.monodromyAt .monopole) ∧
        context.framework.monodromyAt .monopole =
          ElectromagneticMonodromy.monopole
  | .threeSingularityMonodromyPrinciple =>
      context.framework.ThreeSingularityMonodromyPrinciple
  | .threeMonodromyComposition =>
      (context.framework.monodromyAt .monopole).compose
          (context.framework.monodromyAt .dyon) =
        context.framework.monodromyAt .infinity
  | .dyonIdentificationPrinciple =>
      context.framework.DyonIdentificationPrinciple
  | .dyonMonodromyConclusion =>
      context.framework.monodromyGeneratedByCharge
          ElectromagneticCharge.dyon
            (context.framework.monodromyAt .dyon) ∧
        context.framework.monodromyAt .dyon =
          ElectromagneticMonodromy.dyon
  | .monopoleDualDescriptionPrinciple =>
      context.framework.MonopoleDualDescriptionPrinciple
  | .infraredFreedomOfMagneticDescription =>
      context.framework.InfraredFreedomOfMagneticDescription
  | .weakMagneticDescription =>
      context.framework.MonopoleOnlyWeakMagneticDescription
  | .connectedInfraredMonopoleSector =>
      context.framework.InfraredMonopoleSector
  | .ellipticCurveConstructionData =>
      context.framework.EllipticCurveConstructionData
  | .ellipticCurveConstruction =>
      context.framework.ProposedSolutionUsesPaperCurve ∧
        context.framework.PhysicalFinitePointsHavePaperCoordinates ∧
        context.framework.FiniteCurveSingularitiesMatchPhysicalPoints
  | .differentialConstruction =>
      context.framework.ProposedSolutionUsesSeibergWittenDifferential ∧
        context.framework.DifferentialDerivativeIsHolomorphic
  | .periodIdentification =>
      context.framework.ElectricMagneticVariablesAreCurvePeriods
  | .ellipticPeriodEvaluationContract =>
      context.framework.EllipticPeriodEvaluation
  | .periodEvaluation =>
      context.framework.EllipticCurvePeriodCalculation
  | .uniquenessUnderReconstructionInputs =>
      context.framework.UniquenessUnderReconstructionInputs
  | .periodSolutionDeterminesBPSMasses =>
      context.framework.PeriodSolutionDeterminesBPSMasses
  | .exactLowEnergySolution =>
      context.framework.ExactLowEnergySolution
  | .n1MassDeformation =>
      context.framework.N1MassDeformation
  | .localMonopoleFieldIdentificationPrinciple =>
      context.framework.LocalMonopoleFieldIdentificationPrinciple
  | .nontrivialMonopoleDeformationData =>
      context.monopoleVacuum.HasNontrivialDeformationData
        context.monopolePatch
  | .monopoleNonrenormalizationPrinciple =>
      context.framework.NonrenormalizationPrinciple
        context.monopolePatch
  | .monopoleVacuumEquationCalculation =>
      Framework.MonopoleVacuumEquationCalculation
        context.monopolePatch context.monopoleVacuum
  | .magneticHiggsPrinciple =>
      context.framework.MagneticHiggsPrinciple
  | .higgsMechanismMassGapPrinciple =>
      context.framework.HiggsMechanismGivesMassGap
  | .monopoleConfinementPrinciple =>
      context.framework.MonopoleCondensationConfinesElectricCharge
  | .pureTheoryN2ChiralAnomalyCalculation =>
      context.framework.PureTheoryN2ChiralAnomalyCalculation
  | .massDeformationZ4SelectionCalculation =>
      context.framework.MassDeformationZ4SelectionCalculation
  | .dyonCondensationFromSingularityPrinciple =>
      context.framework.DyonCondensationFromSingularityPrinciple
  | .twoSingularitiesGiveTwoVacuaPrinciple =>
      context.framework.TwoSingularitiesGiveTwoVacua
        context.monopolePatch context.monopoleVacuum
  | .chiralBreakingVacuumCountRule =>
      context.framework.ChiralBreakingVacuumCountRule
  | .n2ChiralAnomalyCalculation =>
      context.framework.N2ChiralAnomalyCalculation
  | .massDeformationSelectsExactZ4 =>
      context.framework.N1MassDeformationSelectsZ4
  | .spontaneousChiralZ4ToZ2 =>
      context.framework.SpontaneousChiralZ4ToZ2
  | .localMonopoleMatter =>
      context.monopolePatch.HasMonopoleMatterContent
  | .localFieldIdentification =>
      context.framework.LocalMonopoleHypermultipletRepresentsInfraredSector
        context.monopolePatch
  | .exactDeformedSuperpotential =>
      context.monopolePatch.HasExactSuperpotential
  | .deformedVacuumEquations =>
      context.monopoleVacuum.SatisfiesVacuumEquations
        context.monopolePatch
  | .monopoleCondensate =>
      context.monopoleVacuum.RealizesChargeCondensate
        context.monopolePatch ElectromagneticCharge.monopole
  | .deformedVacuumAtMonopolePoint =>
      context.monopoleVacuum.LiesAtMonopolePoint
  | .magneticHiggsConclusion =>
      context.framework.MagneticHiggsAtMonopolePoint
  | .massGapConclusion =>
      context.framework.DeformedTheoryHasMassGap
  | .electricConfinementConclusion =>
      context.framework.ConfinesElectricCharge
  | .dyonCondensation =>
      context.framework.DyonCondensation
  | .twoVacuumCalculation =>
      context.framework.HasTwoIsolatedVacua
  | .chiralBreakingPattern =>
      context.framework.ChiralZ4BreaksToZ2
  | .vacuumCountAgreement =>
      context.framework.ChiralBreakingMatchesTwoVacua
  | .bpsMassSpectrumJumpingPrinciple =>
      context.framework.BPSMassDiscussionAllowsSpectrumJumping
  | .spectrumJumpingGlobalObstructionPrinciple =>
      context.framework.SpectrumJumpingObstructsGlobalMonodromyInvariance
  | .realAxisPeriodRealitySetup =>
      context.framework.RealAxisMonopoleDyonPeriodRealitySetup
  | .realAxisPeriodRatioCalculation =>
      context.framework.RealAxisPeriodRatioCalculation
  | .realAxisPeriodAnalysis =>
      context.framework.RealAxisMonopoleDyonPeriodAnalysis
  | .realAxisNoJumpCalculation =>
      context.framework.RealAxisNoJumpCalculation
  | .spectrumJumping =>
      context.framework.BPSSpectrumCanJump
  | .noGlobalSpectrumInvariance =>
      ¬context.framework.BPSSpectrumIsGloballyMonodromyInvariant
  | .semiclassicalGaugeHiggsStates =>
      context.framework.SemiclassicalMonopoleDyonStatesExist
  | .realAxisAvoidsJumping =>
      context.framework.RealAxisNoJumpResult
  | .noJumpBranchContinuity =>
      context.framework.SemiclassicalContinuationPrinciple
  | .semiclassicalSupport =>
      context.framework.SemiclassicalOriginOfSingularityParticles

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

omit [IsDomain T.Value] in
theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

omit [IsDomain T.Value] in
private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

omit [IsDomain T.Value] in
private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

omit [IsDomain T.Value] in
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

omit [IsDomain T.Value] in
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

omit [IsDomain T.Value] in
theorem local_duality_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.PureN2SU2YangMills)
    (asymptoticCalculation :
      context.framework.PureTheoryAsymptoticFreedomCalculation)
    (z2Calculation :
      context.framework.PureTheoryQuantumZ2Calculation)
    (metricCalculation :
      context.framework.PureTheoryElectricMetricObstructionCalculation)
    (centralCharge : context.framework.QuantumCentralChargeFormula)
    (massPrinciple : context.framework.BPSMassPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localDualityAndBPS := by
  have scopeClaim :=
    atomClaim context .theory .theoryScope (by rfl) scope
  have asymptoticCalculationClaim :=
    atomClaim context .asymptoticCalculation
      .asymptoticFreedomCalculation (by rfl) asymptoticCalculation
  have z2CalculationClaim :=
    atomClaim context .z2Calculation .quantumZ2Calculation
      (by rfl) z2Calculation
  have metricCalculationClaim :=
    atomClaim context .metricCalculation
      .electricMetricObstructionCalculation (by rfl) metricCalculation
  have chargeClaim :=
    atomClaim context .charges .electromagneticChargeDictionary
      (by rfl) Framework.paper_charge_dictionary
  have centralClaim :=
    atomClaim context .centralCharge .quantumCentralChargeFormula
      (by rfl) centralCharge
  have massClaim :=
    atomClaim context .bpsMass .bpsMassPrinciple
      (by rfl) massPrinciple
  have stepsSound :
      argument.StepsSound
        context.interpretAtom localDualityAndBPSRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specifyTheory, .supplyAsymptoticCalculation,
       .establishAsymptoticFreedom, .supplyZ2Calculation,
       .stateQuantumZ2, .supplyMetricCalculation,
       .deriveMetricObstruction, .defineCharges,
       .importCentralCharge, .importBPSMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .specifyTheory
        .theory (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .supplyAsymptoticCalculation
        .asymptoticCalculation (by decide) asymptoticCalculationClaim
    · apply certifyPremiseAwareStep context .establishAsymptoticFreedom
        [.theory, .asymptoticCalculation] .asymptotic (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.theory, .asymptoticCalculation] premises .theory
          .theoryScope (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.theory, .asymptoticCalculation] premises .asymptoticCalculation
          .asymptoticFreedomCalculation (by simp) (by rfl)
      exact atomClaim context .asymptotic .asymptoticFreedom (by rfl)
        (context.framework
          |>.pure_theory_calculation_establishes_asymptotic_freedom
            scopeFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyZ2Calculation
        .z2Calculation (by decide) z2CalculationClaim
    · apply certifyPremiseAwareStep context .stateQuantumZ2
        [.theory, .z2Calculation] .z2 (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.theory, .z2Calculation] premises .theory .theoryScope
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.theory, .z2Calculation] premises .z2Calculation
          .quantumZ2Calculation (by simp) (by rfl)
      exact atomClaim context .z2 .quantumZ2Symmetry (by rfl)
        (context.framework
          |>.pure_theory_calculation_establishes_quantum_z2
            scopeFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyMetricCalculation
        .metricCalculation (by decide) metricCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMetricObstruction
        [.theory, .metricCalculation] .metric (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.theory, .metricCalculation] premises .theory .theoryScope
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.theory, .metricCalculation] premises .metricCalculation
          .electricMetricObstructionCalculation (by simp) (by rfl)
      exact atomClaim context .metric .electricMetricObstruction (by rfl)
        (context.framework
          |>.pure_theory_calculation_establishes_electric_metric_obstruction
            scopeFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .defineCharges
        .charges (by decide) chargeClaim
    · exact certifyPremiseFreeStep context .importCentralCharge
        .centralCharge (by decide) centralClaim
    · exact certifyPremiseFreeStep context .importBPSMass
        .bpsMass (by decide) massClaim
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .localDualityAndBPS
        localDualityAndBPSRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        localDualityAndBPSRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

omit [IsDomain T.Value] in
theorem singularity_reconstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (minimal : context.framework.MinimalSingularityHypothesis)
    (particles : context.framework.MasslessMonopoleDyonHypothesis)
    (electricPeriodNonzero :
      context.framework.MonopolePointHasNonzeroElectricPeriod)
    (electricPhotonObstruction :
      context.framework.OriginalElectricPhotonObstructionPrinciple)
    (wittenEffect :
      context.framework.InfinityWittenEffectCalculation)
    (infinity :
      context.framework.InfinityMonodromyFromAsymptoticFreedom)
    (monopole :
      context.framework.MasslessMonopoleMonodromyPrinciple)
    (locality :
      context.framework.MutualLocalityRequiredForCommonDescription)
    (composition :
      context.framework.ThreeSingularityMonodromyPrinciple)
    (dyonIdentification :
      context.framework.DyonIdentificationPrinciple)
    (duality : context.framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      context.framework.InfraredFreedomOfMagneticDescription) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularityReconstruction := by
  have minimalClaim :=
    atomClaim context .minimalSingularities
      .minimalSingularityAssumption (by rfl) minimal
  have particlesClaim :=
    atomClaim context .masslessParticles
      .masslessMonopoleDyonAssumption (by rfl) particles
  have monopolePointScopeClaim :=
    atomClaim context .monopolePointScope
      .monopolePointElectricPeriodNonzero (by rfl)
        electricPeriodNonzero
  have electricPhotonPrincipleClaim :=
    atomClaim context .electricPhotonPrinciple
      .originalElectricPhotonObstructionPrinciple (by rfl)
        electricPhotonObstruction
  have wittenEffectCalculationClaim :=
    atomClaim context .wittenEffectCalculation
      .infinityWittenEffectCalculation (by rfl) wittenEffect
  have infinityCalculationClaim :=
    atomClaim context .infinityCalculation
      .infinityMonodromyFromAsymptoticFreedom (by rfl) infinity
  have monopoleCalculationClaim :=
    atomClaim context .monopoleCalculation
      .masslessMonopoleMonodromyPrinciple (by rfl) monopole
  have localityPrincipleClaim :=
    atomClaim context .localityPrinciple
      .mutualLocalityRequiredForCommonDescription (by rfl) locality
  have compositionPrincipleClaim :=
    atomClaim context .compositionPrinciple
      .threeSingularityMonodromyPrinciple (by rfl) composition
  have dyonIdentificationClaim :=
    atomClaim context .dyonIdentification
      .dyonIdentificationPrinciple (by rfl) dyonIdentification
  have dualityPrincipleClaim :=
    atomClaim context .dualityPrinciple
      .monopoleDualDescriptionPrinciple (by rfl) duality
  have infraredFreedomPrincipleClaim :=
    atomClaim context .infraredFreedomPrinciple
      .infraredFreedomOfMagneticDescription (by rfl) infraredFreedom
  have stepsSound :
      argument.StepsSound context.interpretAtom
        singularityReconstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assumeMinimalSingularities, .assumeMasslessParticles,
       .retainMonopolePointScope, .supplyElectricPhotonPrinciple,
       .supplyWittenEffectCalculation, .supplyInfinityCalculation,
       .supplyMonopoleCalculation, .supplyLocalityPrinciple,
       .supplyCompositionPrinciple, .supplyDyonIdentification,
       .supplyDualityPrinciple, .supplyInfraredFreedomPrinciple,
       .excludeMasslessSelectedElectron, .excludeOriginalElectricPhoton,
       .deriveVanishingPeriods, .deriveLocalityObstruction,
       .calculateInfinityMonodromy, .calculateInfinityWittenEffect,
       .calculateMonopoleMonodromy,
       .composeMonodromies, .deriveDyonMonodromy,
       .passToMagneticDescription, .assembleInfraredMonopole]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .assumeMinimalSingularities
        .minimalSingularities (by decide) minimalClaim
    · exact certifyPremiseFreeStep context .assumeMasslessParticles
        .masslessParticles (by decide) particlesClaim
    · exact certifyPremiseFreeStep context .retainMonopolePointScope
        .monopolePointScope (by decide) monopolePointScopeClaim
    · exact certifyPremiseFreeStep context .supplyElectricPhotonPrinciple
        .electricPhotonPrinciple (by decide) electricPhotonPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyWittenEffectCalculation
        .wittenEffectCalculation (by decide) wittenEffectCalculationClaim
    · exact certifyPremiseFreeStep context .supplyInfinityCalculation
        .infinityCalculation (by decide) infinityCalculationClaim
    · exact certifyPremiseFreeStep context .supplyMonopoleCalculation
        .monopoleCalculation (by decide) monopoleCalculationClaim
    · exact certifyPremiseFreeStep context .supplyLocalityPrinciple
        .localityPrinciple (by decide) localityPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyCompositionPrinciple
        .compositionPrinciple (by decide) compositionPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyDyonIdentification
        .dyonIdentification (by decide) dyonIdentificationClaim
    · exact certifyPremiseFreeStep context .supplyDualityPrinciple
        .dualityPrinciple (by decide) dualityPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyInfraredFreedomPrinciple
        .infraredFreedomPrinciple (by decide)
          infraredFreedomPrincipleClaim
    · apply certifyPremiseAwareStep context .excludeMasslessSelectedElectron
        [.monopolePointScope, .centralCharge, .bpsMass]
          .electronMassExclusion (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.monopolePointScope, .centralCharge, .bpsMass] premises
          .monopolePointScope .monopolePointElectricPeriodNonzero
          (by simp) (by rfl)
      have centralFromPremises := atomOfPremise context
        [.monopolePointScope, .centralCharge, .bpsMass] premises
          .centralCharge .quantumCentralChargeFormula (by simp) (by rfl)
      have massFromPremises := atomOfPremise context
        [.monopolePointScope, .centralCharge, .bpsMass] premises
          .bpsMass .bpsMassPrinciple (by simp) (by rfl)
      exact atomClaim context .electronMassExclusion
        .noMasslessSelectedElectron (by rfl)
          (context.framework
            |>.nonzero_electric_period_excludes_massless_selected_electron
              scopeFromPremises centralFromPremises massFromPremises)
    · apply certifyPremiseAwareStep context .excludeOriginalElectricPhoton
        [.masslessParticles, .electricPhotonPrinciple]
          .electricPhotonObstruction (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .electricPhotonPrinciple] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.masslessParticles, .electricPhotonPrinciple] premises
          .electricPhotonPrinciple
          .originalElectricPhotonObstructionPrinciple
          (by simp) (by rfl)
      exact atomClaim context .electricPhotonObstruction
        .originalElectricPhotonObstruction (by rfl)
          (principleFromPremises particlesFromPremises.1)
    · apply certifyPremiseAwareStep context .deriveVanishingPeriods
        [.masslessParticles, .centralCharge, .bpsMass]
          .vanishingPeriods (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have centralFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass] premises
          .centralCharge .quantumCentralChargeFormula (by simp) (by rfl)
      have massFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass] premises
          .bpsMass .bpsMassPrinciple (by simp) (by rfl)
      exact atomClaim context .vanishingPeriods .vanishingPeriodConclusion
        (by rfl)
          (context.framework.massless_singularity_particles_fix_vanishing_periods
            particlesFromPremises centralFromPremises massFromPremises)
    · apply certifyPremiseAwareStep context .deriveLocalityObstruction
        [.localityPrinciple] .localityObstruction (by decide)
      intro premises
      have localityFromPremises := atomOfPremise context
        [.localityPrinciple] premises .localityPrinciple
          .mutualLocalityRequiredForCommonDescription (by simp) (by rfl)
      exact atomClaim context .localityObstruction
        .localDescriptionObstruction (by rfl)
          (context.framework
            |>.monopole_and_dyon_require_distinct_local_descriptions
              localityFromPremises)
    · apply certifyPremiseAwareStep context .calculateInfinityMonodromy
        [.asymptotic, .infinityCalculation] .infinityMonodromy
          (by decide)
      intro premises
      have asymptoticFromPremises := atomOfPremise context
        [.asymptotic, .infinityCalculation] premises .asymptotic
          .asymptoticFreedom (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.asymptotic, .infinityCalculation] premises
          .infinityCalculation .infinityMonodromyFromAsymptoticFreedom
          (by simp) (by rfl)
      exact atomClaim context .infinityMonodromy
        .infinityMonodromyCalculation (by rfl)
          (calculationFromPremises asymptoticFromPremises)
    · apply certifyPremiseAwareStep context
        .calculateInfinityWittenEffect
        [.asymptotic, .wittenEffectCalculation] .wittenEffectAtInfinity
          (by decide)
      intro premises
      have asymptoticFromPremises := atomOfPremise context
        [.asymptotic, .wittenEffectCalculation] premises .asymptotic
          .asymptoticFreedom (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.asymptotic, .wittenEffectCalculation] premises
          .wittenEffectCalculation .infinityWittenEffectCalculation
          (by simp) (by rfl)
      exact atomClaim context .wittenEffectAtInfinity
        .infinityWittenEffectOrigin (by rfl)
          (context.framework
            |>.asymptotic_theta_circuit_explains_t_minus_two_factor
              asymptoticFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .calculateMonopoleMonodromy
        [.masslessParticles, .monopoleCalculation] .monopoleMonodromy
          (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCalculation] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCalculation] premises
          .monopoleCalculation .masslessMonopoleMonodromyPrinciple
          (by simp) (by rfl)
      exact atomClaim context .monopoleMonodromy
        .monopoleMonodromyCalculation (by rfl)
          (calculationFromPremises particlesFromPremises.1)
    · apply certifyPremiseAwareStep context .composeMonodromies
        [.minimalSingularities, .compositionPrinciple]
          .monodromyComposition (by decide)
      intro premises
      have minimalFromPremises := atomOfPremise context
        [.minimalSingularities, .compositionPrinciple] premises
          .minimalSingularities .minimalSingularityAssumption
          (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.minimalSingularities, .compositionPrinciple] premises
          .compositionPrinciple .threeSingularityMonodromyPrinciple
          (by simp) (by rfl)
      exact atomClaim context .monodromyComposition
        .threeMonodromyComposition (by rfl)
          (principleFromPremises minimalFromPremises)
    · apply certifyPremiseAwareStep context .deriveDyonMonodromy
        [.monodromyComposition, .infinityMonodromy,
         .monopoleMonodromy, .dyonIdentification]
          .dyonMonodromy (by decide)
      intro premises
      have compositionFromPremises := atomOfPremise context
        [.monodromyComposition, .infinityMonodromy,
         .monopoleMonodromy, .dyonIdentification] premises
          .monodromyComposition .threeMonodromyComposition
          (by simp) (by rfl)
      have infinityFromPremises := atomOfPremise context
        [.monodromyComposition, .infinityMonodromy,
         .monopoleMonodromy, .dyonIdentification] premises
          .infinityMonodromy .infinityMonodromyCalculation
          (by simp) (by rfl)
      have monopoleFromPremises := atomOfPremise context
        [.monodromyComposition, .infinityMonodromy,
         .monopoleMonodromy, .dyonIdentification] premises
          .monopoleMonodromy .monopoleMonodromyCalculation
          (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.monodromyComposition, .infinityMonodromy,
         .monopoleMonodromy, .dyonIdentification] premises
          .dyonIdentification .dyonIdentificationPrinciple
          (by simp) (by rfl)
      have dyonMatrix :=
        context.framework.three_singularity_composition_forces_dyon_matrix
          infinityFromPremises.2 monopoleFromPremises.2
            compositionFromPremises
      exact atomClaim context .dyonMonodromy .dyonMonodromyConclusion
        (by rfl) ⟨identificationFromPremises dyonMatrix, dyonMatrix⟩
    · apply certifyPremiseAwareStep context .passToMagneticDescription
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple]
          .weakMagnetic (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .monopolePointScope .monopolePointElectricPeriodNonzero
          (by simp) (by rfl)
      have electronFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .electronMassExclusion .noMasslessSelectedElectron
          (by simp) (by rfl)
      have photonFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .electricPhotonObstruction .originalElectricPhotonObstruction
          (by simp) (by rfl)
      have dualityFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .dualityPrinciple .monopoleDualDescriptionPrinciple
          (by simp) (by rfl)
      have infraredFromPremises := atomOfPremise context
        [.masslessParticles, .monopolePointScope,
         .electronMassExclusion, .electricPhotonObstruction,
         .dualityPrinciple, .infraredFreedomPrinciple] premises
          .infraredFreedomPrinciple
          .infraredFreedomOfMagneticDescription (by simp) (by rfl)
      exact atomClaim context .weakMagnetic .weakMagneticDescription
        (by rfl)
          (context.framework
            |>.massless_monopole_and_checked_isolation_realize_monopole_only_weak_magnetic_description
              particlesFromPremises.1 scopeFromPremises
              electronFromPremises photonFromPremises
              dualityFromPremises infraredFromPremises)
    · apply certifyPremiseAwareStep context .assembleInfraredMonopole
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic]
          .infraredMonopole (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have centralFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic] premises
          .centralCharge .quantumCentralChargeFormula (by simp) (by rfl)
      have massFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic] premises
          .bpsMass .bpsMassPrinciple (by simp) (by rfl)
      have monopoleFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic] premises
          .monopoleMonodromy .monopoleMonodromyCalculation
          (by simp) (by rfl)
      have weakFromPremises := atomOfPremise context
        [.masslessParticles, .centralCharge, .bpsMass,
         .monopoleMonodromy, .weakMagnetic] premises
          .weakMagnetic .weakMagneticDescription (by simp) (by rfl)
      exact atomClaim context .infraredMonopole
        .connectedInfraredMonopoleSector (by rfl)
          (context.framework
            |>.massless_monopole_and_checked_description_realize_infrared_sector
              particlesFromPremises.1 centralFromPremises
              massFromPremises monopoleFromPremises weakFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.localDualityAndBPS] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact localRoute
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .singularityReconstruction
        singularityReconstructionRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

omit [IsDomain T.Value] in
theorem exact_solution_route_is_semantically_realized
    (context : SemanticContext T)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularityRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (construction : context.framework.EllipticCurveConstructionData)
    (evaluation : context.framework.EllipticPeriodEvaluation)
    (uniqueness :
      context.framework.UniquenessUnderReconstructionInputs)
    (massDictionary :
      context.framework.PeriodSolutionDeterminesBPSMasses) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSolution := by
  have constructionClaim :=
    atomClaim context .constructionData .ellipticCurveConstructionData
      (by rfl) construction
  have evaluationClaim :=
    atomClaim context .periodEvaluationContract
      .ellipticPeriodEvaluationContract (by rfl) evaluation
  have uniquenessClaim :=
    atomClaim context .uniquenessContract
      .uniquenessUnderReconstructionInputs (by rfl) uniqueness
  have massDictionaryClaim :=
    atomClaim context .massDictionaryContract
      .periodSolutionDeterminesBPSMasses (by rfl) massDictionary
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactSolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyConstructionData, .constructCurve,
       .selectDifferential, .identifyPeriods,
       .supplyPeriodEvaluation, .evaluatePeriods,
       .supplyUniqueness, .supplyMassDictionary,
       .concludeExactSolution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyConstructionData
        .constructionData (by decide) constructionClaim
    · apply certifyPremiseAwareStep context .constructCurve
        [.constructionData] .curve (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.constructionData] premises .constructionData
          .ellipticCurveConstructionData (by simp) (by rfl)
      exact atomClaim context .curve .ellipticCurveConstruction
        (by rfl)
          (context.framework
            |>.elliptic_construction_data_supplies_curve
              constructionFromPremises)
    · apply certifyPremiseAwareStep context .selectDifferential
        [.constructionData] .differential (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.constructionData] premises .constructionData
          .ellipticCurveConstructionData (by simp) (by rfl)
      exact atomClaim context .differential .differentialConstruction
        (by rfl)
          (context.framework
            |>.elliptic_construction_data_supplies_differential
              constructionFromPremises)
    · apply certifyPremiseAwareStep context .identifyPeriods
        [.constructionData] .periods (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.constructionData] premises .constructionData
          .ellipticCurveConstructionData (by simp) (by rfl)
      exact atomClaim context .periods .periodIdentification
        (by rfl)
          (context.framework
            |>.elliptic_construction_data_supplies_period_identification
              constructionFromPremises)
    · exact certifyPremiseFreeStep context .supplyPeriodEvaluation
        .periodEvaluationContract (by decide) evaluationClaim
    · apply certifyPremiseAwareStep context .evaluatePeriods
        [.curve, .differential, .periods, .periodEvaluationContract]
          .periodCalculation (by decide)
      intro premises
      have curveFromPremises := atomOfPremise context
        [.curve, .differential, .periods, .periodEvaluationContract]
          premises .curve .ellipticCurveConstruction
          (by simp) (by rfl)
      have differentialFromPremises := atomOfPremise context
        [.curve, .differential, .periods, .periodEvaluationContract]
          premises .differential .differentialConstruction
          (by simp) (by rfl)
      have periodsFromPremises := atomOfPremise context
        [.curve, .differential, .periods, .periodEvaluationContract]
          premises .periods .periodIdentification (by simp) (by rfl)
      have evaluationFromPremises := atomOfPremise context
        [.curve, .differential, .periods, .periodEvaluationContract]
          premises .periodEvaluationContract
          .ellipticPeriodEvaluationContract (by simp) (by rfl)
      exact atomClaim context .periodCalculation .periodEvaluation
        (by rfl)
          (context.framework
            |>.elliptic_curve_period_calculation_from_checked_route_data
              curveFromPremises differentialFromPremises
              periodsFromPremises evaluationFromPremises)
    · exact certifyPremiseFreeStep context .supplyUniqueness
        .uniquenessContract (by decide) uniquenessClaim
    · exact certifyPremiseFreeStep context .supplyMassDictionary
        .massDictionaryContract (by decide) massDictionaryClaim
    · apply certifyPremiseAwareStep context .concludeExactSolution
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract]
          .exactSolution (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .theory .theoryScope
          (by simp) (by rfl)
      have asymptoticFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .asymptotic
          .asymptoticFreedom (by simp) (by rfl)
      have z2FromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .z2 .quantumZ2Symmetry
          (by simp) (by rfl)
      have metricFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .metric
          .electricMetricObstruction (by simp) (by rfl)
      have minimalFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .minimalSingularities
          .minimalSingularityAssumption (by simp) (by rfl)
      have particlesFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .masslessParticles
          .masslessMonopoleDyonAssumption (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .periodCalculation
          .periodEvaluation (by simp) (by rfl)
      have uniquenessFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .uniquenessContract
          .uniquenessUnderReconstructionInputs (by simp) (by rfl)
      have massDictionaryFromPremises := atomOfPremise context
        [.theory, .asymptotic, .z2, .metric,
         .minimalSingularities, .masslessParticles,
         .periodCalculation, .uniquenessContract,
         .massDictionaryContract] premises .massDictionaryContract
          .periodSolutionDeterminesBPSMasses (by simp) (by rfl)
      have inputs : context.framework.ReconstructionInputs :=
        ⟨scopeFromPremises, asymptoticFromPremises,
          z2FromPremises, metricFromPremises,
          minimalFromPremises, particlesFromPremises⟩
      exact atomClaim context .exactSolution .exactLowEnergySolution
        (by rfl)
          (context.framework
            |>.exact_low_energy_solution_from_paper_assumptions
              inputs calculationFromPremises uniquenessFromPremises
              massDictionaryFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.singularityReconstruction, .localDualityAndBPS] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact singularityRoute
    · exact localRoute
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .exactSolution
        exactSolutionRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem confinement_route_is_semantically_realized
    (context : SemanticContext T)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularityRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (deformation : context.framework.N1MassDeformation)
    (fieldIdentification :
      context.framework.LocalMonopoleFieldIdentificationPrinciple)
    (nontrivial :
      context.monopoleVacuum.HasNontrivialDeformationData
        context.monopolePatch)
    (nonrenormalization :
      context.framework.NonrenormalizationPrinciple
        context.monopolePatch)
    (vacuumCalculation :
      Framework.MonopoleVacuumEquationCalculation
        context.monopolePatch context.monopoleVacuum)
    (magneticHiggs : context.framework.MagneticHiggsPrinciple)
    (massGap : context.framework.HiggsMechanismGivesMassGap)
    (confinement :
      context.framework.MonopoleCondensationConfinesElectricCharge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .confinement := by
  have deformationClaim :=
    atomClaim context .deformation .n1MassDeformation
      (by rfl) deformation
  have fieldIdentificationClaim :=
    atomClaim context .fieldIdentificationPrinciple
      .localMonopoleFieldIdentificationPrinciple (by rfl)
        fieldIdentification
  have nontrivialClaim :=
    atomClaim context .nontrivialDeformation
      .nontrivialMonopoleDeformationData (by rfl) nontrivial
  have nonrenormalizationClaim :=
    atomClaim context .nonrenormalizationPrinciple
      .monopoleNonrenormalizationPrinciple (by rfl)
        nonrenormalization
  have vacuumCalculationClaim :=
    atomClaim context .vacuumCalculation
      .monopoleVacuumEquationCalculation (by rfl) vacuumCalculation
  have magneticHiggsPrincipleClaim :=
    atomClaim context .magneticHiggsPrinciple .magneticHiggsPrinciple
      (by rfl) magneticHiggs
  have massGapPrincipleClaim :=
    atomClaim context .massGapPrinciple
      .higgsMechanismMassGapPrinciple (by rfl) massGap
  have confinementPrincipleClaim :=
    atomClaim context .confinementPrinciple
      .monopoleConfinementPrinciple (by rfl) confinement
  have stepsSound :
      argument.StepsSound context.interpretAtom confinementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.addMassDeformation, .supplyFieldIdentification,
       .supplyNontrivialDeformation, .supplyNonrenormalization,
       .supplyVacuumCalculation, .supplyMagneticHiggsPrinciple,
       .supplyMassGapPrinciple, .supplyConfinementPrinciple,
       .identifyMonopoleMatter, .identifyLocalFields,
       .fixSuperpotential, .solveVacuumEquations,
       .deriveCondensate, .locateCondensateAtMonopolePoint,
       .applyMagneticHiggs, .deriveMassGap, .inferConfinement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .addMassDeformation
        .deformation (by decide) deformationClaim
    · exact certifyPremiseFreeStep context .supplyFieldIdentification
        .fieldIdentificationPrinciple (by decide)
          fieldIdentificationClaim
    · exact certifyPremiseFreeStep context .supplyNontrivialDeformation
        .nontrivialDeformation (by decide) nontrivialClaim
    · exact certifyPremiseFreeStep context .supplyNonrenormalization
        .nonrenormalizationPrinciple (by decide) nonrenormalizationClaim
    · exact certifyPremiseFreeStep context .supplyVacuumCalculation
        .vacuumCalculation (by decide) vacuumCalculationClaim
    · exact certifyPremiseFreeStep context .supplyMagneticHiggsPrinciple
        .magneticHiggsPrinciple (by decide) magneticHiggsPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyMassGapPrinciple
        .massGapPrinciple (by decide) massGapPrincipleClaim
    · exact certifyPremiseFreeStep context .supplyConfinementPrinciple
        .confinementPrinciple (by decide) confinementPrincipleClaim
    · apply certifyPremiseAwareStep context .identifyMonopoleMatter
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          .monopoleMatter (by decide)
      intro premises
      have deformationFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .deformation .n1MassDeformation (by simp) (by rfl)
      have sectorFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .infraredMonopole .connectedInfraredMonopoleSector
          (by simp) (by rfl)
      have nonrenormalizationFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .nonrenormalizationPrinciple
          .monopoleNonrenormalizationPrinciple (by simp) (by rfl)
      exact atomClaim context .monopoleMatter .localMonopoleMatter
        (by rfl)
          (context.framework
            |>.deformation_and_infrared_sector_supply_monopole_matter
              context.monopolePatch deformationFromPremises
              sectorFromPremises nonrenormalizationFromPremises)
    · apply certifyPremiseAwareStep context .identifyLocalFields
        [.infraredMonopole, .monopoleMatter,
         .fieldIdentificationPrinciple]
          .localIdentification (by decide)
      intro premises
      have sectorFromPremises := atomOfPremise context
        [.infraredMonopole, .monopoleMatter,
         .fieldIdentificationPrinciple] premises .infraredMonopole
          .connectedInfraredMonopoleSector (by simp) (by rfl)
      have matterFromPremises := atomOfPremise context
        [.infraredMonopole, .monopoleMatter,
         .fieldIdentificationPrinciple] premises .monopoleMatter
          .localMonopoleMatter (by simp) (by rfl)
      have identificationFromPremises := atomOfPremise context
        [.infraredMonopole, .monopoleMatter,
         .fieldIdentificationPrinciple] premises
          .fieldIdentificationPrinciple
          .localMonopoleFieldIdentificationPrinciple
          (by simp) (by rfl)
      exact atomClaim context .localIdentification .localFieldIdentification
        (by rfl)
          (context.framework
            |>.local_monopole_fields_realize_infrared_charge_sector
              context.monopolePatch sectorFromPremises
              identificationFromPremises matterFromPremises)
    · apply certifyPremiseAwareStep context .fixSuperpotential
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          .exactSuperpotential (by decide)
      intro premises
      have deformationFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .deformation .n1MassDeformation (by simp) (by rfl)
      have sectorFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .infraredMonopole .connectedInfraredMonopoleSector
          (by simp) (by rfl)
      have nonrenormalizationFromPremises := atomOfPremise context
        [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
          premises .nonrenormalizationPrinciple
          .monopoleNonrenormalizationPrinciple (by simp) (by rfl)
      exact atomClaim context .exactSuperpotential
        .exactDeformedSuperpotential (by rfl)
          (context.framework
            |>.deformation_and_infrared_sector_supply_exact_superpotential
              context.monopolePatch deformationFromPremises
              sectorFromPremises nonrenormalizationFromPremises)
    · apply certifyPremiseAwareStep context .solveVacuumEquations
        [.exactSuperpotential, .nontrivialDeformation, .vacuumCalculation]
          .vacuumEquations (by decide)
      intro premises
      have superpotentialFromPremises := atomOfPremise context
        [.exactSuperpotential, .nontrivialDeformation, .vacuumCalculation]
          premises .exactSuperpotential .exactDeformedSuperpotential
          (by simp) (by rfl)
      have nontrivialFromPremises := atomOfPremise context
        [.exactSuperpotential, .nontrivialDeformation, .vacuumCalculation]
          premises .nontrivialDeformation
          .nontrivialMonopoleDeformationData (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exactSuperpotential, .nontrivialDeformation, .vacuumCalculation]
          premises .vacuumCalculation .monopoleVacuumEquationCalculation
          (by simp) (by rfl)
      exact atomClaim context .vacuumEquations .deformedVacuumEquations
        (by rfl)
          (calculationFromPremises superpotentialFromPremises
            nontrivialFromPremises)
    · apply certifyPremiseAwareStep context .deriveCondensate
        [.vacuumEquations, .nontrivialDeformation, .monopoleMatter]
          .monopoleCondensation (by decide)
      intro premises
      have equationsFromPremises := atomOfPremise context
        [.vacuumEquations, .nontrivialDeformation, .monopoleMatter]
          premises .vacuumEquations .deformedVacuumEquations
          (by simp) (by rfl)
      have nontrivialFromPremises := atomOfPremise context
        [.vacuumEquations, .nontrivialDeformation, .monopoleMatter]
          premises .nontrivialDeformation
          .nontrivialMonopoleDeformationData (by simp) (by rfl)
      have matterFromPremises := atomOfPremise context
        [.vacuumEquations, .nontrivialDeformation, .monopoleMatter]
          premises .monopoleMatter .localMonopoleMatter
          (by simp) (by rfl)
      exact atomClaim context .monopoleCondensation .monopoleCondensate
        (by rfl)
          (Framework.checked_vacuum_equations_realize_monopole_condensate
            context.monopolePatch context.monopoleVacuum
              matterFromPremises equationsFromPremises
              nontrivialFromPremises)
    · apply certifyPremiseAwareStep context
        .locateCondensateAtMonopolePoint
        [.vacuumEquations, .nontrivialDeformation]
          .vacuumAtMonopolePoint (by decide)
      intro premises
      have equationsFromPremises := atomOfPremise context
        [.vacuumEquations, .nontrivialDeformation] premises
          .vacuumEquations .deformedVacuumEquations (by simp) (by rfl)
      have nontrivialFromPremises := atomOfPremise context
        [.vacuumEquations, .nontrivialDeformation] premises
          .nontrivialDeformation .nontrivialMonopoleDeformationData
          (by simp) (by rfl)
      exact atomClaim context .vacuumAtMonopolePoint
        .deformedVacuumAtMonopolePoint (by rfl)
          (Framework.checked_vacuum_equations_locate_monopole_point
            context.monopolePatch context.monopoleVacuum
              equationsFromPremises nontrivialFromPremises)
    · apply certifyPremiseAwareStep context .applyMagneticHiggs
        [.localIdentification, .monopoleCondensation,
         .magneticHiggsPrinciple] .magneticHiggs (by decide)
      intro premises
      have identificationFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .magneticHiggsPrinciple] premises .localIdentification
          .localFieldIdentification (by simp) (by rfl)
      have condensateFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .magneticHiggsPrinciple] premises .monopoleCondensation
          .monopoleCondensate (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .magneticHiggsPrinciple] premises .magneticHiggsPrinciple
          .magneticHiggsPrinciple (by simp) (by rfl)
      exact atomClaim context .magneticHiggs .magneticHiggsConclusion
        (by rfl)
          (context.framework
            |>.checked_local_identification_and_condensate_apply_magnetic_higgs
              context.monopolePatch context.monopoleVacuum
              identificationFromPremises condensateFromPremises
              principleFromPremises)
    · apply certifyPremiseAwareStep context .deriveMassGap
        [.magneticHiggs, .massGapPrinciple] .massGap (by decide)
      intro premises
      have higgsFromPremises := atomOfPremise context
        [.magneticHiggs, .massGapPrinciple] premises .magneticHiggs
          .magneticHiggsConclusion (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.magneticHiggs, .massGapPrinciple] premises .massGapPrinciple
          .higgsMechanismMassGapPrinciple (by simp) (by rfl)
      exact atomClaim context .massGap .massGapConclusion (by rfl)
        (context.framework.checked_magnetic_higgs_applies_mass_gap
          higgsFromPremises principleFromPremises)
    · apply certifyPremiseAwareStep context .inferConfinement
        [.localIdentification, .monopoleCondensation,
         .confinementPrinciple] .confinement (by decide)
      intro premises
      have identificationFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .confinementPrinciple] premises .localIdentification
          .localFieldIdentification (by simp) (by rfl)
      have condensateFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .confinementPrinciple] premises .monopoleCondensation
          .monopoleCondensate (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.localIdentification, .monopoleCondensation,
         .confinementPrinciple] premises .confinementPrinciple
          .monopoleConfinementPrinciple (by simp) (by rfl)
      exact atomClaim context .confinement .electricConfinementConclusion
        (by rfl)
          (context.framework
            |>.checked_local_identification_and_condensate_apply_confinement
              context.monopolePatch context.monopoleVacuum
              identificationFromPremises condensateFromPremises
              principleFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.singularityReconstruction, .localDualityAndBPS] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact singularityRoute
    · exact localRoute
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .confinement
        confinementRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

omit [IsDomain T.Value] in
theorem vacuum_matching_route_is_semantically_realized
    (context : SemanticContext T)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularityRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (confinementCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .confinement)
    (dyonCondensationPrinciple :
      context.framework.DyonCondensationFromSingularityPrinciple)
    (vacua :
      context.framework.TwoSingularitiesGiveTwoVacua
        context.monopolePatch context.monopoleVacuum)
    (anomalyCalculation :
      context.framework.PureTheoryN2ChiralAnomalyCalculation)
    (z4Calculation :
      context.framework.MassDeformationZ4SelectionCalculation)
    (spontaneousBreaking :
      context.framework.SpontaneousChiralZ4ToZ2)
    (counting : context.framework.ChiralBreakingVacuumCountRule) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumMatching := by
  have anomalyCalculationClaim :=
    atomClaim context .n2ChiralAnomalyContract
      .pureTheoryN2ChiralAnomalyCalculation (by rfl)
        anomalyCalculation
  have z4CalculationClaim :=
    atomClaim context .massDeformationZ4Contract
      .massDeformationZ4SelectionCalculation (by rfl) z4Calculation
  have spontaneousClaim :=
    atomClaim context .spontaneousChiralBreaking
      .spontaneousChiralZ4ToZ2 (by rfl) spontaneousBreaking
  have dyonPrincipleClaim :=
    atomClaim context .dyonCondensationPrinciple
      .dyonCondensationFromSingularityPrinciple (by rfl)
        dyonCondensationPrinciple
  have vacuumCountClaim :=
    atomClaim context .vacuumCountPrinciple
      .twoSingularitiesGiveTwoVacuaPrinciple (by rfl) vacua
  have chiralCountingClaim :=
    atomClaim context .chiralCountingPrinciple
      .chiralBreakingVacuumCountRule (by rfl) counting
  have stepsSound :
      argument.StepsSound context.interpretAtom
        vacuumMatchingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyN2ChiralAnomalyCalculation,
       .calculateN2ChiralAnomaly,
       .supplyMassDeformationZ4Calculation,
       .restrictMassDeformedChiralSymmetry,
       .stateSpontaneousChiralBreaking,
       .supplyDyonCondensationPrinciple,
       .deriveDyonCondensation,
       .supplyVacuumCountPrinciple, .countVacua,
       .supplyChiralCountingPrinciple,
       .matchChiralBreaking, .compareVacuumRoutes]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyN2ChiralAnomalyCalculation .n2ChiralAnomalyContract
          (by decide) anomalyCalculationClaim
    · apply certifyPremiseAwareStep context .calculateN2ChiralAnomaly
        [.theory, .n2ChiralAnomalyContract] .n2ChiralAnomaly
          (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.theory, .n2ChiralAnomalyContract] premises .theory
          .theoryScope (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.theory, .n2ChiralAnomalyContract] premises
          .n2ChiralAnomalyContract .pureTheoryN2ChiralAnomalyCalculation
          (by simp) (by rfl)
      exact atomClaim context .n2ChiralAnomaly
        .n2ChiralAnomalyCalculation (by rfl)
          (context.framework
            |>.pure_theory_calculation_establishes_n2_chiral_anomaly
              scopeFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyMassDeformationZ4Calculation .massDeformationZ4Contract
          (by decide) z4CalculationClaim
    · apply certifyPremiseAwareStep context
        .restrictMassDeformedChiralSymmetry
        [.deformation, .massDeformationZ4Contract] .massDeformedZ4
          (by decide)
      intro premises
      have deformationFromPremises := atomOfPremise context
        [.deformation, .massDeformationZ4Contract] premises
          .deformation .n1MassDeformation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.deformation, .massDeformationZ4Contract] premises
          .massDeformationZ4Contract .massDeformationZ4SelectionCalculation
          (by simp) (by rfl)
      exact atomClaim context .massDeformedZ4
        .massDeformationSelectsExactZ4 (by rfl)
          (context.framework
            |>.mass_deformation_calculation_selects_z4
              deformationFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .stateSpontaneousChiralBreaking .spontaneousChiralBreaking
          (by decide) spontaneousClaim
    · exact certifyPremiseFreeStep context
        .supplyDyonCondensationPrinciple .dyonCondensationPrinciple
          (by decide) dyonPrincipleClaim
    · apply certifyPremiseAwareStep context .deriveDyonCondensation
        [.masslessParticles, .dyonCondensationPrinciple]
          .dyonCondensation (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .dyonCondensationPrinciple] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.masslessParticles, .dyonCondensationPrinciple] premises
          .dyonCondensationPrinciple
          .dyonCondensationFromSingularityPrinciple (by simp) (by rfl)
      exact atomClaim context .dyonCondensation .dyonCondensation
        (by rfl)
          (context.framework
            |>.singularity_particles_and_dyon_principle_establish_condensation
              particlesFromPremises principleFromPremises)
    · exact certifyPremiseFreeStep context .supplyVacuumCountPrinciple
        .vacuumCountPrinciple (by decide) vacuumCountClaim
    · apply certifyPremiseAwareStep context .countVacua
        [.masslessParticles, .monopoleCondensation,
         .dyonCondensation, .vacuumCountPrinciple]
          .twoVacua (by decide)
      intro premises
      have particlesFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCondensation,
         .dyonCondensation, .vacuumCountPrinciple] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      have monopoleFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCondensation,
         .dyonCondensation, .vacuumCountPrinciple] premises
          .monopoleCondensation .monopoleCondensate (by simp) (by rfl)
      have dyonFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCondensation,
         .dyonCondensation, .vacuumCountPrinciple] premises
          .dyonCondensation .dyonCondensation (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.masslessParticles, .monopoleCondensation,
         .dyonCondensation, .vacuumCountPrinciple] premises
          .vacuumCountPrinciple .twoSingularitiesGiveTwoVacuaPrinciple
          (by simp) (by rfl)
      exact atomClaim context .twoVacua .twoVacuumCalculation (by rfl)
        (context.framework
          |>.checked_singularities_and_condensates_count_two_vacua
            context.monopolePatch context.monopoleVacuum
            particlesFromPremises monopoleFromPremises
            dyonFromPremises principleFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyChiralCountingPrinciple .chiralCountingPrinciple
          (by decide) chiralCountingClaim
    · apply certifyPremiseAwareStep context .matchChiralBreaking
        [.n2ChiralAnomaly, .massDeformedZ4,
         .spontaneousChiralBreaking] .chiralBreaking (by decide)
      intro premises
      have anomalyFromPremises := atomOfPremise context
        [.n2ChiralAnomaly, .massDeformedZ4,
         .spontaneousChiralBreaking] premises .n2ChiralAnomaly
          .n2ChiralAnomalyCalculation (by simp) (by rfl)
      have restrictionFromPremises := atomOfPremise context
        [.n2ChiralAnomaly, .massDeformedZ4,
         .spontaneousChiralBreaking] premises .massDeformedZ4
          .massDeformationSelectsExactZ4 (by simp) (by rfl)
      have spontaneousFromPremises := atomOfPremise context
        [.n2ChiralAnomaly, .massDeformedZ4,
         .spontaneousChiralBreaking] premises
          .spontaneousChiralBreaking .spontaneousChiralZ4ToZ2
          (by simp) (by rfl)
      exact atomClaim context .chiralBreaking .chiralBreakingPattern
        (by rfl)
          (context.framework
            |>.anomaly_restriction_and_spontaneous_breaking_realize_chiral_z4_to_z2
              anomalyFromPremises restrictionFromPremises
              spontaneousFromPremises)
    · apply certifyPremiseAwareStep context .compareVacuumRoutes
        [.twoVacua, .chiralBreaking, .chiralCountingPrinciple]
          .vacuumAgreement (by decide)
      intro premises
      have twoVacuaFromPremises := atomOfPremise context
        [.twoVacua, .chiralBreaking, .chiralCountingPrinciple]
          premises .twoVacua .twoVacuumCalculation (by simp) (by rfl)
      have breakingFromPremises := atomOfPremise context
        [.twoVacua, .chiralBreaking, .chiralCountingPrinciple]
          premises .chiralBreaking .chiralBreakingPattern
          (by simp) (by rfl)
      have countingFromPremises := atomOfPremise context
        [.twoVacua, .chiralBreaking, .chiralCountingPrinciple]
          premises .chiralCountingPrinciple .chiralBreakingVacuumCountRule
          (by simp) (by rfl)
      exact atomClaim context .vacuumAgreement .vacuumCountAgreement
        (by rfl)
          (context.framework
            |>.effective_vacua_agree_with_discrete_chiral_prediction
              breakingFromPremises countingFromPremises
              twoVacuaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.confinement, .singularityReconstruction,
         .localDualityAndBPS] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact confinementCertificate
    · exact singularityRoute
    · exact localRoute
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .vacuumMatching
        vacuumMatchingRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

omit [IsDomain T.Value] in
theorem spectrum_caveat_route_is_semantically_realized
    (context : SemanticContext T)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularityRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (jumpingRule :
      context.framework.BPSMassDiscussionAllowsSpectrumJumping)
    (globalObstruction :
      context.framework.SpectrumJumpingObstructsGlobalMonodromyInvariance)
    (semiclassicalStates :
      context.framework.SemiclassicalMonopoleDyonStatesExist)
    (realAxisSetup :
      context.framework.RealAxisMonopoleDyonPeriodRealitySetup)
    (periodRatioCalculation :
      context.framework.RealAxisPeriodRatioCalculation)
    (noJumpCalculation :
      context.framework.RealAxisNoJumpCalculation)
    (continuity :
      context.framework.SemiclassicalContinuationPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectrumCaveat := by
  have jumpingRuleClaim :=
    atomClaim context .spectrumJumpingPrinciple
      .bpsMassSpectrumJumpingPrinciple (by rfl) jumpingRule
  have globalObstructionClaim :=
    atomClaim context .spectrumInvarianceObstructionPrinciple
      .spectrumJumpingGlobalObstructionPrinciple (by rfl)
        globalObstruction
  have statesClaim :=
    atomClaim context .semiclassicalStates
      .semiclassicalGaugeHiggsStates (by rfl) semiclassicalStates
  have realAxisSetupClaim :=
    atomClaim context .realAxisSetup .realAxisPeriodRealitySetup
      (by rfl) realAxisSetup
  have periodRatioCalculationClaim :=
    atomClaim context .periodRatioCalculation
      .realAxisPeriodRatioCalculation (by rfl)
        periodRatioCalculation
  have noJumpCalculationClaim :=
    atomClaim context .noJumpCalculation .realAxisNoJumpCalculation
      (by rfl) noJumpCalculation
  have continuityClaim :=
    atomClaim context .branchContinuity .noJumpBranchContinuity
      (by rfl) continuity
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spectrumCaveatRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySpectrumJumpingPrinciple, .allowSpectrumJumping,
       .supplySpectrumInvarianceObstruction, .rejectGlobalInvariance,
       .supplySemiclassicalStates, .supplyRealAxisSetup,
       .supplyPeriodRatioCalculation, .deriveRealAxisAnalysis,
       .supplyNoJumpCalculation, .calculateRealAxisNoJump,
       .stateBranchContinuity, .connectSemiclassicalStates]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplySpectrumJumpingPrinciple .spectrumJumpingPrinciple
          (by decide) jumpingRuleClaim
    · apply certifyPremiseAwareStep context .allowSpectrumJumping
        [.bpsMass, .spectrumJumpingPrinciple] .canJump (by decide)
      intro premises
      have massPrincipleFromPremises := atomOfPremise context
        [.bpsMass, .spectrumJumpingPrinciple] premises .bpsMass
          .bpsMassPrinciple (by simp) (by rfl)
      have jumpingRuleFromPremises := atomOfPremise context
        [.bpsMass, .spectrumJumpingPrinciple] premises
          .spectrumJumpingPrinciple .bpsMassSpectrumJumpingPrinciple
          (by simp) (by rfl)
      exact atomClaim context .canJump .spectrumJumping (by rfl)
        (context.framework
          |>.bps_mass_principle_and_jumping_rule_establish_spectrum_jump
            massPrincipleFromPremises jumpingRuleFromPremises)
    · exact certifyPremiseFreeStep context
        .supplySpectrumInvarianceObstruction
          .spectrumInvarianceObstructionPrinciple (by decide)
            globalObstructionClaim
    · apply certifyPremiseAwareStep context .rejectGlobalInvariance
        [.canJump, .spectrumInvarianceObstructionPrinciple]
          .notGloballyInvariant (by decide)
      intro premises
      have jumpingFromPremises := atomOfPremise context
        [.canJump, .spectrumInvarianceObstructionPrinciple] premises
          .canJump .spectrumJumping (by simp) (by rfl)
      have obstructionFromPremises := atomOfPremise context
        [.canJump, .spectrumInvarianceObstructionPrinciple] premises
          .spectrumInvarianceObstructionPrinciple
          .spectrumJumpingGlobalObstructionPrinciple (by simp) (by rfl)
      exact atomClaim context .notGloballyInvariant
        .noGlobalSpectrumInvariance (by rfl)
          (context.framework
            |>.spectrum_jump_and_obstruction_rule_reject_global_invariance
              jumpingFromPremises obstructionFromPremises)
    · exact certifyPremiseFreeStep context .supplySemiclassicalStates
        .semiclassicalStates (by decide) statesClaim
    · exact certifyPremiseFreeStep context .supplyRealAxisSetup
        .realAxisSetup (by decide) realAxisSetupClaim
    · exact certifyPremiseFreeStep context
        .supplyPeriodRatioCalculation .periodRatioCalculation
          (by decide) periodRatioCalculationClaim
    · apply certifyPremiseAwareStep context .deriveRealAxisAnalysis
        [.realAxisSetup, .periodRatioCalculation] .realAxisAnalysis
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.realAxisSetup, .periodRatioCalculation] premises
          .realAxisSetup .realAxisPeriodRealitySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.realAxisSetup, .periodRatioCalculation] premises
          .periodRatioCalculation .realAxisPeriodRatioCalculation
          (by simp) (by rfl)
      exact atomClaim context .realAxisAnalysis .realAxisPeriodAnalysis
        (by rfl)
          (context.framework
            |>.real_axis_period_reality_establishes_nonreal_ratio_analysis
              setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyNoJumpCalculation
        .noJumpCalculation (by decide) noJumpCalculationClaim
    · apply certifyPremiseAwareStep context .calculateRealAxisNoJump
        [.realAxisAnalysis, .noJumpCalculation] .realAxisNoJump
          (by decide)
      intro premises
      have analysisFromPremises := atomOfPremise context
        [.realAxisAnalysis, .noJumpCalculation] premises
          .realAxisAnalysis .realAxisPeriodAnalysis (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.realAxisAnalysis, .noJumpCalculation] premises
          .noJumpCalculation .realAxisNoJumpCalculation
          (by simp) (by rfl)
      exact atomClaim context .realAxisNoJump .realAxisAvoidsJumping
        (by rfl)
          (context.framework
            |>.real_axis_period_analysis_establishes_no_jump_result
              analysisFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateBranchContinuity
        .branchContinuity (by decide) continuityClaim
    · apply certifyPremiseAwareStep context .connectSemiclassicalStates
        [.semiclassicalStates, .realAxisNoJump,
         .branchContinuity, .masslessParticles]
          .semiclassicalOrigin (by decide)
      intro premises
      have statesFromPremises := atomOfPremise context
        [.semiclassicalStates, .realAxisNoJump,
         .branchContinuity, .masslessParticles] premises
          .semiclassicalStates .semiclassicalGaugeHiggsStates
          (by simp) (by rfl)
      have noJumpFromPremises := atomOfPremise context
        [.semiclassicalStates, .realAxisNoJump,
         .branchContinuity, .masslessParticles] premises
          .realAxisNoJump .realAxisAvoidsJumping (by simp) (by rfl)
      have continuityFromPremises := atomOfPremise context
        [.semiclassicalStates, .realAxisNoJump,
         .branchContinuity, .masslessParticles] premises
          .branchContinuity .noJumpBranchContinuity (by simp) (by rfl)
      have particlesFromPremises := atomOfPremise context
        [.semiclassicalStates, .realAxisNoJump,
         .branchContinuity, .masslessParticles] premises
          .masslessParticles .masslessMonopoleDyonAssumption
          (by simp) (by rfl)
      exact atomClaim context .semiclassicalOrigin .semiclassicalSupport
        (by rfl)
          (context.framework
            |>.checked_no_jump_result_and_continuation_support_singularity_particles
              noJumpFromPremises statesFromPremises particlesFromPremises
              continuityFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.singularityReconstruction, .localDualityAndBPS] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact singularityRoute
    · exact localRoute
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .spectrumCaveat
        spectrumCaveatRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

omit [IsDomain T.Value] in
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (localCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularities :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (solution :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (confinement :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .confinement)
    (vacua :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumMatching)
    (spectrum :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spectrumCaveat) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId
  · exact localCertificate
  · exact singularities
  · exact solution
  · exact confinement
  · exact vacua
  · exact spectrum

end SemanticContext

end PhysicsLogic.Papers.SeibergWitten1994
