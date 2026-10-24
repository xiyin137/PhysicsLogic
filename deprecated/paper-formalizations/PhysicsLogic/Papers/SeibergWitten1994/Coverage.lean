import PhysicsLogic.Papers.SeibergWitten1994
import PhysicsLogic.Papers.SeibergWitten1994.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Seiberg-Witten 1994

Every source-map atom is interpreted by the primary paper-local semantics.
Each route has a checked certificate for all declared outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Logic

universe u v w x y z

structure SemanticContext
    (Point : Type u) (State : Type v) (Period : Type y)
    (Monodromy : Type w) (Solution : Type x) (Value : Type z) where
  framework : Framework Point State Period Monodromy Solution
  monopolePatch : MonopolePatch Value
  monopoleVacuum : MonopoleVacuum Value

namespace SemanticContext

variable
  {Point : Type u} {State : Type v} {Period : Type y}
  {Monodromy : Type w} {Solution : Type x} {Value : Type z}
  [CommRing Value]
  [AddCommGroup Period] [Norm Period]

def interpretAtom
    (context : SemanticContext Point State Period Monodromy Solution Value) :
    Atom → Prop
  | .theoryIsPureN2SU2YangMills =>
      context.framework.PureN2SU2YangMills
  | .pureTheoryIsAsymptoticallyFree =>
      context.framework.AsymptoticallyFree
  | .quantumZ2ExchangesFiniteSingularities =>
      context.framework.HasQuantumZ2Symmetry
  | .lowEnergyMetricNeedsDualityPatches =>
      context.framework.GlobalElectricMetricObstruction
  | .monopoleAndDyonHavePaperCharges =>
      Framework.PaperChargeDictionary
  | .centralChargeIsChargePeriodPairing =>
      context.framework.QuantumCentralChargeFormula
  | .bpsCentralChargeFixesMasses =>
      context.framework.BPSMassPrinciple
  | .monopoleAndDyonNeedDifferentLocalDescriptions =>
      context.framework.NoCommonLocalDescriptionForMonopoleAndDyon
  | .masslessMonopoleHasWeakMagneticDescription =>
      context.framework.WeakMagneticMonopoleDescription
  | .monopoleDataFormConnectedInfraredSector =>
      context.framework.InfraredMonopoleSector
  | .asymptoticFreedomFixesInfinityMonodromy =>
      context.framework.monodromyDerivedFromAsymptoticFreedom
          (context.framework.monodromyAt .infinity) ∧
        context.framework.monodromyMatrix
            (context.framework.monodromyAt .infinity) =
          ElectromagneticMonodromy.infinity
  | .minimalTwoFiniteSingularitiesAssumed =>
      context.framework.MinimalSingularityHypothesis
  | .finiteSingularitiesAreMasslessMonopoleAndDyon =>
      context.framework.MasslessMonopoleDyonHypothesis
  | .masslessChargesFixVanishingPeriods =>
      context.framework.VanishingPeriodConditions
  | .monopoleLoopFixesLocalMonodromy =>
      context.framework.monodromyGeneratedByCharge
          ElectromagneticCharge.monopole
          (context.framework.monodromyAt .monopole) ∧
        context.framework.monodromyMatrix
            (context.framework.monodromyAt .monopole) =
          ElectromagneticMonodromy.monopole
  | .threeMonodromiesAreConsistent =>
      (context.framework.monodromyMatrix
          (context.framework.monodromyAt .monopole)).compose
        (context.framework.monodromyMatrix
          (context.framework.monodromyAt .dyon)) =
        context.framework.monodromyMatrix
          (context.framework.monodromyAt .infinity)
  | .secondFiniteMonodromyIsDyonic =>
      context.framework.monodromyGeneratedByCharge
          ElectromagneticCharge.dyon
          (context.framework.monodromyAt .dyon) ∧
        context.framework.monodromyMatrix
            (context.framework.monodromyAt .dyon) =
          ElectromagneticMonodromy.dyon
  | .ellipticCurveHasPaperEquation =>
      context.framework.ProposedSolutionUsesPaperCurve
  | .curveFiniteSingularitiesMatchPhysicalPoints =>
      context.framework.FiniteCurveSingularitiesMatchPhysicalPoints
  | .selectedDifferentialHasPaperCoefficients =>
      context.framework.ProposedSolutionUsesSeibergWittenDifferential
  | .differentialDerivativeIsHolomorphic =>
      context.framework.DifferentialDerivativeIsHolomorphic
  | .electricMagneticVariablesAreCurvePeriods =>
      context.framework.ElectricMagneticVariablesAreCurvePeriods
  | .ellipticCurvePeriodsRealizeRequiredData =>
      context.framework.EllipticCurvePeriodCalculation
  | .exactLowEnergySolutionObtained =>
      context.framework.ExactLowEnergySolution
  | .n1MassDeformationIsIntroduced =>
      context.framework.N1MassDeformation
  | .dualQEDFieldsHaveMonopoleCharges =>
      context.monopolePatch.HasMonopoleMatterContent
  | .dualQEDFieldsRepresentInfraredMonopoleSector =>
      context.framework.LocalMonopoleHypermultipletRepresentsInfraredSector
        context.monopolePatch
  | .deformedSuperpotentialIsExact =>
      context.monopolePatch.HasExactSuperpotential
  | .vacuumEquationsAreSolved =>
      context.monopoleVacuum.SatisfiesVacuumEquations
        context.monopolePatch
  | .deformedVacuumLiesAtMonopolePoint =>
      context.monopoleVacuum.LiesAtMonopolePoint
  | .monopoleCondenses =>
      context.monopoleVacuum.RealizesChargeCondensate
        context.monopolePatch ElectromagneticCharge.monopole
  | .magneticHiggsMechanismOccurs =>
      context.framework.MagneticHiggsAtMonopolePoint
  | .deformedTheoryHasMassGap =>
      context.framework.DeformedTheoryHasMassGap
  | .electricChargeIsConfined =>
      context.framework.ConfinesElectricCharge
  | .dyonCondensesAtSecondPoint =>
      context.framework.DyonCondensation
  | .deformationHasTwoVacua =>
      context.framework.HasTwoIsolatedVacua
  | .chiralZ4BreaksToZ2 =>
      context.framework.ChiralZ4BreaksToZ2
  | .bpsSpectrumCanJump =>
      context.framework.BPSSpectrumCanJump
  | .bpsSpectrumIsNotGloballyMonodromyInvariant =>
      ¬context.framework.BPSSpectrumIsGloballyMonodromyInvariant
  | .semiclassicalMonopoleAndDyonHaveGaugeHiggsRealizations =>
      context.framework.SemiclassicalMonopoleDyonStatesExist
  | .realAxisContinuationAvoidsJumping =>
      context.framework.RealAxisContinuationAvoidsMonopoleDyonJumping
  | .noJumpingPreservesBPSParticleBranch =>
      context.framework.SemiclassicalContinuationPrinciple
  | .semiclassicalStatesSupportSingularityParticles =>
      context.framework.SemiclassicalOriginOfSingularityParticles

def interpretFormula
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Point State Period Monodromy Solution Value) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Point State Period Monodromy Solution Value) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

theorem local_duality_route_is_semantically_realized
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (scope : context.framework.PureN2SU2YangMills)
    (asymptoticFreedom : context.framework.AsymptoticallyFree)
    (quantumZ2 : context.framework.HasQuantumZ2Symmetry)
    (metricObstruction : context.framework.GlobalElectricMetricObstruction)
    (centralCharge : context.framework.QuantumCentralChargeFormula)
    (massPrinciple : context.framework.BPSMassPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localDualityAndBPS := by
  have scopeClaim :
      argument.ClaimHolds context.interpretAtom .theorySetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .theorySetup
        (.atom .theoryIsPureN2SU2YangMills) (by rfl) scope
  have obstructionClaim :
      argument.ClaimHolds context.interpretAtom .metricObstruction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .metricObstruction
        (.atom .lowEnergyMetricNeedsDualityPatches)
        (by rfl) metricObstruction
  have asymptoticClaim :
      argument.ClaimHolds context.interpretAtom .asymptoticFreedom :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .asymptoticFreedom
        (.atom .pureTheoryIsAsymptoticallyFree)
        (by rfl) asymptoticFreedom
  have symmetryClaim :
      argument.ClaimHolds context.interpretAtom .quantumZ2Symmetry :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .quantumZ2Symmetry
        (.atom .quantumZ2ExchangesFiniteSingularities)
        (by rfl) quantumZ2
  have chargeClaim :
      argument.ClaimHolds context.interpretAtom .chargeDictionary :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .chargeDictionary
        (.atom .monopoleAndDyonHavePaperCharges)
        (by rfl) Framework.paper_charge_dictionary
  have centralChargeClaim :
      argument.ClaimHolds context.interpretAtom .centralChargeFormula :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .centralChargeFormula
        (.atom .centralChargeIsChargePeriodPairing)
        (by rfl) centralCharge
  have massClaim :
      argument.ClaimHolds context.interpretAtom .bpsMasses :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bpsMasses
        (.atom .bpsCentralChargeFixesMasses)
        (by rfl) massPrinciple
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.specifyTheory, .identifyMetricObstruction,
        .establishAsymptoticFreedom, .identifyQuantumZ2Symmetry,
        .identifyChargeDictionary, .importQuantumCentralChargeFormula,
        .deriveBPSMassFormula] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifyTheory
          .theorySetup stepIdsNodup (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyMetricObstruction
          [.theorySetup] .metricObstruction stepIdsNodup (by decide)
      intro premises
      have _theory :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .theorySetup
            (.atom .theoryIsPureN2SU2YangMills)
            (by rfl) (premises .theorySetup (by simp))
      exact obstructionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishAsymptoticFreedom
          [.theorySetup] .asymptoticFreedom stepIdsNodup (by decide)
      intro premises
      have _theory :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .theorySetup
            (.atom .theoryIsPureN2SU2YangMills)
            (by rfl) (premises .theorySetup (by simp))
      exact asymptoticClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyQuantumZ2Symmetry
          [.theorySetup] .quantumZ2Symmetry stepIdsNodup (by decide)
      intro premises
      have _theory :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .theorySetup
            (.atom .theoryIsPureN2SU2YangMills)
            (by rfl) (premises .theorySetup (by simp))
      exact symmetryClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyChargeDictionary
          .chargeDictionary stepIdsNodup (by decide) chargeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .importQuantumCentralChargeFormula
          .centralChargeFormula stepIdsNodup (by decide)
            centralChargeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .deriveBPSMassFormula
          .bpsMasses stepIdsNodup (by decide) massClaim
  let route :
      ArgumentRoute RouteId RouteKind StepId ClaimId :=
    localDualityAndBPSRoute
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .localDualityAndBPS route
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument route (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem singularity_reconstruction_route_is_semantically_realized
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (minimal : context.framework.MinimalSingularityHypothesis)
    (particles : context.framework.MasslessMonopoleDyonHypothesis)
    (infinity :
      context.framework.InfinityMonodromyFromAsymptoticFreedom)
    (duality : context.framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      context.framework.InfraredFreedomOfMagneticDescription)
    (monopoleMonodromy :
      context.framework.MasslessMonopoleMonodromyPrinciple)
    (locality :
      context.framework.MutualLocalityRequiredForCommonDescription)
    (composition : context.framework.ThreeSingularityMonodromyPrinciple)
    (dyonIdentification : context.framework.DyonIdentificationPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularityReconstruction := by
  have localLookup :
      routedArgument.route? .localDualityAndBPS =
        some localDualityAndBPSRoute := by
    rfl
  have asymptoticFreedom :
      context.framework.AsymptoticallyFree :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .asymptoticFreedom (.atom .pureTheoryIsAsymptoticallyFree)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .asymptoticFreedom
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have centralCharge :
      context.framework.QuantumCentralChargeFormula :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .centralChargeFormula
        (.atom .centralChargeIsChargePeriodPairing)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .centralChargeFormula
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have massPrinciple :
      context.framework.BPSMassPrinciple :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .bpsMasses (.atom .bpsCentralChargeFixesMasses)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .bpsMasses
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have infinityMonodromy := infinity asymptoticFreedom
  have description :=
    context.framework.strong_coupling_point_has_weak_magnetic_description
      particles.1 duality infraredFreedom
  have monopole :=
    monopoleMonodromy particles.1
  have infraredSector :=
    context.framework.massless_monopole_data_realize_infrared_sector
      particles.1 centralCharge massPrinciple duality
        infraredFreedom monopoleMonodromy
  have vanishingPeriods :=
    context.framework.massless_singularity_particles_fix_vanishing_periods
      particles centralCharge massPrinciple
  have noCommonDescription :=
    context.framework.monopole_and_dyon_require_distinct_local_descriptions
      locality
  have consistent := composition minimal
  have dyonMatrix :=
    context.framework.three_singularity_composition_forces_dyon_matrix
      infinityMonodromy.2 monopole.2 consistent
  have dyonGenerated := dyonIdentification dyonMatrix
  have dyon :
      context.framework.monodromyGeneratedByCharge
          ElectromagneticCharge.dyon
          (context.framework.monodromyAt .dyon) ∧
        context.framework.monodromyMatrix
            (context.framework.monodromyAt .dyon) =
          ElectromagneticMonodromy.dyon :=
    ⟨dyonGenerated, dyonMatrix⟩
  have infinityClaim :
      argument.ClaimHolds context.interpretAtom .infinityMonodromy :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infinityMonodromy
        (.atom .asymptoticFreedomFixesInfinityMonodromy)
        (by rfl) infinityMonodromy
  have minimalClaim :
      argument.ClaimHolds context.interpretAtom .minimalSingularities :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .minimalSingularities
        (.atom .minimalTwoFiniteSingularitiesAssumed)
        (by rfl) minimal
  have particlesClaim :
      argument.ClaimHolds
        context.interpretAtom .masslessParticleHypothesis :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .masslessParticleHypothesis
        (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
        (by rfl) particles
  have periodsClaim :
      argument.ClaimHolds context.interpretAtom .vanishingPeriods :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .vanishingPeriods
        (.atom .masslessChargesFixVanishingPeriods)
        (by rfl) vanishingPeriods
  have localityClaim :
      argument.ClaimHolds context.interpretAtom .localityObstruction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .localityObstruction
        (.atom .monopoleAndDyonNeedDifferentLocalDescriptions)
        (by rfl) noCommonDescription
  have descriptionClaim :
      argument.ClaimHolds
        context.interpretAtom .weakMagneticDescription :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .weakMagneticDescription
        (.atom .masslessMonopoleHasWeakMagneticDescription)
        (by rfl) description
  have monopoleClaim :
      argument.ClaimHolds context.interpretAtom .monopoleMonodromy :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .monopoleMonodromy
        (.atom .monopoleLoopFixesLocalMonodromy)
        (by rfl) monopole
  have infraredSectorClaim :
      argument.ClaimHolds
        context.interpretAtom .infraredMonopoleSector :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .infraredMonopoleSector
        (.atom .monopoleDataFormConnectedInfraredSector)
        (by rfl) infraredSector
  have consistencyClaim :
      argument.ClaimHolds context.interpretAtom .monodromyConsistency :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .monodromyConsistency
        (.atom .threeMonodromiesAreConsistent)
        (by rfl) consistent
  have dyonClaim :
      argument.ClaimHolds context.interpretAtom .dyonMonodromy :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dyonMonodromy
        (.atom .secondFiniteMonodromyIsDyonic)
        (by rfl) dyon
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.computeInfinityMonodromy, .assumeMinimalSingularities,
        .hypothesizeMasslessMonopoleAndDyon,
        .deriveVanishingPeriods, .excludeCommonLocalDescription,
        .passToWeakMagneticVariables, .computeMonopoleMonodromy,
        .assembleInfraredMonopoleSector, .composeThreeMonodromies,
        .identifyDyonMonodromy] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .computeInfinityMonodromy
          [.asymptoticFreedom] .infinityMonodromy
          stepIdsNodup (by decide)
      intro premises
      have asymptotic :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .asymptoticFreedom
            (.atom .pureTheoryIsAsymptoticallyFree)
            (by rfl) (premises .asymptoticFreedom (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .infinityMonodromy
          (.atom .asymptoticFreedomFixesInfinityMonodromy)
          (by rfl) (infinity asymptotic)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeMinimalSingularities
          .minimalSingularities stepIdsNodup (by decide)
            minimalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .hypothesizeMasslessMonopoleAndDyon
          .masslessParticleHypothesis stepIdsNodup (by decide)
            particlesClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVanishingPeriods
          [.centralChargeFormula, .bpsMasses,
            .masslessParticleHypothesis]
          .vanishingPeriods stepIdsNodup (by decide)
      intro premises
      have centralChargeInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralChargeFormula
            (.atom .centralChargeIsChargePeriodPairing)
            (by rfl) (premises .centralChargeFormula (by simp))
      have massInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bpsMasses
            (.atom .bpsCentralChargeFixesMasses)
            (by rfl) (premises .bpsMasses (by simp))
      have particleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .vanishingPeriods
          (.atom .masslessChargesFixVanishingPeriods)
          (by rfl)
          (context.framework.massless_singularity_particles_fix_vanishing_periods
            particleInput centralChargeInput massInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .excludeCommonLocalDescription
          [.chargeDictionary] .localityObstruction
          stepIdsNodup (by decide)
      intro premises
      have _charges :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .chargeDictionary
            (.atom .monopoleAndDyonHavePaperCharges)
            (by rfl) (premises .chargeDictionary (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .localityObstruction
          (.atom .monopoleAndDyonNeedDifferentLocalDescriptions)
          (by rfl)
          (context.framework.monopole_and_dyon_require_distinct_local_descriptions
            locality)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .passToWeakMagneticVariables
          [.masslessParticleHypothesis] .weakMagneticDescription
          stepIdsNodup (by decide)
      intro premises
      have particleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .weakMagneticDescription
          (.atom .masslessMonopoleHasWeakMagneticDescription)
          (by rfl)
          (context.framework.strong_coupling_point_has_weak_magnetic_description
            particleInput.1 duality infraredFreedom)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .computeMonopoleMonodromy
          [.masslessParticleHypothesis] .monopoleMonodromy
          stepIdsNodup (by decide)
      intro premises
      have particleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .monopoleMonodromy
          (.atom .monopoleLoopFixesLocalMonodromy)
          (by rfl) (monopoleMonodromy particleInput.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleInfraredMonopoleSector
          [.chargeDictionary, .centralChargeFormula, .bpsMasses,
            .masslessParticleHypothesis, .vanishingPeriods,
            .weakMagneticDescription, .monopoleMonodromy]
          .infraredMonopoleSector stepIdsNodup (by decide)
      intro premises
      have _charges :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .chargeDictionary
            (.atom .monopoleAndDyonHavePaperCharges)
            (by rfl) (premises .chargeDictionary (by simp))
      have centralChargeInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .centralChargeFormula
            (.atom .centralChargeIsChargePeriodPairing)
            (by rfl) (premises .centralChargeFormula (by simp))
      have massInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bpsMasses
            (.atom .bpsCentralChargeFixesMasses)
            (by rfl) (premises .bpsMasses (by simp))
      have particleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      have _periods :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .vanishingPeriods
            (.atom .masslessChargesFixVanishingPeriods)
            (by rfl) (premises .vanishingPeriods (by simp))
      have _description :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakMagneticDescription
            (.atom .masslessMonopoleHasWeakMagneticDescription)
            (by rfl) (premises .weakMagneticDescription (by simp))
      have _monodromy :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monopoleMonodromy
            (.atom .monopoleLoopFixesLocalMonodromy)
            (by rfl) (premises .monopoleMonodromy (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .infraredMonopoleSector
          (.atom .monopoleDataFormConnectedInfraredSector)
          (by rfl)
          (context.framework.massless_monopole_data_realize_infrared_sector
            particleInput.1 centralChargeInput massInput duality
              infraredFreedom monopoleMonodromy)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .composeThreeMonodromies
          [.minimalSingularities] .monodromyConsistency
          stepIdsNodup (by decide)
      intro premises
      have minimalInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .minimalSingularities
            (.atom .minimalTwoFiniteSingularitiesAssumed)
            (by rfl) (premises .minimalSingularities (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .monodromyConsistency
          (.atom .threeMonodromiesAreConsistent)
          (by rfl) (composition minimalInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyDyonMonodromy
          [.infinityMonodromy, .monopoleMonodromy,
            .monodromyConsistency]
          .dyonMonodromy stepIdsNodup (by decide)
      intro premises
      have infinityInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .infinityMonodromy
            (.atom .asymptoticFreedomFixesInfinityMonodromy)
            (by rfl) (premises .infinityMonodromy (by simp))
      have monopoleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monopoleMonodromy
            (.atom .monopoleLoopFixesLocalMonodromy)
            (by rfl) (premises .monopoleMonodromy (by simp))
      have consistencyInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monodromyConsistency
            (.atom .threeMonodromiesAreConsistent)
            (by rfl) (premises .monodromyConsistency (by simp))
      have matrix :=
        context.framework.three_singularity_composition_forces_dyon_matrix
          infinityInput.2 monopoleInput.2 consistencyInput
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .dyonMonodromy
          (.atom .secondFiniteMonodromyIsDyonic)
          (by rfl) ⟨dyonIdentification matrix, matrix⟩
  let route :
      ArgumentRoute RouteId RouteKind StepId ClaimId :=
    singularityReconstructionRoute
  have dependencyIds :
      routedArgument.routeDependencyIds route =
        [.localDualityAndBPS] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .singularityReconstruction route
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact localRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem exact_solution_route_is_semantically_realized
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (reconstruction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (construction :
      context.framework.EllipticCurveConstructionData)
    (evaluation :
      context.framework.EllipticPeriodEvaluation)
    (uniqueness :
      context.framework.UniquenessUnderReconstructionInputs)
    (massDictionary :
      context.framework.PeriodSolutionDeterminesBPSMasses) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSolution := by
  have localLookup :
      routedArgument.route? .localDualityAndBPS =
        some localDualityAndBPSRoute := by
    rfl
  have reconstructionLookup :
      routedArgument.route? .singularityReconstruction =
        some singularityReconstructionRoute := by
    rfl
  have scope : context.framework.PureN2SU2YangMills :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .theorySetup (.atom .theoryIsPureN2SU2YangMills)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .theorySetup
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have asymptoticFreedom : context.framework.AsymptoticallyFree :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .asymptoticFreedom (.atom .pureTheoryIsAsymptoticallyFree)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .asymptoticFreedom
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have symmetry : context.framework.HasQuantumZ2Symmetry :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .quantumZ2Symmetry
        (.atom .quantumZ2ExchangesFiniteSingularities)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .quantumZ2Symmetry
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have metricObstruction :
      context.framework.GlobalElectricMetricObstruction :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .metricObstruction (.atom .lowEnergyMetricNeedsDualityPatches)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .metricObstruction
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have minimal : context.framework.MinimalSingularityHypothesis :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singularityReconstruction
        .minimalSingularities
        (.atom .minimalTwoFiniteSingularitiesAssumed)
        reconstruction
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .singularityReconstruction
              .minimalSingularities singularityReconstructionRoute
              reconstructionLookup
              (by simp [singularityReconstructionRoute]))
          (by rfl)
  have particles : context.framework.MasslessMonopoleDyonHypothesis :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singularityReconstruction
        .masslessParticleHypothesis
        (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
        reconstruction
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .singularityReconstruction
              .masslessParticleHypothesis singularityReconstructionRoute
              reconstructionLookup
              (by simp [singularityReconstructionRoute]))
          (by rfl)
  have inputs : context.framework.ReconstructionInputs :=
    ⟨scope, asymptoticFreedom, symmetry, metricObstruction,
      minimal, particles⟩
  rcases construction with
    ⟨curve, coordinates, differential, derivative, periods⟩
  have constructionData :
      context.framework.EllipticCurveConstructionData :=
    ⟨curve, coordinates, differential, derivative, periods⟩
  have periodCalculation :=
    Framework.elliptic_curve_period_calculation_from_explicit_construction
      context.framework constructionData evaluation
  have singularities :=
    context.framework.finite_curve_singularities_match_physical_points
      coordinates
  have solution :=
    context.framework.exact_low_energy_solution_from_paper_assumptions
      inputs periodCalculation uniqueness massDictionary
  have curveClaim :
      argument.ClaimHolds context.interpretAtom .curveEquation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .curveEquation
        (.atom .ellipticCurveHasPaperEquation) (by rfl) curve
  have singularityClaim :
      argument.ClaimHolds context.interpretAtom .finiteCurveSingularities :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteCurveSingularities
        (.atom .curveFiniteSingularitiesMatchPhysicalPoints)
        (by rfl) singularities
  have differentialClaim :
      argument.ClaimHolds context.interpretAtom .selectedDifferential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectedDifferential
        (.atom .selectedDifferentialHasPaperCoefficients)
        (by rfl) differential
  have derivativeClaim :
      argument.ClaimHolds context.interpretAtom .holomorphicDerivative :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .holomorphicDerivative
        (.atom .differentialDerivativeIsHolomorphic)
        (by rfl) derivative
  have periodsClaim :
      argument.ClaimHolds context.interpretAtom .curvePeriods :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .curvePeriods
        (.atom .electricMagneticVariablesAreCurvePeriods)
        (by rfl) periods
  have calculationClaim :
      argument.ClaimHolds context.interpretAtom .ellipticCurveCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .ellipticCurveCalculation
        (.atom .ellipticCurvePeriodsRealizeRequiredData)
        (by rfl) periodCalculation
  have solutionClaim :
      argument.ClaimHolds context.interpretAtom .exactSolution :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .exactSolution
        (.atom .exactLowEnergySolutionObtained)
        (by rfl) solution
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.constructEllipticCurveFamily, .locateFiniteCurveSingularities,
        .selectSeibergWittenDifferential,
        .differentiateSelectedDifferential,
        .identifyElectricMagneticPeriods,
        .constructEllipticCurvePeriods, .concludeExactSolution] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .constructEllipticCurveFamily
          .curveEquation stepIdsNodup (by decide) curveClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .locateFiniteCurveSingularities
          [.curveEquation] .finiteCurveSingularities
          stepIdsNodup (by decide)
      intro premises
      have _curve :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .curveEquation
            (.atom .ellipticCurveHasPaperEquation)
            (by rfl) (premises .curveEquation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .finiteCurveSingularities
          (.atom .curveFiniteSingularitiesMatchPhysicalPoints)
          (by rfl)
          (context.framework.finite_curve_singularities_match_physical_points
            coordinates)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .selectSeibergWittenDifferential
          [.curveEquation] .selectedDifferential
          stepIdsNodup (by decide)
      intro premises
      have _curve :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .curveEquation
            (.atom .ellipticCurveHasPaperEquation)
            (by rfl) (premises .curveEquation (by simp))
      exact differentialClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .differentiateSelectedDifferential
          [.selectedDifferential] .holomorphicDerivative
          stepIdsNodup (by decide)
      intro premises
      have _differential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .selectedDifferential
            (.atom .selectedDifferentialHasPaperCoefficients)
            (by rfl) (premises .selectedDifferential (by simp))
      exact derivativeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyElectricMagneticPeriods
          [.selectedDifferential] .curvePeriods
          stepIdsNodup (by decide)
      intro premises
      have _differential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .selectedDifferential
            (.atom .selectedDifferentialHasPaperCoefficients)
            (by rfl) (premises .selectedDifferential (by simp))
      exact periodsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructEllipticCurvePeriods
          [.minimalSingularities, .monodromyConsistency,
            .dyonMonodromy, .curveEquation,
            .finiteCurveSingularities, .selectedDifferential,
            .holomorphicDerivative, .curvePeriods]
          .ellipticCurveCalculation stepIdsNodup (by decide)
      intro premises
      have _minimal :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .minimalSingularities
            (.atom .minimalTwoFiniteSingularitiesAssumed)
            (by rfl) (premises .minimalSingularities (by simp))
      have _monodromy :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monodromyConsistency
            (.atom .threeMonodromiesAreConsistent)
            (by rfl) (premises .monodromyConsistency (by simp))
      have _dyon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dyonMonodromy
            (.atom .secondFiniteMonodromyIsDyonic)
            (by rfl) (premises .dyonMonodromy (by simp))
      have curveInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .curveEquation
            (.atom .ellipticCurveHasPaperEquation)
            (by rfl) (premises .curveEquation (by simp))
      have _singularities :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteCurveSingularities
            (.atom .curveFiniteSingularitiesMatchPhysicalPoints)
            (by rfl) (premises .finiteCurveSingularities (by simp))
      have differentialInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .selectedDifferential
            (.atom .selectedDifferentialHasPaperCoefficients)
            (by rfl) (premises .selectedDifferential (by simp))
      have derivativeInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .holomorphicDerivative
            (.atom .differentialDerivativeIsHolomorphic)
            (by rfl) (premises .holomorphicDerivative (by simp))
      have periodInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .curvePeriods
            (.atom .electricMagneticVariablesAreCurvePeriods)
            (by rfl) (premises .curvePeriods (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .ellipticCurveCalculation
          (.atom .ellipticCurvePeriodsRealizeRequiredData)
          (by rfl)
          (Framework.elliptic_curve_period_calculation_from_explicit_construction
            context.framework
              ⟨curveInput, coordinates, differentialInput,
                derivativeInput, periodInput⟩
              evaluation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeExactSolution
          [.theorySetup, .asymptoticFreedom, .quantumZ2Symmetry,
            .metricObstruction, .minimalSingularities,
            .masslessParticleHypothesis, .ellipticCurveCalculation,
            .bpsMasses]
          .exactSolution stepIdsNodup (by decide)
      intro premises
      have scopeInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .theorySetup
            (.atom .theoryIsPureN2SU2YangMills)
            (by rfl) (premises .theorySetup (by simp))
      have asymptoticInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .asymptoticFreedom
            (.atom .pureTheoryIsAsymptoticallyFree)
            (by rfl) (premises .asymptoticFreedom (by simp))
      have symmetryInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .quantumZ2Symmetry
            (.atom .quantumZ2ExchangesFiniteSingularities)
            (by rfl) (premises .quantumZ2Symmetry (by simp))
      have metricInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .metricObstruction
            (.atom .lowEnergyMetricNeedsDualityPatches)
            (by rfl) (premises .metricObstruction (by simp))
      have minimalInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .minimalSingularities
            (.atom .minimalTwoFiniteSingularitiesAssumed)
            (by rfl) (premises .minimalSingularities (by simp))
      have particleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      have calculationInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .ellipticCurveCalculation
            (.atom .ellipticCurvePeriodsRealizeRequiredData)
            (by rfl) (premises .ellipticCurveCalculation (by simp))
      have _massPrinciple :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bpsMasses
            (.atom .bpsCentralChargeFixesMasses)
            (by rfl) (premises .bpsMasses (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .exactSolution
          (.atom .exactLowEnergySolutionObtained)
          (by rfl)
          (context.framework.exact_low_energy_solution_from_paper_assumptions
            ⟨scopeInput, asymptoticInput, symmetryInput, metricInput,
              minimalInput, particleInput⟩
            calculationInput uniqueness massDictionary)
  have dependencyIds :
      routedArgument.routeDependencyIds exactSolutionRoute =
        [.singularityReconstruction, .localDualityAndBPS] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .exactSolution exactSolutionRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact reconstruction
    · exact localRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem confinement_route_is_semantically_realized
    [IsDomain Value]
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (reconstruction :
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
    (magneticHiggs :
      context.framework.MagneticHiggsPrinciple (Value := Value))
    (massGap : context.framework.HiggsMechanismGivesMassGap)
    (confinement :
      context.framework.MonopoleCondensationConfinesElectricCharge
        (Value := Value)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .confinement := by
  have reconstructionLookup :
      routedArgument.route? .singularityReconstruction =
        some singularityReconstructionRoute := by
    rfl
  have infraredMonopole :
      context.framework.InfraredMonopoleSector :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singularityReconstruction
        .infraredMonopoleSector
        (.atom .monopoleDataFormConnectedInfraredSector)
        reconstruction
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .singularityReconstruction
              .infraredMonopoleSector singularityReconstructionRoute
              reconstructionLookup
              (by simp [singularityReconstructionRoute]))
          (by rfl)
  have conclusion :=
    context.framework.n1_deformation_gives_monopole_condensation_and_confinement
      context.monopolePatch context.monopoleVacuum deformation
        infraredMonopole fieldIdentification nontrivial
        nonrenormalization vacuumCalculation magneticHiggs massGap confinement
  rcases conclusion with
    ⟨matterContent, localRealization, exactSuperpotential, vacuumEquations,
      nonzeroFields, atMonopolePoint, physicalCondensate,
      higgsResult, massGapResult, confinementResult⟩
  have deformationClaim :
      argument.ClaimHolds context.interpretAtom .n1Deformation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .n1Deformation
        (.atom .n1MassDeformationIsIntroduced) (by rfl) deformation
  have matterClaim :
      argument.ClaimHolds context.interpretAtom .dualQEDMatter :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dualQEDMatter
        (.atom .dualQEDFieldsHaveMonopoleCharges)
        (by rfl) matterContent
  have realizationClaim :
      argument.ClaimHolds context.interpretAtom .dualQEDRealization :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dualQEDRealization
        (.atom .dualQEDFieldsRepresentInfraredMonopoleSector)
        (by rfl) localRealization
  have superpotentialClaim :
      argument.ClaimHolds context.interpretAtom .exactSuperpotential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .exactSuperpotential
        (.atom .deformedSuperpotentialIsExact)
        (by rfl) exactSuperpotential
  have equationsClaim :
      argument.ClaimHolds context.interpretAtom .vacuumEquations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .vacuumEquations
        (.atom .vacuumEquationsAreSolved)
        (by rfl) vacuumEquations
  have pointClaim :
      argument.ClaimHolds context.interpretAtom .vacuumAtMonopolePoint :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .vacuumAtMonopolePoint
        (.atom .deformedVacuumLiesAtMonopolePoint)
        (by rfl) atMonopolePoint
  have condensateClaim :
      argument.ClaimHolds context.interpretAtom .monopoleCondensation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .monopoleCondensation
        (.atom .monopoleCondenses)
        (by rfl) physicalCondensate
  have higgsClaim :
      argument.ClaimHolds context.interpretAtom .magneticHiggs :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticHiggs
        (.atom .magneticHiggsMechanismOccurs)
        (by rfl) higgsResult
  have massGapClaim :
      argument.ClaimHolds context.interpretAtom .massGap :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massGap
        (.atom .deformedTheoryHasMassGap)
        (by rfl) massGapResult
  have confinementClaim :
      argument.ClaimHolds context.interpretAtom .confinement :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .confinement
        (.atom .electricChargeIsConfined)
        (by rfl) confinementResult
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.addN1MassDeformation, .identifyDualQEDMatter,
        .connectDualQEDMatterToInfraredSector,
        .fixExactSuperpotential, .solveVacuumEquations,
        .locateVacuumAtMonopolePoint, .deriveMonopoleCondensation,
        .applyMagneticHiggsMechanism, .deriveMassGap,
        .inferElectricConfinement] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .addN1MassDeformation
          .n1Deformation stepIdsNodup (by decide) deformationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyDualQEDMatter
          [.n1Deformation, .weakMagneticDescription]
          .dualQEDMatter stepIdsNodup (by decide)
      intro premises
      have deformationInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .n1Deformation
            (.atom .n1MassDeformationIsIntroduced)
            (by rfl) (premises .n1Deformation (by simp))
      have weakInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakMagneticDescription
            (.atom .masslessMonopoleHasWeakMagneticDescription)
            (by rfl) (premises .weakMagneticDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .dualQEDMatter
          (.atom .dualQEDFieldsHaveMonopoleCharges)
          (by rfl) (nonrenormalization deformationInput weakInput).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .connectDualQEDMatterToInfraredSector
          [.infraredMonopoleSector, .dualQEDMatter]
          .dualQEDRealization stepIdsNodup (by decide)
      intro premises
      have sectorInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .infraredMonopoleSector
            (.atom .monopoleDataFormConnectedInfraredSector)
            (by rfl) (premises .infraredMonopoleSector (by simp))
      have matterInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualQEDMatter
            (.atom .dualQEDFieldsHaveMonopoleCharges)
            (by rfl) (premises .dualQEDMatter (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .dualQEDRealization
          (.atom .dualQEDFieldsRepresentInfraredMonopoleSector)
          (by rfl)
          (context.framework.local_monopole_fields_realize_infrared_charge_sector
            context.monopolePatch sectorInput fieldIdentification
              matterInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .fixExactSuperpotential
          [.n1Deformation, .weakMagneticDescription, .dualQEDMatter]
          .exactSuperpotential stepIdsNodup (by decide)
      intro premises
      have deformationInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .n1Deformation
            (.atom .n1MassDeformationIsIntroduced)
            (by rfl) (premises .n1Deformation (by simp))
      have weakInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .weakMagneticDescription
            (.atom .masslessMonopoleHasWeakMagneticDescription)
            (by rfl) (premises .weakMagneticDescription (by simp))
      have _matter :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualQEDMatter
            (.atom .dualQEDFieldsHaveMonopoleCharges)
            (by rfl) (premises .dualQEDMatter (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .exactSuperpotential
          (.atom .deformedSuperpotentialIsExact)
          (by rfl) (nonrenormalization deformationInput weakInput).2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .solveVacuumEquations
          [.exactSuperpotential] .vacuumEquations
          stepIdsNodup (by decide)
      intro premises
      have exactPotential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .exactSuperpotential
            (.atom .deformedSuperpotentialIsExact)
            (by rfl) (premises .exactSuperpotential (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .vacuumEquations
          (.atom .vacuumEquationsAreSolved)
          (by rfl) (vacuumCalculation exactPotential nontrivial)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .locateVacuumAtMonopolePoint
          [.vacuumEquations] .vacuumAtMonopolePoint
          stepIdsNodup (by decide)
      intro premises
      have equationsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .vacuumEquations
            (.atom .vacuumEquationsAreSolved)
            (by rfl) (premises .vacuumEquations (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .vacuumAtMonopolePoint
          (.atom .deformedVacuumLiesAtMonopolePoint)
          (by rfl)
          (context.monopoleVacuum.equations_force_condensation_at_monopole_point
            context.monopolePatch equationsInput nontrivial).2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMonopoleCondensation
          [.dualQEDMatter, .vacuumEquations]
          .monopoleCondensation stepIdsNodup (by decide)
      intro premises
      have matterInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualQEDMatter
            (.atom .dualQEDFieldsHaveMonopoleCharges)
            (by rfl) (premises .dualQEDMatter (by simp))
      have equationsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .vacuumEquations
            (.atom .vacuumEquationsAreSolved)
            (by rfl) (premises .vacuumEquations (by simp))
      have nonzero :=
        (context.monopoleVacuum.equations_force_condensation_at_monopole_point
          context.monopolePatch equationsInput nontrivial).1
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .monopoleCondensation
          (.atom .monopoleCondenses)
          (by rfl)
          (context.monopoleVacuum.matter_content_and_nonzero_fields_realize_monopole_condensate
            context.monopolePatch matterInput nonzero)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .applyMagneticHiggsMechanism
          [.dualQEDRealization, .monopoleCondensation] .magneticHiggs
          stepIdsNodup (by decide)
      intro premises
      have realizationInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualQEDRealization
            (.atom .dualQEDFieldsRepresentInfraredMonopoleSector)
            (by rfl) (premises .dualQEDRealization (by simp))
      have condensateInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monopoleCondensation
            (.atom .monopoleCondenses)
            (by rfl) (premises .monopoleCondensation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .magneticHiggs
          (.atom .magneticHiggsMechanismOccurs)
          (by rfl)
          (magneticHiggs context.monopolePatch context.monopoleVacuum
            realizationInput condensateInput
              ElectromagneticCharge.monopole_has_nonzero_magnetic_charge)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMassGap
          [.magneticHiggs] .massGap stepIdsNodup (by decide)
      intro premises
      have higgsInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticHiggs
            (.atom .magneticHiggsMechanismOccurs)
            (by rfl) (premises .magneticHiggs (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .massGap
          (.atom .deformedTheoryHasMassGap)
          (by rfl) (massGap higgsInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferElectricConfinement
          [.dualQEDRealization, .monopoleCondensation] .confinement
          stepIdsNodup (by decide)
      intro premises
      have realizationInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualQEDRealization
            (.atom .dualQEDFieldsRepresentInfraredMonopoleSector)
            (by rfl) (premises .dualQEDRealization (by simp))
      have condensateInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monopoleCondensation
            (.atom .monopoleCondenses)
            (by rfl) (premises .monopoleCondensation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .confinement
          (.atom .electricChargeIsConfined)
          (by rfl)
          (confinement context.monopolePatch context.monopoleVacuum
            realizationInput condensateInput
              ElectromagneticCharge.monopole_pairs_nontrivially_with_electron)
  have dependencyIds :
      routedArgument.routeDependencyIds confinementRoute =
        [.singularityReconstruction, .localDualityAndBPS] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .confinement confinementRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact reconstruction
    · exact localRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem vacuum_matching_route_is_semantically_realized
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (reconstruction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (confinementRouteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .confinement)
    (dyonCondenses : context.framework.DyonCondensation)
    (vacua :
      context.framework.TwoSingularitiesGiveTwoVacua
        context.monopolePatch context.monopoleVacuum)
    (chiralBreaking : context.framework.ChiralZ4BreaksToZ2)
    (counting : context.framework.ChiralBreakingVacuumCountRule) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumMatching := by
  have reconstructionLookup :
      routedArgument.route? .singularityReconstruction =
        some singularityReconstructionRoute := by
    rfl
  have confinementLookup :
      routedArgument.route? .confinement =
        some confinementRoute := by
    rfl
  have singularities :
      context.framework.MasslessMonopoleDyonHypothesis :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singularityReconstruction
        .masslessParticleHypothesis
        (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
        reconstruction
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .singularityReconstruction
              .masslessParticleHypothesis singularityReconstructionRoute
              reconstructionLookup
              (by simp [singularityReconstructionRoute]))
          (by rfl)
  have monopoleCondenses :
      context.monopoleVacuum.RealizesChargeCondensate
        context.monopolePatch ElectromagneticCharge.monopole :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .confinement
        .monopoleCondensation (.atom .monopoleCondenses)
        confinementRouteCertificate
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .confinement .monopoleCondensation
              confinementRoute confinementLookup
              (by simp [confinementRoute]))
          (by rfl)
  have conclusion :=
    context.framework.deformation_vacua_match_chiral_symmetry_breaking
      context.monopolePatch context.monopoleVacuum
        singularities monopoleCondenses dyonCondenses vacua
          chiralBreaking counting
  have dyonClaim :
      argument.ClaimHolds context.interpretAtom .dyonCondensation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dyonCondensation
        (.atom .dyonCondensesAtSecondPoint)
        (by rfl) dyonCondenses
  have vacuaClaim :
      argument.ClaimHolds context.interpretAtom .twoVacua :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .twoVacua
        (.atom .deformationHasTwoVacua)
        (by rfl) conclusion.1
  have chiralClaim :
      argument.ClaimHolds context.interpretAtom .chiralBreaking :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .chiralBreaking
        (.atom .chiralZ4BreaksToZ2)
        (by rfl) conclusion.2.1
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        [.deriveDyonCondensation, .countTwoVacua,
         .matchChiralBreaking] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDyonCondensation
          [.masslessParticleHypothesis, .n1Deformation]
          .dyonCondensation stepIdsNodup (by decide)
      intro premises
      have _particles :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      have _deformation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .n1Deformation
            (.atom .n1MassDeformationIsIntroduced)
            (by rfl) (premises .n1Deformation (by simp))
      exact dyonClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .countTwoVacua
          [.masslessParticleHypothesis,
            .monopoleCondensation, .dyonCondensation]
          .twoVacua stepIdsNodup (by decide)
      intro premises
      have singularityInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      have monopoleInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .monopoleCondensation
            (.atom .monopoleCondenses)
            (by rfl) (premises .monopoleCondensation (by simp))
      have dyonInput :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dyonCondensation
            (.atom .dyonCondensesAtSecondPoint)
            (by rfl) (premises .dyonCondensation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .twoVacua
          (.atom .deformationHasTwoVacua)
          (by rfl) (vacua singularityInput monopoleInput dyonInput)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchChiralBreaking
          [] .chiralBreaking stepIdsNodup (by decide)
      intro _premises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .chiralBreaking
          (.atom .chiralZ4BreaksToZ2)
          (by rfl) chiralBreaking
  have dependencyIds :
      routedArgument.routeDependencyIds vacuumMatchingRoute =
        [.confinement, .singularityReconstruction,
         .localDualityAndBPS] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .vacuumMatching
      vacuumMatchingRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl | rfl
    · exact confinementRouteCertificate
    · exact reconstruction
    · exact localRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem spectrum_caveat_route_is_semantically_realized
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (reconstruction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (jumpingPrinciple :
      context.framework.BPSMassDiscussionAllowsSpectrumJumping)
    (invarianceObstruction :
      context.framework.SpectrumJumpingObstructsGlobalMonodromyInvariance)
    (noJump :
      context.framework.RealAxisContinuationAvoidsMonopoleDyonJumping)
    (semiclassicalStates :
      context.framework.SemiclassicalMonopoleDyonStatesExist)
    (continuity :
      context.framework.SemiclassicalContinuationPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectrumCaveat := by
  have localLookup :
      routedArgument.route? .localDualityAndBPS =
        some localDualityAndBPSRoute := by
    rfl
  have reconstructionLookup :
      routedArgument.route? .singularityReconstruction =
        some singularityReconstructionRoute := by
    rfl
  have massPrinciple : context.framework.BPSMassPrinciple :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .localDualityAndBPS
        .bpsMasses (.atom .bpsCentralChargeFixesMasses)
        localRoute
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .localDualityAndBPS .bpsMasses
              localDualityAndBPSRoute localLookup
              (by simp [localDualityAndBPSRoute]))
          (by rfl)
  have singularityParticles :
      context.framework.MasslessMonopoleDyonHypothesis :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .singularityReconstruction
        .masslessParticleHypothesis
        (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
        reconstruction
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .singularityReconstruction
              .masslessParticleHypothesis singularityReconstructionRoute
              reconstructionLookup
              (by simp [singularityReconstructionRoute]))
          (by rfl)
  have jumping := jumpingPrinciple massPrinciple
  have noninvariant := invarianceObstruction jumping
  have support :=
    context.framework.real_axis_continuation_supports_singularity_particles
      noJump semiclassicalStates singularityParticles continuity
  have jumpingClaim :
      argument.ClaimHolds context.interpretAtom .spectrumJumping :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .spectrumJumping
        (.atom .bpsSpectrumCanJump) (by rfl) jumping
  have noninvariantClaim :
      argument.ClaimHolds
        context.interpretAtom .spectrumNotGloballyInvariant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .spectrumNotGloballyInvariant
        (.atom .bpsSpectrumIsNotGloballyMonodromyInvariant)
        (by rfl) noninvariant
  have realAxisClaim :
      argument.ClaimHolds context.interpretAtom .realAxisNoJump :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .realAxisNoJump
        (.atom .realAxisContinuationAvoidsJumping)
        (by rfl) noJump
  have semiclassicalSpectrumClaim :
      argument.ClaimHolds context.interpretAtom .semiclassicalSpectrum :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .semiclassicalSpectrum
        (.atom .semiclassicalMonopoleAndDyonHaveGaugeHiggsRealizations)
        (by rfl) semiclassicalStates
  have continuityClaim :
      argument.ClaimHolds context.interpretAtom .branchContinuity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .branchContinuity
        (.atom .noJumpingPreservesBPSParticleBranch)
        (by rfl) continuity
  have supportClaim :
      argument.ClaimHolds context.interpretAtom .semiclassicalSupport :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .semiclassicalSupport
        (.atom .semiclassicalStatesSupportSingularityParticles)
        (by rfl) support
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
      [.allowSpectrumJumping, .rejectGlobalSpectrumInvariance,
        .identifySemiclassicalSpectrum, .continueAlongRealAxis,
        .importBranchContinuity, .supportSingularityParticles] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .allowSpectrumJumping
          [.bpsMasses] .spectrumJumping stepIdsNodup (by decide)
      intro premises
      have masses :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bpsMasses
            (.atom .bpsCentralChargeFixesMasses)
            (by rfl) (premises .bpsMasses (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .spectrumJumping
          (.atom .bpsSpectrumCanJump) (by rfl)
          (jumpingPrinciple masses)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .rejectGlobalSpectrumInvariance
          [.spectrumJumping] .spectrumNotGloballyInvariant
          stepIdsNodup (by decide)
      intro premises
      have canJump :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .spectrumJumping
            (.atom .bpsSpectrumCanJump)
            (by rfl) (premises .spectrumJumping (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .spectrumNotGloballyInvariant
          (.atom .bpsSpectrumIsNotGloballyMonodromyInvariant)
          (by rfl) (invarianceObstruction canJump)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifySemiclassicalSpectrum
          .semiclassicalSpectrum stepIdsNodup (by decide)
            semiclassicalSpectrumClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .continueAlongRealAxis
          .realAxisNoJump stepIdsNodup (by decide) realAxisClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .importBranchContinuity
          .branchContinuity stepIdsNodup (by decide) continuityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .supportSingularityParticles
          [.semiclassicalSpectrum, .realAxisNoJump,
            .branchContinuity, .masslessParticleHypothesis]
          .semiclassicalSupport stepIdsNodup (by decide)
      intro premises
      have semiclassicalWitnesses :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .semiclassicalSpectrum
            (.atom
              .semiclassicalMonopoleAndDyonHaveGaugeHiggsRealizations)
            (by rfl) (premises .semiclassicalSpectrum (by simp))
      have selectedPath :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .realAxisNoJump
            (.atom .realAxisContinuationAvoidsJumping)
            (by rfl) (premises .realAxisNoJump (by simp))
      have branchTransport :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .branchContinuity
            (.atom .noJumpingPreservesBPSParticleBranch)
            (by rfl) (premises .branchContinuity (by simp))
      have particles :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .masslessParticleHypothesis
            (.atom .finiteSingularitiesAreMasslessMonopoleAndDyon)
            (by rfl)
            (premises .masslessParticleHypothesis (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .semiclassicalSupport
          (.atom .semiclassicalStatesSupportSingularityParticles)
          (by rfl)
          (context.framework.real_axis_continuation_supports_singularity_particles
            selectedPath semiclassicalWitnesses particles branchTransport)
  have dependencyIds :
      routedArgument.routeDependencyIds spectrumCaveatRoute =
        [.singularityReconstruction, .localDualityAndBPS] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .spectrumCaveat
      spectrumCaveatRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp at dependencyMem
    rcases dependencyMem with rfl | rfl
    · exact reconstruction
    · exact localRoute
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext Point State Period Monodromy Solution Value)
    (localRoute :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (reconstruction :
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
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.SeibergWitten1994
