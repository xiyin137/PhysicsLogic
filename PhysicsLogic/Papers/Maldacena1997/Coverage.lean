import PhysicsLogic.Papers.Maldacena1997
import PhysicsLogic.Papers.Maldacena1997.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Maldacena 1997

Every atom in the auxiliary source map receives a proposition in the primary
D3-brane semantics or in an explicit paper-local context.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Maldacena1997

open PhysicsLogic.Logic

universe u v w x y z

structure BoundarySpecificationSituation where
  Specification : Type
  selectedSpecification : Specification
  conditionIsLeftUnspecifiedAt : Specification → Prop

structure SemanticContext
    (Boundary : Type u) (Observable : Type v) (Value : Type w)
    (Symmetry : Type x) (Coupling : Type y) (Effect : Type z) where
  framework :
    D3Framework Boundary Observable Value Symmetry Coupling Effect
  selectedObservable : Observable
  selectedValue : Value
  selectedEffect : Effect

  boundarySpecificationSituation : BoundarySpecificationSituation

namespace SemanticContext

variable
  {Boundary : Type u} {Observable : Type v} {Value : Type w}
  {Symmetry : Type x} {Coupling : Type y} {Effect : Type z}

/-- The paper explicitly declines to choose a boundary specification. -/
def selectedBoundarySpecificationIsLeftOpen
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect) :
    Prop :=
  context.boundarySpecificationSituation.conditionIsLeftUnspecifiedAt
    context.boundarySpecificationSituation.selectedSpecification

/--
The unresolved item is a required admissible AdS boundary condition, not a
free-floating editorial marker.
-/
def boundaryConditionIsLeftUnspecified
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect) :
    Prop :=
  (∃ boundary, context.framework.admissibleBoundaryCondition boundary) ∧
    context.selectedBoundarySpecificationIsLeftOpen

def interpretAtom
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect) :
    Atom → Prop
  | .typeIIBContainsNParallelD3Branes =>
      context.framework.D3Setup
  | .alphaPrimeTendsToZeroWithUFixed =>
      context.framework.D3DecouplingLimit
  | .fixedStretchedStringMassAndHiggsScale =>
      context.framework.scaling.FixedHiggsExpectationScale ∧
        context.framework.scaling.FixedStretchedStringMass
  | .superconformalHiggsScaleVanishes =>
      context.framework.scaling.AtSuperconformalPoint
  | .d3BranesCoincideAtSuperconformalPoint =>
      ∀ step, context.framework.scaling.interBraneSeparation step = 0
  | .fullD3MetricEquationTwoTwo =>
      context.framework.EquationTwoTwoFullD3MetricFormula
  | .d3HarmonicFunctionLosesConstantTerm =>
      context.framework.D3HarmonicNearHorizonLimit
  | .worldvolumeLimitIsN4UNSuperYangMills =>
      context.framework.WorldvolumeLimitIsSYM
  | .worldvolumeAndBulkFormLowEnergyDecomposition =>
      context.framework.WorldvolumeBulkLowEnergyDecomposition
  | .worldvolumeTheoryDecouplesFromAsymptoticBulk =>
      context.framework.WorldvolumeDecouplesFromBulk
  | .nearHorizonLimitIsAdS5TimesS5 =>
      context.framework.NearHorizonLimitIsAdS5xS5
  | .nearHorizonAndBulkFormLowEnergyDecomposition =>
      context.framework.NearHorizonBulkLowEnergyDecomposition
  | .adsRadiusIsFixedByFourPiGN =>
      context.framework.D3RadiusRelation
  | .largeNCurvatureControlConditionHolds =>
      context.framework.LargeNCurvatureControlCondition
  | .supergravityReliableInCurvatureControlledRegime =>
      context.framework.SupergravityReliableAtLargeN
  | .worldvolumeTheoryIsUnitary =>
      context.framework.WorldvolumeTheoryIsUnitary
  | .properEnergyInStringUnitsIsAlphaPrimeIndependent =>
      context.framework.StringUnitProperEnergyIsConstant
  | .finiteProperExcitationsRemainInLimit =>
      context.framework.FiniteProperExcitationsRemainInNearHorizonLimit
  | .positiveNearExtremalEnergyDensityIsFixed =>
      context.framework.scaling.PositiveFixedWorldvolumeEnergyDensity
  | .nearExtremalHorizonScaleObeysMetricRelation =>
      context.framework.NearExtremalHorizonScaleRelation
  | .nearExtremalHorizonScaleIsFixedInLimit =>
      context.framework.scaling.FixedNearExtremalHorizonScale
  | .nearExtremalHorizonScaleRemainsFinite =>
      context.framework.FiniteNearExtremalHorizonScale
  | .nearExtremalHawkingTemperatureIsFinite =>
      context.framework.NearExtremalHawkingTemperatureIsFinite
  | .hawkingFluxPropagatesIntoAdSRegion =>
      context.framework.NearExtremalBlackHoleRadiatesIntoAdS
  | .supergravitySectorIncludedInSYMHilbertSpace =>
      context.framework.hilbertSectorIncludedIn
        .nearHorizonSupergravity .d3WorldvolumeSYM
          .largeNCurvatureControlled
  | .admissibleAdSBoundaryConditionIsRequired =>
      ∃ boundary, context.framework.admissibleBoundaryCondition boundary
  | .boundaryConditionIsLeftUnspecified =>
      context.boundaryConditionIsLeftUnspecified
  | .fullTypeIIBWithBoundaryIsDualToSYM =>
      context.framework.FullQuantumDualityConjecture
  | .superconformalSymmetriesMatch =>
      context.framework.SuperconformalSymmetryMatch
  | .complexCouplingsCorrespond =>
      context.framework.CouplingDictionary
  | .gaugePerturbationTheoryIsUnreliableAtStrongCoupling =>
      ¬context.framework.perturbativeDescriptionReliable
        .d3WorldvolumeSYM .largeNCurvatureControlled
  | .supergravityCalculationsAreReliableAtStrongCoupling =>
      context.framework.SupergravityReliableAtLargeN
  | .localProcessProperEnergyIsInSupergravityWindow =>
      context.framework.LocalSupergravityProcessEnergyWindow
        context.selectedObservable
  | .exactObservableDictionaryIsSupplied =>
      context.framework.ExactDualityTransfersObservables
  | .bulkCalculationDeterminesGaugeObservable =>
      context.framework.fieldTheoryValue context.selectedObservable =
        context.selectedValue
  | .bulkQuantumEffectsAreOneOverNCorrections =>
      context.framework.QuantumEffectsAreOneOverN context.selectedEffect
  | .SYMProvidesNonperturbativeDefinitionOfBulkTheory =>
      context.framework.providesNonperturbativeDefinition
        .d3WorldvolumeSYM .nearHorizonTypeIIB

def interpretFormula
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The controlled D3-decoupling source route is realized by the primary
finite-excitation and Hawking-radiation theorem chain.
-/
theorem d3_decoupling_route_is_semantically_realized
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (setup : context.framework.D3Setup)
    (limit : context.framework.D3DecouplingLimit)
    (fullD3MetricFormula :
      context.framework.EquationTwoTwoFullD3MetricFormula)
    (conformalPoint :
      context.framework.scaling.AtSuperconformalPoint)
    (worldvolumeCalculation :
      context.framework.WorldvolumeLowEnergyCalculation)
    (nearHorizonCalculation :
      context.framework.NearHorizonMetricCalculation)
    (nearHorizonDecompositionCalculation :
      context.framework.NearHorizonBulkDecompositionCalculation)
    (identification :
      context.framework.ParallelLowEnergyDecompositionPrinciple)
    (curvatureControl :
      context.framework.LargeNCurvatureControlCondition)
    (directReliability :
      context.framework.DirectFrameSupergravityReliabilityCalculation)
    (sDualReliability :
      context.framework.SDualSupergravityReliabilityCalculation)
    (unitarity : context.framework.WorldvolumeLimitIsUnitary)
    (properEnergyCalculation :
      context.framework.ProperEnergyScalingCalculation)
    (retention :
      context.framework.ProperEnergyScalingRetainsExcitations)
    (fixedEnergyDensity :
      context.framework.scaling.PositiveFixedWorldvolumeEnergyDensity)
    (nearExtremalRelationCalculation :
      context.framework.NearExtremalHorizonRelationCalculation)
    (fixedHorizonScale :
      context.framework.scaling.FixedNearExtremalHorizonScale)
    (finiteTemperaturePrinciple :
      context.framework.FiniteNearExtremalHorizonScaleGivesFiniteHawkingTemperature)
    (hawkingPrinciple :
      context.framework.FiniteExcitationsAndNearHorizonGiveHawkingFlux)
    (radiativeDecoupling :
      context.framework.RadiativeDecouplingGivesHilbertSector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d3Decoupling := by
  have fixedHiggs :=
    context.framework.decoupling_limit_keeps_higgs_and_stretched_string_scales_fixed
      limit
  have coincidentBranes :=
    context.framework.superconformal_specialization_has_coincident_branes
      limit conformalPoint
  have worldvolumeLimit :=
    worldvolumeCalculation.1 setup limit fixedHiggs conformalPoint
      coincidentBranes
  have worldvolumeDecomposition :=
    worldvolumeCalculation.2 setup limit
  have worldvolumeDecoupling :=
    context.framework.worldvolume_decomposition_implies_bulk_decoupling
      worldvolumeDecomposition
  have harmonicLimit :=
    context.framework.d3_harmonic_function_loses_constant_term
      limit fullD3MetricFormula
  have nearHorizon :=
    nearHorizonCalculation setup limit harmonicLimit
  have nearHorizonDecomposition :=
    nearHorizonDecompositionCalculation setup limit nearHorizon
  have radiusScaling :=
    D3Framework.near_horizon_metric_coefficients_imply_radius_relation
      context.framework setup nearHorizon.2.2
  have supergravityReliable :=
    context.framework.curvature_control_yields_supergravity_reliability
      radiusScaling curvatureControl directReliability sDualReliability
  have unitary := unitarity worldvolumeLimit
  have properEnergyScaling :=
    context.framework.proper_energy_redshift_is_alpha_prime_independent
      (properEnergyCalculation setup limit nearHorizon radiusScaling)
  have finiteExcitations :=
    context.framework.finite_proper_excitations_from_redshift
      setup limit nearHorizon radiusScaling
        properEnergyCalculation retention
  have nearExtremalHorizonRelation :=
    nearExtremalRelationCalculation
      setup limit nearHorizon fixedEnergyDensity
  have finiteNearExtremalHorizon :=
    context.framework.near_extremal_energy_density_and_relation_give_finite_horizon_scale
      setup fixedEnergyDensity nearExtremalHorizonRelation fixedHorizonScale
  have finiteHawkingTemperature :=
    finiteTemperaturePrinciple finiteNearExtremalHorizon nearHorizon
  have hawkingFlux :=
    hawkingPrinciple finiteExcitations nearHorizon finiteHawkingTemperature
  have sector :=
    D3Framework.large_n_supergravity_sector_from_hawking_argument
      context.framework setup limit fullD3MetricFormula
        conformalPoint worldvolumeCalculation
        nearHorizonCalculation nearHorizonDecompositionCalculation
          identification curvatureControl directReliability sDualReliability
            unitary
            properEnergyCalculation retention hawkingFlux radiativeDecoupling
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .d3Setup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .d3Setup
        (.atom .typeIIBContainsNParallelD3Branes)
        (by rfl) setup
  have limitClaim :
      argument.ClaimHolds context.interpretAtom .decouplingLimit :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .decouplingLimit
        (.atom .alphaPrimeTendsToZeroWithUFixed)
        (by rfl) limit
  have fixedHiggsClaim :
      argument.ClaimHolds context.interpretAtom .fixedHiggsScale :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .fixedHiggsScale
        (.atom .fixedStretchedStringMassAndHiggsScale)
        (by rfl) fixedHiggs
  have conformalPointClaim :
      argument.ClaimHolds context.interpretAtom .superconformalPoint :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .superconformalPoint
        (.atom .superconformalHiggsScaleVanishes)
        (by rfl) conformalPoint
  have coincidentBranesClaim :
      argument.ClaimHolds context.interpretAtom .coincidentBranes :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .coincidentBranes
        (.atom .d3BranesCoincideAtSuperconformalPoint)
        (by rfl) coincidentBranes
  have fullD3MetricClaim :
      argument.ClaimHolds context.interpretAtom .fullD3Metric :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .fullD3Metric
        (.atom .fullD3MetricEquationTwoTwo)
        (by rfl) fullD3MetricFormula
  have harmonicClaim :
      argument.ClaimHolds
        context.interpretAtom .nearHorizonHarmonicLimit :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearHorizonHarmonicLimit
        (.atom .d3HarmonicFunctionLosesConstantTerm)
        (by rfl) harmonicLimit
  have worldvolumeClaim :
      argument.ClaimHolds
        context.interpretAtom .worldvolumeDescription :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .worldvolumeDescription
        (.atom .worldvolumeLimitIsN4UNSuperYangMills)
        (by rfl) worldvolumeLimit
  have decouplingClaim :
      argument.ClaimHolds
        context.interpretAtom .worldvolumeDecoupling :=
    PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .worldvolumeDecoupling
        (.atom .worldvolumeTheoryDecouplesFromAsymptoticBulk)
        (by rfl) worldvolumeDecoupling
  have worldvolumeDecompositionClaim :
      argument.ClaimHolds
        context.interpretAtom .worldvolumeBulkDecomposition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .worldvolumeBulkDecomposition
        (.atom .worldvolumeAndBulkFormLowEnergyDecomposition)
        (by rfl) worldvolumeDecomposition
  have nearHorizonClaim :
      argument.ClaimHolds
        context.interpretAtom .nearHorizonDescription :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearHorizonDescription
        (.atom .nearHorizonLimitIsAdS5TimesS5)
        (by rfl) nearHorizon
  have nearHorizonDecompositionClaim :
      argument.ClaimHolds
        context.interpretAtom .nearHorizonBulkDecomposition :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearHorizonBulkDecomposition
        (.atom .nearHorizonAndBulkFormLowEnergyDecomposition)
        (by rfl) nearHorizonDecomposition
  have radiusClaim :
      argument.ClaimHolds context.interpretAtom .radiusScaling :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .radiusScaling
        (.atom .adsRadiusIsFixedByFourPiGN)
        (by rfl) radiusScaling
  have strongCouplingClaim :
      argument.ClaimHolds context.interpretAtom .strongCouplingRegime :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .strongCouplingRegime
        (.atom .largeNCurvatureControlConditionHolds)
        (by rfl) curvatureControl
  have reliabilityClaim :
      argument.ClaimHolds
        context.interpretAtom .supergravityValidity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .supergravityValidity
        (.atom .supergravityReliableInCurvatureControlledRegime)
        (by rfl) supergravityReliable
  have unitarityClaim :
      argument.ClaimHolds context.interpretAtom .worldvolumeUnitarity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .worldvolumeUnitarity
        (.atom .worldvolumeTheoryIsUnitary)
        (by rfl) unitary
  have properEnergyClaim :
      argument.ClaimHolds context.interpretAtom .properEnergyScaling :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .properEnergyScaling
        (.atom .properEnergyInStringUnitsIsAlphaPrimeIndependent)
        (by rfl) properEnergyScaling
  have excitationsClaim :
      argument.ClaimHolds context.interpretAtom .finiteExcitations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteExcitations
        (.atom .finiteProperExcitationsRemainInLimit)
        (by rfl) finiteExcitations
  have energyDensityClaim :
      argument.ClaimHolds
        context.interpretAtom .nearExtremalEnergyDensity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearExtremalEnergyDensity
        (.atom .positiveNearExtremalEnergyDensityIsFixed)
        (by rfl) fixedEnergyDensity
  have horizonRelationClaim :
      argument.ClaimHolds
        context.interpretAtom .nearExtremalHorizonRelation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearExtremalHorizonRelation
        (.atom .nearExtremalHorizonScaleObeysMetricRelation)
        (by rfl) nearExtremalHorizonRelation
  have fixedHorizonClaim :
      argument.ClaimHolds
        context.interpretAtom .fixedNearExtremalHorizon :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .fixedNearExtremalHorizon
        (.atom .nearExtremalHorizonScaleIsFixedInLimit)
        (by rfl) fixedHorizonScale
  have finiteHorizonClaim :
      argument.ClaimHolds
        context.interpretAtom .finiteNearExtremalHorizon :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteNearExtremalHorizon
        (.atom .nearExtremalHorizonScaleRemainsFinite)
        (by rfl) finiteNearExtremalHorizon
  have finiteTemperatureClaim :
      argument.ClaimHolds
        context.interpretAtom .finiteHawkingTemperature :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteHawkingTemperature
        (.atom .nearExtremalHawkingTemperatureIsFinite)
        (by rfl) finiteHawkingTemperature
  have hawkingClaim :
      argument.ClaimHolds context.interpretAtom .hawkingFlux :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .hawkingFlux
        (.atom .hawkingFluxPropagatesIntoAdSRegion)
        (by rfl) hawkingFlux
  have sectorClaim :
      argument.ClaimHolds context.interpretAtom .supergravitySector :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .supergravitySector
        (.atom .supergravitySectorIncludedInSYMHilbertSpace)
        (by rfl) sector
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        d3DecouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.specifyD3Setup, .takeDecouplingLimit,
        .interpretFixedUAsHiggsScale, .selectSuperconformalPoint,
        .deriveCoincidentBranes,
        .stateFullD3MetricEquation,
        .dropHarmonicConstantTerm, .identifyWorldvolumeTheory,
        .decomposeOpenStringLowEnergyTheory, .decoupleWorldvolumeFromBulk,
        .takeNearHorizonLimit, .decomposeClosedStringLowEnergyTheory,
        .deriveRadiusScaling, .enterStrongCouplingRegime,
        .establishSupergravityRegime, .useWorldvolumeUnitarity,
        .computeProperEnergyScaling, .retainFiniteProperExcitations,
        .fixNearExtremalEnergyDensity,
        .deriveNearExtremalHorizonRelation,
        .retainFixedNearExtremalHorizon,
        .retainFiniteNearExtremalHorizon,
        .inferFiniteHawkingTemperature,
        .inferHawkingFlux, .concludeSupergravitySector]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifyD3Setup
          .d3Setup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .takeDecouplingLimit
          .decouplingLimit stepIdsNodup (by decide) limitClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .interpretFixedUAsHiggsScale
          [.decouplingLimit] .fixedHiggsScale
          stepIdsNodup (by decide)
      intro premises
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .fixedHiggsScale
          (.atom .fixedStretchedStringMassAndHiggsScale)
          (by rfl)
          (context.framework.decoupling_limit_keeps_higgs_and_stretched_string_scales_fixed
            selectedLimit)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .selectSuperconformalPoint
          .superconformalPoint stepIdsNodup (by decide)
            conformalPointClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCoincidentBranes
          [.decouplingLimit, .superconformalPoint] .coincidentBranes
          stepIdsNodup (by decide)
      intro premises
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedConformalPoint :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .superconformalPoint
            (.atom .superconformalHiggsScaleVanishes)
            (by rfl) (premises .superconformalPoint (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .coincidentBranes
          (.atom .d3BranesCoincideAtSuperconformalPoint)
          (by rfl)
          (context.framework.superconformal_specialization_has_coincident_branes
            selectedLimit selectedConformalPoint)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFullD3MetricEquation
          .fullD3Metric stepIdsNodup (by decide) fullD3MetricClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .dropHarmonicConstantTerm
          [.decouplingLimit, .fullD3Metric] .nearHorizonHarmonicLimit
          stepIdsNodup (by decide)
      intro premises
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedFullD3Metric :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fullD3Metric
            (.atom .fullD3MetricEquationTwoTwo)
            (by rfl) (premises .fullD3Metric (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearHorizonHarmonicLimit
          (.atom .d3HarmonicFunctionLosesConstantTerm)
          (by rfl)
          (context.framework.d3_harmonic_function_loses_constant_term
            selectedLimit selectedFullD3Metric)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyWorldvolumeTheory
          [.d3Setup, .decouplingLimit, .fixedHiggsScale,
            .superconformalPoint, .coincidentBranes]
          .worldvolumeDescription
          stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedFixedHiggs :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedHiggsScale
            (.atom .fixedStretchedStringMassAndHiggsScale)
            (by rfl) (premises .fixedHiggsScale (by simp))
      have selectedConformalPoint :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .superconformalPoint
            (.atom .superconformalHiggsScaleVanishes)
            (by rfl) (premises .superconformalPoint (by simp))
      have selectedCoincidentBranes :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .coincidentBranes
            (.atom .d3BranesCoincideAtSuperconformalPoint)
            (by rfl) (premises .coincidentBranes (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .worldvolumeDescription
          (.atom .worldvolumeLimitIsN4UNSuperYangMills)
          (by rfl)
          (worldvolumeCalculation.1 selectedSetup selectedLimit
            selectedFixedHiggs selectedConformalPoint
              selectedCoincidentBranes)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .decomposeOpenStringLowEnergyTheory
          [.d3Setup, .decouplingLimit] .worldvolumeBulkDecomposition
          stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .worldvolumeBulkDecomposition
          (.atom .worldvolumeAndBulkFormLowEnergyDecomposition)
          (by rfl) (worldvolumeCalculation.2 selectedSetup selectedLimit)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .decoupleWorldvolumeFromBulk
          [.worldvolumeBulkDecomposition] .worldvolumeDecoupling
          stepIdsNodup (by decide)
      intro premises
      have selectedDecomposition :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeBulkDecomposition
            (.atom .worldvolumeAndBulkFormLowEnergyDecomposition)
            (by rfl) (premises .worldvolumeBulkDecomposition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .worldvolumeDecoupling
          (.atom .worldvolumeTheoryDecouplesFromAsymptoticBulk)
          (by rfl)
          (context.framework.worldvolume_decomposition_implies_bulk_decoupling
            selectedDecomposition)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .takeNearHorizonLimit
          [.d3Setup, .decouplingLimit, .nearHorizonHarmonicLimit]
          .nearHorizonDescription stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedHarmonicLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonHarmonicLimit
            (.atom .d3HarmonicFunctionLosesConstantTerm)
            (by rfl)
            (premises .nearHorizonHarmonicLimit (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearHorizonDescription
          (.atom .nearHorizonLimitIsAdS5TimesS5)
          (by rfl)
          (nearHorizonCalculation
            selectedSetup selectedLimit selectedHarmonicLimit)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .decomposeClosedStringLowEnergyTheory
          [.d3Setup, .decouplingLimit, .nearHorizonDescription]
          .nearHorizonBulkDecomposition stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearHorizonBulkDecomposition
          (.atom .nearHorizonAndBulkFormLowEnergyDecomposition)
          (by rfl)
          (nearHorizonDecompositionCalculation
            selectedSetup selectedLimit selectedNearHorizon)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRadiusScaling
          [.d3Setup, .nearHorizonDescription] .radiusScaling
          stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .radiusScaling
          (.atom .adsRadiusIsFixedByFourPiGN)
          (by rfl)
          (context.framework.near_horizon_metric_coefficients_imply_radius_relation
            selectedSetup selectedNearHorizon.2.2)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .enterStrongCouplingRegime
          .strongCouplingRegime stepIdsNodup (by decide) strongCouplingClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishSupergravityRegime
          [.radiusScaling, .strongCouplingRegime]
          .supergravityValidity stepIdsNodup (by decide)
      intro premises
      have selectedRadius :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .radiusScaling
            (.atom .adsRadiusIsFixedByFourPiGN)
            (by rfl) (premises .radiusScaling (by simp))
      have selectedStrongCoupling :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strongCouplingRegime
            (.atom .largeNCurvatureControlConditionHolds)
            (by rfl) (premises .strongCouplingRegime (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .supergravityValidity
          (.atom .supergravityReliableInCurvatureControlledRegime)
          (by rfl)
          (context.framework.curvature_control_yields_supergravity_reliability
            selectedRadius selectedStrongCoupling directReliability
              sDualReliability)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .useWorldvolumeUnitarity
          [.worldvolumeDescription] .worldvolumeUnitarity
          stepIdsNodup (by decide)
      intro premises
      have selectedWorldvolume :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeDescription
            (.atom .worldvolumeLimitIsN4UNSuperYangMills)
            (by rfl) (premises .worldvolumeDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .worldvolumeUnitarity
          (.atom .worldvolumeTheoryIsUnitary)
          (by rfl) (unitarity selectedWorldvolume)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .computeProperEnergyScaling
          [.d3Setup, .decouplingLimit, .nearHorizonDescription,
            .radiusScaling]
          .properEnergyScaling stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedRadius :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .radiusScaling
            (.atom .adsRadiusIsFixedByFourPiGN)
            (by rfl) (premises .radiusScaling (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .properEnergyScaling
          (.atom .properEnergyInStringUnitsIsAlphaPrimeIndependent)
          (by rfl)
          (context.framework.proper_energy_redshift_is_alpha_prime_independent
            (properEnergyCalculation selectedSetup selectedLimit
              selectedNearHorizon selectedRadius))
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainFiniteProperExcitations
          [.properEnergyScaling] .finiteExcitations
          stepIdsNodup (by decide)
      intro premises
      have selectedScaling :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .properEnergyScaling
            (.atom .properEnergyInStringUnitsIsAlphaPrimeIndependent)
            (by rfl) (premises .properEnergyScaling (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .finiteExcitations
          (.atom .finiteProperExcitationsRemainInLimit)
          (by rfl) (retention selectedScaling)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .fixNearExtremalEnergyDensity
          .nearExtremalEnergyDensity stepIdsNodup (by decide)
            energyDensityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNearExtremalHorizonRelation
          [.d3Setup, .decouplingLimit, .nearHorizonDescription,
            .nearExtremalEnergyDensity]
          .nearExtremalHorizonRelation stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedLimit :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .decouplingLimit
            (.atom .alphaPrimeTendsToZeroWithUFixed)
            (by rfl) (premises .decouplingLimit (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedEnergyDensity :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExtremalEnergyDensity
            (.atom .positiveNearExtremalEnergyDensityIsFixed)
            (by rfl) (premises .nearExtremalEnergyDensity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearExtremalHorizonRelation
          (.atom .nearExtremalHorizonScaleObeysMetricRelation)
          (by rfl)
          (nearExtremalRelationCalculation selectedSetup selectedLimit
            selectedNearHorizon selectedEnergyDensity)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .retainFixedNearExtremalHorizon
          .fixedNearExtremalHorizon stepIdsNodup (by decide)
            fixedHorizonClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainFiniteNearExtremalHorizon
          [.d3Setup, .nearExtremalEnergyDensity,
            .nearExtremalHorizonRelation, .fixedNearExtremalHorizon]
          .finiteNearExtremalHorizon stepIdsNodup (by decide)
      intro premises
      have selectedSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .d3Setup
            (.atom .typeIIBContainsNParallelD3Branes)
            (by rfl) (premises .d3Setup (by simp))
      have selectedEnergyDensity :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExtremalEnergyDensity
            (.atom .positiveNearExtremalEnergyDensityIsFixed)
            (by rfl) (premises .nearExtremalEnergyDensity (by simp))
      have selectedHorizonRelation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExtremalHorizonRelation
            (.atom .nearExtremalHorizonScaleObeysMetricRelation)
            (by rfl) (premises .nearExtremalHorizonRelation (by simp))
      have selectedFixedHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedNearExtremalHorizon
            (.atom .nearExtremalHorizonScaleIsFixedInLimit)
            (by rfl) (premises .fixedNearExtremalHorizon (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .finiteNearExtremalHorizon
          (.atom .nearExtremalHorizonScaleRemainsFinite)
          (by rfl)
          (context.framework.near_extremal_energy_density_and_relation_give_finite_horizon_scale
            selectedSetup selectedEnergyDensity selectedHorizonRelation
              selectedFixedHorizon)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferFiniteHawkingTemperature
          [.nearHorizonDescription, .finiteNearExtremalHorizon]
          .finiteHawkingTemperature stepIdsNodup (by decide)
      intro premises
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedFiniteHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteNearExtremalHorizon
            (.atom .nearExtremalHorizonScaleRemainsFinite)
            (by rfl) (premises .finiteNearExtremalHorizon (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .finiteHawkingTemperature
          (.atom .nearExtremalHawkingTemperatureIsFinite)
          (by rfl)
          (finiteTemperaturePrinciple selectedFiniteHorizon
            selectedNearHorizon)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferHawkingFlux
          [.finiteExcitations, .nearHorizonDescription,
            .finiteHawkingTemperature]
          .hawkingFlux
          stepIdsNodup (by decide)
      intro premises
      have selectedExcitations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteExcitations
            (.atom .finiteProperExcitationsRemainInLimit)
            (by rfl) (premises .finiteExcitations (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedFiniteTemperature :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteHawkingTemperature
            (.atom .nearExtremalHawkingTemperatureIsFinite)
            (by rfl) (premises .finiteHawkingTemperature (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .hawkingFlux
          (.atom .hawkingFluxPropagatesIntoAdSRegion)
          (by rfl)
          (hawkingPrinciple selectedExcitations selectedNearHorizon
            selectedFiniteTemperature)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .concludeSupergravitySector
          [.worldvolumeDescription, .worldvolumeBulkDecomposition,
            .nearHorizonDescription, .nearHorizonBulkDecomposition,
            .supergravityValidity, .worldvolumeUnitarity,
            .finiteExcitations, .hawkingFlux]
          .supergravitySector stepIdsNodup (by decide)
      intro premises
      have selectedWorldvolume :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeDescription
            (.atom .worldvolumeLimitIsN4UNSuperYangMills)
            (by rfl) (premises .worldvolumeDescription (by simp))
      have selectedWorldvolumeDecomposition :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeBulkDecomposition
            (.atom .worldvolumeAndBulkFormLowEnergyDecomposition)
            (by rfl) (premises .worldvolumeBulkDecomposition (by simp))
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedNearHorizonDecomposition :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonBulkDecomposition
            (.atom .nearHorizonAndBulkFormLowEnergyDecomposition)
            (by rfl) (premises .nearHorizonBulkDecomposition (by simp))
      have selectedReliability :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .supergravityValidity
            (.atom .supergravityReliableInCurvatureControlledRegime)
            (by rfl) (premises .supergravityValidity (by simp))
      have selectedUnitarity :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeUnitarity
            (.atom .worldvolumeTheoryIsUnitary)
            (by rfl) (premises .worldvolumeUnitarity (by simp))
      have selectedExcitations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteExcitations
            (.atom .finiteProperExcitationsRemainInLimit)
            (by rfl) (premises .finiteExcitations (by simp))
      have selectedHawkingFlux :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .hawkingFlux
            (.atom .hawkingFluxPropagatesIntoAdSRegion)
            (by rfl) (premises .hawkingFlux (by simp))
      have sameQuantumTheory :=
        D3Framework.worldvolume_and_near_horizon_describe_same_quantum_theory
          context.framework selectedWorldvolume
            selectedWorldvolumeDecomposition selectedNearHorizon
              selectedNearHorizonDecomposition identification
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .supergravitySector
          (.atom .supergravitySectorIncludedInSYMHilbertSpace)
          (by rfl)
          (radiativeDecoupling
            .d3WorldvolumeSYM .nearHorizonTypeIIB
              .nearExtremalD3BlackHole .nearHorizonSupergravity
                .d3Decoupling .largeNCurvatureControlled
            sameQuantumTheory selectedUnitarity selectedExcitations
              selectedHawkingFlux selectedReliability)
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .d3Decoupling
      d3DecouplingRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument d3DecouplingRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/--
The exact-duality route is certified as conjectural: duality itself remains an
explicit input, while symmetry and coupling matches are retained as evidence.
-/
theorem exact_duality_route_is_semantically_realized
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (d3Decoupling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d3Decoupling)
    (boundaryPrinciple :
      context.framework.NearHorizonRequiresAdSBoundaryCondition)
    (boundarySpecificationOpen :
      context.selectedBoundarySpecificationIsLeftOpen)
    (duality : context.framework.FullQuantumDualityConjecture)
    (symmetryCalculation :
      context.framework.D3DescriptionSymmetryMatchingCalculation)
    (couplingCalculation :
      context.framework.D3DescriptionCouplingMatchingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactDuality := by
  have dualityClaim :
      argument.ClaimHolds context.interpretAtom .fullDualityConjecture :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .fullDualityConjecture
        (.atom .fullTypeIIBWithBoundaryIsDualToSYM)
        (by rfl) duality
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactDualityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.requireBoundaryCondition, .leaveBoundaryConditionOpen,
       .formulateFullDualityConjecture,
       .matchSuperconformalSymmetries, .matchComplexCouplings]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .requireBoundaryCondition
          [.nearHorizonDescription] .boundaryRequirement
          stepIdsNodup (by decide)
      intro premises
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .boundaryRequirement
          (.atom .admissibleAdSBoundaryConditionIsRequired)
          (by rfl) (boundaryPrinciple selectedNearHorizon)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .leaveBoundaryConditionOpen
          [.boundaryRequirement] .boundaryOpenProblem
          stepIdsNodup (by decide)
      intro premises
      have selectedBoundaryRequirement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .boundaryRequirement
            (.atom .admissibleAdSBoundaryConditionIsRequired)
            (by rfl) (premises .boundaryRequirement (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .boundaryOpenProblem
          (.atom .boundaryConditionIsLeftUnspecified)
          (by rfl)
          ⟨selectedBoundaryRequirement, boundarySpecificationOpen⟩
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .formulateFullDualityConjecture
          .fullDualityConjecture stepIdsNodup (by decide) dualityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchSuperconformalSymmetries
          [.nearHorizonDescription, .worldvolumeDescription]
          .symmetryEvidence stepIdsNodup (by decide)
      intro premises
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedWorldvolume :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeDescription
            (.atom .worldvolumeLimitIsN4UNSuperYangMills)
            (by rfl) (premises .worldvolumeDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .symmetryEvidence
          (.atom .superconformalSymmetriesMatch)
          (by rfl)
          (symmetryCalculation selectedNearHorizon selectedWorldvolume)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchComplexCouplings
          [.nearHorizonDescription, .worldvolumeDescription]
          .couplingEvidence stepIdsNodup (by decide)
      intro premises
      have selectedNearHorizon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearHorizonDescription
            (.atom .nearHorizonLimitIsAdS5TimesS5)
            (by rfl) (premises .nearHorizonDescription (by simp))
      have selectedWorldvolume :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeDescription
            (.atom .worldvolumeLimitIsN4UNSuperYangMills)
            (by rfl) (premises .worldvolumeDescription (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .couplingEvidence
          (.atom .complexCouplingsCorrespond)
          (by rfl)
          (couplingCalculation selectedNearHorizon selectedWorldvolume)
  have dependencyIds :
      routedArgument.routeDependencyIds exactDualityRoute =
        [.d3Decoupling] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .exactDuality exactDualityRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact d3Decoupling
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/--
The strong/weak route is a checked implication. D3-derived regime facts and
the local-process scope are certified as route outputs; exact duality and the
observable dictionary remain antecedents of the conditional transfer.
-/
theorem strong_weak_calculation_route_is_semantically_realized
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (d3Decoupling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .d3Decoupling)
    (gaugeFailurePrinciple :
      context.framework.StrongCouplingInvalidatesGaugePerturbationTheory)
    (localWindow :
      context.framework.LocalSupergravityProcessEnergyWindow
        context.selectedObservable)
    (calculationCorrect :
      context.framework.ReliableSupergravityCalculationsAreCorrect)
    (bulkCalculation :
      context.framework.localSupergravityComputes context.selectedObservable)
    (calculatedValue :
      context.framework.SupergravityCalculation
        context.selectedObservable context.selectedValue) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongWeakCalculation := by
  have conditionalTransfer :
      Formula.eval context.interpretAtom
        (.impl
          (Formula.conjunct
            [ .atom .fullTypeIIBWithBoundaryIsDualToSYM,
              .atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling,
              .atom .supergravityCalculationsAreReliableAtStrongCoupling,
              .atom .localProcessProperEnergyIsInSupergravityWindow,
              .atom .exactObservableDictionaryIsSupplied ])
          (.atom .bulkCalculationDeterminesGaugeObservable)) := by
    intro premises
    have eachPremise :=
      (Formula.eval_conjunct_iff context.interpretAtom _).mp premises
    have duality :=
      eachPremise
        (.atom .fullTypeIIBWithBoundaryIsDualToSYM) (by simp)
    have gaugeFailure :=
      eachPremise
        (.atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling)
        (by simp)
    have bulkReliability :=
      eachPremise
        (.atom .supergravityCalculationsAreReliableAtStrongCoupling)
        (by simp)
    have localWindow :=
      eachPremise
        (.atom .localProcessProperEnergyIsInSupergravityWindow)
        (by simp)
    have observableDictionary :=
      eachPremise
        (.atom .exactObservableDictionaryIsSupplied) (by simp)
    have complementarity : context.framework.StrongWeakComplementarity :=
      ⟨gaugeFailure, bulkReliability⟩
    exact
      (D3Framework.strong_coupling_observable_from_supergravity
        context.framework context.selectedObservable context.selectedValue
          duality observableDictionary complementarity localWindow
            calculationCorrect
            bulkCalculation calculatedValue).2
  have localWindowClaim :
      argument.ClaimHolds
        context.interpretAtom .localSupergravityEnergyWindow :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .localSupergravityEnergyWindow
        (.atom .localProcessProperEnergyIsInSupergravityWindow)
        (by rfl) localWindow
  have transferClaim :
      argument.ClaimHolds
        context.interpretAtom .conditionalObservableTransfer :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .conditionalObservableTransfer
        (.impl
          (Formula.conjunct
            [ .atom .fullTypeIIBWithBoundaryIsDualToSYM,
              .atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling,
              .atom .supergravityCalculationsAreReliableAtStrongCoupling,
              .atom .localProcessProperEnergyIsInSupergravityWindow,
              .atom .exactObservableDictionaryIsSupplied ])
          (.atom .bulkCalculationDeterminesGaugeObservable))
        (by rfl) conditionalTransfer
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        strongWeakCalculationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.delimitGaugePerturbationTheory,
       .validateBulkCalculationRegime,
       .delimitLocalSupergravityProcess,
       .transferBulkCalculation]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .delimitGaugePerturbationTheory
          [.worldvolumeDescription, .strongCouplingRegime,
            .supergravityValidity]
          .gaugeStrongCouplingFailure stepIdsNodup (by decide)
      intro premises
      have selectedWorldvolume :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .worldvolumeDescription
            (.atom .worldvolumeLimitIsN4UNSuperYangMills)
            (by rfl) (premises .worldvolumeDescription (by simp))
      have selectedStrongCoupling :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strongCouplingRegime
            (.atom .largeNCurvatureControlConditionHolds)
            (by rfl) (premises .strongCouplingRegime (by simp))
      have selectedReliability :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .supergravityValidity
            (.atom .supergravityReliableInCurvatureControlledRegime)
            (by rfl) (premises .supergravityValidity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .gaugeStrongCouplingFailure
          (.atom .gaugePerturbationTheoryIsUnreliableAtStrongCoupling)
          (by rfl)
          (gaugeFailurePrinciple selectedWorldvolume
            selectedStrongCoupling selectedReliability)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .validateBulkCalculationRegime
          [.supergravityValidity] .bulkStrongCouplingValidity
          stepIdsNodup (by decide)
      intro premises
      have selectedReliability :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .supergravityValidity
            (.atom .supergravityReliableInCurvatureControlledRegime)
            (by rfl) (premises .supergravityValidity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .bulkStrongCouplingValidity
          (.atom .supergravityCalculationsAreReliableAtStrongCoupling)
          (by rfl) selectedReliability
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .delimitLocalSupergravityProcess
          .localSupergravityEnergyWindow stepIdsNodup (by decide)
            localWindowClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .transferBulkCalculation
          .conditionalObservableTransfer stepIdsNodup (by decide)
            transferClaim
  have dependencyIds :
      routedArgument.routeDependencyIds strongWeakCalculationRoute =
        [.d3Decoupling] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .strongWeakCalculation
      strongWeakCalculationRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact d3Decoupling
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/--
The two paradigm-level proposals remain implications. Their consequents need
full duality and the corresponding interpretation dictionaries, but certifying
this conditional route does not consume a conjecture certificate.
-/
theorem interpretation_route_is_semantically_realized
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (rankDictionary :
      context.framework.DualityInterpretsBulkQuantumEffects)
    (definitionPrinciple :
      context.framework.DualityProvidesNonperturbativeDefinition) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretation := by
  have quantumEffectInterpretation :
      context.framework.FullQuantumDualityConjecture →
        context.framework.QuantumEffectsAreOneOverN
          context.selectedEffect := by
    intro duality
    exact
      D3Framework.bulk_quantum_effects_are_finite_rank_corrections
        context.framework context.selectedEffect duality rankDictionary
  have nonperturbativeDefinition :
      context.framework.FullQuantumDualityConjecture →
        context.framework.providesNonperturbativeDefinition
          .d3WorldvolumeSYM .nearHorizonTypeIIB := by
    intro duality
    exact
      D3Framework.gauge_theory_provides_nonperturbative_bulk_definition
        context.framework duality definitionPrinciple
  have quantumClaim :
      argument.ClaimHolds
        context.interpretAtom .quantumEffectInterpretation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .quantumEffectInterpretation
        (.impl
          (.atom .fullTypeIIBWithBoundaryIsDualToSYM)
          (.atom .bulkQuantumEffectsAreOneOverNCorrections))
        (by rfl) quantumEffectInterpretation
  have definitionClaim :
      argument.ClaimHolds
        context.interpretAtom .nonperturbativeDefinitionProposal :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nonperturbativeDefinitionProposal
        (.impl
          (.atom .fullTypeIIBWithBoundaryIsDualToSYM)
          (.atom .SYMProvidesNonperturbativeDefinitionOfBulkTheory))
        (by rfl) nonperturbativeDefinition
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.interpretQuantumEffects, .proposeNonperturbativeDefinition]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .interpretQuantumEffects
          .quantumEffectInterpretation stepIdsNodup (by decide)
            quantumClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .proposeNonperturbativeDefinition
          .nonperturbativeDefinitionProposal stepIdsNodup (by decide)
            definitionClaim
  apply RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
    routedArgument context.interpretAtom .interpretation
      interpretationRoute
  · rfl
  · rw [
      RoutedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        routedArgument interpretationRoute (by rfl)]
    simp [PaperArgument.ClaimsHold]
  · exact stepsSound
  · rfl
  · rfl
  · rfl

/-- Raw paper-local inputs construct every Maldacena route in order. -/
theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (setup : context.framework.D3Setup)
    (limit : context.framework.D3DecouplingLimit)
    (fullD3MetricFormula :
      context.framework.EquationTwoTwoFullD3MetricFormula)
    (conformalPoint :
      context.framework.scaling.AtSuperconformalPoint)
    (worldvolumeCalculation :
      context.framework.WorldvolumeLowEnergyCalculation)
    (nearHorizonCalculation :
      context.framework.NearHorizonMetricCalculation)
    (nearHorizonDecompositionCalculation :
      context.framework.NearHorizonBulkDecompositionCalculation)
    (identification :
      context.framework.ParallelLowEnergyDecompositionPrinciple)
    (curvatureControl :
      context.framework.LargeNCurvatureControlCondition)
    (directReliability :
      context.framework.DirectFrameSupergravityReliabilityCalculation)
    (sDualReliability :
      context.framework.SDualSupergravityReliabilityCalculation)
    (unitarity : context.framework.WorldvolumeLimitIsUnitary)
    (properEnergyCalculation :
      context.framework.ProperEnergyScalingCalculation)
    (retention :
      context.framework.ProperEnergyScalingRetainsExcitations)
    (fixedEnergyDensity :
      context.framework.scaling.PositiveFixedWorldvolumeEnergyDensity)
    (nearExtremalRelationCalculation :
      context.framework.NearExtremalHorizonRelationCalculation)
    (fixedHorizonScale :
      context.framework.scaling.FixedNearExtremalHorizonScale)
    (finiteTemperaturePrinciple :
      context.framework.FiniteNearExtremalHorizonScaleGivesFiniteHawkingTemperature)
    (hawkingPrinciple :
      context.framework.FiniteExcitationsAndNearHorizonGiveHawkingFlux)
    (radiativeDecoupling :
      context.framework.RadiativeDecouplingGivesHilbertSector)
    (boundaryPrinciple :
      context.framework.NearHorizonRequiresAdSBoundaryCondition)
    (boundarySpecificationOpen :
      context.selectedBoundarySpecificationIsLeftOpen)
    (dualityConjecture : context.framework.FullQuantumDualityConjecture)
    (symmetryCalculation :
      context.framework.D3DescriptionSymmetryMatchingCalculation)
    (couplingCalculation :
      context.framework.D3DescriptionCouplingMatchingCalculation)
    (gaugeFailurePrinciple :
      context.framework.StrongCouplingInvalidatesGaugePerturbationTheory)
    (localWindow :
      context.framework.LocalSupergravityProcessEnergyWindow
        context.selectedObservable)
    (calculationCorrect :
      context.framework.ReliableSupergravityCalculationsAreCorrect)
    (bulkCalculation :
      context.framework.localSupergravityComputes context.selectedObservable)
    (calculatedValue :
      context.framework.SupergravityCalculation
        context.selectedObservable context.selectedValue)
    (rankDictionary :
      context.framework.DualityInterpretsBulkQuantumEffects)
    (definitionPrinciple :
      context.framework.DualityProvidesNonperturbativeDefinition) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have d3 :=
    d3_decoupling_route_is_semantically_realized
      context setup limit fullD3MetricFormula conformalPoint
        worldvolumeCalculation
        nearHorizonCalculation nearHorizonDecompositionCalculation
          identification curvatureControl directReliability sDualReliability
            unitarity properEnergyCalculation retention fixedEnergyDensity
              nearExtremalRelationCalculation fixedHorizonScale
                finiteTemperaturePrinciple hawkingPrinciple
                  radiativeDecoupling
  have duality :=
    exact_duality_route_is_semantically_realized
      context d3 boundaryPrinciple boundarySpecificationOpen
        dualityConjecture symmetryCalculation couplingCalculation
  have calculation :=
    strong_weak_calculation_route_is_semantically_realized
      context d3 gaugeFailurePrinciple localWindow calculationCorrect
        bulkCalculation calculatedValue
  have interpretation :=
    interpretation_route_is_semantically_realized
      context rankDictionary definitionPrinciple
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext Boundary Observable Value Symmetry Coupling Effect)
    (setup : context.framework.D3Setup)
    (limit : context.framework.D3DecouplingLimit)
    (fullD3MetricFormula :
      context.framework.EquationTwoTwoFullD3MetricFormula)
    (conformalPoint :
      context.framework.scaling.AtSuperconformalPoint)
    (worldvolumeCalculation :
      context.framework.WorldvolumeLowEnergyCalculation)
    (nearHorizonCalculation :
      context.framework.NearHorizonMetricCalculation)
    (nearHorizonDecompositionCalculation :
      context.framework.NearHorizonBulkDecompositionCalculation)
    (identification :
      context.framework.ParallelLowEnergyDecompositionPrinciple)
    (curvatureControl :
      context.framework.LargeNCurvatureControlCondition)
    (directReliability :
      context.framework.DirectFrameSupergravityReliabilityCalculation)
    (sDualReliability :
      context.framework.SDualSupergravityReliabilityCalculation)
    (unitarity : context.framework.WorldvolumeLimitIsUnitary)
    (properEnergyCalculation :
      context.framework.ProperEnergyScalingCalculation)
    (retention :
      context.framework.ProperEnergyScalingRetainsExcitations)
    (fixedEnergyDensity :
      context.framework.scaling.PositiveFixedWorldvolumeEnergyDensity)
    (nearExtremalRelationCalculation :
      context.framework.NearExtremalHorizonRelationCalculation)
    (fixedHorizonScale :
      context.framework.scaling.FixedNearExtremalHorizonScale)
    (finiteTemperaturePrinciple :
      context.framework.FiniteNearExtremalHorizonScaleGivesFiniteHawkingTemperature)
    (hawkingPrinciple :
      context.framework.FiniteExcitationsAndNearHorizonGiveHawkingFlux)
    (radiativeDecoupling :
      context.framework.RadiativeDecouplingGivesHilbertSector)
    (boundaryPrinciple :
      context.framework.NearHorizonRequiresAdSBoundaryCondition)
    (boundarySpecificationOpen :
      context.selectedBoundarySpecificationIsLeftOpen)
    (dualityConjecture : context.framework.FullQuantumDualityConjecture)
    (symmetryCalculation :
      context.framework.D3DescriptionSymmetryMatchingCalculation)
    (couplingCalculation :
      context.framework.D3DescriptionCouplingMatchingCalculation)
    (gaugeFailurePrinciple :
      context.framework.StrongCouplingInvalidatesGaugePerturbationTheory)
    (localWindow :
      context.framework.LocalSupergravityProcessEnergyWindow
        context.selectedObservable)
    (calculationCorrect :
      context.framework.ReliableSupergravityCalculationsAreCorrect)
    (bulkCalculation :
      context.framework.localSupergravityComputes context.selectedObservable)
    (calculatedValue :
      context.framework.SupergravityCalculation
        context.selectedObservable context.selectedValue)
    (rankDictionary :
      context.framework.DualityInterpretsBulkQuantumEffects)
    (definitionPrinciple :
      context.framework.DualityProvidesNonperturbativeDefinition) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context setup limit
      fullD3MetricFormula conformalPoint worldvolumeCalculation
        nearHorizonCalculation
        nearHorizonDecompositionCalculation identification curvatureControl
          directReliability sDualReliability unitarity
            properEnergyCalculation retention fixedEnergyDensity
              nearExtremalRelationCalculation fixedHorizonScale
                finiteTemperaturePrinciple hawkingPrinciple
                  radiativeDecoupling boundaryPrinciple
                    boundarySpecificationOpen dualityConjecture
                      symmetryCalculation couplingCalculation
                        gaugeFailurePrinciple localWindow calculationCorrect
                          bulkCalculation calculatedValue rankDictionary
                            definitionPrinciple
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Maldacena1997
