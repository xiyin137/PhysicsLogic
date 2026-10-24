import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.MagneticMassDeformationConsistency

/-!
# Formal Logic of Kutasov-Schwimmer 1995

This module parses the logic of Kutasov and Schwimmer's original paper
*On Duality in Supersymmetric Yang-Mills Theory*. It keeps the proposed
adjoint-SQCD magnetic description distinct from the calculations used as
evidence for it.

The paper's detailed gauge-theory calculations remain explicit
proposition-valued hypotheses. Checked Lean theorems compose those inputs into
the stable-vacuum criterion, the proposed magnetic dictionary, anomaly and
operator checks, the one-flavor mass-flow consistency result, the polynomial
vacuum-flow result, and the paper's qualified final assessment.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KutasovSchwimmer1995

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe uField uVacuum uCoupling

structure AdjointSQCDParameters where
  colors : Nat
  flavors : Nat
  truncation : Nat
deriving DecidableEq, Repr

namespace AdjointSQCDParameters

def magneticColors (parameters : AdjointSQCDParameters) : Nat :=
  parameters.truncation * parameters.flavors - parameters.colors

def AfterOneFlavorMass
    (parameters : AdjointSQCDParameters) : AdjointSQCDParameters :=
  { parameters with flavors := parameters.flavors - 1 }

def StableRankCondition (parameters : AdjointSQCDParameters) : Prop :=
  parameters.colors <= parameters.truncation * parameters.flavors

def HasMagneticDescription (parameters : AdjointSQCDParameters) : Prop :=
  0 < parameters.truncation ∧
    parameters.colors < parameters.truncation * parameters.flavors ∧
      parameters.truncation < parameters.magneticColors

def AtSelfDualRank (parameters : AdjointSQCDParameters) : Prop :=
  parameters.truncation * parameters.flavors = 2 * parameters.colors

theorem one_flavor_mass_reduces_magnetic_rank_by_truncation
    (parameters : AdjointSQCDParameters) :
    parameters.magneticColors - parameters.truncation =
      parameters.AfterOneFlavorMass.magneticColors := by
  simp [magneticColors, AfterOneFlavorMass, Nat.mul_sub_left_distrib,
    Nat.sub_sub, Nat.add_comm]

end AdjointSQCDParameters

inductive Description where
  | electric
  | magnetic
deriving DecidableEq, Repr

inductive Regime where
  | ultraviolet
  | interactingInfrared
  | polynomialDeformation
  | oneFlavorMassFlow
  | selfDual
deriving DecidableEq, Repr

inductive OperatorFamily where
  | mesonTower
  | adjointTraceTower
  | dressedBaryonTower
deriving DecidableEq, Repr

inductive AnomalyChannel where
  | leftFlavorCubed
  | leftFlavorSquaredR
  | leftFlavorSquaredBaryon
  | rLinear
  | rCubed
  | baryonSquaredR
deriving DecidableEq, Repr

inductive Theory where
  | adjointN1SupersymmetricQCD
deriving DecidableEq, Repr

inductive World where
  | selectedAdjointSQCDInfraredSector
deriving DecidableEq, Repr

/--
Typed source provenance for the paper's one-flavor adjoint-SQCD mass test.
The token retains the adjoint meson F-term tower, nilpotent vacuum, and
truncation-sized color Higgsing that distinguish this route from ordinary
SQCD's one-color Higgsing.
-/
inductive KutasovSchwimmerMagneticMassDeformationDerivation where
  | adjointMesonFtermTowerAndNilpotentKColorHiggsing
deriving DecidableEq, Repr

structure KutasovSchwimmerTypes where
  FieldValue : Type uField
  VacuumPattern : Type uVacuum
  Coupling : Type uCoupling

/--
Paper-local physical vocabulary. The structure stores selected physical data
and proposition-valued relations, but no proofs of the desired routes or the
duality proposal.
-/
structure Framework (T : KutasovSchwimmerTypes) where
  parameters : AdjointSQCDParameters
  selectedMass : T.FieldValue
  selectedCondensate : T.FieldValue
  electricVacuum : T.VacuumPattern
  magneticVacuum : T.VacuumPattern
  selectedSelfDualCoupling : T.Coupling
  higgsedMagneticRank : Nat
  reducedFlavorCount : Nat

  validity : ValidityContext Description Regime
  describesSameInfraredPhysics :
    Description -> Description -> AdjointSQCDParameters -> Prop

  electricAdjointMatterSelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  asymptoticallyFreeAt : AdjointSQCDParameters -> Regime -> Prop
  unperturbedInteractingFixedPointSelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  adjointSuperpotentialSelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  superpotentialLiftsAdjointFlatDirectionsAt :
    AdjointSQCDParameters -> Regime -> Prop
  chiralRingTruncatedAt : AdjointSQCDParameters -> Regime -> Prop
  operatorFamilyDefinedAt :
    OperatorFamily -> AdjointSQCDParameters -> Regime -> Prop
  anomalyFreeRSymmetrySelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  superpotentialRelevantAt : AdjointSQCDParameters -> Regime -> Prop
  relevantPerturbationFlowsToNewFixedPointAt :
    AdjointSQCDParameters -> Regime -> Prop
  unperturbedFixedPointDetailedUnderstandingOpenAt :
    AdjointSQCDParameters -> Regime -> Prop

  lowerPolynomialDeformationSelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  deformationPreservesLargeFieldBehaviorAt :
    AdjointSQCDParameters -> Regime -> Prop
  polynomialCriticalPointsCountedAt :
    Nat -> AdjointSQCDParameters -> Regime -> Prop
  eigenvalueVacuumPatternSelectedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  eigenvalueMultiplicitiesSumToColorsAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  gaugeGroupBreaksIntoPolynomialFactorsAt :
    T.VacuumPattern -> Nat -> AdjointSQCDParameters -> Regime -> Prop
  adjointMassiveAndIntegratedOutAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  sqcdFactorStabilityCriterionImportedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  stableVacuumExistsAt : AdjointSQCDParameters -> Regime -> Prop
  stableVacuumCriterionCalculatedAt :
    AdjointSQCDParameters -> Regime -> Prop
  coincidentRootStabilityCriterionRetainedAt :
    AdjointSQCDParameters -> Regime -> Prop
  directDestabilizingSuperpotentialOpenAt :
    AdjointSQCDParameters -> Regime -> Prop

  magneticRankSelectedAt :
    Nat -> AdjointSQCDParameters -> Regime -> Prop
  magneticMatterContentProposedAt :
    AdjointSQCDParameters -> Regime -> Prop
  globalSymmetrySelectedAt : AdjointSQCDParameters -> Regime -> Prop
  magneticSuperpotentialSelectedAt :
    AdjointSQCDParameters -> Regime -> Prop
  magneticSuperpotentialPreservesRAt :
    AdjointSQCDParameters -> Regime -> Prop
  matterChargeAssignmentsCalculatedAt :
    AdjointSQCDParameters -> Regime -> Prop
  operatorMapProposedAt :
    OperatorFamily -> AdjointSQCDParameters -> Regime -> Prop
  dressedBaryonMapCalculatedAt :
    AdjointSQCDParameters -> Regime -> Prop
  baryonMapChargeCompatibleAt :
    AdjointSQCDParameters -> Regime -> Prop

  electricAnomalyCalculatedAt :
    AnomalyChannel -> AdjointSQCDParameters -> Regime -> Prop
  magneticAnomalyCalculatedAt :
    AnomalyChannel -> AdjointSQCDParameters -> Regime -> Prop
  anomalyCoefficientsMatchAt :
    AnomalyChannel -> AdjointSQCDParameters -> Regime -> Prop
  anomalyMatchingSupportsProposalAt :
    AdjointSQCDParameters -> Regime -> Prop
  anomalyMatchingProvesDualityAt :
    AdjointSQCDParameters -> Regime -> Prop

  oneFlavorElectricMassSelectedAt :
    T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  selectedMassNonzeroAt :
    T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  magneticLinearMesonDeformationSelectedAt :
    T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  magneticMassFTermTowerCalculatedAt :
    T.FieldValue -> T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  lastFlavorCondensateDerivedAt :
    T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  nilpotentAdjointVacuumSelectedAt :
    T.FieldValue -> AdjointSQCDParameters -> Regime -> Prop
  condensateHiggsesColorsByAt :
    T.FieldValue -> Nat -> Nat -> Nat -> AdjointSQCDParameters -> Regime ->
      Prop
  massiveFieldsIntegratedOutAt :
    AdjointSQCDParameters -> Regime -> Prop
  reducedTheoryMatchesMagneticDictionaryAt :
    AdjointSQCDParameters -> AdjointSQCDParameters -> Nat -> Regime -> Prop
  dressedMassRankReductionAt :
    Nat -> Nat -> AdjointSQCDParameters -> Regime -> Prop
  massDeformationSupportsProposalAt :
    AdjointSQCDParameters -> Regime -> Prop
  massDeformationProvesDualityAt :
    AdjointSQCDParameters -> Regime -> Prop

  electricPolynomialVacuaClassifiedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  magneticPolynomialVacuaClassifiedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  unstableMagneticVacuaExcludedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  stableVacuumCountsMatchAt :
    T.VacuumPattern -> T.VacuumPattern -> AdjointSQCDParameters -> Regime ->
      Prop
  polynomialVacuumMapCalculatedAt :
    T.VacuumPattern -> T.VacuumPattern -> AdjointSQCDParameters -> Regime ->
      Prop
  unbrokenElectricVacuumSelectedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  magneticVacuumBreaksToTwoFactorsAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  mesonFtermSetsCompositeZeroAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  quantumModuliConstraintImportedAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  baryonCondensateBreaksResidualUOneAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  standardSQCDDualityRecoveredAt :
    T.VacuumPattern -> AdjointSQCDParameters -> Regime -> Prop
  lowerTruncationProductDualitiesRecoveredAt :
    AdjointSQCDParameters -> Regime -> Prop
  polynomialFlowsConnectDualitiesAt :
    AdjointSQCDParameters -> Regime -> Prop
  polynomialFlowSupportsProposalAt :
    AdjointSQCDParameters -> Regime -> Prop
  polynomialFlowProvesDualityAt :
    AdjointSQCDParameters -> Regime -> Prop

  selfDualPointSelectedAt : AdjointSQCDParameters -> Regime -> Prop
  rChargeTwoOperatorsAppearAt :
    AdjointSQCDParameters -> Regime -> Prop
  exactMarginalityExpectedAt : AdjointSQCDParameters -> Regime -> Prop
  fixedPointManifoldDualityActionExpectedAt :
    T.Coupling -> AdjointSQCDParameters -> Regime -> Prop
  auxiliaryMesonInterpolationCalculatedAt :
    T.Coupling -> AdjointSQCDParameters -> Regime -> Prop
  n2DualityConnectionSuggestedAt :
    AdjointSQCDParameters -> Regime -> Prop
  relevanceThresholdUnknownAt : AdjointSQCDParameters -> Regime -> Prop
  freeOperatorsDecoupleAt : AdjointSQCDParameters -> Regime -> Prop
  magneticRecouplingExpectedAt : AdjointSQCDParameters -> Regime -> Prop
  freeFieldRoleOpenAt : AdjointSQCDParameters -> Regime -> Prop
  dualityProposalNotProvedAt : AdjointSQCDParameters -> Regime -> Prop

  theoryUsesDescription :
    Theory -> Description -> AdjointSQCDParameters -> Prop
  descriptionRepresentsWorld :
    Description -> World -> AdjointSQCDParameters -> Prop

structure MassFlowClaimInterpretation (T : KutasovSchwimmerTypes) where
  theoryClaim :
    Theory ->
      MagneticMassDeformationModel
        Description AdjointSQCDParameters T.FieldValue T.FieldValue Regime ->
      MagneticMassDeformationClaim -> Prop
  physicalClaim :
    World ->
      MagneticMassDeformationModel
        Description AdjointSQCDParameters T.FieldValue T.FieldValue Regime ->
      MagneticMassDeformationClaim -> Prop

namespace Framework

variable {T : KutasovSchwimmerTypes}

def validityContext (framework : Framework T) :
    ValidityContext Description Regime :=
  framework.validity

def interpretationContext (framework : Framework T) :
    InterpretationContext Description Description AdjointSQCDParameters where
  modelOf := id
  mathematicallyIsomorphic := fun left right => left = right
  physicallyEquivalent := fun left right parameters =>
    framework.describesSameInfraredPhysics left right parameters

def DualityProposal (framework : Framework T) : Prop :=
  framework.interpretationContext.physicallyEquivalent
    .electric .magnetic framework.parameters

theorem representation_equivalence_realizes_duality_proposal
    (framework : Framework T)
    (equivalence :
      framework.interpretationContext.physicallyEquivalent
        .electric .magnetic framework.parameters) :
    framework.DualityProposal :=
  equivalence

def AdjointTheorySetup (framework : Framework T) : Prop :=
  0 < framework.parameters.flavors ∧
    framework.parameters.flavors < 2 * framework.parameters.colors ∧
      framework.parameters.truncation < framework.parameters.colors ∧
        framework.validity.validAt .electric .ultraviolet ∧
          framework.electricAdjointMatterSelectedAt
              framework.parameters .ultraviolet ∧
            framework.asymptoticallyFreeAt
                framework.parameters .ultraviolet ∧
              framework.unperturbedInteractingFixedPointSelectedAt
                  framework.parameters .interactingInfrared ∧
                framework.adjointSuperpotentialSelectedAt
                  framework.parameters .ultraviolet

def AdjointConsequencesAssessment (framework : Framework T) : Prop :=
  framework.AdjointTheorySetup ->
    framework.superpotentialLiftsAdjointFlatDirectionsAt
        framework.parameters .interactingInfrared ∧
      framework.chiralRingTruncatedAt
          framework.parameters .interactingInfrared ∧
        (∀ family,
          framework.operatorFamilyDefinedAt
            family framework.parameters .interactingInfrared) ∧
          framework.anomalyFreeRSymmetrySelectedAt
              framework.parameters .interactingInfrared ∧
            (framework.superpotentialRelevantAt
                framework.parameters .interactingInfrared ->
              framework.relevantPerturbationFlowsToNewFixedPointAt
                framework.parameters .interactingInfrared) ∧
              framework.unperturbedFixedPointDetailedUnderstandingOpenAt
                framework.parameters .interactingInfrared

def EstablishedAdjointTheoryConsequences
    (framework : Framework T) : Prop :=
  framework.AdjointTheorySetup ∧
    framework.AdjointConsequencesAssessment ∧
      framework.superpotentialLiftsAdjointFlatDirectionsAt
          framework.parameters .interactingInfrared ∧
        framework.chiralRingTruncatedAt
            framework.parameters .interactingInfrared ∧
          (∀ family,
            framework.operatorFamilyDefinedAt
              family framework.parameters .interactingInfrared) ∧
            framework.anomalyFreeRSymmetrySelectedAt
                framework.parameters .interactingInfrared ∧
              (framework.superpotentialRelevantAt
                  framework.parameters .interactingInfrared ->
                framework.relevantPerturbationFlowsToNewFixedPointAt
                  framework.parameters .interactingInfrared) ∧
                framework.unperturbedFixedPointDetailedUnderstandingOpenAt
                  framework.parameters .interactingInfrared

theorem adjoint_superpotential_establishes_chiral_ring_and_operator_scope
    (framework : Framework T)
    (setup : framework.AdjointTheorySetup)
    (assessment : framework.AdjointConsequencesAssessment) :
    framework.EstablishedAdjointTheoryConsequences := by
  rcases assessment setup with
    ⟨flatDirections, chiralRing, operators, rSymmetry, fixedPointFlow,
      understandingOpen⟩
  exact
    ⟨setup, assessment, flatDirections, chiralRing, operators, rSymmetry,
      fixedPointFlow, understandingOpen⟩

def StabilityLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt .electric .polynomialDeformation ∧
    framework.lowerPolynomialDeformationSelectedAt
        framework.parameters .polynomialDeformation ∧
      framework.eigenvalueVacuumPatternSelectedAt
        framework.electricVacuum framework.parameters
          .polynomialDeformation

def StabilitySetup (framework : Framework T) : Prop :=
  framework.EstablishedAdjointTheoryConsequences ∧
    framework.StabilityLocalSetup

theorem adjoint_result_and_stability_local_setup_establish_stability_setup
    (framework : Framework T)
    (adjoint : framework.EstablishedAdjointTheoryConsequences)
    (localSetup : framework.StabilityLocalSetup) :
    framework.StabilitySetup :=
  ⟨adjoint, localSetup⟩

def StabilityCalculation (framework : Framework T) : Prop :=
  framework.StabilitySetup ->
    framework.deformationPreservesLargeFieldBehaviorAt
        framework.parameters .polynomialDeformation ∧
      framework.polynomialCriticalPointsCountedAt
          framework.parameters.truncation framework.parameters
            .polynomialDeformation ∧
        framework.eigenvalueMultiplicitiesSumToColorsAt
            framework.electricVacuum framework.parameters
              .polynomialDeformation ∧
          framework.gaugeGroupBreaksIntoPolynomialFactorsAt
              framework.electricVacuum framework.parameters.truncation
                framework.parameters .polynomialDeformation ∧
            framework.adjointMassiveAndIntegratedOutAt
                framework.electricVacuum framework.parameters
                  .polynomialDeformation ∧
              framework.sqcdFactorStabilityCriterionImportedAt
                  framework.electricVacuum framework.parameters
                    .polynomialDeformation ∧
                (framework.stableVacuumExistsAt
                    framework.parameters .polynomialDeformation <->
                  framework.parameters.StableRankCondition) ∧
                  framework.stableVacuumCriterionCalculatedAt
                    framework.parameters .polynomialDeformation ∧
                    framework.coincidentRootStabilityCriterionRetainedAt
                        framework.parameters .polynomialDeformation ∧
                      framework.directDestabilizingSuperpotentialOpenAt
                        framework.parameters .polynomialDeformation

def EstablishedStableVacuumCriterion (framework : Framework T) : Prop :=
  framework.StabilitySetup ∧
    framework.StabilityCalculation ∧
      framework.deformationPreservesLargeFieldBehaviorAt
          framework.parameters .polynomialDeformation ∧
        framework.polynomialCriticalPointsCountedAt
            framework.parameters.truncation framework.parameters
              .polynomialDeformation ∧
          framework.eigenvalueMultiplicitiesSumToColorsAt
              framework.electricVacuum framework.parameters
                .polynomialDeformation ∧
            framework.gaugeGroupBreaksIntoPolynomialFactorsAt
                framework.electricVacuum framework.parameters.truncation
                  framework.parameters .polynomialDeformation ∧
              framework.adjointMassiveAndIntegratedOutAt
                  framework.electricVacuum framework.parameters
                    .polynomialDeformation ∧
                framework.sqcdFactorStabilityCriterionImportedAt
                    framework.electricVacuum framework.parameters
                      .polynomialDeformation ∧
                  (framework.stableVacuumExistsAt
                      framework.parameters .polynomialDeformation <->
                    framework.parameters.StableRankCondition) ∧
                    framework.stableVacuumCriterionCalculatedAt
                      framework.parameters .polynomialDeformation ∧
                      framework.coincidentRootStabilityCriterionRetainedAt
                          framework.parameters .polynomialDeformation ∧
                        framework.directDestabilizingSuperpotentialOpenAt
                          framework.parameters .polynomialDeformation

theorem polynomial_deformation_establishes_stable_vacuum_criterion
    (framework : Framework T)
    (setup : framework.StabilitySetup)
    (calculation : framework.StabilityCalculation) :
    framework.EstablishedStableVacuumCriterion := by
  rcases calculation setup with
    ⟨largeField, criticalPoints, multiplicities, gaugeBreaking,
      integratedOut, factorCriterion, stableIff, calculated, coincidentRoots,
      directOpen⟩
  exact
    ⟨setup, calculation, largeField, criticalPoints, multiplicities,
      gaugeBreaking, integratedOut, factorCriterion, stableIff, calculated,
      coincidentRoots, directOpen⟩

def MagneticDictionaryLocalSetup (framework : Framework T) : Prop :=
  framework.parameters.HasMagneticDescription ∧
    framework.validity.validAt .magnetic .interactingInfrared ∧
      framework.magneticRankSelectedAt
          framework.parameters.magneticColors framework.parameters
            .interactingInfrared ∧
        framework.magneticMatterContentProposedAt
            framework.parameters .interactingInfrared ∧
          framework.globalSymmetrySelectedAt
            framework.parameters .interactingInfrared

def MagneticDictionarySetup (framework : Framework T) : Prop :=
  framework.EstablishedAdjointTheoryConsequences ∧
    framework.MagneticDictionaryLocalSetup

theorem adjoint_result_and_dictionary_local_setup_establish_dictionary_setup
    (framework : Framework T)
    (adjoint : framework.EstablishedAdjointTheoryConsequences)
    (localSetup : framework.MagneticDictionaryLocalSetup) :
    framework.MagneticDictionarySetup :=
  ⟨adjoint, localSetup⟩

def MagneticDictionaryCalculation (framework : Framework T) : Prop :=
  framework.MagneticDictionarySetup ->
    framework.magneticSuperpotentialSelectedAt
        framework.parameters .interactingInfrared ∧
      framework.magneticSuperpotentialPreservesRAt
          framework.parameters .interactingInfrared ∧
        framework.matterChargeAssignmentsCalculatedAt
            framework.parameters .interactingInfrared ∧
          (∀ family,
            framework.operatorMapProposedAt
              family framework.parameters .interactingInfrared) ∧
            framework.dressedBaryonMapCalculatedAt
              framework.parameters .interactingInfrared ∧
              framework.baryonMapChargeCompatibleAt
                framework.parameters .interactingInfrared

def EstablishedProposedMagneticDictionary
    (framework : Framework T) : Prop :=
  framework.DualityProposal ∧
    framework.MagneticDictionarySetup ∧
      framework.MagneticDictionaryCalculation ∧
        framework.magneticSuperpotentialSelectedAt
            framework.parameters .interactingInfrared ∧
          framework.magneticSuperpotentialPreservesRAt
              framework.parameters .interactingInfrared ∧
            framework.matterChargeAssignmentsCalculatedAt
                framework.parameters .interactingInfrared ∧
              (∀ family,
                framework.operatorMapProposedAt
                  family framework.parameters .interactingInfrared) ∧
                framework.dressedBaryonMapCalculatedAt
                  framework.parameters .interactingInfrared ∧
                  framework.baryonMapChargeCompatibleAt
                    framework.parameters .interactingInfrared

theorem proposed_magnetic_matter_and_operator_maps_establish_dictionary
    (framework : Framework T)
    (proposal :
      framework.interpretationContext.physicallyEquivalent
        .electric .magnetic framework.parameters)
    (setup : framework.MagneticDictionarySetup)
    (calculation : framework.MagneticDictionaryCalculation) :
    framework.EstablishedProposedMagneticDictionary := by
  have realizedProposal :=
    framework.representation_equivalence_realizes_duality_proposal proposal
  rcases calculation setup with
    ⟨superpotential, rSymmetry, matterCharges, maps, baryonMap,
      chargeCompatibility⟩
  exact
    ⟨realizedProposal, setup, calculation, superpotential, rSymmetry,
      matterCharges, maps, baryonMap, chargeCompatibility⟩

def AnomalyMatchingSetup (framework : Framework T) : Prop :=
  framework.EstablishedProposedMagneticDictionary

theorem dictionary_result_establishes_anomaly_matching_setup
    (framework : Framework T)
    (dictionary : framework.EstablishedProposedMagneticDictionary) :
    framework.AnomalyMatchingSetup :=
  dictionary

def AnomalyMatchingCalculation (framework : Framework T) : Prop :=
  framework.AnomalyMatchingSetup ->
    (∀ channel,
      framework.electricAnomalyCalculatedAt
          channel framework.parameters .interactingInfrared ∧
        framework.magneticAnomalyCalculatedAt
            channel framework.parameters .interactingInfrared ∧
          framework.anomalyCoefficientsMatchAt
            channel framework.parameters .interactingInfrared) ∧
      framework.anomalyMatchingSupportsProposalAt
          framework.parameters .interactingInfrared ∧
        ¬framework.anomalyMatchingProvesDualityAt
          framework.parameters .interactingInfrared

def EstablishedAnomalyAndOperatorChecks (framework : Framework T) : Prop :=
  framework.AnomalyMatchingSetup ∧
    framework.AnomalyMatchingCalculation ∧
      (∀ channel,
        framework.electricAnomalyCalculatedAt
            channel framework.parameters .interactingInfrared ∧
          framework.magneticAnomalyCalculatedAt
              channel framework.parameters .interactingInfrared ∧
            framework.anomalyCoefficientsMatchAt
              channel framework.parameters .interactingInfrared) ∧
        framework.anomalyMatchingSupportsProposalAt
            framework.parameters .interactingInfrared ∧
          ¬framework.anomalyMatchingProvesDualityAt
            framework.parameters .interactingInfrared

theorem anomaly_and_baryon_checks_supply_evidence_not_duality
    (framework : Framework T)
    (setup : framework.AnomalyMatchingSetup)
    (calculation : framework.AnomalyMatchingCalculation) :
    framework.EstablishedAnomalyAndOperatorChecks := by
  rcases calculation setup with ⟨channels, evidence, notProof⟩
  exact ⟨setup, calculation, channels, evidence, notProof⟩

def OneFlavorMassLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt .electric .oneFlavorMassFlow ∧
    framework.validity.validAt .magnetic .oneFlavorMassFlow ∧
      framework.oneFlavorElectricMassSelectedAt
          framework.selectedMass framework.parameters .oneFlavorMassFlow ∧
        framework.selectedMassNonzeroAt
            framework.selectedMass framework.parameters
              .oneFlavorMassFlow ∧
          framework.magneticLinearMesonDeformationSelectedAt
            framework.selectedMass framework.parameters
              .oneFlavorMassFlow

def OneFlavorMassSetup (framework : Framework T) : Prop :=
  framework.EstablishedProposedMagneticDictionary ∧
    framework.OneFlavorMassLocalSetup

theorem dictionary_result_and_mass_local_setup_establish_mass_setup
    (framework : Framework T)
    (dictionary : framework.EstablishedProposedMagneticDictionary)
    (localSetup : framework.OneFlavorMassLocalSetup) :
    framework.OneFlavorMassSetup :=
  ⟨dictionary, localSetup⟩

def OneFlavorMassCalculation (framework : Framework T) : Prop :=
  framework.OneFlavorMassSetup ->
    framework.magneticMassFTermTowerCalculatedAt
        framework.selectedMass framework.selectedCondensate
          framework.parameters .oneFlavorMassFlow ∧
      framework.lastFlavorCondensateDerivedAt
          framework.selectedCondensate framework.parameters
            .oneFlavorMassFlow ∧
        framework.nilpotentAdjointVacuumSelectedAt
            framework.selectedCondensate framework.parameters
              .oneFlavorMassFlow ∧
          framework.condensateHiggsesColorsByAt
              framework.selectedCondensate framework.parameters.truncation
                framework.parameters.magneticColors
                  framework.higgsedMagneticRank framework.parameters
                    .oneFlavorMassFlow ∧
            framework.higgsedMagneticRank =
                framework.parameters.magneticColors -
                  framework.parameters.truncation ∧
              framework.reducedFlavorCount =
                  framework.parameters.flavors - 1 ∧
                framework.massiveFieldsIntegratedOutAt
                    framework.parameters .oneFlavorMassFlow ∧
                  framework.reducedTheoryMatchesMagneticDictionaryAt
                      framework.parameters
                        framework.parameters.AfterOneFlavorMass
                          framework.higgsedMagneticRank .oneFlavorMassFlow ∧
                    (∀ j,
                      1 <= j -> j <= framework.parameters.truncation ->
                        framework.dressedMassRankReductionAt
                          j (framework.parameters.truncation + 1 - j)
                            framework.parameters .oneFlavorMassFlow) ∧
                      framework.massDeformationSupportsProposalAt
                          framework.parameters .oneFlavorMassFlow ∧
                        ¬framework.massDeformationProvesDualityAt
                          framework.parameters .oneFlavorMassFlow

def EstablishedOneFlavorMassConsistency (framework : Framework T) : Prop :=
  framework.OneFlavorMassSetup ∧
    framework.OneFlavorMassCalculation ∧
      framework.magneticMassFTermTowerCalculatedAt
          framework.selectedMass framework.selectedCondensate
            framework.parameters .oneFlavorMassFlow ∧
        framework.lastFlavorCondensateDerivedAt
            framework.selectedCondensate framework.parameters
              .oneFlavorMassFlow ∧
          framework.nilpotentAdjointVacuumSelectedAt
              framework.selectedCondensate framework.parameters
                .oneFlavorMassFlow ∧
            framework.condensateHiggsesColorsByAt
                framework.selectedCondensate framework.parameters.truncation
                  framework.parameters.magneticColors
                    framework.higgsedMagneticRank framework.parameters
                      .oneFlavorMassFlow ∧
              framework.higgsedMagneticRank =
                  framework.parameters.magneticColors -
                    framework.parameters.truncation ∧
                framework.higgsedMagneticRank =
                    framework.parameters.AfterOneFlavorMass.magneticColors ∧
                  framework.reducedFlavorCount =
                      framework.parameters.AfterOneFlavorMass.flavors ∧
                    framework.massiveFieldsIntegratedOutAt
                        framework.parameters .oneFlavorMassFlow ∧
                      framework.reducedTheoryMatchesMagneticDictionaryAt
                          framework.parameters
                            framework.parameters.AfterOneFlavorMass
                              framework.higgsedMagneticRank
                                .oneFlavorMassFlow ∧
                        (∀ j,
                          1 <= j -> j <= framework.parameters.truncation ->
                            framework.dressedMassRankReductionAt
                              j (framework.parameters.truncation + 1 - j)
                                framework.parameters .oneFlavorMassFlow) ∧
                          framework.massDeformationSupportsProposalAt
                              framework.parameters .oneFlavorMassFlow ∧
                            ¬framework.massDeformationProvesDualityAt
                              framework.parameters .oneFlavorMassFlow

theorem one_flavor_mass_flow_matches_reduced_magnetic_rank
    (framework : Framework T)
    (setup : framework.OneFlavorMassSetup)
    (calculation : framework.OneFlavorMassCalculation) :
    framework.EstablishedOneFlavorMassConsistency := by
  rcases calculation setup with
    ⟨fTerms, condensate, nilpotentVacuum, higgsing, rankDrop, flavorDrop,
      integratedOut, reducedDictionary, dressedMassExtension, evidence,
      notProof⟩
  have reducedRank :
      framework.higgsedMagneticRank =
        framework.parameters.AfterOneFlavorMass.magneticColors :=
    rankDrop.trans
      framework.parameters.one_flavor_mass_reduces_magnetic_rank_by_truncation
  have reducedFlavors :
      framework.reducedFlavorCount =
        framework.parameters.AfterOneFlavorMass.flavors := by
    exact flavorDrop
  exact
    ⟨setup, calculation, fTerms, condensate, nilpotentVacuum, higgsing,
      rankDrop, reducedRank, reducedFlavors, integratedOut,
      reducedDictionary, dressedMassExtension, evidence, notProof⟩

/-! ## Shared magnetic mass-deformation adapter -/

def toMagneticMassDeformationContext
    (framework : Framework T) :
    MagneticMassDeformationContext
      Description AdjointSQCDParameters T.FieldValue T.FieldValue Regime where
  selectedElectricDescription := .electric
  selectedMagneticDescription := .magnetic
  selectedParameters := framework.parameters
  selectedReducedParameters := framework.parameters.AfterOneFlavorMass
  selectedMass := framework.selectedMass
  selectedCondensate := framework.selectedCondensate
  selectedOriginalMagneticRank := framework.parameters.magneticColors
  selectedRankDrop := framework.parameters.truncation
  selectedHiggsedMagneticRank := framework.higgsedMagneticRank
  selectedRegime := .oneFlavorMassFlow
  validity := framework.validityContext
  proposedEquivalentAt := fun electricDescription magneticDescription
      parameters regime =>
    electricDescription = .electric ∧
      magneticDescription = .magnetic ∧
        parameters = framework.parameters ∧
          regime = .oneFlavorMassFlow ∧
            framework.describesSameInfraredPhysics
              electricDescription magneticDescription parameters
  oneFlavorMassSelectedAt := fun mass parameters regime =>
    mass = framework.selectedMass ∧
      parameters = framework.parameters ∧
        regime = .oneFlavorMassFlow ∧
          framework.oneFlavorElectricMassSelectedAt
              framework.selectedMass framework.parameters
                .oneFlavorMassFlow ∧
            framework.selectedMassNonzeroAt
              framework.selectedMass framework.parameters .oneFlavorMassFlow
  magneticDeformationSelectedAt := fun mass parameters regime =>
    mass = framework.selectedMass ∧
      parameters = framework.parameters ∧
        regime = .oneFlavorMassFlow ∧
          framework.magneticLinearMesonDeformationSelectedAt
            framework.selectedMass framework.parameters .oneFlavorMassFlow
  ftermResponseCalculatedAt :=
    fun mass condensate parameters regime =>
      mass = framework.selectedMass ∧
        condensate = framework.selectedCondensate ∧
          parameters = framework.parameters ∧
            regime = .oneFlavorMassFlow ∧
              framework.magneticMassFTermTowerCalculatedAt
                framework.selectedMass framework.selectedCondensate
                  framework.parameters .oneFlavorMassFlow
  nonzeroCondensateEstablishedAt := fun condensate parameters regime =>
    condensate = framework.selectedCondensate ∧
      parameters = framework.parameters ∧
        regime = .oneFlavorMassFlow ∧
          framework.lastFlavorCondensateDerivedAt
            framework.selectedCondensate framework.parameters
              .oneFlavorMassFlow
  condensateHiggsesRankAt := fun condensate originalRank rankDrop
      higgsedRank parameters regime =>
    condensate = framework.selectedCondensate ∧
      originalRank = framework.parameters.magneticColors ∧
        rankDrop = framework.parameters.truncation ∧
          higgsedRank = framework.higgsedMagneticRank ∧
            parameters = framework.parameters ∧
              regime = .oneFlavorMassFlow ∧
                framework.nilpotentAdjointVacuumSelectedAt
                    framework.selectedCondensate framework.parameters
                      .oneFlavorMassFlow ∧
                  framework.condensateHiggsesColorsByAt
                    framework.selectedCondensate
                      framework.parameters.truncation
                        framework.parameters.magneticColors
                          framework.higgsedMagneticRank framework.parameters
                            .oneFlavorMassFlow
  reducedParametersCalculatedAt := fun parameters reduced regime =>
    parameters = framework.parameters ∧
      reduced = framework.parameters.AfterOneFlavorMass ∧
        regime = .oneFlavorMassFlow ∧
          framework.reducedFlavorCount =
              framework.parameters.AfterOneFlavorMass.flavors ∧
            framework.massiveFieldsIntegratedOutAt
              framework.parameters .oneFlavorMassFlow
  reducedRankMatchesDictionaryAt := fun reduced rank regime =>
    reduced = framework.parameters.AfterOneFlavorMass ∧
      rank = framework.higgsedMagneticRank ∧
        regime = .oneFlavorMassFlow ∧
          framework.higgsedMagneticRank =
              framework.parameters.AfterOneFlavorMass.magneticColors ∧
            framework.reducedTheoryMatchesMagneticDictionaryAt
              framework.parameters framework.parameters.AfterOneFlavorMass
                framework.higgsedMagneticRank .oneFlavorMassFlow
  massFlowSupportsProposalAt :=
    framework.massDeformationSupportsProposalAt
  massFlowProvesDualityAt := framework.massDeformationProvesDualityAt

def sharedMagneticMassDeformationModel
    (framework : Framework T) :
    MagneticMassDeformationModel
      Description AdjointSQCDParameters T.FieldValue T.FieldValue Regime :=
  framework.toMagneticMassDeformationContext.selectedModel

theorem magnetic_mass_deformation_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toMagneticMassDeformationContext
      |>.SelectedMassFlowSemanticsAt
        framework.sharedMagneticMassDeformationModel :=
  rfl

def toMagneticMassDeformationInterpretation
    (framework : Framework T)
    (claims : MassFlowClaimInterpretation T) :
    MagneticMassDeformationInterpretation
      Theory World Description AdjointSQCDParameters T.FieldValue T.FieldValue
        Regime where
  theoryUsesMagneticMassDeformationModel := fun theory model =>
    framework.theoryUsesDescription
        theory model.electricDescription model.parameters ∧
      framework.theoryUsesDescription
        theory model.magneticDescription model.parameters
  magneticMassDeformationModelRepresentsWorld := fun model world =>
    framework.descriptionRepresentsWorld
        model.electricDescription world model.parameters ∧
      framework.descriptionRepresentsWorld
        model.magneticDescription world model.parameters
  theoryClaim := claims.theoryClaim
  physicalClaim := claims.physicalClaim

/--
Paper-local realization relation for the typed adjoint-SQCD mass-flow
derivation. It keeps the raw setup and implication-valued F-term/Higgsing
calculation rather than packaging only the final consistency result.
-/
def kutasovSchwimmerMagneticMassDeformationDerivationObtains
    (framework : Framework T) :
    KutasovSchwimmerMagneticMassDeformationDerivation -> Prop
  | .adjointMesonFtermTowerAndNilpotentKColorHiggsing =>
      framework.OneFlavorMassSetup ∧
        framework.OneFlavorMassCalculation

theorem one_flavor_mass_flow_makes_shared_route_applicable
    (framework : Framework T)
    (flow : framework.EstablishedOneFlavorMassConsistency) :
    framework.toMagneticMassDeformationContext
      |>.MagneticMassDeformationRouteApplicableAt
        framework.sharedMagneticMassDeformationModel := by
  rcases flow with
    ⟨massSetup, massCalculation, fTerms, condensate, nilpotentVacuum,
      higgsing, rankDrop, reducedRank, reducedFlavors, integratedOut,
      reducedDictionary, dressedMassExtension, evidence, notProof⟩
  rcases massSetup with
    ⟨dictionary, electricValid, magneticValid, electricMass, nonzeroMass,
      magneticDeformation⟩
  have proposal := dictionary.1
  change framework.describesSameInfraredPhysics
    .electric .magnetic framework.parameters at proposal
  apply framework.toMagneticMassDeformationContext
    |>.setup_calculation_and_scope_make_route_applicable
  · exact framework.magnetic_mass_deformation_model_retains_paper_semantics
  · exact
      ⟨electricValid, magneticValid,
        ⟨rfl, rfl, rfl, rfl, proposal⟩,
        ⟨rfl, rfl, rfl, electricMass, nonzeroMass⟩,
        ⟨rfl, rfl, rfl, magneticDeformation⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _setup
      exact ⟨rfl, rfl, rfl, rfl, fTerms⟩
    · intro _setup _sharedFterms
      exact ⟨rfl, rfl, rfl, condensate⟩
    · intro _setup _sharedCondensate
      exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl,
          nilpotentVacuum, higgsing⟩
    · intro _setup _sharedHiggsing
      exact ⟨rfl, rfl, rfl, reducedFlavors, integratedOut⟩
    · intro _setup _sharedHiggsing _sharedReducedParameters
      exact ⟨rfl, rfl, rfl, reducedRank, reducedDictionary⟩
  · intro _
    exact ⟨evidence, notProof⟩

/--
The paper's raw one-flavor setup and adjoint calculation supply the shared
route after Lean executes the nilpotent-vacuum rank-reduction argument. The
caller need not provide the packaged paper endpoint.
-/
theorem one_flavor_mass_source_inputs_make_shared_route_applicable
    (framework : Framework T)
    (setup : framework.OneFlavorMassSetup)
    (calculation : framework.OneFlavorMassCalculation) :
    framework.toMagneticMassDeformationContext
      |>.MagneticMassDeformationRouteApplicableAt
        framework.sharedMagneticMassDeformationModel :=
  framework.one_flavor_mass_flow_makes_shared_route_applicable
    (framework.one_flavor_mass_flow_matches_reduced_magnetic_rank
      setup calculation)

/--
The raw Kutasov-Schwimmer adjoint mass-flow inputs structurally explain the
selected shared consistency phenomenon without consuming the packaged paper
endpoint.
-/
theorem
    one_flavor_mass_source_inputs_realize_structural_shared_consistency_explanation
    (framework : Framework T)
    (setup : framework.OneFlavorMassSetup)
    (calculation : framework.OneFlavorMassCalculation) :
    framework.toMagneticMassDeformationContext
      |>.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
        framework.sharedMagneticMassDeformationModel :=
  framework.toMagneticMassDeformationContext
    |>.applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
      (framework.one_flavor_mass_source_inputs_make_shared_route_applicable
        setup calculation)

/--
The same raw inputs realize a source-sensitive explanation whose token retains
the adjoint F-term tower and nilpotent truncation-color Higgsing.
-/
theorem
    one_flavor_mass_source_inputs_realize_source_structural_shared_consistency_explanation
    (framework : Framework T)
    (setup : framework.OneFlavorMassSetup)
    (calculation : framework.OneFlavorMassCalculation) :
    framework.toMagneticMassDeformationContext
      |>.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
        framework.sharedMagneticMassDeformationModel
          .adjointMesonFtermTowerAndNilpotentKColorHiggsing
            framework.kutasovSchwimmerMagneticMassDeformationDerivationObtains := by
  apply framework.toMagneticMassDeformationContext
    |>.source_derivation_and_applicable_route_realize_source_structural_magnetic_mass_deformation_consistency_explanation
      framework.sharedMagneticMassDeformationModel
        .adjointMesonFtermTowerAndNilpotentKColorHiggsing
          framework.kutasovSchwimmerMagneticMassDeformationDerivationObtains
  · exact ⟨setup, calculation⟩
  · exact
      framework.one_flavor_mass_source_inputs_make_shared_route_applicable
        setup calculation

theorem one_flavor_mass_flow_realizes_shared_consistency
    (framework : Framework T)
    (flow : framework.EstablishedOneFlavorMassConsistency) :
    framework.toMagneticMassDeformationContext
      |>.EstablishedMagneticMassDeformationConsistencyAt
        framework.sharedMagneticMassDeformationModel :=
  framework.toMagneticMassDeformationContext
    |>.applicable_route_establishes_mass_deformation_consistency
      (framework.one_flavor_mass_flow_makes_shared_route_applicable flow)

theorem one_flavor_mass_flow_exhibits_nonvacuous_shared_consistency
    (framework : Framework T)
    (flow : framework.EstablishedOneFlavorMassConsistency) :
    framework.sharedMagneticMassDeformationModel
      |>.NonvacuousMagneticMassDeformationConsistencyAt :=
  framework.toMagneticMassDeformationContext
    |>.established_result_exhibits_nonvacuous_mass_deformation_consistency
      (framework.one_flavor_mass_flow_realizes_shared_consistency flow)

theorem magnetic_mass_deformation_model_inputs_establish_grounding
    (framework : Framework T)
    (claims : MassFlowClaimInterpretation T)
    (theoryElectric : framework.theoryUsesDescription
      .adjointN1SupersymmetricQCD .electric framework.parameters)
    (theoryMagnetic : framework.theoryUsesDescription
      .adjointN1SupersymmetricQCD .magnetic framework.parameters)
    (worldElectric : framework.descriptionRepresentsWorld
      .electric .selectedAdjointSQCDInfraredSector framework.parameters)
    (worldMagnetic : framework.descriptionRepresentsWorld
      .magnetic .selectedAdjointSQCDInfraredSector framework.parameters)
    (theoryTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext
          |>.SharedClaimHoldsAt
            framework.sharedMagneticMassDeformationModel claim) ->
          claims.theoryClaim .adjointN1SupersymmetricQCD
            framework.sharedMagneticMassDeformationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext
          |>.SharedClaimHoldsAt
            framework.sharedMagneticMassDeformationModel claim) ->
          claims.physicalClaim .selectedAdjointSQCDInfraredSector
            framework.sharedMagneticMassDeformationModel claim) :
    framework.toMagneticMassDeformationContext
      |>.TheoryModelGroundingAt
        (framework.toMagneticMassDeformationInterpretation claims)
          .adjointN1SupersymmetricQCD
            .selectedAdjointSQCDInfraredSector
              framework.sharedMagneticMassDeformationModel := by
  apply framework.toMagneticMassDeformationContext
    |>.theory_model_inputs_establish_grounding
      (framework.toMagneticMassDeformationInterpretation claims)
  · exact framework.magnetic_mass_deformation_model_retains_paper_semantics
  · exact ⟨theoryElectric, theoryMagnetic⟩
  · exact ⟨worldElectric, worldMagnetic⟩
  · exact theoryTransfer
  · exact worldTransfer

theorem mass_flow_establishes_grounded_shared_consistency
    (framework : Framework T)
    (claims : MassFlowClaimInterpretation T)
    (flow : framework.EstablishedOneFlavorMassConsistency)
    (theoryElectric : framework.theoryUsesDescription
      .adjointN1SupersymmetricQCD .electric framework.parameters)
    (theoryMagnetic : framework.theoryUsesDescription
      .adjointN1SupersymmetricQCD .magnetic framework.parameters)
    (worldElectric : framework.descriptionRepresentsWorld
      .electric .selectedAdjointSQCDInfraredSector framework.parameters)
    (worldMagnetic : framework.descriptionRepresentsWorld
      .magnetic .selectedAdjointSQCDInfraredSector framework.parameters)
    (theoryTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext
          |>.SharedClaimHoldsAt
            framework.sharedMagneticMassDeformationModel claim) ->
          claims.theoryClaim .adjointN1SupersymmetricQCD
            framework.sharedMagneticMassDeformationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMagneticMassDeformationContext
          |>.SharedClaimHoldsAt
            framework.sharedMagneticMassDeformationModel claim) ->
          claims.physicalClaim .selectedAdjointSQCDInfraredSector
            framework.sharedMagneticMassDeformationModel claim) :
    framework.toMagneticMassDeformationContext
      |>.TheoryModelGroundedMagneticMassDeformationAt
        (framework.toMagneticMassDeformationInterpretation claims)
          .adjointN1SupersymmetricQCD
            .selectedAdjointSQCDInfraredSector
              framework.sharedMagneticMassDeformationModel := by
  apply framework.toMagneticMassDeformationContext
    |>.established_result_and_grounding_establish_grounded_result
      (framework.toMagneticMassDeformationInterpretation claims)
  · exact framework.one_flavor_mass_flow_realizes_shared_consistency flow
  · exact
      framework.magnetic_mass_deformation_model_inputs_establish_grounding
        claims theoryElectric theoryMagnetic worldElectric worldMagnetic
          theoryTransfer worldTransfer

theorem grounded_mass_flow_transfers_every_shared_claim
    (framework : Framework T)
    (claims : MassFlowClaimInterpretation T)
    (grounded :
      framework.toMagneticMassDeformationContext
        |>.TheoryModelGroundedMagneticMassDeformationAt
          (framework.toMagneticMassDeformationInterpretation claims)
            .adjointN1SupersymmetricQCD
              .selectedAdjointSQCDInfraredSector
                framework.sharedMagneticMassDeformationModel) :
    ∀ claim,
      (framework.toMagneticMassDeformationContext
        |>.toTheoryModelContext
          (framework.toMagneticMassDeformationInterpretation claims)
        |>.theoryEntails
          (MagneticMassDeformationContext.massDeformationTheoryAt
            Theory.adjointN1SupersymmetricQCD
              framework.sharedMagneticMassDeformationModel)
          claim ()) ∧
        (framework.toMagneticMassDeformationContext
          |>.toTheoryModelContext
            (framework.toMagneticMassDeformationInterpretation claims)
          |>.trueIn
            (MagneticMassDeformationContext.massDeformationWorldAt
              World.selectedAdjointSQCDInfraredSector
                framework.sharedMagneticMassDeformationModel)
            claim ()) :=
  framework.toMagneticMassDeformationContext
    |>.grounded_result_transfers_all_claims_to_theory_and_world
      (framework.toMagneticMassDeformationInterpretation claims) grounded

def PolynomialVacuumFlowLocalSetup (framework : Framework T) : Prop :=
  framework.lowerPolynomialDeformationSelectedAt
      framework.parameters .polynomialDeformation ∧
    framework.eigenvalueVacuumPatternSelectedAt
        framework.electricVacuum framework.parameters
          .polynomialDeformation ∧
      framework.eigenvalueVacuumPatternSelectedAt
        framework.magneticVacuum framework.parameters
          .polynomialDeformation

def PolynomialVacuumFlowSetup (framework : Framework T) : Prop :=
  framework.EstablishedStableVacuumCriterion ∧
    framework.EstablishedProposedMagneticDictionary ∧
      framework.PolynomialVacuumFlowLocalSetup

theorem stability_dictionary_and_polynomial_local_setup_establish_polynomial_setup
    (framework : Framework T)
    (stability : framework.EstablishedStableVacuumCriterion)
    (dictionary : framework.EstablishedProposedMagneticDictionary)
    (localSetup : framework.PolynomialVacuumFlowLocalSetup) :
    framework.PolynomialVacuumFlowSetup :=
  ⟨stability, dictionary, localSetup⟩

def PolynomialVacuumFlowCalculation (framework : Framework T) : Prop :=
  framework.PolynomialVacuumFlowSetup ->
    framework.electricPolynomialVacuaClassifiedAt
        framework.electricVacuum framework.parameters
          .polynomialDeformation ∧
      framework.magneticPolynomialVacuaClassifiedAt
          framework.magneticVacuum framework.parameters
            .polynomialDeformation ∧
        framework.unstableMagneticVacuaExcludedAt
            framework.magneticVacuum framework.parameters
              .polynomialDeformation ∧
          framework.stableVacuumCountsMatchAt
              framework.electricVacuum framework.magneticVacuum
                framework.parameters .polynomialDeformation ∧
            framework.polynomialVacuumMapCalculatedAt
                framework.electricVacuum framework.magneticVacuum
                  framework.parameters .polynomialDeformation ∧
              framework.unbrokenElectricVacuumSelectedAt
                  framework.electricVacuum framework.parameters
                    .polynomialDeformation ∧
                framework.magneticVacuumBreaksToTwoFactorsAt
                    framework.magneticVacuum framework.parameters
                      .polynomialDeformation ∧
                  framework.mesonFtermSetsCompositeZeroAt
                      framework.magneticVacuum framework.parameters
                        .polynomialDeformation ∧
                    framework.quantumModuliConstraintImportedAt
                        framework.magneticVacuum framework.parameters
                          .polynomialDeformation ∧
                      framework.baryonCondensateBreaksResidualUOneAt
                          framework.magneticVacuum framework.parameters
                            .polynomialDeformation ∧
                        framework.standardSQCDDualityRecoveredAt
                            framework.magneticVacuum framework.parameters
                              .polynomialDeformation ∧
                          framework.lowerTruncationProductDualitiesRecoveredAt
                              framework.parameters .polynomialDeformation ∧
                            framework.polynomialFlowsConnectDualitiesAt
                                framework.parameters .polynomialDeformation ∧
                              framework.polynomialFlowSupportsProposalAt
                                  framework.parameters
                                    .polynomialDeformation ∧
                                ¬framework.polynomialFlowProvesDualityAt
                                  framework.parameters .polynomialDeformation

def EstablishedPolynomialVacuumFlow (framework : Framework T) : Prop :=
  framework.PolynomialVacuumFlowSetup ∧
    framework.PolynomialVacuumFlowCalculation ∧
      framework.electricPolynomialVacuaClassifiedAt
          framework.electricVacuum framework.parameters
            .polynomialDeformation ∧
        framework.magneticPolynomialVacuaClassifiedAt
            framework.magneticVacuum framework.parameters
              .polynomialDeformation ∧
          framework.unstableMagneticVacuaExcludedAt
              framework.magneticVacuum framework.parameters
                .polynomialDeformation ∧
            framework.stableVacuumCountsMatchAt
                framework.electricVacuum framework.magneticVacuum
                  framework.parameters .polynomialDeformation ∧
              framework.polynomialVacuumMapCalculatedAt
                  framework.electricVacuum framework.magneticVacuum
                    framework.parameters .polynomialDeformation ∧
                framework.unbrokenElectricVacuumSelectedAt
                    framework.electricVacuum framework.parameters
                      .polynomialDeformation ∧
                  framework.magneticVacuumBreaksToTwoFactorsAt
                      framework.magneticVacuum framework.parameters
                        .polynomialDeformation ∧
                    framework.mesonFtermSetsCompositeZeroAt
                        framework.magneticVacuum framework.parameters
                          .polynomialDeformation ∧
                      framework.quantumModuliConstraintImportedAt
                          framework.magneticVacuum framework.parameters
                            .polynomialDeformation ∧
                        framework.baryonCondensateBreaksResidualUOneAt
                            framework.magneticVacuum framework.parameters
                              .polynomialDeformation ∧
                          framework.standardSQCDDualityRecoveredAt
                              framework.magneticVacuum framework.parameters
                                .polynomialDeformation ∧
                            framework.lowerTruncationProductDualitiesRecoveredAt
                                framework.parameters .polynomialDeformation ∧
                              framework.polynomialFlowsConnectDualitiesAt
                                  framework.parameters
                                    .polynomialDeformation ∧
                                framework.polynomialFlowSupportsProposalAt
                                    framework.parameters
                                      .polynomialDeformation ∧
                                  ¬framework.polynomialFlowProvesDualityAt
                                    framework.parameters
                                      .polynomialDeformation

theorem polynomial_vacuum_map_supplies_further_consistency_evidence
    (framework : Framework T)
    (setup : framework.PolynomialVacuumFlowSetup)
    (calculation : framework.PolynomialVacuumFlowCalculation) :
    framework.EstablishedPolynomialVacuumFlow := by
  rcases calculation setup with
    ⟨electricVacua, magneticVacua, unstableExcluded, counts, vacuumMap,
      electricUnbroken, magneticBreaking, mesonZero, quantumConstraint,
      baryonCondensate, standardDuality, lowerDualities, connected, evidence,
      notProof⟩
  exact
    ⟨setup, calculation, electricVacua, magneticVacua, unstableExcluded,
      counts, vacuumMap, electricUnbroken, magneticBreaking, mesonZero,
      quantumConstraint, baryonCondensate, standardDuality, lowerDualities,
      connected, evidence, notProof⟩

def QualifiedCommentsLocalSetup (framework : Framework T) : Prop :=
  framework.parameters.AtSelfDualRank ∧
    framework.validity.validAt .electric .selfDual ∧
      framework.validity.validAt .magnetic .selfDual ∧
        framework.selfDualPointSelectedAt
          framework.parameters .selfDual

def QualifiedCommentsSetup (framework : Framework T) : Prop :=
  framework.EstablishedProposedMagneticDictionary ∧
    framework.QualifiedCommentsLocalSetup

theorem dictionary_result_and_comments_local_setup_establish_comments_setup
    (framework : Framework T)
    (dictionary : framework.EstablishedProposedMagneticDictionary)
    (localSetup : framework.QualifiedCommentsLocalSetup) :
    framework.QualifiedCommentsSetup :=
  ⟨dictionary, localSetup⟩

def QualifiedCommentsAssessment (framework : Framework T) : Prop :=
  framework.QualifiedCommentsSetup ->
    framework.rChargeTwoOperatorsAppearAt
        framework.parameters .selfDual ∧
      framework.exactMarginalityExpectedAt
          framework.parameters .selfDual ∧
        framework.fixedPointManifoldDualityActionExpectedAt
            framework.selectedSelfDualCoupling framework.parameters
              .selfDual ∧
          framework.auxiliaryMesonInterpolationCalculatedAt
              framework.selectedSelfDualCoupling framework.parameters
                .selfDual ∧
            framework.n2DualityConnectionSuggestedAt
                framework.parameters .selfDual ∧
              framework.relevanceThresholdUnknownAt
                  framework.parameters .interactingInfrared ∧
                framework.freeOperatorsDecoupleAt
                    framework.parameters .interactingInfrared ∧
                  framework.magneticRecouplingExpectedAt
                      framework.parameters .interactingInfrared ∧
                    framework.freeFieldRoleOpenAt
                        framework.parameters .interactingInfrared ∧
                      framework.dualityProposalNotProvedAt
                        framework.parameters .interactingInfrared

def EstablishedQualifiedComments (framework : Framework T) : Prop :=
  framework.QualifiedCommentsSetup ∧
    framework.QualifiedCommentsAssessment ∧
      framework.rChargeTwoOperatorsAppearAt
          framework.parameters .selfDual ∧
        framework.exactMarginalityExpectedAt
            framework.parameters .selfDual ∧
          framework.fixedPointManifoldDualityActionExpectedAt
              framework.selectedSelfDualCoupling framework.parameters
                .selfDual ∧
            framework.auxiliaryMesonInterpolationCalculatedAt
                framework.selectedSelfDualCoupling framework.parameters
                  .selfDual ∧
              framework.n2DualityConnectionSuggestedAt
                  framework.parameters .selfDual ∧
                framework.relevanceThresholdUnknownAt
                    framework.parameters .interactingInfrared ∧
                  framework.freeOperatorsDecoupleAt
                      framework.parameters .interactingInfrared ∧
                    framework.magneticRecouplingExpectedAt
                        framework.parameters .interactingInfrared ∧
                      framework.freeFieldRoleOpenAt
                          framework.parameters .interactingInfrared ∧
                        framework.dualityProposalNotProvedAt
                          framework.parameters .interactingInfrared

theorem self_dual_comments_retain_expectations_and_open_obligations
    (framework : Framework T)
    (setup : framework.QualifiedCommentsSetup)
    (assessment : framework.QualifiedCommentsAssessment) :
    framework.EstablishedQualifiedComments := by
  rcases assessment setup with
    ⟨operators, marginality, dualityAction, interpolation,
      n2Connection, thresholdOpen, decoupling, recoupling, freeRoleOpen,
      dualityOpen⟩
  exact
    ⟨setup, assessment, operators, marginality, dualityAction,
      interpolation, n2Connection, thresholdOpen, decoupling, recoupling,
      freeRoleOpen, dualityOpen⟩

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedAdjointTheoryConsequences ∧
    framework.EstablishedStableVacuumCriterion ∧
      framework.EstablishedProposedMagneticDictionary ∧
        framework.EstablishedAnomalyAndOperatorChecks ∧
          framework.EstablishedOneFlavorMassConsistency ∧
            framework.EstablishedPolynomialVacuumFlow ∧
              framework.EstablishedQualifiedComments

theorem independent_routes_establish_complete_scoped_result
    (framework : Framework T)
    (adjoint : framework.EstablishedAdjointTheoryConsequences)
    (stability : framework.EstablishedStableVacuumCriterion)
    (dictionary : framework.EstablishedProposedMagneticDictionary)
    (anomalies : framework.EstablishedAnomalyAndOperatorChecks)
    (massFlow : framework.EstablishedOneFlavorMassConsistency)
    (polynomialFlow : framework.EstablishedPolynomialVacuumFlow)
    (comments : framework.EstablishedQualifiedComments) :
    framework.CompleteScopedResult :=
  ⟨adjoint, stability, dictionary, anomalies, massFlow, polynomialFlow,
    comments⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesDescription
      .adjointN1SupersymmetricQCD .electric framework.parameters ∧
    framework.theoryUsesDescription
        .adjointN1SupersymmetricQCD .magnetic framework.parameters ∧
      framework.descriptionRepresentsWorld
          .electric .selectedAdjointSQCDInfraredSector
            framework.parameters ∧
        framework.descriptionRepresentsWorld
          .magnetic .selectedAdjointSQCDInfraredSector framework.parameters

def TheoryModelGroundedCompleteScopedResult
    (framework : Framework T) : Prop :=
  framework.CompleteScopedResult ∧ framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : Framework T)
    (result : framework.CompleteScopedResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedCompleteScopedResult :=
  ⟨result, grounding⟩

namespace Countermodels

noncomputable section

/-- A reduced, value-bearing readout of Kutasov-Schwimmer's adjoint-SQCD
checks. The anomaly normalizations set the flavor invariants to one; rank,
operator, mass-flow, polynomial-vacuum, self-dual, and grounding residuals
keep consistency evidence distinct from a proof of duality. -/
structure ReducedAdjointDualityReadout where
  colorsValue : Nat
  flavorsValue : Nat
  truncationValue : Nat
  magneticColorsValue : Nat
  mesonTowerCountValue : Nat
  adjointTraceTowerCountValue : Nat
  electricBaryonFirstOccupationValue : Nat
  electricBaryonSecondOccupationValue : Nat
  magneticBaryonFirstOccupationValue : Nat
  magneticBaryonSecondOccupationValue : Nat
  magneticDictionaryResidualValue : Real
  electricFlavorCubedAnomalyValue : Real
  magneticFlavorCubedAnomalyValue : Real
  electricFlavorSquaredRAnomalyValue : Real
  magneticFlavorSquaredRAnomalyValue : Real
  electricFlavorSquaredBaryonAnomalyValue : Real
  magneticFlavorSquaredBaryonAnomalyValue : Real
  electricRLinearAnomalyValue : Real
  magneticRLinearAnomalyValue : Real
  electricRCubedAnomalyValue : Real
  magneticRCubedAnomalyValue : Real
  electricBaryonSquaredRAnomalyValue : Real
  magneticBaryonSquaredRAnomalyValue : Real
  anomalyMatchingResidualValue : Real
  firstPolynomialFactorColorsValue : Nat
  secondPolynomialFactorColorsValue : Nat
  stableVacuumResidualValue : Real
  oneFlavorMassValue : Real
  firstMesonFTermValue : Real
  lastMesonFTermValue : Real
  lastFlavorCondensateValue : Real
  fTermTowerCountValue : Nat
  higgsedColorDropValue : Nat
  reducedFlavorCountValue : Nat
  higgsedMagneticRankValue : Nat
  massFlowResidualValue : Real
  polynomialRootCountValue : Nat
  electricPolynomialVacuumCountValue : Nat
  rawMagneticPolynomialVacuumCountValue : Nat
  stableMagneticPolynomialVacuumCountValue : Nat
  electricVacuumIndexValue : Nat
  magneticVacuumIndexValue : Nat
  mesonCompositeValue : Real
  baryonCondensateProductValue : Real
  quantumScalePowerValue : Real
  polynomialVacuumResidualValue : Real
  selfDualColorsValue : Nat
  selfDualFlavorsValue : Nat
  rChargeTwoOperatorCountValue : Nat
  expectedMarginalityResidualValue : Real
  expectedDualityActionResidualValue : Real
  establishedFixedPointCountValue : Nat
  establishedFixedPointResidualValue : Real
  physicalEquivalenceResidualValue : Real
  dualityProofResidualValue : Real
  electricTheoryUseCountValue : Nat
  magneticTheoryUseCountValue : Nat
  electricWorldRepresentationResidualValue : Real
  magneticWorldRepresentationResidualValue : Real

def ReducedAdjointDualityReadout.HasStableVacuumCriterionAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  0 < readout.colorsValue ∧
    0 < readout.flavorsValue ∧
      0 < readout.truncationValue ∧
        readout.colorsValue ≤
            readout.truncationValue * readout.flavorsValue ∧
          readout.firstPolynomialFactorColorsValue +
              readout.secondPolynomialFactorColorsValue =
            readout.colorsValue ∧
            readout.firstPolynomialFactorColorsValue ≤ readout.flavorsValue ∧
              readout.secondPolynomialFactorColorsValue ≤ readout.flavorsValue ∧
                readout.stableVacuumResidualValue = 0

def ReducedAdjointDualityReadout.HasMagneticDictionaryAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  0 < readout.truncationValue ∧
    readout.colorsValue < readout.truncationValue * readout.flavorsValue ∧
      readout.magneticColorsValue =
          readout.truncationValue * readout.flavorsValue -
            readout.colorsValue ∧
        readout.mesonTowerCountValue = readout.truncationValue ∧
          readout.adjointTraceTowerCountValue + 1 =
              readout.truncationValue ∧
            readout.electricBaryonFirstOccupationValue +
                readout.electricBaryonSecondOccupationValue =
              readout.colorsValue ∧
              readout.magneticBaryonFirstOccupationValue =
                  readout.flavorsValue -
                    readout.electricBaryonSecondOccupationValue ∧
                readout.magneticBaryonSecondOccupationValue =
                    readout.flavorsValue -
                      readout.electricBaryonFirstOccupationValue ∧
                  readout.magneticBaryonFirstOccupationValue +
                      readout.magneticBaryonSecondOccupationValue =
                    readout.magneticColorsValue ∧
                    readout.magneticDictionaryResidualValue = 0

def ReducedAdjointDualityReadout.HasAnomalyMatchingAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  0 < readout.truncationValue ∧
    0 < readout.flavorsValue ∧
      readout.electricFlavorCubedAnomalyValue =
          (readout.colorsValue : Real) ∧
        readout.electricFlavorSquaredRAnomalyValue =
            -(2 / ((readout.truncationValue : Real) + 1)) *
              (readout.colorsValue : Real) ^ 2 /
                (readout.flavorsValue : Real) ∧
          readout.electricFlavorSquaredBaryonAnomalyValue =
              (readout.colorsValue : Real) ∧
            readout.electricRLinearAnomalyValue =
                -(2 / ((readout.truncationValue : Real) + 1)) *
                  ((readout.colorsValue : Real) ^ 2 + 1) ∧
              readout.electricRCubedAnomalyValue =
                  (((2 / ((readout.truncationValue : Real) + 1) - 1) ^ 3 + 1) *
                      ((readout.colorsValue : Real) ^ 2 - 1)) -
                    (16 / ((readout.truncationValue : Real) + 1) ^ 3) *
                      (readout.colorsValue : Real) ^ 4 /
                        (readout.flavorsValue : Real) ^ 2 ∧
                readout.electricBaryonSquaredRAnomalyValue =
                    -(4 / ((readout.truncationValue : Real) + 1)) *
                      (readout.colorsValue : Real) ^ 2 ∧
                  readout.magneticFlavorCubedAnomalyValue =
                      readout.electricFlavorCubedAnomalyValue ∧
                    readout.magneticFlavorSquaredRAnomalyValue =
                        readout.electricFlavorSquaredRAnomalyValue ∧
                      readout.magneticFlavorSquaredBaryonAnomalyValue =
                          readout.electricFlavorSquaredBaryonAnomalyValue ∧
                        readout.magneticRLinearAnomalyValue =
                            readout.electricRLinearAnomalyValue ∧
                          readout.magneticRCubedAnomalyValue =
                              readout.electricRCubedAnomalyValue ∧
                            readout.magneticBaryonSquaredRAnomalyValue =
                                readout.electricBaryonSquaredRAnomalyValue ∧
                              readout.anomalyMatchingResidualValue = 0

def ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  readout.HasMagneticDictionaryAt ∧
    readout.oneFlavorMassValue ≠ 0 ∧
      readout.fTermTowerCountValue = readout.truncationValue ∧
        readout.firstMesonFTermValue = 0 ∧
          readout.lastMesonFTermValue = -readout.oneFlavorMassValue ∧
            readout.lastFlavorCondensateValue =
                readout.lastMesonFTermValue ∧
              readout.lastFlavorCondensateValue ≠ 0 ∧
                readout.higgsedColorDropValue = readout.truncationValue ∧
                  readout.reducedFlavorCountValue =
                      readout.flavorsValue - 1 ∧
                    readout.higgsedMagneticRankValue =
                        readout.magneticColorsValue -
                          readout.higgsedColorDropValue ∧
                      readout.higgsedMagneticRankValue =
                          readout.truncationValue *
                              readout.reducedFlavorCountValue -
                            readout.colorsValue ∧
                        readout.massFlowResidualValue = 0

def ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  readout.HasStableVacuumCriterionAt ∧
    readout.HasMagneticDictionaryAt ∧
      readout.polynomialRootCountValue = 2 ∧
        readout.electricPolynomialVacuumCountValue =
            readout.colorsValue + 1 ∧
          readout.rawMagneticPolynomialVacuumCountValue =
              2 * readout.flavorsValue - readout.colorsValue + 1 ∧
            readout.stableMagneticPolynomialVacuumCountValue =
                readout.electricPolynomialVacuumCountValue ∧
              readout.magneticVacuumIndexValue =
                  readout.flavorsValue - readout.electricVacuumIndexValue ∧
                readout.mesonCompositeValue = 0 ∧
                  readout.mesonCompositeValue -
                      readout.baryonCondensateProductValue =
                    readout.quantumScalePowerValue ∧
                    readout.baryonCondensateProductValue ≠ 0 ∧
                      readout.polynomialVacuumResidualValue = 0

def ReducedAdjointDualityReadout.HasExpectedMarginalityAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  readout.truncationValue * readout.selfDualFlavorsValue =
      2 * readout.selfDualColorsValue ∧
    0 < readout.rChargeTwoOperatorCountValue ∧
      readout.expectedMarginalityResidualValue = 0 ∧
        readout.expectedDualityActionResidualValue = 0

def ReducedAdjointDualityReadout.HasEstablishedFixedPointAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  0 < readout.establishedFixedPointCountValue ∧
    readout.establishedFixedPointResidualValue = 0

def ReducedAdjointDualityReadout.HasProvedDualityAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  readout.physicalEquivalenceResidualValue = 0 ∧
    readout.dualityProofResidualValue = 0

def ReducedAdjointDualityReadout.HasCompletedRoutesAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  readout.HasStableVacuumCriterionAt ∧
    readout.HasMagneticDictionaryAt ∧
      readout.HasAnomalyMatchingAt ∧
        readout.HasMassDeformationConsistencyAt ∧
          readout.HasPolynomialVacuumMatchingAt ∧
            readout.HasExpectedMarginalityAt

def ReducedAdjointDualityReadout.HasTheoryModelGroundingAt
    (readout : ReducedAdjointDualityReadout) : Prop :=
  0 < readout.electricTheoryUseCountValue ∧
    0 < readout.magneticTheoryUseCountValue ∧
      readout.electricWorldRepresentationResidualValue = 0 ∧
        readout.magneticWorldRepresentationResidualValue = 0

def completeReducedAdjointDualityReadout : ReducedAdjointDualityReadout where
  colorsValue := 3
  flavorsValue := 4
  truncationValue := 2
  magneticColorsValue := 5
  mesonTowerCountValue := 2
  adjointTraceTowerCountValue := 1
  electricBaryonFirstOccupationValue := 1
  electricBaryonSecondOccupationValue := 2
  magneticBaryonFirstOccupationValue := 2
  magneticBaryonSecondOccupationValue := 3
  magneticDictionaryResidualValue := 0
  electricFlavorCubedAnomalyValue := 3
  magneticFlavorCubedAnomalyValue := 3
  electricFlavorSquaredRAnomalyValue := -(3 / 2)
  magneticFlavorSquaredRAnomalyValue := -(3 / 2)
  electricFlavorSquaredBaryonAnomalyValue := 3
  magneticFlavorSquaredBaryonAnomalyValue := 3
  electricRLinearAnomalyValue := -(20 / 3)
  magneticRLinearAnomalyValue := -(20 / 3)
  electricRCubedAnomalyValue := 127 / 27
  magneticRCubedAnomalyValue := 127 / 27
  electricBaryonSquaredRAnomalyValue := -12
  magneticBaryonSquaredRAnomalyValue := -12
  anomalyMatchingResidualValue := 0
  firstPolynomialFactorColorsValue := 1
  secondPolynomialFactorColorsValue := 2
  stableVacuumResidualValue := 0
  oneFlavorMassValue := 1
  firstMesonFTermValue := 0
  lastMesonFTermValue := -1
  lastFlavorCondensateValue := -1
  fTermTowerCountValue := 2
  higgsedColorDropValue := 2
  reducedFlavorCountValue := 3
  higgsedMagneticRankValue := 3
  massFlowResidualValue := 0
  polynomialRootCountValue := 2
  electricPolynomialVacuumCountValue := 4
  rawMagneticPolynomialVacuumCountValue := 6
  stableMagneticPolynomialVacuumCountValue := 4
  electricVacuumIndexValue := 1
  magneticVacuumIndexValue := 3
  mesonCompositeValue := 0
  baryonCondensateProductValue := -1
  quantumScalePowerValue := 1
  polynomialVacuumResidualValue := 0
  selfDualColorsValue := 4
  selfDualFlavorsValue := 4
  rChargeTwoOperatorCountValue := 2
  expectedMarginalityResidualValue := 0
  expectedDualityActionResidualValue := 0
  establishedFixedPointCountValue := 0
  establishedFixedPointResidualValue := 1
  physicalEquivalenceResidualValue := 1
  dualityProofResidualValue := 1
  electricTheoryUseCountValue := 1
  magneticTheoryUseCountValue := 1
  electricWorldRepresentationResidualValue := 0
  magneticWorldRepresentationResidualValue := 1

def stableVacuumWithoutMagneticDictionary : ReducedAdjointDualityReadout :=
  { completeReducedAdjointDualityReadout with
    magneticColorsValue := 0
    mesonTowerCountValue := 0
    magneticDictionaryResidualValue := 1 }

theorem complete_reduced_adjoint_duality_readout_realizes_source_boundaries :
    ReducedAdjointDualityReadout.HasStableVacuumCriterionAt
        completeReducedAdjointDualityReadout ∧
      ReducedAdjointDualityReadout.HasMagneticDictionaryAt
          completeReducedAdjointDualityReadout ∧
        ReducedAdjointDualityReadout.HasAnomalyMatchingAt
            completeReducedAdjointDualityReadout ∧
          ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt
              completeReducedAdjointDualityReadout ∧
            ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt
                completeReducedAdjointDualityReadout ∧
              ReducedAdjointDualityReadout.HasExpectedMarginalityAt
                  completeReducedAdjointDualityReadout ∧
                ReducedAdjointDualityReadout.HasCompletedRoutesAt
                  completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasStableVacuumCriterionAt,
    ReducedAdjointDualityReadout.HasMagneticDictionaryAt,
    ReducedAdjointDualityReadout.HasAnomalyMatchingAt,
    ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt,
    ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt,
    ReducedAdjointDualityReadout.HasExpectedMarginalityAt,
    ReducedAdjointDualityReadout.HasCompletedRoutesAt,
    completeReducedAdjointDualityReadout]
  exact (by norm_num : (127 / 27 : Real) = 26 / 27 * 8 - 48 / 16)

theorem anomaly_matching_does_not_prove_duality :
    ReducedAdjointDualityReadout.HasAnomalyMatchingAt
        completeReducedAdjointDualityReadout ∧
      ¬ReducedAdjointDualityReadout.HasProvedDualityAt
        completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasAnomalyMatchingAt,
    ReducedAdjointDualityReadout.HasProvedDualityAt,
    completeReducedAdjointDualityReadout]
  exact (by norm_num : (127 / 27 : Real) = 26 / 27 * 8 - 48 / 16)

theorem mass_deformation_consistency_does_not_prove_duality :
    ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt
        completeReducedAdjointDualityReadout ∧
      ¬ReducedAdjointDualityReadout.HasProvedDualityAt
        completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt,
    ReducedAdjointDualityReadout.HasMagneticDictionaryAt,
    ReducedAdjointDualityReadout.HasProvedDualityAt,
    completeReducedAdjointDualityReadout]

theorem polynomial_vacuum_matching_does_not_prove_duality :
    ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt
        completeReducedAdjointDualityReadout ∧
      ¬ReducedAdjointDualityReadout.HasProvedDualityAt
        completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt,
    ReducedAdjointDualityReadout.HasStableVacuumCriterionAt,
    ReducedAdjointDualityReadout.HasMagneticDictionaryAt,
    ReducedAdjointDualityReadout.HasProvedDualityAt,
    completeReducedAdjointDualityReadout]

theorem expected_exact_marginality_is_not_an_established_fixed_point :
    ReducedAdjointDualityReadout.HasExpectedMarginalityAt
        completeReducedAdjointDualityReadout ∧
      ¬ReducedAdjointDualityReadout.HasEstablishedFixedPointAt
        completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasExpectedMarginalityAt,
    ReducedAdjointDualityReadout.HasEstablishedFixedPointAt,
    completeReducedAdjointDualityReadout]

theorem stable_vacuum_criterion_does_not_supply_magnetic_dictionary :
    ReducedAdjointDualityReadout.HasStableVacuumCriterionAt
        stableVacuumWithoutMagneticDictionary ∧
      ¬ReducedAdjointDualityReadout.HasMagneticDictionaryAt
        stableVacuumWithoutMagneticDictionary := by
  norm_num [ReducedAdjointDualityReadout.HasStableVacuumCriterionAt,
    ReducedAdjointDualityReadout.HasMagneticDictionaryAt,
    stableVacuumWithoutMagneticDictionary,
    completeReducedAdjointDualityReadout]

theorem completed_routes_do_not_supply_theory_model_grounding :
    ReducedAdjointDualityReadout.HasCompletedRoutesAt
        completeReducedAdjointDualityReadout ∧
      ¬ReducedAdjointDualityReadout.HasTheoryModelGroundingAt
        completeReducedAdjointDualityReadout := by
  norm_num [ReducedAdjointDualityReadout.HasCompletedRoutesAt,
    ReducedAdjointDualityReadout.HasStableVacuumCriterionAt,
    ReducedAdjointDualityReadout.HasMagneticDictionaryAt,
    ReducedAdjointDualityReadout.HasAnomalyMatchingAt,
    ReducedAdjointDualityReadout.HasMassDeformationConsistencyAt,
    ReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt,
    ReducedAdjointDualityReadout.HasExpectedMarginalityAt,
    ReducedAdjointDualityReadout.HasTheoryModelGroundingAt,
    completeReducedAdjointDualityReadout]
  exact (by norm_num : (127 / 27 : Real) = 26 / 27 * 8 - 48 / 16)

end

end Countermodels

end Framework

end PhysicsLogic.Papers.KutasovSchwimmer1995
