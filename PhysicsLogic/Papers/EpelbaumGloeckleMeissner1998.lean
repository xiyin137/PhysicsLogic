import PhysicsLogic.Framework.EffectiveInteractionDynamics
import PhysicsLogic.Paradigm.DimensionalAnalysis
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Epelbaum, Gloeckle, and Meissner's 1998 Nuclear-Force Formalism

This file parses the logical content of the original arXiv v1 paper. It
separates the low-energy chiral expansion, Bloch-Horowitz reduction, Okubo
unitary decoupling, recursive pion-sector construction, two-nucleon
calculation, leading three-nucleon cancellation, and stated open program.

Operator algebra, loop integration, diagram evaluation, renormalization, and
numerical solution of the Lippmann-Schwinger equation remain named,
proposition-valued calculation hypotheses with exact paper-level outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998

open PhysicsLogic.Paradigm
open PhysicsLogic.Paradigm.DimensionalAnalysis
open PhysicsLogic.Framework

universe
  uSector uProjector uOperator uEnergy uPotential uTerm uOrder uRegime

/--
The paper-local theory role is the unitary, projected chiral description of
few-nucleon dynamics.
-/
inductive EpelbaumChiralTheory where
  | unitaryProjectedFewNucleon

/--
The represented world role is low-energy few-nucleon dynamics. It does not
assert that the paper completed regularization or numerical predictions.
-/
inductive FewNucleonDynamicsWorld where
  | lowEnergyFewNucleon

/--
The source-specific full low-energy few-nucleon dynamics generated after the
finite-order potential has been constructed. It is not the potential itself.
-/
inductive FullDynamics where
  | lowEnergyFewNucleon

/-- Typed identity of Part I's unitary projected interaction route. -/
inductive EGM1998EffectiveInteractionDerivation where
  | unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization
deriving DecidableEq, Repr

/-- The dimensionless source form is the regulated low-energy expansion. -/
inductive ChiralDimensionalForm where
  | regulatedLowEnergyExpansion
deriving DecidableEq, Repr

/-- Section 3 keeps the soft, chiral-breaking, and loop-renormalization scales. -/
inductive ChiralDimensionalInput where
  | softExternalMomentum
  | chiralBreakingScale
  | loopRenormalizationScale
deriving DecidableEq, Repr

/-- Positive chiral dimensions and an actual strict correction both constrain counting. -/
inductive ChiralDimensionalConstraint where
  | positiveVertexDimension
  | selectedDerivativeCorrectionOrder
deriving DecidableEq, Repr

def selectedChiralDimensionalInputs (_input : ChiralDimensionalInput) : Prop :=
  True

def selectedChiralDimensionalConstraints
    (_constraint : ChiralDimensionalConstraint) : Prop :=
  True

/-- Equation (2.1): the nucleon and pion projectors are complementary. -/
structure NuclearProjectionSectorReadout where
  etaOnNucleonSector : Nat
  etaOnPionSector : Nat
  lambdaOnNucleonSector : Nat
  lambdaOnPionSector : Nat

namespace NuclearProjectionSectorReadout

def HasPrintedSourceProjectors
    (readout : NuclearProjectionSectorReadout) : Prop :=
  readout.etaOnNucleonSector = 1 ∧
    readout.etaOnPionSector = 0 ∧
      readout.lambdaOnNucleonSector = 0 ∧
        readout.lambdaOnPionSector = 1 ∧
          readout.etaOnNucleonSector * readout.etaOnNucleonSector =
              readout.etaOnNucleonSector ∧
            readout.lambdaOnPionSector * readout.lambdaOnPionSector =
                readout.lambdaOnPionSector ∧
              readout.etaOnNucleonSector * readout.lambdaOnNucleonSector = 0 ∧
                readout.etaOnPionSector * readout.lambdaOnPionSector = 0 ∧
                  readout.etaOnNucleonSector +
                      readout.lambdaOnNucleonSector = 1 ∧
                    readout.etaOnPionSector + readout.lambdaOnPionSector = 1

def sourceOrthogonalProjectionSectors : NuclearProjectionSectorReadout where
  etaOnNucleonSector := 1
  etaOnPionSector := 0
  lambdaOnNucleonSector := 0
  lambdaOnPionSector := 1

def overlappingProjectionSectors : NuclearProjectionSectorReadout :=
  { sourceOrthogonalProjectionSectors with lambdaOnNucleonSector := 1 }

theorem source_projectors_realize_idempotent_orthogonal_complementary_sectors :
    sourceOrthogonalProjectionSectors.HasPrintedSourceProjectors := by
  norm_num [HasPrintedSourceProjectors, sourceOrthogonalProjectionSectors]

theorem two_named_sectors_do_not_supply_orthogonal_projectors :
    overlappingProjectionSectors.etaOnNucleonSector = 1 ∧
      overlappingProjectionSectors.lambdaOnPionSector = 1 ∧
        ¬overlappingProjectionSectors.HasPrintedSourceProjectors := by
  norm_num [HasPrintedSourceProjectors, overlappingProjectionSectors,
    sourceOrthogonalProjectionSectors]

end NuclearProjectionSectorReadout

/-- Equations (3.5)-(3.7), with doubled indices to retain half-integer terms. -/
structure ChiralVertexPowerCountingReadout where
  derivativeCount : Nat
  nucleonFieldCount : Nat
  pionFieldCount : Nat
  vertexMultiplicity : Nat
  energyDenominatorCount : Nat
  selectedNucleonCount : Nat
  externalPionCount : Nat
  doubledVertexDimension : Int
  doubledProjectedOperatorIndex : Int

namespace ChiralVertexPowerCountingReadout

def HasPrintedVertexDimension
    (readout : ChiralVertexPowerCountingReadout) : Prop :=
  readout.doubledVertexDimension =
    2 * (readout.derivativeCount : Int) +
      3 * (readout.nucleonFieldCount : Int) +
        2 * (readout.pionFieldCount : Int) - 8

def HasPrintedProjectedIndex
    (readout : ChiralVertexPowerCountingReadout) : Prop :=
  readout.doubledProjectedOperatorIndex =
    6 - 6 * (readout.selectedNucleonCount : Int) -
      2 * (readout.externalPionCount : Int) +
        (readout.vertexMultiplicity : Int) * readout.doubledVertexDimension

def HasEqualVerticesAndDenominators
    (readout : ChiralVertexPowerCountingReadout) : Prop :=
  readout.energyDenominatorCount = readout.vertexMultiplicity

def HasSourceLeadingPionNucleonVertex
    (readout : ChiralVertexPowerCountingReadout) : Prop :=
  readout.derivativeCount = 1 ∧
    readout.nucleonFieldCount = 2 ∧
      readout.pionFieldCount = 1 ∧
        0 < readout.vertexMultiplicity ∧
          readout.HasPrintedVertexDimension ∧
            readout.HasPrintedProjectedIndex ∧
              0 < readout.doubledVertexDimension ∧
                readout.HasEqualVerticesAndDenominators

def sourceLeadingPionNucleonVertex : ChiralVertexPowerCountingReadout where
  derivativeCount := 1
  nucleonFieldCount := 2
  pionFieldCount := 1
  vertexMultiplicity := 1
  energyDenominatorCount := 1
  selectedNucleonCount := 1
  externalPionCount := 1
  doubledVertexDimension := 2
  doubledProjectedOperatorIndex := 0

def sourceLowestPurePionVertex : ChiralVertexPowerCountingReadout :=
  { sourceLeadingPionNucleonVertex with
    derivativeCount := 2
    nucleonFieldCount := 0
    pionFieldCount := 4
    externalPionCount := 0
    doubledVertexDimension := 4
    doubledProjectedOperatorIndex := 4 }

def missingDerivativePionNucleonVertex : ChiralVertexPowerCountingReadout :=
  { sourceLeadingPionNucleonVertex with
    derivativeCount := 0
    doubledVertexDimension := 0
    doubledProjectedOperatorIndex := -2 }

def incorrectlyIndexedPionNucleonVertex : ChiralVertexPowerCountingReadout :=
  { sourceLeadingPionNucleonVertex with doubledProjectedOperatorIndex := 2 }

def missingPionEnergyDenominator : ChiralVertexPowerCountingReadout :=
  { sourceLeadingPionNucleonVertex with energyDenominatorCount := 0 }

theorem source_leading_pion_nucleon_vertex_has_kappa_one :
    sourceLeadingPionNucleonVertex.HasSourceLeadingPionNucleonVertex ∧
      sourceLeadingPionNucleonVertex.doubledVertexDimension = 2 ∧
        sourceLeadingPionNucleonVertex.doubledProjectedOperatorIndex = 0 := by
  norm_num [HasSourceLeadingPionNucleonVertex, HasPrintedVertexDimension,
    HasPrintedProjectedIndex, HasEqualVerticesAndDenominators,
    sourceLeadingPionNucleonVertex]

theorem lowest_pure_pion_vertex_has_kappa_two :
    sourceLowestPurePionVertex.HasPrintedVertexDimension ∧
      sourceLowestPurePionVertex.derivativeCount = 2 ∧
        sourceLowestPurePionVertex.pionFieldCount = 4 ∧
          sourceLowestPurePionVertex.doubledVertexDimension = 4 := by
  norm_num [HasPrintedVertexDimension, sourceLowestPurePionVertex,
    sourceLeadingPionNucleonVertex]

theorem printed_vertex_dimension_does_not_supply_positive_chiral_counting :
    missingDerivativePionNucleonVertex.HasPrintedVertexDimension ∧
      missingDerivativePionNucleonVertex.HasPrintedProjectedIndex ∧
        ¬(0 < missingDerivativePionNucleonVertex.doubledVertexDimension) := by
  norm_num [HasPrintedVertexDimension, HasPrintedProjectedIndex,
    missingDerivativePionNucleonVertex, sourceLeadingPionNucleonVertex]

theorem positive_vertex_dimension_does_not_supply_projected_operator_index :
    0 < incorrectlyIndexedPionNucleonVertex.doubledVertexDimension ∧
      incorrectlyIndexedPionNucleonVertex.HasEqualVerticesAndDenominators ∧
        ¬incorrectlyIndexedPionNucleonVertex.HasPrintedProjectedIndex := by
  norm_num [HasPrintedProjectedIndex, HasEqualVerticesAndDenominators,
    incorrectlyIndexedPionNucleonVertex, sourceLeadingPionNucleonVertex]

theorem positive_vertex_dimension_does_not_supply_equal_energy_denominators :
    missingPionEnergyDenominator.HasPrintedVertexDimension ∧
      0 < missingPionEnergyDenominator.doubledVertexDimension ∧
        ¬missingPionEnergyDenominator.HasEqualVerticesAndDenominators := by
  norm_num [HasPrintedVertexDimension, HasEqualVerticesAndDenominators,
    missingPionEnergyDenominator, sourceLeadingPionNucleonVertex]

end ChiralVertexPowerCountingReadout

/-- Equation (4.61): spin/isospin pion exchange and two independent contacts. -/
structure LeadingPionExchangePotentialReadout where
  axialCoupling : Real
  pionDecayConstant : Real
  pionMass : Real
  momentumTransferSquared : Real
  isospinDotProduct : Real
  firstSpinMomentumDotProduct : Real
  secondSpinMomentumDotProduct : Real
  spinDotProduct : Real
  scalarContactCoefficient : Real
  tensorContactCoefficient : Real
  onePionExchangeContribution : Real
  totalLeadingPotential : Real

namespace LeadingPionExchangePotentialReadout

def HasPositivePionExchangeDomain
    (readout : LeadingPionExchangePotentialReadout) : Prop :=
  0 < readout.axialCoupling ∧
    0 < readout.pionDecayConstant ∧
      0 < readout.pionMass ∧
        0 ≤ readout.momentumTransferSquared

def HasPrintedOnePionExchangeFormula
    (readout : LeadingPionExchangePotentialReadout) : Prop :=
  readout.onePionExchangeContribution =
    -((2 * readout.axialCoupling / readout.pionDecayConstant) ^ 2) *
      readout.isospinDotProduct *
      readout.firstSpinMomentumDotProduct *
      readout.secondSpinMomentumDotProduct /
      (readout.momentumTransferSquared + readout.pionMass ^ 2)

def HasPrintedLeadingTwoNucleonPotential
    (readout : LeadingPionExchangePotentialReadout) : Prop :=
  readout.HasPositivePionExchangeDomain ∧
    readout.HasPrintedOnePionExchangeFormula ∧
      readout.totalLeadingPotential =
        readout.onePionExchangeContribution +
          readout.scalarContactCoefficient +
            readout.tensorContactCoefficient * readout.spinDotProduct

noncomputable def sourceLeadingSpinIsospinPotential :
    LeadingPionExchangePotentialReadout where
  axialCoupling := 1
  pionDecayConstant := 2
  pionMass := 1
  momentumTransferSquared := 1
  isospinDotProduct := 1
  firstSpinMomentumDotProduct := 2
  secondSpinMomentumDotProduct := 1
  spinDotProduct := 1
  scalarContactCoefficient := 2
  tensorContactCoefficient := 3
  onePionExchangeContribution := -1
  totalLeadingPotential := 4

noncomputable def wronglyNormalizedIsospinPotential :
    LeadingPionExchangePotentialReadout :=
  { sourceLeadingSpinIsospinPotential with isospinDotProduct := 2 }

noncomputable def missingIndependentTensorContact :
    LeadingPionExchangePotentialReadout :=
  { sourceLeadingSpinIsospinPotential with totalLeadingPotential := 1 }

noncomputable def wrongPionPropagatorMass :
    LeadingPionExchangePotentialReadout :=
  { sourceLeadingSpinIsospinPotential with pionMass := 2 }

noncomputable def wronglyNormalizedAxialCoupling :
    LeadingPionExchangePotentialReadout :=
  { sourceLeadingSpinIsospinPotential with axialCoupling := 2 }

theorem source_leading_potential_retains_spin_isospin_pion_and_two_contacts :
    sourceLeadingSpinIsospinPotential.HasPrintedLeadingTwoNucleonPotential ∧
      sourceLeadingSpinIsospinPotential.onePionExchangeContribution = -1 ∧
        sourceLeadingSpinIsospinPotential.totalLeadingPotential = 4 := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · norm_num [HasPositivePionExchangeDomain, sourceLeadingSpinIsospinPotential]
  · norm_num [HasPrintedOnePionExchangeFormula, sourceLeadingSpinIsospinPotential]
  · change (4 : Real) = (-1 : Real) + 2 + 3 * 1
    norm_num

theorem named_exchange_and_contacts_do_not_fix_isospin_normalization :
    wronglyNormalizedIsospinPotential.HasPositivePionExchangeDomain ∧
      wronglyNormalizedIsospinPotential.isospinDotProduct ≠ 0 ∧
        ¬wronglyNormalizedIsospinPotential.HasPrintedOnePionExchangeFormula := by
  norm_num [HasPositivePionExchangeDomain, HasPrintedOnePionExchangeFormula,
    wronglyNormalizedIsospinPotential, sourceLeadingSpinIsospinPotential]

theorem scalar_contact_does_not_supply_independent_tensor_contact :
    missingIndependentTensorContact.HasPrintedOnePionExchangeFormula ∧
      missingIndependentTensorContact.totalLeadingPotential =
          missingIndependentTensorContact.onePionExchangeContribution +
            missingIndependentTensorContact.scalarContactCoefficient ∧
        ¬missingIndependentTensorContact.HasPrintedLeadingTwoNucleonPotential := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [HasPrintedOnePionExchangeFormula, missingIndependentTensorContact,
      sourceLeadingSpinIsospinPotential]
  · change (1 : Real) = (-1 : Real) + 2
    norm_num
  · intro sourcePotential
    have contactEquation := sourcePotential.2.2
    change (1 : Real) = (-1 : Real) + 2 + 3 * 1 at contactEquation
    norm_num at contactEquation

theorem positive_pion_mass_does_not_supply_source_propagator :
    wrongPionPropagatorMass.HasPositivePionExchangeDomain ∧
      ¬wrongPionPropagatorMass.HasPrintedOnePionExchangeFormula := by
  norm_num [HasPositivePionExchangeDomain, HasPrintedOnePionExchangeFormula,
    wrongPionPropagatorMass, sourceLeadingSpinIsospinPotential]

theorem nonzero_axial_coupling_does_not_supply_source_exchange_normalization :
    wronglyNormalizedAxialCoupling.HasPositivePionExchangeDomain ∧
      ¬wronglyNormalizedAxialCoupling.HasPrintedOnePionExchangeFormula := by
  constructor
  · norm_num [HasPositivePionExchangeDomain, wronglyNormalizedAxialCoupling,
      sourceLeadingSpinIsospinPotential]
  · intro exchangeFormula
    change (-1 : Real) =
      -((2 * (2 : Real) / 2) ^ 2) * 1 * 2 * 1 /
        (1 + 1 ^ 2) at exchangeFormula
    norm_num at exchangeFormula

end LeadingPionExchangePotentialReadout

/-- Projection reorthonormalization and true nucleonic iteration are distinct. -/
structure ProjectionDiagramReadout where
  pionIntermediateEnergy : Real
  projectionReorthonormalizationContribution : Real
  projectionNucleonOnlyDenominatorCount : Nat
  trueIterationContribution : Real
  trueIterationNucleonOnlyDenominatorCount : Nat

namespace ProjectionDiagramReadout

def HasProjectionReorthonormalizationGraph
    (readout : ProjectionDiagramReadout) : Prop :=
  0 < readout.pionIntermediateEnergy ∧
    readout.projectionReorthonormalizationContribution ≠ 0 ∧
      readout.projectionNucleonOnlyDenominatorCount = 0

def HasTrueLippmannSchwingerIteration
    (readout : ProjectionDiagramReadout) : Prop :=
  readout.trueIterationContribution ≠ 0 ∧
    0 < readout.trueIterationNucleonOnlyDenominatorCount

def HasSourceGraphClassification
    (readout : ProjectionDiagramReadout) : Prop :=
  readout.HasProjectionReorthonormalizationGraph ∧
    readout.HasTrueLippmannSchwingerIteration

noncomputable def sourceProjectionAndIterationGraphs :
    ProjectionDiagramReadout where
  pionIntermediateEnergy := 1
  projectionReorthonormalizationContribution := 2
  projectionNucleonOnlyDenominatorCount := 0
  trueIterationContribution := 3
  trueIterationNucleonOnlyDenominatorCount := 1

noncomputable def projectionWithoutFullDynamicsIteration :
    ProjectionDiagramReadout :=
  { sourceProjectionAndIterationGraphs with
    trueIterationContribution := 0
    trueIterationNucleonOnlyDenominatorCount := 0 }

theorem source_projection_graphs_have_no_nucleon_only_iteration_denominator :
    sourceProjectionAndIterationGraphs.HasSourceGraphClassification ∧
      sourceProjectionAndIterationGraphs.projectionNucleonOnlyDenominatorCount = 0 ∧
        sourceProjectionAndIterationGraphs.trueIterationNucleonOnlyDenominatorCount =
          1 := by
  norm_num [HasSourceGraphClassification,
    HasProjectionReorthonormalizationGraph,
    HasTrueLippmannSchwingerIteration, sourceProjectionAndIterationGraphs]

theorem projection_reducible_label_does_not_mean_lippmann_schwinger_iteration :
    sourceProjectionAndIterationGraphs.HasProjectionReorthonormalizationGraph ∧
      ¬(0 <
        sourceProjectionAndIterationGraphs.projectionNucleonOnlyDenominatorCount) := by
  norm_num [HasProjectionReorthonormalizationGraph,
    sourceProjectionAndIterationGraphs]

theorem projection_reorthonormalization_does_not_supply_full_dynamics_iteration :
    projectionWithoutFullDynamicsIteration.HasProjectionReorthonormalizationGraph ∧
      ¬projectionWithoutFullDynamicsIteration.HasTrueLippmannSchwingerIteration := by
  norm_num [HasProjectionReorthonormalizationGraph,
    HasTrueLippmannSchwingerIteration,
    projectionWithoutFullDynamicsIteration,
    sourceProjectionAndIterationGraphs]

end ProjectionDiagramReadout

/-- Equations (4.81)-(4.83) retain both nonzero, opposite three-body terms. -/
structure ThreeNucleonCancellationReadout where
  firstPionEnergy : Real
  secondPionEnergy : Real
  commonSpinIsospinMomentumFactor : Real
  irreducibleProjectionContribution : Real
  reducibleProjectionContribution : Real
  totalProjectionThreeBodyContribution : Real
  oldFashionedThreeBodyContribution : Real
  iteratedTwoBodyRecoilContribution : Real
  higherOrderThreeBodyContribution : Real

namespace ThreeNucleonCancellationReadout

def HasPositivePionEnergyDomain
    (readout : ThreeNucleonCancellationReadout) : Prop :=
  0 < readout.firstPionEnergy ∧
    0 < readout.secondPionEnergy

noncomputable def SourceCommonDenominatorFactor
    (readout : ThreeNucleonCancellationReadout) : Real :=
  (readout.firstPionEnergy + readout.secondPionEnergy) /
    (readout.firstPionEnergy ^ 2 * readout.secondPionEnergy ^ 2) *
      readout.commonSpinIsospinMomentumFactor

def HasPrintedProjectionThreeBodyCancellation
    (readout : ThreeNucleonCancellationReadout) : Prop :=
  readout.HasPositivePionEnergyDomain ∧
    readout.commonSpinIsospinMomentumFactor ≠ 0 ∧
      readout.irreducibleProjectionContribution =
          -readout.SourceCommonDenominatorFactor ∧
        readout.reducibleProjectionContribution =
            readout.SourceCommonDenominatorFactor ∧
          readout.totalProjectionThreeBodyContribution =
            readout.irreducibleProjectionContribution +
              readout.reducibleProjectionContribution

def HasOldFashionedIteratedRecoilCancellation
    (readout : ThreeNucleonCancellationReadout) : Prop :=
  readout.oldFashionedThreeBodyContribution ≠ 0 ∧
    readout.oldFashionedThreeBodyContribution +
      readout.iteratedTwoBodyRecoilContribution = 0

def HasSourceDistinctThreeBodyMechanisms
    (readout : ThreeNucleonCancellationReadout) : Prop :=
  readout.HasPrintedProjectionThreeBodyCancellation ∧
    readout.totalProjectionThreeBodyContribution = 0 ∧
      readout.HasOldFashionedIteratedRecoilCancellation

noncomputable def sourceOppositeThreeNucleonContributions :
    ThreeNucleonCancellationReadout where
  firstPionEnergy := 1
  secondPionEnergy := 2
  commonSpinIsospinMomentumFactor := 4
  irreducibleProjectionContribution := -3
  reducibleProjectionContribution := 3
  totalProjectionThreeBodyContribution := 0
  oldFashionedThreeBodyContribution := 3
  iteratedTwoBodyRecoilContribution := -3
  higherOrderThreeBodyContribution := 1

noncomputable def zeroTotalWithoutDiagramCancellation :
    ThreeNucleonCancellationReadout :=
  { sourceOppositeThreeNucleonContributions with
    irreducibleProjectionContribution := 0
    reducibleProjectionContribution := 0 }

noncomputable def incorrectlyNormalizedThreeBodyDenominator :
    ThreeNucleonCancellationReadout :=
  { sourceOppositeThreeNucleonContributions with firstPionEnergy := 2 }

noncomputable def projectionWithoutOldFashionedRecoilIteration :
    ThreeNucleonCancellationReadout :=
  { sourceOppositeThreeNucleonContributions with
    oldFashionedThreeBodyContribution := 0
    iteratedTwoBodyRecoilContribution := 0 }

noncomputable def oldFashionedIterationWithoutProjectionCancellation :
    ThreeNucleonCancellationReadout :=
  { sourceOppositeThreeNucleonContributions with
    irreducibleProjectionContribution := 0 }

theorem source_three_body_terms_cancel_with_opposite_nonzero_denominators :
    sourceOppositeThreeNucleonContributions.HasSourceDistinctThreeBodyMechanisms ∧
      sourceOppositeThreeNucleonContributions.irreducibleProjectionContribution =
          -3 ∧
        sourceOppositeThreeNucleonContributions.reducibleProjectionContribution =
          3 := by
  norm_num [HasSourceDistinctThreeBodyMechanisms,
    HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    HasOldFashionedIteratedRecoilCancellation,
    sourceOppositeThreeNucleonContributions]

theorem zero_leading_total_does_not_supply_nonzero_diagram_cancellation :
    zeroTotalWithoutDiagramCancellation.totalProjectionThreeBodyContribution = 0 ∧
      ¬HasPrintedProjectionThreeBodyCancellation
        zeroTotalWithoutDiagramCancellation := by
  norm_num [HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    zeroTotalWithoutDiagramCancellation,
    sourceOppositeThreeNucleonContributions]

theorem positive_pion_energies_do_not_supply_printed_three_body_denominators :
    incorrectlyNormalizedThreeBodyDenominator.HasPositivePionEnergyDomain ∧
      ¬HasPrintedProjectionThreeBodyCancellation
        incorrectlyNormalizedThreeBodyDenominator := by
  norm_num [HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    incorrectlyNormalizedThreeBodyDenominator,
    sourceOppositeThreeNucleonContributions]

theorem projection_cancellation_does_not_supply_old_fashioned_recoil_iteration :
    HasPrintedProjectionThreeBodyCancellation
        projectionWithoutOldFashionedRecoilIteration ∧
      ¬HasOldFashionedIteratedRecoilCancellation
        projectionWithoutOldFashionedRecoilIteration := by
  norm_num [HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    HasOldFashionedIteratedRecoilCancellation,
    projectionWithoutOldFashionedRecoilIteration,
    sourceOppositeThreeNucleonContributions]

theorem old_fashioned_recoil_iteration_does_not_supply_internal_projection_cancellation :
    HasOldFashionedIteratedRecoilCancellation
        oldFashionedIterationWithoutProjectionCancellation ∧
      ¬HasPrintedProjectionThreeBodyCancellation
        oldFashionedIterationWithoutProjectionCancellation := by
  norm_num [HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    HasOldFashionedIteratedRecoilCancellation,
    oldFashionedIterationWithoutProjectionCancellation,
    sourceOppositeThreeNucleonContributions]

theorem leading_nu_one_cancellation_does_not_eliminate_higher_order_force :
    HasPrintedProjectionThreeBodyCancellation
        sourceOppositeThreeNucleonContributions ∧
      sourceOppositeThreeNucleonContributions.totalProjectionThreeBodyContribution =
          0 ∧
        ¬(sourceOppositeThreeNucleonContributions.higherOrderThreeBodyContribution =
          0) := by
  norm_num [HasPrintedProjectionThreeBodyCancellation,
    HasPositivePionEnergyDomain, SourceCommonDenominatorFactor,
    sourceOppositeThreeNucleonContributions]

end ThreeNucleonCancellationReadout

/--
Paper-local semantics for chiral pion-nucleon Hamiltonians and their
projection to a fixed-nucleon, zero-pion subspace.
-/
structure ChiralNuclearFramework
    (Sector : Type uSector)
    (Projector : Type uProjector)
    (Operator : Type uOperator)
    (Energy : Type uEnergy)
    (Potential : Type uPotential)
    (Term : Type uTerm)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  nucleonOnlySector : Sector
  pionContainingSector : Sector
  pionNumberSector : Nat → Sector
  etaProjector : Projector
  lambdaProjector : Projector
  pionNumberProjector : Nat → Projector
  projectorActionValueAt : Projector → Sector → Nat
  projectionSectorReadout : NuclearProjectionSectorReadout
  chiralVertexReadout : ChiralVertexPowerCountingReadout
  leadingPionExchangeReadout : LeadingPionExchangePotentialReadout
  projectionDiagramReadout : ProjectionDiagramReadout
  threeNucleonCancellationReadout : ThreeNucleonCancellationReadout

  fullHamiltonian : Operator
  freeHamiltonian : Operator
  interactionHamiltonian : Operator
  decouplingOperator : Operator
  okuboTransformation : Operator
  effectiveHamiltonian : Operator
  effectiveHamiltonianFormula : Operator
  operatorOfProjector : Projector → Operator
  operatorAdd : Operator → Operator → Operator
  operatorCompose : Operator → Operator → Operator
  operatorSubtract : Operator → Operator → Operator
  operatorCommutator : Operator → Operator → Operator
  operatorDagger : Operator → Operator
  operatorIdentity : Operator
  operatorZero : Operator
  operatorInverseSquareRoot : Operator → Operator
  energyMinusOperatorInverseAt : Energy → Operator → Operator
  potentialOfOperator : Operator → Potential
  potentialRealValueAt : Potential → Real
  termRealValueAt : Term → Real
  interactionHamiltonianAtVertexIndex : Nat → Operator
  pionEnergyInverseAt : Nat → Operator

  lowEnergyRegime : Regime
  softMomentumScale : Energy
  chiralSymmetryBreakingScale : Energy
  loopRenormalizationScale : Energy
  energyScaleValue : Energy → Real
  softExpansionRatioValue : Real
  loopRenormalizationRatioValue : Real
  leadingOrder : Order
  parityForbiddenOrder : Order
  secondOrder : Order
  powerCounting : EffectiveTheory.PowerCountingContext Term Order Regime
  selectedFullDynamics : FullDynamics

  onePionExchange : Term
  leadingFourNucleonContact : Term
  derivativeContacts : Term
  twoPionExchange : Term
  selfEnergyAndVertexCorrections : Term
  energyDependentRecoil : Term
  reducibleReorthonormalizationGraphs : Term

  blochHorowitzPotentialAt : Energy → Potential
  oldFashionedPotentialAt : Energy → Potential
  effectivePotentialAt : Nat → Order → Potential
  leadingPotentialFormulaAt : Nat → Potential
  secondOrderPotentialFormulaAt : Nat → Potential
  zeroPotential : Potential
  addPotential : Potential → Potential → Potential
  irreducibleLinearThreeBodyContribution : Potential
  reducibleLinearThreeBodyContribution : Potential
  irreducibleContactThreeBodyContribution : Potential
  reducibleContactThreeBodyContribution : Potential

  projectsOnto : Projector → Sector → Prop
  projectorsOrthogonal : Projector → Projector → Prop
  projectorsComplementary : Projector → Projector → Prop
  sectorContainsOnlyNucleons : Sector → Prop
  sectorContainsNucleonsAndAtLeastOnePion : Sector → Prop
  sectorHasExactlyPions : Sector → Nat → Prop
  pionSectorDecompositionCompleteFor : Sector → Prop

  mostGeneralChiralPionNucleonHamiltonian : Operator → Prop
  externalMomentaAreLow : Regime → Prop
  externalMomentaSetSoftScaleAt : Energy → Regime → Prop
  chiralSymmetryBreakingScaleSelectedAt : Energy → Regime → Prop
  loopRenormalizationScaleChosenAtSoftOrderAt :
    Energy → Energy → Regime → Prop
  heavyDegreesOfFreedomIntegratedOut : Regime → Prop
  pionsAreDerivativeCoupledGoldstoneModes : Operator → Prop
  chiralVerticesHavePositiveCountingDimension : Operator → Prop
  lowEnergyConstantNotFixedByDimensionalCountingAt : Term → Regime → Prop
  lowEnergyConstantPhysicallyDeterminedAt : Term → Regime → Prop
  finiteContributionsAt : Regime → Order → Prop
  potentialConstructedPerturbativelyThrough : Regime → Order → Prop
  fullFewNucleonDynamicsPerturbativeAt :
    FullDynamics → Regime → Prop
  potentialIterationRequiredForAt :
    Potential → FullDynamics → Regime → Prop
  fullFewNucleonDynamicsGeneratedByIterationOf :
    Potential → FullDynamics → Regime → Prop

  reducedSchrodingerEquationHoldsAt : Potential → Energy → Prop
  potentialHermitian : Potential → Prop
  waveFunctionsOrthonormalForPotential : Potential → Prop
  operatorUnitary : Operator → Prop
  decouplesSectors : Operator → Sector → Sector → Prop
  operatorHermitian : Operator → Prop
  operatorEnergyIndependent : Operator → Prop
  waveFunctionsOrthonormalForHamiltonian : Operator → Prop

  projectedDecouplingEquationSolvedAt : Nat → Order → Prop
  projectedOperatorUsesOnlyEarlierDataAt : Nat → Order → Prop
  projectedOperatorHasEqualVerticesAndDenominatorsAt :
    Nat → Order → Prop
  finitelyManyProjectedOperatorsRequiredAt : Order → Prop

  potentialContains : Potential → Term → Prop
  intermediateOrderContributionAbsentFor : Nat → Prop
  secondOrderPotentialCompleteFor : Nat → Prop
  leadingPotentialAgreesWithOldFashionedFor : Nat → Prop
  energyDependentRecoilAbsentFromProjectionPotentialFor : Nat → Prop
  energyDependentRecoilVanishesOnShellFor : Nat → Prop
  energyDependentRecoilReappearsUnderIterationFor : Nat → Prop
  unphysicalSinglePionCutInIrreduciblePartFor : Nat → Prop
  unphysicalSinglePionCutAbsentFromCompletePotentialFor : Nat → Prop
  loopCorrectionsAbsorbableByRenormalizationFor : Nat → Prop

  nonlinearThreeBodyTermsCancelAt : Order → Prop
  leadingThreeBodyPotentialVanishesAt : Order → Prop
  unitaryMethodCancellationOccursWithinThreeBodyPotentialAt : Order → Prop
  oldFashionedCancellationUsesIteratedEnergyDependentTwoBodyPotentialAt :
    Order → Prop

  potentialAndLippmannSchwingerRegularizedConsistentlyAt : Regime → Prop
  deltaResonanceIncludedAt : Regime → Prop
  numericalFewNucleonResultsObtainedAt : Regime → Prop
  firstStepInLargerProgramAt : Regime → Prop
  authorExpectsConsistentExchangeCurrentExtensionAt : Regime → Prop

namespace ChiralNuclearFramework

variable
  {Sector : Type uSector}
  {Projector : Type uProjector}
  {Operator : Type uOperator}
  {Energy : Type uEnergy}
  {Potential : Type uPotential}
  {Term : Type uTerm}
  {Order : Type uOrder}
  {Regime : Type uRegime}

/-- The selected projectors retain their actual action on both source sectors. -/
def SelectedProjectionAlgebraAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.projectionSectorReadout.HasPrintedSourceProjectors ∧
    framework.projectionSectorReadout.etaOnNucleonSector =
        framework.projectorActionValueAt
          framework.etaProjector framework.nucleonOnlySector ∧
      framework.projectionSectorReadout.etaOnPionSector =
          framework.projectorActionValueAt
            framework.etaProjector framework.pionContainingSector ∧
        framework.projectionSectorReadout.lambdaOnNucleonSector =
            framework.projectorActionValueAt
              framework.lambdaProjector framework.nucleonOnlySector ∧
          framework.projectionSectorReadout.lambdaOnPionSector =
            framework.projectorActionValueAt
              framework.lambdaProjector framework.pionContainingSector

/-- The source's selected derivative pion-nucleon vertex has its printed index. -/
def SelectedPrintedChiralCountingAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.chiralVertexReadout.HasSourceLeadingPionNucleonVertex

/-- The leading selected potential carries the explicit spin/isospin formula. -/
def SelectedLeadingSpinIsospinPotentialAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.leadingPionExchangeReadout.HasPrintedLeadingTwoNucleonPotential ∧
    framework.leadingPionExchangeReadout.totalLeadingPotential =
      framework.potentialRealValueAt
        (framework.effectivePotentialAt 2 framework.leadingOrder)

/-- Projection reorthonormalization is not nucleon-only dynamical iteration. -/
def SelectedProjectionDiagramClassificationAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.projectionDiagramReadout.HasSourceGraphClassification ∧
    framework.projectionDiagramReadout.projectionReorthonormalizationContribution =
      framework.termRealValueAt framework.reducibleReorthonormalizationGraphs

/-- The actual selected three-body terms retain their opposite source denominators. -/
def SelectedPrintedThreeNucleonCancellationAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.threeNucleonCancellationReadout.HasSourceDistinctThreeBodyMechanisms ∧
    framework.threeNucleonCancellationReadout.irreducibleProjectionContribution =
        framework.potentialRealValueAt
          framework.irreducibleLinearThreeBodyContribution ∧
      framework.threeNucleonCancellationReadout.reducibleProjectionContribution =
          framework.potentialRealValueAt
            framework.reducibleLinearThreeBodyContribution ∧
        framework.threeNucleonCancellationReadout.totalProjectionThreeBodyContribution =
          framework.potentialRealValueAt
            (framework.effectivePotentialAt 3 framework.secondOrder)

def ProjectionSetup
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.projectsOnto
      framework.etaProjector framework.nucleonOnlySector ∧
    framework.projectsOnto
      framework.lambdaProjector framework.pionContainingSector ∧
    framework.projectorsOrthogonal
      framework.etaProjector framework.lambdaProjector ∧
    framework.projectorsComplementary
      framework.etaProjector framework.lambdaProjector ∧
    framework.sectorContainsOnlyNucleons
      framework.nucleonOnlySector ∧
    framework.sectorContainsNucleonsAndAtLeastOnePion
      framework.pionContainingSector ∧
    framework.SelectedProjectionAlgebraAt

theorem projection_setup_retains_printed_orthogonal_complementary_projectors
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.ProjectionSetup) :
    framework.projectionSectorReadout.HasPrintedSourceProjectors :=
  setup.2.2.2.2.2.2.1

def PionNumberDecomposition
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  (∀ pionNumber,
    framework.projectsOnto
        (framework.pionNumberProjector pionNumber)
        (framework.pionNumberSector pionNumber) ∧
      framework.sectorHasExactlyPions
        (framework.pionNumberSector pionNumber) pionNumber) ∧
    (∀ left right,
      left ≠ right →
        framework.projectorsOrthogonal
          (framework.pionNumberProjector left)
          (framework.pionNumberProjector right)) ∧
    framework.pionSectorDecompositionCompleteFor
      framework.pionContainingSector

def LowEnergyChiralSetup
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.mostGeneralChiralPionNucleonHamiltonian
      framework.fullHamiltonian ∧
    framework.externalMomentaAreLow framework.lowEnergyRegime ∧
    framework.heavyDegreesOfFreedomIntegratedOut
      framework.lowEnergyRegime ∧
    framework.pionsAreDerivativeCoupledGoldstoneModes
      framework.interactionHamiltonian ∧
    framework.chiralVerticesHavePositiveCountingDimension
      framework.interactionHamiltonian ∧
    framework.SelectedPrintedChiralCountingAt

theorem low_energy_setup_retains_printed_chiral_vertex_and_projection_indices
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup) :
    framework.chiralVertexReadout.HasPrintedVertexDimension ∧
      framework.chiralVertexReadout.HasPrintedProjectedIndex ∧
        0 < framework.chiralVertexReadout.doubledVertexDimension ∧
          framework.chiralVertexReadout.HasEqualVerticesAndDenominators := by
  have counting := setup.2.2.2.2.2
  exact
    ⟨counting.2.2.2.2.1, counting.2.2.2.2.2.1,
      counting.2.2.2.2.2.2.1, counting.2.2.2.2.2.2.2⟩

def EnergyDependentPotential
    (_framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (potentialAt : Energy → Potential) : Prop :=
  ∃ leftEnergy rightEnergy,
    potentialAt leftEnergy ≠ potentialAt rightEnergy

/--
Section 2, equation (2.5). The projector embedding, operator sum and
composition, energy-shifted inverse, and conversion from an operator to the
selected potential are imported paper-local algebraic readouts. The
proposition retains the printed Bloch-Horowitz topology

`eta H_I eta + eta H_I lambda (E - lambda H lambda)⁻¹ lambda H_I eta`

without claiming that Lean constructs the resolvent or proves the
elimination.
-/
def PrintedBlochHorowitzPotentialEquationFive
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  let eta := framework.operatorOfProjector framework.etaProjector
  let lambda := framework.operatorOfProjector framework.lambdaProjector
  let etaInteractionEta :=
    framework.operatorCompose
      (framework.operatorCompose eta framework.interactionHamiltonian) eta
  let etaInteractionLambda :=
    framework.operatorCompose
      (framework.operatorCompose eta framework.interactionHamiltonian) lambda
  let lambdaHamiltonianLambda :=
    framework.operatorCompose
      (framework.operatorCompose lambda framework.fullHamiltonian) lambda
  let lambdaInteractionEta :=
    framework.operatorCompose
      (framework.operatorCompose lambda framework.interactionHamiltonian) eta
  ∀ energy,
    framework.blochHorowitzPotentialAt energy =
      framework.potentialOfOperator
        (framework.operatorAdd etaInteractionEta
          (framework.operatorCompose
            (framework.operatorCompose etaInteractionLambda
              (framework.energyMinusOperatorInverseAt
                energy lambdaHamiltonianLambda))
            lambdaInteractionEta))

def BlochHorowitzResult
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  (∀ energy,
      framework.blochHorowitzPotentialAt energy =
          framework.oldFashionedPotentialAt energy ∧
        framework.reducedSchrodingerEquationHoldsAt
          (framework.blochHorowitzPotentialAt energy) energy) ∧
    framework.EnergyDependentPotential framework.blochHorowitzPotentialAt ∧
    (∃ energy,
      ¬framework.potentialHermitian
        (framework.blochHorowitzPotentialAt energy)) ∧
    (∃ energy,
      ¬framework.waveFunctionsOrthonormalForPotential
        (framework.blochHorowitzPotentialAt energy))

/--
Section 2, equations (2.9a), (2.10), and (2.14). The operator operations are
imported paper-local readouts. This proposition retains the restriction
`A = lambda A eta`, the projected nonlinear decoupling equation, and
the effective-Hamiltonian topology with the two Okubo normalization factors.
It does not claim that Lean proves unitarity, solves the nonlinear equation,
or expands the inverse square root.
-/
def PrintedOkuboEquationsNineATenAndFourteen
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  let eta := framework.operatorOfProjector framework.etaProjector
  let lambda := framework.operatorOfProjector framework.lambdaProjector
  let a := framework.decouplingOperator
  let h := framework.fullHamiltonian
  let aDagger := framework.operatorDagger a
  let projectedA :=
    framework.operatorCompose (framework.operatorCompose lambda a) eta
  let decouplingCore :=
    framework.operatorSubtract
      (framework.operatorSubtract h (framework.operatorCommutator a h))
      (framework.operatorCompose (framework.operatorCompose a h) a)
  let normalization :=
    framework.operatorInverseSquareRoot
      (framework.operatorAdd framework.operatorIdentity
        (framework.operatorCompose aDagger a))
  let effectiveCore :=
    framework.operatorAdd h
      (framework.operatorAdd
        (framework.operatorCompose aDagger h)
        (framework.operatorAdd
          (framework.operatorCompose h a)
          (framework.operatorCompose
            (framework.operatorCompose aDagger h) a)))
  a = projectedA ∧
    framework.operatorCompose
        (framework.operatorCompose lambda decouplingCore) eta =
      framework.operatorZero ∧
      framework.effectiveHamiltonianFormula =
        framework.operatorCompose
          (framework.operatorCompose eta normalization)
          (framework.operatorCompose
            (framework.operatorCompose effectiveCore normalization) eta)

def UnitaryDecouplingResult
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.operatorUnitary framework.okuboTransformation ∧
    framework.decouplesSectors
      framework.okuboTransformation
      framework.nucleonOnlySector framework.pionContainingSector ∧
    framework.effectiveHamiltonian =
      framework.effectiveHamiltonianFormula ∧
    framework.operatorHermitian framework.effectiveHamiltonian ∧
    framework.operatorEnergyIndependent framework.effectiveHamiltonian ∧
    framework.waveFunctionsOrthonormalForHamiltonian
      framework.effectiveHamiltonian

def RecursiveProjectedConstruction
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  ∀ order,
    framework.finitelyManyProjectedOperatorsRequiredAt order ∧
      ∀ pionNumber,
        framework.projectedDecouplingEquationSolvedAt pionNumber order ∧
          framework.projectedOperatorUsesOnlyEarlierDataAt
            pionNumber order ∧
          framework.projectedOperatorHasEqualVerticesAndDenominatorsAt
            pionNumber order

/--
Section 4.1-4.2, especially eqs. (4.16), (4.21), and the surrounding text:
one-pion exchange contributes at leading order and derivative contacts occur
in the first nonvanishing, second-order correction.
-/
def SelectedPowerCountingComparison
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.powerCounting.StrictContributionComparisonAt
    framework.onePionExchange framework.derivativeContacts
      framework.leadingOrder framework.secondOrder framework.lowEnergyRegime

def SharedPowerCountingRealization
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.powerCounting.SoundAt framework.lowEnergyRegime ∧
    framework.powerCounting.CompleteThrough
      framework.lowEnergyRegime framework.secondOrder ∧
      framework.SelectedPowerCountingComparison

/--
Section 4.1, equation (4.61), specialized to two nucleons. The indexed
interaction Hamiltonians and pion-energy inverse are imported paper-local
readouts. This proposition retains the leading potential topology

`eta (H_2 - H_1 (lambda^1 / omega) H_1) eta`

without evaluating one-pion exchange or the contact interaction.
-/
def PrintedLeadingTwoNucleonPotentialEquationFourSixtyOne
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  let eta := framework.operatorOfProjector framework.etaProjector
  let lambdaOne :=
    framework.operatorOfProjector (framework.pionNumberProjector 1)
  let hOne := framework.interactionHamiltonianAtVertexIndex 1
  let hTwo := framework.interactionHamiltonianAtVertexIndex 2
  let onePionEnergyDenominator :=
    framework.operatorCompose lambdaOne (framework.pionEnergyInverseAt 1)
  let onePionExchange :=
    framework.operatorCompose
      (framework.operatorCompose hOne onePionEnergyDenominator) hOne
  framework.effectivePotentialAt 2 framework.leadingOrder =
    framework.potentialOfOperator
      (framework.operatorCompose
        (framework.operatorCompose eta
          (framework.operatorSubtract hTwo onePionExchange)) eta)

def toEffectiveInteractionDynamicsContext
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    EffectiveInteractionDynamicsContext
      Term Order Regime Potential FullDynamics where
  selectedRegime := framework.lowEnergyRegime
  selectedOrder := framework.secondOrder
  selectedDynamics := framework.selectedFullDynamics
  powerCounting := framework.powerCounting
  interactionAt := framework.effectivePotentialAt 2
  interactionConstructedPerturbativelyThrough :=
    fun potential regime order =>
      potential = framework.effectivePotentialAt 2 order ∧
        framework.potentialConstructedPerturbativelyThrough regime order
  fullDynamicsPerturbativeAt :=
    framework.fullFewNucleonDynamicsPerturbativeAt
  interactionIterationRequiredForAt :=
    framework.potentialIterationRequiredForAt
  fullDynamicsGeneratedByIterationOf :=
    framework.fullFewNucleonDynamicsGeneratedByIterationOf

def sharedEffectiveInteractionModel
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    EffectiveInteractionModel Potential FullDynamics Order Regime :=
  framework.toEffectiveInteractionDynamicsContext.selectedModel

theorem effective_interaction_model_retains_paper_semantics
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    framework.toEffectiveInteractionDynamicsContext
      |>.SelectedEffectiveInteractionSemanticsAt
        framework.sharedEffectiveInteractionModel :=
  rfl

/--
Interpret the projected finite-order two-nucleon potential as a model used by
the paper's unitary chiral theory and representing low-energy few-nucleon
dynamics. The bridge retains the paper's open regularization and numerical
program: it transfers only nonperturbative treatment and iterative generation
of the full dynamics.

Primary-source anchors: Sec. 1 for the failure of few-body perturbation
theory and Lippmann-Schwinger organization; the conclusion for the still-open
consistent regularization and numerical program.
-/
def toEffectiveInteractionDynamicsInterpretation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    EffectiveInteractionDynamicsInterpretation
      EpelbaumChiralTheory FewNucleonDynamicsWorld
        Potential FullDynamics Order Regime where
  theoryUsesEffectiveInteractionModel := fun theory model =>
    theory = .unitaryProjectedFewNucleon ∧
      model = framework.sharedEffectiveInteractionModel
  effectiveInteractionModelRepresentsWorld := fun model world =>
    world = .lowEnergyFewNucleon ∧
      model = framework.sharedEffectiveInteractionModel
  theoryFullDynamicsPerturbativeAt :=
    fun _ dynamics regime =>
      framework.fullFewNucleonDynamicsPerturbativeAt dynamics regime
  theoryFullDynamicsGeneratedByIterationOf :=
    fun _ potential dynamics regime =>
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        potential dynamics regime
  physicalFullDynamicsPerturbativeAt :=
    fun _ dynamics regime =>
      framework.fullFewNucleonDynamicsPerturbativeAt dynamics regime
  physicalFullDynamicsGeneratedByIterationOf :=
    fun potential dynamics _ regime =>
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        potential dynamics regime

theorem shared_power_counting_is_sound
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization) :
    framework.powerCounting.SoundAt framework.lowEnergyRegime :=
  realization.1

theorem shared_power_counting_is_complete_through_second_order
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization) :
    framework.powerCounting.CompleteThrough
      framework.lowEnergyRegime framework.secondOrder :=
  realization.2.1

theorem shared_power_counting_is_nonvacuously_sound
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization) :
    framework.powerCounting.NonvacuousSoundAt framework.lowEnergyRegime :=
  EffectiveTheory.soundness_and_strict_comparison_form_nonvacuous_power_counting
    framework.powerCounting framework.lowEnergyRegime realization.1
      framework.onePionExchange framework.derivativeContacts
      framework.leadingOrder framework.secondOrder realization.2.2

theorem selected_second_order_contacts_are_suppressed_relative_to_leading_exchange
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization) :
    framework.powerCounting.suppressedRelativeTo framework.lowEnergyRegime
      framework.derivativeContacts framework.onePionExchange :=
  realization.1 framework.onePionExchange framework.derivativeContacts
    framework.leadingOrder framework.secondOrder
    realization.2.2.1 realization.2.2.2.1
    realization.2.2.2.2.1 realization.2.2.2.2.2

/-- Section 3's displayed `F(Q / Lambda_chi, mu / Lambda_chi, g_i)` inputs. -/
def SelectedDimensionlessChiralRatiosAt
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  0 < framework.energyScaleValue framework.softMomentumScale ∧
    0 < framework.energyScaleValue framework.chiralSymmetryBreakingScale ∧
      framework.energyScaleValue framework.softMomentumScale <
          framework.energyScaleValue framework.chiralSymmetryBreakingScale ∧
        0 < framework.energyScaleValue framework.loopRenormalizationScale ∧
          framework.energyScaleValue framework.loopRenormalizationScale <
              framework.energyScaleValue
                framework.chiralSymmetryBreakingScale ∧
            framework.softExpansionRatioValue =
                framework.energyScaleValue framework.softMomentumScale /
                  framework.energyScaleValue
                    framework.chiralSymmetryBreakingScale ∧
              framework.loopRenormalizationRatioValue =
                framework.energyScaleValue framework.loopRenormalizationScale /
                  framework.energyScaleValue
                    framework.chiralSymmetryBreakingScale

/-- Selection of the soft momentum, symmetry-breaking scale, and loop scale. -/
def ChiralDimensionalScaleSelection
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.externalMomentaSetSoftScaleAt
      framework.softMomentumScale framework.lowEnergyRegime ∧
    framework.chiralSymmetryBreakingScaleSelectedAt
        framework.chiralSymmetryBreakingScale framework.lowEnergyRegime ∧
      framework.loopRenormalizationScaleChosenAtSoftOrderAt
          framework.loopRenormalizationScale framework.softMomentumScale
            framework.lowEnergyRegime ∧
        framework.SelectedDimensionlessChiralRatiosAt

/--
Dimensional selection retains both printed ratios, the positive chiral vertex
bound, and the actually ordered derivative-contact correction. Its normalized
potential is deliberately not a consequence of dimensional form alone.
-/
def toChiralDimensionalFormContext
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    DimensionalFormContext
      Term ChiralDimensionalForm ChiralDimensionalInput
        ChiralDimensionalConstraint Term Regime where
  formInDeclaredFamilyAt := fun form problem regime =>
    form = .regulatedLowEnergyExpansion ∧
      problem = framework.leadingFourNucleonContact ∧
        regime = framework.lowEnergyRegime
  inputRelevantAt := fun input problem regime =>
    problem = framework.leadingFourNucleonContact ∧
      regime = framework.lowEnergyRegime ∧
        match input with
        | .softExternalMomentum =>
            framework.externalMomentaSetSoftScaleAt
              framework.softMomentumScale regime
        | .chiralBreakingScale =>
            framework.chiralSymmetryBreakingScaleSelectedAt
              framework.chiralSymmetryBreakingScale regime
        | .loopRenormalizationScale =>
            framework.loopRenormalizationScaleChosenAtSoftOrderAt
              framework.loopRenormalizationScale framework.softMomentumScale
                regime
  selectedInputsSufficientAt := fun selected problem regime =>
    problem = framework.leadingFourNucleonContact ∧
      regime = framework.lowEnergyRegime ∧
        selected .softExternalMomentum ∧
          selected .chiralBreakingScale ∧
            selected .loopRenormalizationScale ∧
              framework.SelectedDimensionlessChiralRatiosAt
  formDimensionallyAdmissibleAt := fun form selected problem regime =>
    form = .regulatedLowEnergyExpansion ∧
      problem = framework.leadingFourNucleonContact ∧
        regime = framework.lowEnergyRegime ∧
          selected .softExternalMomentum ∧
            selected .chiralBreakingScale ∧
              selected .loopRenormalizationScale ∧
                framework.SelectedDimensionlessChiralRatiosAt
  constraintRelevantAt := fun constraint problem regime =>
    problem = framework.leadingFourNucleonContact ∧
      regime = framework.lowEnergyRegime ∧
        match constraint with
        | .positiveVertexDimension =>
            framework.chiralVerticesHavePositiveCountingDimension
              framework.interactionHamiltonian
        | .selectedDerivativeCorrectionOrder =>
            framework.SelectedPowerCountingComparison
  constraintSupportsFormAt := fun constraint form problem regime =>
    form = .regulatedLowEnergyExpansion ∧
      problem = framework.leadingFourNucleonContact ∧
        regime = framework.lowEnergyRegime ∧
          match constraint with
          | .positiveVertexDimension =>
              framework.chiralVerticesHavePositiveCountingDimension
                framework.interactionHamiltonian
          | .selectedDerivativeCorrectionOrder =>
              framework.SelectedPowerCountingComparison
  coefficientAdmissibleAt := fun coefficient form problem regime =>
    coefficient = framework.leadingFourNucleonContact ∧
      form = .regulatedLowEnergyExpansion ∧
        problem = framework.leadingFourNucleonContact ∧
          regime = framework.lowEnergyRegime ∧
            framework.potentialContains
              (framework.effectivePotentialAt 2 framework.leadingOrder)
                coefficient
  coefficientUnderdeterminedByDimensionalRouteAt :=
      fun coefficient form problem regime =>
    coefficient = framework.leadingFourNucleonContact ∧
      form = .regulatedLowEnergyExpansion ∧
        problem = framework.leadingFourNucleonContact ∧
          regime = framework.lowEnergyRegime ∧
            framework.lowEnergyConstantNotFixedByDimensionalCountingAt
              coefficient regime
  normalizedFormPhysicallyEstablishedAt :=
      fun coefficient form problem regime =>
    coefficient = framework.leadingFourNucleonContact ∧
      form = .regulatedLowEnergyExpansion ∧
        problem = framework.leadingFourNucleonContact ∧
          regime = framework.lowEnergyRegime ∧
            framework.potentialContains
                (framework.effectivePotentialAt 2 framework.leadingOrder)
                  coefficient ∧
              framework.lowEnergyConstantPhysicallyDeterminedAt
                coefficient regime

/-- Nuclear dimensional reasoning selects a physically inhabited regulated form. -/
theorem low_energy_scales_realize_scoped_chiral_dimensional_form
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergy : framework.LowEnergyChiralSetup)
    (counting : framework.SharedPowerCountingRealization)
    (scales : framework.ChiralDimensionalScaleSelection) :
    framework.toChiralDimensionalFormContext
      |>.ScopedDimensionalFormAt
        .regulatedLowEnergyExpansion selectedChiralDimensionalInputs
          selectedChiralDimensionalConstraints
            framework.leadingFourNucleonContact framework.lowEnergyRegime := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨.softExternalMomentum, trivial⟩, ?_⟩
    intro input _selected
    cases input with
    | softExternalMomentum => exact ⟨rfl, rfl, scales.1⟩
    | chiralBreakingScale => exact ⟨rfl, rfl, scales.2.1⟩
    | loopRenormalizationScale => exact ⟨rfl, rfl, scales.2.2.1⟩
  · exact ⟨rfl, rfl, trivial, trivial, trivial, scales.2.2.2⟩
  · exact ⟨rfl, rfl, rfl, trivial, trivial, trivial, scales.2.2.2⟩
  · constructor
    · refine ⟨⟨.positiveVertexDimension, trivial⟩, ?_⟩
      intro constraint _selected
      cases constraint with
      | positiveVertexDimension => exact ⟨rfl, rfl, lowEnergy.2.2.2.2.1⟩
      | selectedDerivativeCorrectionOrder => exact ⟨rfl, rfl, counting.2.2⟩
    · intro constraint _selected
      cases constraint with
      | positiveVertexDimension => exact ⟨rfl, rfl, rfl, lowEnergy.2.2.2.2.1⟩
      | selectedDerivativeCorrectionOrder =>
          exact ⟨rfl, rfl, rfl, counting.2.2⟩

/-- The retained low-energy constant remains independent of dimensional counting. -/
theorem leading_contact_realizes_open_chiral_dimensional_coefficient
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergy : framework.LowEnergyChiralSetup)
    (counting : framework.SharedPowerCountingRealization)
    (scales : framework.ChiralDimensionalScaleSelection)
    (leadingContact :
      framework.potentialContains
        (framework.effectivePotentialAt 2 framework.leadingOrder)
          framework.leadingFourNucleonContact)
    (independent :
      framework.lowEnergyConstantNotFixedByDimensionalCountingAt
        framework.leadingFourNucleonContact framework.lowEnergyRegime) :
    framework.toChiralDimensionalFormContext
      |>.OpenCoefficientDimensionalFormAt
        .regulatedLowEnergyExpansion framework.leadingFourNucleonContact
          selectedChiralDimensionalInputs selectedChiralDimensionalConstraints
            framework.leadingFourNucleonContact framework.lowEnergyRegime :=
  ⟨framework.low_energy_scales_realize_scoped_chiral_dimensional_form
      lowEnergy counting scales,
    ⟨rfl, rfl, rfl, rfl, leadingContact⟩,
    ⟨rfl, rfl, rfl, rfl, independent⟩⟩

/-- A physical determination is independent of the dimensional-counting route. -/
theorem independently_determined_contact_establishes_normalized_chiral_form
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergy : framework.LowEnergyChiralSetup)
    (counting : framework.SharedPowerCountingRealization)
    (scales : framework.ChiralDimensionalScaleSelection)
    (leadingContact :
      framework.potentialContains
        (framework.effectivePotentialAt 2 framework.leadingOrder)
          framework.leadingFourNucleonContact)
    (determined :
      framework.lowEnergyConstantPhysicallyDeterminedAt
        framework.leadingFourNucleonContact framework.lowEnergyRegime) :
    framework.toChiralDimensionalFormContext
      |>.PhysicallyEstablishedDimensionalFormAt
        .regulatedLowEnergyExpansion framework.leadingFourNucleonContact
          selectedChiralDimensionalInputs selectedChiralDimensionalConstraints
            framework.leadingFourNucleonContact framework.lowEnergyRegime :=
  ⟨framework.low_energy_scales_realize_scoped_chiral_dimensional_form
      lowEnergy counting scales,
    ⟨rfl, rfl, rfl, rfl, leadingContact⟩,
    ⟨rfl, rfl, rfl, rfl, leadingContact, determined⟩⟩

/-- Scoped dimensional counting does not establish a normalized nuclear potential. -/
theorem chiral_dimensional_counting_does_not_establish_normalized_potential
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergy : framework.LowEnergyChiralSetup)
    (counting : framework.SharedPowerCountingRealization)
    (scales : framework.ChiralDimensionalScaleSelection)
    (undetermined :
      ¬framework.lowEnergyConstantPhysicallyDeterminedAt
        framework.leadingFourNucleonContact framework.lowEnergyRegime) :
    (framework.toChiralDimensionalFormContext
      |>.ScopedDimensionalFormAt
        .regulatedLowEnergyExpansion selectedChiralDimensionalInputs
          selectedChiralDimensionalConstraints
            framework.leadingFourNucleonContact framework.lowEnergyRegime) ∧
      Not (framework.toChiralDimensionalFormContext
        |>.PhysicallyEstablishedDimensionalFormAt
          .regulatedLowEnergyExpansion framework.leadingFourNucleonContact
            selectedChiralDimensionalInputs
              selectedChiralDimensionalConstraints
                framework.leadingFourNucleonContact
                  framework.lowEnergyRegime) := by
  refine
    ⟨framework.low_energy_scales_realize_scoped_chiral_dimensional_form
      lowEnergy counting scales, ?_⟩
  intro established
  exact undetermined established.2.2.2.2.2.2.2

def TwoNucleonPotentialResult
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.effectivePotentialAt 2 framework.leadingOrder =
      framework.leadingPotentialFormulaAt 2 ∧
    framework.effectivePotentialAt 2 framework.secondOrder =
      framework.secondOrderPotentialFormulaAt 2 ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.leadingOrder)
      framework.onePionExchange ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.leadingOrder)
      framework.leadingFourNucleonContact ∧
    framework.intermediateOrderContributionAbsentFor 2 ∧
    framework.leadingPotentialAgreesWithOldFashionedFor 2 ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.secondOrder)
      framework.derivativeContacts ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.secondOrder)
      framework.twoPionExchange ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.secondOrder)
      framework.selfEnergyAndVertexCorrections ∧
    framework.potentialContains
      (framework.effectivePotentialAt 2 framework.secondOrder)
      framework.reducibleReorthonormalizationGraphs ∧
    framework.energyDependentRecoilAbsentFromProjectionPotentialFor 2 ∧
    framework.energyDependentRecoilVanishesOnShellFor 2 ∧
    framework.energyDependentRecoilReappearsUnderIterationFor 2 ∧
    framework.unphysicalSinglePionCutInIrreduciblePartFor 2 ∧
    framework.unphysicalSinglePionCutAbsentFromCompletePotentialFor 2 ∧
    framework.loopCorrectionsAbsorbableByRenormalizationFor 2 ∧
    framework.secondOrderPotentialCompleteFor 2 ∧
    framework.SelectedLeadingSpinIsospinPotentialAt ∧
    framework.SelectedProjectionDiagramClassificationAt

def ThreeNucleonCancellationResult
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.nonlinearThreeBodyTermsCancelAt framework.secondOrder ∧
    framework.addPotential
        framework.irreducibleLinearThreeBodyContribution
        framework.reducibleLinearThreeBodyContribution =
      framework.zeroPotential ∧
    framework.addPotential
        framework.irreducibleContactThreeBodyContribution
        framework.reducibleContactThreeBodyContribution =
      framework.zeroPotential ∧
    framework.effectivePotentialAt 3 framework.secondOrder =
      framework.zeroPotential ∧
    framework.leadingThreeBodyPotentialVanishesAt framework.secondOrder ∧
    framework.unitaryMethodCancellationOccursWithinThreeBodyPotentialAt
      framework.secondOrder ∧
    framework.oldFashionedCancellationUsesIteratedEnergyDependentTwoBodyPotentialAt
      framework.secondOrder ∧
    framework.SelectedPrintedThreeNucleonCancellationAt

def OpenProgramAssessment
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  ¬framework.potentialAndLippmannSchwingerRegularizedConsistentlyAt
      framework.lowEnergyRegime ∧
    ¬framework.deltaResonanceIncludedAt framework.lowEnergyRegime ∧
    ¬framework.numericalFewNucleonResultsObtainedAt
      framework.lowEnergyRegime ∧
    framework.firstStepInLargerProgramAt framework.lowEnergyRegime ∧
    framework.authorExpectsConsistentExchangeCurrentExtensionAt
      framework.lowEnergyRegime

/--
Section 3: dimensional analysis and the positive chiral vertex bound organize
the potential at finite order, while low-energy bound states still require
nonperturbative iteration of that potential.
-/
def ChiralPowerCountingCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.LowEnergyChiralSetup →
    (∀ order,
      framework.finiteContributionsAt framework.lowEnergyRegime order) ∧
    framework.SharedPowerCountingRealization ∧
    framework.potentialConstructedPerturbativelyThrough
      framework.lowEnergyRegime framework.secondOrder ∧
    ¬framework.fullFewNucleonDynamicsPerturbativeAt
      framework.selectedFullDynamics framework.lowEnergyRegime ∧
    framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime ∧
    framework.fullFewNucleonDynamicsGeneratedByIterationOf
      (framework.effectivePotentialAt 2 framework.secondOrder)
      framework.selectedFullDynamics
      framework.lowEnergyRegime

/-!
Part I derives the energy-independent unitary projected potential and its
finite-order counting, while identifying Lippmann-Schwinger iteration as the
route to bound-state and scattering dynamics. Consistent regularization and
numerical few-nucleon calculations are explicitly left open in the
conclusion, so they are absent from this derivation relation.
-/
def EGM1998EffectiveInteractionDerivationObtains
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) :
    EGM1998EffectiveInteractionDerivation → Prop
  | .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization =>
      framework.LowEnergyChiralSetup ∧
        framework.SharedPowerCountingRealization ∧
          framework.UnitaryDecouplingResult ∧
            framework.RecursiveProjectedConstruction ∧
              framework.TwoNucleonPotentialResult ∧
                framework.potentialConstructedPerturbativelyThrough
                  framework.lowEnergyRegime framework.secondOrder ∧
                  ¬framework.fullFewNucleonDynamicsPerturbativeAt
                    framework.selectedFullDynamics framework.lowEnergyRegime ∧
                    framework.potentialIterationRequiredForAt
                      (framework.effectivePotentialAt 2 framework.secondOrder)
                      framework.selectedFullDynamics framework.lowEnergyRegime ∧
                      framework.fullFewNucleonDynamicsGeneratedByIterationOf
                        (framework.effectivePotentialAt 2 framework.secondOrder)
                        framework.selectedFullDynamics framework.lowEnergyRegime

/-- Equations (2.3)-(2.6): eliminate the pion-containing component. -/
def BlochHorowitzReductionCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.ProjectionSetup →
    framework.PrintedBlochHorowitzPotentialEquationFive ∧
      framework.BlochHorowitzResult

/--
Equations (2.7)-(2.14): use Okubo's unitary transformation to decouple the
two subspaces and obtain the Hermitian, energy-independent Hamiltonian.
-/
def OkuboUnitaryDecouplingCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.ProjectionSetup →
    framework.PrintedOkuboEquationsNineATenAndFourteen ∧
      framework.UnitaryDecouplingResult

/--
Equations (3.24)-(3.50) and appendices A-B: pion-number projection and chiral
ordering make the nonlinear decoupling equations recursively soluble.
-/
def ProjectedRecursionCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.LowEnergyChiralSetup →
    framework.PionNumberDecomposition →
      framework.UnitaryDecouplingResult →
        framework.RecursiveProjectedConstruction

/--
Section 4.1-4.2: evaluate the effective Hamiltonian for two nucleons through
the first nonvanishing correction beyond leading order.
-/
def TwoNucleonPotentialCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.SharedPowerCountingRealization →
    framework.UnitaryDecouplingResult →
      framework.RecursiveProjectedConstruction →
        framework.PrintedLeadingTwoNucleonPotentialEquationFourSixtyOne ∧
          framework.TwoNucleonPotentialResult

/--
Section 4.3: nonlinear terms cancel after summing time orderings, while
irreducible and projection-formalism reducible terms cancel pairwise.
-/
def ThreeNucleonCancellationCalculation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime) : Prop :=
  framework.TwoNucleonPotentialResult →
    framework.ThreeNucleonCancellationResult

theorem low_energy_counting_separates_perturbative_potential_from_full_dynamics
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup)
    (calculation : framework.ChiralPowerCountingCalculation) :
    (∀ order,
      framework.finiteContributionsAt framework.lowEnergyRegime order) ∧
      framework.SharedPowerCountingRealization ∧
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder ∧
      ¬framework.fullFewNucleonDynamicsPerturbativeAt
        framework.selectedFullDynamics framework.lowEnergyRegime ∧
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime ∧
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime :=
  calculation setup

theorem chiral_potential_realizes_shared_finite_order_interaction
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder) :
    framework.toEffectiveInteractionDynamicsContext
      |>.FiniteOrderInteractionAt
        framework.sharedEffectiveInteractionModel :=
  ⟨framework.shared_power_counting_is_nonvacuously_sound realization,
    realization.2.1, rfl, constructed⟩

theorem iteration_realizes_shared_full_dynamics_completion
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (required :
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (generated :
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime) :
    framework.toEffectiveInteractionDynamicsContext
      |>.IterativeDynamicsCompletionAt
        framework.sharedEffectiveInteractionModel :=
  ⟨required, generated⟩

theorem low_energy_inputs_make_shared_mixed_dynamics_route_applicable
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder)
    (nonperturbative :
      ¬framework.fullFewNucleonDynamicsPerturbativeAt
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (required :
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (generated :
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime) :
    framework.toEffectiveInteractionDynamicsContext
      |>.MixedInteractionDynamicsRouteAt
        framework.sharedEffectiveInteractionModel :=
  framework.toEffectiveInteractionDynamicsContext
    |>.finite_interaction_and_iteration_make_mixed_route_applicable
      framework.effective_interaction_model_retains_paper_semantics
      (framework.chiral_potential_realizes_shared_finite_order_interaction
        realization constructed)
      nonperturbative
      (framework.iteration_realizes_shared_full_dynamics_completion
        required generated)

/-- Part I's raw setup and calculation realize the ordinary reduction. -/
theorem
    low_energy_source_inputs_realize_effective_interaction_derivational_reduction
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup)
    (calculation : framework.ChiralPowerCountingCalculation) :
    framework.sharedEffectiveInteractionModel
      |>.DirectEffectiveInteractionDerivationalReductionAt := by
  have outputs :=
    framework
      |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
        setup calculation
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.applicable_mixed_route_realizes_effective_interaction_derivational_reduction
  exact
    framework
      |>.low_energy_inputs_make_shared_mixed_dynamics_route_applicable
        outputs.2.1 outputs.2.2.1 outputs.2.2.2.1
        outputs.2.2.2.2.1 outputs.2.2.2.2.2

/--
Part I's raw low-energy route structurally explains the selected mixed
finite-potential/nonperturbative-dynamics organization without consuming an
established endpoint or derivational-reduction wrapper.
-/
theorem
    low_energy_source_inputs_realize_structural_effective_interaction_dynamics_explanation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup)
    (calculation : framework.ChiralPowerCountingCalculation) :
    framework.toEffectiveInteractionDynamicsContext
      |>.DirectStructuralEffectiveInteractionDynamicsExplanationAt
        framework.sharedEffectiveInteractionModel := by
  have outputs :=
    framework
      |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
        setup calculation
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.applicable_mixed_route_realizes_structural_effective_interaction_dynamics_explanation
  exact
    framework
      |>.low_energy_inputs_make_shared_mixed_dynamics_route_applicable
        outputs.2.1 outputs.2.2.1 outputs.2.2.2.1
        outputs.2.2.2.2.1 outputs.2.2.2.2.2

/--
Part I's unitary projected potential and formal iteration route realize the
source-sensitive reduction while its explicitly open regulator and numerical
program remain absent.
-/
theorem
    egm1998_source_inputs_realize_source_effective_interaction_derivational_reduction
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup)
    (calculation : framework.ChiralPowerCountingCalculation)
    (projectionSetup : framework.ProjectionSetup)
    (okuboCalculation : framework.OkuboUnitaryDecouplingCalculation)
    (pionDecomposition : framework.PionNumberDecomposition)
    (recursionCalculation : framework.ProjectedRecursionCalculation)
    (twoNucleonCalculation : framework.TwoNucleonPotentialCalculation) :
    framework.sharedEffectiveInteractionModel
      |>.DirectSourceEffectiveInteractionDerivationalReductionAt
        .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization
        framework.EGM1998EffectiveInteractionDerivationObtains := by
  have outputs :=
    framework
      |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
        setup calculation
  have unitary :=
    (okuboCalculation projectionSetup).2
  have recursive :=
    recursionCalculation setup pionDecomposition unitary
  have twoNucleon :=
    (twoNucleonCalculation outputs.2.1 unitary recursive).2
  have sourceRealized :
      framework.EGM1998EffectiveInteractionDerivationObtains
        .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization :=
    ⟨setup, outputs.2.1, unitary, recursive, twoNucleon,
      outputs.2.2.1, outputs.2.2.2.1,
      outputs.2.2.2.2.1, outputs.2.2.2.2.2⟩
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.source_derivation_and_applicable_mixed_route_realize_source_effective_interaction_derivational_reduction
        .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization
        framework.EGM1998EffectiveInteractionDerivationObtains
        sourceRealized
  exact
    framework
      |>.low_energy_inputs_make_shared_mixed_dynamics_route_applicable
        outputs.2.1 outputs.2.2.1 outputs.2.2.2.1
        outputs.2.2.2.2.1 outputs.2.2.2.2.2

/--
Part I's unitary-projected potential source relation realizes the
source-sensitive structural explanation without consuming an established
organization, ordinary explanation, or derivational reduction.
-/
theorem
    egm1998_source_inputs_realize_source_structural_effective_interaction_dynamics_explanation
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.LowEnergyChiralSetup)
    (calculation : framework.ChiralPowerCountingCalculation)
    (projectionSetup : framework.ProjectionSetup)
    (okuboCalculation : framework.OkuboUnitaryDecouplingCalculation)
    (pionDecomposition : framework.PionNumberDecomposition)
    (recursionCalculation : framework.ProjectedRecursionCalculation)
    (twoNucleonCalculation : framework.TwoNucleonPotentialCalculation) :
    framework.toEffectiveInteractionDynamicsContext
      |>.DirectSourceStructuralEffectiveInteractionDynamicsExplanationAt
        framework.sharedEffectiveInteractionModel
          .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization
            framework.EGM1998EffectiveInteractionDerivationObtains := by
  have outputs :=
    framework
      |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
        setup calculation
  have unitary :=
    (okuboCalculation projectionSetup).2
  have recursive :=
    recursionCalculation setup pionDecomposition unitary
  have twoNucleon :=
    (twoNucleonCalculation outputs.2.1 unitary recursive).2
  have sourceRealized :
      framework.EGM1998EffectiveInteractionDerivationObtains
        .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization :=
    ⟨setup, outputs.2.1, unitary, recursive, twoNucleon,
      outputs.2.2.1, outputs.2.2.2.1,
      outputs.2.2.2.2.1, outputs.2.2.2.2.2⟩
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.source_derivation_and_applicable_mixed_route_realize_source_structural_effective_interaction_dynamics_explanation
        .unitaryProjectedPotentialAndFormalLippmannSchwingerOrganization
        framework.EGM1998EffectiveInteractionDerivationObtains
        sourceRealized
  exact
    framework
      |>.low_energy_inputs_make_shared_mixed_dynamics_route_applicable
        outputs.2.1 outputs.2.2.1 outputs.2.2.2.1
        outputs.2.2.2.2.1 outputs.2.2.2.2.2

theorem low_energy_chiral_potential_realizes_shared_mixed_dynamics
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder)
    (nonperturbative :
      ¬framework.fullFewNucleonDynamicsPerturbativeAt
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (required :
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (generated :
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime) :
    framework.toEffectiveInteractionDynamicsContext
      |>.EstablishedMixedInteractionDynamicsAt
        framework.sharedEffectiveInteractionModel := by
  have finite :=
    framework.chiral_potential_realizes_shared_finite_order_interaction
      realization constructed
  have iteration :=
    framework.iteration_realizes_shared_full_dynamics_completion
      required generated
  exact
    ⟨framework.effective_interaction_model_retains_paper_semantics,
      rfl, finite.1, finite.2.1, finite.2.2,
      nonperturbative, iteration.1, iteration.2⟩

/--
The paper-local low-energy route realizes the shared direct proposition in
which the selected regime, second order, induced potential, and every shared
relation family participate. This is the formal counterpart of the
perturbatively calculable effective potential and its required iteration in
the Lippmann-Schwinger dynamics described in Sec. 1, with the finite-order
construction carried out in Sec. 4.
-/
theorem low_energy_chiral_potential_exhibits_nonvacuous_shared_effective_interaction_route
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder)
    (nonperturbative :
      ¬framework.fullFewNucleonDynamicsPerturbativeAt
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (required :
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (generated :
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime) :
    framework.sharedEffectiveInteractionModel
      |>.NonvacuousEffectiveInteractionDynamicsAt :=
  framework.toEffectiveInteractionDynamicsContext
    |>.established_organization_exhibits_nonvacuous_effective_interaction_route
      (framework.low_energy_chiral_potential_realizes_shared_mixed_dynamics
        realization constructed nonperturbative required generated)

theorem established_low_energy_chiral_potential_realizes_every_shared_technical_claim
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (established :
      framework.toEffectiveInteractionDynamicsContext
        |>.EstablishedMixedInteractionDynamicsAt
          framework.sharedEffectiveInteractionModel) :
    ∀ claim,
      framework.toEffectiveInteractionDynamicsContext
        |>.TechnicalClaimHoldsAt
          framework.sharedEffectiveInteractionModel claim :=
  framework.toEffectiveInteractionDynamicsContext
    |>.established_organization_realizes_every_shared_technical_claim
      established

theorem low_energy_chiral_potential_model_inputs_establish_theory_model_grounding
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder) :
    framework.toEffectiveInteractionDynamicsContext
      |>.TheoryModelGroundingAt
        framework.toEffectiveInteractionDynamicsInterpretation
        .unitaryProjectedFewNucleon
        .lowEnergyFewNucleon
        framework.sharedEffectiveInteractionModel := by
  apply
    framework.toEffectiveInteractionDynamicsContext
      |>.theory_model_inputs_establish_grounding
        framework.toEffectiveInteractionDynamicsInterpretation
  · exact
      ⟨framework.effective_interaction_model_retains_paper_semantics,
        framework.chiral_potential_realizes_shared_finite_order_interaction
          realization constructed⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment =>
        exact modelConclusion.2.2
    | fullDynamicsGeneratedByIteration =>
        exact modelConclusion.2.2
  · intro claim modelConclusion
    cases claim with
    | fullDynamicsRequireNonperturbativeTreatment =>
        exact modelConclusion.2.2
    | fullDynamicsGeneratedByIteration =>
        exact modelConclusion.2.2

theorem low_energy_chiral_potential_establishes_theory_model_grounded_dynamics
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (realization : framework.SharedPowerCountingRealization)
    (constructed :
      framework.potentialConstructedPerturbativelyThrough
        framework.lowEnergyRegime framework.secondOrder)
    (nonperturbative :
      ¬framework.fullFewNucleonDynamicsPerturbativeAt
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (required :
      framework.potentialIterationRequiredForAt
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics framework.lowEnergyRegime)
    (generated :
      framework.fullFewNucleonDynamicsGeneratedByIterationOf
        (framework.effectivePotentialAt 2 framework.secondOrder)
        framework.selectedFullDynamics
        framework.lowEnergyRegime) :
    framework.toEffectiveInteractionDynamicsContext
      |>.TheoryModelGroundedMixedInteractionDynamicsAt
        framework.toEffectiveInteractionDynamicsInterpretation
        .unitaryProjectedFewNucleon
        .lowEnergyFewNucleon
        framework.sharedEffectiveInteractionModel := by
  have established :=
    framework.low_energy_chiral_potential_realizes_shared_mixed_dynamics
      realization constructed nonperturbative required generated
  exact
    framework.toEffectiveInteractionDynamicsContext
      |>.established_organization_and_grounding_establish_theory_model_grounded_dynamics
        framework.toEffectiveInteractionDynamicsInterpretation
        established
        (framework
          |>.low_energy_chiral_potential_model_inputs_establish_theory_model_grounding
            realization constructed)

theorem grounded_low_energy_chiral_potential_transfers_every_shared_dynamics_claim
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (grounded :
      framework.toEffectiveInteractionDynamicsContext
        |>.TheoryModelGroundedMixedInteractionDynamicsAt
          framework.toEffectiveInteractionDynamicsInterpretation
          .unitaryProjectedFewNucleon
          .lowEnergyFewNucleon
          framework.sharedEffectiveInteractionModel) :
    ∀ claim,
      (framework.toEffectiveInteractionDynamicsContext
          |>.toTheoryModelContext
            framework.toEffectiveInteractionDynamicsInterpretation
          |>.theoryEntails
            (effectiveInteractionTheoryAt
              EpelbaumChiralTheory.unitaryProjectedFewNucleon
              framework.sharedEffectiveInteractionModel)
            claim
              (framework.selectedFullDynamics,
                framework.lowEnergyRegime)) ∧
        (framework.toEffectiveInteractionDynamicsContext
          |>.toTheoryModelContext
            framework.toEffectiveInteractionDynamicsInterpretation
          |>.trueIn
            (effectiveInteractionWorldAt
              FewNucleonDynamicsWorld.lowEnergyFewNucleon
              framework.sharedEffectiveInteractionModel)
            claim
              (framework.selectedFullDynamics,
                framework.lowEnergyRegime)) :=
  framework.toEffectiveInteractionDynamicsContext
    |>.grounded_dynamics_transfers_all_full_dynamics_claims_to_theory_and_world
      grounded

theorem bloch_horowitz_reduction_retains_energy_dependence
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.ProjectionSetup)
    (calculation : framework.BlochHorowitzReductionCalculation) :
    framework.BlochHorowitzResult :=
  (calculation setup).2

/-- The supplied elimination retains equation (2.5), not merely the name of
the Bloch-Horowitz reduction. -/
theorem bloch_horowitz_reduction_retains_printed_equation_five
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.ProjectionSetup)
    (calculation : framework.BlochHorowitzReductionCalculation) :
    framework.PrintedBlochHorowitzPotentialEquationFive :=
  (calculation setup).1

theorem okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.ProjectionSetup)
    (calculation : framework.OkuboUnitaryDecouplingCalculation) :
    framework.UnitaryDecouplingResult :=
  (calculation setup).2

/-- The supplied Okubo calculation retains the printed restriction,
decoupling equation, and effective-Hamiltonian formula. -/
theorem okubo_decoupling_retains_printed_equations_nine_a_ten_and_fourteen
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : framework.ProjectionSetup)
    (calculation : framework.OkuboUnitaryDecouplingCalculation) :
    framework.PrintedOkuboEquationsNineATenAndFourteen :=
  (calculation setup).1

theorem chiral_projection_equations_are_recursively_constructible
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (chiralSetup : framework.LowEnergyChiralSetup)
    (pionDecomposition : framework.PionNumberDecomposition)
    (unitaryResult : framework.UnitaryDecouplingResult)
    (calculation : framework.ProjectedRecursionCalculation) :
    framework.RecursiveProjectedConstruction :=
  calculation chiralSetup pionDecomposition unitaryResult

theorem unitary_projection_yields_two_nucleon_potential_through_second_order
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (counting : framework.SharedPowerCountingRealization)
    (unitaryResult : framework.UnitaryDecouplingResult)
    (recursive : framework.RecursiveProjectedConstruction)
    (calculation : framework.TwoNucleonPotentialCalculation) :
    framework.TwoNucleonPotentialResult :=
  (calculation counting unitaryResult recursive).2

/-- The supplied two-nucleon calculation retains the printed leading
potential formula (4.61), not merely the label one-pion exchange. -/
theorem two_nucleon_calculation_retains_printed_leading_equation_four_sixty_one
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (counting : framework.SharedPowerCountingRealization)
    (unitaryResult : framework.UnitaryDecouplingResult)
    (recursive : framework.RecursiveProjectedConstruction)
    (calculation : framework.TwoNucleonPotentialCalculation) :
    framework.PrintedLeadingTwoNucleonPotentialEquationFourSixtyOne :=
  (calculation counting unitaryResult recursive).1

theorem two_nucleon_result_retains_spin_isospin_exchange_and_independent_contacts
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (result : framework.TwoNucleonPotentialResult) :
    framework.leadingPionExchangeReadout.HasPrintedLeadingTwoNucleonPotential := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, leadingFormula, _⟩
  exact leadingFormula.1

theorem second_order_projection_graphs_exclude_nucleon_only_iteration_denominators
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (result : framework.TwoNucleonPotentialResult) :
    framework.projectionDiagramReadout.projectionNucleonOnlyDenominatorCount =
        0 ∧
      0 <
        framework.projectionDiagramReadout.trueIterationNucleonOnlyDenominatorCount := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, graphClassification⟩
  exact
    ⟨graphClassification.1.1.2.2, graphClassification.1.2.2⟩

theorem reducible_and_irreducible_terms_cancel_leading_three_nucleon_force
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (twoNucleon : framework.TwoNucleonPotentialResult)
    (calculation : framework.ThreeNucleonCancellationCalculation) :
    framework.ThreeNucleonCancellationResult :=
  calculation twoNucleon

theorem leading_three_body_cancellation_preserves_distinct_formalism_mechanisms
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (result : framework.ThreeNucleonCancellationResult) :
    framework.leadingThreeBodyPotentialVanishesAt framework.secondOrder ∧
      framework.unitaryMethodCancellationOccursWithinThreeBodyPotentialAt
        framework.secondOrder ∧
      framework.oldFashionedCancellationUsesIteratedEnergyDependentTwoBodyPotentialAt
        framework.secondOrder :=
  ⟨result.2.2.2.2.1, result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩

theorem three_body_cancellation_retains_opposite_printed_pion_energy_factors
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (result : framework.ThreeNucleonCancellationResult) :
    framework.threeNucleonCancellationReadout.irreducibleProjectionContribution =
          -ThreeNucleonCancellationReadout.SourceCommonDenominatorFactor
            framework.threeNucleonCancellationReadout ∧
      framework.threeNucleonCancellationReadout.reducibleProjectionContribution =
          ThreeNucleonCancellationReadout.SourceCommonDenominatorFactor
            framework.threeNucleonCancellationReadout ∧
        framework.threeNucleonCancellationReadout.totalProjectionThreeBodyContribution =
          0 := by
  have sourceCancellation := result.2.2.2.2.2.2.2.1
  exact
    ⟨sourceCancellation.1.2.2.1,
      sourceCancellation.1.2.2.2.1,
      sourceCancellation.2.1⟩

theorem open_program_does_not_upgrade_future_work_to_completed_physics
    (framework :
      ChiralNuclearFramework
        Sector Projector Operator Energy Potential Term Order Regime)
    (assessment : framework.OpenProgramAssessment) :
    ¬framework.potentialAndLippmannSchwingerRegularizedConsistentlyAt
        framework.lowEnergyRegime ∧
      ¬framework.deltaResonanceIncludedAt framework.lowEnergyRegime ∧
      ¬framework.numericalFewNucleonResultsObtainedAt
        framework.lowEnergyRegime ∧
      framework.firstStepInLargerProgramAt framework.lowEnergyRegime ∧
      framework.authorExpectsConsistentExchangeCurrentExtensionAt
        framework.lowEnergyRegime :=
  assessment

namespace Countermodels

structure ReducedBlochHorowitzFormulaModel where
  directTerm : Nat
  resolventTerm : Nat
  reportedPotential : Nat

def hasNamedBlochHorowitzReduction
    (model : ReducedBlochHorowitzFormulaModel) : Prop :=
  0 < model.directTerm ∧ 0 < model.resolventTerm

def realizesPrintedPotentialEquationFive
    (model : ReducedBlochHorowitzFormulaModel) : Prop :=
  model.reportedPotential = model.directTerm + model.resolventTerm

def wrongPrintedBlochHorowitzFormula :
    ReducedBlochHorowitzFormulaModel where
  directTerm := 1
  resolventTerm := 1
  reportedPotential := 0

/-- A named reduction does not reconstruct the printed direct-plus-resolvent
potential formula. -/
theorem named_bloch_horowitz_reduction_does_not_supply_printed_equation_five :
    hasNamedBlochHorowitzReduction wrongPrintedBlochHorowitzFormula ∧
      ¬realizesPrintedPotentialEquationFive
        wrongPrintedBlochHorowitzFormula := by
  simp [hasNamedBlochHorowitzReduction,
    realizesPrintedPotentialEquationFive, wrongPrintedBlochHorowitzFormula]

structure ReducedOkuboFormulaModel where
  projectedA : Nat
  reportedA : Nat
  decouplingResidual : Nat
  effectiveHamiltonian : Nat
  printedEffectiveHamiltonian : Nat

def hasNamedOkuboDecoupling
    (model : ReducedOkuboFormulaModel) : Prop :=
  0 < model.projectedA ∧ 0 < model.printedEffectiveHamiltonian

def realizesPrintedOkuboEquations
    (model : ReducedOkuboFormulaModel) : Prop :=
  model.reportedA = model.projectedA ∧
    model.decouplingResidual = 0 ∧
      model.effectiveHamiltonian = model.printedEffectiveHamiltonian

def wrongPrintedOkuboFormula :
    ReducedOkuboFormulaModel where
  projectedA := 1
  reportedA := 0
  decouplingResidual := 1
  effectiveHamiltonian := 0
  printedEffectiveHamiltonian := 1

/-- A named unitary decoupling route does not supply the printed A-restriction,
projected decoupling equation, or effective-Hamiltonian formula. -/
theorem
    named_okubo_decoupling_does_not_supply_printed_equations_nine_a_ten_and_fourteen :
    hasNamedOkuboDecoupling wrongPrintedOkuboFormula ∧
      ¬realizesPrintedOkuboEquations wrongPrintedOkuboFormula := by
  simp [hasNamedOkuboDecoupling, realizesPrintedOkuboEquations,
    wrongPrintedOkuboFormula]

structure ReducedLeadingTwoNucleonPotentialModel where
  contactTerm : Int
  onePionExchangeTerm : Int
  reportedPotential : Int

def hasNamedLeadingTwoNucleonPotential
    (model : ReducedLeadingTwoNucleonPotentialModel) : Prop :=
  model.contactTerm ≠ 0 ∧ model.onePionExchangeTerm ≠ 0

def realizesPrintedLeadingPotentialEquationFourSixtyOne
    (model : ReducedLeadingTwoNucleonPotentialModel) : Prop :=
  model.reportedPotential =
    model.contactTerm - model.onePionExchangeTerm

def wrongPrintedLeadingTwoNucleonPotential :
    ReducedLeadingTwoNucleonPotentialModel where
  contactTerm := 2
  onePionExchangeTerm := 1
  reportedPotential := 0

/-- A named leading potential does not reconstruct the printed contact-minus-
one-pion-exchange topology. -/
theorem
    named_leading_two_nucleon_potential_does_not_supply_equation_four_sixty_one :
    hasNamedLeadingTwoNucleonPotential
        wrongPrintedLeadingTwoNucleonPotential ∧
      ¬realizesPrintedLeadingPotentialEquationFourSixtyOne
        wrongPrintedLeadingTwoNucleonPotential := by
  simp [hasNamedLeadingTwoNucleonPotential,
    realizesPrintedLeadingPotentialEquationFourSixtyOne,
    wrongPrintedLeadingTwoNucleonPotential]

structure ReducedUnitaryNuclearScopeModel where
  finitePotentialOrderValue : Nat
  reducibleIterationParameterValue : Int
  onShellRecoilValue : Int
  offShellIterationContributionValue : Int
  leadingThreeBodyContributionValue : Int
  higherThreeBodyContributionValue : Int
  projectedSectorCountValue : Nat
  decouplingResidualValue : Int
  effectiveHamiltonianResidualValue : Int

def HasPerturbativelyConstructedPotentialAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  0 < model.finitePotentialOrderValue

def HasPerturbativeFullDynamicsAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  -1 < model.reducibleIterationParameterValue ∧
    model.reducibleIterationParameterValue < 1

def HasVanishingOnShellRecoilAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  model.onShellRecoilValue = 0

def HasIrrelevantIterationAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  model.offShellIterationContributionValue = 0

def HasLeadingThreeBodyCancellationAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  model.leadingThreeBodyContributionValue = 0

def HasNoHigherThreeBodyContributionAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  model.higherThreeBodyContributionValue = 0

def HasProjectionDataAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  2 ≤ model.projectedSectorCountValue

def HasEnergyIndependentEffectiveHamiltonianAt
    (model : ReducedUnitaryNuclearScopeModel) : Prop :=
  model.decouplingResidualValue = 0 ∧
    model.effectiveHamiltonianResidualValue = 0

def reducedUnitaryNuclearScope : ReducedUnitaryNuclearScopeModel where
  finitePotentialOrderValue := 2
  reducibleIterationParameterValue := 1
  onShellRecoilValue := 0
  offShellIterationContributionValue := 1
  leadingThreeBodyContributionValue := 0
  higherThreeBodyContributionValue := 1
  projectedSectorCountValue := 2
  decouplingResidualValue := 1
  effectiveHamiltonianResidualValue := 1

theorem perturbative_potential_does_not_imply_perturbative_full_dynamics :
    HasPerturbativelyConstructedPotentialAt reducedUnitaryNuclearScope ∧
      ¬HasPerturbativeFullDynamicsAt reducedUnitaryNuclearScope := by
  simp [HasPerturbativelyConstructedPotentialAt,
    HasPerturbativeFullDynamicsAt, reducedUnitaryNuclearScope]

theorem on_shell_recoil_vanishing_does_not_imply_iteration_irrelevance :
    HasVanishingOnShellRecoilAt reducedUnitaryNuclearScope ∧
      ¬HasIrrelevantIterationAt reducedUnitaryNuclearScope := by
  simp [HasVanishingOnShellRecoilAt, HasIrrelevantIterationAt,
    reducedUnitaryNuclearScope]

theorem leading_three_body_cancellation_does_not_remove_all_higher_orders :
    HasLeadingThreeBodyCancellationAt reducedUnitaryNuclearScope ∧
      ¬HasNoHigherThreeBodyContributionAt reducedUnitaryNuclearScope := by
  simp [HasLeadingThreeBodyCancellationAt,
    HasNoHigherThreeBodyContributionAt, reducedUnitaryNuclearScope]

theorem energy_independent_effective_hamiltonian_is_not_just_projection_data :
    HasProjectionDataAt reducedUnitaryNuclearScope ∧
      ¬HasEnergyIndependentEffectiveHamiltonianAt
        reducedUnitaryNuclearScope := by
  simp [HasProjectionDataAt,
    HasEnergyIndependentEffectiveHamiltonianAt, reducedUnitaryNuclearScope]

end Countermodels

end ChiralNuclearFramework

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998
