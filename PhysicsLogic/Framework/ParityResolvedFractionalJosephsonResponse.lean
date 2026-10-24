import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Framework.BoundaryMajoranaMode
import Mathlib.Tactic.NormNum

/-!
# Parity-Resolved Fractional Josephson Response

Kitaev 2001 and Fu-Kane 2009 independently use the same narrow physical
inference. A superconducting junction has two physically distinct
fermion-parity sectors and a paper-local condition that retains the selected
sector during a phase protocol. Although the local junction description
returns after a `2pi` phase advance, a paper-local branch calculation
exchanges the two sectors. The selected sector returns only after a second
`2pi` advance, and a separate current calculation yields a `4pi`, rather than
`2pi`, fixed-sector Josephson response.

The generic route does not supply a Majorana chain, quantum-spin-Hall edge,
Bogoliubov-de Gennes Hamiltonian, protected level crossing, parity anomaly,
finite-size avoided crossing, switching rate, telegraph noise, material
candidate, or experimental realization. Source-grounded countermodels
separately retain Kitaev's finite-wire qualification and Fu-Kane's helical-edge
crossing, thermal switching, equilibrium current, noise, and gapped AC regimes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uJunction uSector uAdvance uRegime uTheory uWorld uDerivation

/-!
## Actual Parity Sectors Of A Majorana Pair

The same two operators define their occupation parity, effective coupling,
and spectral projectors. This finite algebra is used by Kitaev's end-mode
Hamiltonian and Fu-Kane's Andreev Hamiltonian. It does not establish locality,
a superconducting gap, a phase-cycle law, or conservation of a subsystem's
parity merely from conservation of the total parity.
-/

namespace FiniteMajoranaParity

noncomputable section

open FermionicModeAlgebra

universe uBasis

variable {Basis : Type uBasis} [Fintype Basis] [DecidableEq Basis]

structure Data (Basis : Type uBasis) where
  pair : MajoranaPair Basis
  splitting : Real

namespace Data

def positiveProjector (data : Data Basis) : Operator Basis :=
  (1 / 2 : Complex) • (1 + data.pair.parity)

def negativeProjector (data : Data Basis) : Operator Basis :=
  (1 / 2 : Complex) • (1 - data.pair.parity)

def hamiltonian (data : Data Basis) : Operator Basis :=
  data.pair.effectiveHamiltonian data.splitting

def ParityPreservingAt (data : Data Basis) (perturbation : Operator Basis) : Prop :=
  perturbation * data.pair.parity = data.pair.parity * perturbation

def NonvacuousEffectiveParityPairAt (data : Data Basis) : Prop :=
  data.pair.NonvacuousCanonicalMajoranaPairAt ∧
    data.positiveProjector ≠ 0 ∧ data.negativeProjector ≠ 0 ∧
      SelfConjugateAt data.hamiltonian ∧
        data.ParityPreservingAt data.hamiltonian ∧
          data.hamiltonian * data.positiveProjector =
            (-((data.splitting : Complex) / 2)) • data.positiveProjector ∧
          data.hamiltonian * data.negativeProjector =
            ((data.splitting : Complex) / 2) • data.negativeProjector

theorem actual_parity_projectors_sum_to_identity (data : Data Basis) :
    data.positiveProjector + data.negativeProjector = 1 := by
  ext row column
  simp only [positiveProjector, negativeProjector, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem actual_parity_action_on_its_projectors
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    data.pair.parity * data.positiveProjector = data.positiveProjector ∧
      data.pair.parity * data.negativeProjector = -data.negativeProjector := by
  have square := data.pair.actual_pair_parity_squares_to_identity pair.1
  constructor
  · simp [positiveProjector, mul_add, square, add_comm]
  · simp only [negativeProjector, Matrix.mul_smul, mul_sub, mul_one, square]
    ext row column
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring

theorem actual_parity_projectors_are_orthogonal_idempotents
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    data.positiveProjector * data.positiveProjector = data.positiveProjector ∧
      data.negativeProjector * data.negativeProjector = data.negativeProjector ∧
        data.positiveProjector * data.negativeProjector = 0 ∧
          data.negativeProjector * data.positiveProjector = 0 := by
  have action := data.actual_parity_action_on_its_projectors pair
  constructor
  · conv_lhs => lhs; rw [positiveProjector]
    simp only [Matrix.smul_mul, add_mul, one_mul, action.1]
    ext row column
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  constructor
  · conv_lhs => lhs; rw [negativeProjector]
    simp only [Matrix.smul_mul, sub_mul, one_mul, action.2]
    ext row column
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  constructor
  · conv_lhs => lhs; rw [positiveProjector]
    simp [add_mul, action.2]
  · conv_lhs => lhs; rw [negativeProjector]
    simp [sub_mul, action.1]

theorem actual_parity_projectors_are_self_conjugate
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    SelfConjugateAt data.positiveProjector ∧ SelfConjugateAt data.negativeProjector := by
  have parityAdjoint : star data.pair.parity = data.pair.parity :=
    data.pair.actual_pair_parity_is_self_conjugate pair.1
  constructor <;> simp [SelfConjugateAt, positiveProjector, negativeProjector, parityAdjoint]

theorem actual_majorana_exchanges_the_two_parity_projectors
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    data.pair.first * data.positiveProjector * data.pair.first = data.negativeProjector ∧
      data.pair.first * data.negativeProjector * data.pair.first = data.positiveProjector := by
  have firstSquare := pair.1.2.2.1
  have reverse := data.pair.canonical_pair_anticommutation_reverses_product pair.1
  have conjugated : data.pair.first * data.pair.parity * data.pair.first =
      -data.pair.parity := by
    simp only [MajoranaPair.parity, Matrix.smul_mul, Matrix.mul_smul]
    have product : data.pair.first * (data.pair.first * data.pair.second) *
        data.pair.first = -(data.pair.first * data.pair.second) := by
      rw [← mul_assoc, firstSquare, one_mul, reverse]
    rw [product]
    ext row column
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  constructor
  · simp only [positiveProjector, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul,
      mul_one, firstSquare, conjugated, negativeProjector]
    rfl
  · simp only [negativeProjector, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
      mul_one, firstSquare, conjugated, positiveProjector, sub_neg_eq_add]

theorem actual_parity_sectors_are_both_nonzero
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    data.positiveProjector ≠ 0 ∧ data.negativeProjector ≠ 0 := by
  have exchange := data.actual_majorana_exchanges_the_two_parity_projectors pair
  have total := data.actual_parity_projectors_sum_to_identity
  have identityNonzero : (1 : Operator Basis) ≠ 0 := by
    intro zero
    have firstSquare := pair.1.2.2.1
    have vanished : data.pair.first = 0 := by
      calc
        _ = data.pair.first * 1 := by simp
        _ = 0 := by rw [zero, mul_zero]
    exact pair.2.1 vanished
  constructor
  · intro zero
    have other : data.negativeProjector = 0 := by simpa [zero] using exchange.1.symm
    exact identityNonzero (by simpa [zero, other] using total.symm)
  · intro zero
    have other : data.positiveProjector = 0 := by simpa [zero] using exchange.2.symm
    exact identityNonzero (by simpa [zero, other] using total.symm)

omit [DecidableEq Basis] in
theorem actual_effective_hamiltonian_is_minus_half_splitting_times_parity
    (data : Data Basis) :
    data.hamiltonian = (-((data.splitting : Complex) / 2)) • data.pair.parity := by
  simp only [hamiltonian, MajoranaPair.effectiveHamiltonian, MajoranaPair.parity, smul_smul]
  congr 1
  ring

theorem canonical_majorana_pair_realizes_nonvacuous_effective_parity
    (data : Data Basis) (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    data.NonvacuousEffectiveParityPairAt := by
  have sectors := data.actual_parity_sectors_are_both_nonzero pair
  have action := data.actual_parity_action_on_its_projectors pair
  have parityAdjoint : star data.pair.parity = data.pair.parity :=
    data.pair.actual_pair_parity_is_self_conjugate pair.1
  refine ⟨pair, sectors.1, sectors.2, ?_, ?_, ?_, ?_⟩
  · rw [SelfConjugateAt, data.actual_effective_hamiltonian_is_minus_half_splitting_times_parity]
    simp [parityAdjoint]
  · exact sub_eq_zero.mp (data.pair.effective_pair_coupling_preserves_parity data.splitting)
  · rw [data.actual_effective_hamiltonian_is_minus_half_splitting_times_parity,
      Matrix.smul_mul, action.1]
  · rw [data.actual_effective_hamiltonian_is_minus_half_splitting_times_parity,
      Matrix.smul_mul, action.2]
    ext row column
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

theorem parity_preserving_perturbation_has_no_cross_sector_block
    (data : Data Basis) (actual : data.NonvacuousEffectiveParityPairAt)
    (perturbation : Operator Basis) (preserved : data.ParityPreservingAt perturbation) :
    data.positiveProjector * perturbation * data.negativeProjector = 0 ∧
      data.negativeProjector * perturbation * data.positiveProjector = 0 := by
  have square := data.pair.actual_pair_parity_squares_to_identity actual.1.1
  have commute : data.pair.parity * perturbation = perturbation * data.pair.parity :=
    preserved.symm
  have plusMinus : (1 + data.pair.parity) * perturbation * (1 - data.pair.parity) = 0 := by
    noncomm_ring [commute, square]
  have minusPlus : (1 - data.pair.parity) * perturbation * (1 + data.pair.parity) = 0 := by
    noncomm_ring [commute, square]
  constructor <;>
    simp [positiveProjector, negativeProjector, plusMinus, minusPlus]

end Data
end
end FiniteMajoranaParity

/-- Proof-free data selected by one parity-resolved Josephson argument. -/
structure ParityResolvedJosephsonModel
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  junction : Junction
  firstSector : Sector
  secondSector : Sector
  twoPiAdvance : Advance
  fourPiAdvance : Advance
  regime : Regime
  superconductingJunctionAt : Junction → Regime → Prop
  paritySectorOfAt : Sector → Junction → Regime → Prop
  sectorsPhysicallyDistinct : Sector → Sector → Prop
  sectorsHaveOppositeFermionParity : Sector → Sector → Prop
  branchRetentionConditionAt : Junction → Regime → Prop
  localJunctionDescriptionReturnsAfterAt :
    Junction → Advance → Regime → Prop
  phaseAdvanceExchangesSectorsAt :
    Junction → Advance → Sector → Sector → Regime → Prop
  phaseAdvanceReturnsSectorAt :
    Junction → Advance → Sector → Regime → Prop
  fixedSectorCurrentNotPeriodicUnderAt :
    Junction → Advance → Regime → Prop
  fixedSectorCurrentHasPeriodAt : Junction → Advance → Regime → Prop
  fractionalJosephsonEffectAt : Junction → Regime → Prop

/-- Typed parity-branch structure used by one selected Josephson route. -/
structure ParityResolvedBranchConstraint
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  junction : Junction
  firstSector : Sector
  secondSector : Sector
  twoPiAdvance : Advance
  fourPiAdvance : Advance
  regime : Regime

/-!
The source-sensitive constraint pairs the repeated parity-branch route with
one typed paper-local derivation. It stores neither a proof of that derivation
nor a completed branch, current, interpretation, or response.
-/
structure ParityResolvedBranchDerivationConstraint
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  branchConstraint :
    ParityResolvedBranchConstraint Junction Sector Advance Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The selected physical fractional-response phenomenon. -/
structure FractionalJosephsonResponsePhenomenon
    (Junction : Type uJunction)
    (Regime : Type uRegime) where
  junction : Junction
  regime : Regime

namespace ParityResolvedJosephsonModel

variable
  {Junction : Type uJunction}
  {Sector : Type uSector}
  {Advance : Type uAdvance}
  {Regime : Type uRegime}

/-- The complete selected branch-periodicity constraint as typed data. -/
def selectedParityResolvedBranchConstraint
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    ParityResolvedBranchConstraint Junction Sector Advance Regime where
  junction := model.junction
  firstSector := model.firstSector
  secondSector := model.secondSector
  twoPiAdvance := model.twoPiAdvance
  fourPiAdvance := model.fourPiAdvance
  regime := model.regime

def selectedParityResolvedBranchDerivationConstraint
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    ParityResolvedBranchDerivationConstraint
      Junction Sector Advance Regime Derivation where
  branchConstraint := model.selectedParityResolvedBranchConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected junction and regime whose fractional response is explained. -/
def selectedFractionalJosephsonResponsePhenomenon
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    FractionalJosephsonResponsePhenomenon Junction Regime where
  junction := model.junction
  regime := model.regime

end ParityResolvedJosephsonModel

/-- A theory using the selected parity-resolved junction model. -/
structure ParityResolvedJosephsonTheory
    (Theory : Type uTheory)
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  theory : Theory
  model : ParityResolvedJosephsonModel Junction Sector Advance Regime

/-- A represented physical junction kept distinct from model and theory. -/
structure ParityResolvedJosephsonWorld
    (World : Type uWorld)
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  world : World
  model : ParityResolvedJosephsonModel Junction Sector Advance Regime

/-- Exact claims retained by the repeated cross-paper inference. -/
inductive ParityResolvedJosephsonClaim where
  | selectedParityResolvedJosephsonSemantics
  | selectedJunctionSetup
  | twoParitySectorsSelected
  | branchRetentionCondition
  | branchEvolutionCalculation
  | localDescriptionTwoPiPeriodic
  | sectorsExchangeAfterTwoPi
  | sectorsReturnAfterFourPi
  | currentResponseCalculation
  | fixedSectorCurrentNotTwoPiPeriodic
  | fixedSectorCurrentFourPiPeriodic
  | fractionalJosephsonInterpretation
  | routeApplicable
  | establishedFractionalJosephsonResponse
  | nonvacuousFractionalJosephsonResponse
deriving DecidableEq, Repr

/--
Paper-local meanings of the neutral junction model and every retained claim.
Theory use and world representation remain explicit proposition-valued
bridges.
-/
structure ParityResolvedJosephsonInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  theoryUsesParityResolvedJosephsonModel :
    Theory →
      ParityResolvedJosephsonModel Junction Sector Advance Regime →
      Prop
  parityResolvedJosephsonModelRepresentsWorld :
    ParityResolvedJosephsonModel Junction Sector Advance Regime →
      World → Prop
  theoryClaim :
    Theory →
      ParityResolvedJosephsonModel Junction Sector Advance Regime →
      ParityResolvedJosephsonClaim → Prop
  physicalClaim :
    World →
      ParityResolvedJosephsonModel Junction Sector Advance Regime →
      ParityResolvedJosephsonClaim → Prop

/--
Neutral semantics for the repeated parity-resolved phase-response route.
The mechanism retaining the selected branch is deliberately paper-local:
Kitaev uses localization of the transported quasiparticle, whereas Fu-Kane
uses local fermion-parity conservation.
-/
structure ParityResolvedFractionalJosephsonContext
    (Junction : Type uJunction)
    (Sector : Type uSector)
    (Advance : Type uAdvance)
    (Regime : Type uRegime) where
  selectedJunction : Junction
  selectedFirstSector : Sector
  selectedSecondSector : Sector
  selectedTwoPiAdvance : Advance
  selectedFourPiAdvance : Advance
  selectedRegime : Regime
  superconductingJunctionAt : Junction → Regime → Prop
  paritySectorOfAt : Sector → Junction → Regime → Prop
  sectorsPhysicallyDistinct : Sector → Sector → Prop
  sectorsHaveOppositeFermionParity : Sector → Sector → Prop
  branchRetentionConditionAt : Junction → Regime → Prop
  localJunctionDescriptionReturnsAfterAt :
    Junction → Advance → Regime → Prop
  phaseAdvanceExchangesSectorsAt :
    Junction → Advance → Sector → Sector → Regime → Prop
  phaseAdvanceReturnsSectorAt :
    Junction → Advance → Sector → Regime → Prop
  fixedSectorCurrentNotPeriodicUnderAt :
    Junction → Advance → Regime → Prop
  fixedSectorCurrentHasPeriodAt :
    Junction → Advance → Regime → Prop
  fractionalJosephsonEffectAt : Junction → Regime → Prop

namespace ParityResolvedFractionalJosephsonContext

variable
  {Junction : Type uJunction}
  {Sector : Type uSector}
  {Advance : Type uAdvance}
  {Regime : Type uRegime}
  (context :
    ParityResolvedFractionalJosephsonContext
      Junction Sector Advance Regime)

def modelAt
    (junction : Junction)
    (firstSector secondSector : Sector)
    (twoPiAdvance fourPiAdvance : Advance)
    (regime : Regime) :
    ParityResolvedJosephsonModel Junction Sector Advance Regime where
  junction := junction
  firstSector := firstSector
  secondSector := secondSector
  twoPiAdvance := twoPiAdvance
  fourPiAdvance := fourPiAdvance
  regime := regime
  superconductingJunctionAt := context.superconductingJunctionAt
  paritySectorOfAt := context.paritySectorOfAt
  sectorsPhysicallyDistinct := context.sectorsPhysicallyDistinct
  sectorsHaveOppositeFermionParity :=
    context.sectorsHaveOppositeFermionParity
  branchRetentionConditionAt := context.branchRetentionConditionAt
  localJunctionDescriptionReturnsAfterAt :=
    context.localJunctionDescriptionReturnsAfterAt
  phaseAdvanceExchangesSectorsAt := context.phaseAdvanceExchangesSectorsAt
  phaseAdvanceReturnsSectorAt := context.phaseAdvanceReturnsSectorAt
  fixedSectorCurrentNotPeriodicUnderAt :=
    context.fixedSectorCurrentNotPeriodicUnderAt
  fixedSectorCurrentHasPeriodAt := context.fixedSectorCurrentHasPeriodAt
  fractionalJosephsonEffectAt := context.fractionalJosephsonEffectAt

/-- The unique model fixed by the context's six selected indices. -/
def selectedModel :
    ParityResolvedJosephsonModel Junction Sector Advance Regime :=
  context.modelAt context.selectedJunction context.selectedFirstSector
    context.selectedSecondSector context.selectedTwoPiAdvance
      context.selectedFourPiAdvance context.selectedRegime

/-- Exact equality with the context-owned selected model. -/
def SelectedParityResolvedJosephsonSemanticsAt
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  model = context.selectedModel

def SelectedJunctionSetupAt
    (_context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  model.superconductingJunctionAt model.junction model.regime ∧
    model.paritySectorOfAt model.firstSector model.junction model.regime ∧
      model.paritySectorOfAt model.secondSector model.junction model.regime ∧
        model.sectorsPhysicallyDistinct model.firstSector model.secondSector ∧
          model.sectorsHaveOppositeFermionParity
              model.firstSector model.secondSector ∧
            model.branchRetentionConditionAt model.junction model.regime

/-- Exact selected semantics together with the inhabited junction setup. -/
def SelectedParityResolvedJosephsonSetupAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedParityResolvedJosephsonSemanticsAt model ∧
    context.SelectedJunctionSetupAt model

/--
Exact output required from the paper-local phase-branch calculation. The local
description is `2pi` periodic even though the selected parity sector is not.
-/
def BranchEvolutionCalculationAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedJunctionSetupAt model →
    model.localJunctionDescriptionReturnsAfterAt
        model.junction model.twoPiAdvance model.regime ∧
      model.phaseAdvanceExchangesSectorsAt
          model.junction model.twoPiAdvance
            model.firstSector model.secondSector model.regime ∧
        model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.firstSector model.regime ∧
          model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.secondSector model.regime

/--
The response calculation is separate from branch evolution. It must establish
both failure of `2pi` periodicity and return after `4pi` for the selected
parity-resolved current.
-/
def CurrentResponseCalculationAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedJunctionSetupAt model →
    context.BranchEvolutionCalculationAt model →
      model.fixedSectorCurrentNotPeriodicUnderAt
          model.junction model.twoPiAdvance model.regime ∧
        model.fixedSectorCurrentHasPeriodAt
          model.junction model.fourPiAdvance model.regime

/-- Paper-local physical interpretation of the calculated branch response. -/
def FractionalJosephsonInterpretationAt
    (_context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  model.fixedSectorCurrentNotPeriodicUnderAt
      model.junction model.twoPiAdvance model.regime →
    model.fixedSectorCurrentHasPeriodAt
        model.junction model.fourPiAdvance model.regime →
      model.fractionalJosephsonEffectAt model.junction model.regime

def TechnicalRouteApplicableAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedJunctionSetupAt model ∧
    context.BranchEvolutionCalculationAt model ∧
      context.CurrentResponseCalculationAt model ∧
        context.FractionalJosephsonInterpretationAt model

/--
Direct physical content of one completed parity-resolved fractional Josephson
response. It drops exact context equality while retaining the actual junction
setup and every consumed `2pi`/`4pi` output at one model. The implication-
valued branch, current, and interpretation contracts are reconstructed.
-/
def NonvacuousParityResolvedFractionalJosephsonResponseAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedJunctionSetupAt model ∧
    model.localJunctionDescriptionReturnsAfterAt
        model.junction model.twoPiAdvance model.regime ∧
      model.phaseAdvanceExchangesSectorsAt
          model.junction model.twoPiAdvance
            model.firstSector model.secondSector model.regime ∧
        model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.firstSector model.regime ∧
          model.phaseAdvanceReturnsSectorAt
              model.junction model.fourPiAdvance
                model.secondSector model.regime ∧
            model.fixedSectorCurrentNotPeriodicUnderAt
                model.junction model.twoPiAdvance model.regime ∧
              model.fixedSectorCurrentHasPeriodAt
                  model.junction model.fourPiAdvance model.regime ∧
                model.fractionalJosephsonEffectAt
                  model.junction model.regime

def ParityResolvedFractionalJosephsonRouteApplicableAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedParityResolvedJosephsonSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

/-- Output-led established response at the exact selected junction setup. -/
def EstablishedParityResolvedFractionalJosephsonResponseAt
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.SelectedParityResolvedJosephsonSetupAt model ∧
    model.localJunctionDescriptionReturnsAfterAt
        model.junction model.twoPiAdvance model.regime ∧
      model.phaseAdvanceExchangesSectorsAt
          model.junction model.twoPiAdvance
            model.firstSector model.secondSector model.regime ∧
        model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.firstSector model.regime ∧
          model.phaseAdvanceReturnsSectorAt
              model.junction model.fourPiAdvance
                model.secondSector model.regime ∧
            model.fixedSectorCurrentNotPeriodicUnderAt
                model.junction model.twoPiAdvance model.regime ∧
              model.fixedSectorCurrentHasPeriodAt
                  model.junction model.fourPiAdvance model.regime ∧
                model.fractionalJosephsonEffectAt
                  model.junction model.regime

/--
Structural-explanation semantics for the complete parity-resolved response
route. A candidate satisfies the typed branch constraint only when the exact
selected junction setup, branch evolution, current-period calculation, and
fractional-effect interpretation are all applicable.
-/
def toStructuralExplanationContext
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    StructuralExplanationContext
      (ParityResolvedJosephsonModel Junction Sector Advance Regime)
      (ParityResolvedBranchConstraint Junction Sector Advance Regime)
      (FractionalJosephsonResponsePhenomenon Junction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedParityResolvedBranchConstraint ∧
        regime = model.regime ∧
          context.ParityResolvedFractionalJosephsonRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFractionalJosephsonResponsePhenomenon ∧
        regime = model.regime ∧
          candidate.fractionalJosephsonEffectAt phenomenon.junction regime

/-- The complete parity-branch route structurally explains its response. -/
def DirectStructuralFractionalJosephsonExplanationAt
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFractionalJosephsonResponsePhenomenon model.regime

/-!
Source-sensitive structural semantics retain the same model, regime, and
fractional-response phenomenon. Constraint satisfaction additionally requires
the selected paper-local derivation relation, so a completed common response
cannot identify whether it came from Kitaev's Majorana-wire phase cycle or
Fu-Kane's Andreev-spectrum parity anomaly.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (ParityResolvedJosephsonModel Junction Sector Advance Regime)
      (ParityResolvedBranchDerivationConstraint
        Junction Sector Advance Regime Derivation)
      (FractionalJosephsonResponsePhenomenon Junction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedParityResolvedBranchDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.ParityResolvedFractionalJosephsonRouteApplicableAt
              candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFractionalJosephsonResponsePhenomenon ∧
        regime = model.regime ∧
          candidate.fractionalJosephsonEffectAt phenomenon.junction regime

def DirectSourceStructuralFractionalJosephsonExplanationAt
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFractionalJosephsonResponsePhenomenon model.regime

theorem established_response_iff_selected_setup_and_outputs
    (context :
      ParityResolvedFractionalJosephsonContext
        Junction Sector Advance Regime)
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime} :
    context.EstablishedParityResolvedFractionalJosephsonResponseAt model ↔
      context.SelectedParityResolvedJosephsonSetupAt model ∧
        model.localJunctionDescriptionReturnsAfterAt
            model.junction model.twoPiAdvance model.regime ∧
          model.phaseAdvanceExchangesSectorsAt
              model.junction model.twoPiAdvance
                model.firstSector model.secondSector model.regime ∧
            model.phaseAdvanceReturnsSectorAt
                model.junction model.fourPiAdvance
                  model.firstSector model.regime ∧
              model.phaseAdvanceReturnsSectorAt
                  model.junction model.fourPiAdvance
                    model.secondSector model.regime ∧
                model.fixedSectorCurrentNotPeriodicUnderAt
                    model.junction model.twoPiAdvance model.regime ∧
                  model.fixedSectorCurrentHasPeriodAt
                      model.junction model.fourPiAdvance model.regime ∧
                    model.fractionalJosephsonEffectAt
                      model.junction model.regime := by
  rfl

theorem setup_and_calculations_make_route_applicable
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime)
    (selected :
      context.SelectedParityResolvedJosephsonSemanticsAt model)
    (setup : context.SelectedJunctionSetupAt model)
    (branch : context.BranchEvolutionCalculationAt model)
    (current : context.CurrentResponseCalculationAt model)
    (interpretation : context.FractionalJosephsonInterpretationAt model) :
    context.ParityResolvedFractionalJosephsonRouteApplicableAt model :=
  ⟨selected, setup, branch, current, interpretation⟩

theorem applicable_route_establishes_parity_resolved_fractional_response
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (applicable :
      context.ParityResolvedFractionalJosephsonRouteApplicableAt model) :
    context.EstablishedParityResolvedFractionalJosephsonResponseAt model := by
  rcases applicable with
    ⟨selected, setup, branch, current, interpretation⟩
  rcases branch setup with
    ⟨localTwoPi, exchange, firstReturn, secondReturn⟩
  rcases current setup branch with ⟨notTwoPi, fourPi⟩
  have fractional := interpretation notTwoPi fourPi
  exact
    ⟨⟨selected, setup⟩,
      localTwoPi, exchange, firstReturn, secondReturn,
      notTwoPi, fourPi, fractional⟩

theorem established_response_reconstructs_complete_route
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    context.ParityResolvedFractionalJosephsonRouteApplicableAt model :=
  ⟨established.1.1,
    established.1.2,
    (fun _setup =>
      ⟨established.2.1, established.2.2.1,
        established.2.2.2.1, established.2.2.2.2.1⟩),
    (fun _setup _branch =>
      ⟨established.2.2.2.2.2.1,
        established.2.2.2.2.2.2.1⟩),
    (fun _notTwoPi _fourPi => established.2.2.2.2.2.2.2)⟩

/--
After the implication-valued branch/current calculations are consumed, an
established response exposes the complete direct model-native endpoint.
-/
theorem
    established_response_exhibits_nonvacuous_fractional_josephson_response
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    context.NonvacuousParityResolvedFractionalJosephsonResponseAt model :=
  ⟨established.1.2, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1, established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem established_response_exposes_selected_semantics
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    context.SelectedParityResolvedJosephsonSemanticsAt model :=
  established.1.1

theorem established_response_exposes_complete_route
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    context.ParityResolvedFractionalJosephsonRouteApplicableAt model :=
  context.established_response_reconstructs_complete_route established

theorem established_response_exposes_branch_evolution
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    model.localJunctionDescriptionReturnsAfterAt
        model.junction model.twoPiAdvance model.regime ∧
      model.phaseAdvanceExchangesSectorsAt
          model.junction model.twoPiAdvance
            model.firstSector model.secondSector model.regime ∧
        model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.firstSector model.regime ∧
          model.phaseAdvanceReturnsSectorAt
            model.junction model.fourPiAdvance
              model.secondSector model.regime :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_response_exposes_fractional_current
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    model.fixedSectorCurrentNotPeriodicUnderAt
        model.junction model.twoPiAdvance model.regime ∧
      model.fixedSectorCurrentHasPeriodAt
          model.junction model.fourPiAdvance model.regime ∧
        model.fractionalJosephsonEffectAt model.junction model.regime :=
  ⟨established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

/--
The full selected parity-branch route is a satisfied structural constraint
that necessitates the selected fractional Josephson response. Neither the
parity labels nor the current period alone supplies this explanation.
-/
theorem applicable_route_realizes_structural_fractional_josephson_explanation
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (applicable :
      context.ParityResolvedFractionalJosephsonRouteApplicableAt model) :
    context.DirectStructuralFractionalJosephsonExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedParityResolvedBranchConstraint
        model.selectedFractionalJosephsonResponsePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have established :=
      context
        |>.applicable_route_establishes_parity_resolved_fractional_response
          candidateRoute
    exact
      ⟨rfl, rfl, rfl,
        (context.established_response_exposes_fractional_current
          established).2.2⟩

theorem
    source_derivation_and_applicable_route_realize_source_structural_fractional_josephson_explanation
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.ParityResolvedFractionalJosephsonRouteApplicableAt model) :
    context.DirectSourceStructuralFractionalJosephsonExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedParityResolvedBranchDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFractionalJosephsonResponsePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    have established :=
      context
        |>.applicable_route_establishes_parity_resolved_fractional_response
          candidateRoute
    exact
      ⟨rfl, rfl, rfl,
        (context.established_response_exposes_fractional_current
          established).2.2⟩

theorem
    source_structural_fractional_josephson_explanation_exposes_derivation
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFractionalJosephsonExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem
    source_structural_fractional_josephson_explanation_entails_ordinary_explanation
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFractionalJosephsonExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFractionalJosephsonExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_fractional_josephson_explanation
        satisfied.2.2.2.2

/-- An established response reconstructs the route and its explanation. -/
theorem established_response_realizes_structural_fractional_josephson_explanation
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    context.DirectStructuralFractionalJosephsonExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_fractional_josephson_explanation
      (context.established_response_reconstructs_complete_route established)

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    ParityResolvedJosephsonTheory
      Theory Junction Sector Advance Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    ParityResolvedJosephsonWorld
      World Junction Sector Advance Regime :=
  ⟨world, model⟩

def ClaimHoldsAt
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) :
    ParityResolvedJosephsonClaim → Prop
  | .selectedParityResolvedJosephsonSemantics =>
      context.SelectedParityResolvedJosephsonSemanticsAt model
  | .selectedJunctionSetup => context.SelectedJunctionSetupAt model
  | .twoParitySectorsSelected =>
      model.paritySectorOfAt
          model.firstSector model.junction model.regime ∧
        model.paritySectorOfAt
            model.secondSector model.junction model.regime ∧
          model.sectorsPhysicallyDistinct
              model.firstSector model.secondSector ∧
            model.sectorsHaveOppositeFermionParity
              model.firstSector model.secondSector
  | .branchRetentionCondition =>
      model.branchRetentionConditionAt model.junction model.regime
  | .branchEvolutionCalculation =>
      context.BranchEvolutionCalculationAt model
  | .localDescriptionTwoPiPeriodic =>
      model.localJunctionDescriptionReturnsAfterAt
        model.junction model.twoPiAdvance model.regime
  | .sectorsExchangeAfterTwoPi =>
      model.phaseAdvanceExchangesSectorsAt
        model.junction model.twoPiAdvance
          model.firstSector model.secondSector model.regime
  | .sectorsReturnAfterFourPi =>
      model.phaseAdvanceReturnsSectorAt
          model.junction model.fourPiAdvance
            model.firstSector model.regime ∧
        model.phaseAdvanceReturnsSectorAt
          model.junction model.fourPiAdvance
            model.secondSector model.regime
  | .currentResponseCalculation =>
      context.CurrentResponseCalculationAt model
  | .fixedSectorCurrentNotTwoPiPeriodic =>
      model.fixedSectorCurrentNotPeriodicUnderAt
        model.junction model.twoPiAdvance model.regime
  | .fixedSectorCurrentFourPiPeriodic =>
      model.fixedSectorCurrentHasPeriodAt
        model.junction model.fourPiAdvance model.regime
  | .fractionalJosephsonInterpretation =>
      context.FractionalJosephsonInterpretationAt model
  | .routeApplicable =>
      context.ParityResolvedFractionalJosephsonRouteApplicableAt model
  | .establishedFractionalJosephsonResponse =>
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model
  | .nonvacuousFractionalJosephsonResponse =>
      context.NonvacuousParityResolvedFractionalJosephsonResponseAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime) :
    TheoryModelContext
      (ParityResolvedJosephsonWorld
        World Junction Sector Advance Regime)
      (ParityResolvedJosephsonTheory
        Theory Junction Sector Advance Regime)
      (ParityResolvedJosephsonModel
        Junction Sector Advance Regime)
      ParityResolvedJosephsonClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedParityResolvedJosephsonSetupAt model ∧
        interpretation.theoryUsesParityResolvedJosephsonModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedParityResolvedJosephsonSetupAt model ∧
        interpretation.parityResolvedJosephsonModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedParityResolvedJosephsonSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesParityResolvedJosephsonModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.parityResolvedJosephsonModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

theorem established_response_realizes_every_shared_claim
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedParityResolvedJosephsonSemantics => exact established.1.1
  | selectedJunctionSetup => exact established.1.2
  | twoParitySectorsSelected =>
      exact
        ⟨established.1.2.2.1, established.1.2.2.2.1,
          established.1.2.2.2.2.1,
          established.1.2.2.2.2.2.1⟩
  | branchRetentionCondition => exact established.1.2.2.2.2.2.2
  | branchEvolutionCalculation =>
      exact (context.established_response_reconstructs_complete_route
        established).2.2.1
  | localDescriptionTwoPiPeriodic => exact established.2.1
  | sectorsExchangeAfterTwoPi => exact established.2.2.1
  | sectorsReturnAfterFourPi =>
      exact ⟨established.2.2.2.1, established.2.2.2.2.1⟩
  | currentResponseCalculation =>
      exact (context.established_response_reconstructs_complete_route
        established).2.2.2.1
  | fixedSectorCurrentNotTwoPiPeriodic =>
      exact established.2.2.2.2.2.1
  | fixedSectorCurrentFourPiPeriodic =>
      exact established.2.2.2.2.2.2.1
  | fractionalJosephsonInterpretation =>
      exact (context.established_response_reconstructs_complete_route
        established).2.2.2.2
  | routeApplicable =>
      exact context.established_response_reconstructs_complete_route established
  | establishedFractionalJosephsonResponse => exact established
  | nonvacuousFractionalJosephsonResponse =>
      exact
        context
          |>.established_response_exhibits_nonvacuous_fractional_josephson_response
            established

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    (theory : Theory)
    (world : World)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

/--
Ground the exact selected, inhabited junction setup using theory use, world
representation, and conditional claim transfers. Branch/current calculations,
their outputs, the interpretation, and the established response are absent.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (setup :
      context.SelectedParityResolvedJosephsonSetupAt model)
    (theoryUse :
      interpretation.theoryUsesParityResolvedJosephsonModel theory model)
    (worldRepresentation :
      interpretation.parityResolvedJosephsonModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_junction_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedParityResolvedJosephsonSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    (theory : Theory)
    (world : World)
    (model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime) : Prop :=
  context.EstablishedParityResolvedFractionalJosephsonResponseAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem established_response_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (established :
      context.EstablishedParityResolvedFractionalJosephsonResponseAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_response_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime}
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (grounded :
      context.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
        interpretation theory world model) :
    context.ParityResolvedFractionalJosephsonRouteApplicableAt model :=
  context.established_response_reconstructs_complete_route grounded.1

theorem grounded_response_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime}
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (grounded :
      context.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_response_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParityResolvedJosephsonInterpretation
        Theory World Junction Sector Advance Regime)
    {theory : Theory} {world : World}
    {model :
      ParityResolvedJosephsonModel Junction Sector Advance Regime}
    (grounded :
      context.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_response_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

inductive TestJunction where
  | selected
deriving DecidableEq

inductive TestSector where
  | even
  | odd
deriving DecidableEq

inductive TestAdvance where
  | twoPi
  | fourPi
deriving DecidableEq

inductive TestRegime where
  | selected
deriving DecidableEq

def setupWithoutBranchEvolution :
    ParityResolvedFractionalJosephsonContext
      TestJunction TestSector TestAdvance TestRegime where
  selectedJunction := .selected
  selectedFirstSector := .even
  selectedSecondSector := .odd
  selectedTwoPiAdvance := .twoPi
  selectedFourPiAdvance := .fourPi
  selectedRegime := .selected
  superconductingJunctionAt := fun _ _ => True
  paritySectorOfAt := fun _ _ _ => True
  sectorsPhysicallyDistinct := fun first second => first ≠ second
  sectorsHaveOppositeFermionParity := fun first second => first ≠ second
  branchRetentionConditionAt := fun _ _ => True
  localJunctionDescriptionReturnsAfterAt := fun _ _ _ => True
  phaseAdvanceExchangesSectorsAt := fun _ advance first second _ =>
    advance = .fourPi ∧ first = .even ∧ second = .odd
  phaseAdvanceReturnsSectorAt := fun _ _ _ _ => False
  fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => False
  fixedSectorCurrentHasPeriodAt := fun _ _ _ => False
  fractionalJosephsonEffectAt := fun _ _ => False

def setupWithoutBranchEvolutionModel :
    ParityResolvedJosephsonModel
      TestJunction TestSector TestAdvance TestRegime :=
  setupWithoutBranchEvolution.selectedModel

def outputsWithoutSetupContext :
    ParityResolvedFractionalJosephsonContext
      TestJunction TestSector TestAdvance TestRegime :=
  { setupWithoutBranchEvolution with
      superconductingJunctionAt := fun _ _ => False
      localJunctionDescriptionReturnsAfterAt := fun _ _ _ => True
      phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => True
      phaseAdvanceReturnsSectorAt := fun _ _ _ _ => True
      fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => True
      fixedSectorCurrentHasPeriodAt := fun _ _ _ => True
      fractionalJosephsonEffectAt := fun _ _ => True }

def outputsWithoutSetupModel :
    ParityResolvedJosephsonModel
      TestJunction TestSector TestAdvance TestRegime :=
  outputsWithoutSetupContext.selectedModel

/--
The branch, current, and interpretation contracts are implication-valued.
They can all hold with no superconducting junction setup, but the direct
response endpoint still fails.
-/
theorem
    implication_valued_fractional_josephson_contracts_without_setup_are_not_directly_nonvacuous :
    outputsWithoutSetupContext.BranchEvolutionCalculationAt
        outputsWithoutSetupModel ∧
      outputsWithoutSetupContext.CurrentResponseCalculationAt
          outputsWithoutSetupModel ∧
        outputsWithoutSetupContext.FractionalJosephsonInterpretationAt
            outputsWithoutSetupModel ∧
          ¬(outputsWithoutSetupContext
            |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
              outputsWithoutSetupModel) := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    setupWithoutBranchEvolution, selectedModel, modelAt,
    SelectedJunctionSetupAt, BranchEvolutionCalculationAt,
    CurrentResponseCalculationAt, FractionalJosephsonInterpretationAt,
    NonvacuousParityResolvedFractionalJosephsonResponseAt]

theorem two_parity_sectors_and_retention_do_not_supply_branch_evolution :
    setupWithoutBranchEvolution.SelectedJunctionSetupAt
        setupWithoutBranchEvolutionModel ∧
      ¬setupWithoutBranchEvolutionModel.phaseAdvanceExchangesSectorsAt
        .selected .twoPi .even .odd .selected := by
  exact
    ⟨⟨trivial, trivial, trivial,
      by
        show TestSector.even ≠ TestSector.odd
        decide,
      by
        show TestSector.even ≠ TestSector.odd
        decide,
      trivial⟩,
      fun exchange => TestAdvance.noConfusion exchange.1⟩

def branchEvolutionWithoutCurrent :
    ParityResolvedFractionalJosephsonContext
      TestJunction TestSector TestAdvance TestRegime where
  selectedJunction := .selected
  selectedFirstSector := .even
  selectedSecondSector := .odd
  selectedTwoPiAdvance := .twoPi
  selectedFourPiAdvance := .fourPi
  selectedRegime := .selected
  superconductingJunctionAt := fun _ _ => True
  paritySectorOfAt := fun _ _ _ => True
  sectorsPhysicallyDistinct := fun first second => first ≠ second
  sectorsHaveOppositeFermionParity := fun first second => first ≠ second
  branchRetentionConditionAt := fun _ _ => True
  localJunctionDescriptionReturnsAfterAt := fun _ _ _ => True
  phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => True
  phaseAdvanceReturnsSectorAt := fun _ _ _ _ => True
  fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => False
  fixedSectorCurrentHasPeriodAt := fun _ advance _ => advance = .twoPi
  fractionalJosephsonEffectAt := fun _ _ => False

def branchEvolutionWithoutCurrentModel :
    ParityResolvedJosephsonModel
      TestJunction TestSector TestAdvance TestRegime :=
  branchEvolutionWithoutCurrent.selectedModel

theorem branch_exchange_without_current_calculation_does_not_establish_response :
    branchEvolutionWithoutCurrent.BranchEvolutionCalculationAt
        branchEvolutionWithoutCurrentModel ∧
      ¬branchEvolutionWithoutCurrentModel.fixedSectorCurrentHasPeriodAt
        .selected .fourPi .selected := by
  constructor
  · intro _
    exact ⟨trivial, trivial, trivial, trivial⟩
  · exact fun periodic => TestAdvance.noConfusion periodic

theorem
    branch_evolution_without_current_response_is_not_structural_fractional_josephson_explanation :
    branchEvolutionWithoutCurrent.BranchEvolutionCalculationAt
        branchEvolutionWithoutCurrentModel ∧
      ¬branchEvolutionWithoutCurrent.DirectStructuralFractionalJosephsonExplanationAt
        branchEvolutionWithoutCurrentModel := by
  constructor
  · intro _setup
    exact ⟨trivial, trivial, trivial, trivial⟩
  · intro explanation
    have obtains :=
      structural_explanation_entails_explained_phenomenon
        (branchEvolutionWithoutCurrent.toStructuralExplanationContext
          branchEvolutionWithoutCurrentModel)
        branchEvolutionWithoutCurrentModel
        branchEvolutionWithoutCurrentModel.selectedFractionalJosephsonResponsePhenomenon
        branchEvolutionWithoutCurrentModel.regime explanation
    exact obtains.2.2.2

def completedContext :
    ParityResolvedFractionalJosephsonContext
      TestJunction TestSector TestAdvance TestRegime where
  selectedJunction := .selected
  selectedFirstSector := .even
  selectedSecondSector := .odd
  selectedTwoPiAdvance := .twoPi
  selectedFourPiAdvance := .fourPi
  selectedRegime := .selected
  superconductingJunctionAt := fun _ _ => True
  paritySectorOfAt := fun _ _ _ => True
  sectorsPhysicallyDistinct := fun first second => first ≠ second
  sectorsHaveOppositeFermionParity := fun first second => first ≠ second
  branchRetentionConditionAt := fun _ _ => True
  localJunctionDescriptionReturnsAfterAt := fun _ _ _ => True
  phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => True
  phaseAdvanceReturnsSectorAt := fun _ _ _ _ => True
  fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => True
  fixedSectorCurrentHasPeriodAt := fun _ _ _ => True
  fractionalJosephsonEffectAt := fun _ _ => True

def completedModel :
    ParityResolvedJosephsonModel
      TestJunction TestSector TestAdvance TestRegime :=
  completedContext.selectedModel

def currentResponseWithoutInterpretation :
    ParityResolvedFractionalJosephsonContext
      TestJunction TestSector TestAdvance TestRegime :=
  { completedContext with
      fractionalJosephsonEffectAt := fun _ _ => False }

def currentResponseWithoutInterpretationModel :
    ParityResolvedJosephsonModel
      TestJunction TestSector TestAdvance TestRegime :=
  currentResponseWithoutInterpretation.selectedModel

theorem
    current_response_without_fractional_interpretation_is_not_structural_fractional_josephson_explanation :
    currentResponseWithoutInterpretation.BranchEvolutionCalculationAt
        currentResponseWithoutInterpretationModel ∧
      currentResponseWithoutInterpretation.CurrentResponseCalculationAt
          currentResponseWithoutInterpretationModel ∧
        ¬currentResponseWithoutInterpretation.FractionalJosephsonInterpretationAt
            currentResponseWithoutInterpretationModel ∧
          ¬currentResponseWithoutInterpretation.DirectStructuralFractionalJosephsonExplanationAt
            currentResponseWithoutInterpretationModel := by
  have branch :
      currentResponseWithoutInterpretation.BranchEvolutionCalculationAt
        currentResponseWithoutInterpretationModel := by
    intro _setup
    exact ⟨trivial, trivial, trivial, trivial⟩
  have current :
      currentResponseWithoutInterpretation.CurrentResponseCalculationAt
        currentResponseWithoutInterpretationModel := by
    intro _setup _branch
    exact ⟨trivial, trivial⟩
  have noInterpretation :
      ¬currentResponseWithoutInterpretation.FractionalJosephsonInterpretationAt
        currentResponseWithoutInterpretationModel := by
    intro interpretation
    exact interpretation trivial trivial
  refine ⟨branch, current, noInterpretation, ?_⟩
  intro explanation
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (currentResponseWithoutInterpretation.toStructuralExplanationContext
        currentResponseWithoutInterpretationModel)
      currentResponseWithoutInterpretationModel
      currentResponseWithoutInterpretationModel.selectedFractionalJosephsonResponsePhenomenon
      currentResponseWithoutInterpretationModel.regime explanation
  exact obtains.2.2.2

theorem a_two_pi_periodic_local_description_can_have_a_four_pi_branch_response :
    completedModel.localJunctionDescriptionReturnsAfterAt
        .selected .twoPi .selected ∧
      completedModel.fixedSectorCurrentNotPeriodicUnderAt
        .selected .twoPi .selected ∧
        completedModel.fixedSectorCurrentHasPeriodAt
          .selected .fourPi .selected :=
  ⟨trivial, trivial, trivial⟩

def rejectingInterpretation :
    ParityResolvedJosephsonInterpretation
      Unit Unit TestJunction TestSector TestAdvance TestRegime where
  theoryUsesParityResolvedJosephsonModel := fun _ _ => False
  parityResolvedJosephsonModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_response_route_does_not_supply_grounding :
    completedContext.EstablishedParityResolvedFractionalJosephsonResponseAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  have setup :
      completedContext.SelectedJunctionSetupAt
        completedModel :=
    ⟨trivial, trivial, trivial,
      by
        show TestSector.even ≠ TestSector.odd
        decide,
      by
        show TestSector.even ≠ TestSector.odd
        decide,
      trivial⟩
  have branch :
      completedContext.BranchEvolutionCalculationAt
        completedModel := by
    intro _
    exact ⟨trivial, trivial, trivial, trivial⟩
  have current :
      completedContext.CurrentResponseCalculationAt
        completedModel := by
    intro _ _
    exact ⟨trivial, trivial⟩
  have interpretation :
      completedContext.FractionalJosephsonInterpretationAt
        completedModel := by
    intro _ _
    trivial
  have established :=
    completedContext
      |>.applicable_route_establishes_parity_resolved_fractional_response
        (completedContext.setup_and_calculations_make_route_applicable
          completedModel rfl setup branch current interpretation)
  constructor
  · exact established
  · intro grounding
    exact grounding.1.1.2.2

theorem
    completed_response_exhibits_nonvacuous_fractional_josephson_response :
    completedContext.NonvacuousParityResolvedFractionalJosephsonResponseAt
      completedModel :=
  completedContext
    |>.established_response_exhibits_nonvacuous_fractional_josephson_response
      completed_response_route_does_not_supply_grounding.1

theorem
    completed_response_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedParityResolvedFractionalJosephsonResponseAt
        completedModel ∧
      completedContext.DirectStructuralFractionalJosephsonExplanationAt
          completedModel ∧
        ¬completedContext.DirectSourceStructuralFractionalJosephsonExplanationAt
          completedModel false (fun derivation : Bool => derivation = true) := by
  have established := completed_response_route_does_not_supply_grounding.1
  refine
    ⟨established,
      completedContext
        |>.established_response_realizes_structural_fractional_josephson_explanation
          established,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completedContext
      |>.source_structural_fractional_josephson_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

def allClaimsDeclaredTrue :
    ParityResolvedJosephsonInterpretation
      Unit Unit TestJunction TestSector TestAdvance TestRegime where
  theoryUsesParityResolvedJosephsonModel := fun _ _ => True
  parityResolvedJosephsonModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutTechnicalRoute :
    setupWithoutBranchEvolution.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () setupWithoutBranchEvolutionModel := by
  apply
    setupWithoutBranchEvolution.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue
  · exact
      ⟨rfl, trivial, trivial, trivial,
        by
          show TestSector.even ≠ TestSector.odd
          decide,
        by
          show TestSector.even ≠ TestSector.odd
          decide,
        trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_fractional_josephson_route :
    setupWithoutBranchEvolution.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () setupWithoutBranchEvolutionModel ∧
      ¬(setupWithoutBranchEvolution
        |>.ParityResolvedFractionalJosephsonRouteApplicableAt
          setupWithoutBranchEvolutionModel) := by
  refine ⟨selectedModelGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  have exchange := (route.2.2.1 route.2.1).2.1
  exact TestAdvance.noConfusion exchange.1

theorem response_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSetupModel.localJunctionDescriptionReturnsAfterAt
        .selected .twoPi .selected ∧
      outputsWithoutSetupModel.phaseAdvanceExchangesSectorsAt
          .selected .twoPi .even .odd .selected ∧
        outputsWithoutSetupModel.phaseAdvanceReturnsSectorAt
            .selected .fourPi .even .selected ∧
          outputsWithoutSetupModel.phaseAdvanceReturnsSectorAt
              .selected .fourPi .odd .selected ∧
            outputsWithoutSetupModel.fixedSectorCurrentNotPeriodicUnderAt
                .selected .twoPi .selected ∧
              outputsWithoutSetupModel.fixedSectorCurrentHasPeriodAt
                  .selected .fourPi .selected ∧
                outputsWithoutSetupModel.fractionalJosephsonEffectAt
                    .selected .selected ∧
                  ¬outputsWithoutSetupContext.TheoryModelGroundingAt
                    allClaimsDeclaredTrue () () outputsWithoutSetupModel := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  intro grounding
  exact
    (outputsWithoutSetupContext
      |>.theory_model_grounding_exposes_selected_junction_setup
        allClaimsDeclaredTrue grounding).2.1

theorem theory_and_world_claims_do_not_reconstruct_branch_evolution :
    let semantics :=
      setupWithoutBranchEvolution.toTheoryModelContext allClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (theoryAt () setupWithoutBranchEvolutionModel)
          claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (worldAt () setupWithoutBranchEvolutionModel)
            claim ()) ∧
        ¬(setupWithoutBranchEvolution
          |>.ParityResolvedFractionalJosephsonRouteApplicableAt
            setupWithoutBranchEvolutionModel) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      have exchange := (route.2.2.1 route.2.1).2.1
      exact TestAdvance.noConfusion exchange.1

end Countermodels

namespace ModelSensitivity

def retainedContext :
    ParityResolvedFractionalJosephsonContext Bool Bool Bool Bool where
  selectedJunction := false
  selectedFirstSector := false
  selectedSecondSector := false
  selectedTwoPiAdvance := false
  selectedFourPiAdvance := false
  selectedRegime := false
  superconductingJunctionAt := fun _ _ => False
  paritySectorOfAt := fun _ _ _ => False
  sectorsPhysicallyDistinct := fun _ _ => False
  sectorsHaveOppositeFermionParity := fun _ _ => False
  branchRetentionConditionAt := fun _ _ => False
  localJunctionDescriptionReturnsAfterAt := fun _ _ _ => False
  phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => False
  phaseAdvanceReturnsSectorAt := fun _ _ _ _ => False
  fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => False
  fixedSectorCurrentHasPeriodAt := fun _ _ _ => False
  fractionalJosephsonEffectAt := fun _ _ => False

def retainedModel : ParityResolvedJosephsonModel Bool Bool Bool Bool :=
  retainedContext.selectedModel

/--
Route-shaped finite model for direct activity checks. The two sectors and two
advances are distinct selected Boolean values, and every positive relation
holds only on the intended parity-resolved response data.
-/
def directSensitivityContext :
    ParityResolvedFractionalJosephsonContext Bool Bool Bool Bool where
  selectedJunction := false
  selectedFirstSector := false
  selectedSecondSector := true
  selectedTwoPiAdvance := false
  selectedFourPiAdvance := true
  selectedRegime := false
  superconductingJunctionAt := fun junction regime =>
    junction = false ∧ regime = false
  paritySectorOfAt := fun sector junction regime =>
    (sector = false ∨ sector = true) ∧ junction = false ∧ regime = false
  sectorsPhysicallyDistinct := fun first second =>
    first = false ∧ second = true
  sectorsHaveOppositeFermionParity := fun first second =>
    first = false ∧ second = true
  branchRetentionConditionAt := fun junction regime =>
    junction = false ∧ regime = false
  localJunctionDescriptionReturnsAfterAt := fun junction advance regime =>
    junction = false ∧ advance = false ∧ regime = false
  phaseAdvanceExchangesSectorsAt :=
    fun junction advance first second regime =>
      junction = false ∧ advance = false ∧ first = false ∧
        second = true ∧ regime = false
  phaseAdvanceReturnsSectorAt := fun junction advance sector regime =>
    junction = false ∧ advance = true ∧
      (sector = false ∨ sector = true) ∧ regime = false
  fixedSectorCurrentNotPeriodicUnderAt := fun junction advance regime =>
    junction = false ∧ advance = false ∧ regime = false
  fixedSectorCurrentHasPeriodAt := fun junction advance regime =>
    junction = false ∧ advance = true ∧ regime = false
  fractionalJosephsonEffectAt := fun junction regime =>
    junction = false ∧ regime = false

def directSensitivityModel : ParityResolvedJosephsonModel Bool Bool Bool Bool :=
  directSensitivityContext.selectedModel

def directChangedJunctionModel :=
  { directSensitivityModel with junction := true }
def directChangedFirstSectorModel :=
  { directSensitivityModel with firstSector := true }
def directChangedSecondSectorModel :=
  { directSensitivityModel with secondSector := false }
def directChangedTwoPiAdvanceModel :=
  { directSensitivityModel with twoPiAdvance := true }
def directChangedFourPiAdvanceModel :=
  { directSensitivityModel with fourPiAdvance := false }
def directChangedRegimeModel :=
  { directSensitivityModel with regime := true }

def directChangedSuperconductingJunctionModel :=
  { directSensitivityModel with
      superconductingJunctionAt := fun _ _ => False }
def directChangedParitySectorModel :=
  { directSensitivityModel with paritySectorOfAt := fun _ _ _ => False }
def directChangedSectorDistinctionModel :=
  { directSensitivityModel with
      sectorsPhysicallyDistinct := fun _ _ => False }
def directChangedOppositeParityModel :=
  { directSensitivityModel with
      sectorsHaveOppositeFermionParity := fun _ _ => False }
def directChangedBranchRetentionModel :=
  { directSensitivityModel with
      branchRetentionConditionAt := fun _ _ => False }
def directChangedLocalReturnModel :=
  { directSensitivityModel with
      localJunctionDescriptionReturnsAfterAt := fun _ _ _ => False }
def directChangedSectorExchangeModel :=
  { directSensitivityModel with
      phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => False }
def directChangedSectorReturnModel :=
  { directSensitivityModel with
      phaseAdvanceReturnsSectorAt := fun _ _ _ _ => False }
def directChangedNotTwoPiCurrentModel :=
  { directSensitivityModel with
      fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => False }
def directChangedFourPiCurrentModel :=
  { directSensitivityModel with
      fixedSectorCurrentHasPeriodAt := fun _ _ _ => False }
def directChangedFractionalEffectModel :=
  { directSensitivityModel with
      fractionalJosephsonEffectAt := fun _ _ => False }

theorem
    direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response :
    directSensitivityContext
      |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
        directSensitivityModel := by
  simp [NonvacuousParityResolvedFractionalJosephsonResponseAt,
    SelectedJunctionSetupAt, directSensitivityModel,
    directSensitivityContext, selectedModel, modelAt]

def changedJunctionModel := { retainedModel with junction := true }
def changedFirstSectorModel := { retainedModel with firstSector := true }
def changedSecondSectorModel := { retainedModel with secondSector := true }
def changedTwoPiAdvanceModel := { retainedModel with twoPiAdvance := true }
def changedFourPiAdvanceModel := { retainedModel with fourPiAdvance := true }
def changedRegimeModel := { retainedModel with regime := true }
def changedSuperconductingJunctionModel :=
  { retainedModel with superconductingJunctionAt := fun _ _ => True }
def changedParitySectorModel :=
  { retainedModel with paritySectorOfAt := fun _ _ _ => True }
def changedSectorDistinctionModel :=
  { retainedModel with sectorsPhysicallyDistinct := fun _ _ => True }
def changedOppositeParityModel :=
  { retainedModel with sectorsHaveOppositeFermionParity := fun _ _ => True }
def changedBranchRetentionModel :=
  { retainedModel with branchRetentionConditionAt := fun _ _ => True }
def changedLocalReturnModel :=
  { retainedModel with
      localJunctionDescriptionReturnsAfterAt := fun _ _ _ => True }
def changedSectorExchangeModel :=
  { retainedModel with
      phaseAdvanceExchangesSectorsAt := fun _ _ _ _ _ => True }
def changedSectorReturnModel :=
  { retainedModel with phaseAdvanceReturnsSectorAt := fun _ _ _ _ => True }
def changedNotTwoPiCurrentModel :=
  { retainedModel with
      fixedSectorCurrentNotPeriodicUnderAt := fun _ _ _ => True }
def changedFourPiCurrentModel :=
  { retainedModel with fixedSectorCurrentHasPeriodAt := fun _ _ _ => True }
def changedFractionalEffectModel :=
  { retainedModel with fractionalJosephsonEffectAt := fun _ _ => True }

theorem all_six_selected_fractional_josephson_indices_are_observable :
    retainedContext.SelectedParityResolvedJosephsonSemanticsAt retainedModel ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedJunctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFirstSectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSecondSectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedTwoPiAdvanceModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFourPiAdvanceModel) ∧
      ¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.junction) selected
    simp [changedJunctionModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.firstSector) selected
    simp [changedFirstSectorModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.secondSector) selected
    simp [changedSecondSectorModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.twoPiAdvance) selected
    simp [changedTwoPiAdvanceModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.fourPiAdvance) selected
    simp [changedFourPiAdvanceModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, retainedModel, retainedContext,
      selectedModel, modelAt] at changed

theorem selected_fractional_josephson_relations_are_not_semantically_inert :
    (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSuperconductingJunctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedParitySectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorDistinctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedOppositeParityModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedBranchRetentionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedLocalReturnModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorExchangeModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorReturnModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedNotTwoPiCurrentModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFourPiCurrentModel) ∧
      ¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFractionalEffectModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.superconductingJunctionAt selected
    have pointEquality := congrFun (congrFun functionEquality false) false
    simp [changedSuperconductingJunctionModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.paritySectorOfAt selected
    have pointEquality :=
      congrFun (congrFun (congrFun functionEquality false) false) false
    simp [changedParitySectorModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.sectorsPhysicallyDistinct selected
    have pointEquality := congrFun (congrFun functionEquality false) false
    simp [changedSectorDistinctionModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg
        ParityResolvedJosephsonModel.sectorsHaveOppositeFermionParity selected
    have pointEquality := congrFun (congrFun functionEquality false) false
    simp [changedOppositeParityModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.branchRetentionConditionAt selected
    have pointEquality := congrFun (congrFun functionEquality false) false
    simp [changedBranchRetentionModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg
        ParityResolvedJosephsonModel.localJunctionDescriptionReturnsAfterAt
        selected
    have pointEquality :=
      congrFun (congrFun (congrFun functionEquality false) false) false
    simp [changedLocalReturnModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.phaseAdvanceExchangesSectorsAt
        selected
    have pointEquality :=
      congrFun
        (congrFun
          (congrFun (congrFun (congrFun functionEquality false) false) false)
          false)
        false
    simp [changedSectorExchangeModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.phaseAdvanceReturnsSectorAt selected
    have pointEquality :=
      congrFun
        (congrFun (congrFun (congrFun functionEquality false) false) false)
        false
    simp [changedSectorReturnModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg
        ParityResolvedJosephsonModel.fixedSectorCurrentNotPeriodicUnderAt
        selected
    have pointEquality :=
      congrFun (congrFun (congrFun functionEquality false) false) false
    simp [changedNotTwoPiCurrentModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.fixedSectorCurrentHasPeriodAt
        selected
    have pointEquality :=
      congrFun (congrFun (congrFun functionEquality false) false) false
    simp [changedFourPiCurrentModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality
  · intro selected
    unfold SelectedParityResolvedJosephsonSemanticsAt at selected
    have functionEquality :=
      congrArg ParityResolvedJosephsonModel.fractionalJosephsonEffectAt
        selected
    have pointEquality := congrFun (congrFun functionEquality false) false
    simp [changedFractionalEffectModel, retainedModel,
      retainedContext, selectedModel, modelAt] at pointEquality

theorem all_seventeen_fractional_josephson_model_components_are_observable :
    (retainedContext.SelectedParityResolvedJosephsonSemanticsAt retainedModel ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedJunctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFirstSectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSecondSectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedTwoPiAdvanceModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFourPiAdvanceModel) ∧
      ¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedRegimeModel) ∧
    (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSuperconductingJunctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedParitySectorModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorDistinctionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedOppositeParityModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedBranchRetentionModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedLocalReturnModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorExchangeModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedSectorReturnModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedNotTwoPiCurrentModel) ∧
      (¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFourPiCurrentModel) ∧
      ¬retainedContext.SelectedParityResolvedJosephsonSemanticsAt
        changedFractionalEffectModel :=
  ⟨all_six_selected_fractional_josephson_indices_are_observable,
    selected_fractional_josephson_relations_are_not_semantically_inert⟩

theorem
    all_six_selected_indices_directly_change_nonvacuous_fractional_josephson_response :
    (directSensitivityContext
        |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
          directSensitivityModel) ∧
      ¬(directSensitivityContext
        |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
          directChangedJunctionModel) ∧
        ¬(directSensitivityContext
          |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
            directChangedFirstSectorModel) ∧
          ¬(directSensitivityContext
            |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
              directChangedSecondSectorModel) ∧
            ¬(directSensitivityContext
              |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                directChangedTwoPiAdvanceModel) ∧
              ¬(directSensitivityContext
                |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                  directChangedFourPiAdvanceModel) ∧
                ¬(directSensitivityContext
                  |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                    directChangedRegimeModel) := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [NonvacuousParityResolvedFractionalJosephsonResponseAt,
      SelectedJunctionSetupAt, directChangedJunctionModel,
      directChangedFirstSectorModel, directChangedSecondSectorModel,
      directChangedTwoPiAdvanceModel, directChangedFourPiAdvanceModel,
      directChangedRegimeModel, directSensitivityModel,
      directSensitivityContext, selectedModel, modelAt]

theorem
    all_eleven_relation_families_directly_change_nonvacuous_fractional_josephson_response :
    (directSensitivityContext
        |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
          directSensitivityModel) ∧
      ¬(directSensitivityContext
        |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
          directChangedSuperconductingJunctionModel) ∧
        ¬(directSensitivityContext
          |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
            directChangedParitySectorModel) ∧
          ¬(directSensitivityContext
            |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
              directChangedSectorDistinctionModel) ∧
            ¬(directSensitivityContext
              |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                directChangedOppositeParityModel) ∧
              ¬(directSensitivityContext
                |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                  directChangedBranchRetentionModel) ∧
                ¬(directSensitivityContext
                  |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                    directChangedLocalReturnModel) ∧
                  ¬(directSensitivityContext
                    |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                      directChangedSectorExchangeModel) ∧
                    ¬(directSensitivityContext
                      |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                        directChangedSectorReturnModel) ∧
                      ¬(directSensitivityContext
                        |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                          directChangedNotTwoPiCurrentModel) ∧
                        ¬(directSensitivityContext
                          |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                            directChangedFourPiCurrentModel) ∧
                          ¬(directSensitivityContext
                            |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
                              directChangedFractionalEffectModel) := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [NonvacuousParityResolvedFractionalJosephsonResponseAt,
      SelectedJunctionSetupAt,
      directChangedSuperconductingJunctionModel,
      directChangedParitySectorModel, directChangedSectorDistinctionModel,
      directChangedOppositeParityModel, directChangedBranchRetentionModel,
      directChangedLocalReturnModel, directChangedSectorExchangeModel,
      directChangedSectorReturnModel, directChangedNotTwoPiCurrentModel,
      directChangedFourPiCurrentModel, directChangedFractionalEffectModel,
      directSensitivityModel, directSensitivityContext, selectedModel,
      modelAt]

end ModelSensitivity

namespace Countermodels

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalFractionalJosephsonSource where
  | kitaev2001SpinlessWire
  | fuKane2009HelicalEdge
deriving DecidableEq, Repr

inductive PhysicalFractionalJosephsonApplication where
  | kitaevFiniteWireParityBranch
  | kitaevFiniteWireAvoidedCrossing
  | fuKaneProtectedHelicalJunction
  | fuKaneMagneticSuperconductingInterface
  | fuKaneCriticalInterfaceGapClosing
  | fuKaneThermalTelegraphNoise
  | fuKaneThermalizedEquilibriumCurrent
  | fuKaneGappedFractionalACResponse
  | fuKaneConventionalSpinDegenerateControl
deriving DecidableEq, Repr

inductive PhysicalFractionalJosephsonPlatform where
  | openSpinlessPWaveWire
  | helicalQuantumSpinHallEdge
  | ordinarySpinDegeneratePointContact
deriving DecidableEq, Repr

inductive PhysicalFractionalJosephsonGeometry where
  | finiteOpenWireBridge
  | corbinoHelicalEdgeJunction
  | superconductingMagneticMassInterface
  | ordinaryPointContact
deriving DecidableEq, Repr

inductive PhysicalFractionalJosephsonSwitchingMechanism where
  | noParityViolatingSwitching
  | thermallyActivatedQuasiparticle
  | twoDimensionalVariableRangeHopping
  | ordinarySpinChannelMixing
deriving DecidableEq, Repr

inductive PhysicalFractionalJosephsonInterpretiveClaim where
  | selectedFixedParityFractionalResponseIsEstablished
  | aBulkGapImpliesExactFiniteWireDegeneracy
  | everyFiniteKitaevJunctionHasAnExactlyGaplessCrossing
  | twoParitySectorsAutomaticallyConserveLocalParity
  | twoPiLocalHamiltonianForcesTwoPiFixedSectorCurrent
  | localChargeConservationIsRequiredForParityProtection
  | helicalEdgeIsAnOrdinarySpinDegenerateContact
  | aMagneticInterfaceIsRequiredForEveryFourPiJunction
  | fixedParityFourPiCurrentSurvivesLongTimeThermalization
  | zeroTemperatureParityConservationForbidsThermalBathSwitching
  | predictedTelegraphNoiseIsAnObservedExperiment
  | arbitraryBiasAutomaticallyProducesFractionalACResponse
  | aZeroContinuumGapSupportsTheIsolatedACRegime
  | speculativeWireMaterialIsAnEstablishedRealization
deriving DecidableEq, Repr

structure PhysicalFractionalJosephsonReadout where
  source : PhysicalFractionalJosephsonSource
  application : PhysicalFractionalJosephsonApplication
  platform : PhysicalFractionalJosephsonPlatform
  geometry : PhysicalFractionalJosephsonGeometry
  switchingMechanism : PhysicalFractionalJosephsonSwitchingMechanism
  paritySectorCount : Nat
  firstSectorOccupation : Nat
  secondSectorOccupation : Nat
  localHamiltonianPhasePeriod : Nat
  fixedSectorCurrentPhasePeriod : Nat
  equilibriumCurrentPhasePeriod : Nat
  firstPhaseAdvance : Nat
  fullBranchPhaseAdvance : Nat
  evenPhaseCycleEigenvalue : Int
  oddPhaseCycleEigenvalue : Int
  initialBranchEnergy : ℚ
  piBranchEnergy : ℚ
  twoPiBranchEnergy : ℚ
  fourPiBranchEnergy : ℚ
  crossingGap : ℚ
  wireLength : ℚ
  localizationLength : ℚ
  endOverlapSuppression : ℚ
  tunnelingPrefactor : ℚ
  finiteEndTunneling : ℚ
  finiteWireEnergySplitting : ℚ
  bulkGap : ℚ
  majoranaNumber : Int
  superconductingPairingMagnitude : ℚ
  chemicalPotential : ℚ
  magneticMass : ℚ
  magneticInterfaceGap : ℚ
  transmissionProbability : ℚ
  transmissionAmplitude : ℚ
  electronCharge : ℚ
  planckConstant : ℚ
  helicalBranchCurrentAmplitude : ℚ
  oppositeBranchCurrentAmplitude : ℚ
  conventionalCurrentAmplitude : ℚ
  localParityTransfer : Nat
  temperature : ℚ
  paritySwitchingRate : ℚ
  observationTime : ℚ
  zeroFrequencyNoise : ℚ
  equilibriumCurrentAtCrossing : ℚ
  voltage : ℚ
  continuumSeparationGap : ℚ
  fractionalACFrequency : ℚ
  conventionalACFrequency : ℚ
  spinlessWireSelected : Bool
  helicalEdgeSelected : Bool
  timeReversalProtectedEdge : Bool
  superconductingProximityGap : Bool
  openWireEndsPresent : Bool
  exponentiallySuppressedEndOverlap : Bool
  finiteAvoidedCrossingAllowed : Bool
  junctionQuasiparticleRemainsLocalized : Bool
  twoParitySectorsDistinguished : Bool
  intrinsicBdGFermionParityConserved : Bool
  localFermionParityConserved : Bool
  globalFermionParityConserved : Bool
  electricChargeLocallyConserved : Bool
  localHamiltonianReturnsAfterTwoPi : Bool
  globalHamiltonianReturnsAfterTwoPi : Bool
  sectorsExchangeAfterTwoPi : Bool
  fixedSectorReturnsAfterFourPi : Bool
  zeroEnergyCrossingProtected : Bool
  magneticDomainWallPresent : Bool
  superconductingMassDominatesOneRegion : Bool
  magneticMassDominatesOtherRegion : Bool
  majoranaInterfaceModePresent : Bool
  singleAndreevLevelSelected : Bool
  bathFermionsAvailable : Bool
  thermallyActivatedRateSuppressed : Bool
  variableRangeHoppingRateSuppressed : Bool
  telegraphNoisePredicted : Bool
  telegraphNoiseExperimentObserved : Bool
  longTimeEquilibriumReached : Bool
  isolatedSubgapACRegimeSelected : Bool
  physicalMaterialRealizationEstablished : Bool

def physicalKitaev2001FiniteWireParityBranchReadout :
    PhysicalFractionalJosephsonReadout where
  source := .kitaev2001SpinlessWire
  application := .kitaevFiniteWireParityBranch
  platform := .openSpinlessPWaveWire
  geometry := .finiteOpenWireBridge
  switchingMechanism := .noParityViolatingSwitching
  paritySectorCount := 2
  firstSectorOccupation := 0
  secondSectorOccupation := 1
  localHamiltonianPhasePeriod := 2
  fixedSectorCurrentPhasePeriod := 4
  equilibriumCurrentPhasePeriod := 2
  firstPhaseAdvance := 2
  fullBranchPhaseAdvance := 4
  evenPhaseCycleEigenvalue := 1
  oddPhaseCycleEigenvalue := -1
  initialBranchEnergy := 1
  piBranchEnergy := 1 / 100
  twoPiBranchEnergy := -1
  fourPiBranchEnergy := 1
  crossingGap := 1 / 100
  wireLength := 20
  localizationLength := 2
  endOverlapSuppression := 1 / 100
  tunnelingPrefactor := 1
  finiteEndTunneling := 1 / 100
  finiteWireEnergySplitting := 1 / 100
  bulkGap := 2
  majoranaNumber := -1
  superconductingPairingMagnitude := 1
  chemicalPotential := 0
  magneticMass := 0
  magneticInterfaceGap := 0
  transmissionProbability := 1
  transmissionAmplitude := 1
  electronCharge := 2
  planckConstant := 1
  helicalBranchCurrentAmplitude := 1
  oppositeBranchCurrentAmplitude := -1
  conventionalCurrentAmplitude := 2
  localParityTransfer := 1
  temperature := 0
  paritySwitchingRate := 0
  observationTime := 1
  zeroFrequencyNoise := 0
  equilibriumCurrentAtCrossing := 0
  voltage := 0
  continuumSeparationGap := 0
  fractionalACFrequency := 0
  conventionalACFrequency := 0
  spinlessWireSelected := true
  helicalEdgeSelected := false
  timeReversalProtectedEdge := false
  superconductingProximityGap := true
  openWireEndsPresent := true
  exponentiallySuppressedEndOverlap := true
  finiteAvoidedCrossingAllowed := true
  junctionQuasiparticleRemainsLocalized := true
  twoParitySectorsDistinguished := true
  intrinsicBdGFermionParityConserved := true
  localFermionParityConserved := true
  globalFermionParityConserved := true
  electricChargeLocallyConserved := false
  localHamiltonianReturnsAfterTwoPi := true
  globalHamiltonianReturnsAfterTwoPi := true
  sectorsExchangeAfterTwoPi := true
  fixedSectorReturnsAfterFourPi := true
  zeroEnergyCrossingProtected := false
  magneticDomainWallPresent := false
  superconductingMassDominatesOneRegion := false
  magneticMassDominatesOtherRegion := false
  majoranaInterfaceModePresent := false
  singleAndreevLevelSelected := true
  bathFermionsAvailable := false
  thermallyActivatedRateSuppressed := false
  variableRangeHoppingRateSuppressed := false
  telegraphNoisePredicted := false
  telegraphNoiseExperimentObserved := false
  longTimeEquilibriumReached := false
  isolatedSubgapACRegimeSelected := false
  physicalMaterialRealizationEstablished := false

def physicalKitaev2001FiniteWireAvoidedCrossingReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    application := .kitaevFiniteWireAvoidedCrossing }

def physicalFuKane2009ProtectedHelicalJunctionReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    source := .fuKane2009HelicalEdge
    application := .fuKaneProtectedHelicalJunction
    platform := .helicalQuantumSpinHallEdge
    geometry := .corbinoHelicalEdgeJunction
    piBranchEnergy := 0
    crossingGap := 0
    wireLength := 0
    localizationLength := 0
    endOverlapSuppression := 0
    tunnelingPrefactor := 0
    finiteEndTunneling := 0
    finiteWireEnergySplitting := 0
    majoranaNumber := 0
    superconductingPairingMagnitude := 2
    transmissionProbability := 1 / 4
    transmissionAmplitude := 1 / 2
    spinlessWireSelected := false
    helicalEdgeSelected := true
    timeReversalProtectedEdge := true
    openWireEndsPresent := false
    exponentiallySuppressedEndOverlap := false
    finiteAvoidedCrossingAllowed := false
    globalHamiltonianReturnsAfterTwoPi := false
    zeroEnergyCrossingProtected := true }

def physicalFuKane2009MagneticInterfaceReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    application := .fuKaneMagneticSuperconductingInterface
    geometry := .superconductingMagneticMassInterface
    chemicalPotential := 1
    magneticMass := 3
    magneticInterfaceGap := 1
    magneticDomainWallPresent := true
    superconductingMassDominatesOneRegion := true
    magneticMassDominatesOtherRegion := true
    majoranaInterfaceModePresent := true
    singleAndreevLevelSelected := false }

def physicalFuKane2009CriticalInterfaceReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009MagneticInterfaceReadout with
    application := .fuKaneCriticalInterfaceGapClosing
    magneticMass := 2
    magneticInterfaceGap := 0
    magneticMassDominatesOtherRegion := false
    majoranaInterfaceModePresent := false }

def physicalFuKane2009ThermalTelegraphNoiseReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    application := .fuKaneThermalTelegraphNoise
    switchingMechanism := .thermallyActivatedQuasiparticle
    temperature := 1 / 10
    paritySwitchingRate := 1 / 100
    observationTime := 1
    zeroFrequencyNoise := 100
    localFermionParityConserved := false
    bathFermionsAvailable := true
    thermallyActivatedRateSuppressed := true
    telegraphNoisePredicted := true }

def physicalFuKane2009VariableRangeHoppingNoiseReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    switchingMechanism := .twoDimensionalVariableRangeHopping
    paritySwitchingRate := 1 / 200
    zeroFrequencyNoise := 200
    thermallyActivatedRateSuppressed := false
    variableRangeHoppingRateSuppressed := true }

def physicalFuKane2009ThermalizedEquilibriumReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    application := .fuKaneThermalizedEquilibriumCurrent
    observationTime := 200
    longTimeEquilibriumReached := true }

def physicalFuKane2009GappedFractionalACReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    application := .fuKaneGappedFractionalACResponse
    magneticMass := 1
    voltage := 1 / 10
    continuumSeparationGap := 1
    fractionalACFrequency := 1 / 5
    conventionalACFrequency := 2 / 5
    isolatedSubgapACRegimeSelected := true }

def physicalFuKane2009ConventionalPointContactReadout :
    PhysicalFractionalJosephsonReadout :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    application := .fuKaneConventionalSpinDegenerateControl
    platform := .ordinarySpinDegeneratePointContact
    geometry := .ordinaryPointContact
    switchingMechanism := .ordinarySpinChannelMixing
    paritySectorCount := 4
    fixedSectorCurrentPhasePeriod := 2
    crossingGap := 1 / 10
    spinlessWireSelected := false
    helicalEdgeSelected := false
    timeReversalProtectedEdge := false
    localFermionParityConserved := false
    zeroEnergyCrossingProtected := false }

def PhysicalFixedParityFractionalJosephsonAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  (ModelSensitivity.directSensitivityContext
      |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
        ModelSensitivity.directSensitivityModel) ∧
    readout.paritySectorCount = 2 ∧
      readout.firstSectorOccupation = 0 ∧
        readout.secondSectorOccupation = 1 ∧
          readout.localHamiltonianPhasePeriod = 2 ∧
            readout.fixedSectorCurrentPhasePeriod = 4 ∧
              readout.firstPhaseAdvance = 2 ∧
                readout.fullBranchPhaseAdvance = 4 ∧
                  readout.twoParitySectorsDistinguished = true ∧
                    readout.intrinsicBdGFermionParityConserved = true ∧
                      readout.localFermionParityConserved = true ∧
                        readout.globalFermionParityConserved = true ∧
                          readout.localHamiltonianReturnsAfterTwoPi = true ∧
                            readout.sectorsExchangeAfterTwoPi = true ∧
                              readout.fixedSectorReturnsAfterFourPi = true ∧
                                readout.twoPiBranchEnergy =
                                    -readout.initialBranchEnergy ∧
                                  readout.fourPiBranchEnergy =
                                    readout.initialBranchEnergy

def PhysicalKitaevFiniteWireFractionalJosephsonAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  PhysicalFixedParityFractionalJosephsonAt readout ∧
    readout.source = .kitaev2001SpinlessWire ∧
      (readout.application = .kitaevFiniteWireParityBranch ∨
        readout.application = .kitaevFiniteWireAvoidedCrossing) ∧
        readout.platform = .openSpinlessPWaveWire ∧
          readout.geometry = .finiteOpenWireBridge ∧
            readout.spinlessWireSelected = true ∧
              readout.helicalEdgeSelected = false ∧
                readout.openWireEndsPresent = true ∧
                  0 < readout.bulkGap ∧
                    0 < readout.wireLength ∧
                      0 < readout.localizationLength ∧
                        0 < readout.endOverlapSuppression ∧
                          readout.endOverlapSuppression < 1 ∧
                            readout.exponentiallySuppressedEndOverlap = true ∧
                              0 < readout.tunnelingPrefactor ∧
                                readout.finiteEndTunneling =
                                    readout.tunnelingPrefactor *
                                      readout.endOverlapSuppression ∧
                                  readout.finiteWireEnergySplitting =
                                      readout.finiteEndTunneling ∧
                                    0 < readout.crossingGap ∧
                                      readout.crossingGap =
                                          readout.finiteEndTunneling ∧
                                        readout.finiteAvoidedCrossingAllowed =
                                            true ∧
                                          readout.zeroEnergyCrossingProtected =
                                              false ∧
                                            readout.majoranaNumber = -1 ∧
                                              readout.evenPhaseCycleEigenvalue =
                                                  1 ∧
                                                readout.oddPhaseCycleEigenvalue =
                                                    -1 ∧
                                                  readout.junctionQuasiparticleRemainsLocalized =
                                                      true ∧
                                                    readout.physicalMaterialRealizationEstablished =
                                                      false

def PhysicalFuKaneProtectedHelicalJosephsonAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  PhysicalFixedParityFractionalJosephsonAt readout ∧
    readout.source = .fuKane2009HelicalEdge ∧
      readout.application = .fuKaneProtectedHelicalJunction ∧
        readout.platform = .helicalQuantumSpinHallEdge ∧
          readout.geometry = .corbinoHelicalEdgeJunction ∧
            readout.helicalEdgeSelected = true ∧
              readout.spinlessWireSelected = false ∧
                readout.openWireEndsPresent = false ∧
                  readout.timeReversalProtectedEdge = true ∧
                    readout.superconductingProximityGap = true ∧
                      0 < readout.superconductingPairingMagnitude ∧
                        0 < readout.transmissionProbability ∧
                          readout.transmissionProbability ≤ 1 ∧
                            0 < readout.transmissionAmplitude ∧
                              readout.transmissionAmplitude ^ 2 =
                                  readout.transmissionProbability ∧
                                readout.initialBranchEnergy =
                                    readout.transmissionAmplitude *
                                      readout.superconductingPairingMagnitude ∧
                                  readout.piBranchEnergy = 0 ∧
                                    readout.crossingGap = 0 ∧
                                      readout.zeroEnergyCrossingProtected =
                                          true ∧
                                        readout.localParityTransfer = 1 ∧
                                          readout.globalHamiltonianReturnsAfterTwoPi =
                                              false ∧
                                            readout.electricChargeLocallyConserved =
                                                false ∧
                                              readout.paritySwitchingRate = 0 ∧
                                                0 < readout.electronCharge ∧
                                                  readout.helicalBranchCurrentAmplitude =
                                                      (1 / 2 : ℚ) *
                                                        readout.transmissionAmplitude *
                                                          readout.electronCharge *
                                                            readout.superconductingPairingMagnitude ∧
                                                    readout.oppositeBranchCurrentAmplitude =
                                                      -readout.helicalBranchCurrentAmplitude

def PhysicalFuKaneMagneticMajoranaInterfaceAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneMagneticSuperconductingInterface ∧
      readout.platform = .helicalQuantumSpinHallEdge ∧
        readout.geometry = .superconductingMagneticMassInterface ∧
          readout.helicalEdgeSelected = true ∧
            0 < readout.superconductingPairingMagnitude ∧
              readout.chemicalPotential < readout.magneticMass ∧
                readout.magneticInterfaceGap =
                    min
                      |readout.superconductingPairingMagnitude +
                        readout.magneticMass|
                      |readout.superconductingPairingMagnitude -
                        readout.magneticMass| ∧
                  0 < readout.magneticInterfaceGap ∧
                    readout.magneticDomainWallPresent = true ∧
                      readout.superconductingMassDominatesOneRegion = true ∧
                        readout.magneticMassDominatesOtherRegion = true ∧
                          readout.majoranaInterfaceModePresent = true

def PhysicalFuKaneCriticalMagneticInterfaceAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneCriticalInterfaceGapClosing ∧
      readout.geometry = .superconductingMagneticMassInterface ∧
        readout.superconductingPairingMagnitude =
            |readout.magneticMass| ∧
          readout.magneticInterfaceGap =
              min
                |readout.superconductingPairingMagnitude +
                  readout.magneticMass|
                |readout.superconductingPairingMagnitude -
                  readout.magneticMass| ∧
            readout.magneticInterfaceGap = 0 ∧
              readout.majoranaInterfaceModePresent = false

def PhysicalFuKaneShortTimeTelegraphNoiseAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneThermalTelegraphNoise ∧
      readout.platform = .helicalQuantumSpinHallEdge ∧
        readout.intrinsicBdGFermionParityConserved = true ∧
          readout.localFermionParityConserved = false ∧
            readout.globalFermionParityConserved = true ∧
              readout.bathFermionsAvailable = true ∧
                0 < readout.temperature ∧
                  0 < readout.paritySwitchingRate ∧
                    0 < readout.observationTime ∧
                      readout.observationTime *
                          readout.paritySwitchingRate < 1 ∧
                        ((readout.switchingMechanism =
                              .thermallyActivatedQuasiparticle ∧
                            readout.thermallyActivatedRateSuppressed = true ∧
                              readout.variableRangeHoppingRateSuppressed =
                                false) ∨
                          (readout.switchingMechanism =
                              .twoDimensionalVariableRangeHopping ∧
                            readout.thermallyActivatedRateSuppressed =
                                false ∧
                              readout.variableRangeHoppingRateSuppressed =
                                true)) ∧
                          0 < readout.helicalBranchCurrentAmplitude ∧
                            0 < readout.zeroFrequencyNoise ∧
                              readout.zeroFrequencyNoise *
                                  readout.paritySwitchingRate =
                                readout.helicalBranchCurrentAmplitude ^ 2 ∧
                                readout.telegraphNoisePredicted = true ∧
                                  readout.telegraphNoiseExperimentObserved =
                                      false ∧
                                    readout.longTimeEquilibriumReached = false

def PhysicalFuKaneLongTimeEquilibriumCurrentAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneThermalizedEquilibriumCurrent ∧
      readout.platform = .helicalQuantumSpinHallEdge ∧
        readout.intrinsicBdGFermionParityConserved = true ∧
          readout.localFermionParityConserved = false ∧
            0 < readout.temperature ∧
              0 < readout.paritySwitchingRate ∧
                1 < readout.observationTime *
                    readout.paritySwitchingRate ∧
                  readout.longTimeEquilibriumReached = true ∧
                    readout.fixedSectorCurrentPhasePeriod = 4 ∧
                      readout.equilibriumCurrentPhasePeriod = 2 ∧
                        readout.equilibriumCurrentAtCrossing = 0

def PhysicalFuKaneGappedFractionalACAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneGappedFractionalACResponse ∧
      readout.platform = .helicalQuantumSpinHallEdge ∧
        readout.isolatedSubgapACRegimeSelected = true ∧
          0 < readout.magneticMass ∧
            0 < readout.continuumSeparationGap ∧
              0 < readout.electronCharge ∧
                0 < readout.planckConstant ∧
                  0 < readout.voltage ∧
                    readout.paritySwitchingRate <
                        readout.electronCharge * readout.voltage ∧
                      readout.electronCharge * readout.voltage <
                          readout.continuumSeparationGap ∧
                        readout.fractionalACFrequency =
                            readout.electronCharge * readout.voltage /
                              readout.planckConstant ∧
                          readout.conventionalACFrequency =
                              2 * readout.fractionalACFrequency

def PhysicalFuKaneConventionalPointContactControlAt
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = .fuKane2009HelicalEdge ∧
    readout.application = .fuKaneConventionalSpinDegenerateControl ∧
      readout.platform = .ordinarySpinDegeneratePointContact ∧
        readout.geometry = .ordinaryPointContact ∧
          readout.paritySectorCount = 4 ∧
            readout.helicalEdgeSelected = false ∧
              readout.localFermionParityConserved = false ∧
                0 < readout.crossingGap ∧
                  readout.fixedSectorCurrentPhasePeriod = 2 ∧
                    readout.conventionalCurrentAmplitude =
                      2 * readout.helicalBranchCurrentAmplitude

def PhysicalSourceFractionalJosephsonAt
    (source : PhysicalFractionalJosephsonSource)
    (readout : PhysicalFractionalJosephsonReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .kitaev2001SpinlessWire =>
        PhysicalKitaevFiniteWireFractionalJosephsonAt readout
    | .fuKane2009HelicalEdge =>
        PhysicalFuKaneProtectedHelicalJosephsonAt readout

def physicalFractionalJosephsonInterpretationPossibility :
    PossibilityStatusContext
      PhysicalFractionalJosephsonInterpretiveClaim
      PhysicalFractionalJosephsonSource where
  consideredPossibleAt := fun _ _ => True

def physicalFractionalJosephsonInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalFractionalJosephsonInterpretiveClaim
      PhysicalFractionalJosephsonSource where
  establishedAt := fun claim _ =>
    claim = .selectedFixedParityFractionalResponseIsEstablished

def physicalJosephsonMissingParityConservationControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    localFermionParityConserved := false }

def physicalJosephsonWrongFixedSectorPeriodControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    fixedSectorCurrentPhasePeriod := 2 }

def physicalKitaevMissingOpenEndsControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    openWireEndsPresent := false }

def physicalKitaevMissingBulkGapControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    bulkGap := 0 }

def physicalKitaevUnsuppressedEndOverlapControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    endOverlapSuppression := 1 }

def physicalKitaevZeroFiniteTunnelingControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    finiteEndTunneling := 0
    finiteWireEnergySplitting := 0
    crossingGap := 0 }

def physicalKitaevExactFiniteCrossingClaimedControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    zeroEnergyCrossingProtected := true
    finiteAvoidedCrossingAllowed := false }

def physicalKitaevMissingLocalizedQuasiparticleControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    junctionQuasiparticleRemainsLocalized := false }

def physicalKitaevWrongOddParityCycleControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    oddPhaseCycleEigenvalue := 1 }

def physicalKitaevMaterialClaimedEstablishedControl :=
  { physicalKitaev2001FiniteWireParityBranchReadout with
    physicalMaterialRealizationEstablished := true }

def physicalFuKaneOrdinaryWireClaimedHelicalControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    platform := .ordinarySpinDegeneratePointContact
    helicalEdgeSelected := false }

def physicalFuKaneMissingTimeReversalEdgeControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    timeReversalProtectedEdge := false }

def physicalFuKaneZeroTransmissionControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    transmissionProbability := 0
    transmissionAmplitude := 0 }

def physicalFuKaneWrongTransmissionAmplitudeControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    transmissionAmplitude := 1 }

def physicalFuKaneAvoidedCrossingControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    crossingGap := 1 / 10
    zeroEnergyCrossingProtected := false }

def physicalFuKaneLocalChargeConservationRequiredControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    electricChargeLocallyConserved := true }

def physicalFuKaneMissingBulkParityTransferControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    localParityTransfer := 0
    globalHamiltonianReturnsAfterTwoPi := true }

def physicalFuKaneWrongCurrentAmplitudeControl :=
  { physicalFuKane2009ProtectedHelicalJunctionReadout with
    helicalBranchCurrentAmplitude := 2 }

def physicalFuKaneWrongMagneticGapControl :=
  { physicalFuKane2009MagneticInterfaceReadout with
    magneticInterfaceGap := 2 }

def physicalFuKaneMissingMassDomainWallControl :=
  { physicalFuKane2009MagneticInterfaceReadout with
    magneticDomainWallPresent := false }

def physicalFuKaneCriticalInterfaceClaimedGappedControl :=
  { physicalFuKane2009CriticalInterfaceReadout with
    magneticInterfaceGap := 1 }

def physicalFuKaneThermalNoiseWithoutBathControl :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    bathFermionsAvailable := false }

def physicalFuKaneThermalNoiseWithoutSwitchingControl :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    paritySwitchingRate := 0 }

def physicalFuKaneWrongTelegraphNoiseAmplitudeControl :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    zeroFrequencyNoise := 10 }

def physicalFuKaneTelegraphNoiseClaimedObservedControl :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    telegraphNoiseExperimentObserved := true }

def physicalFuKaneShortTimeClaimedThermalizedControl :=
  { physicalFuKane2009ThermalTelegraphNoiseReadout with
    longTimeEquilibriumReached := true }

def physicalFuKaneWrongEquilibriumPeriodControl :=
  { physicalFuKane2009ThermalizedEquilibriumReadout with
    equilibriumCurrentPhasePeriod := 4 }

def physicalFuKaneLongTimeWithoutSwitchingControl :=
  { physicalFuKane2009ThermalizedEquilibriumReadout with
    paritySwitchingRate := 0 }

def physicalFuKaneACMissingContinuumGapControl :=
  { physicalFuKane2009GappedFractionalACReadout with
    continuumSeparationGap := 0 }

def physicalFuKaneACAboveContinuumGapControl :=
  { physicalFuKane2009GappedFractionalACReadout with
    voltage := 1 }

def physicalFuKaneACDominatedBySwitchingControl :=
  { physicalFuKane2009GappedFractionalACReadout with
    paritySwitchingRate := 1 }

def physicalFuKaneACWrongFrequencyControl :=
  { physicalFuKane2009GappedFractionalACReadout with
    fractionalACFrequency := 2 / 5 }

def physicalFuKaneConventionalCrossingClaimedProtectedControl :=
  { physicalFuKane2009ConventionalPointContactReadout with
    crossingGap := 0
    zeroEnergyCrossingProtected := true }

theorem physical_kitaev_finite_wire_parity_branch_is_nonvacuous :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
      physicalKitaev2001FiniteWireParityBranchReadout := by
  have fixed :
      PhysicalFixedParityFractionalJosephsonAt
        physicalKitaev2001FiniteWireParityBranchReadout := by
    refine
      ⟨ModelSensitivity.direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response,
        ?_⟩
    norm_num [physicalKitaev2001FiniteWireParityBranchReadout]
  refine ⟨fixed, ?_⟩
  norm_num [physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_kitaev_finite_wire_avoided_crossing_is_nonvacuous :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
      physicalKitaev2001FiniteWireAvoidedCrossingReadout := by
  have fixed :
      PhysicalFixedParityFractionalJosephsonAt
        physicalKitaev2001FiniteWireAvoidedCrossingReadout := by
    refine
      ⟨ModelSensitivity.direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response,
        ?_⟩
    norm_num [physicalKitaev2001FiniteWireAvoidedCrossingReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]
  refine ⟨fixed, ?_⟩
  norm_num [physicalKitaev2001FiniteWireAvoidedCrossingReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_protected_helical_junction_is_nonvacuous :
    PhysicalFuKaneProtectedHelicalJosephsonAt
      physicalFuKane2009ProtectedHelicalJunctionReadout := by
  have fixed :
      PhysicalFixedParityFractionalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout := by
    refine
      ⟨ModelSensitivity.direct_sensitivity_model_exhibits_nonvacuous_fractional_josephson_response,
        ?_⟩
    norm_num [physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]
  refine ⟨fixed, ?_⟩
  norm_num [physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_magnetic_majorana_interface_is_nonvacuous :
    PhysicalFuKaneMagneticMajoranaInterfaceAt
      physicalFuKane2009MagneticInterfaceReadout := by
  norm_num [PhysicalFuKaneMagneticMajoranaInterfaceAt,
    physicalFuKane2009MagneticInterfaceReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_critical_interface_gap_closing_is_nonvacuous :
    PhysicalFuKaneCriticalMagneticInterfaceAt
      physicalFuKane2009CriticalInterfaceReadout := by
  norm_num [PhysicalFuKaneCriticalMagneticInterfaceAt,
    physicalFuKane2009CriticalInterfaceReadout,
    physicalFuKane2009MagneticInterfaceReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_thermal_telegraph_noise_is_nonvacuous :
    PhysicalFuKaneShortTimeTelegraphNoiseAt
      physicalFuKane2009ThermalTelegraphNoiseReadout := by
  norm_num [PhysicalFuKaneShortTimeTelegraphNoiseAt,
    physicalFuKane2009ThermalTelegraphNoiseReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_variable_range_hopping_noise_is_nonvacuous :
    PhysicalFuKaneShortTimeTelegraphNoiseAt
      physicalFuKane2009VariableRangeHoppingNoiseReadout := by
  norm_num [PhysicalFuKaneShortTimeTelegraphNoiseAt,
    physicalFuKane2009VariableRangeHoppingNoiseReadout,
    physicalFuKane2009ThermalTelegraphNoiseReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_long_time_equilibrium_current_is_nonvacuous :
    PhysicalFuKaneLongTimeEquilibriumCurrentAt
      physicalFuKane2009ThermalizedEquilibriumReadout := by
  norm_num [PhysicalFuKaneLongTimeEquilibriumCurrentAt,
    physicalFuKane2009ThermalizedEquilibriumReadout,
    physicalFuKane2009ThermalTelegraphNoiseReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_gapped_fractional_ac_response_is_nonvacuous :
    PhysicalFuKaneGappedFractionalACAt
      physicalFuKane2009GappedFractionalACReadout := by
  norm_num [PhysicalFuKaneGappedFractionalACAt,
    physicalFuKane2009GappedFractionalACReadout,
    physicalFuKane2009ThermalTelegraphNoiseReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem physical_fu_kane_conventional_point_contact_is_nonvacuous :
    PhysicalFuKaneConventionalPointContactControlAt
      physicalFuKane2009ConventionalPointContactReadout := by
  norm_num [PhysicalFuKaneConventionalPointContactControlAt,
    physicalFuKane2009ConventionalPointContactReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem kitaev_finite_wire_bulk_gap_allows_exponentially_split_avoided_crossing :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
        physicalKitaev2001FiniteWireParityBranchReadout ∧
      physicalKitaev2001FiniteWireParityBranchReadout.bulkGap = 2 ∧
        physicalKitaev2001FiniteWireParityBranchReadout.finiteEndTunneling =
            1 / 100 ∧
          physicalKitaev2001FiniteWireParityBranchReadout.finiteWireEnergySplitting =
              1 / 100 ∧
            physicalKitaev2001FiniteWireParityBranchReadout.crossingGap =
                1 / 100 ∧
              ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                  physicalKitaevMissingBulkGapControl ∧
                ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                    physicalKitaevZeroFiniteTunnelingControl ∧
                  ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                      physicalKitaevExactFiniteCrossingClaimedControl := by
  refine ⟨physical_kitaev_finite_wire_parity_branch_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalKitaevFiniteWireFractionalJosephsonAt,
      physicalKitaevMissingBulkGapControl,
      physicalKitaevZeroFiniteTunnelingControl,
      physicalKitaevExactFiniteCrossingClaimedControl,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem kitaev_parity_cycle_requires_open_ends_localization_and_opposite_eigenvalues :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
        physicalKitaev2001FiniteWireParityBranchReadout ∧
      physicalKitaev2001FiniteWireParityBranchReadout.evenPhaseCycleEigenvalue =
          1 ∧
        physicalKitaev2001FiniteWireParityBranchReadout.oddPhaseCycleEigenvalue =
            -1 ∧
          ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
              physicalKitaevMissingOpenEndsControl ∧
            ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                physicalKitaevUnsuppressedEndOverlapControl ∧
              ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                  physicalKitaevMissingLocalizedQuasiparticleControl ∧
                ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
                    physicalKitaevWrongOddParityCycleControl := by
  refine ⟨physical_kitaev_finite_wire_parity_branch_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalKitaevFiniteWireFractionalJosephsonAt,
      physicalKitaevMissingOpenEndsControl,
      physicalKitaevUnsuppressedEndOverlapControl,
      physicalKitaevMissingLocalizedQuasiparticleControl,
      physicalKitaevWrongOddParityCycleControl,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem kitaev_conditional_majorana_wire_signature_does_not_establish_a_material :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
        physicalKitaev2001FiniteWireParityBranchReadout ∧
      physicalKitaev2001FiniteWireParityBranchReadout.majoranaNumber = -1 ∧
        physicalKitaev2001FiniteWireParityBranchReadout.physicalMaterialRealizationEstablished =
            false ∧
          ¬PhysicalKitaevFiniteWireFractionalJosephsonAt
              physicalKitaevMaterialClaimedEstablishedControl := by
  refine ⟨physical_kitaev_finite_wire_parity_branch_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalKitaevFiniteWireFractionalJosephsonAt,
    physicalKitaevMaterialClaimedEstablishedControl,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem two_pi_local_return_and_four_pi_fixed_parity_current_remain_distinct :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
        physicalKitaev2001FiniteWireParityBranchReadout ∧
      PhysicalFuKaneProtectedHelicalJosephsonAt
          physicalFuKane2009ProtectedHelicalJunctionReadout ∧
        physicalKitaev2001FiniteWireParityBranchReadout.localHamiltonianPhasePeriod =
            2 ∧
          physicalKitaev2001FiniteWireParityBranchReadout.fixedSectorCurrentPhasePeriod =
              4 ∧
            physicalFuKane2009ProtectedHelicalJunctionReadout.localHamiltonianPhasePeriod =
                2 ∧
              physicalFuKane2009ProtectedHelicalJunctionReadout.fixedSectorCurrentPhasePeriod =
                  4 ∧
                ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                    physicalJosephsonWrongFixedSectorPeriodControl := by
  refine ⟨physical_kitaev_finite_wire_parity_branch_is_nonvacuous,
    physical_fu_kane_protected_helical_junction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalFuKaneProtectedHelicalJosephsonAt,
    PhysicalFixedParityFractionalJosephsonAt,
    physicalJosephsonWrongFixedSectorPeriodControl,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_helical_edge_differs_from_a_spin_degenerate_point_contact :
    PhysicalFuKaneProtectedHelicalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout ∧
      PhysicalFuKaneConventionalPointContactControlAt
          physicalFuKane2009ConventionalPointContactReadout ∧
        physicalFuKane2009ProtectedHelicalJunctionReadout.paritySectorCount =
            2 ∧
          physicalFuKane2009ConventionalPointContactReadout.paritySectorCount =
              4 ∧
            physicalFuKane2009ProtectedHelicalJunctionReadout.helicalBranchCurrentAmplitude =
                1 ∧
              physicalFuKane2009ConventionalPointContactReadout.conventionalCurrentAmplitude =
                  2 ∧
                ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                    physicalFuKaneOrdinaryWireClaimedHelicalControl ∧
                  ¬PhysicalFuKaneConventionalPointContactControlAt
                      physicalFuKaneConventionalCrossingClaimedProtectedControl := by
  refine ⟨physical_fu_kane_protected_helical_junction_is_nonvacuous,
    physical_fu_kane_conventional_point_contact_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneProtectedHelicalJosephsonAt,
      PhysicalFuKaneConventionalPointContactControlAt,
      physicalFuKaneOrdinaryWireClaimedHelicalControl,
      physicalFuKaneConventionalCrossingClaimedProtectedControl,
      physicalFuKane2009ConventionalPointContactReadout,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_crossing_protection_requires_local_parity_not_charge_conservation :
    PhysicalFuKaneProtectedHelicalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout ∧
      physicalFuKane2009ProtectedHelicalJunctionReadout.crossingGap = 0 ∧
        physicalFuKane2009ProtectedHelicalJunctionReadout.localFermionParityConserved =
            true ∧
          physicalFuKane2009ProtectedHelicalJunctionReadout.electricChargeLocallyConserved =
              false ∧
            ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                physicalJosephsonMissingParityConservationControl ∧
              ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                  physicalFuKaneAvoidedCrossingControl ∧
                ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                    physicalFuKaneLocalChargeConservationRequiredControl := by
  refine ⟨physical_fu_kane_protected_helical_junction_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneProtectedHelicalJosephsonAt,
      PhysicalFixedParityFractionalJosephsonAt,
      physicalJosephsonMissingParityConservationControl,
      physicalFuKaneAvoidedCrossingControl,
      physicalFuKaneLocalChargeConservationRequiredControl,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_andreev_branch_retains_transmission_amplitude_and_half_channel_current :
    PhysicalFuKaneProtectedHelicalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout ∧
      physicalFuKane2009ProtectedHelicalJunctionReadout.transmissionProbability =
          1 / 4 ∧
        physicalFuKane2009ProtectedHelicalJunctionReadout.transmissionAmplitude =
            1 / 2 ∧
          physicalFuKane2009ProtectedHelicalJunctionReadout.initialBranchEnergy =
              1 ∧
            physicalFuKane2009ProtectedHelicalJunctionReadout.twoPiBranchEnergy =
                -1 ∧
              physicalFuKane2009ProtectedHelicalJunctionReadout.helicalBranchCurrentAmplitude =
                  1 ∧
                physicalFuKane2009ProtectedHelicalJunctionReadout.oppositeBranchCurrentAmplitude =
                    -1 ∧
                  ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                      physicalFuKaneZeroTransmissionControl ∧
                    ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                        physicalFuKaneWrongTransmissionAmplitudeControl ∧
                      ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                          physicalFuKaneWrongCurrentAmplitudeControl := by
  refine ⟨physical_fu_kane_protected_helical_junction_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneProtectedHelicalJosephsonAt,
      physicalFuKaneZeroTransmissionControl,
      physicalFuKaneWrongTransmissionAmplitudeControl,
      physicalFuKaneWrongCurrentAmplitudeControl,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_two_pi_local_cycle_transfers_bulk_parity_without_global_return :
    PhysicalFuKaneProtectedHelicalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout ∧
      physicalFuKane2009ProtectedHelicalJunctionReadout.localHamiltonianReturnsAfterTwoPi =
          true ∧
        physicalFuKane2009ProtectedHelicalJunctionReadout.globalHamiltonianReturnsAfterTwoPi =
            false ∧
          physicalFuKane2009ProtectedHelicalJunctionReadout.localParityTransfer =
              1 ∧
            physicalFuKane2009ProtectedHelicalJunctionReadout.globalFermionParityConserved =
                true ∧
              ¬PhysicalFuKaneProtectedHelicalJosephsonAt
                  physicalFuKaneMissingBulkParityTransferControl := by
  refine ⟨physical_fu_kane_protected_helical_junction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalFuKaneProtectedHelicalJosephsonAt,
    physicalFuKaneMissingBulkParityTransferControl,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_magnetic_interface_requires_mass_domain_wall_and_printed_minimum_gap :
    PhysicalFuKaneMagneticMajoranaInterfaceAt
        physicalFuKane2009MagneticInterfaceReadout ∧
      physicalFuKane2009MagneticInterfaceReadout.superconductingPairingMagnitude =
          2 ∧
        physicalFuKane2009MagneticInterfaceReadout.magneticMass = 3 ∧
          physicalFuKane2009MagneticInterfaceReadout.chemicalPotential = 1 ∧
            physicalFuKane2009MagneticInterfaceReadout.magneticInterfaceGap =
                1 ∧
              ¬PhysicalFuKaneMagneticMajoranaInterfaceAt
                  physicalFuKaneWrongMagneticGapControl ∧
                ¬PhysicalFuKaneMagneticMajoranaInterfaceAt
                    physicalFuKaneMissingMassDomainWallControl := by
  refine ⟨physical_fu_kane_magnetic_majorana_interface_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneMagneticMajoranaInterfaceAt,
      physicalFuKaneWrongMagneticGapControl,
      physicalFuKaneMissingMassDomainWallControl,
      physicalFuKane2009MagneticInterfaceReadout,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_mass_equality_closes_the_interface_gap_without_a_localized_mode :
    PhysicalFuKaneCriticalMagneticInterfaceAt
        physicalFuKane2009CriticalInterfaceReadout ∧
      physicalFuKane2009CriticalInterfaceReadout.superconductingPairingMagnitude =
          2 ∧
        physicalFuKane2009CriticalInterfaceReadout.magneticMass = 2 ∧
          physicalFuKane2009CriticalInterfaceReadout.magneticInterfaceGap = 0 ∧
            physicalFuKane2009CriticalInterfaceReadout.majoranaInterfaceModePresent =
                false ∧
              ¬PhysicalFuKaneCriticalMagneticInterfaceAt
                  physicalFuKaneCriticalInterfaceClaimedGappedControl := by
  refine ⟨physical_fu_kane_critical_interface_gap_closing_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalFuKaneCriticalMagneticInterfaceAt,
    physicalFuKaneCriticalInterfaceClaimedGappedControl,
    physicalFuKane2009CriticalInterfaceReadout,
    physicalFuKane2009MagneticInterfaceReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_fractional_josephson_junction_does_not_require_a_magnetic_domain_wall :
    PhysicalFuKaneProtectedHelicalJosephsonAt
        physicalFuKane2009ProtectedHelicalJunctionReadout ∧
      PhysicalFuKaneMagneticMajoranaInterfaceAt
          physicalFuKane2009MagneticInterfaceReadout ∧
        physicalFuKane2009ProtectedHelicalJunctionReadout.magneticMass = 0 ∧
          physicalFuKane2009ProtectedHelicalJunctionReadout.magneticDomainWallPresent =
              false ∧
            physicalFuKane2009MagneticInterfaceReadout.magneticMass = 3 ∧
              physicalFuKane2009MagneticInterfaceReadout.magneticDomainWallPresent =
                true :=
  ⟨physical_fu_kane_protected_helical_junction_is_nonvacuous,
    physical_fu_kane_magnetic_majorana_interface_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩

theorem fu_kane_thermal_and_hopping_parity_switches_are_distinct_source_mechanisms :
    PhysicalFuKaneShortTimeTelegraphNoiseAt
        physicalFuKane2009ThermalTelegraphNoiseReadout ∧
      PhysicalFuKaneShortTimeTelegraphNoiseAt
          physicalFuKane2009VariableRangeHoppingNoiseReadout ∧
        physicalFuKane2009ThermalTelegraphNoiseReadout.paritySwitchingRate =
            1 / 100 ∧
          physicalFuKane2009VariableRangeHoppingNoiseReadout.paritySwitchingRate =
              1 / 200 ∧
            physicalFuKane2009ThermalTelegraphNoiseReadout.zeroFrequencyNoise =
                100 ∧
              physicalFuKane2009VariableRangeHoppingNoiseReadout.zeroFrequencyNoise =
                  200 ∧
                physicalFuKane2009ThermalTelegraphNoiseReadout.switchingMechanism ≠
                    physicalFuKane2009VariableRangeHoppingNoiseReadout.switchingMechanism ∧
                  ¬PhysicalFuKaneShortTimeTelegraphNoiseAt
                      physicalFuKaneThermalNoiseWithoutBathControl ∧
                    ¬PhysicalFuKaneShortTimeTelegraphNoiseAt
                        physicalFuKaneThermalNoiseWithoutSwitchingControl ∧
                      ¬PhysicalFuKaneShortTimeTelegraphNoiseAt
                          physicalFuKaneWrongTelegraphNoiseAmplitudeControl := by
  refine ⟨physical_fu_kane_thermal_telegraph_noise_is_nonvacuous,
    physical_fu_kane_variable_range_hopping_noise_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · decide
  all_goals
    norm_num [PhysicalFuKaneShortTimeTelegraphNoiseAt,
      physicalFuKaneThermalNoiseWithoutBathControl,
      physicalFuKaneThermalNoiseWithoutSwitchingControl,
      physicalFuKaneWrongTelegraphNoiseAmplitudeControl,
      physicalFuKane2009ThermalTelegraphNoiseReadout,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_finite_temperature_switching_restores_two_pi_equilibrium_current :
    PhysicalFuKaneShortTimeTelegraphNoiseAt
        physicalFuKane2009ThermalTelegraphNoiseReadout ∧
      PhysicalFuKaneLongTimeEquilibriumCurrentAt
          physicalFuKane2009ThermalizedEquilibriumReadout ∧
        physicalFuKane2009ThermalTelegraphNoiseReadout.fixedSectorCurrentPhasePeriod =
            4 ∧
          physicalFuKane2009ThermalizedEquilibriumReadout.equilibriumCurrentPhasePeriod =
              2 ∧
            physicalFuKane2009ThermalizedEquilibriumReadout.equilibriumCurrentAtCrossing =
                0 ∧
              physicalFuKane2009ThermalizedEquilibriumReadout.longTimeEquilibriumReached =
                  true ∧
                ¬PhysicalFuKaneShortTimeTelegraphNoiseAt
                    physicalFuKaneShortTimeClaimedThermalizedControl ∧
                  ¬PhysicalFuKaneLongTimeEquilibriumCurrentAt
                      physicalFuKaneWrongEquilibriumPeriodControl ∧
                    ¬PhysicalFuKaneLongTimeEquilibriumCurrentAt
                        physicalFuKaneLongTimeWithoutSwitchingControl := by
  refine ⟨physical_fu_kane_thermal_telegraph_noise_is_nonvacuous,
    physical_fu_kane_long_time_equilibrium_current_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneShortTimeTelegraphNoiseAt,
      PhysicalFuKaneLongTimeEquilibriumCurrentAt,
      physicalFuKaneShortTimeClaimedThermalizedControl,
      physicalFuKaneWrongEquilibriumPeriodControl,
      physicalFuKaneLongTimeWithoutSwitchingControl,
      physicalFuKane2009ThermalizedEquilibriumReadout,
      physicalFuKane2009ThermalTelegraphNoiseReadout,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_telegraph_noise_is_predicted_not_experimentally_observed :
    PhysicalFuKaneShortTimeTelegraphNoiseAt
        physicalFuKane2009ThermalTelegraphNoiseReadout ∧
      physicalFuKane2009ThermalTelegraphNoiseReadout.telegraphNoisePredicted =
          true ∧
        physicalFuKane2009ThermalTelegraphNoiseReadout.telegraphNoiseExperimentObserved =
            false ∧
          ¬PhysicalFuKaneShortTimeTelegraphNoiseAt
              physicalFuKaneTelegraphNoiseClaimedObservedControl := by
  refine ⟨physical_fu_kane_thermal_telegraph_noise_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalFuKaneShortTimeTelegraphNoiseAt,
    physicalFuKaneTelegraphNoiseClaimedObservedControl,
    physicalFuKane2009ThermalTelegraphNoiseReadout,
    physicalFuKane2009ProtectedHelicalJunctionReadout,
    physicalKitaev2001FiniteWireParityBranchReadout]

theorem fu_kane_fractional_ac_frequency_requires_switching_bias_and_continuum_window :
    PhysicalFuKaneGappedFractionalACAt
        physicalFuKane2009GappedFractionalACReadout ∧
      physicalFuKane2009GappedFractionalACReadout.paritySwitchingRate =
          1 / 100 ∧
        physicalFuKane2009GappedFractionalACReadout.voltage = 1 / 10 ∧
          physicalFuKane2009GappedFractionalACReadout.continuumSeparationGap =
              1 ∧
            physicalFuKane2009GappedFractionalACReadout.fractionalACFrequency =
                1 / 5 ∧
              physicalFuKane2009GappedFractionalACReadout.conventionalACFrequency =
                  2 / 5 ∧
                ¬PhysicalFuKaneGappedFractionalACAt
                    physicalFuKaneACMissingContinuumGapControl ∧
                  ¬PhysicalFuKaneGappedFractionalACAt
                      physicalFuKaneACAboveContinuumGapControl ∧
                    ¬PhysicalFuKaneGappedFractionalACAt
                        physicalFuKaneACDominatedBySwitchingControl ∧
                      ¬PhysicalFuKaneGappedFractionalACAt
                          physicalFuKaneACWrongFrequencyControl := by
  refine ⟨physical_fu_kane_gapped_fractional_ac_response_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFuKaneGappedFractionalACAt,
      physicalFuKaneACMissingContinuumGapControl,
      physicalFuKaneACAboveContinuumGapControl,
      physicalFuKaneACDominatedBySwitchingControl,
      physicalFuKaneACWrongFrequencyControl,
      physicalFuKane2009GappedFractionalACReadout,
      physicalFuKane2009ThermalTelegraphNoiseReadout,
      physicalFuKane2009ProtectedHelicalJunctionReadout,
      physicalKitaev2001FiniteWireParityBranchReadout]

theorem kitaev_finite_avoided_crossing_and_fu_kane_parity_protected_crossing_differ :
    PhysicalKitaevFiniteWireFractionalJosephsonAt
        physicalKitaev2001FiniteWireAvoidedCrossingReadout ∧
      PhysicalFuKaneProtectedHelicalJosephsonAt
          physicalFuKane2009ProtectedHelicalJunctionReadout ∧
        physicalKitaev2001FiniteWireAvoidedCrossingReadout.crossingGap =
            1 / 100 ∧
          physicalFuKane2009ProtectedHelicalJunctionReadout.crossingGap =
              0 ∧
            physicalKitaev2001FiniteWireAvoidedCrossingReadout.zeroEnergyCrossingProtected =
                false ∧
              physicalFuKane2009ProtectedHelicalJunctionReadout.zeroEnergyCrossingProtected =
                true :=
  ⟨physical_kitaev_finite_wire_avoided_crossing_is_nonvacuous,
    physical_fu_kane_protected_helical_junction_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩

theorem josephson_source_overclaims_remain_epistemically_open :
    physicalFractionalJosephsonInterpretationPossibility.TentativeAt
        physicalFractionalJosephsonInterpretationEstablishment
          .aBulkGapImpliesExactFiniteWireDegeneracy
            .kitaev2001SpinlessWire ∧
      physicalFractionalJosephsonInterpretationPossibility.TentativeAt
          physicalFractionalJosephsonInterpretationEstablishment
            .everyFiniteKitaevJunctionHasAnExactlyGaplessCrossing
              .kitaev2001SpinlessWire ∧
        physicalFractionalJosephsonInterpretationPossibility.TentativeAt
            physicalFractionalJosephsonInterpretationEstablishment
              .speculativeWireMaterialIsAnEstablishedRealization
                .kitaev2001SpinlessWire ∧
          physicalFractionalJosephsonInterpretationPossibility.TentativeAt
              physicalFractionalJosephsonInterpretationEstablishment
                .twoParitySectorsAutomaticallyConserveLocalParity
                  .fuKane2009HelicalEdge ∧
            physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                physicalFractionalJosephsonInterpretationEstablishment
                  .twoPiLocalHamiltonianForcesTwoPiFixedSectorCurrent
                    .fuKane2009HelicalEdge ∧
              physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                  physicalFractionalJosephsonInterpretationEstablishment
                    .localChargeConservationIsRequiredForParityProtection
                      .fuKane2009HelicalEdge ∧
                physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                    physicalFractionalJosephsonInterpretationEstablishment
                      .helicalEdgeIsAnOrdinarySpinDegenerateContact
                        .fuKane2009HelicalEdge ∧
                  physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                      physicalFractionalJosephsonInterpretationEstablishment
                        .aMagneticInterfaceIsRequiredForEveryFourPiJunction
                          .fuKane2009HelicalEdge ∧
                    physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                        physicalFractionalJosephsonInterpretationEstablishment
                          .fixedParityFourPiCurrentSurvivesLongTimeThermalization
                            .fuKane2009HelicalEdge ∧
                      physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                          physicalFractionalJosephsonInterpretationEstablishment
                            .zeroTemperatureParityConservationForbidsThermalBathSwitching
                              .fuKane2009HelicalEdge ∧
                        physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                            physicalFractionalJosephsonInterpretationEstablishment
                              .predictedTelegraphNoiseIsAnObservedExperiment
                                .fuKane2009HelicalEdge ∧
                          physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                              physicalFractionalJosephsonInterpretationEstablishment
                                .arbitraryBiasAutomaticallyProducesFractionalACResponse
                                  .fuKane2009HelicalEdge ∧
                            physicalFractionalJosephsonInterpretationPossibility.TentativeAt
                                physicalFractionalJosephsonInterpretationEstablishment
                                  .aZeroContinuumGapSupportsTheIsolatedACRegime
                                    .fuKane2009HelicalEdge := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalFractionalJosephsonInterpretationPossibility,
    physicalFractionalJosephsonInterpretationEstablishment]

theorem
    fractional_josephson_distinguishes_finite_wire_helical_parity_anomaly_thermal_switching_and_ac_scope :
    PhysicalSourceFractionalJosephsonAt
        .kitaev2001SpinlessWire
          physicalKitaev2001FiniteWireParityBranchReadout ∧
      PhysicalSourceFractionalJosephsonAt
          .kitaev2001SpinlessWire
            physicalKitaev2001FiniteWireAvoidedCrossingReadout ∧
        PhysicalSourceFractionalJosephsonAt
            .fuKane2009HelicalEdge
              physicalFuKane2009ProtectedHelicalJunctionReadout ∧
          PhysicalFuKaneMagneticMajoranaInterfaceAt
              physicalFuKane2009MagneticInterfaceReadout ∧
            PhysicalFuKaneCriticalMagneticInterfaceAt
                physicalFuKane2009CriticalInterfaceReadout ∧
              PhysicalFuKaneShortTimeTelegraphNoiseAt
                  physicalFuKane2009ThermalTelegraphNoiseReadout ∧
                PhysicalFuKaneShortTimeTelegraphNoiseAt
                    physicalFuKane2009VariableRangeHoppingNoiseReadout ∧
                  PhysicalFuKaneLongTimeEquilibriumCurrentAt
                      physicalFuKane2009ThermalizedEquilibriumReadout ∧
                    PhysicalFuKaneGappedFractionalACAt
                        physicalFuKane2009GappedFractionalACReadout ∧
                      PhysicalFuKaneConventionalPointContactControlAt
                          physicalFuKane2009ConventionalPointContactReadout ∧
                        physicalKitaev2001FiniteWireParityBranchReadout.crossingGap =
                            1 / 100 ∧
                          physicalFuKane2009ProtectedHelicalJunctionReadout.crossingGap =
                              0 ∧
                            physicalFuKane2009ThermalizedEquilibriumReadout.equilibriumCurrentPhasePeriod =
                                2 ∧
                              physicalFuKane2009GappedFractionalACReadout.fractionalACFrequency =
                                1 / 5 := by
  exact
    ⟨⟨rfl, physical_kitaev_finite_wire_parity_branch_is_nonvacuous⟩,
      ⟨rfl, physical_kitaev_finite_wire_avoided_crossing_is_nonvacuous⟩,
      ⟨rfl, physical_fu_kane_protected_helical_junction_is_nonvacuous⟩,
      physical_fu_kane_magnetic_majorana_interface_is_nonvacuous,
      physical_fu_kane_critical_interface_gap_closing_is_nonvacuous,
      physical_fu_kane_thermal_telegraph_noise_is_nonvacuous,
      physical_fu_kane_variable_range_hopping_noise_is_nonvacuous,
      physical_fu_kane_long_time_equilibrium_current_is_nonvacuous,
      physical_fu_kane_gapped_fractional_ac_response_is_nonvacuous,
      physical_fu_kane_conventional_point_contact_is_nonvacuous,
      rfl, rfl, rfl, rfl⟩

end Countermodels

end ParityResolvedFractionalJosephsonContext




end PhysicsLogic.Framework
