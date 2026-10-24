import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source-Qualified Canonical Gibbs Normalization

Jaynes's 1957 discrete maximum-entropy argument and Metropolis et al.'s 1953
configuration-space canonical integral both retain a positive partition
denominator and normalized exponential energy weights. They do not derive
that common structure by the same argument: Jaynes uses constrained epistemic
inference, while Metropolis starts from a canonical phase-space average and
separates its momentum integrals.

The normalization functional remains explicit so a finite state sum cannot
be silently substituted for a continuum configuration integral. In
particular, continuous probability densities need not be bounded by one,
and Jaynes's energy multiplier is not required to be positive. Neither
maximum-entropy optimality nor detailed-balance sampling is promoted to a
shared consequence.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uSystem uState uDistribution uEnergy uRegime uDerivation

/-- Distinct source arguments that can yield the same normalized energy law. -/
inductive CanonicalGibbsDerivationBranch where
  | discreteMaximumEntropyInference
  | continuousConfigurationEnsemble
deriving DecidableEq, Repr

/-- A state-list sum and a configuration-space integral are different data. -/
inductive CanonicalNormalizationKind where
  | finiteEnumeratedEnergySum
  | continuumConfigurationIntegral
deriving DecidableEq, Repr

structure CanonicalGibbsConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Distribution : Type uDistribution)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  system : System
  distribution : Distribution
  energy : Energy
  regime : Regime
  branch : CanonicalGibbsDerivationBranch
  normalization : CanonicalNormalizationKind
  inverseTemperature : Real
  partitionValue : Real

structure CanonicalGibbsSourceConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Distribution : Type uDistribution)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  gibbsConstraint :
    CanonicalGibbsConstraint System State Distribution Energy Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure CanonicalGibbsPhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Distribution : Type uDistribution)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  system : System
  distribution : Distribution
  energy : Energy
  regime : Regime
  branch : CanonicalGibbsDerivationBranch
  normalization : CanonicalNormalizationKind

/-- Proof-free selected physical data and their indexed source relations. -/
structure CanonicalGibbsContext
    (System : Type uSystem)
    (State : Type uState)
    (Distribution : Type uDistribution)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedDistribution : Distribution
  selectedEnergy : Energy
  selectedRegime : Regime
  selectedBranch : CanonicalGibbsDerivationBranch
  selectedNormalization : CanonicalNormalizationKind
  selectedInverseTemperature : Real
  selectedPartitionValue : Real
  validity : ValidityContext System Regime
  stateAdmissibleAt : State -> System -> Regime -> Prop
  stateEnergyValueAt : Energy -> State -> Real
  probabilityValueAt : Distribution -> State -> Real
  normalizationValueAt : (State -> Real) -> System -> Regime -> Real
  energySpectrumSelectedAt : Energy -> System -> Regime -> Prop
  distributionSelectedAt : Distribution -> System -> Regime -> Prop
  branchSupportsNormalizationAt :
    CanonicalGibbsDerivationBranch -> CanonicalNormalizationKind ->
      System -> Regime -> Prop
  sourceCanonicalCalculationCompletedAt :
    CanonicalGibbsDerivationBranch -> Distribution -> Energy ->
      Real -> Real -> System -> Regime -> Prop

namespace CanonicalGibbsContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Distribution : Type uDistribution}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}

def selectedCanonicalGibbsConstraint
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    CanonicalGibbsConstraint System State Distribution Energy Regime where
  system := context.selectedSystem
  distribution := context.selectedDistribution
  energy := context.selectedEnergy
  regime := context.selectedRegime
  branch := context.selectedBranch
  normalization := context.selectedNormalization
  inverseTemperature := context.selectedInverseTemperature
  partitionValue := context.selectedPartitionValue

def selectedCanonicalGibbsSourceConstraint
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CanonicalGibbsSourceConstraint
      System State Distribution Energy Regime Derivation where
  gibbsConstraint := context.selectedCanonicalGibbsConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedCanonicalGibbsPhenomenon
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    CanonicalGibbsPhenomenon System State Distribution Energy Regime where
  system := context.selectedSystem
  distribution := context.selectedDistribution
  energy := context.selectedEnergy
  regime := context.selectedRegime
  branch := context.selectedBranch
  normalization := context.selectedNormalization

noncomputable def canonicalBoltzmannWeightAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    (state : State) : Real :=
  Real.exp
    (-context.selectedInverseTemperature *
      context.stateEnergyValueAt context.selectedEnergy state)

/-- Validity, physical selections, the exact normalization branch, and a
genuinely inhabited selected domain. -/
def SelectedCanonicalGibbsSetupAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  context.validity.validAt context.selectedSystem context.selectedRegime /\
    context.energySpectrumSelectedAt
        context.selectedEnergy context.selectedSystem context.selectedRegime /\
      context.distributionSelectedAt
          context.selectedDistribution context.selectedSystem
            context.selectedRegime /\
        context.branchSupportsNormalizationAt
            context.selectedBranch context.selectedNormalization
              context.selectedSystem context.selectedRegime /\
          exists state,
            context.stateAdmissibleAt
              state context.selectedSystem context.selectedRegime

/-- The partition function is the selected normalization of the actual
exponential energy weight and cannot be zero or negative. -/
def SelectedCanonicalPartitionFormulaAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  0 < context.selectedPartitionValue /\
    context.normalizationValueAt
        context.canonicalBoltzmannWeightAt
        context.selectedSystem context.selectedRegime =
      context.selectedPartitionValue

/-- The selected probability or probability density is normalized by its own
physical sum or measure integral. -/
def SelectedNormalizedCanonicalWeightsAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  (forall state,
    context.stateAdmissibleAt
        state context.selectedSystem context.selectedRegime ->
      context.probabilityValueAt context.selectedDistribution state =
        context.canonicalBoltzmannWeightAt state /
          context.selectedPartitionValue) /\
    context.normalizationValueAt
        (context.probabilityValueAt context.selectedDistribution)
        context.selectedSystem context.selectedRegime = 1

def SelectedCanonicalGibbsCalculationAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  context.sourceCanonicalCalculationCompletedAt
    context.selectedBranch context.selectedDistribution context.selectedEnergy
      context.selectedInverseTemperature context.selectedPartitionValue
        context.selectedSystem context.selectedRegime

def NonvacuousCanonicalGibbsNormalizationAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  context.SelectedCanonicalGibbsSetupAt /\
    context.SelectedCanonicalPartitionFormulaAt /\
      context.SelectedNormalizedCanonicalWeightsAt /\
        context.SelectedCanonicalGibbsCalculationAt

theorem selected_canonical_gibbs_components_realize_nonvacuous_normalization
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    (setup : context.SelectedCanonicalGibbsSetupAt)
    (partition : context.SelectedCanonicalPartitionFormulaAt)
    (weights : context.SelectedNormalizedCanonicalWeightsAt)
    (calculation : context.SelectedCanonicalGibbsCalculationAt) :
    context.NonvacuousCanonicalGibbsNormalizationAt :=
  ⟨setup, partition, weights, calculation⟩

theorem nonvacuous_canonical_gibbs_normalization_retains_every_component
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    (realized : context.NonvacuousCanonicalGibbsNormalizationAt) :
    context.SelectedCanonicalGibbsSetupAt /\
      context.SelectedCanonicalPartitionFormulaAt /\
        context.SelectedNormalizedCanonicalWeightsAt /\
          context.SelectedCanonicalGibbsCalculationAt :=
  realized

theorem normalized_canonical_gibbs_weights_are_strictly_positive
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    (realized : context.NonvacuousCanonicalGibbsNormalizationAt)
    (state : State)
    (admissible :
      context.stateAdmissibleAt
        state context.selectedSystem context.selectedRegime) :
    0 < context.probabilityValueAt context.selectedDistribution state := by
  rw [realized.2.2.1.1 state admissible]
  exact div_pos (Real.exp_pos _) realized.2.1.1

def toStructuralExplanationContext
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    StructuralExplanationContext
      (CanonicalGibbsContext System State Distribution Energy Regime)
      (CanonicalGibbsConstraint System State Distribution Energy Regime)
      (CanonicalGibbsPhenomenon System State Distribution Energy Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedCanonicalGibbsConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousCanonicalGibbsNormalizationAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedCanonicalGibbsPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedCanonicalPartitionFormulaAt /\
            candidate.SelectedNormalizedCanonicalWeightsAt

def toSourceStructuralExplanationContext
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CanonicalGibbsContext System State Distribution Energy Regime)
      (CanonicalGibbsSourceConstraint
        System State Distribution Energy Regime Derivation)
      (CanonicalGibbsPhenomenon System State Distribution Energy Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedCanonicalGibbsSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedCanonicalGibbsConstraint regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralCanonicalGibbsExplanationAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedCanonicalGibbsPhenomenon context.selectedRegime

def SourceStructuralCanonicalGibbsExplanationAt
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedCanonicalGibbsPhenomenon context.selectedRegime

theorem nonvacuous_canonical_gibbs_normalization_realizes_structural_explanation
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    (realized : context.NonvacuousCanonicalGibbsNormalizationAt) :
    context.DirectStructuralCanonicalGibbsExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedCanonicalGibbsConstraint
        context.selectedCanonicalGibbsPhenomenon context.selectedRegime
  · exact ⟨rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1, established.2.2.1⟩

theorem source_derivation_and_nonvacuous_canonical_gibbs_realize_source_explanation
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (realized : context.NonvacuousCanonicalGibbsNormalizationAt) :
    context.SourceStructuralCanonicalGibbsExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedCanonicalGibbsSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedCanonicalGibbsPhenomenon context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1, established.2.2.1⟩

theorem source_structural_canonical_gibbs_explanation_exposes_derivation
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCanonicalGibbsExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem source_canonical_gibbs_explanation_entails_ordinary_explanation
    (context : CanonicalGibbsContext System State Distribution Energy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCanonicalGibbsExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralCanonicalGibbsExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.nonvacuous_canonical_gibbs_normalization_realizes_structural_explanation
      satisfies.2.2.2.2.2.2.2

namespace Countermodels

inductive PhysicalCanonicalSystem where
  | jaynesEnumeratedEnergyLevels
  | metropolisFinitePeriodicCell
  | outsideSourceDomain
deriving DecidableEq, Repr

inductive PhysicalCanonicalState where
  | groundConfiguration
  | excitedConfiguration
  | inadmissibleConfiguration
deriving DecidableEq, Repr

inductive PhysicalCanonicalDistribution where
  | jaynesMaximumEntropyAssignment
  | metropolisConfigurationDensity
  | unnormalizedControl
deriving DecidableEq, Repr

inductive PhysicalCanonicalEnergy where
  | selectedEnergyLevels
  | uncontrolledEnergy
deriving DecidableEq, Repr

inductive PhysicalCanonicalRegime where
  | constrainedEpistemicInference
  | finitePeriodicCanonicalEnsemble
  | outsideSourceRegime
deriving DecidableEq, Repr

abbrev PhysicalCanonicalGibbsContext :=
  CanonicalGibbsContext
    PhysicalCanonicalSystem PhysicalCanonicalState
      PhysicalCanonicalDistribution PhysicalCanonicalEnergy
        PhysicalCanonicalRegime

/-- The discrete witness deliberately has a negative energy multiplier:
Jaynes's constrained inference does not require positive inverse temperature. -/
noncomputable def physicalJaynesCanonicalGibbsContext :
    PhysicalCanonicalGibbsContext where
  selectedSystem := .jaynesEnumeratedEnergyLevels
  selectedDistribution := .jaynesMaximumEntropyAssignment
  selectedEnergy := .selectedEnergyLevels
  selectedRegime := .constrainedEpistemicInference
  selectedBranch := .discreteMaximumEntropyInference
  selectedNormalization := .finiteEnumeratedEnergySum
  selectedInverseTemperature := -1
  selectedPartitionValue := 3
  validity.validAt := fun system regime =>
    match system, regime with
    | .jaynesEnumeratedEnergyLevels, .constrainedEpistemicInference => True
    | .metropolisFinitePeriodicCell, .finitePeriodicCanonicalEnsemble => True
    | _, _ => False
  stateAdmissibleAt := fun state system regime =>
    match state, system, regime with
    | .groundConfiguration, .jaynesEnumeratedEnergyLevels,
        .constrainedEpistemicInference => True
    | .excitedConfiguration, .jaynesEnumeratedEnergyLevels,
        .constrainedEpistemicInference => True
    | .groundConfiguration, .metropolisFinitePeriodicCell,
        .finitePeriodicCanonicalEnsemble => True
    | .excitedConfiguration, .metropolisFinitePeriodicCell,
        .finitePeriodicCanonicalEnsemble => True
    | _, _, _ => False
  stateEnergyValueAt := fun energy state =>
    match energy, state with
    | .selectedEnergyLevels, .groundConfiguration => 0
    | .selectedEnergyLevels, .excitedConfiguration => Real.log 2
    | _, _ => 0
  probabilityValueAt := fun distribution state =>
    match distribution, state with
    | .jaynesMaximumEntropyAssignment, .groundConfiguration => 1 / 3
    | .jaynesMaximumEntropyAssignment, .excitedConfiguration => 2 / 3
    | .metropolisConfigurationDensity, .groundConfiguration => 4 / 3
    | .metropolisConfigurationDensity, .excitedConfiguration => 2 / 3
    | _, _ => 0
  normalizationValueAt := fun values system regime =>
    match system, regime with
    | .jaynesEnumeratedEnergyLevels, .constrainedEpistemicInference =>
        values .groundConfiguration + values .excitedConfiguration
    | .metropolisFinitePeriodicCell, .finitePeriodicCanonicalEnsemble =>
        (values .groundConfiguration + values .excitedConfiguration) / 2
    | _, _ => 0
  energySpectrumSelectedAt := fun energy system regime =>
    match energy, system, regime with
    | .selectedEnergyLevels, .jaynesEnumeratedEnergyLevels,
        .constrainedEpistemicInference => True
    | .selectedEnergyLevels, .metropolisFinitePeriodicCell,
        .finitePeriodicCanonicalEnsemble => True
    | _, _, _ => False
  distributionSelectedAt := fun distribution system regime =>
    match distribution, system, regime with
    | .jaynesMaximumEntropyAssignment, .jaynesEnumeratedEnergyLevels,
        .constrainedEpistemicInference => True
    | .metropolisConfigurationDensity, .metropolisFinitePeriodicCell,
        .finitePeriodicCanonicalEnsemble => True
    | _, _, _ => False
  branchSupportsNormalizationAt := fun branch normalization system regime =>
    match branch, normalization, system, regime with
    | .discreteMaximumEntropyInference, .finiteEnumeratedEnergySum,
        .jaynesEnumeratedEnergyLevels, .constrainedEpistemicInference => True
    | .continuousConfigurationEnsemble, .continuumConfigurationIntegral,
        .metropolisFinitePeriodicCell,
          .finitePeriodicCanonicalEnsemble => True
    | _, _, _, _ => False
  sourceCanonicalCalculationCompletedAt :=
    fun branch distribution energy inverseTemperature partition system regime =>
      match branch, distribution, energy, system, regime with
      | .discreteMaximumEntropyInference, .jaynesMaximumEntropyAssignment,
          .selectedEnergyLevels, .jaynesEnumeratedEnergyLevels,
            .constrainedEpistemicInference =>
          inverseTemperature = -1 /\ partition = 3
      | .continuousConfigurationEnsemble, .metropolisConfigurationDensity,
          .selectedEnergyLevels, .metropolisFinitePeriodicCell,
            .finitePeriodicCanonicalEnsemble =>
          inverseTemperature = 1 /\ partition = 3 / 4
      | _, _, _, _, _ => False

/-- The integral witness uses a measure of one half on each representative
configuration, so its normalized ground-state density is greater than one. -/
noncomputable def physicalMetropolisCanonicalGibbsContext :
    PhysicalCanonicalGibbsContext :=
  { physicalJaynesCanonicalGibbsContext with
    selectedSystem := .metropolisFinitePeriodicCell
    selectedDistribution := .metropolisConfigurationDensity
    selectedRegime := .finitePeriodicCanonicalEnsemble
    selectedBranch := .continuousConfigurationEnsemble
    selectedNormalization := .continuumConfigurationIntegral
    selectedInverseTemperature := 1
    selectedPartitionValue := 3 / 4 }

theorem physical_jaynes_canonical_gibbs_route_is_nonvacuous :
    physicalJaynesCanonicalGibbsContext
      |>.NonvacuousCanonicalGibbsNormalizationAt := by
  have exponential : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ⟨.groundConfiguration, ?_⟩⟩ <;>
      simp [physicalJaynesCanonicalGibbsContext]
  · constructor
    · norm_num [physicalJaynesCanonicalGibbsContext]
    · change
        Real.exp (-(-1 : Real) * 0) +
            Real.exp (-(-1 : Real) * Real.log 2) = 3
      simp only [neg_neg, one_mul, mul_zero, Real.exp_zero, exponential]
      norm_num
  · constructor
    · intro state admissible
      cases state with
      | groundConfiguration =>
          change (1 : Real) / 3 = Real.exp (-(-1 : Real) * 0) / 3
          norm_num
      | excitedConfiguration =>
          change
            (2 : Real) / 3 =
              Real.exp (-(-1 : Real) * Real.log 2) / 3
          rw [neg_neg, one_mul, exponential]
      | inadmissibleConfiguration =>
          simp [physicalJaynesCanonicalGibbsContext] at admissible
    · change (1 : Real) / 3 + 2 / 3 = 1
      norm_num
  · norm_num [SelectedCanonicalGibbsCalculationAt,
      physicalJaynesCanonicalGibbsContext]

theorem physical_metropolis_canonical_gibbs_route_is_nonvacuous :
    physicalMetropolisCanonicalGibbsContext
      |>.NonvacuousCanonicalGibbsNormalizationAt := by
  have exponential : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  have negativeExponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, exponential]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ⟨.groundConfiguration, ?_⟩⟩ <;>
      simp [physicalMetropolisCanonicalGibbsContext,
        physicalJaynesCanonicalGibbsContext]
  · constructor
    · norm_num [physicalMetropolisCanonicalGibbsContext]
    · change
        (Real.exp (-(1 : Real) * 0) +
            Real.exp (-(1 : Real) * Real.log 2)) / 2 = 3 / 4
      rw [mul_zero, Real.exp_zero, neg_one_mul, negativeExponential]
      norm_num
  · constructor
    · intro state admissible
      cases state with
      | groundConfiguration =>
          change
            (4 : Real) / 3 =
              Real.exp (-(1 : Real) * 0) / (3 / 4)
          simp only [mul_zero, Real.exp_zero]
          norm_num
      | excitedConfiguration =>
          change
            (2 : Real) / 3 =
              Real.exp (-(1 : Real) * Real.log 2) / (3 / 4)
          rw [neg_one_mul, negativeExponential]
          norm_num
      | inadmissibleConfiguration =>
          simp [physicalMetropolisCanonicalGibbsContext,
            physicalJaynesCanonicalGibbsContext] at admissible
    · change ((4 : Real) / 3 + 2 / 3) / 2 = 1
      norm_num
  · norm_num [SelectedCanonicalGibbsCalculationAt,
      physicalMetropolisCanonicalGibbsContext,
        physicalJaynesCanonicalGibbsContext]

theorem negative_energy_multiplier_does_not_obstruct_normalized_gibbs_inference :
    (physicalJaynesCanonicalGibbsContext
        |>.NonvacuousCanonicalGibbsNormalizationAt) /\
      physicalJaynesCanonicalGibbsContext.selectedInverseTemperature < 0 := by
  exact ⟨physical_jaynes_canonical_gibbs_route_is_nonvacuous, by
    norm_num [physicalJaynesCanonicalGibbsContext]⟩

theorem normalized_configuration_density_need_not_be_bounded_by_one :
    (physicalMetropolisCanonicalGibbsContext
        |>.NonvacuousCanonicalGibbsNormalizationAt) /\
      1 < physicalMetropolisCanonicalGibbsContext.probabilityValueAt
        .metropolisConfigurationDensity .groundConfiguration := by
  exact ⟨physical_metropolis_canonical_gibbs_route_is_nonvacuous, by
    norm_num [physicalMetropolisCanonicalGibbsContext,
      physicalJaynesCanonicalGibbsContext]⟩

inductive PhysicalCanonicalGibbsSource where
  | jaynes1957
  | metropolis1953
deriving DecidableEq, Repr

inductive PhysicalCanonicalScopeClaim where
  | discreteMaximumEntropyInference
  | configurationSpaceCanonicalAverage
  | targetAloneEstablishesDetailedBalance
  | microscopicDynamicsDerivedFromInference
  | finiteSamplingConvergenceRate
  | exactThermodynamicLimitEquationOfState
deriving DecidableEq, Repr

/-- Source-valued physical readout; the continuum measure and observable
numerator remain explicit rather than being replaced by a normalization tag. -/
structure PhysicalCanonicalGibbsSourceReadout where
  source : PhysicalCanonicalGibbsSource
  branch : CanonicalGibbsDerivationBranch
  normalization : CanonicalNormalizationKind
  inverseTemperatureValue : Real
  thermalEnergyValue : Real
  normalizationMultiplierValue : Real
  firstEnergyValue : Real
  secondEnergyValue : Real
  firstMeasureWeightValue : Real
  secondMeasureWeightValue : Real
  partitionValue : Real
  firstProbabilityValue : Real
  secondProbabilityValue : Real
  firstObservableValue : Real
  secondObservableValue : Real
  observableAverageValue : Real
  maximumEntropyEstablished : Bool
  epistemicProbabilityEstablished : Bool
  velocityIndependentForcesEstablished : Bool
  momentumIntegralsSeparated : Bool
  finitePeriodicCellSelected : Bool
  targetAloneEstablishesDetailedBalance : Bool
  microscopicDynamicsEstablished : Bool
  finiteConvergenceRateEstablished : Bool
  exactThermodynamicLimitEstablished : Bool

noncomputable def firstBoltzmannWeight
    (readout : PhysicalCanonicalGibbsSourceReadout) : Real :=
  Real.exp (-readout.inverseTemperatureValue * readout.firstEnergyValue)

noncomputable def secondBoltzmannWeight
    (readout : PhysicalCanonicalGibbsSourceReadout) : Real :=
  Real.exp (-readout.inverseTemperatureValue * readout.secondEnergyValue)

/-- Jaynes I, p. 623 equations (2.4), (2.6), and (2.7), including their
epistemic maximum-entropy scope and the absence of a dynamical conclusion. -/
def PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
    (readout : PhysicalCanonicalGibbsSourceReadout) : Prop :=
  readout.source = .jaynes1957 /\
    readout.branch = .discreteMaximumEntropyInference /\
      readout.normalization = .finiteEnumeratedEnergySum /\
        0 < readout.partitionValue /\
          readout.normalizationMultiplierValue =
              Real.log readout.partitionValue /\
            readout.firstProbabilityValue =
                Real.exp
                  (-readout.normalizationMultiplierValue -
                    readout.inverseTemperatureValue *
                      readout.firstEnergyValue) /\
              readout.secondProbabilityValue =
                  Real.exp
                    (-readout.normalizationMultiplierValue -
                      readout.inverseTemperatureValue *
                        readout.secondEnergyValue) /\
                readout.partitionValue =
                    firstBoltzmannWeight readout +
                      secondBoltzmannWeight readout /\
                  readout.firstProbabilityValue +
                      readout.secondProbabilityValue = 1 /\
                    readout.maximumEntropyEstablished = true /\
                      readout.epistemicProbabilityEstablished = true /\
                        readout.microscopicDynamicsEstablished = false

/-- Metropolis et al., p. 1088 equation (2), after the stated momentum
separation: the partition, probability density, and observable average all
use the same positive configuration-space measure. -/
def PhysicalMetropolisConfigurationIntegralCanonicalAt
    (readout : PhysicalCanonicalGibbsSourceReadout) : Prop :=
  readout.source = .metropolis1953 /\
    readout.branch = .continuousConfigurationEnsemble /\
      readout.normalization = .continuumConfigurationIntegral /\
        0 < readout.thermalEnergyValue /\
          readout.inverseTemperatureValue = 1 / readout.thermalEnergyValue /\
            0 < readout.firstMeasureWeightValue /\
              0 < readout.secondMeasureWeightValue /\
                0 < readout.partitionValue /\
                  readout.partitionValue =
                      readout.firstMeasureWeightValue *
                          firstBoltzmannWeight readout +
                        readout.secondMeasureWeightValue *
                          secondBoltzmannWeight readout /\
                    readout.firstProbabilityValue =
                        firstBoltzmannWeight readout /
                          readout.partitionValue /\
                      readout.secondProbabilityValue =
                          secondBoltzmannWeight readout /
                            readout.partitionValue /\
                        readout.firstMeasureWeightValue *
                              readout.firstProbabilityValue +
                            readout.secondMeasureWeightValue *
                              readout.secondProbabilityValue = 1 /\
                          readout.observableAverageValue =
                              (readout.firstMeasureWeightValue *
                                  readout.firstObservableValue *
                                    firstBoltzmannWeight readout +
                                readout.secondMeasureWeightValue *
                                  readout.secondObservableValue *
                                    secondBoltzmannWeight readout) /
                                readout.partitionValue /\
                            readout.velocityIndependentForcesEstablished =
                                true /\
                              readout.momentumIntegralsSeparated = true /\
                                readout.finitePeriodicCellSelected = true /\
                                  readout.maximumEntropyEstablished = false /\
                                    readout.targetAloneEstablishesDetailedBalance =
                                        false /\
                                      readout.microscopicDynamicsEstablished =
                                          false /\
                                        readout.finiteConvergenceRateEstablished =
                                            false /\
                                          readout.exactThermodynamicLimitEstablished =
                                            false

noncomputable def physicalJaynes1957CanonicalReadout :
    PhysicalCanonicalGibbsSourceReadout where
  source := .jaynes1957
  branch := .discreteMaximumEntropyInference
  normalization := .finiteEnumeratedEnergySum
  inverseTemperatureValue := -1
  thermalEnergyValue := 0
  normalizationMultiplierValue := Real.log 3
  firstEnergyValue := 0
  secondEnergyValue := Real.log 2
  firstMeasureWeightValue := 1
  secondMeasureWeightValue := 1
  partitionValue := 3
  firstProbabilityValue := 1 / 3
  secondProbabilityValue := 2 / 3
  firstObservableValue := 0
  secondObservableValue := 0
  observableAverageValue := 0
  maximumEntropyEstablished := true
  epistemicProbabilityEstablished := true
  velocityIndependentForcesEstablished := false
  momentumIntegralsSeparated := false
  finitePeriodicCellSelected := false
  targetAloneEstablishesDetailedBalance := false
  microscopicDynamicsEstablished := false
  finiteConvergenceRateEstablished := false
  exactThermodynamicLimitEstablished := false

noncomputable def physicalMetropolis1953CanonicalReadout :
    PhysicalCanonicalGibbsSourceReadout where
  source := .metropolis1953
  branch := .continuousConfigurationEnsemble
  normalization := .continuumConfigurationIntegral
  inverseTemperatureValue := 1
  thermalEnergyValue := 1
  normalizationMultiplierValue := 0
  firstEnergyValue := 0
  secondEnergyValue := Real.log 2
  firstMeasureWeightValue := 1 / 2
  secondMeasureWeightValue := 1 / 2
  partitionValue := 3 / 4
  firstProbabilityValue := 4 / 3
  secondProbabilityValue := 2 / 3
  firstObservableValue := 0
  secondObservableValue := 3
  observableAverageValue := 1
  maximumEntropyEstablished := false
  epistemicProbabilityEstablished := false
  velocityIndependentForcesEstablished := true
  momentumIntegralsSeparated := true
  finitePeriodicCellSelected := true
  targetAloneEstablishesDetailedBalance := false
  microscopicDynamicsEstablished := false
  finiteConvergenceRateEstablished := false
  exactThermodynamicLimitEstablished := false

theorem physical_jaynes_values_retain_discrete_weights_partition_and_scope :
    PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
      physicalJaynes1957CanonicalReadout := by
  have exponentialTwo : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  have exponentialThree : Real.exp (Real.log (3 : Real)) = 3 :=
    Real.exp_log (by norm_num)
  have reciprocalThree : Real.exp (-Real.log (3 : Real)) = 1 / 3 := by
    rw [Real.exp_neg, exponentialThree]
    norm_num
  have excitedProbability :
      Real.exp (-Real.log (3 : Real) + Real.log 2) = 2 / 3 := by
    rw [Real.exp_add, reciprocalThree, exponentialTwo]
    norm_num
  simp only [PhysicalJaynesDiscreteMaximumEntropyCanonicalAt,
    physicalJaynes1957CanonicalReadout, firstBoltzmannWeight,
    secondBoltzmannWeight, neg_mul, neg_neg, one_mul, mul_zero, sub_zero,
    sub_neg_eq_add, Real.exp_zero, reciprocalThree, exponentialTwo,
    excitedProbability, true_and, and_true]
  norm_num

theorem physical_metropolis_values_retain_integral_density_average_and_scope :
    PhysicalMetropolisConfigurationIntegralCanonicalAt
      physicalMetropolis1953CanonicalReadout := by
  have exponentialTwo : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  have negativeExponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, exponentialTwo]
    norm_num
  simp only [PhysicalMetropolisConfigurationIntegralCanonicalAt,
    physicalMetropolis1953CanonicalReadout, firstBoltzmannWeight,
    secondBoltzmannWeight, mul_zero, Real.exp_zero, neg_one_mul,
    negativeExponential, true_and, and_true]
  norm_num

noncomputable def jaynesWrongNormalizationBranchReadout :=
  { physicalJaynes1957CanonicalReadout with
    normalization := .continuumConfigurationIntegral }

noncomputable def jaynesZeroPartitionReadout :=
  { physicalJaynes1957CanonicalReadout with partitionValue := 0 }

noncomputable def jaynesWrongDiscreteProbabilityReadout :=
  { physicalJaynes1957CanonicalReadout with secondProbabilityValue := 1 }

noncomputable def jaynesFalseMicroscopicDynamicsReadout :=
  { physicalJaynes1957CanonicalReadout with
    microscopicDynamicsEstablished := true }

noncomputable def metropolisWrongNormalizationBranchReadout :=
  { physicalMetropolis1953CanonicalReadout with
    normalization := .finiteEnumeratedEnergySum }

noncomputable def metropolisMissingMomentumSeparationReadout :=
  { physicalMetropolis1953CanonicalReadout with
    momentumIntegralsSeparated := false }

noncomputable def metropolisWrongWeightedObservableReadout :=
  { physicalMetropolis1953CanonicalReadout with
    observableAverageValue := 2 }

noncomputable def metropolisFalseDetailedBalanceFromTargetReadout :=
  { physicalMetropolis1953CanonicalReadout with
    targetAloneEstablishesDetailedBalance := true }

noncomputable def metropolisFalseFiniteConvergenceReadout :=
  { physicalMetropolis1953CanonicalReadout with
    finiteConvergenceRateEstablished := true }

noncomputable def metropolisFalseThermodynamicLimitReadout :=
  { physicalMetropolis1953CanonicalReadout with
    exactThermodynamicLimitEstablished := true }

theorem
    canonical_gibbs_source_branch_formula_measure_and_scope_mutations_are_rejected :
    Not (PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
        jaynesWrongNormalizationBranchReadout) /\
      Not (PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
          jaynesZeroPartitionReadout) /\
        Not (PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
            jaynesWrongDiscreteProbabilityReadout) /\
          Not (PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
              jaynesFalseMicroscopicDynamicsReadout) /\
            Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                metropolisWrongNormalizationBranchReadout) /\
              Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                  metropolisMissingMomentumSeparationReadout) /\
                Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                    metropolisWrongWeightedObservableReadout) /\
                  Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                      metropolisFalseDetailedBalanceFromTargetReadout) /\
                    Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                        metropolisFalseFiniteConvergenceReadout) /\
                      Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                        metropolisFalseThermodynamicLimitReadout) := by
  have exponentialTwo : Real.exp (Real.log (2 : Real)) = 2 :=
    Real.exp_log (by norm_num)
  have negativeExponential : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, exponentialTwo]
    norm_num
  norm_num [PhysicalJaynesDiscreteMaximumEntropyCanonicalAt,
    PhysicalMetropolisConfigurationIntegralCanonicalAt,
    jaynesWrongNormalizationBranchReadout, jaynesZeroPartitionReadout,
    jaynesWrongDiscreteProbabilityReadout,
    jaynesFalseMicroscopicDynamicsReadout,
    metropolisWrongNormalizationBranchReadout,
    metropolisMissingMomentumSeparationReadout,
    metropolisWrongWeightedObservableReadout,
    metropolisFalseDetailedBalanceFromTargetReadout,
    metropolisFalseFiniteConvergenceReadout,
    metropolisFalseThermodynamicLimitReadout,
    physicalJaynes1957CanonicalReadout,
    physicalMetropolis1953CanonicalReadout,
    firstBoltzmannWeight, secondBoltzmannWeight, Real.exp_zero,
    negativeExponential]
  all_goals simp_all

def physicalCanonicalGibbsEstablishment :
    EstablishmentStatusContext
      PhysicalCanonicalScopeClaim PhysicalCanonicalGibbsSource where
  establishedAt := fun claim source =>
    match claim, source with
    | .discreteMaximumEntropyInference, .jaynes1957 => True
    | .configurationSpaceCanonicalAverage, .metropolis1953 => True
    | _, _ => False

theorem canonical_gibbs_source_overclaims_remain_epistemically_unestablished :
    Not (physicalCanonicalGibbsEstablishment.establishedAt
        .microscopicDynamicsDerivedFromInference .jaynes1957) /\
      Not (physicalCanonicalGibbsEstablishment.establishedAt
          .targetAloneEstablishesDetailedBalance .metropolis1953) /\
        Not (physicalCanonicalGibbsEstablishment.establishedAt
            .finiteSamplingConvergenceRate .metropolis1953) /\
          Not (physicalCanonicalGibbsEstablishment.establishedAt
            .exactThermodynamicLimitEquationOfState .metropolis1953) := by
  simp [physicalCanonicalGibbsEstablishment]

inductive MissingCanonicalGibbsSourceDerivation where
  | absent

def missingCanonicalGibbsSourceDerivationObtains :
    MissingCanonicalGibbsSourceDerivation -> Prop :=
  fun _ => False

theorem completed_canonical_gibbs_route_without_derivation_has_no_source_explanation :
    (physicalMetropolisCanonicalGibbsContext
        |>.NonvacuousCanonicalGibbsNormalizationAt) /\
      (physicalMetropolisCanonicalGibbsContext
          |>.DirectStructuralCanonicalGibbsExplanationAt) /\
        Not (physicalMetropolisCanonicalGibbsContext
            |>.SourceStructuralCanonicalGibbsExplanationAt
              .absent missingCanonicalGibbsSourceDerivationObtains) := by
  have realized := physical_metropolis_canonical_gibbs_route_is_nonvacuous
  refine ⟨realized,
    physicalMetropolisCanonicalGibbsContext
      |>.nonvacuous_canonical_gibbs_normalization_realizes_structural_explanation
        realized,
    ?_⟩
  intro explanation
  exact
    physicalMetropolisCanonicalGibbsContext
      |>.source_structural_canonical_gibbs_explanation_exposes_derivation
        explanation

theorem
    canonical_gibbs_sources_distinguish_jaynes_discrete_inference_metropolis_configuration_integrals_and_open_scope :
    PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
        physicalJaynes1957CanonicalReadout /\
      PhysicalMetropolisConfigurationIntegralCanonicalAt
          physicalMetropolis1953CanonicalReadout /\
        (physicalJaynesCanonicalGibbsContext
            |>.NonvacuousCanonicalGibbsNormalizationAt) /\
          (physicalMetropolisCanonicalGibbsContext
              |>.NonvacuousCanonicalGibbsNormalizationAt) /\
            physicalJaynesCanonicalGibbsContext.selectedInverseTemperature < 0 /\
              1 < physicalMetropolisCanonicalGibbsContext.probabilityValueAt
                  .metropolisConfigurationDensity .groundConfiguration /\
                Not (PhysicalJaynesDiscreteMaximumEntropyCanonicalAt
                    jaynesWrongDiscreteProbabilityReadout) /\
                  Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                      metropolisMissingMomentumSeparationReadout) /\
                    Not (PhysicalMetropolisConfigurationIntegralCanonicalAt
                        metropolisWrongWeightedObservableReadout) /\
                      Not (physicalCanonicalGibbsEstablishment.establishedAt
                          .targetAloneEstablishesDetailedBalance
                            .metropolis1953) /\
                        Not (physicalCanonicalGibbsEstablishment.establishedAt
                          .finiteSamplingConvergenceRate .metropolis1953) := by
  obtain ⟨_jaynesBranch, _jaynesPartition, jaynesWeight, _jaynesDynamics,
      _metropolisBranch, metropolisMomentum, metropolisObservable,
      _metropolisBalance, _metropolisRate, _metropolisLimit⟩ :=
    canonical_gibbs_source_branch_formula_measure_and_scope_mutations_are_rejected
  obtain ⟨_jaynesDynamicScope, noBalance, noRate, _noLimit⟩ :=
    canonical_gibbs_source_overclaims_remain_epistemically_unestablished
  exact
    ⟨physical_jaynes_values_retain_discrete_weights_partition_and_scope,
      physical_metropolis_values_retain_integral_density_average_and_scope,
      physical_jaynes_canonical_gibbs_route_is_nonvacuous,
      physical_metropolis_canonical_gibbs_route_is_nonvacuous,
      negative_energy_multiplier_does_not_obstruct_normalized_gibbs_inference.2,
      normalized_configuration_density_need_not_be_bounded_by_one.2,
      jaynesWeight, metropolisMomentum, metropolisObservable,
      noBalance, noRate⟩

end Countermodels

end CanonicalGibbsContext


/-! ## Actual finite canonical weights

The finite specialization used by the discrete work routes in Jarzynski 1997
and Crooks 1999 computes its partition sum from an energy function. It does
not identify canonical preparation with Jaynes's inferential derivation.
-/

structure FiniteCanonicalData (State : Type uState) where
  beta : Real
  energy : State -> Real

namespace FiniteCanonicalData

open MeasureTheory
open scoped BigOperators

variable {State : Type uState} [Fintype State] [Nonempty State]

noncomputable section

def boltzmannWeight (data : FiniteCanonicalData State) (state : State) : Real :=
  Real.exp (-data.beta * data.energy state)

def partition (data : FiniteCanonicalData State) : Real :=
  ∑ state, data.boltzmannWeight state

def probability (data : FiniteCanonicalData State) (state : State) : Real :=
  data.boltzmannWeight state / data.partition

def freeEnergy (data : FiniteCanonicalData State) : Real :=
  -Real.log data.partition / data.beta

def NonvacuousFiniteCanonicalWeightsAt (data : FiniteCanonicalData State) : Prop :=
  0 < data.partition ∧ (∀ state, 0 < data.probability state) ∧
    ∑ state, data.probability state = 1

theorem finite_partition_is_positive (data : FiniteCanonicalData State) :
    0 < data.partition := by
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem finite_canonical_probability_is_positive
    (data : FiniteCanonicalData State) (state : State) :
    0 < data.probability state :=
  div_pos (Real.exp_pos _) data.finite_partition_is_positive

theorem finite_canonical_probabilities_sum_to_one (data : FiniteCanonicalData State) :
    ∑ state, data.probability state = 1 := by
  simp only [probability, ← Finset.sum_div]
  exact div_self (ne_of_gt data.finite_partition_is_positive)

theorem computed_finite_weights_realize_nonvacuous_canonical_normalization
    (data : FiniteCanonicalData State) :
    data.NonvacuousFiniteCanonicalWeightsAt :=
  ⟨data.finite_partition_is_positive,
    data.finite_canonical_probability_is_positive,
    data.finite_canonical_probabilities_sum_to_one⟩

theorem finite_canonical_log_probability_is_energy_and_partition
    (data : FiniteCanonicalData State) (state : State) :
    Real.log (data.probability state) =
      -data.beta * data.energy state - Real.log data.partition := by
  rw [probability, boltzmannWeight, Real.log_div
    (ne_of_gt (Real.exp_pos _)) (ne_of_gt data.finite_partition_is_positive)]
  rw [Real.log_exp]

theorem finite_canonical_probability_has_free_energy_form
    (data : FiniteCanonicalData State) (betaNonzero : data.beta ≠ 0) (state : State) :
    data.probability state = Real.exp (data.beta * data.freeEnergy - data.beta * data.energy state) := by
  have exponent : data.beta * data.freeEnergy = -Real.log data.partition := by
    unfold freeEnergy
    field_simp
  rw [exponent, show -Real.log data.partition - data.beta * data.energy state =
    -data.beta * data.energy state - Real.log data.partition by ring]
  rw [Real.exp_sub, Real.exp_log data.finite_partition_is_positive]
  rfl

theorem actual_energy_change_reweights_the_canonical_probability
    (initial final : FiniteCanonicalData State) (sameBeta : final.beta = initial.beta)
    (state : State) :
    initial.probability state *
        Real.exp (-initial.beta * (final.energy state - initial.energy state)) =
      (final.partition / initial.partition) * final.probability state := by
  have cancel :
      initial.boltzmannWeight state *
          Real.exp (-initial.beta * (final.energy state - initial.energy state)) =
        final.boltzmannWeight state := by
    unfold boltzmannWeight
    rw [← Real.exp_add, sameBeta]
    congr 1
    ring
  unfold probability
  rw [div_mul_eq_mul_div, cancel]
  field_simp [ne_of_gt initial.finite_partition_is_positive,
    ne_of_gt final.finite_partition_is_positive]

theorem finite_partition_ratio_is_exponential_free_energy_difference
    (initial final : FiniteCanonicalData State) (sameBeta : final.beta = initial.beta)
    (betaNonzero : initial.beta ≠ 0) :
    final.partition / initial.partition =
      Real.exp (-initial.beta * (final.freeEnergy - initial.freeEnergy)) := by
  have exponent : -initial.beta * (final.freeEnergy - initial.freeEnergy) =
      Real.log (final.partition / initial.partition) := by
    rw [Real.log_div (ne_of_gt final.finite_partition_is_positive)
      (ne_of_gt initial.finite_partition_is_positive)]
    unfold freeEnergy
    rw [sameBeta]
    field_simp
    ring
  rw [exponent, Real.exp_log
    (div_pos final.finite_partition_is_positive initial.finite_partition_is_positive)]

/-- The finite canonical weights define a genuine probability mass function,
not an independent law supplied by a physical assumption. -/
def pmf (data : FiniteCanonicalData State) : PMF State :=
  PMF.ofFintype (fun state => ENNReal.ofReal (data.probability state)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun state _ => le_of_lt (data.finite_canonical_probability_is_positive state)),
      data.finite_canonical_probabilities_sum_to_one, ENNReal.ofReal_one])

@[simp]
theorem finite_canonical_pmf_has_the_computed_probability
    (data : FiniteCanonicalData State) (state : State) :
    (data.pmf state).toReal = data.probability state :=
  ENNReal.toReal_ofReal (le_of_lt (data.finite_canonical_probability_is_positive state))

def law [MeasurableSpace State] (data : FiniteCanonicalData State) : Measure State :=
  data.pmf.toMeasure

theorem finite_canonical_probability_law_is_normalized
    [MeasurableSpace State] (data : FiniteCanonicalData State) :
    IsProbabilityMeasure data.law := by
  unfold law
  infer_instance

theorem finite_canonical_mean_is_the_actual_weighted_state_sum
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (data : FiniteCanonicalData State) (observable : State -> Real) :
    (∫ state, observable state ∂data.law) =
      ∑ state, data.probability state * observable state := by
  rw [law, PMF.integral_eq_sum]
  simp only [finite_canonical_pmf_has_the_computed_probability, smul_eq_mul]


end

end FiniteCanonicalData

end PhysicsLogic.Framework

/-!
## Normalized Conjugate-Field Preparation

Mori 1965, pp. 433-434, equations (4.5)-(4.7), and Kubo 1957, pp. 576-577,
equations (3.16) and (3.21), independently require the response of a normalized
canonical ensemble to a field in the energy. This finite classical
specialization derives the centered covariance from the changing partition
sum. It does not identify equilibrium re-preparation with isolated dynamics,
the quantum imaginary-time correlation, or an exact finite-field linear law.
-/

namespace PhysicsLogic.Framework.FiniteCanonicalData

open MeasureTheory
open scoped BigOperators
variable {State : Type*} [Fintype State] [Nonempty State]

noncomputable section

/-- A static conjugate field changes the energy, and therefore the normalized populations. -/
def withField (data : FiniteCanonicalData State) (coupling : State → Real) (field : Real) :
    FiniteCanonicalData State where
  beta := data.beta
  energy := fun state => data.energy state - field * coupling state

def mean (data : FiniteCanonicalData State) (observable : State → Real) : Real :=
  ∑ state, data.probability state * observable state

def covariance (data : FiniteCanonicalData State) (first second : State → Real) : Real :=
  data.mean (fun state => first state * second state) - data.mean first * data.mean second

omit [Fintype State] [Nonempty State] in
theorem zero_field_restores_the_original_ensemble
    (data : FiniteCanonicalData State) (coupling : State → Real) :
    data.withField coupling 0 = data := by
  cases data
  simp [withField]

theorem every_field_has_actual_normalized_positive_populations
    (data : FiniteCanonicalData State) (coupling : State → Real) (field : Real) :
    (data.withField coupling field).NonvacuousFiniteCanonicalWeightsAt :=
  (data.withField coupling field).computed_finite_weights_realize_nonvacuous_canonical_normalization

omit [Nonempty State] in
theorem mean_is_the_unnormalized_moment_divided_by_partition
    (data : FiniteCanonicalData State) (observable : State → Real) :
    data.mean observable =
      (∑ state, data.boltzmannWeight state * observable state) / data.partition := by
  simp only [mean, probability, div_mul_eq_mul_div, Finset.sum_div]

omit [Fintype State] [Nonempty State] in
theorem a_conjugate_field_differentiates_the_actual_boltzmann_weight
    (data : FiniteCanonicalData State) (coupling : State → Real) (field : Real) (state : State) :
    HasDerivAt (fun parameter => (data.withField coupling parameter).boltzmannWeight state)
      (data.beta * coupling state * (data.withField coupling field).boltzmannWeight state) field := by
  convert (((hasDerivAt_const field (data.energy state)).sub
    ((hasDerivAt_id field).mul_const (coupling state))).const_mul (-data.beta)).exp using 1 <;>
    simp [withField, boltzmannWeight] <;> ring

omit [Nonempty State] in
theorem a_conjugate_field_differentiates_the_actual_partition
    (data : FiniteCanonicalData State) (coupling : State → Real) (field : Real) :
    HasDerivAt (fun parameter => (data.withField coupling parameter).partition)
      (data.beta * ∑ state, (data.withField coupling field).boltzmannWeight state * coupling state) field := by
  convert HasDerivAt.fun_sum (fun state (_ : state ∈ Finset.univ) =>
    data.a_conjugate_field_differentiates_the_actual_boltzmann_weight coupling field state) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro state _
  ring

theorem normalized_population_response_subtracts_the_mean_coupling
    (data : FiniteCanonicalData State) (coupling : State → Real) (field : Real) (state : State) :
    HasDerivAt (fun parameter => (data.withField coupling parameter).probability state)
      (data.beta * (coupling state - (data.withField coupling field).mean coupling) *
        (data.withField coupling field).probability state) field := by
  convert (data.a_conjugate_field_differentiates_the_actual_boltzmann_weight coupling field state).div
    (data.a_conjugate_field_differentiates_the_actual_partition coupling field)
    (ne_of_gt (data.withField coupling field).finite_partition_is_positive) using 1
  rw [mean_is_the_unnormalized_moment_divided_by_partition, probability]
  field_simp [ne_of_gt (data.withField coupling field).finite_partition_is_positive]

theorem canonical_mean_response_is_the_actual_covariance
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (field : Real) :
    HasDerivAt (fun parameter => (data.withField coupling parameter).mean observable)
      (data.beta * (data.withField coupling field).covariance coupling observable) field := by
  convert HasDerivAt.fun_sum (fun state (_ : state ∈ Finset.univ) =>
    (data.normalized_population_response_subtracts_the_mean_coupling coupling field state).mul_const
      (observable state)) using 1
  let shifted := data.withField coupling field
  symm
  calc
    (∑ state, data.beta * (coupling state - shifted.mean coupling) *
        shifted.probability state * observable state) =
      ∑ state, (data.beta * (shifted.probability state * (coupling state * observable state)) -
        (data.beta * shifted.mean coupling) * (shifted.probability state * observable state)) := by
          apply Finset.sum_congr rfl
          intro state _
          ring
    _ = data.beta * shifted.mean (fun state => coupling state * observable state) -
        (data.beta * shifted.mean coupling) * shifted.mean observable := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
    _ = data.beta * shifted.covariance coupling observable := by unfold covariance; ring

theorem zero_field_response_is_the_original_connected_correlation
    (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    HasDerivAt (fun parameter => (data.withField coupling parameter).mean observable)
      (data.beta * data.covariance coupling observable) 0 := by
  simpa only [zero_field_restores_the_original_ensemble] using
    data.canonical_mean_response_is_the_actual_covariance coupling observable 0

theorem centered_orthogonality_removes_only_the_linear_preparation_response
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (centered : data.mean observable = 0)
    (orthogonal : data.mean (fun state => coupling state * observable state) = 0) :
    data.mean observable = 0 ∧
      HasDerivAt (fun parameter => (data.withField coupling parameter).mean observable) 0 0 := by
  refine ⟨centered, ?_⟩
  have response := data.zero_field_response_is_the_original_connected_correlation coupling observable
  simpa only [covariance, centered, orthogonal, mul_zero, sub_zero] using response

theorem adding_a_constant_to_the_measured_observable_preserves_response
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (offset : Real) :
    data.covariance coupling (fun state => observable state + offset) =
      data.covariance coupling observable := by
  have normalized := data.finite_canonical_probabilities_sum_to_one
  simp only [covariance, mean, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul, normalized, one_mul]
  ring

/-- The finite physical ensemble is inhabited and normalized; the response
may vanish. A response coefficient is a derivative, not a finite-field difference. -/
def NonvacuousFieldResponseAt
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (field : Real) : Prop :=
  0 < data.beta ∧ (data.withField coupling field).NonvacuousFiniteCanonicalWeightsAt ∧
    HasDerivAt (fun parameter => (data.withField coupling parameter).mean observable)
      (data.beta * (data.withField coupling field).covariance coupling observable) field

theorem normalized_canonical_preparation_realizes_the_field_response
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (field : Real)
    (temperature : 0 < data.beta) :
    data.NonvacuousFieldResponseAt coupling observable field :=
  ⟨temperature, data.every_field_has_actual_normalized_positive_populations coupling field,
    data.canonical_mean_response_is_the_actual_covariance coupling observable field⟩

theorem the_canonical_mean_is_the_actual_ensemble_average
    [MeasurableSpace State] [MeasurableSingletonClass State]
    (data : FiniteCanonicalData State) (observable : State → Real) :
    data.mean observable = ∫ state, observable state ∂data.law :=
  (data.finite_canonical_mean_is_the_actual_weighted_state_sum observable).symm

/-- The first-order prediction uses the same unperturbed ensemble as the exact preparation. -/
def linearPreparation (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (field : Real) : Real :=
  data.mean observable + field * (data.beta * data.covariance coupling observable)

/-- A field window and an error per unit field, not an exact finite-field law.
The radius belongs to the selected ensemble, coupling, observable, and tolerance. -/
def ControlsLinearPreparation (data : FiniteCanonicalData State)
    (coupling observable : State → Real) (radius tolerance : Real) : Prop :=
  0 < radius ∧ 0 ≤ tolerance ∧ ∀ field, |field| < radius →
    |(data.withField coupling field).mean observable - data.linearPreparation coupling observable field| ≤
      tolerance * |field|

theorem every_positive_tolerance_has_a_model_dependent_preparation_window
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (tolerance : Real) (positive : 0 < tolerance) :
    ∃ radius, data.ControlsLinearPreparation coupling observable radius tolerance := by
  have localBound := (data.zero_field_response_is_the_original_connected_correlation
    coupling observable).isLittleO.bound positive
  obtain ⟨radius, radiusPositive, bound⟩ := Metric.eventually_nhds_iff.mp localBound
  refine ⟨radius, radiusPositive, positive.le, ?_⟩
  intro field inside
  have here := bound (by simpa only [Real.dist_eq, sub_zero] using inside)
  simpa only [zero_field_restores_the_original_ensemble, sub_zero, smul_eq_mul,
    Real.norm_eq_abs, linearPreparation, sub_add_eq_sub_sub] using here

/-- Predictions of two descriptions on the same positive-temperature preparation
window. Approximation control is supplied separately, not built into validity. -/
def preparationApproximationContext (data : FiniteCanonicalData State) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ApproximationContext
      (Real → Real) Real Real Real Real where
  predictions := {
    observableIn := fun field radius => |field| < radius
    predicts := fun description field value => value = description field }
  validity := { validAt := fun _ radius =>
    0 < data.beta ∧ 0 < radius ∧ data.NonvacuousFiniteCanonicalWeightsAt }
  agreesWithin := fun accuracy approximate target => |approximate - target| ≤ accuracy

theorem a_preparation_window_controls_actual_predictions
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (radius tolerance : Real) (temperature : 0 < data.beta)
    (control : data.ControlsLinearPreparation coupling observable radius tolerance) :
    data.preparationApproximationContext.ControlledApproximation
      (data.linearPreparation coupling observable)
      (fun field => (data.withField coupling field).mean observable)
      radius (fun field => |field| < radius) (tolerance * radius) := by
  have normalized := data.computed_finite_weights_realize_nonvacuous_canonical_normalization
  refine ⟨⟨temperature, control.1, normalized⟩, ⟨temperature, control.1, normalized⟩, ?_, ?_⟩
  · exact ⟨0, (data.withField coupling 0).mean observable,
      by simpa using control.1, by simpa [preparationApproximationContext] using control.1, rfl⟩
  · intro field _selected inside value predicted
    change value = (data.withField coupling field).mean observable at predicted
    subst value
    refine ⟨data.linearPreparation coupling observable field, rfl, ?_⟩
    change |data.linearPreparation coupling observable field -
      (data.withField coupling field).mean observable| ≤ tolerance * radius
    rw [abs_sub_comm]
    exact (control.2.2 field inside).trans (mul_le_mul_of_nonneg_left inside.le control.2.1)

omit [Fintype State] [Nonempty State] in
theorem rescaling_the_coupling_rescales_the_actual_field
    (data : FiniteCanonicalData State) (coupling : State → Real) (scale field : Real) :
    data.withField (fun state => scale * coupling state) field =
      data.withField coupling (scale * field) := by
  unfold withField
  congr 1
  funext state
  ring

omit [Nonempty State] in
theorem rescaling_the_coupling_scales_the_connected_correlation
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (scale : Real) :
    data.covariance (fun state => scale * coupling state) observable =
      scale * data.covariance coupling observable := by
  simp only [covariance, mean, mul_assoc]
  simp_rw [mul_left_comm (data.probability _) scale]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [Nonempty State] in
theorem rescaling_the_coupling_transports_the_same_preparation_error
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (scale field : Real) :
    (data.withField (fun state => scale * coupling state) field).mean observable -
        data.linearPreparation (fun state => scale * coupling state) observable field =
      (data.withField coupling (scale * field)).mean observable -
        data.linearPreparation coupling observable (scale * field) := by
  rw [rescaling_the_coupling_rescales_the_actual_field]
  unfold linearPreparation
  rw [rescaling_the_coupling_scales_the_connected_correlation]
  ring

omit [Nonempty State] in
theorem a_coupling_rescaling_changes_both_the_window_and_error_per_field
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (radius tolerance scale : Real) (nonzero : scale ≠ 0)
    (control : data.ControlsLinearPreparation coupling observable radius tolerance) :
    data.ControlsLinearPreparation (fun state => scale * coupling state) observable
      (radius / |scale|) (tolerance * |scale|) := by
  refine ⟨div_pos control.1 (abs_pos.mpr nonzero),
    mul_nonneg control.2.1 (abs_nonneg scale), ?_⟩
  intro field inside
  rw [rescaling_the_coupling_transports_the_same_preparation_error]
  have within : |scale * field| < radius := by
    rw [abs_mul, mul_comm]
    exact (lt_div_iff₀ (abs_pos.mpr nonzero)).mp inside
  simpa only [abs_mul, mul_assoc] using control.2.2 (scale * field) within

end
end PhysicsLogic.Framework.FiniteCanonicalData
