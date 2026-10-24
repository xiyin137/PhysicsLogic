import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Framework.EquilibriumSampling
import PhysicsLogic.Paradigm.ComputationalEvidence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Metropolis et al. 1953

This module parses the logic of the original modified Monte Carlo method for
interacting classical particles. It keeps the canonical target, proposal and
acceptance rule, pairwise balance argument, accessibility claim, asymptotic
equilibration, rigid-sphere specialization, virial calculation, and finite
numerical evidence logically distinct.

The multidimensional integrals, balance calculation, virial theorem,
extrapolations, and numerical runs occur as named proposition-valued
hypotheses with exact outputs. Lean checks the deductions from those outputs
without claiming to reproduce the calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Metropolis1953

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ComputationalEvidence

universe u

structure MetropolisTypes where
  Description : Type u
  Regime : Type u
  Particle : Type u
  Configuration : Type u
  Energy : Type u
  Temperature : Type u
  Proposal : Type u
  Update : Type u
  Ensemble : Type u
  Observable : Type u
  Estimate : Type u
  Pressure : Type u
  Area : Type u
  ContactDensity : Type u
  ErrorEstimate : Type u
  ComparisonModel : Type u

/--
Selected real-valued content of the rigid-sphere virial calculation in
Metropolis et al. Section III.A. The readout keeps journal pp. 1089-1090
equations (7)-(10) paper-local: the Clausius virial identity, averaged
contact force, internal-force virial, and pressure equation of state are
retained before the named pressure-curve output is used.
-/
structure RigidSphereVirialFormulaReadout where
  particleCountValue : Real
  particleMassValue : Real
  meanSquaredSpeedValue : Real
  contactDiameterValue : Real
  contactDensityValue : Real
  areaValue : Real
  pressureValue : Real
  kineticEnergyValue : Real
  totalVirialValue : Real
  internalVirialValue : Real
  averageContactForceValue : Real
  thermalEnergyValue : Real

namespace RigidSphereVirialFormulaReadout

/-- Positive physical domain for the selected rigid-sphere equation of
state. The signed virial terms remain unrestricted because equation (9) makes
the internal contribution negative. -/
def FormulaDomainAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  0 < readout.particleCountValue /\
    0 < readout.particleMassValue /\
      0 < readout.meanSquaredSpeedValue /\
        0 < readout.contactDiameterValue /\
          0 < readout.contactDensityValue /\
            0 < readout.areaValue /\
              0 < readout.pressureValue /\
                0 < readout.kineticEnergyValue /\
                  0 < readout.thermalEnergyValue

/--
Journal p. 1089, equation (7): the total Clausius virial equals the boundary
pressure term plus the internal-force virial and also equals twice the total
kinetic energy. The displayed `E_kin = N m vbar^2 / 2` relation is
retained with the same selected values.
-/
def EquationSevenVirialIdentityAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.totalVirialValue =
      2 * readout.pressureValue * readout.areaValue +
        readout.internalVirialValue /\
    readout.totalVirialValue = 2 * readout.kineticEnergyValue /\
      readout.kineticEnergyValue =
        readout.particleCountValue * readout.particleMassValue *
          readout.meanSquaredSpeedValue / 2

/--
Journal p. 1090, equation (8): isotropic Maxwellian collisions give the
average contact force `m vbar^2 pi d_0 nbar`.
-/
def EquationEightAverageContactForceAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.averageContactForceValue =
    readout.particleMassValue * readout.meanSquaredSpeedValue *
      Real.pi * readout.contactDiameterValue * readout.contactDensityValue

/--
Journal p. 1090, equation (9): the internal-force contribution to the
Clausius virial is the negative contact-density term.
-/
def EquationNineInternalVirialAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.internalVirialValue =
    -(readout.particleCountValue * readout.particleMassValue *
        readout.meanSquaredSpeedValue / 2 *
      Real.pi * readout.contactDiameterValue ^ 2 *
        readout.contactDensityValue)

/--
Journal p. 1090, equation (10): substituting the internal virial into the
Clausius identity gives the rigid-sphere equation of state in both the
kinetic-energy and `NkT__ forms.
-/
def EquationTenPressureAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.pressureValue * readout.areaValue =
      readout.kineticEnergyValue *
        (1 + Real.pi * readout.contactDiameterValue ^ 2 *
          readout.contactDensityValue / 2) /\
    readout.pressureValue * readout.areaValue =
      readout.particleCountValue * readout.thermalEnergyValue *
        (1 + Real.pi * readout.contactDiameterValue ^ 2 *
          readout.contactDensityValue / 2)

/-- The source-level virial calculation retains the complete equation
(7)-(10) chain rather than only a pressure-curve label. -/
def SourceFormulaAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenVirialIdentityAt /\
      readout.EquationEightAverageContactForceAt /\
        readout.EquationNineInternalVirialAt /\
          readout.EquationTenPressureAt

theorem equation_ten_makes_pressure_area_exceed_ideal_gas_term
    (readout : RigidSphereVirialFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equation : readout.EquationTenPressureAt) :
    readout.particleCountValue * readout.thermalEnergyValue <
      readout.pressureValue * readout.areaValue := by
  rcases domain with
    ⟨particlePositive, _massPositive, _speedPositive, diameterPositive,
      densityPositive, _areaPositive, _pressurePositive, _kineticPositive,
        thermalPositive⟩
  have idealPositive :=
    mul_pos particlePositive thermalPositive
  have diameterSquaredPositive :
      0 < readout.contactDiameterValue ^ 2 :=
    sq_pos_of_pos diameterPositive
  have correctionPositive :
      0 <
        Real.pi * readout.contactDiameterValue ^ 2 *
          readout.contactDensityValue / 2 := by
    have piDiameterPositive :=
      mul_pos Real.pi_pos diameterSquaredPositive
    have numeratorPositive :=
      mul_pos piDiameterPositive densityPositive
    exact div_pos numeratorPositive (by norm_num)
  have correctionProductPositive :
      0 <
        (readout.particleCountValue * readout.thermalEnergyValue) *
          (Real.pi * readout.contactDiameterValue ^ 2 *
            readout.contactDensityValue / 2) :=
    mul_pos idealPositive correctionPositive
  rw [equation.2]
  nlinarith

namespace Countermodels

def NamedVirialPressureCalculationAt
    (readout : RigidSphereVirialFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.kineticEnergyValue =
      readout.particleCountValue * readout.thermalEnergyValue

def wrongNamedVirialPressureCalculation :
    RigidSphereVirialFormulaReadout where
  particleCountValue := 1
  particleMassValue := 1
  meanSquaredSpeedValue := 1
  contactDiameterValue := 1
  contactDensityValue := 1
  areaValue := 1
  pressureValue := 1
  kineticEnergyValue := 1
  totalVirialValue := 1
  internalVirialValue := 1
  averageContactForceValue := 1
  thermalEnergyValue := 1

/-- A positive rigid-sphere domain and the kinetic/thermal normalization can
coexist with a wrong Clausius boundary term; the partial pressure readout
does not supply equations (7)-(10). -/
theorem named_virial_pressure_calculation_does_not_supply_source_formulas :
    NamedVirialPressureCalculationAt wrongNamedVirialPressureCalculation /\
      ¬wrongNamedVirialPressureCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedVirialPressureCalculationAt, FormulaDomainAt,
      wrongNamedVirialPressureCalculation]
  intro formulas
  have virialIdentity := formulas.2.1
  have boundaryEquation := virialIdentity.1
  norm_num [wrongNamedVirialPressureCalculation] at boundaryEquation

end Countermodels

end RigidSphereVirialFormulaReadout

/-- Typed name for the original modified-Monte-Carlo sampling route. -/
inductive MetropolisEquilibriumSamplingDerivation where
  | symmetricProposalAcceptanceAndPairwisePopulationFlow
deriving DecidableEq, Repr

/-- Equation (2) follows from the selected canonical ensemble and momentum
separation before the paper introduces its separate sampling algorithm. -/
inductive MetropolisCanonicalGibbsDerivation where
  | finitePeriodicVelocitySeparationAndNormalizedEquationTwo
deriving DecidableEq, Repr

structure ModifiedMonteCarloFramework (T : MetropolisTypes) where
  finitePeriodicDescription : T.Description
  representedSubstance : T.Description
  rigidSphereDescription : T.Description
  finiteModelRegime : T.Regime
  thermodynamicRegime : T.Regime
  selectedParticle : T.Particle
  initialConfiguration : T.Configuration
  proposedConfiguration : T.Configuration
  selectedEnergy : T.Energy
  selectedTemperature : T.Temperature
  selectedProposal : T.Proposal
  selectedUpdate : T.Update
  canonicalEnsemble : T.Ensemble
  selectedObservable : T.Observable
  selectedEstimate : T.Estimate
  selectedPressure : T.Pressure
  selectedArea : T.Area
  selectedContactDensity : T.ContactDensity
  selectedError : T.ErrorEstimate
  freeVolumeModel : T.ComparisonModel
  virialExpansionModel : T.ComparisonModel

  energyValueAt : T.Energy → T.Configuration → ℝ
  thermalEnergyValueAt : T.Temperature → ℝ
  canonicalConfigurationProbabilityValueAt :
    T.Ensemble → T.Configuration → ℝ
  canonicalConfigurationIntegralValueAt :
    T.Description → (T.Configuration → ℝ) → ℝ
  canonicalPartitionValueAt : T.Description → T.Temperature → ℝ
  canonicalObservableValueAt : T.Observable → T.Configuration → ℝ
  canonicalExpectationValueAt :
    T.Description → T.Ensemble → T.Observable → ℝ
  proposalProbabilityValueAt :
    T.Proposal → T.Configuration → T.Configuration → ℝ
  transitionProbabilityValueAt :
    T.Update → T.Configuration → T.Configuration → ℝ
  uphillAcceptanceProbabilityValueAt :
    T.Update → T.Configuration → T.Configuration → T.Temperature → ℝ
  pressureValueAt : T.Pressure → ℝ
  areaValueAt : T.Area → ℝ
  contactDensityValueAt : T.ContactDensity → ℝ
  selectedParticleCountValue : ℝ
  selectedParticleMassValue : ℝ
  selectedMeanSquaredSpeedValue : ℝ
  selectedContactDiameterValue : ℝ
  selectedKineticEnergyValue : ℝ
  selectedTotalVirialValue : ℝ
  selectedInternalVirialValue : ℝ
  selectedAverageContactForceValue : ℝ

  classicalStatisticsAssumed : T.Description → Prop
  finiteParticleSystem : T.Description → Prop
  twoBodySphericalInteractions : T.Description → Prop
  potentialFallsOffRapidlyWithDistance : T.Description → Prop
  periodicReplicaConstruction :
    T.Description → T.Description → Prop
  minimumPeriodicImageContributionSufficient : T.Description → Prop
  surfaceEffectsReduced : T.Description → Prop
  finiteSystemRepresentsOnePhaseSubstance :
    T.Description → T.Description → Prop
  finiteSystemRepresentsTwoPhaseSubstance :
    T.Description → T.Description → Prop

  canonicalEquilibriumTarget :
    T.Description → T.Ensemble → Prop
  canonicalConfigurationAdmissibleAt :
    T.Description → T.Configuration → Prop
  velocityIndependentForces : T.Description → Prop
  momentumIntegralsSeparate : T.Description → Prop
  configurationIntegralRepresentsCanonicalAverage :
    T.Description → T.Ensemble → T.Observable → Prop

  uniformlySampledConfigurations : T.Proposal → Prop
  boltzmannWeightsAppliedAfterSampling : T.Proposal → Prop
  denseConfigurationsUsuallyHaveNegligibleWeight :
    T.Description → T.Proposal → Prop
  naiveWeightedSamplingPractical :
    T.Description → T.Proposal → Prop
  modifiedSamplingChoosesBoltzmannConfigurations :
    T.Update → T.Ensemble → Prop

  localDisplacementProposal :
    T.Particle → T.Configuration → T.Proposal → Prop
  proposalWindowHasPositiveWidth : T.Proposal → Prop
  periodicWrapPreservesConfigurationSpace :
    T.Description → T.Proposal → Prop
  everyParticleAttemptedInSuccession : T.Update → Prop
  eachAllowedLocalMoveHasFiniteProbability : T.Proposal → Prop
  proposalSymmetric :
    T.Proposal → T.Configuration → T.Configuration → Prop
  updateImplementsProposal : T.Update → T.Proposal → Prop
  downhillMoveAccepted :
    T.Update → T.Configuration → T.Configuration → Prop
  rejectedMoveRetainsOldConfiguration :
    T.Update → T.Configuration → Prop
  everyAttemptCountsAsNewSample :
    T.Update → T.Configuration → Prop

  repeatedUpdatesConvergeTo :
    T.Update → T.Ensemble → Prop
  updateProducesCanonicalEnsemble :
    T.Description → T.Regime → T.Update → T.Ensemble → Prop
  finiteConvergenceRateEstablished : T.Update → Prop
  selectedFiniteRunConverged : T.Update → T.Ensemble → Prop
  updateRepresentsPhysicalMolecularDynamics : T.Update → Prop
  calculationValidAt : T.Description → T.Regime → Prop

  hardCoreEnergyChangeIsZeroOrInfinite :
    T.Description → T.Configuration → T.Configuration → Prop
  overlappingRigidSphereProposal :
    T.Description → T.Configuration → Prop
  nonoverlappingRigidSphereProposal :
    T.Description → T.Configuration → Prop
  overlappingProposalRejected :
    T.Update → T.Configuration → Prop
  nonoverlappingProposalAccepted :
    T.Update → T.Configuration → Prop

  virialTheoremApplied : T.Description → Prop
  contactDensityEstimated :
    T.Description → T.ContactDensity → T.Estimate → Prop
  contactDensityDeterminesPressure :
    T.ContactDensity → T.Area → T.Pressure → Prop
  pressureEquationCalculated :
    T.Description → T.Pressure → T.Area → Prop

  initialTransientDiscarded : T.Update → Prop
  finiteCyclesSampled : T.Update → Prop
  radialDistributionExtrapolated :
    T.Estimate → T.ContactDensity → Prop
  statisticalErrorAssessed :
    T.Estimate → T.ErrorEstimate → Prop
  equationOfStateComparedWith :
    T.Estimate → T.ComparisonModel → Prop
  finiteNumericalEvidenceSupportsEquationOfState :
    T.Description → Prop
  exactThermodynamicLimitEquationOfState :
    T.Description → Prop
  finiteSizeSystematicControlled : T.Description → Prop

/--
The physical sampling process represented by the selected asymptotic
Metropolis model. Its regime remains explicit because the 1953 argument does
not establish convergence for an arbitrary finite run.
-/
structure MetropolisEquilibriumSamplingProcess
    (T : MetropolisTypes) where
  description : T.Description
  regime : T.Regime
  update : T.Update
  ensemble : T.Ensemble

namespace FiniteMetropolisRun

open Filter PhysicsLogic.Framework.FiniteTransitionKernel
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A finite energy model of the source accept/reject rule, not the rigid-disk run. -/
def energy (state : Bool) : Real := if state then Real.log 3 else 0
def target (state : Bool) : Real := if state then 1 / 4 else 3 / 4
def initial (state : Bool) : Real := if state then 0 else 1
def proposal (q : Real) (before after : Bool) : Real := if after = before then 1 - q else q

def kernel (q : Real) : FiniteTransitionKernel Bool where
  transition before after := if before then (if after then 1 - q else q)
    else (if after then q / 3 else 1 - q / 3)

theorem target_is_the_actual_boltzmann_distribution (state : Bool) :
    target state = Real.exp (-energy state) / ∑ state : Bool, Real.exp (-energy state) := by
  cases state <;> norm_num [target, energy, Fintype.sum_bool, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 3)]

theorem target_and_initial_are_normalized :
    NormalizedWeightsAt target ∧ NormalizedWeightsAt initial := by
  constructor <;> constructor
  · intro state; cases state <;> norm_num [target]
  · norm_num [target, Fintype.sum_bool]
  · intro state; cases state <;> norm_num [initial]
  · norm_num [initial, Fintype.sum_bool]

theorem actual_metropolis_branches_retain_rejected_attempts (q : Real) :
    (∀ before after, proposal q before after = proposal q after before) ∧
      (kernel q).transition false true = proposal q false true * Real.exp (-(energy true - energy false)) ∧
      (kernel q).transition true false = proposal q true false ∧
      (kernel q).transition false false =
        proposal q false false + proposal q false true * (1 - Real.exp (-(energy true - energy false))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro before after; cases before <;> cases after <;> rfl
  · norm_num [kernel, proposal, energy, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 3)]
    ring
  · rfl
  · norm_num [kernel, proposal, energy, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 3)]
    ring

theorem the_accept_reject_kernel_is_a_computed_refresh (q : Real) :
    kernel q = refresh target (4 * q / 3) := by
  unfold kernel refresh
  congr 1
  funext before after
  cases before <;> cases after <;> simp [target] <;> ring

theorem actual_sampling_kernel_is_nonvacuous (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) :
    (kernel q).NonvacuousFiniteStationaryUpdateAt target := by
  rw [the_accept_reject_kernel_is_a_computed_refresh]
  exact refresh_preserves_a_normalized_target target (4 * q / 3) ⟨by linarith, by linarith⟩ target_and_initial_are_normalized.1

theorem the_sampling_kernel_obeys_actual_detailed_balance (q : Real) :
    (kernel q).DetailedBalanceAt target := by
  intro before after
  cases before <;> cases after <;> simp [kernel, target] <;> ring

theorem a_small_positive_proposal_has_positive_transitions
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) (before after : Bool) :
    0 < (kernel q).transition before after := by
  cases before <;> cases after <;> simp [kernel] <;> linarith

def law (q : Real) (steps : Nat) : Bool -> Real := (kernel q).evolveSteps steps initial

theorem actual_run_law_is_normalized (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) (steps : Nat) :
    NormalizedWeightsAt (law q steps) :=
  every_iterate_is_a_normalized_probability_law _ initial
    (actual_sampling_kernel_is_nonvacuous q domain).1 target_and_initial_are_normalized.2 steps

theorem the_actual_finite_run_retains_its_relaxation_factor
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) (steps : Nat) (state : Bool) :
    law q steps state = target state + (1 - 4 * q / 3) ^ steps * (initial state - target state) := by
  unfold law
  rw [the_accept_reject_kernel_is_a_computed_refresh]
  exact every_refresh_iterate_has_the_actual_relaxation_factor target initial (4 * q / 3)
    ⟨by linarith, by linarith⟩ target_and_initial_are_normalized.1 target_and_initial_are_normalized.2 steps state

theorem the_actual_sampling_distribution_converges
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) (state : Bool) :
    Tendsto (fun steps => law q steps state) atTop (nhds (target state)) := by
  unfold law
  rw [the_accept_reject_kernel_is_a_computed_refresh]
  exact positive_refresh_probability_gives_actual_distribution_convergence target initial (4 * q / 3)
    ⟨by linarith, by linarith⟩ target_and_initial_are_normalized.1 target_and_initial_are_normalized.2 state

def refreshProbability (steps : Nat) : Real := 1 / (2 * ((steps : Real) + 1))
def slowProposal (steps : Nat) : Real := (3 / 4) * refreshProbability steps

theorem slow_proposal_has_a_positive_physical_domain (steps : Nat) :
    0 < refreshProbability steps ∧ refreshProbability steps ≤ 1 / 2 ∧
      0 < slowProposal steps ∧ slowProposal steps ≤ 3 / 4 := by
  have denominator : 0 < 2 * ((steps : Real) + 1) := by positivity
  have positive : 0 < refreshProbability steps := div_pos (by norm_num) denominator
  have upper : refreshProbability steps ≤ 1 / 2 := by
    apply (div_le_iff₀ denominator).2
    have nonnegative := Nat.cast_nonneg (α := Real) steps
    nlinarith
  exact ⟨positive, upper, by dsimp [slowProposal]; positivity, by dsimp [slowProposal]; linarith⟩

theorem no_fixed_run_length_uniformly_removes_the_actual_bias (steps : Nat) :
    (1 : Real) / 8 ≤ |law (slowProposal steps) steps true - target true| := by
  have domain := slow_proposal_has_a_positive_physical_domain steps
  have factor : 4 * slowProposal steps / 3 = refreshProbability steps := by unfold slowProposal; ring
  have lower : (1 : Real) / 2 ≤ (1 - refreshProbability steps) ^ steps := by
    have bernoulli := one_add_mul_le_pow (show -2 ≤ -refreshProbability steps by linarith) steps
    have product : (steps : Real) * refreshProbability steps ≤ 1 / 2 := by
      unfold refreshProbability
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (by positivity : 0 < 2 * ((steps : Real) + 1))).2
      nlinarith
    simp only [mul_neg, ← sub_eq_add_neg] at bernoulli
    linarith
  rw [the_actual_finite_run_retains_its_relaxation_factor _ domain.2.2, factor]
  norm_num [target, initial]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - refreshProbability steps)]
  nlinarith

def centeredOccupation (state : Bool) : Real := (if state then 1 else 0) - 1 / 4

theorem canonical_occupation_has_zero_mean_and_positive_variance :
    observableMean target centeredOccupation = 0 ∧
      observableMean target (fun state => centeredOccupation state * centeredOccupation state) = 3 / 16 := by
  norm_num [observableMean, target, centeredOccupation, Fintype.sum_bool]

theorem the_actual_occupation_is_a_relaxation_mode (q : Real) (state : Bool) :
    (kernel q).conditionalMean centeredOccupation state =
      (1 - 4 * q / 3) * centeredOccupation state := by
  cases state <;> norm_num [conditionalMean, kernel, centeredOccupation, Fintype.sum_bool] <;> ring

theorem the_actual_adjacent_occupation_correlation (q : Real) :
    (kernel q).laggedProductMean target centeredOccupation centeredOccupation =
      (1 - 4 * q / 3) * (3 / 16) := by
  rw [a_calculated_mode_determines_the_actual_lagged_product _ _ _ _ _
    (the_actual_occupation_is_a_relaxation_mode q),
    canonical_occupation_has_zero_mean_and_positive_variance.2]

def EquilibratingCanonicalSampler (q : Real) : Prop :=
  (kernel q).NonvacuousFiniteStationaryUpdateAt target ∧
    (kernel q).DetailedBalanceAt target ∧
      (kernel q).StationaryJointLawAt target ∧
        ∀ state, Tendsto (fun steps => law q steps state) atTop (nhds (target state))

theorem the_actual_canonical_sampler_has_stationary_joint_laws
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) : EquilibratingCanonicalSampler q :=
  ⟨actual_sampling_kernel_is_nonvacuous q domain,
    the_sampling_kernel_obeys_actual_detailed_balance q,
    a_stationary_update_has_the_actual_joint_law _ _ (actual_sampling_kernel_is_nonvacuous q domain),
    the_actual_sampling_distribution_converges q domain⟩

theorem the_actual_sampler_is_not_deterministic_on_configuration_states
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) :
    ¬(kernel q).DeterministicOnRetainedStates :=
  a_branching_row_excludes_deterministic_retained_state_evolution (kernel q) false false true
    (by decide) (a_small_positive_proposal_has_positive_transitions q domain false false)
    (a_small_positive_proposal_has_positive_transitions q domain false true)

theorem two_canonical_samplers_have_different_actual_adjacent_correlations :
    (EquilibratingCanonicalSampler (3 / 8) ∧ EquilibratingCanonicalSampler (3 / 4)) ∧
      ((kernel (3 / 8)).laggedProductMean target centeredOccupation centeredOccupation = 3 / 32 ∧
        (kernel (3 / 4)).laggedProductMean target centeredOccupation centeredOccupation = 0) := by
  refine ⟨⟨the_actual_canonical_sampler_has_stationary_joint_laws _ (by norm_num),
    the_actual_canonical_sampler_has_stationary_joint_laws _ (by norm_num)⟩, ?_⟩
  norm_num [the_actual_adjacent_occupation_correlation]

theorem identical_canonical_marginals_do_not_determine_the_actual_joint_law :
    ((kernel (3 / 8)).StationaryJointLawAt target ∧ (kernel (3 / 4)).StationaryJointLawAt target) ∧
      (kernel (3 / 8)).stepJointLaw target ≠ (kernel (3 / 4)).stepJointLaw target := by
  have models := two_canonical_samplers_have_different_actual_adjacent_correlations
  refine ⟨⟨models.1.1.2.2.1, models.1.2.2.2.1⟩,
    different_lagged_products_require_different_actual_joint_laws _ _ target centeredOccupation centeredOccupation ?_⟩
  rw [models.2.1, models.2.2]
  norm_num

theorem actual_canonical_update_separates_distribution_and_state_levels
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) :
    (kernel q).NonvacuousDistributionEvolutionWithRetainedBranchingAt target false :=
  actual_positive_branching_separates_distribution_and_state_evolution _ _ false false true
    (actual_sampling_kernel_is_nonvacuous q domain) (by norm_num [target]) (by decide)
    (a_small_positive_proposal_has_positive_transitions q domain false false)
    (a_small_positive_proposal_has_positive_transitions q domain false true)

theorem canonical_branching_has_a_deterministic_larger_state_realization
    (q : Real) (domain : 0 < q ∧ q ≤ 3 / 4) :
    (EquilibratingCanonicalSampler q ∧
      (kernel q).NonvacuousDistributionEvolutionWithRetainedBranchingAt target false ∧
      (kernel q).DeterministicOneStepRealizationAt target) ∧
      ¬(kernel q).retainedStepDynamics.ForwardDeterministic := by
  have active := actual_canonical_update_separates_distribution_and_state_levels q domain
  exact ⟨⟨the_actual_canonical_sampler_has_stationary_joint_laws q domain,
    active, an_actual_stationary_joint_law_has_a_deterministic_one_step_realization
    _ _ active.1⟩, unique_distribution_evolution_does_not_remove_actual_retained_branching _ _ _ active⟩

theorem the_actual_second_step_has_nonzero_canonical_transition_mass :
    ((kernel (3 / 8)).followedBy (kernel (3 / 8))).stepJointLaw target (false, true) = 9 / 64 := by
  norm_num [stepJointLaw, followedBy, kernel, target, Fintype.sum_bool]

theorem one_step_realization_does_not_supply_the_next_canonical_joint_law :
    (EquilibratingCanonicalSampler (3 / 8) ∧
      (kernel (3 / 8)).DeterministicOneStepRealizationAt target) ∧
      (kernel (3 / 8)).twoCoordinateObservedJoint target 2 ≠
        ((kernel (3 / 8)).followedBy (kernel (3 / 8))).stepJointLaw target := by
  have active := actual_sampling_kernel_is_nonvacuous (3 / 8) (by norm_num)
  refine ⟨⟨the_actual_canonical_sampler_has_stationary_joint_laws _ (by norm_num),
    an_actual_stationary_joint_law_has_a_deterministic_one_step_realization _ _ active⟩, ?_⟩
  exact (matching_one_step_statistics_does_not_supply_the_second_step_law _ _ false true active.1
    (by decide) (by rw [the_actual_second_step_has_nonzero_canonical_transition_mass]; norm_num)).2

end
end FiniteMetropolisRun

namespace ModifiedMonteCarloFramework

variable {T : MetropolisTypes}

/-- Source pp. 1088-1089: detailed balance is the actual equality of
canonical population fluxes for every pair of admissible configurations. -/
def updateSatisfiesDetailedBalance
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update) (ensemble : T.Ensemble) : Prop :=
  ∀ oldConfiguration proposedConfiguration,
    framework.canonicalConfigurationAdmissibleAt
        framework.finitePeriodicDescription oldConfiguration ->
      framework.canonicalConfigurationAdmissibleAt
          framework.finitePeriodicDescription proposedConfiguration ->
        framework.canonicalConfigurationProbabilityValueAt
              ensemble oldConfiguration *
            framework.transitionProbabilityValueAt
              update oldConfiguration proposedConfiguration =
          framework.canonicalConfigurationProbabilityValueAt
              ensemble proposedConfiguration *
            framework.transitionProbabilityValueAt
              update proposedConfiguration oldConfiguration

/-- One actual algorithmic step has strictly positive transition probability. -/
def PositiveUpdateStepAt
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  0 < framework.transitionProbabilityValueAt
    update oldConfiguration proposedConfiguration

/-- Source p. 1089: a finite sequence of actual positive-probability update
steps reaches the second configuration from the first. -/
def FinitePositiveUpdateReachabilityAt
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  Relation.ReflTransGen
    (framework.PositiveUpdateStepAt update)
      oldConfiguration proposedConfiguration

/-- Metropolis ergodicity is connectivity of the admissible configuration
space under finite positive-probability update paths, not a named label. -/
def configurationSpaceAccessible
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update) : Prop :=
  ∀ oldConfiguration proposedConfiguration,
    framework.canonicalConfigurationAdmissibleAt
        framework.finitePeriodicDescription oldConfiguration ->
      framework.canonicalConfigurationAdmissibleAt
          framework.finitePeriodicDescription proposedConfiguration ->
        framework.FinitePositiveUpdateReachabilityAt
          update oldConfiguration proposedConfiguration

/-- A single genuinely positive update probability supplies a finite path. -/
theorem positive_update_step_realizes_finite_reachability
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (positive : framework.PositiveUpdateStepAt
      update oldConfiguration proposedConfiguration) :
    framework.FinitePositiveUpdateReachabilityAt
      update oldConfiguration proposedConfiguration :=
  Relation.ReflTransGen.tail Relation.ReflTransGen.refl positive

/-- Finite update paths compose, so connectivity really permits several
successive moves rather than demanding direct one-step access. -/
theorem finite_positive_update_paths_compose
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (first intermediate last : T.Configuration)
    (firstPath : framework.FinitePositiveUpdateReachabilityAt
      update first intermediate)
    (secondPath : framework.FinitePositiveUpdateReachabilityAt
      update intermediate last) :
    framework.FinitePositiveUpdateReachabilityAt update first last :=
  firstPath.trans secondPath

/--
Journal p. 1088: `ΔE` is the energy of the proposed configuration minus the
energy of the old configuration for the selected energy observable.
-/
def energyChangeValueAt
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (energy : T.Energy) : ℝ :=
  framework.energyValueAt energy proposedConfiguration -
    framework.energyValueAt energy oldConfiguration

/-- The lower-energy branch of the paper's Eq. (3) rule is `ΔE < 0`. -/
def proposedMoveLowersEnergy
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (energy : T.Energy) : Prop :=
  framework.energyChangeValueAt oldConfiguration proposedConfiguration energy < 0

/-- The higher-energy branch of the paper's Eq. (3) rule is `0 < ΔE`. -/
def proposedMoveRaisesEnergy
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (energy : T.Energy) : Prop :=
  0 < framework.energyChangeValueAt oldConfiguration proposedConfiguration energy

/-- The source's `kT` denominator must be positive on the selected branch. -/
def positiveThermalEnergyAt
    (framework : ModifiedMonteCarloFramework T)
    (temperature : T.Temperature) : Prop :=
  0 < framework.thermalEnergyValueAt temperature

/--
Journal p. 1088, Eq. (3): on the uphill branch the selected update uses the
explicit Boltzmann acceptance probability `exp (-ΔE / kT)`.
-/
def uphillBoltzmannProbabilityFormulaAt
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (temperature : T.Temperature) : Prop :=
  framework.uphillAcceptanceProbabilityValueAt update oldConfiguration
      proposedConfiguration temperature =
    Real.exp
      (-framework.energyChangeValueAt oldConfiguration proposedConfiguration
          framework.selectedEnergy /
        framework.thermalEnergyValueAt temperature)

/--
The uphill acceptance claim is not a free label: it retains the positive
energy branch, positive `kT`, and the source's exponential probability.
-/
def uphillMoveAcceptedWithBoltzmannProbability
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (temperature : T.Temperature) : Prop :=
  framework.proposedMoveRaisesEnergy oldConfiguration proposedConfiguration
      framework.selectedEnergy ∧
    framework.positiveThermalEnergyAt temperature ∧
      framework.uphillBoltzmannProbabilityFormulaAt update oldConfiguration
        proposedConfiguration temperature

/--
The two source branches are conditional rules, not simultaneous facts about
one selected proposal.
-/
def downhillAcceptanceRuleAt
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  framework.proposedMoveLowersEnergy oldConfiguration proposedConfiguration
      framework.selectedEnergy →
    framework.downhillMoveAccepted update oldConfiguration proposedConfiguration

def uphillAcceptanceRuleAt
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (temperature : T.Temperature) : Prop :=
  framework.proposedMoveRaisesEnergy oldConfiguration proposedConfiguration
      framework.selectedEnergy →
    framework.uphillMoveAcceptedWithBoltzmannProbability update
      oldConfiguration proposedConfiguration temperature

theorem downhill_and_uphill_energy_branches_are_disjoint
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (energy : T.Energy)
    (downhill :
      framework.proposedMoveLowersEnergy oldConfiguration proposedConfiguration
        energy)
    (uphill :
      framework.proposedMoveRaisesEnergy oldConfiguration proposedConfiguration
        energy) : False := by
  unfold proposedMoveLowersEnergy at downhill
  unfold proposedMoveRaisesEnergy at uphill
  linarith

theorem uphill_boltzmann_formula_gives_probability_strictly_between_zero_and_one
    (framework : ModifiedMonteCarloFramework T)
    (update : T.Update)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (temperature : T.Temperature)
    (uphill :
      framework.uphillMoveAcceptedWithBoltzmannProbability update
        oldConfiguration proposedConfiguration temperature) :
    0 < framework.uphillAcceptanceProbabilityValueAt update oldConfiguration
        proposedConfiguration temperature ∧
      framework.uphillAcceptanceProbabilityValueAt update oldConfiguration
          proposedConfiguration temperature < 1 := by
  rcases uphill with ⟨energyIncrease, positiveThermal, formula⟩
  unfold proposedMoveRaisesEnergy at energyIncrease
  unfold positiveThermalEnergyAt at positiveThermal
  unfold uphillBoltzmannProbabilityFormulaAt at formula
  rw [formula]
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_lt_one_iff.mpr
    exact
      div_neg_of_neg_of_pos (neg_neg_of_pos energyIncrease) positiveThermal

def FinitePeriodicSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.classicalStatisticsAssumed
      framework.finitePeriodicDescription ∧
    framework.finiteParticleSystem framework.finitePeriodicDescription ∧
    framework.twoBodySphericalInteractions
        framework.finitePeriodicDescription ∧
    framework.potentialFallsOffRapidlyWithDistance
        framework.finitePeriodicDescription ∧
      framework.periodicReplicaConstruction
        framework.finitePeriodicDescription framework.representedSubstance ∧
      framework.surfaceEffectsReduced framework.finitePeriodicDescription

def FinitePeriodicModelCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.FinitePeriodicSetup →
    framework.finiteSystemRepresentsOnePhaseSubstance
      framework.finitePeriodicDescription framework.representedSubstance ∧
      framework.minimumPeriodicImageContributionSufficient
        framework.finitePeriodicDescription

def FinitePeriodicModelResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.finiteParticleSystem framework.finitePeriodicDescription ∧
    framework.periodicReplicaConstruction
      framework.finitePeriodicDescription framework.representedSubstance ∧
    framework.finiteSystemRepresentsOnePhaseSubstance
      framework.finitePeriodicDescription framework.representedSubstance ∧
    framework.potentialFallsOffRapidlyWithDistance
      framework.finitePeriodicDescription ∧
      framework.minimumPeriodicImageContributionSufficient
        framework.finitePeriodicDescription

theorem finite_periodic_cell_represents_the_selected_one_phase_system
    (framework : ModifiedMonteCarloFramework T)
    (setup : framework.FinitePeriodicSetup)
    (calculation : framework.FinitePeriodicModelCalculation) :
    framework.FinitePeriodicModelResult := by
  have result := calculation setup
  exact
    ⟨setup.2.1, setup.2.2.2.2.1, result.1,
      setup.2.2.2.1, result.2⟩

theorem finite_periodic_model_retains_minimum_image_scope
    (framework : ModifiedMonteCarloFramework T)
    (result : framework.FinitePeriodicModelResult) :
    framework.potentialFallsOffRapidlyWithDistance
        framework.finitePeriodicDescription ∧
      framework.minimumPeriodicImageContributionSufficient
        framework.finitePeriodicDescription :=
  result.2.2.2

/-- The configuration-space Boltzmann factor in journal p. 1088, Eq. (2). -/
noncomputable def equationTwoConfigurationBoltzmannWeightValueAt
    (framework : ModifiedMonteCarloFramework T)
    (configuration : T.Configuration) : ℝ :=
  Real.exp
    (-framework.energyValueAt framework.selectedEnergy configuration /
      framework.thermalEnergyValueAt framework.selectedTemperature)

/-- Equation (2) has a positive physical thermal scale and an actual positive
configuration-space partition denominator. -/
def EquationTwoCanonicalPartitionFormulaAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  0 < framework.thermalEnergyValueAt framework.selectedTemperature ∧
    0 < framework.canonicalPartitionValueAt
        framework.finitePeriodicDescription framework.selectedTemperature ∧
      framework.canonicalConfigurationIntegralValueAt
          framework.finitePeriodicDescription
          framework.equationTwoConfigurationBoltzmannWeightValueAt =
        framework.canonicalPartitionValueAt
          framework.finitePeriodicDescription framework.selectedTemperature

/-- The selected configuration distribution is the normalized Boltzmann
density on its actual admissible domain. -/
def EquationTwoNormalizedConfigurationProbabilityFormulaAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription framework.initialConfiguration ∧
    (∀ configuration,
      framework.canonicalConfigurationAdmissibleAt
          framework.finitePeriodicDescription configuration →
        framework.canonicalConfigurationProbabilityValueAt
            framework.canonicalEnsemble configuration =
          framework.equationTwoConfigurationBoltzmannWeightValueAt
              configuration /
            framework.canonicalPartitionValueAt
              framework.finitePeriodicDescription
                framework.selectedTemperature) ∧
      framework.canonicalConfigurationIntegralValueAt
          framework.finitePeriodicDescription
          (framework.canonicalConfigurationProbabilityValueAt
            framework.canonicalEnsemble) = 1

/-- The source's actual Eq. (2) observable is the Boltzmann-weighted
configuration integral divided by its partition denominator. -/
def EquationTwoCanonicalAverageFormulaAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.canonicalExpectationValueAt
      framework.finitePeriodicDescription framework.canonicalEnsemble
        framework.selectedObservable =
    framework.canonicalConfigurationIntegralValueAt
        framework.finitePeriodicDescription
        (fun configuration =>
          framework.canonicalObservableValueAt
              framework.selectedObservable configuration *
            framework.equationTwoConfigurationBoltzmannWeightValueAt
              configuration) /
      framework.canonicalPartitionValueAt
        framework.finitePeriodicDescription framework.selectedTemperature

/-- The named canonical target retains all numerical content of its printed
configuration-space normalization and average. -/
def EquationTwoCanonicalConfigurationFormulaAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.EquationTwoCanonicalPartitionFormulaAt ∧
    framework.EquationTwoNormalizedConfigurationProbabilityFormulaAt ∧
      framework.EquationTwoCanonicalAverageFormulaAt

def CanonicalTargetSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.canonicalEquilibriumTarget
      framework.finitePeriodicDescription framework.canonicalEnsemble ∧
    framework.velocityIndependentForces framework.finitePeriodicDescription

def CanonicalReductionCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.FinitePeriodicModelResult →
    framework.CanonicalTargetSetup →
      framework.momentumIntegralsSeparate
          framework.finitePeriodicDescription ∧
        framework.configurationIntegralRepresentsCanonicalAverage
          framework.finitePeriodicDescription framework.canonicalEnsemble
            framework.selectedObservable ∧
          framework.EquationTwoCanonicalConfigurationFormulaAt

def CanonicalTargetResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.canonicalEquilibriumTarget
      framework.finitePeriodicDescription framework.canonicalEnsemble ∧
    framework.momentumIntegralsSeparate framework.finitePeriodicDescription ∧
      framework.configurationIntegralRepresentsCanonicalAverage
        framework.finitePeriodicDescription framework.canonicalEnsemble
          framework.selectedObservable ∧
        framework.EquationTwoCanonicalConfigurationFormulaAt

theorem velocity_independence_reduces_the_canonical_average_to_configuration_space
    (framework : ModifiedMonteCarloFramework T)
    (finite : framework.FinitePeriodicModelResult)
    (setup : framework.CanonicalTargetSetup)
    (calculation : framework.CanonicalReductionCalculation) :
    framework.CanonicalTargetResult := by
  have result := calculation finite setup
  exact ⟨setup.1, result.1, result.2.1, result.2.2⟩

theorem canonical_target_retains_printed_equation_two_configuration_formula
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult) :
    framework.EquationTwoCanonicalConfigurationFormulaAt :=
  target.2.2.2

/-- The two states in the original pp. 1088-1089 population-flow argument
belong to the canonical configuration space, and their allowed one-particle
proposal has the same strictly positive probability in either direction. -/
def PositiveSymmetricProposalPairAt
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription oldConfiguration ∧
    framework.canonicalConfigurationAdmissibleAt
        framework.finitePeriodicDescription proposedConfiguration ∧
      0 < framework.proposalProbabilityValueAt
          framework.selectedProposal oldConfiguration proposedConfiguration ∧
        framework.proposalProbabilityValueAt
            framework.selectedProposal oldConfiguration proposedConfiguration =
          framework.proposalProbabilityValueAt
            framework.selectedProposal proposedConfiguration oldConfiguration

/-- The directional population counts use the uphill proposal multiplied by
its Boltzmann acceptance, while the reverse downhill proposal is accepted
without suppression. Rejected uphill attempts are therefore not silently
removed by renormalizing accepted moves. -/
def UphillPairTransitionFormulaAt
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  framework.proposedMoveRaisesEnergy oldConfiguration proposedConfiguration
      framework.selectedEnergy ∧
    framework.uphillBoltzmannProbabilityFormulaAt
        framework.selectedUpdate oldConfiguration proposedConfiguration
          framework.selectedTemperature ∧
      framework.transitionProbabilityValueAt
          framework.selectedUpdate oldConfiguration proposedConfiguration =
        framework.proposalProbabilityValueAt
            framework.selectedProposal oldConfiguration proposedConfiguration *
          framework.uphillAcceptanceProbabilityValueAt
            framework.selectedUpdate oldConfiguration proposedConfiguration
              framework.selectedTemperature ∧
        framework.transitionProbabilityValueAt
            framework.selectedUpdate proposedConfiguration oldConfiguration =
          framework.proposalProbabilityValueAt
            framework.selectedProposal proposedConfiguration oldConfiguration

/-- Source equations (5)-(6) compare actual positive directional ensemble
fluxes, not a free proposition named for detailed balance. -/
def PairwisePopulationFluxBalanceAt
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration) : Prop :=
  0 < framework.canonicalConfigurationProbabilityValueAt
      framework.canonicalEnsemble oldConfiguration ∧
    0 < framework.canonicalConfigurationProbabilityValueAt
        framework.canonicalEnsemble proposedConfiguration ∧
      0 < framework.transitionProbabilityValueAt
          framework.selectedUpdate oldConfiguration proposedConfiguration ∧
        0 < framework.transitionProbabilityValueAt
            framework.selectedUpdate proposedConfiguration oldConfiguration ∧
          framework.canonicalConfigurationProbabilityValueAt
              framework.canonicalEnsemble oldConfiguration *
                framework.transitionProbabilityValueAt
                  framework.selectedUpdate oldConfiguration proposedConfiguration =
            framework.canonicalConfigurationProbabilityValueAt
                framework.canonicalEnsemble proposedConfiguration *
                  framework.transitionProbabilityValueAt
                    framework.selectedUpdate proposedConfiguration oldConfiguration

/-- The printed canonical density and the two accepted-transition formulas
derive the original directional population equality. -/
theorem canonical_equation_two_and_transition_formulas_balance_population_flux
    (framework : ModifiedMonteCarloFramework T)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (canonical : framework.EquationTwoCanonicalConfigurationFormulaAt)
    (proposal : framework.PositiveSymmetricProposalPairAt
      oldConfiguration proposedConfiguration)
    (transitions : framework.UphillPairTransitionFormulaAt
      oldConfiguration proposedConfiguration) :
    framework.PairwisePopulationFluxBalanceAt
      oldConfiguration proposedConfiguration := by
  rcases canonical with ⟨partition, probabilities, _average⟩
  rcases partition with ⟨thermalPositive, partitionPositive, _integral⟩
  rcases probabilities with ⟨_initial, probabilityFormula, _normalized⟩
  rcases proposal with
    ⟨oldAdmissible, proposedAdmissible, proposalPositive, proposalSymmetry⟩
  rcases transitions with
    ⟨_uphill, acceptanceFormula, forwardTransition, reverseTransition⟩
  have oldProbability := probabilityFormula oldConfiguration oldAdmissible
  have proposedProbability :=
    probabilityFormula proposedConfiguration proposedAdmissible
  have acceptancePositive :
      0 < framework.uphillAcceptanceProbabilityValueAt
        framework.selectedUpdate oldConfiguration proposedConfiguration
          framework.selectedTemperature := by
    rw [acceptanceFormula]
    exact Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [oldProbability]
    exact div_pos (Real.exp_pos _) partitionPositive
  · rw [proposedProbability]
    exact div_pos (Real.exp_pos _) partitionPositive
  · rw [forwardTransition]
    exact mul_pos proposalPositive acceptancePositive
  · rw [reverseTransition, ← proposalSymmetry]
    exact proposalPositive
  · rw [oldProbability, proposedProbability, forwardTransition,
      reverseTransition, ← proposalSymmetry, acceptanceFormula]
    unfold equationTwoConfigurationBoltzmannWeightValueAt
    unfold uphillBoltzmannProbabilityFormulaAt at acceptanceFormula
    unfold energyChangeValueAt
    have exponentIdentity :
        (-framework.energyValueAt framework.selectedEnergy oldConfiguration /
            framework.thermalEnergyValueAt framework.selectedTemperature) +
          (-(framework.energyValueAt framework.selectedEnergy proposedConfiguration -
              framework.energyValueAt framework.selectedEnergy oldConfiguration) /
            framework.thermalEnergyValueAt framework.selectedTemperature) =
          -framework.energyValueAt framework.selectedEnergy proposedConfiguration /
            framework.thermalEnergyValueAt framework.selectedTemperature := by
      ring
    have exponentialIdentity :
        Real.exp
              (-framework.energyValueAt framework.selectedEnergy oldConfiguration /
                framework.thermalEnergyValueAt framework.selectedTemperature) *
            Real.exp
              (-(framework.energyValueAt framework.selectedEnergy proposedConfiguration -
                  framework.energyValueAt framework.selectedEnergy oldConfiguration) /
                framework.thermalEnergyValueAt framework.selectedTemperature) =
          Real.exp
            (-framework.energyValueAt framework.selectedEnergy proposedConfiguration /
              framework.thermalEnergyValueAt framework.selectedTemperature) := by
      rw [← Real.exp_add, exponentIdentity]
    calc
      (Real.exp
            (-framework.energyValueAt framework.selectedEnergy oldConfiguration /
              framework.thermalEnergyValueAt framework.selectedTemperature) /
          framework.canonicalPartitionValueAt
            framework.finitePeriodicDescription framework.selectedTemperature) *
          (framework.proposalProbabilityValueAt
              framework.selectedProposal oldConfiguration proposedConfiguration *
            Real.exp
              (-(framework.energyValueAt framework.selectedEnergy proposedConfiguration -
                  framework.energyValueAt framework.selectedEnergy oldConfiguration) /
                framework.thermalEnergyValueAt framework.selectedTemperature)) =
          (Real.exp
              (-framework.energyValueAt framework.selectedEnergy oldConfiguration /
                framework.thermalEnergyValueAt framework.selectedTemperature) *
            Real.exp
              (-(framework.energyValueAt framework.selectedEnergy proposedConfiguration -
                  framework.energyValueAt framework.selectedEnergy oldConfiguration) /
                framework.thermalEnergyValueAt framework.selectedTemperature) /
              framework.canonicalPartitionValueAt
                framework.finitePeriodicDescription framework.selectedTemperature) *
            framework.proposalProbabilityValueAt
              framework.selectedProposal oldConfiguration proposedConfiguration := by
                ring
      _ =
          (Real.exp
              (-framework.energyValueAt framework.selectedEnergy proposedConfiguration /
                framework.thermalEnergyValueAt framework.selectedTemperature) /
            framework.canonicalPartitionValueAt
              framework.finitePeriodicDescription framework.selectedTemperature) *
            framework.proposalProbabilityValueAt
              framework.selectedProposal oldConfiguration proposedConfiguration := by
                rw [exponentialIdentity]

/-- Metropolis's shared canonical state retains the actual configuration
integral and positive `kT`; its source is not Jaynes's entropy optimization. -/
noncomputable def toCanonicalGibbsContext
    (framework : ModifiedMonteCarloFramework T) :
    CanonicalGibbsContext
      T.Description T.Configuration T.Ensemble T.Energy T.Regime where
  selectedSystem := framework.finitePeriodicDescription
  selectedDistribution := framework.canonicalEnsemble
  selectedEnergy := framework.selectedEnergy
  selectedRegime := framework.finiteModelRegime
  selectedBranch := .continuousConfigurationEnsemble
  selectedNormalization := .continuumConfigurationIntegral
  selectedInverseTemperature :=
    1 / framework.thermalEnergyValueAt framework.selectedTemperature
  selectedPartitionValue :=
    framework.canonicalPartitionValueAt
      framework.finitePeriodicDescription framework.selectedTemperature
  validity.validAt := fun description regime =>
    description = framework.finitePeriodicDescription /\
      regime = framework.finiteModelRegime /\
        framework.finiteParticleSystem description /\
          framework.periodicReplicaConstruction
            description framework.representedSubstance
  stateAdmissibleAt := fun configuration description regime =>
    framework.canonicalConfigurationAdmissibleAt description configuration /\
      description = framework.finitePeriodicDescription /\
        regime = framework.finiteModelRegime
  stateEnergyValueAt := framework.energyValueAt
  probabilityValueAt := framework.canonicalConfigurationProbabilityValueAt
  normalizationValueAt := fun values description _regime =>
    framework.canonicalConfigurationIntegralValueAt description values
  energySpectrumSelectedAt := fun energy description regime =>
    energy = framework.selectedEnergy /\
      description = framework.finitePeriodicDescription /\
        regime = framework.finiteModelRegime /\
          0 < framework.thermalEnergyValueAt framework.selectedTemperature
  distributionSelectedAt := fun distribution description regime =>
    distribution = framework.canonicalEnsemble /\
      description = framework.finitePeriodicDescription /\
        regime = framework.finiteModelRegime /\
          framework.canonicalEquilibriumTarget description distribution
  branchSupportsNormalizationAt :=
    fun branch normalization description regime =>
      branch = .continuousConfigurationEnsemble /\
        normalization = .continuumConfigurationIntegral /\
          description = framework.finitePeriodicDescription /\
            regime = framework.finiteModelRegime /\
              framework.momentumIntegralsSeparate description
  sourceCanonicalCalculationCompletedAt :=
    fun branch distribution energy inverseTemperature partition
        description regime =>
      branch = .continuousConfigurationEnsemble /\
        distribution = framework.canonicalEnsemble /\
          energy = framework.selectedEnergy /\
            inverseTemperature =
                1 / framework.thermalEnergyValueAt
                  framework.selectedTemperature /\
              partition =
                  framework.canonicalPartitionValueAt
                    framework.finitePeriodicDescription
                      framework.selectedTemperature /\
                description = framework.finitePeriodicDescription /\
                  regime = framework.finiteModelRegime /\
                    framework.velocityIndependentForces description /\
                      framework.momentumIntegralsSeparate description /\
                        framework.configurationIntegralRepresentsCanonicalAverage
                            description distribution
                              framework.selectedObservable /\
                          framework.EquationTwoCanonicalConfigurationFormulaAt

theorem shared_canonical_weight_is_the_printed_metropolis_boltzmann_factor
    (framework : ModifiedMonteCarloFramework T)
    (configuration : T.Configuration) :
    framework.toCanonicalGibbsContext.canonicalBoltzmannWeightAt
        configuration =
      framework.equationTwoConfigurationBoltzmannWeightValueAt
        configuration := by
  dsimp [CanonicalGibbsContext.canonicalBoltzmannWeightAt,
    toCanonicalGibbsContext,
    equationTwoConfigurationBoltzmannWeightValueAt]
  congr 1
  ring

theorem finite_periodic_canonical_target_realizes_nonvacuous_gibbs_normalization
    (framework : ModifiedMonteCarloFramework T)
    (finite : framework.FinitePeriodicModelResult)
    (setup : framework.CanonicalTargetSetup)
    (target : framework.CanonicalTargetResult) :
    framework.toCanonicalGibbsContext
      |>.NonvacuousCanonicalGibbsNormalizationAt := by
  have formula :=
    framework
      |>.canonical_target_retains_printed_equation_two_configuration_formula
        target
  have weightsEqual :
      framework.toCanonicalGibbsContext.canonicalBoltzmannWeightAt =
        framework.equationTwoConfigurationBoltzmannWeightValueAt := by
    funext configuration
    exact
      framework
        |>.shared_canonical_weight_is_the_printed_metropolis_boltzmann_factor
          configuration
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      ⟨⟨rfl, rfl, finite.1, finite.2.1⟩,
        ⟨rfl, rfl, rfl, formula.1.1⟩,
        ⟨rfl, rfl, rfl, target.1⟩,
        ⟨rfl, rfl, rfl, rfl, target.2.1⟩,
        ⟨framework.initialConfiguration, formula.2.1.1, rfl, rfl⟩⟩
  · refine ⟨formula.1.2.1, ?_⟩
    change
      framework.canonicalConfigurationIntegralValueAt
          framework.finitePeriodicDescription
          framework.toCanonicalGibbsContext.canonicalBoltzmannWeightAt =
        framework.canonicalPartitionValueAt
          framework.finitePeriodicDescription framework.selectedTemperature
    rw [weightsEqual]
    exact formula.1.2.2
  · constructor
    · intro configuration admissible
      rw [framework
        |>.shared_canonical_weight_is_the_printed_metropolis_boltzmann_factor
          configuration]
      exact formula.2.1.2.1 configuration admissible.1
    · exact formula.2.1.2.2
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, setup.2,
        target.2.1, target.2.2.1, formula⟩

def metropolisCanonicalGibbsDerivationObtains
    (framework : ModifiedMonteCarloFramework T) :
    MetropolisCanonicalGibbsDerivation -> Prop
  | .finitePeriodicVelocitySeparationAndNormalizedEquationTwo =>
      framework.FinitePeriodicSetup /\
        framework.FinitePeriodicModelCalculation /\
          framework.CanonicalTargetSetup /\
            framework.CanonicalReductionCalculation /\
              framework.EquationTwoCanonicalConfigurationFormulaAt

theorem periodic_canonical_inputs_realize_source_gibbs_explanation
    (framework : ModifiedMonteCarloFramework T)
    (finiteSetup : framework.FinitePeriodicSetup)
    (finiteCalculation : framework.FinitePeriodicModelCalculation)
    (targetSetup : framework.CanonicalTargetSetup)
    (reduction : framework.CanonicalReductionCalculation) :
    framework.toCanonicalGibbsContext
      |>.SourceStructuralCanonicalGibbsExplanationAt
        .finitePeriodicVelocitySeparationAndNormalizedEquationTwo
        framework.metropolisCanonicalGibbsDerivationObtains := by
  have finite :=
    framework.finite_periodic_cell_represents_the_selected_one_phase_system
      finiteSetup finiteCalculation
  have target :=
    framework
      |>.velocity_independence_reduces_the_canonical_average_to_configuration_space
        finite targetSetup reduction
  have formula :=
    framework
      |>.canonical_target_retains_printed_equation_two_configuration_formula
        target
  exact
    framework.toCanonicalGibbsContext
      |>.source_derivation_and_nonvacuous_canonical_gibbs_realize_source_explanation
        .finitePeriodicVelocitySeparationAndNormalizedEquationTwo
        framework.metropolisCanonicalGibbsDerivationObtains
        ⟨finiteSetup, finiteCalculation, targetSetup, reduction, formula⟩
        (framework
          |>.finite_periodic_canonical_target_realizes_nonvacuous_gibbs_normalization
            finite targetSetup target)

theorem shared_source_metropolis_gibbs_route_retains_original_derivation
    (framework : ModifiedMonteCarloFramework T)
    (explanation :
      framework.toCanonicalGibbsContext
        |>.SourceStructuralCanonicalGibbsExplanationAt
          .finitePeriodicVelocitySeparationAndNormalizedEquationTwo
          framework.metropolisCanonicalGibbsDerivationObtains) :
    framework.FinitePeriodicSetup /\
      framework.FinitePeriodicModelCalculation /\
        framework.CanonicalTargetSetup /\
          framework.CanonicalReductionCalculation /\
            framework.EquationTwoCanonicalConfigurationFormulaAt :=
  framework.toCanonicalGibbsContext
    |>.source_structural_canonical_gibbs_explanation_exposes_derivation
      (sourceDerivation :=
        .finitePeriodicVelocitySeparationAndNormalizedEquationTwo)
      (derivationObtains := framework.metropolisCanonicalGibbsDerivationObtains)
      explanation

def NaiveSamplingSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.uniformlySampledConfigurations framework.selectedProposal ∧
    framework.boltzmannWeightsAppliedAfterSampling framework.selectedProposal ∧
    framework.denseConfigurationsUsuallyHaveNegligibleWeight
      framework.finitePeriodicDescription framework.selectedProposal

def NaiveSamplingCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.CanonicalTargetResult →
    framework.NaiveSamplingSetup →
      ¬framework.naiveWeightedSamplingPractical
        framework.finitePeriodicDescription framework.selectedProposal

def NaiveSamplingAssessment
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  ¬framework.naiveWeightedSamplingPractical
    framework.finitePeriodicDescription framework.selectedProposal

theorem dense_configuration_weight_concentration_rejects_naive_sampling
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (setup : framework.NaiveSamplingSetup)
    (calculation : framework.NaiveSamplingCalculation) :
    framework.NaiveSamplingAssessment :=
  calculation target setup

def MetropolisUpdateSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.localDisplacementProposal
      framework.selectedParticle framework.initialConfiguration
        framework.selectedProposal ∧
    framework.proposalWindowHasPositiveWidth framework.selectedProposal ∧
      framework.periodicWrapPreservesConfigurationSpace
          framework.finitePeriodicDescription framework.selectedProposal ∧
        framework.everyParticleAttemptedInSuccession
            framework.selectedUpdate ∧
          framework.eachAllowedLocalMoveHasFiniteProbability
              framework.selectedProposal ∧
            framework.proposalSymmetric
              framework.selectedProposal framework.initialConfiguration
                framework.proposedConfiguration ∧
              framework.updateImplementsProposal
                framework.selectedUpdate framework.selectedProposal

def AcceptanceRuleCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.CanonicalTargetResult →
    framework.MetropolisUpdateSetup →
      framework.downhillAcceptanceRuleAt
          framework.selectedUpdate framework.initialConfiguration
            framework.proposedConfiguration ∧
        framework.uphillAcceptanceRuleAt
            framework.selectedUpdate framework.initialConfiguration
              framework.proposedConfiguration framework.selectedTemperature ∧
          framework.rejectedMoveRetainsOldConfiguration
              framework.selectedUpdate framework.initialConfiguration ∧
            framework.everyAttemptCountsAsNewSample
              framework.selectedUpdate framework.initialConfiguration

def MetropolisUpdateResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.localDisplacementProposal
      framework.selectedParticle framework.initialConfiguration
        framework.selectedProposal ∧
    framework.proposalWindowHasPositiveWidth framework.selectedProposal ∧
      framework.periodicWrapPreservesConfigurationSpace
          framework.finitePeriodicDescription framework.selectedProposal ∧
        framework.everyParticleAttemptedInSuccession
            framework.selectedUpdate ∧
          framework.eachAllowedLocalMoveHasFiniteProbability
              framework.selectedProposal ∧
            framework.proposalSymmetric
              framework.selectedProposal framework.initialConfiguration
                framework.proposedConfiguration ∧
              framework.updateImplementsProposal
                framework.selectedUpdate framework.selectedProposal ∧
                framework.downhillAcceptanceRuleAt
                  framework.selectedUpdate framework.initialConfiguration
                    framework.proposedConfiguration ∧
                  framework.uphillAcceptanceRuleAt
                    framework.selectedUpdate framework.initialConfiguration
                      framework.proposedConfiguration
                        framework.selectedTemperature ∧
                    framework.rejectedMoveRetainsOldConfiguration
                      framework.selectedUpdate framework.initialConfiguration ∧
                      framework.everyAttemptCountsAsNewSample
                        framework.selectedUpdate framework.initialConfiguration ∧
                        framework.EquationTwoCanonicalConfigurationFormulaAt

theorem symmetric_proposal_and_acceptance_rule_define_the_modified_update
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (setup : framework.MetropolisUpdateSetup)
    (calculation : framework.AcceptanceRuleCalculation) :
    framework.MetropolisUpdateResult := by
  have result := calculation target setup
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2, result.1, result.2.1, result.2.2.1,
      result.2.2.2, target.2.2.2⟩

/-- The selected modified update retains the source's normalized canonical
target instead of forgetting the actual candidate ensemble before the
population-flow argument begins. -/
theorem metropolis_update_retains_canonical_equation_two
    (framework : ModifiedMonteCarloFramework T)
    (update : framework.MetropolisUpdateResult) :
    framework.EquationTwoCanonicalConfigurationFormulaAt := by
  rcases update with
    ⟨_local, _window, _wrap, _attempts, _finiteMove, _symmetric,
      _implemented, _downhill, _uphill, _rejected, _counted, canonical⟩
  exact canonical

/-- The p. 1089 pairwise equilibrium claim is quantified over admissible
states connected by an actual positive symmetric proposal; its conclusion is
the positive, value-level equality of the two directional population fluxes. -/
def CanonicalPairwisePopulationFluxAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  ∀ oldConfiguration proposedConfiguration,
    framework.PositiveSymmetricProposalPairAt
        oldConfiguration proposedConfiguration →
      framework.proposedMoveRaisesEnergy oldConfiguration proposedConfiguration
          framework.selectedEnergy →
        framework.PairwisePopulationFluxBalanceAt
          oldConfiguration proposedConfiguration

def PairwiseBalanceCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.MetropolisUpdateResult →
    framework.updateSatisfiesDetailedBalance
        framework.selectedUpdate framework.canonicalEnsemble ∧
      ∀ oldConfiguration proposedConfiguration,
        framework.PositiveSymmetricProposalPairAt
            oldConfiguration proposedConfiguration →
          framework.proposedMoveRaisesEnergy oldConfiguration
              proposedConfiguration framework.selectedEnergy →
            framework.UphillPairTransitionFormulaAt
              oldConfiguration proposedConfiguration

def AccessibilityCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.FinitePeriodicModelResult →
    framework.MetropolisUpdateResult →
      framework.configurationSpaceAccessible framework.selectedUpdate

def PairwiseBalanceResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.updateSatisfiesDetailedBalance
      framework.selectedUpdate framework.canonicalEnsemble ∧
    framework.configurationSpaceAccessible framework.selectedUpdate ∧
      framework.CanonicalPairwisePopulationFluxAt

theorem acceptance_ratio_and_reachability_supply_balance_and_accessibility
    (framework : ModifiedMonteCarloFramework T)
    (finite : framework.FinitePeriodicModelResult)
    (update : framework.MetropolisUpdateResult)
    (balanceCalculation : framework.PairwiseBalanceCalculation)
    (accessibilityCalculation : framework.AccessibilityCalculation) :
    framework.PairwiseBalanceResult := by
  obtain ⟨namedBalance, transitionReadout⟩ := balanceCalculation update
  have canonical := framework.metropolis_update_retains_canonical_equation_two update
  refine ⟨namedBalance, accessibilityCalculation finite update, ?_⟩
  intro oldConfiguration proposedConfiguration proposal uphill
  exact
    framework.canonical_equation_two_and_transition_formulas_balance_population_flux
      oldConfiguration proposedConfiguration canonical proposal
        (transitionReadout oldConfiguration proposedConfiguration proposal uphill)

/-- The completed source-local balance result exposes the original positive
population-flow equality independently of the retained global balance label. -/
theorem established_metropolis_balance_retains_population_flux_equation
    (framework : ModifiedMonteCarloFramework T)
    (balance : framework.PairwiseBalanceResult) :
    framework.CanonicalPairwisePopulationFluxAt :=
  balance.2.2

/-- Global detailed balance retains the actual directional population
equality even for disconnected admissible state pairs. -/
theorem established_metropolis_balance_equates_every_admissible_population_flux
    (framework : ModifiedMonteCarloFramework T)
    (balance : framework.PairwiseBalanceResult)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (oldAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription oldConfiguration)
    (proposedAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription proposedConfiguration) :
    framework.canonicalConfigurationProbabilityValueAt
          framework.canonicalEnsemble oldConfiguration *
        framework.transitionProbabilityValueAt
          framework.selectedUpdate oldConfiguration proposedConfiguration =
      framework.canonicalConfigurationProbabilityValueAt
          framework.canonicalEnsemble proposedConfiguration *
        framework.transitionProbabilityValueAt
          framework.selectedUpdate proposedConfiguration oldConfiguration :=
  balance.1 oldConfiguration proposedConfiguration
    oldAdmissible proposedAdmissible

/-- The independently supplied accessibility calculation yields actual finite
positive-transition paths between every admissible configuration pair. -/
theorem established_metropolis_balance_connects_every_admissible_configuration
    (framework : ModifiedMonteCarloFramework T)
    (balance : framework.PairwiseBalanceResult)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (oldAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription oldConfiguration)
    (proposedAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription proposedConfiguration) :
    framework.FinitePositiveUpdateReachabilityAt
      framework.selectedUpdate oldConfiguration proposedConfiguration :=
  balance.2.1 oldConfiguration proposedConfiguration
    oldAdmissible proposedAdmissible

def CanonicalEquilibrationCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.PairwiseBalanceResult →
    framework.repeatedUpdatesConvergeTo
      framework.selectedUpdate framework.canonicalEnsemble

def CanonicalEnsembleInterpretation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.CanonicalTargetResult →
    framework.repeatedUpdatesConvergeTo
        framework.selectedUpdate framework.canonicalEnsemble →
      framework.updateProducesCanonicalEnsemble
        framework.finitePeriodicDescription framework.finiteModelRegime
          framework.selectedUpdate framework.canonicalEnsemble

def CanonicalSamplingResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.canonicalEquilibriumTarget
      framework.finitePeriodicDescription framework.canonicalEnsemble ∧
    framework.updateSatisfiesDetailedBalance
      framework.selectedUpdate framework.canonicalEnsemble ∧
    framework.configurationSpaceAccessible framework.selectedUpdate ∧
    framework.repeatedUpdatesConvergeTo
      framework.selectedUpdate framework.canonicalEnsemble ∧
    framework.updateProducesCanonicalEnsemble
      framework.finitePeriodicDescription framework.finiteModelRegime
        framework.selectedUpdate framework.canonicalEnsemble ∧
      framework.CanonicalPairwisePopulationFluxAt

theorem balance_accessibility_and_iteration_yield_canonical_sampling
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.CanonicalSamplingResult := by
  have convergence := calculation balance
  exact
    ⟨target.1, balance.1, balance.2.1, convergence,
      interpretation target convergence, balance.2.2⟩

/-- The final asymptotic-sampling result retains the actual source population
equation instead of reducing it back to a named detailed-balance predicate. -/
theorem canonical_sampling_retains_population_flux_equation
    (framework : ModifiedMonteCarloFramework T)
    (sampling : framework.CanonicalSamplingResult) :
    framework.CanonicalPairwisePopulationFluxAt :=
  sampling.2.2.2.2.2

/-- Completed canonical sampling keeps finite positive update paths without
claiming that any selected finite numerical run has already converged. -/
theorem canonical_sampling_connects_every_admissible_configuration
    (framework : ModifiedMonteCarloFramework T)
    (sampling : framework.CanonicalSamplingResult)
    (oldConfiguration proposedConfiguration : T.Configuration)
    (oldAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription oldConfiguration)
    (proposedAdmissible : framework.canonicalConfigurationAdmissibleAt
      framework.finitePeriodicDescription proposedConfiguration) :
    framework.FinitePositiveUpdateReachabilityAt
      framework.selectedUpdate oldConfiguration proposedConfiguration :=
  sampling.2.2.1 oldConfiguration proposedConfiguration
    oldAdmissible proposedAdmissible

def toEquilibriumSamplingContext
    (framework : ModifiedMonteCarloFramework T) :
    EquilibriumSamplingContext
      T.Description T.Regime T.Update T.Ensemble where
  selectedDescription := framework.finitePeriodicDescription
  selectedRegime := framework.finiteModelRegime
  selectedUpdate := framework.selectedUpdate
  selectedEnsemble := framework.canonicalEnsemble
  validity := { validAt := framework.calculationValidAt }
  equilibriumTarget := framework.canonicalEquilibriumTarget
  detailedBalance := framework.updateSatisfiesDetailedBalance
  targetSpaceAccessibleBy := fun update _ =>
    framework.configurationSpaceAccessible update
  repeatedUpdatesConvergeTo := framework.repeatedUpdatesConvergeTo
  updateProducesEquilibriumEnsemble :=
    framework.updateProducesCanonicalEnsemble
  selectedFiniteRunConverged := framework.selectedFiniteRunConverged

/-- The exact proof-free shared model selected by the Metropolis route. -/
def equilibriumSamplingModel
    (framework : ModifiedMonteCarloFramework T) :
    EquilibriumSamplingModel
      T.Description T.Regime T.Update T.Ensemble :=
  framework.toEquilibriumSamplingContext.selectedModel

theorem equilibrium_sampling_model_retains_paper_semantics
    (framework : ModifiedMonteCarloFramework T) :
    framework.toEquilibriumSamplingContext
      |>.SelectedEquilibriumSamplingSemanticsAt
        framework.equilibriumSamplingModel :=
  rfl

/--
Paper-local theory and world meanings of every shared equilibrium-sampling
claim. The represented process includes accessibility in addition to the
claim's shared semantic content.
-/
def toEquilibriumSamplingInterpretation
    (framework : ModifiedMonteCarloFramework T) :
    EquilibriumSamplingInterpretation
      (ModifiedMonteCarloFramework T)
      (MetropolisEquilibriumSamplingProcess T)
      T.Description T.Regime T.Update T.Ensemble where
  theoryUsesEquilibriumSamplingModel := fun theory model =>
    theory = framework ∧
      model = framework.equilibriumSamplingModel
  equilibriumSamplingModelRepresentsWorld := fun model world =>
    model = framework.equilibriumSamplingModel ∧
      model.description = world.description ∧
        model.regime = world.regime ∧
          model.update = world.update ∧
            model.ensemble = world.ensemble ∧
              framework.configurationSpaceAccessible model.update ∧
                (framework.toEquilibriumSamplingContext
                  |>.EquilibriumSamplingSetupAt model)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.equilibriumSamplingModel ∧
        (framework.toEquilibriumSamplingContext
          |>.claimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    model = framework.equilibriumSamplingModel ∧
      model.description = world.description ∧
        model.regime = world.regime ∧
          model.update = world.update ∧
            model.ensemble = world.ensemble ∧
              framework.configurationSpaceAccessible model.update ∧
                (framework.toEquilibriumSamplingContext
                  |>.claimHoldsAt model claim)

theorem paper_calculation_realizes_shared_equilibration
    (framework : ModifiedMonteCarloFramework T)
    (balance : framework.PairwiseBalanceResult)
    (calculation : framework.CanonicalEquilibrationCalculation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibrationCalculationAt
        framework.equilibriumSamplingModel := by
  intro _
  exact calculation balance

theorem paper_interpretation_realizes_shared_equilibrium_bridge
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibriumInterpretationBridgeAt
        framework.equilibriumSamplingModel := by
  intro _ convergence
  exact interpretation target convergence

theorem metropolis_inputs_make_shared_equilibrium_sampling_route_applicable
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibriumSamplingRouteApplicableAt
        framework.equilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have setup :
      shared.EquilibriumSamplingSetupAt
        framework.equilibriumSamplingModel :=
    ⟨valid, target.1, balance.1, balance.2.1⟩
  have selected :=
    framework.equilibrium_sampling_model_retains_paper_semantics
  have sharedCalculation :=
    framework.paper_calculation_realizes_shared_equilibration
      balance calculation
  have sharedBridge :=
    framework.paper_interpretation_realizes_shared_equilibrium_bridge
      target interpretation
  exact
    shared.setup_calculation_and_bridge_make_route_applicable
      selected setup sharedCalculation sharedBridge

/--
The paper-local target, balance/accessibility result, asymptotic calculation,
and interpretation directly realize the shared structural explanation without
using the established or nonvacuous shared endpoint.
-/
theorem metropolis_inputs_realize_structural_equilibrium_sampling_explanation
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.RouteStructuralEquilibriumSamplingExplanationAt
        framework.equilibriumSamplingModel :=
  framework.toEquilibriumSamplingContext
    |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
      (framework
        |>.metropolis_inputs_make_shared_equilibrium_sampling_route_applicable
          target balance valid calculation interpretation)

/-!
Metropolis's source relation preserves the full pp. 1088-1089 route: finite
periodic reduction, canonical target, symmetric local proposals, downhill and
Boltzmann-weighted uphill acceptance, retained rejected configurations,
reachability, pairwise population balance, asymptotic equilibration, and the
canonical-ensemble interpretation.
-/
def metropolisEquilibriumSamplingDerivationObtains
    (framework : ModifiedMonteCarloFramework T) :
    MetropolisEquilibriumSamplingDerivation -> Prop
  | .symmetricProposalAcceptanceAndPairwisePopulationFlow =>
      framework.FinitePeriodicSetup ∧
        framework.FinitePeriodicModelCalculation ∧
          framework.CanonicalTargetSetup ∧
            framework.CanonicalReductionCalculation ∧
              framework.MetropolisUpdateSetup ∧
                framework.AcceptanceRuleCalculation ∧
                  framework.PairwiseBalanceCalculation ∧
                    framework.AccessibilityCalculation ∧
                      framework.calculationValidAt
                        framework.finitePeriodicDescription
                          framework.finiteModelRegime ∧
                        framework.CanonicalEquilibrationCalculation ∧
                          framework.CanonicalEnsembleInterpretation

/-- The raw source contracts construct the complete shared sampling route. -/
theorem metropolis_source_inputs_make_shared_equilibrium_sampling_route_applicable
    (framework : ModifiedMonteCarloFramework T)
    (finiteSetup : framework.FinitePeriodicSetup)
    (finiteCalculation : framework.FinitePeriodicModelCalculation)
    (targetSetup : framework.CanonicalTargetSetup)
    (targetCalculation : framework.CanonicalReductionCalculation)
    (updateSetup : framework.MetropolisUpdateSetup)
    (acceptanceCalculation : framework.AcceptanceRuleCalculation)
    (balanceCalculation : framework.PairwiseBalanceCalculation)
    (accessibilityCalculation : framework.AccessibilityCalculation)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (equilibration : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibriumSamplingRouteApplicableAt
        framework.equilibriumSamplingModel := by
  have finite :=
    framework.finite_periodic_cell_represents_the_selected_one_phase_system
      finiteSetup finiteCalculation
  have target :=
    framework.velocity_independence_reduces_the_canonical_average_to_configuration_space
      finite targetSetup targetCalculation
  have update :=
    framework.symmetric_proposal_and_acceptance_rule_define_the_modified_update
      target updateSetup acceptanceCalculation
  have balance :=
    framework.acceptance_ratio_and_reachability_supply_balance_and_accessibility
      finite update balanceCalculation accessibilityCalculation
  exact
    framework.metropolis_inputs_make_shared_equilibrium_sampling_route_applicable
      target balance valid equilibration interpretation

/--
Metropolis's source-ordered finite-periodic, canonical-target, local-update,
pairwise-balance, accessibility, iteration, and interpretation inputs realize
the structural endpoint. The theorem reconstructs every packaged intermediate
result internally and asserts neither a mixing rate nor finite-run
convergence.

Primary-source anchor: pp. 1088-1089, especially the symmetric proposal,
Boltzmann acceptance rule, reachability argument, pairwise population flow,
and stated asymptotic approach to the canonical distribution.
-/
theorem metropolis_source_inputs_realize_structural_equilibrium_sampling_explanation
    (framework : ModifiedMonteCarloFramework T)
    (finiteSetup : framework.FinitePeriodicSetup)
    (finiteCalculation : framework.FinitePeriodicModelCalculation)
    (targetSetup : framework.CanonicalTargetSetup)
    (targetCalculation : framework.CanonicalReductionCalculation)
    (updateSetup : framework.MetropolisUpdateSetup)
    (acceptanceCalculation : framework.AcceptanceRuleCalculation)
    (balanceCalculation : framework.PairwiseBalanceCalculation)
    (accessibilityCalculation : framework.AccessibilityCalculation)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (equilibration : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.RouteStructuralEquilibriumSamplingExplanationAt
        framework.equilibriumSamplingModel := by
  exact
    framework.toEquilibriumSamplingContext
      |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
        (framework
          |>.metropolis_source_inputs_make_shared_equilibrium_sampling_route_applicable
            finiteSetup finiteCalculation targetSetup targetCalculation
              updateSetup acceptanceCalculation balanceCalculation
                accessibilityCalculation valid equilibration interpretation)

/-!
The original accept/reject and pairwise-population-flow route realizes the
Metropolis-specific structural explanation. It consumes neither the
established shared endpoint nor the source-neutral explanation.
-/
theorem
    symmetric_proposal_acceptance_and_population_flow_realize_source_structural_equilibrium_sampling_explanation
    (framework : ModifiedMonteCarloFramework T)
    (finiteSetup : framework.FinitePeriodicSetup)
    (finiteCalculation : framework.FinitePeriodicModelCalculation)
    (targetSetup : framework.CanonicalTargetSetup)
    (targetCalculation : framework.CanonicalReductionCalculation)
    (updateSetup : framework.MetropolisUpdateSetup)
    (acceptanceCalculation : framework.AcceptanceRuleCalculation)
    (balanceCalculation : framework.PairwiseBalanceCalculation)
    (accessibilityCalculation : framework.AccessibilityCalculation)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (equilibration : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.RouteSourceStructuralEquilibriumSamplingExplanationAt
        framework.equilibriumSamplingModel
          .symmetricProposalAcceptanceAndPairwisePopulationFlow
            framework.metropolisEquilibriumSamplingDerivationObtains := by
  exact
    framework.toEquilibriumSamplingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_equilibrium_sampling_explanation
        .symmetricProposalAcceptanceAndPairwisePopulationFlow
          framework.metropolisEquilibriumSamplingDerivationObtains
            ⟨finiteSetup, finiteCalculation, targetSetup, targetCalculation,
              updateSetup, acceptanceCalculation, balanceCalculation,
              accessibilityCalculation, valid, equilibration, interpretation⟩
            (framework
              |>.metropolis_source_inputs_make_shared_equilibrium_sampling_route_applicable
                finiteSetup finiteCalculation targetSetup targetCalculation
                  updateSetup acceptanceCalculation balanceCalculation
                    accessibilityCalculation valid equilibration interpretation)

theorem metropolis_route_realizes_shared_equilibrium_sampling
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.EstablishedEquilibriumSamplingAt
        framework.equilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  exact
    shared.applicable_route_establishes_equilibrium_sampling
      (framework
        |>.metropolis_inputs_make_shared_equilibrium_sampling_route_applicable
          target balance valid calculation interpretation)

/--
Original paper pp. 1088-1089: the canonical target, symmetric local update,
pairwise balance, finite-probability accessibility, asymptotic approach to the
canonical distribution, and its equilibrium interpretation exhibit one direct
shared equilibrium-sampling model. The paper explicitly leaves the convergence
rate open, so this theorem asserts no selected finite-run convergence.
-/
theorem metropolis_route_exhibits_nonvacuous_shared_equilibrium_sampling
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.equilibriumSamplingModel
      |>.NonvacuousEquilibriumSamplingAt :=
  framework.toEquilibriumSamplingContext
    |>.established_sampling_exhibits_nonvacuous_equilibrium_sampling
      (framework.metropolis_route_realizes_shared_equilibrium_sampling
        target balance valid calculation interpretation)

/-- The selected update solves its canonical-target problem asymptotically. -/
theorem metropolis_route_realizes_scoped_asymptotic_sampling_solution
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.equilibriumSamplingModel.toAsymptoticSamplingSolutionContext
      |>.SolvesAt
        framework.equilibriumSamplingModel.update
          framework.equilibriumSamplingModel ()
            (fun ensemble =>
              ensemble = framework.equilibriumSamplingModel.ensemble) :=
  framework.equilibriumSamplingModel
    |>.nonvacuous_equilibrium_sampling_realizes_scoped_mechanistic_success
      (framework
        |>.metropolis_route_exhibits_nonvacuous_shared_equilibrium_sampling
          target balance valid calculation interpretation)

/--
The paper's canonical target, validity, balance, and accessibility inputs
ground the selected model independently of the convergence calculation.
-/
theorem metropolis_model_inputs_establish_theory_model_grounding
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime) :
    framework.toEquilibriumSamplingContext
      |>.TheoryModelGroundingAt
        framework.toEquilibriumSamplingInterpretation
        framework
        ⟨framework.finitePeriodicDescription, framework.finiteModelRegime,
          framework.selectedUpdate, framework.canonicalEnsemble⟩
        framework.equilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have sharedSetup :
      shared.EquilibriumSamplingSetupAt
        framework.equilibriumSamplingModel :=
    ⟨valid, target.1, balance.1, balance.2.1⟩
  have theoryUse :
      framework.toEquilibriumSamplingInterpretation
        |>.theoryUsesEquilibriumSamplingModel
          framework framework.equilibriumSamplingModel :=
    ⟨rfl, rfl⟩
  have represents :
      framework.toEquilibriumSamplingInterpretation
        |>.equilibriumSamplingModelRepresentsWorld
          framework.equilibriumSamplingModel
          ⟨framework.finitePeriodicDescription, framework.finiteModelRegime,
            framework.selectedUpdate, framework.canonicalEnsemble⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, balance.2.1, sharedSetup⟩
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toEquilibriumSamplingInterpretation
  · exact
      ⟨framework.equilibrium_sampling_model_retains_paper_semantics,
        sharedSetup⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, balance.2.1, modelConclusion⟩

theorem metropolis_route_establishes_theory_model_grounded_equilibrium_sampling
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.TheoryModelGroundedEquilibriumSamplingAt
        framework.toEquilibriumSamplingInterpretation
        framework
        ⟨framework.finitePeriodicDescription, framework.finiteModelRegime,
          framework.selectedUpdate, framework.canonicalEnsemble⟩
        framework.equilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have established :=
    framework.metropolis_route_realizes_shared_equilibrium_sampling
      target balance valid calculation interpretation
  exact
    shared
      |>.established_sampling_and_grounding_establish_theory_model_grounded_equilibrium_sampling
        framework.toEquilibriumSamplingInterpretation
        established
        (framework
          |>.metropolis_model_inputs_establish_theory_model_grounding
            target balance valid)

/--
The complete Metropolis route transfers every shared equilibrium-sampling
claim to both the modified Monte Carlo theory and the represented accessible
sampling process.
-/
theorem metropolis_route_transfers_every_shared_equilibrium_sampling_claim
    (framework : ModifiedMonteCarloFramework T)
    (target : framework.CanonicalTargetResult)
    (balance : framework.PairwiseBalanceResult)
    (valid :
      framework.calculationValidAt
        framework.finitePeriodicDescription framework.finiteModelRegime)
    (calculation : framework.CanonicalEquilibrationCalculation)
    (interpretation : framework.CanonicalEnsembleInterpretation)
    (claim : EquilibriumSamplingClaim) :
    (framework.toEquilibriumSamplingContext.toTheoryModelContext
      framework.toEquilibriumSamplingInterpretation).theoryEntails
        (equilibriumSamplingTheoryAt
          framework framework.equilibriumSamplingModel)
        claim () ∧
      (framework.toEquilibriumSamplingContext.toTheoryModelContext
        framework.toEquilibriumSamplingInterpretation).trueIn
          (equilibriumSamplingWorldAt
            ⟨framework.finitePeriodicDescription, framework.finiteModelRegime,
              framework.selectedUpdate, framework.canonicalEnsemble⟩
            framework.equilibriumSamplingModel)
          claim () := by
  have grounded :=
    framework.metropolis_route_establishes_theory_model_grounded_equilibrium_sampling
      target balance valid calculation interpretation
  exact
    framework.toEquilibriumSamplingContext
      |>.grounded_sampling_transfers_every_shared_claim grounded claim

def RigidSphereSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.hardCoreEnergyChangeIsZeroOrInfinite
      framework.rigidSphereDescription framework.initialConfiguration
        framework.proposedConfiguration ∧
    (framework.overlappingRigidSphereProposal
        framework.rigidSphereDescription framework.proposedConfiguration ∨
      framework.nonoverlappingRigidSphereProposal
        framework.rigidSphereDescription framework.proposedConfiguration)

def RigidSphereSpecializationCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.MetropolisUpdateResult →
    framework.RigidSphereSetup →
      framework.overlappingProposalRejected
          framework.selectedUpdate framework.proposedConfiguration ∧
        framework.nonoverlappingProposalAccepted
          framework.selectedUpdate framework.proposedConfiguration

def RigidSphereUpdateResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.overlappingProposalRejected
      framework.selectedUpdate framework.proposedConfiguration ∧
    framework.nonoverlappingProposalAccepted
      framework.selectedUpdate framework.proposedConfiguration

theorem hard_core_energy_specializes_the_update_to_overlap_rejection
    (framework : ModifiedMonteCarloFramework T)
    (update : framework.MetropolisUpdateResult)
    (setup : framework.RigidSphereSetup)
    (calculation : framework.RigidSphereSpecializationCalculation) :
    framework.RigidSphereUpdateResult :=
  calculation update setup

def selectedRigidSphereVirialFormulaReadout
    (framework : ModifiedMonteCarloFramework T) :
    RigidSphereVirialFormulaReadout where
  particleCountValue := framework.selectedParticleCountValue
  particleMassValue := framework.selectedParticleMassValue
  meanSquaredSpeedValue := framework.selectedMeanSquaredSpeedValue
  contactDiameterValue := framework.selectedContactDiameterValue
  contactDensityValue :=
    framework.contactDensityValueAt framework.selectedContactDensity
  areaValue := framework.areaValueAt framework.selectedArea
  pressureValue := framework.pressureValueAt framework.selectedPressure
  kineticEnergyValue := framework.selectedKineticEnergyValue
  totalVirialValue := framework.selectedTotalVirialValue
  internalVirialValue := framework.selectedInternalVirialValue
  averageContactForceValue := framework.selectedAverageContactForceValue
  thermalEnergyValue :=
    framework.thermalEnergyValueAt framework.selectedTemperature

/-- The selected rigid-sphere pressure, area, contact density, kinetic
energy, and virial values retain Metropolis et al.'s equations (7)-(10). -/
def RigidSphereVirialSourceFormulaAt
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.selectedRigidSphereVirialFormulaReadout.SourceFormulaAt

def VirialPressureSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.virialTheoremApplied framework.rigidSphereDescription ∧
    framework.contactDensityEstimated
      framework.rigidSphereDescription framework.selectedContactDensity
        framework.selectedEstimate

def VirialPressureCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.RigidSphereUpdateResult →
    framework.VirialPressureSetup →
      framework.contactDensityDeterminesPressure
          framework.selectedContactDensity framework.selectedArea
            framework.selectedPressure ∧
        framework.pressureEquationCalculated
          framework.rigidSphereDescription framework.selectedPressure
            framework.selectedArea ∧
          framework.RigidSphereVirialSourceFormulaAt

def VirialPressureResult
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.contactDensityEstimated
      framework.rigidSphereDescription framework.selectedContactDensity
        framework.selectedEstimate ∧
    framework.contactDensityDeterminesPressure
      framework.selectedContactDensity framework.selectedArea
        framework.selectedPressure ∧
    framework.pressureEquationCalculated
      framework.rigidSphereDescription framework.selectedPressure
        framework.selectedArea ∧
      framework.RigidSphereVirialSourceFormulaAt

theorem contact_density_and_virial_bridge_determine_the_pressure_curve
    (framework : ModifiedMonteCarloFramework T)
    (rigid : framework.RigidSphereUpdateResult)
    (setup : framework.VirialPressureSetup)
    (calculation : framework.VirialPressureCalculation) :
    framework.VirialPressureResult := by
  have result := calculation rigid setup
  exact ⟨setup.2, result.1, result.2.1, result.2.2⟩

theorem virial_pressure_calculation_retains_source_formula
    (framework : ModifiedMonteCarloFramework T)
    (rigid : framework.RigidSphereUpdateResult)
    (setup : framework.VirialPressureSetup)
    (calculation : framework.VirialPressureCalculation) :
    framework.RigidSphereVirialSourceFormulaAt := by
  exact (calculation rigid setup).2.2

inductive EquationOfStateComputationalCheck where
  | transientDiscarded
  | statisticalError
  | freeVolumeComparison
  | virialComparison
  | finiteSizeSystematic
deriving DecidableEq, Repr

def selectedEquationOfStateComputationalCheck
    (check : EquationOfStateComputationalCheck) : Prop :=
  match check with
  | .transientDiscarded => True
  | .statisticalError => True
  | .freeVolumeComparison => True
  | .virialComparison => True
  | .finiteSizeSystematic => False

/--
The finite rigid-sphere computation has a selected validation scope. Its
finite-size systematic and exact thermodynamic-limit status remain separate
from the reported statistical error and model comparisons.
-/
def toEquationOfStateComputationalEvidenceContext
    (framework : ModifiedMonteCarloFramework T) :
    ComputationalEvidenceContext
      T.Description T.Update T.Estimate T.Description
        EquationOfStateComputationalCheck T.Regime where
  modelScopedAt := fun model regime =>
    model = framework.rigidSphereDescription /\
      regime = framework.finiteModelRegime /\
        framework.calculationValidAt model regime
  runRepresentsModelAt := fun run model regime =>
    run = framework.selectedUpdate /\
      model = framework.rigidSphereDescription /\
        regime = framework.finiteModelRegime /\
          framework.updateProducesCanonicalEnsemble
            framework.finitePeriodicDescription framework.finiteModelRegime
              run framework.canonicalEnsemble
  runExecutedAt := fun run model regime =>
    run = framework.selectedUpdate /\
      model = framework.rigidSphereDescription /\
        regime = framework.finiteModelRegime /\
          framework.initialTransientDiscarded run /\
            framework.finiteCyclesSampled run
  resultProducedAt := fun result run model regime =>
    result = framework.selectedEstimate /\
      run = framework.selectedUpdate /\
        model = framework.rigidSphereDescription /\
          regime = framework.finiteModelRegime /\
            framework.radialDistributionExtrapolated
              result framework.selectedContactDensity
  checkRelevantAt := fun _check run model result claim regime =>
    run = framework.selectedUpdate /\
      model = framework.rigidSphereDescription /\
        result = framework.selectedEstimate /\
          claim = model /\
            regime = framework.finiteModelRegime
  checkPassedAt := fun check run model result claim regime =>
    run = framework.selectedUpdate /\
      model = framework.rigidSphereDescription /\
        result = framework.selectedEstimate /\
          claim = model /\
            regime = framework.finiteModelRegime /\
              match check with
              | .transientDiscarded =>
                  framework.initialTransientDiscarded run
              | .statisticalError =>
                  framework.statisticalErrorAssessed
                    result framework.selectedError
              | .freeVolumeComparison =>
                  framework.equationOfStateComparedWith
                    result framework.freeVolumeModel
              | .virialComparison =>
                  framework.equationOfStateComparedWith
                    result framework.virialExpansionModel
              | .finiteSizeSystematic =>
                  framework.finiteSizeSystematicControlled model
  resultSupportsClaimAt := fun result claim run model regime =>
    result = framework.selectedEstimate /\
      run = framework.selectedUpdate /\
        claim = model /\
          model = framework.rigidSphereDescription /\
            regime = framework.finiteModelRegime /\
              framework.finiteNumericalEvidenceSupportsEquationOfState claim

def toEquationOfStateMathematicalCertificationContext
    (framework : ModifiedMonteCarloFramework T) :
    MathematicalCertificationContext
      T.Description T.Update T.Estimate T.Description
        EquationOfStateComputationalCheck T.Regime where
  evidence := framework.toEquationOfStateComputationalEvidenceContext
  claimMathematicallyProvenAt := fun claim _model _regime =>
    framework.exactThermodynamicLimitEquationOfState claim

def NumericalRunSetup
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.initialTransientDiscarded framework.selectedUpdate ∧
    framework.finiteCyclesSampled framework.selectedUpdate

def NumericalRunCalculation
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.CanonicalSamplingResult →
    framework.VirialPressureResult →
      framework.NumericalRunSetup →
        framework.radialDistributionExtrapolated
            framework.selectedEstimate framework.selectedContactDensity ∧
          framework.statisticalErrorAssessed
              framework.selectedEstimate framework.selectedError ∧
            framework.equationOfStateComparedWith
                framework.selectedEstimate framework.freeVolumeModel ∧
              framework.equationOfStateComparedWith
                framework.selectedEstimate framework.virialExpansionModel ∧
              framework.finiteNumericalEvidenceSupportsEquationOfState
                framework.rigidSphereDescription

def FiniteEquationOfStateEvidence
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.radialDistributionExtrapolated
      framework.selectedEstimate framework.selectedContactDensity ∧
    framework.statisticalErrorAssessed
        framework.selectedEstimate framework.selectedError ∧
      framework.equationOfStateComparedWith
          framework.selectedEstimate framework.freeVolumeModel ∧
        framework.equationOfStateComparedWith
            framework.selectedEstimate framework.virialExpansionModel ∧
          framework.finiteNumericalEvidenceSupportsEquationOfState
            framework.rigidSphereDescription

theorem finite_cycles_supply_qualified_equation_of_state_evidence
    (framework : ModifiedMonteCarloFramework T)
    (sampling : framework.CanonicalSamplingResult)
    (virial : framework.VirialPressureResult)
    (setup : framework.NumericalRunSetup)
    (calculation : framework.NumericalRunCalculation) :
    framework.FiniteEquationOfStateEvidence :=
  calculation sampling virial setup

def ScopeAssessment
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  ¬framework.finiteConvergenceRateEstablished framework.selectedUpdate ∧
    ¬framework.updateRepresentsPhysicalMolecularDynamics
        framework.selectedUpdate ∧
    ¬framework.exactThermodynamicLimitEquationOfState
        framework.rigidSphereDescription ∧
    ¬framework.finiteSizeSystematicControlled
      framework.rigidSphereDescription

/-- A normalized target retains the printed observable average while leaving
physical molecular dynamics, finite convergence, and the thermodynamic limit
outside the source's demonstrated conclusions. -/
theorem canonical_gibbs_realization_preserves_metropolis_average_and_open_scope
    (framework : ModifiedMonteCarloFramework T)
    (finite : framework.FinitePeriodicModelResult)
    (setup : framework.CanonicalTargetSetup)
    (target : framework.CanonicalTargetResult)
    (scope : framework.ScopeAssessment) :
    (framework.toCanonicalGibbsContext
        |>.NonvacuousCanonicalGibbsNormalizationAt) /\
      framework.EquationTwoCanonicalAverageFormulaAt /\
        Not (framework.finiteConvergenceRateEstablished
            framework.selectedUpdate) /\
          Not (framework.updateRepresentsPhysicalMolecularDynamics
              framework.selectedUpdate) /\
            Not (framework.exactThermodynamicLimitEquationOfState
              framework.rigidSphereDescription) := by
  exact
    ⟨framework
        |>.finite_periodic_canonical_target_realizes_nonvacuous_gibbs_normalization
          finite setup target,
      target.2.2.2.2.2, scope.1, scope.2.1, scope.2.2.1⟩

def QualifiedConclusion
    (framework : ModifiedMonteCarloFramework T) : Prop :=
  framework.CanonicalSamplingResult ∧
    framework.FiniteEquationOfStateEvidence ∧
      framework.ScopeAssessment

theorem algorithmic_and_numerical_conclusions_retain_paper_scope
    (framework : ModifiedMonteCarloFramework T)
    (sampling : framework.CanonicalSamplingResult)
    (evidence : framework.FiniteEquationOfStateEvidence)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedConclusion :=
  ⟨sampling, evidence, scope⟩

theorem finite_cycles_realize_open_scoped_computational_evidence_without_thermodynamic_proof
    (framework : ModifiedMonteCarloFramework T)
    (sampling : framework.CanonicalSamplingResult)
    (virial : framework.VirialPressureResult)
    (setup : framework.NumericalRunSetup)
    (calculation : framework.NumericalRunCalculation)
    (validity : framework.calculationValidAt
      framework.rigidSphereDescription framework.finiteModelRegime)
    (scope : framework.ScopeAssessment) :
    (framework.toEquationOfStateComputationalEvidenceContext
      |>.OpenScopedComputationalEvidenceAt
        selectedEquationOfStateComputationalCheck framework.selectedUpdate
          framework.rigidSphereDescription framework.selectedEstimate
            framework.rigidSphereDescription framework.finiteModelRegime) /\
      Not (framework.toEquationOfStateMathematicalCertificationContext
        |>.MathematicallyCertifiedComputationalClaimAt
          selectedEquationOfStateComputationalCheck framework.selectedUpdate
            framework.rigidSphereDescription framework.selectedEstimate
              framework.rigidSphereDescription
                framework.finiteModelRegime) := by
  have evidence :=
    framework.finite_cycles_supply_qualified_equation_of_state_evidence
      sampling virial setup calculation
  have selectedChecks :
      framework.toEquationOfStateComputationalEvidenceContext
        |>.SelectedChecksPassAt
          selectedEquationOfStateComputationalCheck framework.selectedUpdate
            framework.rigidSphereDescription framework.selectedEstimate
              framework.rigidSphereDescription
                framework.finiteModelRegime := by
    constructor
    · constructor
      · exact ⟨.transientDiscarded, trivial⟩
      · intro _check _selected
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro check selected
      cases check with
      | transientDiscarded =>
          exact ⟨rfl, rfl, rfl, rfl, rfl, setup.1⟩
      | statisticalError =>
          exact ⟨rfl, rfl, rfl, rfl, rfl, evidence.2.1⟩
      | freeVolumeComparison =>
          exact ⟨rfl, rfl, rfl, rfl, rfl, evidence.2.2.1⟩
      | virialComparison =>
          exact ⟨rfl, rfl, rfl, rfl, rfl, evidence.2.2.2.1⟩
      | finiteSizeSystematic =>
          exact False.elim selected
  have scopedEvidence :
      framework.toEquationOfStateComputationalEvidenceContext
        |>.ScopedComputationalEvidenceAt
          selectedEquationOfStateComputationalCheck framework.selectedUpdate
            framework.rigidSphereDescription framework.selectedEstimate
              framework.rigidSphereDescription
                framework.finiteModelRegime :=
    ⟨⟨rfl, rfl, validity⟩,
      ⟨rfl, rfl, rfl, sampling.2.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, setup.1, setup.2⟩,
      ⟨rfl, rfl, rfl, rfl, evidence.1⟩,
      selectedChecks,
      ⟨rfl, rfl, rfl, rfl, rfl, evidence.2.2.2.2⟩⟩
  have openEvidence :
      framework.toEquationOfStateComputationalEvidenceContext
        |>.OpenScopedComputationalEvidenceAt
          selectedEquationOfStateComputationalCheck framework.selectedUpdate
            framework.rigidSphereDescription framework.selectedEstimate
              framework.rigidSphereDescription
                framework.finiteModelRegime := by
    refine ⟨scopedEvidence, .finiteSizeSystematic, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro passed
      exact scope.2.2.2 passed.2.2.2.2.2
  refine ⟨openEvidence, ?_⟩
  intro certified
  exact scope.2.2.1 certified.2

namespace Countermodels

structure ReducedCanonicalEquationTwoReadout where
  thermalEnergyValue : Real
  configurationEnergyValue : Real
  configurationMeasureValue : Real
  partitionValue : Real
  configurationProbabilityValue : Real
  observableValue : Real
  canonicalAverageValue : Real
  namedCanonicalTargetResidualValue : Real

def NamedCanonicalTargetAt
    (readout : ReducedCanonicalEquationTwoReadout) : Prop :=
  0 < readout.thermalEnergyValue /\
    readout.namedCanonicalTargetResidualValue = 0

def RetainsPrintedCanonicalEquationTwoAt
    (readout : ReducedCanonicalEquationTwoReadout) : Prop :=
  0 < readout.partitionValue /\
    readout.partitionValue =
        readout.configurationMeasureValue *
          Real.exp
            (-readout.configurationEnergyValue /
              readout.thermalEnergyValue) /\
      readout.configurationProbabilityValue =
          Real.exp
              (-readout.configurationEnergyValue /
                readout.thermalEnergyValue) /
            readout.partitionValue /\
        readout.configurationMeasureValue *
            readout.configurationProbabilityValue = 1 /\
          readout.canonicalAverageValue =
            readout.configurationMeasureValue * readout.observableValue *
                Real.exp
                  (-readout.configurationEnergyValue /
                    readout.thermalEnergyValue) /
              readout.partitionValue

noncomputable def namedCanonicalTargetWithoutPrintedEquationTwo :
    ReducedCanonicalEquationTwoReadout where
  thermalEnergyValue := 1
  configurationEnergyValue := 0
  configurationMeasureValue := 1
  partitionValue := 2
  configurationProbabilityValue := 1
  observableValue := 3
  canonicalAverageValue := 3
  namedCanonicalTargetResidualValue := 0

theorem named_canonical_target_does_not_supply_printed_equation_two_normalization :
    NamedCanonicalTargetAt namedCanonicalTargetWithoutPrintedEquationTwo /\
      Not (RetainsPrintedCanonicalEquationTwoAt
        namedCanonicalTargetWithoutPrintedEquationTwo) := by
  norm_num [NamedCanonicalTargetAt, RetainsPrintedCanonicalEquationTwoAt,
    namedCanonicalTargetWithoutPrintedEquationTwo]

theorem positive_uphill_energy_does_not_supply_unit_acceptance_probability :
    ∃ (energyChange thermalEnergy acceptanceProbability : ℝ),
      0 < energyChange ∧
        0 < thermalEnergy ∧
          acceptanceProbability = 1 ∧
            acceptanceProbability ≠
              Real.exp (-energyChange / thermalEnergy) := by
  refine ⟨1, 1, 1, by norm_num, by norm_num, rfl, ?_⟩
  intro equality
  have exponentialBelowOne : Real.exp (-(1 : ℝ) / 1) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    norm_num
  rw [← equality] at exponentialBelowOne
  norm_num at exponentialBelowOne

structure ReducedNaiveCanonicalSamplingReadout where
  thermalEnergyValue : Real
  selectedEnergyValue : Real
  boltzmannWeightValue : Real
  configurationDrawCountValue : Nat
  usefulWeightFractionValue : Real
  minimumUsefulWeightFractionValue : Real

def canonicalTargetAndNaiveSetup
    (readout : ReducedNaiveCanonicalSamplingReadout) : Prop :=
  0 < readout.thermalEnergyValue /\
    0 < readout.configurationDrawCountValue /\
      readout.boltzmannWeightValue =
        Real.exp (-readout.selectedEnergyValue /
          readout.thermalEnergyValue) /\
        0 < readout.usefulWeightFractionValue /\
          readout.usefulWeightFractionValue <= 1

def naiveSamplingPractical
    (readout : ReducedNaiveCanonicalSamplingReadout) : Prop :=
  0 < readout.minimumUsefulWeightFractionValue /\
    readout.minimumUsefulWeightFractionValue <=
      readout.usefulWeightFractionValue

noncomputable def practicalNaiveCanonicalSampling :
    ReducedNaiveCanonicalSamplingReadout where
  thermalEnergyValue := 1
  selectedEnergyValue := 0
  boltzmannWeightValue := 1
  configurationDrawCountValue := 64
  usefulWeightFractionValue := 1
  minimumUsefulWeightFractionValue := 1 / 2

theorem canonical_target_and_naive_setup_do_not_supply_impracticality :
    canonicalTargetAndNaiveSetup practicalNaiveCanonicalSampling /\
      naiveSamplingPractical practicalNaiveCanonicalSampling := by
  norm_num [canonicalTargetAndNaiveSetup, naiveSamplingPractical,
    practicalNaiveCanonicalSampling]

structure ReducedTwoStateBalanceReadout where
  proposalForwardValue : Real
  proposalReverseValue : Real
  targetWeightLeftValue : Real
  targetWeightRightValue : Real
  transitionForwardValue : Real
  transitionReverseValue : Real

def symmetricProposal (readout : ReducedTwoStateBalanceReadout) : Prop :=
  0 < readout.proposalForwardValue /\
    readout.proposalForwardValue = readout.proposalReverseValue

def detailedBalance (readout : ReducedTwoStateBalanceReadout) : Prop :=
  0 < readout.targetWeightLeftValue /\
    0 < readout.targetWeightRightValue /\
      readout.targetWeightLeftValue * readout.transitionForwardValue =
        readout.targetWeightRightValue * readout.transitionReverseValue

def symmetricProposalWithoutBalance :
    ReducedTwoStateBalanceReadout where
  proposalForwardValue := 1
  proposalReverseValue := 1
  targetWeightLeftValue := 1
  targetWeightRightValue := 2
  transitionForwardValue := 1
  transitionReverseValue := 1

theorem symmetric_proposal_does_not_supply_detailed_balance :
    symmetricProposal symmetricProposalWithoutBalance /\
      Not (detailedBalance symmetricProposalWithoutBalance) := by
  norm_num [symmetricProposal, detailedBalance,
    symmetricProposalWithoutBalance]

/-- Source-shaped two-state population readout for the original
pp. 1088-1089 acceptance and directional-flow argument. -/
structure ReducedCanonicalPopulationFlowReadout where
  lowerEnergyPopulationValue : Real
  higherEnergyPopulationValue : Real
  uphillProposalProbabilityValue : Real
  downhillProposalProbabilityValue : Real
  uphillAcceptanceProbabilityValue : Real
  uphillTransitionProbabilityValue : Real
  downhillTransitionProbabilityValue : Real

def ReducedCanonicalPopulationFlowReadout.HasPositiveProbabilityDomain
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  0 < readout.lowerEnergyPopulationValue /\
    0 < readout.higherEnergyPopulationValue /\
      readout.lowerEnergyPopulationValue +
          readout.higherEnergyPopulationValue = 1 /\
        0 < readout.uphillProposalProbabilityValue /\
          readout.uphillProposalProbabilityValue <= 1 /\
            0 < readout.uphillAcceptanceProbabilityValue /\
              readout.uphillAcceptanceProbabilityValue < 1 /\
                0 < readout.uphillTransitionProbabilityValue /\
                  readout.uphillTransitionProbabilityValue <= 1 /\
                    0 < readout.downhillTransitionProbabilityValue /\
                      readout.downhillTransitionProbabilityValue <= 1

def ReducedCanonicalPopulationFlowReadout.HasSymmetricProposal
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  readout.uphillProposalProbabilityValue =
    readout.downhillProposalProbabilityValue

def ReducedCanonicalPopulationFlowReadout.HasBoltzmannPopulationRatio
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  readout.higherEnergyPopulationValue =
    readout.lowerEnergyPopulationValue *
      readout.uphillAcceptanceProbabilityValue

def ReducedCanonicalPopulationFlowReadout.RetainsDownhillTransition
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  readout.downhillTransitionProbabilityValue =
    readout.downhillProposalProbabilityValue

def ReducedCanonicalPopulationFlowReadout.RetainsUphillRejectedAttempts
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  readout.uphillTransitionProbabilityValue =
    readout.uphillProposalProbabilityValue *
      readout.uphillAcceptanceProbabilityValue

def ReducedCanonicalPopulationFlowReadout.BalancesPopulationFlux
    (readout : ReducedCanonicalPopulationFlowReadout) : Prop :=
  readout.lowerEnergyPopulationValue *
      readout.uphillTransitionProbabilityValue =
    readout.higherEnergyPopulationValue *
      readout.downhillTransitionProbabilityValue

noncomputable def rejectionDiscardingPopulationFlow :
    ReducedCanonicalPopulationFlowReadout where
  lowerEnergyPopulationValue := 2 / 3
  higherEnergyPopulationValue := 1 / 3
  uphillProposalProbabilityValue := 1
  downhillProposalProbabilityValue := 1
  uphillAcceptanceProbabilityValue := 1 / 2
  uphillTransitionProbabilityValue := 1
  downhillTransitionProbabilityValue := 1

/-- Counting only accepted moves renormalizes the uphill transition to one,
destroying the source population balance even with canonical state weights,
positive probabilities, symmetric proposals, and correct downhill moves. -/
theorem discarding_rejected_attempts_destroys_canonical_population_balance :
    (rejectionDiscardingPopulationFlow.HasPositiveProbabilityDomain /\
      rejectionDiscardingPopulationFlow.HasSymmetricProposal /\
        rejectionDiscardingPopulationFlow.HasBoltzmannPopulationRatio /\
          rejectionDiscardingPopulationFlow.RetainsDownhillTransition) /\
      Not rejectionDiscardingPopulationFlow.RetainsUphillRejectedAttempts /\
        Not rejectionDiscardingPopulationFlow.BalancesPopulationFlux := by
  norm_num [ReducedCanonicalPopulationFlowReadout.HasPositiveProbabilityDomain,
    ReducedCanonicalPopulationFlowReadout.HasSymmetricProposal,
    ReducedCanonicalPopulationFlowReadout.HasBoltzmannPopulationRatio,
    ReducedCanonicalPopulationFlowReadout.RetainsDownhillTransition,
    ReducedCanonicalPopulationFlowReadout.RetainsUphillRejectedAttempts,
    ReducedCanonicalPopulationFlowReadout.BalancesPopulationFlux,
    rejectionDiscardingPopulationFlow]
  rfl

noncomputable def noncanonicalEqualPopulationFlow :
    ReducedCanonicalPopulationFlowReadout where
  lowerEnergyPopulationValue := 1 / 2
  higherEnergyPopulationValue := 1 / 2
  uphillProposalProbabilityValue := 1
  downhillProposalProbabilityValue := 1
  uphillAcceptanceProbabilityValue := 1 / 2
  uphillTransitionProbabilityValue := 1 / 2
  downhillTransitionProbabilityValue := 1

/-- The exact Metropolis acceptance and symmetric proposal do not balance
directional populations when the candidate weights are not the canonical
Boltzmann ratio. -/
theorem correct_acceptance_without_canonical_population_does_not_balance_flux :
    (noncanonicalEqualPopulationFlow.HasPositiveProbabilityDomain /\
      noncanonicalEqualPopulationFlow.HasSymmetricProposal /\
        noncanonicalEqualPopulationFlow.RetainsUphillRejectedAttempts /\
          noncanonicalEqualPopulationFlow.RetainsDownhillTransition) /\
      Not noncanonicalEqualPopulationFlow.HasBoltzmannPopulationRatio /\
        Not noncanonicalEqualPopulationFlow.BalancesPopulationFlux := by
  norm_num [ReducedCanonicalPopulationFlowReadout.HasPositiveProbabilityDomain,
    ReducedCanonicalPopulationFlowReadout.HasSymmetricProposal,
    ReducedCanonicalPopulationFlowReadout.HasBoltzmannPopulationRatio,
    ReducedCanonicalPopulationFlowReadout.RetainsDownhillTransition,
    ReducedCanonicalPopulationFlowReadout.RetainsUphillRejectedAttempts,
    ReducedCanonicalPopulationFlowReadout.BalancesPopulationFlux,
    noncanonicalEqualPopulationFlow]

structure ReducedBalancedReachabilityReadout where
  targetWeightLeftValue : Real
  targetWeightRightValue : Real
  transitionForwardValue : Real
  transitionReverseValue : Real
  crossComponentReachProbabilityValue : Real

def pairwiseBalanced
    (readout : ReducedBalancedReachabilityReadout) : Prop :=
  0 < readout.targetWeightLeftValue /\
    0 < readout.targetWeightRightValue /\
      readout.targetWeightLeftValue * readout.transitionForwardValue =
        readout.targetWeightRightValue * readout.transitionReverseValue

def configurationAccessible
    (readout : ReducedBalancedReachabilityReadout) : Prop :=
  0 < readout.crossComponentReachProbabilityValue

def balancedDisconnectedUpdate : ReducedBalancedReachabilityReadout where
  targetWeightLeftValue := 1
  targetWeightRightValue := 1
  transitionForwardValue := 0
  transitionReverseValue := 0
  crossComponentReachProbabilityValue := 0

theorem pairwise_balance_does_not_supply_configuration_accessibility :
    pairwiseBalanced balancedDisconnectedUpdate /\
      Not (configurationAccessible balancedDisconnectedUpdate) := by
  norm_num [pairwiseBalanced, configurationAccessible,
    balancedDisconnectedUpdate]

/-- A two-state update that remains in its current component with certainty
and never crosses between components. -/
def disconnectedTwoStateTransitionProbabilityAt
    (source target : Bool) : Real :=
  if source = target then 1 else 0

def disconnectedTwoStateGlobalDetailedBalanceAt : Prop :=
  ∀ source target : Bool,
    (1 / 2 : Real) *
        disconnectedTwoStateTransitionProbabilityAt source target =
      (1 / 2 : Real) *
        disconnectedTwoStateTransitionProbabilityAt target source

def disconnectedTwoStateFinitePositiveReachabilityAt
    (source target : Bool) : Prop :=
  Relation.ReflTransGen
    (fun first second : Bool =>
      0 < disconnectedTwoStateTransitionProbabilityAt first second)
    source target

theorem disconnected_two_state_positive_step_preserves_component
    {source target : Bool}
    (positive : 0 <
      disconnectedTwoStateTransitionProbabilityAt source target) :
    source = target := by
  by_contra distinct
  simp [disconnectedTwoStateTransitionProbabilityAt, distinct] at positive

theorem disconnected_two_state_finite_positive_path_preserves_component
    {source target : Bool}
    (path : disconnectedTwoStateFinitePositiveReachabilityAt
      source target) :
    source = target := by
  induction path with
  | refl => rfl
  | tail priorPath step inductionHypothesis =>
      exact inductionHypothesis.trans
        (disconnected_two_state_positive_step_preserves_component step)

/-- Detailed balance can hold for every pair while no finite sequence of
positive-probability updates connects the two admissible components. -/
theorem global_detailed_balance_does_not_connect_disconnected_markov_components :
    disconnectedTwoStateGlobalDetailedBalanceAt ∧
      ¬disconnectedTwoStateFinitePositiveReachabilityAt false true := by
  constructor
  · intro source target
    cases source <;> cases target <;>
      norm_num [disconnectedTwoStateTransitionProbabilityAt]
  · intro path
    have impossible :=
      disconnected_two_state_finite_positive_path_preserves_component path
    cases impossible

structure ReducedAccessibilityProtocolReadout where
  maximumDisplacementValue : Real
  selectedDisplacementValue : Real
  periodicWrapResidualValue : Real
  localMoveProbabilityValue : Real
  particleCountValue : Nat
  attemptedParticleCountValue : Nat

def localProposalSpecified
    (readout : ReducedAccessibilityProtocolReadout) : Prop :=
  0 <= readout.maximumDisplacementValue /\
    abs readout.selectedDisplacementValue <=
      readout.maximumDisplacementValue

def positiveProposalWindow
    (readout : ReducedAccessibilityProtocolReadout) : Prop :=
  0 < readout.maximumDisplacementValue

def periodicWrapImplemented
    (readout : ReducedAccessibilityProtocolReadout) : Prop :=
  readout.periodicWrapResidualValue = 0

def finiteLocalMoveProbability
    (readout : ReducedAccessibilityProtocolReadout) : Prop :=
  0 < readout.localMoveProbabilityValue

def successiveParticleAttempts
    (readout : ReducedAccessibilityProtocolReadout) : Prop :=
  0 < readout.particleCountValue /\
    readout.attemptedParticleCountValue = readout.particleCountValue

def bareLocalProposal : ReducedAccessibilityProtocolReadout where
  maximumDisplacementValue := 0
  selectedDisplacementValue := 0
  periodicWrapResidualValue := 1
  localMoveProbabilityValue := 0
  particleCountValue := 2
  attemptedParticleCountValue := 0

theorem local_proposal_alone_does_not_supply_metropolis_accessibility_inputs :
    localProposalSpecified bareLocalProposal /\
      Not (positiveProposalWindow bareLocalProposal) /\
        Not (periodicWrapImplemented bareLocalProposal) /\
          Not (finiteLocalMoveProbability bareLocalProposal) /\
            Not (successiveParticleAttempts bareLocalProposal) := by
  norm_num [localProposalSpecified, positiveProposalWindow,
    periodicWrapImplemented, finiteLocalMoveProbability,
      successiveParticleAttempts, bareLocalProposal]

/-- The bias is computed from the actual finite accept/reject chain.
The count 64 selects a diagnostic duration, not a reconstruction of the disk data. -/
structure ReducedFiniteConvergenceReadout where
  proposalProbability : Real
  attemptedCycleCountValue : Nat
  finiteRunToleranceValue : Real

def asymptoticallyUnbiased (readout : ReducedFiniteConvergenceReadout) : Prop :=
  0 < readout.attemptedCycleCountValue ∧
    (FiniteMetropolisRun.kernel readout.proposalProbability).NonvacuousFiniteStationaryUpdateAt
      FiniteMetropolisRun.target ∧
    (FiniteMetropolisRun.kernel readout.proposalProbability).DetailedBalanceAt FiniteMetropolisRun.target ∧
    (∀ before after, 0 < (FiniteMetropolisRun.kernel readout.proposalProbability).transition before after) ∧
    (∀ steps, FiniteTransitionKernel.NormalizedWeightsAt
      (FiniteMetropolisRun.law readout.proposalProbability steps)) ∧
    ∀ state, Filter.Tendsto (fun steps => FiniteMetropolisRun.law readout.proposalProbability steps state)
      Filter.atTop (nhds (FiniteMetropolisRun.target state))

def selectedFiniteRunConverged (readout : ReducedFiniteConvergenceReadout) : Prop :=
  0 < readout.finiteRunToleranceValue ∧
    |FiniteMetropolisRun.law readout.proposalProbability readout.attemptedCycleCountValue true -
      FiniteMetropolisRun.target true| ≤ readout.finiteRunToleranceValue

noncomputable def asymptoticSamplingWithoutFiniteRate : ReducedFiniteConvergenceReadout where
  proposalProbability := FiniteMetropolisRun.slowProposal 64
  attemptedCycleCountValue := 64
  finiteRunToleranceValue := 1 / 100

theorem asymptotic_convergence_does_not_determine_a_finite_rate :
    asymptoticallyUnbiased asymptoticSamplingWithoutFiniteRate ∧
      ¬selectedFiniteRunConverged asymptoticSamplingWithoutFiniteRate := by
  have domain := (FiniteMetropolisRun.slow_proposal_has_a_positive_physical_domain 64).2.2
  refine ⟨⟨by norm_num [asymptoticSamplingWithoutFiniteRate],
    FiniteMetropolisRun.actual_sampling_kernel_is_nonvacuous _ domain,
    FiniteMetropolisRun.the_sampling_kernel_obeys_actual_detailed_balance _,
    FiniteMetropolisRun.a_small_positive_proposal_has_positive_transitions _ domain,
    FiniteMetropolisRun.actual_run_law_is_normalized _ domain,
    FiniteMetropolisRun.the_actual_sampling_distribution_converges _ domain⟩, ?_⟩
  intro claimed
  have bound := FiniteMetropolisRun.no_fixed_run_length_uniformly_removes_the_actual_bias 64
  have alleged := claimed.2
  change |FiniteMetropolisRun.law (FiniteMetropolisRun.slowProposal 64) 64 true -
    FiniteMetropolisRun.target true| ≤ 1 / 100 at alleged
  linarith

/-- Both update rules sample the same energy model; their dynamics is not assigned. -/
structure ReducedSamplingDynamicsReadout where
  firstProposalProbability : Real
  secondProposalProbability : Real

def samplesSameCanonicalEnsemble (readout : ReducedSamplingDynamicsReadout) : Prop :=
  FiniteMetropolisRun.EquilibratingCanonicalSampler readout.firstProposalProbability ∧
    FiniteMetropolisRun.EquilibratingCanonicalSampler readout.secondProposalProbability

def sameAdjacentStepCorrelation (readout : ReducedSamplingDynamicsReadout) : Prop :=
  (FiniteMetropolisRun.kernel readout.firstProposalProbability).laggedProductMean
      FiniteMetropolisRun.target FiniteMetropolisRun.centeredOccupation FiniteMetropolisRun.centeredOccupation =
    (FiniteMetropolisRun.kernel readout.secondProposalProbability).laggedProductMean
      FiniteMetropolisRun.target FiniteMetropolisRun.centeredOccupation FiniteMetropolisRun.centeredOccupation

noncomputable def canonicalSamplersWithDifferentDynamics : ReducedSamplingDynamicsReadout where
  firstProposalProbability := 3 / 8
  secondProposalProbability := 3 / 4

theorem canonical_sampling_does_not_determine_adjacent_step_correlations :
    samplesSameCanonicalEnsemble canonicalSamplersWithDifferentDynamics ∧
      ¬sameAdjacentStepCorrelation canonicalSamplersWithDifferentDynamics := by
  have models := FiniteMetropolisRun.two_canonical_samplers_have_different_actual_adjacent_correlations
  refine ⟨models.1, ?_⟩
  intro same
  change (FiniteMetropolisRun.kernel (3 / 8)).laggedProductMean
      FiniteMetropolisRun.target FiniteMetropolisRun.centeredOccupation FiniteMetropolisRun.centeredOccupation =
    (FiniteMetropolisRun.kernel (3 / 4)).laggedProductMean
      FiniteMetropolisRun.target FiniteMetropolisRun.centeredOccupation FiniteMetropolisRun.centeredOccupation at same
  rw [models.2.1, models.2.2] at same
  norm_num at same

structure ReducedFiniteEquationOfStateReadout where
  particleCountValue : Nat
  retainedCycleCountValue : Nat
  pressureEstimateValue : Real
  relativeStatisticalErrorValue : Real
  finiteSizeShiftValue : Real

def finiteEquationOfStateEvidence
    (readout : ReducedFiniteEquationOfStateReadout) : Prop :=
  0 < readout.particleCountValue /\
    0 < readout.retainedCycleCountValue /\
      0 < readout.pressureEstimateValue /\
        0 <= readout.relativeStatisticalErrorValue /\
          readout.relativeStatisticalErrorValue <= (3 / 100 : Real)

def exactThermodynamicLimit
    (readout : ReducedFiniteEquationOfStateReadout) : Prop :=
  readout.finiteSizeShiftValue = 0

def statisticalErrorAssessed
    (readout : ReducedFiniteEquationOfStateReadout) : Prop :=
  0 < readout.retainedCycleCountValue /\
    0 <= readout.relativeStatisticalErrorValue /\
      readout.relativeStatisticalErrorValue <= (3 / 100 : Real)

def finiteSizeSystematicsControlled
    (readout : ReducedFiniteEquationOfStateReadout) : Prop :=
  abs readout.finiteSizeShiftValue <= readout.relativeStatisticalErrorValue

noncomputable def finitePressureEvidenceWithSizeShift :
    ReducedFiniteEquationOfStateReadout where
  particleCountValue := 224
  retainedCycleCountValue := 64
  pressureEstimateValue := 1
  relativeStatisticalErrorValue := 3 / 100
  finiteSizeShiftValue := 1 / 10

theorem finite_equation_of_state_evidence_does_not_establish_thermodynamic_limit :
    finiteEquationOfStateEvidence finitePressureEvidenceWithSizeShift /\
      Not (exactThermodynamicLimit finitePressureEvidenceWithSizeShift) := by
  norm_num [finiteEquationOfStateEvidence, exactThermodynamicLimit,
    finitePressureEvidenceWithSizeShift]

theorem statistical_error_assessment_does_not_control_finite_size_systematics :
    statisticalErrorAssessed finitePressureEvidenceWithSizeShift /\
      Not (finiteSizeSystematicsControlled
        finitePressureEvidenceWithSizeShift) := by
  norm_num [statisticalErrorAssessed, finiteSizeSystematicsControlled,
    finitePressureEvidenceWithSizeShift]

structure ReducedPeriodicPhaseReadout where
  cellAreaValue : Real
  interfaceLengthValue : Real
  representedPhaseCountValue : Nat

def onePhasePeriodicRepresentation
    (readout : ReducedPeriodicPhaseReadout) : Prop :=
  0 < readout.cellAreaValue /\
    readout.interfaceLengthValue = 0 /\
      readout.representedPhaseCountValue = 1

def coversTwoPhaseSystem (readout : ReducedPeriodicPhaseReadout) : Prop :=
  0 < readout.interfaceLengthValue /\
    readout.representedPhaseCountValue = 2

def onePhasePeriodicCell : ReducedPeriodicPhaseReadout where
  cellAreaValue := 1
  interfaceLengthValue := 0
  representedPhaseCountValue := 1

theorem one_phase_periodic_representation_does_not_cover_two_phase_systems :
    onePhasePeriodicRepresentation onePhasePeriodicCell /\
      Not (coversTwoPhaseSystem onePhasePeriodicCell) := by
  norm_num [onePhasePeriodicRepresentation, coversTwoPhaseSystem,
    onePhasePeriodicCell]

structure ReducedPeriodicImageReadout where
  cellLengthValue : Real
  nearestImageContributionValue : Real
  otherImageContributionValue : Real
  falloffToleranceValue : Real

def periodicReplicaDefined (readout : ReducedPeriodicImageReadout) : Prop :=
  0 < readout.cellLengthValue /\
    readout.nearestImageContributionValue != 0

def potentialFallsOffRapidly
    (readout : ReducedPeriodicImageReadout) : Prop :=
  0 < readout.falloffToleranceValue /\
    abs readout.otherImageContributionValue <=
      readout.falloffToleranceValue *
        abs readout.nearestImageContributionValue

def minimumImageSufficient (readout : ReducedPeriodicImageReadout) : Prop :=
  abs readout.otherImageContributionValue <=
    readout.falloffToleranceValue

noncomputable def periodicReplicaWithoutFalloff :
    ReducedPeriodicImageReadout where
  cellLengthValue := 1
  nearestImageContributionValue := 1
  otherImageContributionValue := 1
  falloffToleranceValue := 1 / 10

theorem
    periodic_replica_construction_does_not_supply_minimum_image_reduction :
    periodicReplicaDefined periodicReplicaWithoutFalloff /\
      Not (potentialFallsOffRapidly periodicReplicaWithoutFalloff) /\
        Not (minimumImageSufficient periodicReplicaWithoutFalloff) := by
  norm_num [periodicReplicaDefined, potentialFallsOffRapidly,
    minimumImageSufficient, periodicReplicaWithoutFalloff]

end Countermodels

end ModifiedMonteCarloFramework

end PhysicsLogic.Papers.Metropolis1953
