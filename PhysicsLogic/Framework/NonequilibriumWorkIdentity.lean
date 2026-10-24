import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.FluctuationsAndArrow
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Framework.EquilibriumSampling
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Nonequilibrium Exponential-Work Identity

Jarzynski 1997 and Crooks 1999 independently establish the same narrow
process-level result. For a finite classical process prepared canonically
with equilibrium reference free energies at its endpoints, a paper-local
calculation gives

`average (exp (-beta * work)) = exp (-beta * freeEnergyDifference)`.

A separate finite-mean definition and the imported Jensen theorem then give
`freeEnergyDifference <= meanWork`.

The proof-free shared model retains the selected process, inverse
temperature, work assignment, actual realization measure, free-energy and mean-work
assignments, and all five proposition-valued setup relations used by the
route. Thus matching final numerical values cannot substitute for the
physical semantics that license the identity.

This module extracts only that repeated result. It does not define
Hamiltonian transport, Liouville evolution, system-reservoir reduction,
reverse paths, stochastic dynamics, entropy production, fluctuation
relations. Their physical validity remains paper-local. The common
probability-measure and integrability requirements, and the mathematical
convexity consequence, are retained here.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe uProcess uRealization uDerivation uTheory uWorld

section WorkEnsemble

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false

/-- The measurable realization space and its actual statistical measure.
Normalization and existence of moments are separate physical/mathematical premises. -/
structure ClassicalWorkEnsemble (Realization : Type uRealization) where
  measurableSpace : MeasurableSpace Realization
  measure : @Measure Realization measurableSpace

namespace ClassicalWorkEnsemble

variable {Realization : Type uRealization}

noncomputable section

def expectation (ensemble : ClassicalWorkEnsemble Realization)
    (observable : Realization -> Real) : Real :=
  letI := ensemble.measurableSpace
  ∫ realization, observable realization ∂ensemble.measure

def NormalizedAt (ensemble : ClassicalWorkEnsemble Realization) : Prop :=
  letI := ensemble.measurableSpace
  IsProbabilityMeasure ensemble.measure

def IntegrableAt (ensemble : ClassicalWorkEnsemble Realization)
    (observable : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  Integrable observable ensemble.measure

def ExponentialWorkDomainAt (ensemble : ClassicalWorkEnsemble Realization)
    (beta : Real) (work : Realization -> Real) : Prop :=
  ensemble.NormalizedAt ∧
    ensemble.IntegrableAt (fun realization => Real.exp (-beta * work realization))

def WorkMomentDomainAt (ensemble : ClassicalWorkEnsemble Realization)
    (beta : Real) (work : Realization -> Real) : Prop :=
  ensemble.NormalizedAt ∧ ensemble.IntegrableAt work ∧
    ensemble.IntegrableAt (fun realization => Real.exp (-beta * work realization))

theorem exponential_domain_and_finite_mean_give_work_moment_domain
    (ensemble : ClassicalWorkEnsemble Realization) (beta : Real) (work : Realization -> Real)
    (domain : ensemble.ExponentialWorkDomainAt beta work)
    (meanIntegrable : ensemble.IntegrableAt work) :
    ensemble.WorkMomentDomainAt beta work :=
  ⟨domain.1, meanIntegrable, domain.2⟩

theorem normalized_ensemble_has_a_realization
    (ensemble : ClassicalWorkEnsemble Realization) (normalized : ensemble.NormalizedAt) :
    Nonempty Realization := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  exact nonempty_of_isProbabilityMeasure ensemble.measure

theorem expectation_of_constant
    (ensemble : ClassicalWorkEnsemble Realization) (normalized : ensemble.NormalizedAt)
    (value : Real) : ensemble.expectation (fun _ => value) = value := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  simp [expectation]

theorem expectation_congr
    (ensemble : ClassicalWorkEnsemble Realization) (first second : Realization -> Real)
    (equal : ∀ realization, first realization = second realization) :
    ensemble.expectation first = ensemble.expectation second := by
  congr 1
  exact funext equal

theorem exponential_jensen_for_work
    (ensemble : ClassicalWorkEnsemble Realization) (beta : Real) (work : Realization -> Real)
    (domain : ensemble.WorkMomentDomainAt beta work) :
    Real.exp (-beta * ensemble.expectation work) ≤
      ensemble.expectation (fun realization => Real.exp (-beta * work realization)) := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := domain.1
  have workIntegrable : Integrable work ensemble.measure := domain.2.1
  have exponentialIntegrable :
      Integrable (fun realization => Real.exp (-beta * work realization)) ensemble.measure :=
    domain.2.2
  have jensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (workIntegrable.const_mul (-beta)) exponentialIntegrable
  change Real.exp (∫ realization, -beta * work realization ∂ensemble.measure) ≤ _ at jensen
  have scaled : (∫ realization, -beta * work realization ∂ensemble.measure) =
      -beta * ∫ realization, work realization ∂ensemble.measure :=
    integral_const_mul (-beta) work
  rw [scaled] at jensen
  exact jensen

theorem exponential_identity_implies_mean_work_bound
    (ensemble : ClassicalWorkEnsemble Realization) (beta freeEnergy meanWork : Real)
    (work : Realization -> Real) (positiveBeta : 0 < beta)
    (domain : ensemble.WorkMomentDomainAt beta work)
    (meanDefinition : meanWork = ensemble.expectation work)
    (identity : ensemble.expectation (fun realization => Real.exp (-beta * work realization)) =
      Real.exp (-beta * freeEnergy)) :
    freeEnergy ≤ meanWork := by
  have jensen := ensemble.exponential_jensen_for_work beta work domain
  rw [identity, ← meanDefinition] at jensen
  have exponents := Real.exp_le_exp.mp jensen
  nlinarith

def dirac (realization : Realization) : ClassicalWorkEnsemble Realization where
  measurableSpace := ⊤
  measure := @Measure.dirac Realization ⊤ realization

@[simp] theorem dirac_is_normalized (realization : Realization) :
    (dirac realization).NormalizedAt := by
  letI : MeasurableSpace Realization := ⊤
  change IsProbabilityMeasure (Measure.dirac realization)
  infer_instance

@[simp] theorem dirac_integrable (realization : Realization) (observable : Realization -> Real) :
    (dirac realization).IntegrableAt observable := by
  letI : MeasurableSpace Realization := ⊤
  change Integrable observable (Measure.dirac realization)
  exact integrable_dirac (by finiteness)

@[simp] theorem dirac_expectation (realization : Realization) (observable : Realization -> Real) :
    (dirac realization).expectation observable = observable realization := by
  letI : MeasurableSpace Realization := ⊤
  change (∫ x, observable x ∂Measure.dirac realization) = _
  exact integral_dirac _ _

@[simp] theorem dirac_work_moment_domain
    (realization : Realization) (beta : Real) (work : Realization -> Real) :
    (dirac realization).WorkMomentDomainAt beta work :=
  ⟨dirac_is_normalized _, dirac_integrable _ _, dirac_integrable _ _⟩

@[simp] theorem dirac_exponential_work_domain
    (realization : Realization) (beta : Real) (work : Realization -> Real) :
    (dirac realization).ExponentialWorkDomainAt beta work :=
  ⟨dirac_is_normalized _, dirac_integrable _ _⟩

/-- Use an actual discrete probability law without replacing its expectation by
an unconstrained averaging function. -/
def ofPMF (distribution : PMF Realization) : ClassicalWorkEnsemble Realization where
  measurableSpace := ⊤
  measure := @PMF.toMeasure Realization ⊤ distribution

@[simp] theorem of_pmf_is_normalized (distribution : PMF Realization) :
    (ofPMF distribution).NormalizedAt := by
  letI : MeasurableSpace Realization := ⊤
  change IsProbabilityMeasure distribution.toMeasure
  infer_instance

@[simp] theorem finite_pmf_integrable [Finite Realization]
    (distribution : PMF Realization) (observable : Realization -> Real) :
    (ofPMF distribution).IntegrableAt observable := by
  letI : MeasurableSpace Realization := ⊤
  change Integrable observable distribution.toMeasure
  exact Integrable.of_finite

@[simp] theorem finite_pmf_expectation [Fintype Realization]
    (distribution : PMF Realization) (observable : Realization -> Real) :
    (ofPMF distribution).expectation observable =
      ∑ realization, (distribution realization).toReal * observable realization := by
  letI : MeasurableSpace Realization := ⊤
  change (∫ realization, observable realization ∂distribution.toMeasure) = _
  simpa only [smul_eq_mul] using distribution.integral_eq_sum observable

theorem finite_pmf_work_moment_domain [Finite Realization]
    (distribution : PMF Realization) (beta : Real) (work : Realization -> Real) :
    (ofPMF distribution).WorkMomentDomainAt beta work :=
  ⟨of_pmf_is_normalized _, finite_pmf_integrable _ _, finite_pmf_integrable _ _⟩

theorem finite_pmf_exponential_work_domain [Finite Realization]
    (distribution : PMF Realization) (beta : Real) (work : Realization -> Real) :
    (ofPMF distribution).ExponentialWorkDomainAt beta work :=
  ⟨of_pmf_is_normalized _, finite_pmf_integrable _ _⟩

def weightedPair (first second : Realization) (firstWeight secondWeight : NNReal) :
    ClassicalWorkEnsemble Realization where
  measurableSpace := ⊤
  measure := (firstWeight : ENNReal) • @Measure.dirac Realization ⊤ first +
    (secondWeight : ENNReal) • @Measure.dirac Realization ⊤ second

theorem weighted_pair_is_normalized
    (first second : Realization) (firstWeight secondWeight : NNReal)
    (normalized : firstWeight + secondWeight = 1) :
    (weightedPair first second firstWeight secondWeight).NormalizedAt := by
  letI : MeasurableSpace Realization := ⊤
  apply IsProbabilityMeasure.mk
  change ((firstWeight : ENNReal) • Measure.dirac first +
    (secondWeight : ENNReal) • Measure.dirac second) univ = 1
  simpa [Measure.add_apply, Measure.smul_apply, ← ENNReal.coe_add] using
    congrArg (fun value : NNReal => (value : ENNReal)) normalized

@[simp] theorem weighted_pair_integrable
    (first second : Realization) (firstWeight secondWeight : NNReal)
    (observable : Realization -> Real) :
    (weightedPair first second firstWeight secondWeight).IntegrableAt observable := by
  letI : MeasurableSpace Realization := ⊤
  change Integrable observable
    ((firstWeight : ENNReal) • Measure.dirac first +
      (secondWeight : ENNReal) • Measure.dirac second)
  exact ((integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top)

@[simp] theorem weighted_pair_expectation
    (first second : Realization) (firstWeight secondWeight : NNReal)
    (observable : Realization -> Real) :
    (weightedPair first second firstWeight secondWeight).expectation observable =
      (firstWeight : Real) * observable first + (secondWeight : Real) * observable second := by
  letI : MeasurableSpace Realization := ⊤
  have firstIntegrable : Integrable observable ((firstWeight : ENNReal) • Measure.dirac first) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top
  have secondIntegrable : Integrable observable ((secondWeight : ENNReal) • Measure.dirac second) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.coe_ne_top
  change (∫ x, observable x ∂((firstWeight : ENNReal) • Measure.dirac first +
    (secondWeight : ENNReal) • Measure.dirac second)) = _
  rw [integral_add_measure firstIntegrable secondIntegrable]
  simp [integral_smul_measure]

theorem weighted_pair_work_moment_domain
    (first second : Realization) (firstWeight secondWeight : NNReal)
    (normalized : firstWeight + secondWeight = 1) (beta : Real) (work : Realization -> Real) :
    (weightedPair first second firstWeight secondWeight).WorkMomentDomainAt beta work :=
  ⟨weighted_pair_is_normalized _ _ _ _ normalized,
    weighted_pair_integrable _ _ _ _ _, weighted_pair_integrable _ _ _ _ _⟩

theorem weighted_pair_exponential_work_domain
    (first second : Realization) (firstWeight secondWeight : NNReal)
    (normalized : firstWeight + secondWeight = 1) (beta : Real) (work : Realization -> Real) :
    (weightedPair first second firstWeight secondWeight).ExponentialWorkDomainAt beta work :=
  ⟨weighted_pair_is_normalized _ _ _ _ normalized, weighted_pair_integrable _ _ _ _ _⟩

end
end ClassicalWorkEnsemble

end WorkEnsemble


/--
The proof-free exact-ensemble side of the shared work route. The structure
retains the selected process, thermal parameter, work assignment, ensemble
measure, and endpoint free-energy difference, but no identity proof.
-/
structure NonequilibriumEnsembleWorkDescription
    (Process : Type uProcess) (Realization : Type uRealization) where
  process : Process
  inverseTemperature : Real
  work : Realization -> Real
  ensemble : ClassicalWorkEnsemble Realization
  freeEnergyDifference : Real

namespace NonequilibriumEnsembleWorkDescription

def ensembleAverage {Process : Type uProcess} {Realization : Type uRealization}
    (description : NonequilibriumEnsembleWorkDescription Process Realization)
    (observable : Realization -> Real) : Real :=
  description.ensemble.expectation observable

end NonequilibriumEnsembleWorkDescription

/--
The proof-free average-work description reached after the convexity step.
-/
structure AverageWorkDescription (Process : Type uProcess) where
  process : Process
  inverseTemperature : Real
  freeEnergyDifference : Real
  meanWork : Real

/--
The selected process-level free-energy/mean-work inequality, kept distinct
from both the exact ensemble description and the average-work description.
-/
structure ScopedFreeEnergyMeanWorkBound (Process : Type uProcess) where
  process : Process
  inverseTemperature : Real
  freeEnergyDifference : Real
  meanWork : Real

/--
Proof-free data selected for one nonequilibrium-work calculation.

The model retains six selected data components and all five setup relation
families used by the shared route. It stores no proof of preparation,
applicability, the exponential identity, the mean-work definition, or the
convexity step.
-/
structure NonequilibriumWorkCalculationModel
    (Process : Type uProcess) (Realization : Type uRealization) where
  process : Process
  inverseTemperature : Real
  work : Process → Realization → Real
  ensemble : Process → ClassicalWorkEnsemble Realization
  freeEnergyDifference : Process → Real
  meanWork : Process → Real
  finiteClassicalSystem : Process → Prop
  admissibleNonequilibriumProcess : Process → Prop
  canonicalInitialPreparation : Process → Prop
  equilibriumReferenceFreeEnergies : Process → Prop
  workObservableDefined : Process → Prop

/--
Proof-free provenance source for one paper-local nonequilibrium-work
derivation. It stores the exact selected work model and a typed derivation
token, but no proof that the token obtains and no identity or bound output.
-/
structure NonequilibriumWorkDerivationSourceDescription
    (Process : Type uProcess) (Realization : Type uRealization)
    (Derivation : Type uDerivation) where
  model : NonequilibriumWorkCalculationModel Process Realization
  sourceDerivation : Derivation

/--
Source-sensitive structural-explanation constraint for one selected
nonequilibrium-work route. It keeps the proof-free exact-ensemble source
description, one typed paper derivation, and its proposition-valued
realization relation, but no identity or mean-work-bound output.
-/
structure NonequilibriumWorkExplanationSourceConstraint
    (Process : Type uProcess) (Realization : Type uRealization)
    (Derivation : Type uDerivation) where
  ensembleWork :
    NonequilibriumEnsembleWorkDescription Process Realization
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The containing theory is distinct from the selected calculation. -/
structure NonequilibriumWorkTheory
    (Theory : Type uTheory) (Process : Type uProcess)
    (Realization : Type uRealization) where
  theory : Theory
  model : NonequilibriumWorkCalculationModel Process Realization

/-- The represented physical process is distinct from model and theory. -/
structure NonequilibriumWorkWorld
    (World : Type uWorld) (Process : Type uProcess)
    (Realization : Type uRealization) where
  world : World
  model : NonequilibriumWorkCalculationModel Process Realization

/-- Exactly the claims established by the repeated work-identity route. -/
inductive NonequilibriumWorkClaim where
  | selectedNonequilibriumWorkSemantics
  | selectedSetup
  | identityCalculation
  | identityRouteApplicable
  | exponentialWorkIdentity
  | establishedIdentity
  | meanWorkDefinition
  | convexityBridge
  | boundRouteApplicable
  | meanWorkBound
  | establishedIdentityAndBound
deriving DecidableEq, Repr

/--
Paper-local meanings for theory use, physical representation, and transferred
claims. These relations do not supply the technical calculation.
-/
structure NonequilibriumWorkInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Process : Type uProcess) (Realization : Type uRealization) where
  theoryUsesNonequilibriumWorkModel :
    Theory →
      NonequilibriumWorkCalculationModel Process Realization →
      Prop
  nonequilibriumWorkModelRepresentsWorld :
    NonequilibriumWorkCalculationModel Process Realization →
      World → Prop
  theoryClaim :
    Theory →
      NonequilibriumWorkCalculationModel Process Realization →
        NonequilibriumWorkClaim → Prop
  physicalClaim :
    World →
      NonequilibriumWorkCalculationModel Process Realization →
        NonequilibriumWorkClaim → Prop

/-- Neutral context containing exactly the repeated identity-and-bound route. -/
structure NonequilibriumWorkIdentityContext
    (Process : Type uProcess) (Realization : Type uRealization) where
  selectedProcess : Process
  beta : Real
  work : Process → Realization → Real
  ensemble : Process → ClassicalWorkEnsemble Realization
  freeEnergyDifference : Process → Real
  meanWork : Process → Real

  finiteClassicalSystem : Process → Prop
  admissibleNonequilibriumProcess : Process → Prop
  canonicalInitialPreparation : Process → Prop
  equilibriumReferenceFreeEnergies : Process → Prop
  workObservableDefined : Process → Prop

namespace NonequilibriumWorkCalculationModel

variable
  {Process : Type uProcess}
  {Realization : Type uRealization}

def ensembleAverage (model : NonequilibriumWorkCalculationModel Process Realization)
    (process : Process) (observable : Realization -> Real) : Real :=
  (model.ensemble process).expectation observable

def NormalizedExponentialWorkEnsembleAt
    (model : NonequilibriumWorkCalculationModel Process Realization) : Prop :=
  (model.ensemble model.process).ExponentialWorkDomainAt model.inverseTemperature
    (model.work model.process)

def ExponentialWorkAverage
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Real :=
  model.ensembleAverage model.process fun realization =>
    Real.exp
      (-model.inverseTemperature *
        model.work model.process realization)

def SelectedSetup
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  0 < model.inverseTemperature ∧
    model.finiteClassicalSystem model.process ∧
      model.admissibleNonequilibriumProcess model.process ∧
        model.canonicalInitialPreparation model.process ∧
          model.equilibriumReferenceFreeEnergies model.process ∧
            model.workObservableDefined model.process ∧
              model.NormalizedExponentialWorkEnsembleAt

def ExponentialWorkIdentity
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.ExponentialWorkAverage =
    Real.exp
      (-model.inverseTemperature *
        model.freeEnergyDifference model.process)

/--
The paper-local Hamiltonian, reservoir, or forward-reverse calculation whose
exact output is the shared exponential-work identity.
-/
def IdentityCalculation
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.SelectedSetup → model.ExponentialWorkIdentity

def IdentityTechnicalRouteApplicable
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.SelectedSetup ∧ model.IdentityCalculation

def MeanWorkDefinition
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  (model.ensemble model.process).IntegrableAt (model.work model.process) ∧
    model.meanWork model.process =
      model.ensembleAverage model.process (model.work model.process)

def MeanWorkBound
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.freeEnergyDifference model.process ≤
    model.meanWork model.process

/-- The selected exact-ensemble work data, without an identity proof. -/
def selectedNonequilibriumEnsembleWorkDescription
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    NonequilibriumEnsembleWorkDescription Process Realization where
  process := model.process
  inverseTemperature := model.inverseTemperature
  work := model.work model.process
  ensemble := model.ensemble model.process
  freeEnergyDifference := model.freeEnergyDifference model.process

/-- The selected average-work data, without a bound proof. -/
def selectedAverageWorkDescription
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    AverageWorkDescription Process where
  process := model.process
  inverseTemperature := model.inverseTemperature
  freeEnergyDifference := model.freeEnergyDifference model.process
  meanWork := model.meanWork model.process

/-- The exact process and values compared by the selected mean-work bound. -/
def selectedScopedFreeEnergyMeanWorkBound
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    ScopedFreeEnergyMeanWorkBound Process where
  process := model.process
  inverseTemperature := model.inverseTemperature
  freeEnergyDifference := model.freeEnergyDifference model.process
  meanWork := model.meanWork model.process

/-- Exact selected work model and typed paper-local derivation. -/
def selectedNonequilibriumWorkDerivationSourceDescription
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    NonequilibriumWorkDerivationSourceDescription
      Process Realization Derivation where
  model := model
  sourceDerivation := sourceDerivation

/-- Source-sensitive structural constraint selected by this work model. -/
def selectedNonequilibriumWorkExplanationSourceConstraint
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    NonequilibriumWorkExplanationSourceConstraint
      Process Realization Derivation where
  ensembleWork := model.selectedNonequilibriumEnsembleWorkDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/--
The complete inhabited nonequilibrium-work route, stated directly at one
model rather than through implication-valued calculation contracts.

The proposition retains the positive-temperature finite-classical setup, the
exact exponential-work identity, the selected mean-work definition, and the
derived mean-work bound at the same process. It intentionally does not assert
how a paper obtained the identity or convexity step; Jarzynski's Hamiltonian
transport and Crooks's forward/reverse path calculation remain paper-local.
-/
def NonvacuousNonequilibriumWorkIdentityAndBoundAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  0 < model.inverseTemperature ∧
    model.finiteClassicalSystem model.process ∧
      model.admissibleNonequilibriumProcess model.process ∧
        model.canonicalInitialPreparation model.process ∧
          model.equilibriumReferenceFreeEnergies model.process ∧
            model.workObservableDefined model.process ∧
              model.NormalizedExponentialWorkEnsembleAt ∧
              model.ExponentialWorkIdentity ∧
                model.MeanWorkDefinition ∧
                  model.MeanWorkBound

/--
The imported convexity calculation. The exact identity is an input to this
bridge, not a hidden structure field or a consequence of the setup alone.
-/
def ConvexityBridge
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.SelectedSetup →
    model.MeanWorkDefinition →
      model.ExponentialWorkIdentity →
        model.MeanWorkBound

theorem actual_ensemble_derives_convexity_bridge
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    model.ConvexityBridge := by
  intro setup meanDefinition identity
  exact (model.ensemble model.process).exponential_identity_implies_mean_work_bound
    model.inverseTemperature (model.freeEnergyDifference model.process)
    (model.meanWork model.process) (model.work model.process) setup.1
    ((model.ensemble model.process).exponential_domain_and_finite_mean_give_work_moment_domain
      _ _ setup.2.2.2.2.2.2 meanDefinition.1) meanDefinition.2 identity

theorem selected_setup_has_actual_realizations
    (model : NonequilibriumWorkCalculationModel Process Realization)
    (setup : model.SelectedSetup) : Nonempty Realization :=
  (model.ensemble model.process).normalized_ensemble_has_a_realization setup.2.2.2.2.2.2.1

theorem nonvacuous_result_exposes_selected_setup
    (model : NonequilibriumWorkCalculationModel Process Realization)
    (result : model.NonvacuousNonequilibriumWorkIdentityAndBoundAt) :
    model.SelectedSetup := by
  rcases result with
    ⟨positiveBeta, finite, admissible, canonical, references, workDefined,
      ensembleDomain, _identity, _meanDefinition, _bound⟩
  exact ⟨positiveBeta, finite, admissible, canonical, references, workDefined, ensembleDomain⟩

theorem nonvacuous_result_has_actual_realizations
    (model : NonequilibriumWorkCalculationModel Process Realization)
    (result : model.NonvacuousNonequilibriumWorkIdentityAndBoundAt) :
    Nonempty Realization :=
  model.selected_setup_has_actual_realizations (model.nonvacuous_result_exposes_selected_setup result)

theorem empty_realization_space_cannot_satisfy_selected_setup
    [IsEmpty Realization] (model : NonequilibriumWorkCalculationModel Process Realization) :
    ¬model.SelectedSetup := by
  intro setup
  obtain ⟨realization⟩ := model.selected_setup_has_actual_realizations setup
  exact isEmptyElim realization

theorem empty_realization_space_cannot_exhibit_work_identity_and_bound
    [IsEmpty Realization] (model : NonequilibriumWorkCalculationModel Process Realization) :
    ¬model.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  intro result
  exact model.empty_realization_space_cannot_satisfy_selected_setup
    (model.nonvacuous_result_exposes_selected_setup result)

end NonequilibriumWorkCalculationModel

namespace NonequilibriumWorkIdentityContext

variable
  {Process : Type uProcess}
  {Realization : Type uRealization}
  (context :
    NonequilibriumWorkIdentityContext Process Realization)

def ensembleAverage (process : Process) (observable : Realization -> Real) : Real :=
  (context.ensemble process).expectation observable

def modelAt
    (process : Process) :
    NonequilibriumWorkCalculationModel Process Realization :=
  {
    process := process
    inverseTemperature := context.beta
    work := context.work
    ensemble := context.ensemble
    freeEnergyDifference := context.freeEnergyDifference
    meanWork := context.meanWork
    finiteClassicalSystem := context.finiteClassicalSystem
    admissibleNonequilibriumProcess :=
      context.admissibleNonequilibriumProcess
    canonicalInitialPreparation :=
      context.canonicalInitialPreparation
    equilibriumReferenceFreeEnergies :=
      context.equilibriumReferenceFreeEnergies
    workObservableDefined := context.workObservableDefined
  }

/-- The unique process model selected for one paper-local deduction. -/
def selectedModel :
    NonequilibriumWorkCalculationModel Process Realization :=
  context.modelAt context.selectedProcess

/--
The selected model is exactly the context-induced model at the process owned
by that context. This equality retains all six data components and all five
route-used proposition families.
-/
def SelectedNonequilibriumWorkSemanticsAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model = context.selectedModel

def ExponentialWorkAverageAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Real :=
  model.ExponentialWorkAverage

def SelectedSetupAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.SelectedSetup

/--
The exactly selected process model together with the positive-temperature,
finite-classical, canonically prepared work setup, before either calculation
output is used.
-/
def SelectedNonequilibriumWorkSetupAt
    (model : NonequilibriumWorkCalculationModel Process Realization) : Prop :=
  context.SelectedNonequilibriumWorkSemanticsAt model ∧
    context.SelectedSetupAt model

def ExponentialWorkIdentityAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.ExponentialWorkIdentity

def IdentityCalculationAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.IdentityCalculation

def IdentityRouteApplicableAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  context.SelectedNonequilibriumWorkSemanticsAt model ∧
    model.IdentityTechnicalRouteApplicable

def EstablishedExponentialWorkIdentityAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  context.SelectedNonequilibriumWorkSetupAt model ∧
    context.ExponentialWorkIdentityAt model

def MeanWorkDefinitionAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.MeanWorkDefinition

def MeanWorkBoundAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.MeanWorkBound

def ConvexityBridgeAt
    (_context :
      NonequilibriumWorkIdentityContext Process Realization)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  model.ConvexityBridge

def MeanWorkBoundRouteApplicableAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  context.IdentityRouteApplicableAt model ∧
    model.MeanWorkDefinition ∧
      model.ConvexityBridge

/--
Ordinary structural semantics for one selected nonequilibrium-work route.
Satisfaction retains the proof-free exact-ensemble description and complete
raw bound route; the explained phenomenon is the actual scoped
free-energy/mean-work bound at the same process. This is distinct from the
derivational-reduction relation below.
-/
def toStructuralExplanationContext
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    StructuralExplanationContext
      (NonequilibriumWorkCalculationModel Process Realization)
      (NonequilibriumEnsembleWorkDescription Process Realization)
      (ScopedFreeEnergyMeanWorkBound Process)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedNonequilibriumEnsembleWorkDescription ∧
        scope = () ∧
          context.MeanWorkBoundRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedScopedFreeEnergyMeanWorkBound ∧
        scope = () ∧
          candidate.NonvacuousNonequilibriumWorkIdentityAndBoundAt

/-- Ordinary structural explanation of one selected work-identity route. -/
def DirectStructuralNonequilibriumWorkExplanationAt
    (model : NonequilibriumWorkCalculationModel Process Realization) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedFreeEnergyMeanWorkBound ()

/--
Source-sensitive structural semantics for one selected nonequilibrium-work
route. The source constraint adds a typed paper-local derivation and raw
realization relation without storing an established endpoint, ordinary
explanation, or derivational-reduction result.
-/
def toSourceStructuralExplanationContext
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (NonequilibriumWorkCalculationModel Process Realization)
      (NonequilibriumWorkExplanationSourceConstraint
        Process Realization Derivation)
      (ScopedFreeEnergyMeanWorkBound Process)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedNonequilibriumWorkExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.MeanWorkBoundRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedScopedFreeEnergyMeanWorkBound ∧
        scope = () ∧
          candidate.NonvacuousNonequilibriumWorkIdentityAndBoundAt

/-- Source-sensitive structural explanation of one selected work route. -/
def DirectSourceStructuralNonequilibriumWorkExplanationAt
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedFreeEnergyMeanWorkBound ()

/-!
The reduction projection follows the source order shared by the two papers.
Realization fixes one inhabited, canonically prepared nonequilibrium process.
Source support retains the actual identity calculation, the exact identity,
the mean-work definition, and the convexity bridge. The target exhibits only
the selected average-work inequality. This is a derivational reduction of one
process-level consequence, not a reduction of the complete microscopic and
thermodynamic theories and not an arrow-of-time claim.
-/
def toDerivationalReductionContext
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    RealizationContext
      (NonequilibriumEnsembleWorkDescription Process Realization)
      (AverageWorkDescription Process)
      (ScopedFreeEnergyMeanWorkBound Process) where
  realizes := fun ensembleDescription averageDescription =>
    ensembleDescription =
        model.selectedNonequilibriumEnsembleWorkDescription ∧
      averageDescription = model.selectedAverageWorkDescription ∧
        context.SelectedNonequilibriumWorkSetupAt model
  microSupports := fun ensembleDescription behavior =>
    ensembleDescription =
        model.selectedNonequilibriumEnsembleWorkDescription ∧
      behavior = model.selectedScopedFreeEnergyMeanWorkBound ∧
        model.IdentityCalculation ∧
          model.MeanWorkDefinition ∧
            model.ConvexityBridge ∧
              model.ExponentialWorkIdentity
  macroExhibits := fun averageDescription behavior =>
    averageDescription = model.selectedAverageWorkDescription ∧
      behavior = model.selectedScopedFreeEnergyMeanWorkBound ∧
        model.MeanWorkBound

/--
One actual exact-ensemble/average-work pair, its derivation bridge, direct
source support, and the resulting average-work inequality.
-/
def DirectAverageWorkDerivationalReductionAt
    (model : NonequilibriumWorkCalculationModel Process Realization) : Prop :=
  (context.toDerivationalReductionContext model).DerivationBridge ∧
    (context.toDerivationalReductionContext model).realizes
        model.selectedNonequilibriumEnsembleWorkDescription
          model.selectedAverageWorkDescription ∧
      (context.toDerivationalReductionContext model).microSupports
          model.selectedNonequilibriumEnsembleWorkDescription
            model.selectedScopedFreeEnergyMeanWorkBound ∧
        (context.toDerivationalReductionContext model).macroExhibits
          model.selectedAverageWorkDescription
            model.selectedScopedFreeEnergyMeanWorkBound

/-!
The provenance-sensitive projection retains the same average-work target and
bound behavior but replaces the exact-ensemble source by the exact selected
model plus one typed paper derivation. Source support requires both that this
derivation obtains and that the ordinary identity, mean-definition, and
convexity route has actually produced the exponential identity. No established
or nonvacuous endpoint is stored.
-/
def toSourceSensitiveDerivationalReductionContext
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    RealizationContext
      (NonequilibriumWorkDerivationSourceDescription
        Process Realization Derivation)
      (AverageWorkDescription Process)
      (ScopedFreeEnergyMeanWorkBound Process) where
  realizes := fun source averageDescription =>
    source =
        model.selectedNonequilibriumWorkDerivationSourceDescription
          sourceDerivation ∧
      averageDescription = model.selectedAverageWorkDescription ∧
        context.SelectedNonequilibriumWorkSetupAt model
  microSupports := fun source behavior =>
    source =
        model.selectedNonequilibriumWorkDerivationSourceDescription
          sourceDerivation ∧
      behavior = model.selectedScopedFreeEnergyMeanWorkBound ∧
        derivationObtains sourceDerivation ∧
          model.IdentityCalculation ∧
            model.MeanWorkDefinition ∧
              model.ConvexityBridge ∧
                model.ExponentialWorkIdentity
  macroExhibits := fun averageDescription behavior =>
    averageDescription = model.selectedAverageWorkDescription ∧
      behavior = model.selectedScopedFreeEnergyMeanWorkBound ∧
        model.MeanWorkBound

/-- Source-sensitive reduction from one work derivation to the mean bound. -/
def DirectSourceAverageWorkDerivationalReductionAt
    (model : NonequilibriumWorkCalculationModel Process Realization)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  let sourceContext :=
    context.toSourceSensitiveDerivationalReductionContext
      model sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedNonequilibriumWorkDerivationSourceDescription
          sourceDerivation)
        model.selectedAverageWorkDescription ∧
      sourceContext.microSupports
          (model.selectedNonequilibriumWorkDerivationSourceDescription
            sourceDerivation)
          model.selectedScopedFreeEnergyMeanWorkBound ∧
        sourceContext.macroExhibits
          model.selectedAverageWorkDescription
            model.selectedScopedFreeEnergyMeanWorkBound

def EstablishedExponentialWorkIdentityAndBoundAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  context.SelectedNonequilibriumWorkSemanticsAt model ∧
    model.NonvacuousNonequilibriumWorkIdentityAndBoundAt

/-- Backward-compatible constructor name for the exact context-induced model. -/
def nonequilibriumWorkCalculationModelAt
    (process : Process) :
    NonequilibriumWorkCalculationModel Process Realization :=
  context.modelAt process

def nonequilibriumWorkTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    NonequilibriumWorkTheory Theory Process Realization :=
  ⟨theory, model⟩

def nonequilibriumWorkWorldAt
    {World : Type uWorld}
    (world : World)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    NonequilibriumWorkWorld World Process Realization :=
  ⟨world, model⟩

def NonequilibriumWorkClaimHoldsAt
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    NonequilibriumWorkClaim → Prop
  | .selectedNonequilibriumWorkSemantics =>
      context.SelectedNonequilibriumWorkSemanticsAt model
  | .selectedSetup =>
      context.SelectedSetupAt model
  | .identityCalculation =>
      context.IdentityCalculationAt model
  | .identityRouteApplicable =>
      context.IdentityRouteApplicableAt model
  | .exponentialWorkIdentity =>
      context.ExponentialWorkIdentityAt model
  | .establishedIdentity =>
      context.EstablishedExponentialWorkIdentityAt model
  | .meanWorkDefinition =>
      context.MeanWorkDefinitionAt model
  | .convexityBridge =>
      context.ConvexityBridgeAt model
  | .boundRouteApplicable =>
      context.MeanWorkBoundRouteApplicableAt model
  | .meanWorkBound =>
      context.MeanWorkBoundAt model
  | .establishedIdentityAndBound =>
      context.EstablishedExponentialWorkIdentityAndBoundAt model

/--
Theory use and physical representation identify the selected process model;
they do not presuppose either the exponential identity or its convexity
consequence.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization) :
    TheoryModelContext
      (NonequilibriumWorkWorld World Process Realization)
      (NonequilibriumWorkTheory Theory Process Realization)
      (NonequilibriumWorkCalculationModel Process Realization)
      NonequilibriumWorkClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedNonequilibriumWorkSetupAt model ∧
        interpretation.theoryUsesNonequilibriumWorkModel
          theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedNonequilibriumWorkSetupAt model ∧
        interpretation.nonequilibriumWorkModelRepresentsWorld
          model world.world
  modelEntails model claim _scope :=
    context.SelectedNonequilibriumWorkSemanticsAt model ∧
      context.NonequilibriumWorkClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesNonequilibriumWorkModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.nonequilibriumWorkModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization)
    (theory : Theory) (world : World)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (nonequilibriumWorkTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (nonequilibriumWorkWorldAt world model) ()

def TheoryModelGroundedExponentialWorkIdentityAndBoundAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization)
    (theory : Theory) (world : World)
    (model : NonequilibriumWorkCalculationModel Process Realization) :
    Prop :=
  context.EstablishedExponentialWorkIdentityAndBoundAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

def selectedNonequilibriumWorkContext :
    PhysicsLogic.Paradigm.FluctuationsAndArrow.NonequilibriumWorkContext
      Process where
  exactExponentialIdentity := fun process =>
    context.ExponentialWorkIdentityAt (context.modelAt process)
  averageWorkBound := fun process =>
    context.MeanWorkBoundAt (context.modelAt process)

theorem setup_and_identity_calculation_make_identity_route_applicable
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (selected :
      context.SelectedNonequilibriumWorkSemanticsAt model)
    (setup : context.SelectedSetupAt model)
    (calculation : context.IdentityCalculationAt model) :
    context.IdentityRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_identity_route_establishes_exponential_work_identity
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (applicable : context.IdentityRouteApplicableAt model) :
    context.EstablishedExponentialWorkIdentityAt model :=
  ⟨⟨applicable.1, applicable.2.1⟩,
    applicable.2.2 applicable.2.1⟩

theorem identity_route_mean_definition_and_convexity_make_bound_route_applicable
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (identityRoute : context.IdentityRouteApplicableAt model)
    (meanDefinition : context.MeanWorkDefinitionAt model)
    (convexity : context.ConvexityBridgeAt model) :
    context.MeanWorkBoundRouteApplicableAt model :=
  ⟨identityRoute, meanDefinition, convexity⟩

/--
The complete source-ordered route directly realizes the scoped reduction from
the exact ensemble identity to the average-work inequality. The proof does
not consume the output-led established result.
-/
theorem applicable_bound_route_realizes_average_work_derivational_reduction
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (applicable : context.MeanWorkBoundRouteApplicableAt model) :
    context.DirectAverageWorkDerivationalReductionAt model := by
  rcases applicable with
    ⟨⟨selected, setup, identityCalculation⟩,
      meanDefinition, convexity⟩
  have identity := identityCalculation setup
  have bound := convexity setup meanDefinition identity
  refine
    ⟨?_, ⟨rfl, rfl, selected, setup⟩,
      ⟨rfl, rfl, identityCalculation, meanDefinition, convexity, identity⟩,
      ⟨rfl, rfl, bound⟩⟩
  intro ensembleDescription averageDescription behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, _candidateSelected, candidateSetup⟩
  rcases supports with
    ⟨_selectedEnsemble, rfl, _candidateIdentityCalculation,
      candidateMeanDefinition, candidateConvexity, candidateIdentity⟩
  exact
    ⟨rfl, rfl,
      candidateConvexity candidateSetup candidateMeanDefinition
        candidateIdentity⟩

/--
The complete raw bound route directly exhibits the actual positive-temperature
setup, exact work identity, selected mean definition, and mean-work bound.
-/
theorem
    applicable_bound_route_exhibits_nonvacuous_nonequilibrium_work_identity_and_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (applicable : context.MeanWorkBoundRouteApplicableAt model) :
    model.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  rcases applicable with
    ⟨⟨_selected, setup, identityCalculation⟩,
      meanDefinition, convexity⟩
  have identity := identityCalculation setup
  have bound := convexity setup meanDefinition identity
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1, setup.2.2.2.2.2.2,
      identity, meanDefinition, bound⟩

/--
The complete raw bound route structurally explains the selected mean-work
bound without consuming an established endpoint or derivational-reduction
result.
-/
theorem
    applicable_bound_route_realizes_structural_nonequilibrium_work_explanation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (applicable : context.MeanWorkBoundRouteApplicableAt model) :
    context.DirectStructuralNonequilibriumWorkExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedNonequilibriumEnsembleWorkDescription
      model.selectedScopedFreeEnergyMeanWorkBound ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_bound_route_exhibits_nonvacuous_nonequilibrium_work_identity_and_bound
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw bound route structurally
explain the selected mean-work bound without consuming an established
endpoint, ordinary explanation, or derivational-reduction result.
-/
theorem
    source_derivation_and_applicable_bound_route_realize_source_structural_nonequilibrium_work_explanation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.MeanWorkBoundRouteApplicableAt model) :
    context.DirectSourceStructuralNonequilibriumWorkExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedNonequilibriumWorkExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedScopedFreeEnergyMeanWorkBound ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, _sourceRealized,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_bound_route_exhibits_nonvacuous_nonequilibrium_work_identity_and_bound
            candidateRoute⟩

/-- A source-sensitive work explanation exposes its paper derivation. -/
theorem
    source_structural_nonequilibrium_work_explanation_exposes_derivation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralNonequilibriumWorkExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary work explanation. -/
theorem
    source_structural_nonequilibrium_work_explanation_entails_ordinary_explanation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralNonequilibriumWorkExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralNonequilibriumWorkExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_bound_route_realizes_structural_nonequilibrium_work_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the direct nonvacuous work result. -/
theorem
    structural_nonequilibrium_work_explanation_entails_nonvacuous_result
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (explanation :
      context.DirectStructuralNonequilibriumWorkExplanationAt model) :
    model.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedScopedFreeEnergyMeanWorkBound () explanation
  exact obtains.2.2.2

/--
A realized paper derivation and raw applicable bound route establish the
source-sensitive reduction without consuming the ordinary reduction or an
established or nonvacuous work result.
-/
theorem
    source_derivation_and_applicable_bound_route_realize_source_average_work_derivational_reduction
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.MeanWorkBoundRouteApplicableAt model) :
    context.DirectSourceAverageWorkDerivationalReductionAt
      model sourceDerivation derivationObtains := by
  rcases applicable with
    ⟨⟨selected, setup, identityCalculation⟩,
      meanDefinition, convexity⟩
  have identity := identityCalculation setup
  have bound := convexity setup meanDefinition identity
  refine
    ⟨?_, ⟨rfl, rfl, selected, setup⟩,
      ⟨rfl, rfl, sourceRealized, identityCalculation, meanDefinition,
        convexity, identity⟩,
      ⟨rfl, rfl, bound⟩⟩
  intro source averageDescription behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, _candidateSelected, candidateSetup⟩
  rcases supports with
    ⟨_selectedSource, rfl, _sourceRealized,
      _candidateIdentityCalculation, candidateMeanDefinition,
      candidateConvexity, candidateIdentity⟩
  exact
    ⟨rfl, rfl,
      candidateConvexity candidateSetup candidateMeanDefinition
        candidateIdentity⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem source_average_work_derivational_reduction_exposes_source_derivation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      context.DirectSourceAverageWorkDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary average-work
derivational reduction.
-/
theorem
    source_average_work_derivational_reduction_entails_ordinary_reduction
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      context.DirectSourceAverageWorkDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    context.DirectAverageWorkDerivationalReductionAt model := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, selected, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      identityCalculation, meanDefinition, convexity, identity⟩
  refine
    ⟨?_, ⟨rfl, rfl, selected, setup⟩,
      ⟨rfl, rfl, identityCalculation, meanDefinition, convexity, identity⟩,
      sourceExhibits⟩
  intro ensembleDescription averageDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSelected, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateIdentityCalculation,
      candidateMeanDefinition, candidateConvexity, candidateIdentity⟩
  exact
    sourceBridge
      (model.selectedNonequilibriumWorkDerivationSourceDescription
        sourceDerivation)
      averageDescription behavior
      ⟨rfl, targetEq, candidateSelected, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateIdentityCalculation,
        candidateMeanDefinition, candidateConvexity, candidateIdentity⟩

/-- A source-sensitive reduction exposes the selected mean-work bound. -/
theorem source_average_work_derivational_reduction_exposes_mean_work_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (reduction :
      context.DirectSourceAverageWorkDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    context.MeanWorkBoundAt model :=
  reduction.2.2.2.2.2

/-- A direct reduction exposes the selected average-work bound. -/
theorem average_work_derivational_reduction_exposes_mean_work_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (reduction : context.DirectAverageWorkDerivationalReductionAt model) :
    context.MeanWorkBoundAt model :=
  reduction.2.2.2.2.2

theorem applicable_bound_route_establishes_identity_and_mean_work_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (applicable :
      context.MeanWorkBoundRouteApplicableAt model) :
    context.EstablishedExponentialWorkIdentityAndBoundAt model := by
  rcases applicable with
    ⟨⟨selected, setup, identityCalculation⟩,
      meanDefinition, convexity⟩
  have identity := identityCalculation setup
  have bound := convexity setup meanDefinition identity
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1, setup.2.2.2.2.2.2,
      identity, meanDefinition, bound⟩

theorem established_identity_iff_selected_setup_and_identity
    {model : NonequilibriumWorkCalculationModel Process Realization} :
    context.EstablishedExponentialWorkIdentityAt model ↔
      context.SelectedNonequilibriumWorkSetupAt model ∧
        context.ExponentialWorkIdentityAt model :=
  Iff.rfl

theorem established_work_result_iff_selected_nonvacuous
    {model : NonequilibriumWorkCalculationModel Process Realization} :
    context.EstablishedExponentialWorkIdentityAndBoundAt model ↔
      context.SelectedNonequilibriumWorkSemanticsAt model ∧
        model.NonvacuousNonequilibriumWorkIdentityAndBoundAt :=
  Iff.rfl

/--
An established shared result exposes one direct inhabited identity-and-bound
model. The implication-valued identity calculation and convexity bridge have
done their work already; every physical setup premise and both outputs now
hold together at the selected process.
-/
theorem
    established_work_result_exhibits_nonvacuous_nonequilibrium_work_identity_and_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    model.NonvacuousNonequilibriumWorkIdentityAndBoundAt :=
  established.2

theorem established_work_result_exposes_selected_semantics
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.SelectedNonequilibriumWorkSemanticsAt model :=
  established.1

theorem established_work_result_exposes_complete_setup
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.SelectedSetupAt model := by
  rcases established with
    ⟨_selected, betaPositive, finite, admissible, canonical,
      references, workDefined, ensembleDomain, _identity, _meanDefinition, _bound⟩
  exact
    ⟨betaPositive, finite, admissible, canonical, references, workDefined, ensembleDomain⟩

theorem established_work_result_exposes_identity_calculation
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.IdentityCalculationAt model := by
  rcases established with
    ⟨_selected, _betaPositive, _finite, _admissible, _canonical,
      _references, _workDefined, _ensembleDomain, identity, _meanDefinition, _bound⟩
  exact fun _ => identity

theorem established_work_result_exposes_identity_route
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.IdentityRouteApplicableAt model := by
  exact
    ⟨established.1,
      context.established_work_result_exposes_complete_setup established,
      context.established_work_result_exposes_identity_calculation
        established⟩

theorem established_work_result_exposes_mean_definition
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.MeanWorkDefinitionAt model := by
  rcases established with
    ⟨_selected, _betaPositive, _finite, _admissible, _canonical,
      _references, _workDefined, _ensembleDomain, _identity, meanDefinition, _bound⟩
  exact meanDefinition

theorem established_work_result_exposes_convexity_bridge
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.ConvexityBridgeAt model := by
  rcases established with
    ⟨_selected, _betaPositive, _finite, _admissible, _canonical,
      _references, _workDefined, _ensembleDomain, _identity, _meanDefinition, bound⟩
  exact fun _ _ _ => bound

theorem established_work_result_exposes_complete_bound_route
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.MeanWorkBoundRouteApplicableAt model :=
  ⟨context.established_work_result_exposes_identity_route established,
    context.established_work_result_exposes_mean_definition established,
    context.established_work_result_exposes_convexity_bridge established⟩

theorem established_work_result_exposes_exponential_identity
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.ExponentialWorkIdentityAt model := by
  rcases established with
    ⟨_selected, _betaPositive, _finite, _admissible, _canonical,
      _references, _workDefined, _ensembleDomain, identity, _meanDefinition, _bound⟩
  exact identity

theorem established_work_result_exposes_mean_work_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.MeanWorkBoundAt model := by
  rcases established with
    ⟨_selected, _betaPositive, _finite, _admissible, _canonical,
      _references, _workDefined, _ensembleDomain, _identity, _meanDefinition, bound⟩
  exact bound

theorem established_work_result_realizes_paradigm_identity_and_bound
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    context.selectedNonequilibriumWorkContext.exactExponentialIdentity
        model.process ∧
      context.selectedNonequilibriumWorkContext.averageWorkBound
        model.process := by
  have selected := established.1
  have identity :=
    context.established_work_result_exposes_exponential_identity established
  have bound :=
    context.established_work_result_exposes_mean_work_bound established
  have processSelected : model.process = context.selectedProcess := by
    have processEquality :=
      congrArg (fun selectedModel => selectedModel.process) selected
    simpa [selectedModel, modelAt] using processEquality
  constructor
  · change (context.modelAt model.process).ExponentialWorkIdentity
    rw [processSelected]
    change context.selectedModel.ExponentialWorkIdentity
    rw [← selected]
    exact identity
  · change (context.modelAt model.process).MeanWorkBound
    rw [processSelected]
    change context.selectedModel.MeanWorkBound
    rw [← selected]
    exact bound

theorem established_work_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization}
    {theory : Theory} {world : World}
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_work_result_realizes_every_shared_claim
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (established :
      context.EstablishedExponentialWorkIdentityAndBoundAt model) :
    ∀ claim,
      context.NonequilibriumWorkClaimHoldsAt model claim := by
  have selected := established.1
  have setup :=
    context.established_work_result_exposes_complete_setup established
  have identity :=
    context.established_work_result_exposes_exponential_identity established
  have identityCalculation :=
    context.established_work_result_exposes_identity_calculation established
  have identityRoute :=
    context.established_work_result_exposes_identity_route established
  have meanDefinition :=
    context.established_work_result_exposes_mean_definition established
  have convexity :=
    context.established_work_result_exposes_convexity_bridge established
  have boundRoute :=
    context.established_work_result_exposes_complete_bound_route established
  have bound :=
    context.established_work_result_exposes_mean_work_bound established
  intro claim
  cases claim with
  | selectedNonequilibriumWorkSemantics => exact selected
  | selectedSetup => exact setup
  | identityCalculation => exact identityCalculation
  | identityRouteApplicable => exact identityRoute
  | exponentialWorkIdentity => exact identity
  | establishedIdentity => exact ⟨⟨selected, setup⟩, identity⟩
  | meanWorkDefinition => exact meanDefinition
  | convexityBridge => exact convexity
  | boundRouteApplicable => exact boundRoute
  | meanWorkBound => exact bound
  | establishedIdentityAndBound => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization)
    (theory : Theory)
    (world : World)
    (model : NonequilibriumWorkCalculationModel Process Realization)
    (selectedSetup : context.SelectedNonequilibriumWorkSetupAt model)
    (theoryUses :
      interpretation.theoryUsesNonequilibriumWorkModel theory model)
    (represents :
      interpretation.nonequilibriumWorkModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.NonequilibriumWorkClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.NonequilibriumWorkClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization}
    {theory : Theory} {world : World}
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedNonequilibriumWorkSetupAt model :=
  grounding.1.1.2.1

theorem grounded_work_result_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization}
    {theory : Theory} {world : World}
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (grounded :
      context.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
        interpretation theory world model) :
    context.MeanWorkBoundRouteApplicableAt model :=
  context.established_work_result_exposes_complete_bound_route grounded.1

theorem grounded_work_result_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization}
    {theory : Theory} {world : World}
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (grounded :
      context.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_work_result_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NonequilibriumWorkInterpretation
        Theory World Process Realization}
    {theory : Theory} {world : World}
    {model : NonequilibriumWorkCalculationModel Process Realization}
    (grounded :
      context.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (nonequilibriumWorkTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (nonequilibriumWorkWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :=
    context.established_work_result_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim ⟨grounded.1.1, modelConclusion⟩,
      grounded.2.2.2 claim ⟨grounded.1.1, modelConclusion⟩⟩

namespace Countermodels

attribute [local simp] NonequilibriumWorkCalculationModel.ensembleAverage
  NonequilibriumWorkCalculationModel.NormalizedExponentialWorkEnsembleAt

def identityWithoutMeanDefinition :
    NonequilibriumWorkIdentityContext Unit Unit where
  selectedProcess := ()
  beta := 1
  work := fun _ _ => 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac ()
  freeEnergyDifference := fun _ => 0
  meanWork := fun _ => 1
  finiteClassicalSystem := fun _ => True
  admissibleNonequilibriumProcess := fun _ => True
  canonicalInitialPreparation := fun _ => True
  equilibriumReferenceFreeEnergies := fun _ => True
  workObservableDefined := fun _ => True

def identityWithoutMeanDefinitionModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  identityWithoutMeanDefinition.selectedModel

theorem exact_identity_does_not_supply_mean_work_definition_or_bound_route :
    identityWithoutMeanDefinition.EstablishedExponentialWorkIdentityAt
        identityWithoutMeanDefinitionModel ∧
      ¬identityWithoutMeanDefinition.MeanWorkDefinitionAt
        identityWithoutMeanDefinitionModel ∧
      ¬identityWithoutMeanDefinition.MeanWorkBoundRouteApplicableAt
        identityWithoutMeanDefinitionModel := by
  refine ⟨?_, ?_, ?_⟩
  · simp [
      EstablishedExponentialWorkIdentityAt,
      SelectedNonequilibriumWorkSetupAt,
      SelectedNonequilibriumWorkSemanticsAt,
      SelectedSetupAt,
      ExponentialWorkIdentityAt,
      NonequilibriumWorkCalculationModel.SelectedSetup,
      NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
      NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
      identityWithoutMeanDefinitionModel, identityWithoutMeanDefinition,
      selectedModel, modelAt]
  · norm_num [
      MeanWorkDefinitionAt,
      NonequilibriumWorkCalculationModel.MeanWorkDefinition,
      identityWithoutMeanDefinitionModel, identityWithoutMeanDefinition,
      selectedModel, modelAt]
  · intro route
    exact
      (by
        norm_num [
          MeanWorkDefinitionAt,
          NonequilibriumWorkCalculationModel.MeanWorkDefinition,
          identityWithoutMeanDefinitionModel,
          identityWithoutMeanDefinition, selectedModel, modelAt] :
          ¬identityWithoutMeanDefinition.MeanWorkDefinitionAt
            identityWithoutMeanDefinitionModel) route.2.1

/--
Even an exact identity and an independently true numerical bound do not form
the shared derivational reduction when the selected mean is not identified
with the work ensemble average.
-/
theorem exact_identity_and_true_bound_without_mean_definition_are_not_derivational_reduction :
    (identityWithoutMeanDefinition.toDerivationalReductionContext
      identityWithoutMeanDefinitionModel).realizes
        identityWithoutMeanDefinitionModel.selectedNonequilibriumEnsembleWorkDescription
        identityWithoutMeanDefinitionModel.selectedAverageWorkDescription ∧
      (identityWithoutMeanDefinition.toDerivationalReductionContext
        identityWithoutMeanDefinitionModel).macroExhibits
          identityWithoutMeanDefinitionModel.selectedAverageWorkDescription
          identityWithoutMeanDefinitionModel.selectedScopedFreeEnergyMeanWorkBound ∧
        ¬(identityWithoutMeanDefinition.toDerivationalReductionContext
          identityWithoutMeanDefinitionModel).microSupports
            identityWithoutMeanDefinitionModel.selectedNonequilibriumEnsembleWorkDescription
            identityWithoutMeanDefinitionModel.selectedScopedFreeEnergyMeanWorkBound ∧
          ¬identityWithoutMeanDefinition.DirectAverageWorkDerivationalReductionAt
            identityWithoutMeanDefinitionModel := by
  have identityResult :=
    exact_identity_does_not_supply_mean_work_definition_or_bound_route
  have selectedSetup := identityResult.1.1
  have noMeanDefinition := identityResult.2.1
  have bound : identityWithoutMeanDefinitionModel.MeanWorkBound := by
    norm_num [
      NonequilibriumWorkCalculationModel.MeanWorkBound,
      identityWithoutMeanDefinitionModel, identityWithoutMeanDefinition,
      selectedModel, modelAt]
  have noSupport :
      ¬(identityWithoutMeanDefinition.toDerivationalReductionContext
        identityWithoutMeanDefinitionModel).microSupports
          identityWithoutMeanDefinitionModel.selectedNonequilibriumEnsembleWorkDescription
          identityWithoutMeanDefinitionModel.selectedScopedFreeEnergyMeanWorkBound := by
    intro support
    exact noMeanDefinition support.2.2.2.1
  have noReduction :
      ¬identityWithoutMeanDefinition.DirectAverageWorkDerivationalReductionAt
        identityWithoutMeanDefinitionModel := by
    intro reduction
    exact noSupport reduction.2.2.1
  exact
    ⟨⟨rfl, rfl, selectedSetup⟩,
      ⟨rfl, rfl, bound⟩, noSupport, noReduction⟩

def meanBoundWithoutIdentity :
    NonequilibriumWorkIdentityContext Unit Unit where
  selectedProcess := ()
  beta := 1
  work := fun _ _ => 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac ()
  freeEnergyDifference := fun _ => -1
  meanWork := fun _ => 0
  finiteClassicalSystem := fun _ => True
  admissibleNonequilibriumProcess := fun _ => True
  canonicalInitialPreparation := fun _ => True
  equilibriumReferenceFreeEnergies := fun _ => True
  workObservableDefined := fun _ => True

def meanBoundWithoutIdentityModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  meanBoundWithoutIdentity.selectedModel

theorem mean_work_bound_does_not_reconstruct_exponential_identity :
    meanBoundWithoutIdentity.MeanWorkBoundAt
        meanBoundWithoutIdentityModel ∧
      ¬meanBoundWithoutIdentity.ExponentialWorkIdentityAt
        meanBoundWithoutIdentityModel ∧
      ¬meanBoundWithoutIdentity.IdentityRouteApplicableAt
        meanBoundWithoutIdentityModel := by
  have notIdentity : (1 : Real) ≠ Real.exp 1 :=
    ne_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  · norm_num [
      MeanWorkBoundAt,
      NonequilibriumWorkCalculationModel.MeanWorkBound,
      meanBoundWithoutIdentityModel, meanBoundWithoutIdentity,
      selectedModel, modelAt]
  · norm_num [
      ExponentialWorkIdentityAt,
      NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
      NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
      meanBoundWithoutIdentityModel, meanBoundWithoutIdentity,
      selectedModel, modelAt, notIdentity]
    exact notIdentity
  · intro route
    exact
      (by
        norm_num [
          ExponentialWorkIdentityAt,
          NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
          NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
          meanBoundWithoutIdentityModel, meanBoundWithoutIdentity,
          selectedModel, modelAt, notIdentity]
        exact notIdentity :
          ¬meanBoundWithoutIdentity.ExponentialWorkIdentityAt
            meanBoundWithoutIdentityModel)
        (route.2.2 route.2.1)

/--
A true average-work bound does not realize the derivational reduction when no
exact exponential-work identity is available on the source side.
-/
theorem true_bound_without_exact_identity_is_not_derivational_reduction :
    (meanBoundWithoutIdentity.toDerivationalReductionContext
      meanBoundWithoutIdentityModel).realizes
        meanBoundWithoutIdentityModel.selectedNonequilibriumEnsembleWorkDescription
        meanBoundWithoutIdentityModel.selectedAverageWorkDescription ∧
      (meanBoundWithoutIdentity.toDerivationalReductionContext
        meanBoundWithoutIdentityModel).macroExhibits
          meanBoundWithoutIdentityModel.selectedAverageWorkDescription
          meanBoundWithoutIdentityModel.selectedScopedFreeEnergyMeanWorkBound ∧
        ¬(meanBoundWithoutIdentity.toDerivationalReductionContext
          meanBoundWithoutIdentityModel).microSupports
            meanBoundWithoutIdentityModel.selectedNonequilibriumEnsembleWorkDescription
            meanBoundWithoutIdentityModel.selectedScopedFreeEnergyMeanWorkBound ∧
          ¬meanBoundWithoutIdentity.DirectAverageWorkDerivationalReductionAt
            meanBoundWithoutIdentityModel := by
  have boundResult :=
    mean_work_bound_does_not_reconstruct_exponential_identity
  have bound := boundResult.1
  have noIdentity := boundResult.2.1
  have selectedSetup :
      meanBoundWithoutIdentity.SelectedNonequilibriumWorkSetupAt
        meanBoundWithoutIdentityModel := by
    simp [
      SelectedNonequilibriumWorkSetupAt,
      SelectedNonequilibriumWorkSemanticsAt, SelectedSetupAt,
      NonequilibriumWorkCalculationModel.SelectedSetup,
      meanBoundWithoutIdentityModel, meanBoundWithoutIdentity,
      selectedModel, modelAt]
  have noSupport :
      ¬(meanBoundWithoutIdentity.toDerivationalReductionContext
        meanBoundWithoutIdentityModel).microSupports
          meanBoundWithoutIdentityModel.selectedNonequilibriumEnsembleWorkDescription
          meanBoundWithoutIdentityModel.selectedScopedFreeEnergyMeanWorkBound := by
    intro support
    exact noIdentity support.2.2.2.2.2
  have noReduction :
      ¬meanBoundWithoutIdentity.DirectAverageWorkDerivationalReductionAt
        meanBoundWithoutIdentityModel := by
    intro reduction
    exact noSupport reduction.2.2.1
  exact
    ⟨⟨rfl, rfl, selectedSetup⟩,
      ⟨rfl, rfl, bound⟩, noSupport, noReduction⟩

def vacuousCalculationsWithoutSetup :
    NonequilibriumWorkIdentityContext Unit Unit where
  selectedProcess := ()
  beta := 0
  work := fun _ _ => 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac ()
  freeEnergyDifference := fun _ => 0
  meanWork := fun _ => 0
  finiteClassicalSystem := fun _ => False
  admissibleNonequilibriumProcess := fun _ => False
  canonicalInitialPreparation := fun _ => False
  equilibriumReferenceFreeEnergies := fun _ => False
  workObservableDefined := fun _ => False

def vacuousCalculationsWithoutSetupModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.IdentityCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.ConvexityBridgeAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.SelectedSetupAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.IdentityRouteApplicableAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.MeanWorkBoundRouteApplicableAt
        vacuousCalculationsWithoutSetupModel := by
  simp [
    IdentityCalculationAt, ConvexityBridgeAt, SelectedSetupAt,
    IdentityRouteApplicableAt, MeanWorkBoundRouteApplicableAt,
    NonequilibriumWorkCalculationModel.IdentityCalculation,
    NonequilibriumWorkCalculationModel.ConvexityBridge,
    NonequilibriumWorkCalculationModel.SelectedSetup,
    NonequilibriumWorkCalculationModel.IdentityTechnicalRouteApplicable,
    vacuousCalculationsWithoutSetupModel,
    vacuousCalculationsWithoutSetup, selectedModel, modelAt]

theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_work_identity_and_bound :
    vacuousCalculationsWithoutSetup.IdentityCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.ConvexityBridgeAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
        vacuousCalculationsWithoutSetupModel := by
  simp [
    IdentityCalculationAt, ConvexityBridgeAt,
    NonequilibriumWorkCalculationModel.IdentityCalculation,
    NonequilibriumWorkCalculationModel.ConvexityBridge,
    NonequilibriumWorkCalculationModel.SelectedSetup,
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    vacuousCalculationsWithoutSetupModel,
    vacuousCalculationsWithoutSetup, selectedModel, modelAt]

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedWorkIdentity :
    NonequilibriumWorkIdentityContext Unit Unit where
  selectedProcess := ()
  beta := 1
  work := fun _ _ => 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac ()
  freeEnergyDifference := fun _ => 0
  meanWork := fun _ => 0
  finiteClassicalSystem := fun _ => True
  admissibleNonequilibriumProcess := fun _ => True
  canonicalInitialPreparation := fun _ => True
  equilibriumReferenceFreeEnergies := fun _ => True
  workObservableDefined := fun _ => True

def completedWorkIdentityModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  completedWorkIdentity.selectedModel

theorem completed_work_identity_result :
    completedWorkIdentity.EstablishedExponentialWorkIdentityAndBoundAt
      completedWorkIdentityModel := by
  simp [
    EstablishedExponentialWorkIdentityAndBoundAt,
    SelectedNonequilibriumWorkSemanticsAt,
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
    NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    completedWorkIdentityModel, completedWorkIdentity,
    selectedModel, modelAt]

/-- A finite but mass-two measure can mimic the scalar work identity by
changing the assigned free energy. It is not a probability ensemble. -/
def unnormalizedWorkIdentityModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  { completedWorkIdentityModel with
    ensemble := fun _ => ClassicalWorkEnsemble.weightedPair () () 1 1
    freeEnergyDifference := fun _ => -Real.log 2 }

theorem scalar_identity_and_mean_bound_do_not_supply_normalized_work_ensemble :
    unnormalizedWorkIdentityModel.ExponentialWorkIdentity ∧
      unnormalizedWorkIdentityModel.MeanWorkDefinition ∧
        unnormalizedWorkIdentityModel.MeanWorkBound ∧
          ¬unnormalizedWorkIdentityModel.NormalizedExponentialWorkEnsembleAt ∧
            ¬unnormalizedWorkIdentityModel.SelectedSetup ∧
              ¬unnormalizedWorkIdentityModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  have noNormalization :
      ¬(ClassicalWorkEnsemble.weightedPair () () 1 1).NormalizedAt := by
    intro normalized
    have mass := (ClassicalWorkEnsemble.weightedPair () () 1 1).expectation_of_constant
      normalized 1
    norm_num at mass
  have noDomain : ¬unnormalizedWorkIdentityModel.NormalizedExponentialWorkEnsembleAt := by
    intro domain
    exact noNormalization domain.1
  have noSetup : ¬unnormalizedWorkIdentityModel.SelectedSetup := by
    intro setup
    exact noDomain setup.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, noDomain, noSetup, ?_⟩
  · norm_num [NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
      NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
      unnormalizedWorkIdentityModel, completedWorkIdentityModel, completedWorkIdentity,
      selectedModel, modelAt, Real.exp_log (by norm_num : (0 : Real) < 2)]
  · norm_num [NonequilibriumWorkCalculationModel.MeanWorkDefinition,
      unnormalizedWorkIdentityModel, completedWorkIdentityModel, completedWorkIdentity,
      selectedModel, modelAt]
  · change -Real.log 2 ≤ 0
    exact neg_nonpos.mpr (le_of_lt (Real.log_pos (by norm_num)))
  · intro result
    exact noSetup (unnormalizedWorkIdentityModel.nonvacuous_result_exposes_selected_setup result)

/--
A completed identity-and-bound route does not manufacture a paper-local
derivation token.
-/
theorem
    completed_work_route_without_source_derivation_has_no_source_sensitive_reduction :
    completedWorkIdentity.EstablishedExponentialWorkIdentityAndBoundAt
        completedWorkIdentityModel ∧
      completedWorkIdentity.MeanWorkBoundRouteApplicableAt
          completedWorkIdentityModel ∧
        completedWorkIdentity.DirectAverageWorkDerivationalReductionAt
            completedWorkIdentityModel ∧
          ¬completedWorkIdentity.DirectSourceAverageWorkDerivationalReductionAt
            completedWorkIdentityModel () (fun _ : Unit => False) := by
  have established := completed_work_identity_result
  have route :=
    completedWorkIdentity.established_work_result_exposes_complete_bound_route
      established
  have ordinary :=
    completedWorkIdentity
      |>.applicable_bound_route_realizes_average_work_derivational_reduction
        route
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
A completed identity-and-bound route and ordinary explanation do not
determine which paper-local derivation supplied the route.
-/
theorem
    completed_work_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedWorkIdentity.EstablishedExponentialWorkIdentityAndBoundAt
        completedWorkIdentityModel ∧
      completedWorkIdentity.DirectStructuralNonequilibriumWorkExplanationAt
        completedWorkIdentityModel ∧
        ¬completedWorkIdentity.DirectSourceStructuralNonequilibriumWorkExplanationAt
          completedWorkIdentityModel () (fun _ : Unit => False) := by
  have established := completed_work_identity_result
  have route :=
    completedWorkIdentity.established_work_result_exposes_complete_bound_route
      established
  have ordinary :=
    completedWorkIdentity
      |>.applicable_bound_route_realizes_structural_nonequilibrium_work_explanation
        route
  refine ⟨established, ordinary, ?_⟩
  intro sourced
  exact
    completedWorkIdentity
      |>.source_structural_nonequilibrium_work_explanation_exposes_derivation
        sourced

def theoryRejectsCompletedWorkResult :
    NonequilibriumWorkInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesNonequilibriumWorkModel := fun _ _ => True
  nonequilibriumWorkModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedIdentityAndBound
  physicalClaim := fun _ _ _ => True

theorem completed_work_result_does_not_supply_theory_model_grounding :
    completedWorkIdentity.EstablishedExponentialWorkIdentityAndBoundAt
        completedWorkIdentityModel ∧
      ¬completedWorkIdentity.TheoryModelGroundingAt
        theoryRejectsCompletedWorkResult
          .selected .selected completedWorkIdentityModel := by
  refine ⟨completed_work_identity_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      NonequilibriumWorkClaim.establishedIdentityAndBound
      ⟨completed_work_identity_result.1,
        completedWorkIdentity
          |>.established_work_result_realizes_every_shared_claim
            completed_work_identity_result
              .establishedIdentityAndBound⟩
  exact transferred.2 rfl

def noWorkRoute :
    NonequilibriumWorkIdentityContext Unit Unit where
  selectedProcess := ()
  beta := 0
  work := fun _ _ => 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac ()
  freeEnergyDifference := fun _ => 0
  meanWork := fun _ => 0
  finiteClassicalSystem := fun _ => False
  admissibleNonequilibriumProcess := fun _ => False
  canonicalInitialPreparation := fun _ => False
  equilibriumReferenceFreeEnergies := fun _ => False
  workObservableDefined := fun _ => False

def noWorkRouteModel :
    NonequilibriumWorkCalculationModel Unit Unit :=
  noWorkRoute.selectedModel

def allWorkClaimsDeclaredTrue :
    NonequilibriumWorkInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesNonequilibriumWorkModel := fun _ _ => True
  nonequilibriumWorkModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutWorkRoute :
    meanBoundWithoutIdentity.TheoryModelGroundingAt
      allWorkClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected meanBoundWithoutIdentityModel := by
  have setup :
      meanBoundWithoutIdentity.SelectedSetupAt
        meanBoundWithoutIdentityModel := by
    norm_num [
      SelectedSetupAt,
      NonequilibriumWorkCalculationModel.SelectedSetup,
      meanBoundWithoutIdentityModel, meanBoundWithoutIdentity,
      selectedModel, modelAt]
  apply meanBoundWithoutIdentity.theory_model_inputs_establish_grounding
  · exact ⟨rfl, setup⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_work_route :
    meanBoundWithoutIdentity.TheoryModelGroundingAt
        allWorkClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected meanBoundWithoutIdentityModel ∧
      ¬meanBoundWithoutIdentity.MeanWorkBoundRouteApplicableAt
        meanBoundWithoutIdentityModel := by
  refine ⟨declaredClaimsGroundingWithoutWorkRoute, ?_⟩
  intro route
  exact mean_work_bound_does_not_reconstruct_exponential_identity.2.2
    route.1

theorem a_false_nonequilibrium_work_setup_cannot_be_theory_model_grounded :
    ¬noWorkRoute.TheoryModelGroundingAt
      allWorkClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected noWorkRouteModel := by
  intro grounding
  have selectedSetup :=
    noWorkRoute.theory_model_grounding_exposes_selected_setup grounding
  exact (by norm_num : ¬(0 : Real) < 0) selectedSetup.2.1

theorem theory_and_world_work_claims_do_not_reconstruct_technical_route :
    let semantics :=
      meanBoundWithoutIdentity.toTheoryModelContext allWorkClaimsDeclaredTrue
    semantics.theoryEntails
        (nonequilibriumWorkTheoryAt
          TestTheory.selected meanBoundWithoutIdentityModel)
        .establishedIdentityAndBound () ∧
      semantics.trueIn
          (nonequilibriumWorkWorldAt
            TestWorld.selected meanBoundWithoutIdentityModel)
          .establishedIdentityAndBound () ∧
        ¬meanBoundWithoutIdentity.MeanWorkBoundRouteApplicableAt
          meanBoundWithoutIdentityModel := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      theory_model_grounding_does_not_supply_work_route.2⟩

def selectedSemanticsContext :
    NonequilibriumWorkIdentityContext Bool Bool where
  selectedProcess := true
  beta := 1
  work := fun process realization =>
    if process = true ∧ realization = false then 1 else 0
  ensemble := fun _ => ClassicalWorkEnsemble.dirac false
  freeEnergyDifference := fun process => if process = true then 1 else 0
  meanWork := fun process => if process = true then 1 else 0
  finiteClassicalSystem := fun process => process = true
  admissibleNonequilibriumProcess := fun process => process = true
  canonicalInitialPreparation := fun process => process = true
  equilibriumReferenceFreeEnergies := fun process => process = true
  workObservableDefined := fun process => process = true

def selectedSemanticsModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedProcessModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with process := false }

def changedInverseTemperatureModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with inverseTemperature := 0 }

def changedWorkModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with work := fun _ _ => 0 }

def changedEnsembleAverageModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with ensemble := fun _ => ClassicalWorkEnsemble.dirac true }

def changedFreeEnergyDifferenceModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with freeEnergyDifference := fun _ => 2 }

def changedMeanWorkModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with meanWork := fun _ => 0 }

def changedFiniteClassicalSystemModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  { selectedSemanticsModel with finiteClassicalSystem := fun _ => False }

def changedAdmissibleProcessModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  {
    selectedSemanticsModel with
    admissibleNonequilibriumProcess := fun _ => False
  }

def changedCanonicalPreparationModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  {
    selectedSemanticsModel with
    canonicalInitialPreparation := fun _ => False
  }

def changedReferenceFreeEnergiesModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  {
    selectedSemanticsModel with
    equilibriumReferenceFreeEnergies := fun _ => False
  }

def changedWorkObservableDefinedModel :
    NonequilibriumWorkCalculationModel Bool Bool :=
  {
    selectedSemanticsModel with
    workObservableDefined := fun _ => False
  }

inductive SelectedNonequilibriumWorkIndex where
  | process
  | inverseTemperature
  | work
  | ensembleAverage
  | freeEnergyDifference
  | meanWork
deriving DecidableEq, Repr

def mutateSelectedNonequilibriumWorkIndex :
    SelectedNonequilibriumWorkIndex →
      NonequilibriumWorkCalculationModel Bool Bool
  | .process => changedProcessModel
  | .inverseTemperature => changedInverseTemperatureModel
  | .work => changedWorkModel
  | .ensembleAverage => changedEnsembleAverageModel
  | .freeEnergyDifference => changedFreeEnergyDifferenceModel
  | .meanWork => changedMeanWorkModel

inductive NonequilibriumWorkRetainedFamily where
  | finiteClassicalSystem
  | admissibleNonequilibriumProcess
  | canonicalInitialPreparation
  | equilibriumReferenceFreeEnergies
  | workObservableDefined
deriving DecidableEq, Repr

def mutateNonequilibriumWorkRetainedFamily :
    NonequilibriumWorkRetainedFamily →
      NonequilibriumWorkCalculationModel Bool Bool
  | .finiteClassicalSystem => changedFiniteClassicalSystemModel
  | .admissibleNonequilibriumProcess => changedAdmissibleProcessModel
  | .canonicalInitialPreparation => changedCanonicalPreparationModel
  | .equilibriumReferenceFreeEnergies => changedReferenceFreeEnergiesModel
  | .workObservableDefined => changedWorkObservableDefinedModel

theorem
    direct_model_realizes_nonvacuous_nonequilibrium_work_identity_and_bound :
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
      selectedSemanticsModel := by
  norm_num [
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
    NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_nonequilibrium_work_indices_change_direct_semantics :
    ∀ index : SelectedNonequilibriumWorkIndex,
      NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
          selectedSemanticsModel ∧
        ¬NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
          (mutateSelectedNonequilibriumWorkIndex index) := by
  intro index
  cases index <;>
    norm_num [
      mutateSelectedNonequilibriumWorkIndex,
      NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
      NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
      NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
      NonequilibriumWorkCalculationModel.MeanWorkDefinition,
      NonequilibriumWorkCalculationModel.MeanWorkBound,
      changedProcessModel, changedInverseTemperatureModel,
      changedWorkModel, changedEnsembleAverageModel,
      changedFreeEnergyDifferenceModel, changedMeanWorkModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_five_nonequilibrium_work_relation_families_change_direct_semantics :
    ∀ family : NonequilibriumWorkRetainedFamily,
      NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
          selectedSemanticsModel ∧
        ¬NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt
          (mutateNonequilibriumWorkRetainedFamily family) := by
  intro family
  cases family <;>
    norm_num [
      mutateNonequilibriumWorkRetainedFamily,
      NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
      NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
      NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
      NonequilibriumWorkCalculationModel.MeanWorkDefinition,
      NonequilibriumWorkCalculationModel.MeanWorkBound,
      changedFiniteClassicalSystemModel, changedAdmissibleProcessModel,
      changedCanonicalPreparationModel, changedReferenceFreeEnergiesModel,
      changedWorkObservableDefinedModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]

theorem selected_semantics_model_has_nonvacuous_nonequilibrium_work_route :
    selectedSemanticsContext.EstablishedExponentialWorkIdentityAndBoundAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.work selectedSemanticsModel.process false = 1 ∧
      selectedSemanticsModel.freeEnergyDifference
          selectedSemanticsModel.process = 1 ∧
      selectedSemanticsModel.meanWork selectedSemanticsModel.process = 1 := by
  norm_num [
    NonequilibriumWorkIdentityContext.EstablishedExponentialWorkIdentityAndBoundAt,
    NonequilibriumWorkIdentityContext.SelectedNonequilibriumWorkSemanticsAt,
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
    NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.ConvexityBridge,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_selected_nonequilibrium_work_data_are_semantically_active :
    selectedSemanticsContext.SelectedSetupAt selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSetupAt changedProcessModel) ∧
      (¬selectedSemanticsContext.SelectedSetupAt
        changedInverseTemperatureModel) ∧
      selectedSemanticsContext.MeanWorkDefinitionAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.MeanWorkDefinitionAt changedWorkModel) ∧
      (¬selectedSemanticsContext.MeanWorkDefinitionAt
        changedEnsembleAverageModel) ∧
      selectedSemanticsContext.MeanWorkBoundAt selectedSemanticsModel ∧
      (¬selectedSemanticsContext.MeanWorkBoundAt
        changedFreeEnergyDifferenceModel) ∧
      ¬selectedSemanticsContext.MeanWorkDefinitionAt changedMeanWorkModel := by
  norm_num [
    NonequilibriumWorkIdentityContext.SelectedSetupAt,
    NonequilibriumWorkIdentityContext.MeanWorkDefinitionAt,
    NonequilibriumWorkIdentityContext.MeanWorkBoundAt,
    NonequilibriumWorkCalculationModel.SelectedSetup,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    changedProcessModel, changedInverseTemperatureModel,
    changedWorkModel, changedEnsembleAverageModel,
    changedFreeEnergyDifferenceModel, changedMeanWorkModel,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_five_nonequilibrium_work_relations_change_selected_setup :
    selectedSemanticsContext.SelectedSetupAt selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSetupAt
        changedFiniteClassicalSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSetupAt
        changedAdmissibleProcessModel) ∧
      (¬selectedSemanticsContext.SelectedSetupAt
        changedCanonicalPreparationModel) ∧
      (¬selectedSemanticsContext.SelectedSetupAt
        changedReferenceFreeEnergiesModel) ∧
      ¬selectedSemanticsContext.SelectedSetupAt
        changedWorkObservableDefinedModel := by
  norm_num [
    NonequilibriumWorkIdentityContext.SelectedSetupAt,
    NonequilibriumWorkCalculationModel.SelectedSetup,
    changedFiniteClassicalSystemModel, changedAdmissibleProcessModel,
    changedCanonicalPreparationModel, changedReferenceFreeEnergiesModel,
    changedWorkObservableDefinedModel, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem selected_nonequilibrium_work_data_are_distinct :
    selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedProcessModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedInverseTemperatureModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedWorkModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedEnsembleAverageModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedFreeEnergyDifferenceModel) ∧
      ¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedMeanWorkModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.process) equal
    simp [
      changedProcessModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.inverseTemperature) equal
    norm_num [
      changedInverseTemperatureModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.work true false) equal
    norm_num [
      changedWorkModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg
        (fun model => model.ensembleAverage true (fun realization => if realization then 0 else 1))
        equal
    norm_num [
      changedEnsembleAverageModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.freeEnergyDifference true) equal
    norm_num [
      changedFreeEnergyDifferenceModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.meanWork true) equal
    norm_num [
      changedMeanWorkModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_nonequilibrium_work_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedFiniteClassicalSystemModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedAdmissibleProcessModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedCanonicalPreparationModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedReferenceFreeEnergiesModel) ∧
      ¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedWorkObservableDefinedModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atTrue :=
      congrArg (fun model => model.finiteClassicalSystem true) selected
    simp [
      changedFiniteClassicalSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atTrue
  · intro selected
    have atTrue :=
      congrArg
        (fun model => model.admissibleNonequilibriumProcess true)
        selected
    simp [
      changedAdmissibleProcessModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atTrue
  · intro selected
    have atTrue :=
      congrArg
        (fun model => model.canonicalInitialPreparation true)
        selected
    simp [
      changedCanonicalPreparationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atTrue
  · intro selected
    have atTrue :=
      congrArg
        (fun model => model.equilibriumReferenceFreeEnergies true)
        selected
    simp [
      changedReferenceFreeEnergiesModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atTrue
  · intro selected
    have atTrue :=
      congrArg (fun model => model.workObservableDefined true) selected
    simp [
      changedWorkObservableDefinedModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atTrue

theorem
    selected_nonequilibrium_work_data_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedProcessModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedInverseTemperatureModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedWorkModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedEnsembleAverageModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedFreeEnergyDifferenceModel) ∧
      ¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedMeanWorkModel) ∧
    ((¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedFiniteClassicalSystemModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedAdmissibleProcessModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedCanonicalPreparationModel) ∧
      (¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedReferenceFreeEnergiesModel) ∧
      ¬selectedSemanticsContext.SelectedNonequilibriumWorkSemanticsAt
        changedWorkObservableDefinedModel) :=
  ⟨selected_nonequilibrium_work_data_are_distinct,
    selected_nonequilibrium_work_relations_are_not_semantically_inert⟩

inductive PhysicalWorkProcess where
  | hamiltonianForward
  | stochasticReverse
  | unpreparedForward
deriving DecidableEq, Repr

inductive PhysicalWorkRealization where
  | hamiltonianTrajectory
  | reversePath
deriving DecidableEq, Repr

def physicalHamiltonianWorkContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization where
  selectedProcess := .hamiltonianForward
  beta := 1
  work := fun process realization =>
    match process, realization with
    | .hamiltonianForward, .hamiltonianTrajectory => 0
    | .stochasticReverse, .reversePath => 0
    | _, _ => 1
  ensemble := fun process =>
    match process with
    | .hamiltonianForward | .unpreparedForward =>
        ClassicalWorkEnsemble.dirac .hamiltonianTrajectory
    | .stochasticReverse => ClassicalWorkEnsemble.dirac .reversePath
  freeEnergyDifference := fun _ => 0
  meanWork := fun _ => 0
  finiteClassicalSystem := fun process =>
    match process with
    | .hamiltonianForward | .stochasticReverse => True
    | .unpreparedForward => False
  admissibleNonequilibriumProcess := fun process =>
    match process with
    | .hamiltonianForward | .stochasticReverse => True
    | .unpreparedForward => False
  canonicalInitialPreparation := fun process =>
    match process with
    | .hamiltonianForward | .stochasticReverse => True
    | .unpreparedForward => False
  equilibriumReferenceFreeEnergies := fun process =>
    match process with
    | .hamiltonianForward | .stochasticReverse => True
    | .unpreparedForward => False
  workObservableDefined := fun process =>
    match process with
    | .hamiltonianForward | .stochasticReverse => True
    | .unpreparedForward => False

def physicalHamiltonianWorkModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  physicalHamiltonianWorkContext.selectedModel

def physicalForwardWithoutCanonicalPreparationContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization :=
  { physicalHamiltonianWorkContext with
    canonicalInitialPreparation := fun process =>
      match process with
      | .stochasticReverse => True
      | .hamiltonianForward | .unpreparedForward => False }

def physicalForwardWithoutCanonicalPreparationModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  physicalForwardWithoutCanonicalPreparationContext.selectedModel

def physicalIdentityWithoutMeanDefinitionContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization :=
  { physicalHamiltonianWorkContext with
    meanWork := fun process =>
      match process with
      | .hamiltonianForward => 1
      | .stochasticReverse | .unpreparedForward => 0 }

def physicalIdentityWithoutMeanDefinitionModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  physicalIdentityWithoutMeanDefinitionContext.selectedModel

def reversePathWorkControlContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization :=
  { physicalHamiltonianWorkContext with
    selectedProcess := .stochasticReverse }

def reversePathWorkControlModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  reversePathWorkControlContext.selectedModel

theorem nonequilibrium_work_distinguishes_protocols_paths_preparation_means_and_controls :
    physicalHamiltonianWorkModel.process ≠
        reversePathWorkControlModel.process ∧
      PhysicalWorkRealization.hamiltonianTrajectory ≠
          PhysicalWorkRealization.reversePath ∧
        physicalHamiltonianWorkModel.work
            .hamiltonianForward .hamiltonianTrajectory = 0 ∧
          physicalHamiltonianWorkModel.work
              .hamiltonianForward .reversePath = 1 ∧
            physicalForwardWithoutCanonicalPreparationModel.ExponentialWorkIdentity ∧
              ¬physicalForwardWithoutCanonicalPreparationModel.canonicalInitialPreparation
                  .hamiltonianForward ∧
                ¬physicalForwardWithoutCanonicalPreparationModel.SelectedSetup ∧
                  physicalIdentityWithoutMeanDefinitionModel.ExponentialWorkIdentity ∧
                    ¬physicalIdentityWithoutMeanDefinitionModel.MeanWorkDefinition ∧
                      physicalHamiltonianWorkContext.EstablishedExponentialWorkIdentityAndBoundAt
                          physicalHamiltonianWorkModel ∧
                        reversePathWorkControlContext.EstablishedExponentialWorkIdentityAndBoundAt
                            reversePathWorkControlModel := by
  simp [physicalHamiltonianWorkModel, reversePathWorkControlModel,
    physicalForwardWithoutCanonicalPreparationModel,
    physicalIdentityWithoutMeanDefinitionModel,
    physicalHamiltonianWorkContext, reversePathWorkControlContext,
    physicalForwardWithoutCanonicalPreparationContext,
    physicalIdentityWithoutMeanDefinitionContext,
    EstablishedExponentialWorkIdentityAndBoundAt,
    SelectedNonequilibriumWorkSemanticsAt,
    NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
    NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
    NonequilibriumWorkCalculationModel.SelectedSetup,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    selectedModel, modelAt]

def physicalFluctuatingWorkContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization :=
  { physicalHamiltonianWorkContext with
    work := fun process realization =>
      match process, realization with
      | .hamiltonianForward, .hamiltonianTrajectory => -Real.log 2
      | .hamiltonianForward, .reversePath => Real.log 2
      | .stochasticReverse, .hamiltonianTrajectory => Real.log 2
      | .stochasticReverse, .reversePath => -Real.log 2
      | .unpreparedForward, .hamiltonianTrajectory => -Real.log 2
      | .unpreparedForward, .reversePath => Real.log 2
    ensemble := fun process =>
      match process with
      | .hamiltonianForward | .unpreparedForward =>
          ClassicalWorkEnsemble.weightedPair .hamiltonianTrajectory .reversePath
            (1 / 3) (2 / 3)
      | .stochasticReverse =>
          ClassicalWorkEnsemble.weightedPair .hamiltonianTrajectory .reversePath
            (2 / 3) (1 / 3)
    meanWork := fun _ => Real.log 2 / 3 }

def physicalFluctuatingWorkModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  physicalFluctuatingWorkContext.selectedModel

private theorem physical_fluctuating_work_positive_weight :
    Real.exp (Real.log (2 : Real)) = 2 :=
  Real.exp_log (by norm_num)

private theorem physical_fluctuating_work_negative_weight :
    Real.exp (-Real.log (2 : Real)) = (1 / 2 : Real) := by
  rw [Real.exp_neg, physical_fluctuating_work_positive_weight]
  norm_num

theorem physical_fluctuating_work_model_is_nonvacuous :
    physicalFluctuatingWorkModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have ensembleDomain := ClassicalWorkEnsemble.weighted_pair_exponential_work_domain
    PhysicalWorkRealization.hamiltonianTrajectory PhysicalWorkRealization.reversePath
    (1 / 3) (2 / 3) (by norm_num) (1 : Real)
    (physicalFluctuatingWorkModel.work .hamiltonianForward)
  simp [NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
    NonequilibriumWorkCalculationModel.ExponentialWorkIdentity,
    NonequilibriumWorkCalculationModel.ExponentialWorkAverage,
    NonequilibriumWorkCalculationModel.MeanWorkDefinition,
    NonequilibriumWorkCalculationModel.MeanWorkBound,
    physicalFluctuatingWorkModel, physicalFluctuatingWorkContext,
    physicalHamiltonianWorkContext, selectedModel, modelAt,
    physical_fluctuating_work_positive_weight,
    physical_fluctuating_work_negative_weight]
  constructor
  · simpa [physicalFluctuatingWorkModel, physicalFluctuatingWorkContext,
      physicalHamiltonianWorkContext, selectedModel, modelAt] using ensembleDomain
  constructor
  · ring
  constructor
  · ring
  · exact
      le_of_lt
        (div_pos positiveLog (by norm_num : (0 : Real) < 3))

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalNonequilibriumWorkSource where
  | jarzynski1997HamiltonianSwitching
  | crooks1999ForwardReverseFluctuation
deriving DecidableEq, Repr

inductive PhysicalNonequilibriumWorkMechanism where
  | isolatedHamiltonianLiouville
  | weakPhysicalReservoirHamiltonian
  | extendedNoseHooverThermostat
  | markovianEquilibriumForwardReverse
  | symmetricNonequilibriumSteadyState
deriving DecidableEq, Repr

inductive PhysicalNonequilibriumWorkScopeClaim where
  | canonicalFiniteTimeExponentialWorkIdentity
  | finiteTimeForwardReverseEntropyFluctuation
  | weakReservoirSubsystemFreeEnergyIdentification
  | longTimeSteadyStateHeatApproximation
  | pathwiseSecondLawWithoutNegativeWork
  | strongCouplingSubsystemFreeEnergyIdentity
  | microscopicReversibilityIsInstantaneousDetailedBalance
  | exactFiniteTimeHeatOnlyFluctuationRelation
  | universallyGaussianWorkDistribution
  | exactFreeEnergyFromEveryFiniteSample
  | jarzynskiIdentityForArbitraryInitialPreparation
  | unrestrictedQuantumGeneralization
deriving DecidableEq, Repr

structure PhysicalNonequilibriumWorkReadout where
  source : PhysicalNonequilibriumWorkSource
  mechanism : PhysicalNonequilibriumWorkMechanism
  model :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization
  inverseTemperature : Real
  switchingDuration : Real
  relaxationTime : Real
  forwardLowWorkProbability : Real
  forwardHighWorkProbability : Real
  reversePartnerOfLowProbability : Real
  reversePartnerOfHighProbability : Real
  forwardClockwiseStateTransitionProbability : Real
  forwardCounterclockwiseStateTransitionProbability : Real
  forwardStationaryStateTransitionProbability : Real
  reverseClockwiseStateTransitionProbability : Real
  reverseCounterclockwiseStateTransitionProbability : Real
  reverseStationaryStateTransitionProbability : Real
  stationaryStatePopulationValue : Real
  drivenTransitionBathHeatValue : Real
  lowWork : Real
  highWork : Real
  lowBoltzmannWeight : Real
  highBoltzmannWeight : Real
  freeEnergyDifference : Real
  exponentialWorkAverage : Real
  meanWork : Real
  lowEntropyProduction : Real
  highEntropyProduction : Real
  fullPartitionRatio : Real
  subsystemPartitionRatio : Real
  finiteClassicalSystem : Bool
  finiteDurationSwitching : Bool
  canonicalForwardInitial : Bool
  canonicalReverseInitial : Bool
  equilibriumEndpointReferences : Bool
  reverseProtocolDistinct : Bool
  forwardReverseEndpointExchange : Bool
  reversePathSupportMatched : Bool
  reversePathInvolution : Bool
  heatOddUnderReversal : Bool
  systemInformationContributionRetained : Bool
  bathEntropyContributionRetained : Bool
  entropyProductionOddUnderReversal : Bool
  negativeDissipationTrajectoriesPresent : Bool
  isolatedSubsystemHamiltonianEvolution : Bool
  fullSystemReservoirHamiltonianEvolution : Bool
  liouvilleVolumeTransportRetained : Bool
  workEqualsDrivenTotalEnergyChange : Bool
  physicalHeatReservoirPresent : Bool
  fullSystemReservoirCanonical : Bool
  physicalReservoirLargeEnough : Bool
  subsystemReservoirCouplingSufficientlyWeak : Bool
  fullPartitionRatioIdentityExact : Bool
  subsystemFreeEnergyIdentificationEstablished : Bool
  thermostatExtendedCanonicalPreparation : Bool
  thermostatPhaseSpaceCompressibilityRetained : Bool
  thermostatWeakCouplingRequired : Bool
  stochasticMarkovDynamics : Bool
  ergodicDynamics : Bool
  microscopicPathReversibility : Bool
  instantaneousDetailedBalanceDuringDriving : Bool
  cyclicNonequilibriumSteadyState : Bool
  timeSymmetricSteadyDriving : Bool
  systemInformationSubextensiveAtLongTime : Bool
  finiteTimeHeatOnlyRelationExact : Bool
  longTimeHeatApproximationControlled : Bool
  workDistributionAssumedGaussian : Bool
  finiteSampleFreeEnergyEstimateAlwaysExact : Bool
  secondLawAssertedTrajectoryByTrajectory : Bool
  arbitraryInitialPreparationAdmitted : Bool
  quantumGeneralizationEstablished : Bool

def physicalJarzynskiIsolatedWorkReadout :
    PhysicalNonequilibriumWorkReadout where
  source := .jarzynski1997HamiltonianSwitching
  mechanism := .isolatedHamiltonianLiouville
  model := physicalFluctuatingWorkModel
  inverseTemperature := 1
  switchingDuration := 1
  relaxationTime := 10
  forwardLowWorkProbability := 1 / 3
  forwardHighWorkProbability := 2 / 3
  reversePartnerOfLowProbability := 2 / 3
  reversePartnerOfHighProbability := 1 / 3
  forwardClockwiseStateTransitionProbability := 1 / 3
  forwardCounterclockwiseStateTransitionProbability := 1 / 3
  forwardStationaryStateTransitionProbability := 1 / 3
  reverseClockwiseStateTransitionProbability := 1 / 3
  reverseCounterclockwiseStateTransitionProbability := 1 / 3
  reverseStationaryStateTransitionProbability := 1 / 3
  stationaryStatePopulationValue := 1 / 3
  drivenTransitionBathHeatValue := 0
  lowWork := -Real.log 2
  highWork := Real.log 2
  lowBoltzmannWeight := 2
  highBoltzmannWeight := 1 / 2
  freeEnergyDifference := 0
  exponentialWorkAverage := 1
  meanWork := Real.log 2 / 3
  lowEntropyProduction := -Real.log 2
  highEntropyProduction := Real.log 2
  fullPartitionRatio := 1
  subsystemPartitionRatio := 1
  finiteClassicalSystem := true
  finiteDurationSwitching := true
  canonicalForwardInitial := true
  canonicalReverseInitial := false
  equilibriumEndpointReferences := true
  reverseProtocolDistinct := false
  forwardReverseEndpointExchange := false
  reversePathSupportMatched := false
  reversePathInvolution := false
  heatOddUnderReversal := false
  systemInformationContributionRetained := false
  bathEntropyContributionRetained := false
  entropyProductionOddUnderReversal := false
  negativeDissipationTrajectoriesPresent := true
  isolatedSubsystemHamiltonianEvolution := true
  fullSystemReservoirHamiltonianEvolution := false
  liouvilleVolumeTransportRetained := true
  workEqualsDrivenTotalEnergyChange := true
  physicalHeatReservoirPresent := false
  fullSystemReservoirCanonical := false
  physicalReservoirLargeEnough := false
  subsystemReservoirCouplingSufficientlyWeak := false
  fullPartitionRatioIdentityExact := true
  subsystemFreeEnergyIdentificationEstablished := true
  thermostatExtendedCanonicalPreparation := false
  thermostatPhaseSpaceCompressibilityRetained := false
  thermostatWeakCouplingRequired := false
  stochasticMarkovDynamics := false
  ergodicDynamics := false
  microscopicPathReversibility := false
  instantaneousDetailedBalanceDuringDriving := false
  cyclicNonequilibriumSteadyState := false
  timeSymmetricSteadyDriving := false
  systemInformationSubextensiveAtLongTime := false
  finiteTimeHeatOnlyRelationExact := false
  longTimeHeatApproximationControlled := false
  workDistributionAssumedGaussian := false
  finiteSampleFreeEnergyEstimateAlwaysExact := false
  secondLawAssertedTrajectoryByTrajectory := false
  arbitraryInitialPreparationAdmitted := false
  quantumGeneralizationEstablished := false

def physicalJarzynskiWeakReservoirWorkReadout :=
  { physicalJarzynskiIsolatedWorkReadout with
    mechanism := .weakPhysicalReservoirHamiltonian
    isolatedSubsystemHamiltonianEvolution := false
    fullSystemReservoirHamiltonianEvolution := true
    physicalHeatReservoirPresent := true
    fullSystemReservoirCanonical := true
    physicalReservoirLargeEnough := true
    subsystemReservoirCouplingSufficientlyWeak := true }

def physicalJarzynskiThermostatWorkReadout :=
  { physicalJarzynskiIsolatedWorkReadout with
    mechanism := .extendedNoseHooverThermostat
    isolatedSubsystemHamiltonianEvolution := false
    liouvilleVolumeTransportRetained := false
    thermostatExtendedCanonicalPreparation := true
    thermostatPhaseSpaceCompressibilityRetained := true }

def physicalCrooksEquilibriumWorkReadout :=
  { physicalJarzynskiIsolatedWorkReadout with
    source := .crooks1999ForwardReverseFluctuation
    mechanism := .markovianEquilibriumForwardReverse
    canonicalReverseInitial := true
    reverseProtocolDistinct := true
    forwardReverseEndpointExchange := true
    reversePathSupportMatched := true
    reversePathInvolution := true
    heatOddUnderReversal := true
    forwardClockwiseStateTransitionProbability := 1 / 2
    forwardCounterclockwiseStateTransitionProbability := 1 / 6
    reverseClockwiseStateTransitionProbability := 1 / 6
    reverseCounterclockwiseStateTransitionProbability := 1 / 2
    systemInformationContributionRetained := true
    bathEntropyContributionRetained := true
    entropyProductionOddUnderReversal := true
    isolatedSubsystemHamiltonianEvolution := false
    liouvilleVolumeTransportRetained := false
    physicalHeatReservoirPresent := true
    stochasticMarkovDynamics := true
    ergodicDynamics := true
    microscopicPathReversibility := true }

def physicalSteadyStateFluctuationContext :
    NonequilibriumWorkIdentityContext
      PhysicalWorkProcess PhysicalWorkRealization :=
  { physicalFluctuatingWorkContext with
    canonicalInitialPreparation := fun _ => False
    equilibriumReferenceFreeEnergies := fun _ => False }

def physicalSteadyStateFluctuationModel :
    NonequilibriumWorkCalculationModel
      PhysicalWorkProcess PhysicalWorkRealization :=
  physicalSteadyStateFluctuationContext.selectedModel

def physicalCrooksSymmetricSteadyStateReadout :=
  { physicalCrooksEquilibriumWorkReadout with
    mechanism := .symmetricNonequilibriumSteadyState
    model := physicalSteadyStateFluctuationModel
    switchingDuration := 100
    canonicalForwardInitial := false
    canonicalReverseInitial := false
    equilibriumEndpointReferences := false
    reverseProtocolDistinct := false
    cyclicNonequilibriumSteadyState := true
    timeSymmetricSteadyDriving := true
    systemInformationSubextensiveAtLongTime := true
    longTimeHeatApproximationControlled := true }

def PhysicalTwoTrajectoryWorkStatisticsAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  0 < readout.inverseTemperature ∧
    0 < readout.forwardLowWorkProbability ∧
      0 < readout.forwardHighWorkProbability ∧
        readout.forwardLowWorkProbability +
            readout.forwardHighWorkProbability = 1 ∧
          readout.reversePartnerOfLowProbability +
              readout.reversePartnerOfHighProbability = 1 ∧
            readout.model.inverseTemperature =
                readout.inverseTemperature ∧
              readout.lowWork =
                  readout.model.work readout.model.process
                    .hamiltonianTrajectory ∧
                readout.highWork =
                    readout.model.work readout.model.process .reversePath ∧
                  readout.freeEnergyDifference =
                      readout.model.freeEnergyDifference
                        readout.model.process ∧
                    readout.lowBoltzmannWeight =
                        Real.exp
                          (-readout.inverseTemperature * readout.lowWork) ∧
                      readout.highBoltzmannWeight =
                          Real.exp
                            (-readout.inverseTemperature * readout.highWork) ∧
                        readout.exponentialWorkAverage =
                            readout.forwardLowWorkProbability *
                                readout.lowBoltzmannWeight +
                              readout.forwardHighWorkProbability *
                                readout.highBoltzmannWeight ∧
                          readout.exponentialWorkAverage =
                              Real.exp
                                (-readout.inverseTemperature *
                                  readout.freeEnergyDifference) ∧
                            readout.meanWork =
                                readout.forwardLowWorkProbability *
                                    readout.lowWork +
                                  readout.forwardHighWorkProbability *
                                    readout.highWork ∧
                              readout.model.meanWork readout.model.process =
                                  readout.meanWork ∧
                                readout.lowWork <
                                    readout.freeEnergyDifference ∧
                                  readout.freeEnergyDifference <
                                      readout.highWork ∧
                                    readout.freeEnergyDifference <
                                        readout.meanWork ∧
                                      readout.negativeDissipationTrajectoriesPresent =
                                        true

def PhysicalEstablishedFiniteTimeWorkIdentityAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalTwoTrajectoryWorkStatisticsAt readout ∧
    readout.model.NonvacuousNonequilibriumWorkIdentityAndBoundAt ∧
      readout.finiteClassicalSystem = true ∧
        readout.finiteDurationSwitching = true ∧
          0 < readout.switchingDuration ∧
            readout.canonicalForwardInitial = true ∧
              readout.equilibriumEndpointReferences = true ∧
                readout.subsystemFreeEnergyIdentificationEstablished = true ∧
                  readout.secondLawAssertedTrajectoryByTrajectory = false ∧
                    readout.finiteSampleFreeEnergyEstimateAlwaysExact = false ∧
                      readout.arbitraryInitialPreparationAdmitted = false ∧
                        readout.quantumGeneralizationEstablished = false

def PhysicalJarzynskiIsolatedHamiltonianAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalEstablishedFiniteTimeWorkIdentityAt readout ∧
    readout.source = .jarzynski1997HamiltonianSwitching ∧
      readout.mechanism = .isolatedHamiltonianLiouville ∧
        readout.isolatedSubsystemHamiltonianEvolution = true ∧
          readout.liouvilleVolumeTransportRetained = true ∧
            readout.workEqualsDrivenTotalEnergyChange = true ∧
              readout.physicalHeatReservoirPresent = false

def PhysicalFullReservoirPartitionRatioAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  readout.source = .jarzynski1997HamiltonianSwitching ∧
    readout.mechanism = .weakPhysicalReservoirHamiltonian ∧
      readout.fullSystemReservoirHamiltonianEvolution = true ∧
        readout.physicalHeatReservoirPresent = true ∧
          readout.fullSystemReservoirCanonical = true ∧
            readout.liouvilleVolumeTransportRetained = true ∧
              readout.workEqualsDrivenTotalEnergyChange = true ∧
                readout.fullPartitionRatioIdentityExact = true ∧
                  readout.exponentialWorkAverage =
                    readout.fullPartitionRatio

def PhysicalJarzynskiWeakReservoirAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalEstablishedFiniteTimeWorkIdentityAt readout ∧
    PhysicalFullReservoirPartitionRatioAt readout ∧
      readout.physicalReservoirLargeEnough = true ∧
        readout.subsystemReservoirCouplingSufficientlyWeak = true ∧
          readout.subsystemPartitionRatio = readout.fullPartitionRatio ∧
            readout.subsystemFreeEnergyIdentificationEstablished = true

def PhysicalJarzynskiThermostatAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalEstablishedFiniteTimeWorkIdentityAt readout ∧
    readout.source = .jarzynski1997HamiltonianSwitching ∧
      readout.mechanism = .extendedNoseHooverThermostat ∧
        readout.physicalHeatReservoirPresent = false ∧
          readout.thermostatExtendedCanonicalPreparation = true ∧
            readout.thermostatPhaseSpaceCompressibilityRetained = true ∧
              readout.thermostatWeakCouplingRequired = false

def PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  0 < readout.forwardClockwiseStateTransitionProbability ∧
    0 < readout.forwardCounterclockwiseStateTransitionProbability ∧
      0 < readout.forwardStationaryStateTransitionProbability ∧
        readout.forwardClockwiseStateTransitionProbability +
            readout.forwardCounterclockwiseStateTransitionProbability +
              readout.forwardStationaryStateTransitionProbability = 1 ∧
          0 < readout.reverseClockwiseStateTransitionProbability ∧
            0 < readout.reverseCounterclockwiseStateTransitionProbability ∧
              0 < readout.reverseStationaryStateTransitionProbability ∧
                readout.reverseClockwiseStateTransitionProbability +
                    readout.reverseCounterclockwiseStateTransitionProbability +
                      readout.reverseStationaryStateTransitionProbability = 1 ∧
                  0 < readout.stationaryStatePopulationValue ∧
                    3 * readout.stationaryStatePopulationValue = 1

def PhysicalCrooksReversedProtocolPathProbabilityAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  readout.forwardClockwiseStateTransitionProbability =
      Real.exp
          (-readout.inverseTemperature *
            readout.drivenTransitionBathHeatValue) *
        readout.reverseCounterclockwiseStateTransitionProbability ∧
    readout.forwardCounterclockwiseStateTransitionProbability =
      Real.exp
          (-readout.inverseTemperature *
            readout.drivenTransitionBathHeatValue) *
        readout.reverseClockwiseStateTransitionProbability ∧
      readout.forwardStationaryStateTransitionProbability =
        Real.exp
            (-readout.inverseTemperature *
              readout.drivenTransitionBathHeatValue) *
          readout.reverseStationaryStateTransitionProbability

def PhysicalCrooksSameProtocolStateDetailedBalanceAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  readout.stationaryStatePopulationValue *
      readout.forwardClockwiseStateTransitionProbability =
    readout.stationaryStatePopulationValue *
      readout.forwardCounterclockwiseStateTransitionProbability

def PhysicalCrooksStateDetailedBalanceReportAccurateAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  readout.instantaneousDetailedBalanceDuringDriving = true ↔
    PhysicalCrooksSameProtocolStateDetailedBalanceAt readout

def physicalCrooksSelectedClockwiseProbabilityCurrent
    (readout : PhysicalNonequilibriumWorkReadout) : Real :=
  readout.stationaryStatePopulationValue *
      readout.forwardClockwiseStateTransitionProbability -
    readout.stationaryStatePopulationValue *
      readout.forwardCounterclockwiseStateTransitionProbability

def PhysicalCrooksFiniteTimePathFluctuationAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalTwoTrajectoryWorkStatisticsAt readout ∧
    readout.source = .crooks1999ForwardReverseFluctuation ∧
      readout.stochasticMarkovDynamics = true ∧
        readout.ergodicDynamics = true ∧
          readout.microscopicPathReversibility = true ∧
            readout.reversePathSupportMatched = true ∧
              readout.reversePathInvolution = true ∧
                readout.heatOddUnderReversal = true ∧
                  readout.systemInformationContributionRetained = true ∧
                    readout.bathEntropyContributionRetained = true ∧
                      readout.entropyProductionOddUnderReversal = true ∧
                        readout.lowEntropyProduction =
                            readout.inverseTemperature *
                              (readout.lowWork -
                                readout.freeEnergyDifference) ∧
                          readout.highEntropyProduction =
                              readout.inverseTemperature *
                                (readout.highWork -
                                  readout.freeEnergyDifference) ∧
                            readout.forwardLowWorkProbability /
                                readout.reversePartnerOfLowProbability =
                                  Real.exp
                                    readout.lowEntropyProduction ∧
                              readout.forwardHighWorkProbability /
                                  readout.reversePartnerOfHighProbability =
                                    Real.exp
                                      readout.highEntropyProduction

def PhysicalCrooksEquilibriumForwardReverseAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalCrooksFiniteTimePathFluctuationAt readout ∧
    PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt readout ∧
      PhysicalCrooksReversedProtocolPathProbabilityAt readout ∧
        PhysicalCrooksStateDetailedBalanceReportAccurateAt readout ∧
          PhysicalEstablishedFiniteTimeWorkIdentityAt readout ∧
            readout.mechanism = .markovianEquilibriumForwardReverse ∧
              readout.canonicalForwardInitial = true ∧
                readout.canonicalReverseInitial = true ∧
                  readout.equilibriumEndpointReferences = true ∧
                    readout.reverseProtocolDistinct = true ∧
                      readout.forwardReverseEndpointExchange = true ∧
                        readout.cyclicNonequilibriumSteadyState = false

def PhysicalCrooksSymmetricSteadyStateAt
    (readout : PhysicalNonequilibriumWorkReadout) : Prop :=
  PhysicalCrooksFiniteTimePathFluctuationAt readout ∧
    readout.mechanism = .symmetricNonequilibriumSteadyState ∧
      readout.canonicalForwardInitial = false ∧
        readout.canonicalReverseInitial = false ∧
          readout.equilibriumEndpointReferences = false ∧
            readout.reverseProtocolDistinct = false ∧
              readout.cyclicNonequilibriumSteadyState = true ∧
                readout.timeSymmetricSteadyDriving = true ∧
                  readout.systemInformationSubextensiveAtLongTime = true ∧
                    readout.finiteTimeHeatOnlyRelationExact = false ∧
                      readout.relaxationTime < readout.switchingDuration ∧
                        readout.longTimeHeatApproximationControlled = true

def physicalNoncanonicalFiniteTimeWorkControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    canonicalForwardInitial := false }
def physicalNegativeWorkErasedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    negativeDissipationTrajectoriesPresent := false }
def physicalPathwiseSecondLawClaimedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    secondLawAssertedTrajectoryByTrajectory := true }
def physicalUnnormalizedWorkEnsembleControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    forwardLowWorkProbability := 1 / 2 }
def physicalWrongMeanWorkControl :=
  { physicalJarzynskiIsolatedWorkReadout with meanWork := 0 }
def physicalLiouvilleTransportErasedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    liouvilleVolumeTransportRetained := false }
def physicalTrajectoryEnergyBalanceErasedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    workEqualsDrivenTotalEnergyChange := false }
def physicalStronglyCoupledReservoirControl :=
  { physicalJarzynskiWeakReservoirWorkReadout with
    subsystemReservoirCouplingSufficientlyWeak := false
    subsystemFreeEnergyIdentificationEstablished := false }
def physicalUndersizedReservoirControl :=
  { physicalJarzynskiWeakReservoirWorkReadout with
    physicalReservoirLargeEnough := false }
def physicalFullPartitionIdentityErasedControl :=
  { physicalJarzynskiWeakReservoirWorkReadout with
    fullPartitionRatioIdentityExact := false }
def physicalThermostatCompressibilityErasedControl :=
  { physicalJarzynskiThermostatWorkReadout with
    thermostatPhaseSpaceCompressibilityRetained := false }
def physicalThermostatWeakCouplingForcedControl :=
  { physicalJarzynskiThermostatWorkReadout with
    thermostatWeakCouplingRequired := true }
def physicalCrooksMicroscopicReversibilityErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    microscopicPathReversibility := false }
def physicalCrooksDetailedBalanceConflationControl :=
  { physicalCrooksEquilibriumWorkReadout with
    instantaneousDetailedBalanceDuringDriving := true }
def physicalCrooksBalancedDetailedBalanceControl :=
  { physicalCrooksEquilibriumWorkReadout with
    forwardClockwiseStateTransitionProbability := 1 / 3
    forwardCounterclockwiseStateTransitionProbability := 1 / 3
    reverseClockwiseStateTransitionProbability := 1 / 3
    reverseCounterclockwiseStateTransitionProbability := 1 / 3
    instantaneousDetailedBalanceDuringDriving := true }
def physicalCrooksUnnormalizedDrivenTransitionControl :=
  { physicalCrooksEquilibriumWorkReadout with
    forwardClockwiseStateTransitionProbability := 2 / 3
    reverseCounterclockwiseStateTransitionProbability := 2 / 3 }
def physicalCrooksReverseTransitionSupportErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    reverseCounterclockwiseStateTransitionProbability := 0
    reverseStationaryStateTransitionProbability := 5 / 6 }
def physicalCrooksSameProtocolTransitionSubstitutionControl :=
  { physicalCrooksEquilibriumWorkReadout with
    reverseClockwiseStateTransitionProbability := 1 / 2
    reverseCounterclockwiseStateTransitionProbability := 1 / 6 }
def physicalCrooksReverseEndpointErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    forwardReverseEndpointExchange := false }
def physicalCrooksReverseSupportErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    reversePathSupportMatched := false }
def physicalCrooksInformationEntropyErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    systemInformationContributionRetained := false }
def physicalCrooksBathEntropyErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    bathEntropyContributionRetained := false }
def physicalCrooksEntropyOddnessErasedControl :=
  { physicalCrooksEquilibriumWorkReadout with
    entropyProductionOddUnderReversal := false }
def physicalCrooksSteadyTimeSymmetryErasedControl :=
  { physicalCrooksSymmetricSteadyStateReadout with
    timeSymmetricSteadyDriving := false }
def physicalCrooksFiniteTimeHeatClaimedExactControl :=
  { physicalCrooksSymmetricSteadyStateReadout with
    finiteTimeHeatOnlyRelationExact := true }
def physicalCrooksShortTimeHeatClaimedControl :=
  { physicalCrooksSymmetricSteadyStateReadout with
    switchingDuration := 1 }
def physicalFiniteSampleExactFreeEnergyClaimedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    finiteSampleFreeEnergyEstimateAlwaysExact := true }
def physicalArbitraryInitialEnsembleClaimedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    arbitraryInitialPreparationAdmitted := true }
def physicalQuantumWorkExtensionClaimedControl :=
  { physicalJarzynskiIsolatedWorkReadout with
    quantumGeneralizationEstablished := true }

def physicalNonequilibriumWorkPossibility :
    PossibilityStatusContext
      PhysicalNonequilibriumWorkScopeClaim PhysicalNonequilibriumWorkSource where
  consideredPossibleAt := fun _ _ => True

def physicalNonequilibriumWorkEstablishment :
    EstablishmentStatusContext
      PhysicalNonequilibriumWorkScopeClaim PhysicalNonequilibriumWorkSource where
  establishedAt := fun claim source =>
    (claim = .canonicalFiniteTimeExponentialWorkIdentity ∧
        source = .jarzynski1997HamiltonianSwitching) ∨
      (claim = .finiteTimeForwardReverseEntropyFluctuation ∧
        source = .crooks1999ForwardReverseFluctuation) ∨
        (claim = .weakReservoirSubsystemFreeEnergyIdentification ∧
          source = .jarzynski1997HamiltonianSwitching) ∨
          (claim = .longTimeSteadyStateHeatApproximation ∧
            source = .crooks1999ForwardReverseFluctuation)

private theorem physical_two_trajectory_work_statistics_are_nonvacuous :
    PhysicalTwoTrajectoryWorkStatisticsAt
      physicalJarzynskiIsolatedWorkReadout := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [PhysicalTwoTrajectoryWorkStatisticsAt,
    physicalJarzynskiIsolatedWorkReadout,
    physicalFluctuatingWorkModel, physicalFluctuatingWorkContext,
    physicalHamiltonianWorkContext, selectedModel, modelAt,
    physical_fluctuating_work_positive_weight,
    physical_fluctuating_work_negative_weight]
  exact ⟨rfl, rfl, by ring, positiveLog⟩

private theorem physical_steady_state_work_statistics_are_nonvacuous :
    PhysicalTwoTrajectoryWorkStatisticsAt
      physicalCrooksSymmetricSteadyStateReadout := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [PhysicalTwoTrajectoryWorkStatisticsAt,
    physicalCrooksSymmetricSteadyStateReadout,
    physicalCrooksEquilibriumWorkReadout,
    physicalJarzynskiIsolatedWorkReadout,
    physicalSteadyStateFluctuationModel,
    physicalSteadyStateFluctuationContext,
    physicalFluctuatingWorkContext,
    physicalHamiltonianWorkContext, selectedModel, modelAt,
    physical_fluctuating_work_positive_weight,
    physical_fluctuating_work_negative_weight]
  exact ⟨rfl, rfl, by ring, positiveLog⟩

theorem physical_jarzynski_isolated_fluctuating_work_is_nonvacuous :
    PhysicalJarzynskiIsolatedHamiltonianAt
      physicalJarzynskiIsolatedWorkReadout := by
  refine ⟨⟨physical_two_trajectory_work_statistics_are_nonvacuous,
    physical_fluctuating_work_model_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalJarzynskiIsolatedWorkReadout]

theorem physical_jarzynski_weak_reservoir_fluctuating_work_is_nonvacuous :
    PhysicalJarzynskiWeakReservoirAt
      physicalJarzynskiWeakReservoirWorkReadout := by
  have statistics :
      PhysicalTwoTrajectoryWorkStatisticsAt
        physicalJarzynskiWeakReservoirWorkReadout := by
    simpa [physicalJarzynskiWeakReservoirWorkReadout] using
      physical_two_trajectory_work_statistics_are_nonvacuous
  refine ⟨⟨statistics, physical_fluctuating_work_model_is_nonvacuous,
    ?_⟩, ?_, ?_⟩
  all_goals
    norm_num [PhysicalFullReservoirPartitionRatioAt,
      physicalJarzynskiWeakReservoirWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem physical_jarzynski_thermostat_fluctuating_work_is_nonvacuous :
    PhysicalJarzynskiThermostatAt physicalJarzynskiThermostatWorkReadout := by
  have statistics :
      PhysicalTwoTrajectoryWorkStatisticsAt
        physicalJarzynskiThermostatWorkReadout := by
    simpa [physicalJarzynskiThermostatWorkReadout] using
      physical_two_trajectory_work_statistics_are_nonvacuous
  refine ⟨⟨statistics, physical_fluctuating_work_model_is_nonvacuous,
    ?_⟩, ?_⟩
  all_goals
    norm_num [physicalJarzynskiThermostatWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

private theorem physical_crooks_equilibrium_path_ratio_is_nonvacuous :
    PhysicalCrooksFiniteTimePathFluctuationAt
      physicalCrooksEquilibriumWorkReadout := by
  have statistics :
      PhysicalTwoTrajectoryWorkStatisticsAt
        physicalCrooksEquilibriumWorkReadout := by
    simpa [physicalCrooksEquilibriumWorkReadout] using
      physical_two_trajectory_work_statistics_are_nonvacuous
  refine ⟨statistics, ?_⟩
  norm_num [physicalCrooksEquilibriumWorkReadout,
    physicalJarzynskiIsolatedWorkReadout,
    physical_fluctuating_work_positive_weight,
    physical_fluctuating_work_negative_weight]
  rfl

theorem physical_crooks_driven_transition_kernel_is_positive_and_normalized :
    PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
      physicalCrooksEquilibriumWorkReadout := by
  norm_num [PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt,
    physicalCrooksEquilibriumWorkReadout,
    physicalJarzynskiIsolatedWorkReadout]
  rfl

theorem physical_crooks_reversed_protocol_satisfies_path_probability_equations :
    PhysicalCrooksReversedProtocolPathProbabilityAt
      physicalCrooksEquilibriumWorkReadout := by
  norm_num [PhysicalCrooksReversedProtocolPathProbabilityAt,
    physicalCrooksEquilibriumWorkReadout,
    physicalJarzynskiIsolatedWorkReadout]

theorem physical_crooks_same_protocol_state_balance_report_is_accurate :
    PhysicalCrooksStateDetailedBalanceReportAccurateAt
      physicalCrooksEquilibriumWorkReadout := by
  norm_num [PhysicalCrooksStateDetailedBalanceReportAccurateAt,
    PhysicalCrooksSameProtocolStateDetailedBalanceAt,
    physicalCrooksEquilibriumWorkReadout,
    physicalJarzynskiIsolatedWorkReadout]

theorem physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous :
    PhysicalCrooksEquilibriumForwardReverseAt
      physicalCrooksEquilibriumWorkReadout := by
  have statistics :
      PhysicalTwoTrajectoryWorkStatisticsAt
        physicalCrooksEquilibriumWorkReadout := by
    simpa [physicalCrooksEquilibriumWorkReadout] using
      physical_two_trajectory_work_statistics_are_nonvacuous
  refine ⟨physical_crooks_equilibrium_path_ratio_is_nonvacuous,
    physical_crooks_driven_transition_kernel_is_positive_and_normalized,
    physical_crooks_reversed_protocol_satisfies_path_probability_equations,
    physical_crooks_same_protocol_state_balance_report_is_accurate,
    ⟨statistics, physical_fluctuating_work_model_is_nonvacuous, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem physical_crooks_balanced_forward_reverse_process_is_nonvacuous :
    PhysicalCrooksEquilibriumForwardReverseAt
      physicalCrooksBalancedDetailedBalanceControl := by
  have path :
      PhysicalCrooksFiniteTimePathFluctuationAt
        physicalCrooksBalancedDetailedBalanceControl := by
    simpa [physicalCrooksBalancedDetailedBalanceControl] using
      physical_crooks_equilibrium_path_ratio_is_nonvacuous
  have work :
      PhysicalEstablishedFiniteTimeWorkIdentityAt
        physicalCrooksBalancedDetailedBalanceControl := by
    simpa [physicalCrooksBalancedDetailedBalanceControl] using
      physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous.2.2.2.2.1
  refine ⟨path, ?_, ?_, ?_, work, ?_⟩
  · norm_num [PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt,
      physicalCrooksBalancedDetailedBalanceControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
    rfl
  · norm_num [PhysicalCrooksReversedProtocolPathProbabilityAt,
      physicalCrooksBalancedDetailedBalanceControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · norm_num [PhysicalCrooksStateDetailedBalanceReportAccurateAt,
      PhysicalCrooksSameProtocolStateDetailedBalanceAt,
      physicalCrooksBalancedDetailedBalanceControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · norm_num [physicalCrooksBalancedDetailedBalanceControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem physical_crooks_symmetric_steady_fluctuation_is_nonvacuous :
    PhysicalCrooksSymmetricSteadyStateAt
      physicalCrooksSymmetricSteadyStateReadout := by
  refine ⟨⟨physical_steady_state_work_statistics_are_nonvacuous,
    ?_⟩, ?_⟩
  all_goals
    norm_num [physicalCrooksSymmetricSteadyStateReadout,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout,
      physical_fluctuating_work_positive_weight,
      physical_fluctuating_work_negative_weight] <;>
      rfl

theorem exact_work_identity_allows_negative_trajectories_with_positive_mean :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      physicalJarzynskiIsolatedWorkReadout.lowWork <
          physicalJarzynskiIsolatedWorkReadout.freeEnergyDifference ∧
        physicalJarzynskiIsolatedWorkReadout.freeEnergyDifference <
            physicalJarzynskiIsolatedWorkReadout.meanWork ∧
          physicalJarzynskiIsolatedWorkReadout.exponentialWorkAverage = 1 ∧
            ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
                physicalNegativeWorkErasedControl ∧
              ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
                  physicalPathwiseSecondLawClaimedControl := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  refine ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    ?_, ?_, rfl, ?_, ?_⟩
  · norm_num [physicalJarzynskiIsolatedWorkReadout]
    linarith
  · norm_num [physicalJarzynskiIsolatedWorkReadout]
    exact positiveLog
  · norm_num [PhysicalEstablishedFiniteTimeWorkIdentityAt,
      PhysicalTwoTrajectoryWorkStatisticsAt,
      physicalNegativeWorkErasedControl,
      physicalJarzynskiIsolatedWorkReadout]
  · norm_num [PhysicalEstablishedFiniteTimeWorkIdentityAt,
      physicalPathwiseSecondLawClaimedControl,
      physicalJarzynskiIsolatedWorkReadout]

theorem finite_time_work_identity_requires_preparation_normalization_and_mean :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
          physicalNoncanonicalFiniteTimeWorkControl ∧
        ¬PhysicalTwoTrajectoryWorkStatisticsAt
            physicalUnnormalizedWorkEnsembleControl ∧
          ¬PhysicalTwoTrajectoryWorkStatisticsAt
              physicalWrongMeanWorkControl ∧
            ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
                physicalArbitraryInitialEnsembleClaimedControl := by
  refine ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalEstablishedFiniteTimeWorkIdentityAt,
      PhysicalTwoTrajectoryWorkStatisticsAt,
      physicalNoncanonicalFiniteTimeWorkControl,
      physicalUnnormalizedWorkEnsembleControl,
      physicalWrongMeanWorkControl,
      physicalArbitraryInitialEnsembleClaimedControl,
      physicalJarzynskiIsolatedWorkReadout]

theorem isolated_hamiltonian_route_requires_liouville_and_energy_balance :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      physicalJarzynskiIsolatedWorkReadout.physicalHeatReservoirPresent =
          false ∧
        ¬PhysicalJarzynskiIsolatedHamiltonianAt
            physicalLiouvilleTransportErasedControl ∧
          ¬PhysicalJarzynskiIsolatedHamiltonianAt
              physicalTrajectoryEnergyBalanceErasedControl := by
  refine ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalJarzynskiIsolatedHamiltonianAt,
      physicalLiouvilleTransportErasedControl,
      physicalTrajectoryEnergyBalanceErasedControl,
      physicalJarzynskiIsolatedWorkReadout]

theorem full_reservoir_partition_ratio_does_not_identify_strong_coupling_free_energy :
    PhysicalJarzynskiWeakReservoirAt
        physicalJarzynskiWeakReservoirWorkReadout ∧
      PhysicalFullReservoirPartitionRatioAt
          physicalStronglyCoupledReservoirControl ∧
        physicalStronglyCoupledReservoirControl.fullPartitionRatioIdentityExact =
            true ∧
          physicalStronglyCoupledReservoirControl.subsystemFreeEnergyIdentificationEstablished =
              false ∧
            ¬PhysicalJarzynskiWeakReservoirAt
                physicalStronglyCoupledReservoirControl := by
  refine ⟨physical_jarzynski_weak_reservoir_fluctuating_work_is_nonvacuous,
    ?_, rfl, rfl, ?_⟩
  all_goals
    norm_num [PhysicalFullReservoirPartitionRatioAt,
      PhysicalJarzynskiWeakReservoirAt,
      PhysicalEstablishedFiniteTimeWorkIdentityAt,
      physicalStronglyCoupledReservoirControl,
      physicalJarzynskiWeakReservoirWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem weak_physical_reservoir_route_requires_size_and_full_canonical_identity :
    PhysicalJarzynskiWeakReservoirAt
        physicalJarzynskiWeakReservoirWorkReadout ∧
      ¬PhysicalJarzynskiWeakReservoirAt
          physicalUndersizedReservoirControl ∧
        ¬PhysicalFullReservoirPartitionRatioAt
            physicalFullPartitionIdentityErasedControl := by
  refine ⟨physical_jarzynski_weak_reservoir_fluctuating_work_is_nonvacuous,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalJarzynskiWeakReservoirAt,
      PhysicalFullReservoirPartitionRatioAt,
      physicalUndersizedReservoirControl,
      physicalFullPartitionIdentityErasedControl,
      physicalJarzynskiWeakReservoirWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem nose_hoover_route_retains_compressibility_without_weak_coupling :
    PhysicalJarzynskiThermostatAt
        physicalJarzynskiThermostatWorkReadout ∧
      physicalJarzynskiThermostatWorkReadout.thermostatWeakCouplingRequired =
          false ∧
        physicalJarzynskiThermostatWorkReadout.physicalHeatReservoirPresent =
            false ∧
          ¬PhysicalJarzynskiThermostatAt
              physicalThermostatCompressibilityErasedControl ∧
            ¬PhysicalJarzynskiThermostatAt
                physicalThermostatWeakCouplingForcedControl := by
  refine ⟨physical_jarzynski_thermostat_fluctuating_work_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalJarzynskiThermostatAt,
      physicalThermostatCompressibilityErasedControl,
      physicalThermostatWeakCouplingForcedControl,
      physicalJarzynskiThermostatWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem jarzynski_hamiltonian_reservoir_and_thermostat_routes_are_distinct :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      PhysicalJarzynskiWeakReservoirAt
          physicalJarzynskiWeakReservoirWorkReadout ∧
        PhysicalJarzynskiThermostatAt
            physicalJarzynskiThermostatWorkReadout ∧
          physicalJarzynskiIsolatedWorkReadout.mechanism ≠
              physicalJarzynskiWeakReservoirWorkReadout.mechanism ∧
            physicalJarzynskiWeakReservoirWorkReadout.mechanism ≠
                physicalJarzynskiThermostatWorkReadout.mechanism ∧
              physicalJarzynskiIsolatedWorkReadout.mechanism ≠
                  physicalJarzynskiThermostatWorkReadout.mechanism := by
  exact ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    physical_jarzynski_weak_reservoir_fluctuating_work_is_nonvacuous,
    physical_jarzynski_thermostat_fluctuating_work_is_nonvacuous,
    by decide, by decide, by decide⟩

theorem crooks_path_reversibility_does_not_require_driven_detailed_balance :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      physicalCrooksEquilibriumWorkReadout.microscopicPathReversibility =
          true ∧
        physicalCrooksEquilibriumWorkReadout.instantaneousDetailedBalanceDuringDriving =
            false ∧
          ¬PhysicalCrooksFiniteTimePathFluctuationAt
              physicalCrooksMicroscopicReversibilityErasedControl ∧
            ¬PhysicalCrooksEquilibriumForwardReverseAt
                physicalCrooksDetailedBalanceConflationControl := by
  refine ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCrooksEquilibriumForwardReverseAt,
      PhysicalCrooksFiniteTimePathFluctuationAt,
      PhysicalCrooksStateDetailedBalanceReportAccurateAt,
      PhysicalCrooksSameProtocolStateDetailedBalanceAt,
      physicalCrooksMicroscopicReversibilityErasedControl,
      physicalCrooksDetailedBalanceConflationControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_driven_path_reversal_retains_normalized_stationary_circulation :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
          physicalCrooksEquilibriumWorkReadout ∧
        PhysicalCrooksReversedProtocolPathProbabilityAt
            physicalCrooksEquilibriumWorkReadout ∧
          physicalCrooksEquilibriumWorkReadout.forwardClockwiseStateTransitionProbability =
                (1 / 2 : Real) ∧
            physicalCrooksEquilibriumWorkReadout.forwardCounterclockwiseStateTransitionProbability =
                  (1 / 6 : Real) ∧
              physicalCrooksEquilibriumWorkReadout.reverseCounterclockwiseStateTransitionProbability =
                    (1 / 2 : Real) ∧
                physicalCrooksSelectedClockwiseProbabilityCurrent
                    physicalCrooksEquilibriumWorkReadout =
                      (1 / 9 : Real) ∧
                  0 <
                    physicalCrooksSelectedClockwiseProbabilityCurrent
                      physicalCrooksEquilibriumWorkReadout ∧
                    ¬PhysicalCrooksSameProtocolStateDetailedBalanceAt
                      physicalCrooksEquilibriumWorkReadout := by
  refine ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    physical_crooks_driven_transition_kernel_is_positive_and_normalized,
    physical_crooks_reversed_protocol_satisfies_path_probability_equations,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [physicalCrooksSelectedClockwiseProbabilityCurrent,
      PhysicalCrooksSameProtocolStateDetailedBalanceAt,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_microscopic_path_reversibility_allows_detailed_balance :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksBalancedDetailedBalanceControl ∧
      PhysicalCrooksReversedProtocolPathProbabilityAt
          physicalCrooksBalancedDetailedBalanceControl ∧
        PhysicalCrooksSameProtocolStateDetailedBalanceAt
            physicalCrooksBalancedDetailedBalanceControl ∧
          physicalCrooksSelectedClockwiseProbabilityCurrent
              physicalCrooksBalancedDetailedBalanceControl = 0 := by
  refine ⟨physical_crooks_balanced_forward_reverse_process_is_nonvacuous,
    physical_crooks_balanced_forward_reverse_process_is_nonvacuous.2.2.1,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalCrooksSameProtocolStateDetailedBalanceAt,
      physicalCrooksSelectedClockwiseProbabilityCurrent,
      physicalCrooksBalancedDetailedBalanceControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_reversed_path_equations_do_not_supply_kernel_normalization :
    PhysicalCrooksReversedProtocolPathProbabilityAt
        physicalCrooksUnnormalizedDrivenTransitionControl ∧
      ¬PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
        physicalCrooksUnnormalizedDrivenTransitionControl := by
  constructor
  · norm_num [PhysicalCrooksReversedProtocolPathProbabilityAt,
      physicalCrooksUnnormalizedDrivenTransitionControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · intro normalized
    have row := normalized.2.2.2.1
    norm_num [physicalCrooksUnnormalizedDrivenTransitionControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] at row

theorem crooks_reversed_protocol_and_positive_support_are_independent :
    ¬PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
        physicalCrooksReverseTransitionSupportErasedControl ∧
      ¬PhysicalCrooksReversedProtocolPathProbabilityAt
          physicalCrooksReverseTransitionSupportErasedControl ∧
        PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt
            physicalCrooksSameProtocolTransitionSubstitutionControl ∧
          ¬PhysicalCrooksReversedProtocolPathProbabilityAt
            physicalCrooksSameProtocolTransitionSubstitutionControl := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro positive
    have support := positive.2.2.2.2.2.1
    norm_num [physicalCrooksReverseTransitionSupportErasedControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] at support
  · intro reversal
    have wrong := reversal.1
    norm_num [physicalCrooksReverseTransitionSupportErasedControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] at wrong
  · norm_num [PhysicalCrooksPositiveNormalizedDrivenTransitionKernelAt,
      physicalCrooksSameProtocolTransitionSubstitutionControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
    rfl
  · intro reversal
    have wrong := reversal.1
    norm_num [physicalCrooksSameProtocolTransitionSubstitutionControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] at wrong

theorem crooks_boolean_balance_report_cannot_override_transition_probabilities :
    PhysicalCrooksFiniteTimePathFluctuationAt
        physicalCrooksDetailedBalanceConflationControl ∧
      ¬PhysicalCrooksStateDetailedBalanceReportAccurateAt
          physicalCrooksDetailedBalanceConflationControl ∧
        ¬PhysicalCrooksEquilibriumForwardReverseAt
          physicalCrooksDetailedBalanceConflationControl := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [physicalCrooksDetailedBalanceConflationControl] using
      physical_crooks_equilibrium_path_ratio_is_nonvacuous
  · norm_num [PhysicalCrooksStateDetailedBalanceReportAccurateAt,
      PhysicalCrooksSameProtocolStateDetailedBalanceAt,
      physicalCrooksDetailedBalanceConflationControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · exact
      crooks_path_reversibility_does_not_require_driven_detailed_balance.2.2.2.2

theorem crooks_reverse_equilibrium_and_path_support_are_not_optional :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      physicalCrooksEquilibriumWorkReadout.reverseProtocolDistinct = true ∧
        physicalCrooksEquilibriumWorkReadout.forwardReverseEndpointExchange =
            true ∧
          ¬PhysicalCrooksEquilibriumForwardReverseAt
              physicalCrooksReverseEndpointErasedControl ∧
            ¬PhysicalCrooksFiniteTimePathFluctuationAt
                physicalCrooksReverseSupportErasedControl := by
  refine ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCrooksEquilibriumForwardReverseAt,
      PhysicalCrooksFiniteTimePathFluctuationAt,
      physicalCrooksReverseEndpointErasedControl,
      physicalCrooksReverseSupportErasedControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_entropy_retains_system_information_bath_and_reversal_oddness :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      physicalCrooksEquilibriumWorkReadout.systemInformationContributionRetained =
          true ∧
        physicalCrooksEquilibriumWorkReadout.bathEntropyContributionRetained =
            true ∧
          ¬PhysicalCrooksFiniteTimePathFluctuationAt
              physicalCrooksInformationEntropyErasedControl ∧
            ¬PhysicalCrooksFiniteTimePathFluctuationAt
                physicalCrooksBathEntropyErasedControl ∧
              ¬PhysicalCrooksFiniteTimePathFluctuationAt
                  physicalCrooksEntropyOddnessErasedControl := by
  refine ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCrooksFiniteTimePathFluctuationAt,
      physicalCrooksInformationEntropyErasedControl,
      physicalCrooksBathEntropyErasedControl,
      physicalCrooksEntropyOddnessErasedControl,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_forward_reverse_ratios_distinguish_negative_and_positive_work :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      physicalCrooksEquilibriumWorkReadout.forwardLowWorkProbability /
          physicalCrooksEquilibriumWorkReadout.reversePartnerOfLowProbability =
            (1 / 2 : Real) ∧
        physicalCrooksEquilibriumWorkReadout.forwardHighWorkProbability /
            physicalCrooksEquilibriumWorkReadout.reversePartnerOfHighProbability =
              2 ∧
          physicalCrooksEquilibriumWorkReadout.lowEntropyProduction < 0 ∧
            0 < physicalCrooksEquilibriumWorkReadout.highEntropyProduction := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  refine ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  · norm_num [physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · norm_num [physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
    rfl
  · simpa [physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] using
        (neg_lt_zero.mpr positiveLog)
  · simpa [physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout] using positiveLog

theorem symmetric_steady_entropy_relation_does_not_make_finite_time_heat_exact :
    PhysicalCrooksSymmetricSteadyStateAt
        physicalCrooksSymmetricSteadyStateReadout ∧
      physicalCrooksSymmetricSteadyStateReadout.finiteTimeHeatOnlyRelationExact =
          false ∧
        physicalCrooksSymmetricSteadyStateReadout.longTimeHeatApproximationControlled =
            true ∧
          ¬PhysicalCrooksSymmetricSteadyStateAt
              physicalCrooksSteadyTimeSymmetryErasedControl ∧
            ¬PhysicalCrooksSymmetricSteadyStateAt
                physicalCrooksFiniteTimeHeatClaimedExactControl ∧
              ¬PhysicalCrooksSymmetricSteadyStateAt
                  physicalCrooksShortTimeHeatClaimedControl := by
  refine ⟨physical_crooks_symmetric_steady_fluctuation_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCrooksSymmetricSteadyStateAt,
      physicalCrooksSteadyTimeSymmetryErasedControl,
      physicalCrooksFiniteTimeHeatClaimedExactControl,
      physicalCrooksShortTimeHeatClaimedControl,
      physicalCrooksSymmetricSteadyStateReadout,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]

theorem crooks_steady_state_is_not_a_canonical_jarzynski_work_preparation :
    PhysicalCrooksSymmetricSteadyStateAt
        physicalCrooksSymmetricSteadyStateReadout ∧
      ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
          physicalCrooksSymmetricSteadyStateReadout ∧
        ¬physicalSteadyStateFluctuationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt := by
  refine ⟨physical_crooks_symmetric_steady_fluctuation_is_nonvacuous,
    ?_, ?_⟩
  all_goals
    simp [PhysicalEstablishedFiniteTimeWorkIdentityAt,
      NonequilibriumWorkCalculationModel.NonvacuousNonequilibriumWorkIdentityAndBoundAt,
      physicalCrooksSymmetricSteadyStateReadout,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout,
      physicalSteadyStateFluctuationModel,
      physicalSteadyStateFluctuationContext,
      selectedModel, modelAt]

theorem crooks_equilibrium_switching_and_symmetric_steady_state_are_distinct :
    PhysicalCrooksEquilibriumForwardReverseAt
        physicalCrooksEquilibriumWorkReadout ∧
      PhysicalCrooksSymmetricSteadyStateAt
          physicalCrooksSymmetricSteadyStateReadout ∧
        physicalCrooksEquilibriumWorkReadout.mechanism ≠
            physicalCrooksSymmetricSteadyStateReadout.mechanism ∧
          physicalCrooksEquilibriumWorkReadout.reverseProtocolDistinct =
              true ∧
            physicalCrooksSymmetricSteadyStateReadout.reverseProtocolDistinct =
                false := by
  exact ⟨physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    physical_crooks_symmetric_steady_fluctuation_is_nonvacuous,
    by decide, rfl, rfl⟩

theorem finite_time_work_identity_does_not_establish_finite_sample_or_quantum_claims :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
          physicalFiniteSampleExactFreeEnergyClaimedControl ∧
        ¬PhysicalEstablishedFiniteTimeWorkIdentityAt
            physicalQuantumWorkExtensionClaimedControl := by
  refine ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalEstablishedFiniteTimeWorkIdentityAt,
      physicalFiniteSampleExactFreeEnergyClaimedControl,
      physicalQuantumWorkExtensionClaimedControl,
      physicalJarzynskiIsolatedWorkReadout]

theorem nonequilibrium_work_source_overclaims_remain_epistemically_open :
    physicalNonequilibriumWorkPossibility.TentativeAt
        physicalNonequilibriumWorkEstablishment
          .pathwiseSecondLawWithoutNegativeWork
            .jarzynski1997HamiltonianSwitching ∧
      physicalNonequilibriumWorkPossibility.TentativeAt
          physicalNonequilibriumWorkEstablishment
            .strongCouplingSubsystemFreeEnergyIdentity
              .jarzynski1997HamiltonianSwitching ∧
        physicalNonequilibriumWorkPossibility.TentativeAt
            physicalNonequilibriumWorkEstablishment
              .microscopicReversibilityIsInstantaneousDetailedBalance
                .crooks1999ForwardReverseFluctuation ∧
          physicalNonequilibriumWorkPossibility.TentativeAt
              physicalNonequilibriumWorkEstablishment
                .exactFiniteTimeHeatOnlyFluctuationRelation
                  .crooks1999ForwardReverseFluctuation ∧
            physicalNonequilibriumWorkPossibility.TentativeAt
                physicalNonequilibriumWorkEstablishment
                  .universallyGaussianWorkDistribution
                    .crooks1999ForwardReverseFluctuation ∧
              physicalNonequilibriumWorkPossibility.TentativeAt
                  physicalNonequilibriumWorkEstablishment
                    .exactFreeEnergyFromEveryFiniteSample
                      .jarzynski1997HamiltonianSwitching ∧
                physicalNonequilibriumWorkPossibility.TentativeAt
                    physicalNonequilibriumWorkEstablishment
                      .jarzynskiIdentityForArbitraryInitialPreparation
                        .jarzynski1997HamiltonianSwitching ∧
                  physicalNonequilibriumWorkPossibility.TentativeAt
                      physicalNonequilibriumWorkEstablishment
                        .unrestrictedQuantumGeneralization
                          .jarzynski1997HamiltonianSwitching := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNonequilibriumWorkPossibility,
    physicalNonequilibriumWorkEstablishment]

theorem
    nonequilibrium_work_distinguishes_fluctuating_hamiltonian_reservoir_thermostat_reverse_paths_and_steady_scope :
    PhysicalJarzynskiIsolatedHamiltonianAt
        physicalJarzynskiIsolatedWorkReadout ∧
      PhysicalJarzynskiWeakReservoirAt
          physicalJarzynskiWeakReservoirWorkReadout ∧
        PhysicalJarzynskiThermostatAt
            physicalJarzynskiThermostatWorkReadout ∧
          PhysicalCrooksEquilibriumForwardReverseAt
              physicalCrooksEquilibriumWorkReadout ∧
            PhysicalCrooksSymmetricSteadyStateAt
                physicalCrooksSymmetricSteadyStateReadout ∧
              physicalJarzynskiIsolatedWorkReadout.lowWork <
                  physicalJarzynskiIsolatedWorkReadout.freeEnergyDifference ∧
                physicalJarzynskiIsolatedWorkReadout.freeEnergyDifference <
                    physicalJarzynskiIsolatedWorkReadout.meanWork ∧
                  physicalCrooksEquilibriumWorkReadout.instantaneousDetailedBalanceDuringDriving =
                      false ∧
                    physicalCrooksSymmetricSteadyStateReadout.finiteTimeHeatOnlyRelationExact =
                        false := by
  have positiveLog : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  refine ⟨physical_jarzynski_isolated_fluctuating_work_is_nonvacuous,
    physical_jarzynski_weak_reservoir_fluctuating_work_is_nonvacuous,
    physical_jarzynski_thermostat_fluctuating_work_is_nonvacuous,
    physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    physical_crooks_symmetric_steady_fluctuation_is_nonvacuous,
    ?_, ?_, rfl, rfl⟩
  · norm_num [physicalJarzynskiIsolatedWorkReadout]
    linarith
  · norm_num [physicalJarzynskiIsolatedWorkReadout]
    exact positiveLog


end Countermodels

end NonequilibriumWorkIdentityContext


/-! ## Finite driven protocols with actual trajectories

Jarzynski's discrete Metropolis extension and Crooks's finite-state example
both separate changes of the controlled energy from stochastic state updates.
Canonical weights, transition probabilities, work, heat, and endpoint free
energies below are computed from the same selected protocol data.
-/

namespace FiniteDrivenWork

open scoped BigOperators

universe uState

abbrev History (State : Type uState) (steps : Nat) := Fin (steps + 1) -> State

structure Data (State : Type uState) (steps : Nat) where
  beta : Real
  energy : Fin (steps + 1) -> State -> Real
  update : Fin steps -> FiniteTransitionKernel State

namespace Data

variable {State : Type uState} [Fintype State] [Nonempty State]

def canonicalAt {steps : Nat} (data : Data State steps) (stage : Fin (steps + 1)) :
    FiniteCanonicalData State where
  beta := data.beta
  energy := data.energy stage

def conditionalWeight {steps : Nat} (data : Data State steps) (history : History State steps) : Real :=
  ∏ step, (data.update step).transition (history step.castSucc) (history step.succ)

def pathWeight {steps : Nat} (data : Data State steps) (history : History State steps) : Real :=
  (data.canonicalAt 0).probability (history 0) * data.conditionalWeight history

def work {steps : Nat} (data : Data State steps) (history : History State steps) : Real :=
  ∑ step : Fin steps, (data.energy step.succ (history step.castSucc) -
    data.energy step.castSucc (history step.castSucc))

def heat {steps : Nat} (data : Data State steps) (history : History State steps) : Real :=
  ∑ step : Fin steps, (data.energy step.succ (history step.succ) -
    data.energy step.succ (history step.castSucc))

def freeEnergyDifference {steps : Nat} (data : Data State steps) : Real :=
  (data.canonicalAt (Fin.last steps)).freeEnergy - (data.canonicalAt 0).freeEnergy

def StochasticStepsAt {steps : Nat} (data : Data State steps) : Prop :=
  ∀ step, (data.update step).StochasticAt

def GibbsPreservingStepsAt {steps : Nat} (data : Data State steps) : Prop :=
  ∀ step, (data.update step).NonvacuousFiniteStationaryUpdateAt
    (data.canonicalAt step.succ).probability

def DetailedBalanceStepsAt {steps : Nat} (data : Data State steps) : Prop :=
  ∀ step, (data.update step).DetailedBalanceAt (data.canonicalAt step.succ).probability

/-- A reversed physical schedule reverses the order of control changes and heat updates.
Keeping the same combined quench-then-update convention is not enough. -/
def SeparatedControlAndHeatAt {steps : Nat} (data : Data State steps) : Prop := by
  classical
  exact ∀ step, (∀ initial final, (data.update step).transition initial final =
      if final = initial then 1 else 0) ∨
    data.energy step.castSucc = data.energy step.succ

def SupportedHistoryAt {steps : Nat} (data : Data State steps) (history : History State steps) : Prop :=
  ∀ step, 0 < (data.update step).transition (history step.castSucc) (history step.succ)

def reverseHistory {steps : Nat} (history : History State steps) : History State steps :=
  fun stage => history stage.rev

/-- This finite specialization has time-even states. Momentum and magnetic-field
reversal in Crooks's general source model are not replaced by this operation. -/
def reverse {steps : Nat} (data : Data State steps) : Data State steps where
  beta := data.beta
  energy := fun stage => data.energy stage.rev
  update := fun step => data.update step.rev

def tail {steps : Nat} (data : Data State (steps + 1)) : Data State steps where
  beta := data.beta
  energy := fun stage => data.energy stage.succ
  update := fun step => data.update step.succ

theorem each_protocol_energy_has_actual_nonvacuous_canonical_weights
    {steps : Nat} (data : Data State steps) (stage : Fin (steps + 1)) :
    (data.canonicalAt stage).NonvacuousFiniteCanonicalWeightsAt :=
  (data.canonicalAt stage).computed_finite_weights_realize_nonvacuous_canonical_normalization

omit [Nonempty State] in
theorem gibbs_preserving_protocol_steps_are_stochastic
    {steps : Nat} (data : Data State steps) (preserving : data.GibbsPreservingStepsAt) :
    data.StochasticStepsAt :=
  fun step => (preserving step).1

omit [Nonempty State] in
theorem sum_coordinates_splits_first_state
    {length : Nat} (value : (Fin (length + 1) -> State) -> Real) :
    (∑ coordinates, value coordinates) =
      ∑ first, ∑ rest : Fin length -> State, value (Fin.cons first rest) := by
  calc
    (∑ coordinates, value coordinates) =
        ∑ pair : State × (Fin length -> State), value (Fin.cons pair.1 pair.2) := by
      simpa only [Fin.consEquiv_apply] using
        ((Fin.consEquiv (fun _ : Fin (length + 1) => State)).sum_comp value).symm
    _ = ∑ first, ∑ rest : Fin length -> State, value (Fin.cons first rest) := by
      rw [Fintype.sum_prod_type]

omit [Fintype State] [Nonempty State] in
theorem conditional_weight_splits_first_transition
    {steps : Nat} (data : Data State (steps + 1)) (first : State) (rest : History State steps) :
    data.conditionalWeight (Fin.cons first rest) =
      (data.update 0).transition first (rest 0) * data.tail.conditionalWeight rest := by
  simp [conditionalWeight, Fin.prod_univ_succ, tail, Fin.castSucc_succ]

omit [Fintype State] [Nonempty State] in
theorem work_splits_first_controlled_energy_change
    {steps : Nat} (data : Data State (steps + 1)) (first : State) (rest : History State steps) :
    data.work (Fin.cons first rest) =
      (data.energy (Fin.succ 0) first - data.energy 0 first) + data.tail.work rest := by
  simp [work, Fin.sum_univ_succ, tail, Fin.castSucc_succ]
  ring

omit [Fintype State] [Nonempty State] in
theorem heat_splits_first_stochastic_energy_change
    {steps : Nat} (data : Data State (steps + 1)) (first : State) (rest : History State steps) :
    data.heat (Fin.cons first rest) =
      (data.energy (Fin.succ 0) (rest 0) - data.energy (Fin.succ 0) first) + data.tail.heat rest := by
  simp [heat, Fin.sum_univ_succ, tail, Fin.castSucc_succ]
  ring

omit [Nonempty State] in
theorem stochastic_path_sum_is_the_initial_mass :
    {steps : Nat} -> (data : Data State steps) -> data.StochasticStepsAt ->
      ∀ initialWeight : State -> Real,
        (∑ history : History State steps,
          initialWeight (history 0) * data.conditionalWeight history) = ∑ state, initialWeight state := by
  intro steps
  induction steps with
  | zero =>
      intro data _rows initialWeight
      rw [sum_coordinates_splits_first_state]
      simp [conditionalWeight]
  | succ steps induction =>
      intro data rows initialWeight
      rw [sum_coordinates_splits_first_state]
      simp only [Fin.cons_zero, conditional_weight_splits_first_transition]
      calc
        (∑ first, ∑ rest : History State steps,
            initialWeight first * ((data.update 0).transition first (rest 0) *
              data.tail.conditionalWeight rest)) =
            ∑ first, initialWeight first *
              (∑ rest : History State steps, (data.update 0).transition first (rest 0) *
                data.tail.conditionalWeight rest) := by
          simp only [Finset.mul_sum]
        _ = ∑ first, initialWeight first := by
          apply Finset.sum_congr rfl
          intro first _
          rw [induction data.tail (fun step => rows step.succ),
            (rows 0).2 first, mul_one]

theorem canonical_protocol_path_weights_are_normalized
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    ∑ history : History State steps, data.pathWeight history = 1 := by
  unfold pathWeight
  rw [data.stochastic_path_sum_is_the_initial_mass rows]
  exact (data.each_protocol_energy_has_actual_nonvacuous_canonical_weights 0).2.2

theorem canonical_protocol_path_weights_are_nonnegative
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (history : History State steps) :
    0 ≤ data.pathWeight history := by
  apply mul_nonneg ((data.canonicalAt 0).finite_canonical_probability_is_positive _).le
  exact Finset.prod_nonneg (fun step _ => (rows step).1 _ _)


omit [Fintype State] [Nonempty State] in
theorem path_work_and_heat_give_the_actual_endpoint_energy_change :
    {steps : Nat} -> (data : Data State steps) -> ∀ history : History State steps,
      data.work history + data.heat history =
        data.energy (Fin.last steps) (history (Fin.last steps)) - data.energy 0 (history 0) := by
  intro steps
  induction steps with
  | zero =>
      intro data history
      simp [work, heat]
  | succ steps induction =>
      intro data history
      obtain ⟨⟨first, rest⟩, rfl⟩ :=
        (Fin.consEquiv (fun _ : Fin (steps + 2) => State)).surjective history
      change data.work (Fin.cons first rest) + data.heat (Fin.cons first rest) = _
      rw [work_splits_first_controlled_energy_change, heat_splits_first_stochastic_energy_change]
      have tailBalance :
          data.tail.work rest + data.tail.heat rest =
            data.energy (Fin.last (steps + 1)) (rest (Fin.last steps)) -
              data.energy (Fin.succ 0) (rest 0) := induction data.tail rest
      change (data.energy (Fin.succ 0) first - data.energy 0 first + data.tail.work rest) +
          (data.energy (Fin.succ 0) (rest 0) - data.energy (Fin.succ 0) first + data.tail.heat rest) =
        data.energy (Fin.last (steps + 1)) (rest (Fin.last steps)) - data.energy 0 first
      linarith

theorem one_control_and_update_reweight_the_actual_canonical_law
    {steps : Nat} (data : Data State steps) (step : Fin steps)
    (preserving : (data.update step).NonvacuousFiniteStationaryUpdateAt
      (data.canonicalAt step.succ).probability) (final : State) :
    (∑ initial, (data.canonicalAt step.castSucc).probability initial *
      (data.update step).transition initial final *
        Real.exp (-data.beta * (data.energy step.succ initial - data.energy step.castSucc initial))) =
      ((data.canonicalAt step.succ).partition / (data.canonicalAt step.castSucc).partition) *
        (data.canonicalAt step.succ).probability final := by
  have reweight (initial : State) :
      (data.canonicalAt step.castSucc).probability initial *
          Real.exp (-data.beta * (data.energy step.succ initial - data.energy step.castSucc initial)) =
        ((data.canonicalAt step.succ).partition / (data.canonicalAt step.castSucc).partition) *
          (data.canonicalAt step.succ).probability initial :=
    (data.canonicalAt step.castSucc).actual_energy_change_reweights_the_canonical_probability
      (data.canonicalAt step.succ) rfl initial
  calc
    _ = ∑ initial, ((data.canonicalAt step.castSucc).probability initial *
        Real.exp (-data.beta * (data.energy step.succ initial - data.energy step.castSucc initial))) *
          (data.update step).transition initial final := by
      apply Finset.sum_congr rfl
      intro initial _
      ring
    _ = ∑ initial,
        (((data.canonicalAt step.succ).partition / (data.canonicalAt step.castSucc).partition) *
          (data.canonicalAt step.succ).probability initial) *
            (data.update step).transition initial final := by
      simp_rw [reweight]
    _ = ((data.canonicalAt step.succ).partition / (data.canonicalAt step.castSucc).partition) *
        (∑ initial, (data.canonicalAt step.succ).probability initial *
          (data.update step).transition initial final) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [(data.update step).nonvacuous_stationary_update_preserves_each_state_weight preserving]

omit [Nonempty State] in
theorem exponential_path_weight_splits_first_control
    {steps : Nat} (data : Data State (steps + 1)) (first : State) (rest : History State steps) :
    data.pathWeight (Fin.cons first rest) *
        Real.exp (-data.beta * data.work (Fin.cons first rest)) =
      ((data.canonicalAt 0).probability first * (data.update 0).transition first (rest 0) *
        Real.exp (-data.beta * (data.energy (Fin.succ 0) first - data.energy 0 first))) *
          data.tail.conditionalWeight rest * Real.exp (-data.beta * data.tail.work rest) := by
  simp only [pathWeight, Fin.cons_zero, conditional_weight_splits_first_transition,
    work_splits_first_controlled_energy_change, mul_add, Real.exp_add]
  ring

theorem gibbs_preserving_steps_derive_the_actual_partition_ratio :
    {steps : Nat} -> (data : Data State steps) -> data.GibbsPreservingStepsAt ->
      (∑ history : History State steps,
        data.pathWeight history * Real.exp (-data.beta * data.work history)) =
          (data.canonicalAt (Fin.last steps)).partition / (data.canonicalAt 0).partition := by
  intro steps
  induction steps with
  | zero =>
      intro data preserving
      have workZero (history : History State 0) : data.work history = 0 := by simp [work]
      simp only [workZero, mul_zero, Real.exp_zero, mul_one]
      rw [data.canonical_protocol_path_weights_are_normalized
        (data.gibbs_preserving_protocol_steps_are_stochastic preserving)]
      symm
      exact div_self (ne_of_gt (data.canonicalAt 0).finite_partition_is_positive)
  | succ steps induction =>
      intro data preserving
      rw [sum_coordinates_splits_first_state]
      simp_rw [exponential_path_weight_splits_first_control]
      rw [Finset.sum_comm]
      calc
        _ = ∑ rest : History State steps,
            (∑ first, (data.canonicalAt 0).probability first * (data.update 0).transition first (rest 0) *
              Real.exp (-data.beta * (data.energy (Fin.succ 0) first - data.energy 0 first))) *
                data.tail.conditionalWeight rest * Real.exp (-data.beta * data.tail.work rest) := by
          simp only [Finset.sum_mul]
        _ = ∑ rest : History State steps,
            (((data.canonicalAt (Fin.succ 0)).partition / (data.canonicalAt 0).partition) *
              (data.canonicalAt (Fin.succ 0)).probability (rest 0)) *
                data.tail.conditionalWeight rest * Real.exp (-data.beta * data.tail.work rest) := by
          apply Finset.sum_congr rfl
          intro rest _
          have firstReweight :=
            data.one_control_and_update_reweight_the_actual_canonical_law 0 (preserving 0) (rest 0)
          change (∑ first, (data.canonicalAt 0).probability first *
            (data.update 0).transition first (rest 0) *
              Real.exp (-data.beta * (data.energy (Fin.succ 0) first - data.energy 0 first))) =
                ((data.canonicalAt (Fin.succ 0)).partition / (data.canonicalAt 0).partition) *
                  (data.canonicalAt (Fin.succ 0)).probability (rest 0) at firstReweight
          rw [firstReweight]
        _ = ((data.canonicalAt (Fin.succ 0)).partition / (data.canonicalAt 0).partition) *
            (∑ rest : History State steps,
              data.tail.pathWeight rest * Real.exp (-data.tail.beta * data.tail.work rest)) := by
          simp only [pathWeight, tail, canonicalAt, Finset.mul_sum, mul_assoc]
        _ = ((data.canonicalAt (Fin.succ 0)).partition / (data.canonicalAt 0).partition) *
            ((data.tail.canonicalAt (Fin.last steps)).partition / (data.tail.canonicalAt 0).partition) := by
          rw [induction data.tail (fun step => preserving step.succ)]
        _ = _ := by
          change ((data.canonicalAt (Fin.succ 0)).partition / (data.canonicalAt 0).partition) *
              ((data.canonicalAt (Fin.last (steps + 1))).partition /
                (data.canonicalAt (Fin.succ 0)).partition) = _
          calc
            _ = ((data.canonicalAt (Fin.succ 0)).partition /
                (data.canonicalAt (Fin.succ 0)).partition) *
                  ((data.canonicalAt (Fin.last (steps + 1))).partition /
                    (data.canonicalAt 0).partition) := by ring
            _ = _ := by
              rw [div_self (ne_of_gt (data.canonicalAt (Fin.succ 0)).finite_partition_is_positive),
                one_mul]

def pathPMF {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    PMF (History State steps) :=
  PMF.ofFintype (fun history => ENNReal.ofReal (data.pathWeight history)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun history _ => data.canonical_protocol_path_weights_are_nonnegative rows history)]
    rw [data.canonical_protocol_path_weights_are_normalized rows, ENNReal.ofReal_one])

def ensemble {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    ClassicalWorkEnsemble (History State steps) :=
  ClassicalWorkEnsemble.ofPMF (data.pathPMF rows)

theorem actual_protocol_pmf_has_the_computed_path_probabilities
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (history : History State steps) :
    (data.pathPMF rows history).toReal = data.pathWeight history :=
  ENNReal.toReal_ofReal (data.canonical_protocol_path_weights_are_nonnegative rows history)

theorem protocol_expectation_is_the_actual_weighted_path_sum
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (observable : History State steps -> Real) :
    (data.ensemble rows).expectation observable =
      ∑ history, data.pathWeight history * observable history := by
  rw [ensemble, ClassicalWorkEnsemble.finite_pmf_expectation]
  simp_rw [data.actual_protocol_pmf_has_the_computed_path_probabilities]

theorem finite_protocol_ensemble_has_genuine_work_moments
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    (data.ensemble rows).WorkMomentDomainAt data.beta data.work :=
  ClassicalWorkEnsemble.finite_pmf_work_moment_domain (data.pathPMF rows) data.beta data.work

theorem gibbs_preserving_driving_derives_exponential_work_identity
    {steps : Nat} (data : Data State steps) (preserving : data.GibbsPreservingStepsAt)
    (betaNonzero : data.beta ≠ 0) :
    (data.ensemble (data.gibbs_preserving_protocol_steps_are_stochastic preserving)).expectation
        (fun history => Real.exp (-data.beta * data.work history)) =
      Real.exp (-data.beta * data.freeEnergyDifference) := by
  rw [data.protocol_expectation_is_the_actual_weighted_path_sum,
    data.gibbs_preserving_steps_derive_the_actual_partition_ratio preserving]
  exact (data.canonicalAt 0).finite_partition_ratio_is_exponential_free_energy_difference
    (data.canonicalAt (Fin.last steps)) rfl betaNonzero

theorem gibbs_preserving_driving_derives_mean_work_bound
    {steps : Nat} (data : Data State steps) (preserving : data.GibbsPreservingStepsAt)
    (positiveBeta : 0 < data.beta) :
    data.freeEnergyDifference ≤
      (data.ensemble (data.gibbs_preserving_protocol_steps_are_stochastic preserving)).expectation data.work :=
  ClassicalWorkEnsemble.exponential_identity_implies_mean_work_bound
    (data.ensemble (data.gibbs_preserving_protocol_steps_are_stochastic preserving))
    data.beta data.freeEnergyDifference _
    data.work positiveBeta
    (data.finite_protocol_ensemble_has_genuine_work_moments _)
    rfl (data.gibbs_preserving_driving_derives_exponential_work_identity preserving (ne_of_gt positiveBeta))

def NonvacuousFiniteDrivenWorkAt {steps : Nat} (data : Data State steps) : Prop :=
  0 < data.beta ∧ data.GibbsPreservingStepsAt ∧
    (∑ history : History State steps, data.pathWeight history) = 1 ∧
      (∃ history : History State steps, 0 < data.pathWeight history) ∧
        (∑ history : History State steps,
          data.pathWeight history * Real.exp (-data.beta * data.work history)) =
            Real.exp (-data.beta * data.freeEnergyDifference) ∧
          data.freeEnergyDifference ≤ ∑ history : History State steps, data.pathWeight history * data.work history

theorem canonical_preparation_and_actual_updates_realize_nonvacuous_driven_work
    {steps : Nat} (data : Data State steps) (preserving : data.GibbsPreservingStepsAt)
    (positiveBeta : 0 < data.beta) :
    data.NonvacuousFiniteDrivenWorkAt := by
  have rows := data.gibbs_preserving_protocol_steps_are_stochastic preserving
  have normalized := data.canonical_protocol_path_weights_are_normalized rows
  have nonnegative := data.canonical_protocol_path_weights_are_nonnegative rows
  have possible := FiniteTransitionKernel.normalized_weights_have_an_actual_positive_state
    ⟨nonnegative, normalized⟩
  have identity := data.gibbs_preserving_driving_derives_exponential_work_identity preserving
    (ne_of_gt positiveBeta)
  have meanBound := data.gibbs_preserving_driving_derives_mean_work_bound preserving positiveBeta
  rw [data.protocol_expectation_is_the_actual_weighted_path_sum] at identity meanBound
  exact ⟨positiveBeta, preserving, normalized, possible, identity, meanBound⟩

theorem actual_detailed_balance_steps_derive_gibbs_preserving_driving
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (balance : data.DetailedBalanceStepsAt) : data.GibbsPreservingStepsAt := by
  intro step
  have canonical := data.each_protocol_energy_has_actual_nonvacuous_canonical_weights step.succ
  exact (data.update step).detailed_balance_realizes_nonvacuous_stationary_update
    (rows step) ⟨fun state => (canonical.2.1 state).le, canonical.2.2⟩ (balance step)

omit [Fintype State] [Nonempty State] in
theorem reversing_a_time_even_history_twice_recovers_it
    {steps : Nat} (history : History State steps) :
    reverseHistory (reverseHistory history) = history := by
  funext stage
  simp [reverseHistory]

omit [Nonempty State] in
theorem reversing_the_update_order_preserves_stochastic_rows
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    data.reverse.StochasticStepsAt :=
  fun step => rows step.rev

omit [Fintype State] [Nonempty State] in
theorem reversed_conditional_weight_uses_reversed_transitions
    {steps : Nat} (data : Data State steps) (history : History State steps) :
    data.reverse.conditionalWeight (reverseHistory history) =
      ∏ step : Fin steps, (data.update step).transition (history step.succ) (history step.castSucc) := by
  simp only [conditionalWeight, reverse, reverseHistory, Fin.rev_castSucc, Fin.rev_succ]
  exact Equiv.prod_comp Fin.revPerm
    (fun step : Fin steps => (data.update step).transition (history step.succ) (history step.castSucc))

theorem canonical_detailed_balance_derives_the_actual_heat_factor
    {steps : Nat} (data : Data State steps) (balance : data.DetailedBalanceStepsAt)
    (step : Fin steps) (initial final : State) :
    (data.update step).transition initial final =
      Real.exp (-data.beta * (data.energy step.succ final - data.energy step.succ initial)) *
        (data.update step).transition final initial := by
  have weights :
      (data.canonicalAt step.succ).probability initial *
          Real.exp (-data.beta * (data.energy step.succ final - data.energy step.succ initial)) =
        (data.canonicalAt step.succ).probability final := by
    unfold FiniteCanonicalData.probability FiniteCanonicalData.boltzmannWeight
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    simp only [canonicalAt]
    ring
  apply mul_left_cancel₀
    (ne_of_gt ((data.canonicalAt step.succ).finite_canonical_probability_is_positive initial))
  rw [← mul_assoc, weights]
  exact balance step initial final

theorem detailed_balance_derives_conditional_path_reversal
    {steps : Nat} (data : Data State steps) (balance : data.DetailedBalanceStepsAt)
    (history : History State steps) :
    data.conditionalWeight history =
      Real.exp (-data.beta * data.heat history) *
        data.reverse.conditionalWeight (reverseHistory history) := by
  rw [data.reversed_conditional_weight_uses_reversed_transitions]
  calc
    _ = ∏ step : Fin steps,
        Real.exp (-data.beta *
          (data.energy step.succ (history step.succ) - data.energy step.succ (history step.castSucc))) *
            (data.update step).transition (history step.succ) (history step.castSucc) := by
      apply Finset.prod_congr rfl
      intro step _
      exact data.canonical_detailed_balance_derives_the_actual_heat_factor balance step _ _
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      simp only [heat, Finset.mul_sum]

/-- Canonical endpoint reference weights are not a claim about the actual finite-window final law. -/
def canonicalReferenceEntropy {steps : Nat} (data : Data State steps)
    (history : History State steps) : Real :=
  Real.log ((data.canonicalAt 0).probability (history 0)) -
    Real.log ((data.canonicalAt (Fin.last steps)).probability (history (Fin.last steps))) -
      data.beta * data.heat history

theorem canonical_reference_entropy_is_the_work_free_energy_difference
    {steps : Nat} (data : Data State steps) (betaNonzero : data.beta ≠ 0)
    (history : History State steps) :
    data.canonicalReferenceEntropy history = data.beta * (data.work history - data.freeEnergyDifference) := by
  unfold canonicalReferenceEntropy
  rw [(data.canonicalAt 0).finite_canonical_probability_has_free_energy_form betaNonzero,
    (data.canonicalAt (Fin.last steps)).finite_canonical_probability_has_free_energy_form betaNonzero,
    Real.log_exp, Real.log_exp]
  have energyBalance := data.path_work_and_heat_give_the_actual_endpoint_energy_change history
  simp only [canonicalAt] at *
  unfold freeEnergyDifference
  simp only [canonicalAt]
  nlinarith [congrArg (fun energy : Real => data.beta * energy) energyBalance]

theorem canonical_preparations_and_detailed_balance_derive_path_work_ratio
    {steps : Nat} (data : Data State steps) (balance : data.DetailedBalanceStepsAt)
    (betaNonzero : data.beta ≠ 0) (history : History State steps) :
    data.pathWeight history =
      Real.exp (data.beta * (data.work history - data.freeEnergyDifference)) *
        data.reverse.pathWeight (reverseHistory history) := by
  have endpointFactor :
      (data.canonicalAt 0).probability (history 0) * Real.exp (-data.beta * data.heat history) =
        Real.exp (data.beta * (data.work history - data.freeEnergyDifference)) *
          (data.canonicalAt (Fin.last steps)).probability (history (Fin.last steps)) := by
    rw [← data.canonical_reference_entropy_is_the_work_free_energy_difference betaNonzero]
    unfold canonicalReferenceEntropy
    rw [Real.exp_sub, Real.exp_sub,
      Real.exp_log ((data.canonicalAt 0).finite_canonical_probability_is_positive _),
      Real.exp_log ((data.canonicalAt (Fin.last steps)).finite_canonical_probability_is_positive _),
      neg_mul, Real.exp_neg]
    field_simp [ne_of_gt ((data.canonicalAt (Fin.last steps)).finite_canonical_probability_is_positive _),
      ne_of_gt (Real.exp_pos (data.beta * data.heat history))]
  rw [pathWeight, data.detailed_balance_derives_conditional_path_reversal balance, ← mul_assoc,
    endpointFactor]
  simp only [pathWeight, reverse, reverseHistory, canonicalAt, Fin.rev_zero, mul_assoc]

omit [Fintype State] [Nonempty State] in
theorem separated_updates_have_the_same_control_work_at_both_step_states
    {steps : Nat} (data : Data State steps) (separated : data.SeparatedControlAndHeatAt)
    (history : History State steps) (supported : data.SupportedHistoryAt history) (step : Fin steps) :
    data.energy step.succ (history step.succ) - data.energy step.castSucc (history step.succ) =
      data.energy step.succ (history step.castSucc) - data.energy step.castSucc (history step.castSucc) := by
  classical
  rcases separated step with identity | unchangedEnergy
  · have unchangedState : history step.succ = history step.castSucc := by
      by_contra different
      have possible := supported step
      rw [identity, if_neg different] at possible
      exact (lt_irrefl 0) possible
    rw [unchangedState]
  · simp only [unchangedEnergy, sub_self]

omit [Fintype State] [Nonempty State] in
theorem separated_control_and_heat_make_actual_work_odd_under_reversal
    {steps : Nat} (data : Data State steps) (separated : data.SeparatedControlAndHeatAt)
    (history : History State steps) (supported : data.SupportedHistoryAt history) :
    data.reverse.work (reverseHistory history) = -data.work history := by
  calc
    _ = ∑ step : Fin steps,
        (data.energy step.castSucc (history step.succ) - data.energy step.succ (history step.succ)) := by
      simp only [work, reverse, reverseHistory, Fin.rev_succ, Fin.rev_castSucc]
      exact Equiv.sum_comp Fin.revPerm
        (fun step : Fin steps =>
          data.energy step.castSucc (history step.succ) - data.energy step.succ (history step.succ))
    _ = ∑ step : Fin steps,
        -(data.energy step.succ (history step.castSucc) - data.energy step.castSucc (history step.castSucc)) := by
      apply Finset.sum_congr rfl
      intro step _
      have same := data.separated_updates_have_the_same_control_work_at_both_step_states
        separated history supported step
      linarith
    _ = _ := by rw [Finset.sum_neg_distrib]; rfl

omit [Fintype State] [Nonempty State] in
theorem separated_control_and_heat_make_actual_heat_odd_under_reversal
    {steps : Nat} (data : Data State steps) (separated : data.SeparatedControlAndHeatAt)
    (history : History State steps) (supported : data.SupportedHistoryAt history) :
    data.reverse.heat (reverseHistory history) = -data.heat history := by
  have forward := data.path_work_and_heat_give_the_actual_endpoint_energy_change history
  have backward := data.reverse.path_work_and_heat_give_the_actual_endpoint_energy_change
    (reverseHistory history)
  rw [data.separated_control_and_heat_make_actual_work_odd_under_reversal separated history supported]
    at backward
  simp only [reverse, reverseHistory, Fin.rev_last, Fin.rev_zero] at backward
  change -data.work history + data.reverse.heat (reverseHistory history) =
    data.energy 0 (history 0) - data.energy (Fin.last steps) (history (Fin.last steps)) at backward
  linarith

def terminalProbability {steps : Nat} (data : Data State steps) (final : State) : Real := by
  classical
  exact ∑ history : History State steps,
    if history (Fin.last steps) = final then data.pathWeight history else 0

theorem actual_terminal_marginal_is_a_normalized_probability_law
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt) :
    FiniteTransitionKernel.NormalizedWeightsAt data.terminalProbability := by
  classical
  constructor
  · intro final
    exact Finset.sum_nonneg (fun history _ =>
      by split_ifs <;> first
      | exact data.canonical_protocol_path_weights_are_nonnegative rows history
      | exact le_rfl)
  · unfold terminalProbability
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact data.canonical_protocol_path_weights_are_normalized rows

/-- The actual final ensemble enters stochastic system entropy; the canonical reference
at the final Hamiltonian enters the work identity. Equality needs its own hypothesis. -/
def actualEndpointEntropy {steps : Nat} (data : Data State steps)
    (history : History State steps) : Real :=
  Real.log ((data.canonicalAt 0).probability (history 0)) -
    Real.log (data.terminalProbability (history (Fin.last steps))) - data.beta * data.heat history

omit [Nonempty State] in
theorem actual_final_equilibration_identifies_endpoint_and_reference_entropies
    {steps : Nat} (data : Data State steps)
    (equilibrated : data.terminalProbability = (data.canonicalAt (Fin.last steps)).probability)
    (history : History State steps) :
    data.actualEndpointEntropy history = data.canonicalReferenceEntropy history := by
  unfold actualEndpointEntropy canonicalReferenceEntropy
  rw [equilibrated]

omit [Nonempty State] in
theorem separated_schedules_preserve_canonical_detailed_balance_under_reversal
    {steps : Nat} (data : Data State steps) (balance : data.DetailedBalanceStepsAt)
    (separated : data.SeparatedControlAndHeatAt) : data.reverse.DetailedBalanceStepsAt := by
  classical
  intro step initial final
  rcases separated step.rev with identity | fixedEnergy
  · change _ * (data.update step.rev).transition initial final =
      _ * (data.update step.rev).transition final initial
    rw [identity initial final, identity final initial]
    by_cases same : final = initial
    · subst final
      rfl
    · simp [same, Ne.symm same]
  · simpa only [reverse, canonicalAt, Fin.rev_succ, fixedEnergy] using
      balance step.rev initial final

omit [Nonempty State] in
theorem positive_path_weight_supplies_actual_supported_transitions
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (history : History State steps) (positive : 0 < data.pathWeight history) :
    data.SupportedHistoryAt history := by
  intro step
  by_contra impossible
  have zero : (data.update step).transition (history step.castSucc) (history step.succ) = 0 :=
    le_antisymm (le_of_not_gt impossible) ((rows step).1 _ _)
  have zeroProduct : data.conditionalWeight history = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ step) zero
  have zeroPath : data.pathWeight history = 0 := by rw [pathWeight, zeroProduct, mul_zero]
  exact (ne_of_gt positive) zeroPath

def EndpointEntropyDomainAt {steps : Nat} (data : Data State steps)
    (history : History State steps) : Prop :=
  0 < (data.canonicalAt 0).probability (history 0) ∧
    0 < data.terminalProbability (history (Fin.last steps))

theorem a_positive_weight_path_has_a_genuine_endpoint_entropy_domain
    {steps : Nat} (data : Data State steps) (rows : data.StochasticStepsAt)
    (history : History State steps) (positive : 0 < data.pathWeight history) :
    data.EndpointEntropyDomainAt history := by
  classical
  refine ⟨(data.canonicalAt 0).finite_canonical_probability_is_positive _, ?_⟩
  have lower : data.pathWeight history ≤ data.terminalProbability (history (Fin.last steps)) := by
    have included := Finset.single_le_sum
      (s := Finset.univ) (f := fun other : History State steps =>
        if other (Fin.last steps) = history (Fin.last steps) then data.pathWeight other else 0)
      (fun other _ => by
        dsimp only
        split_ifs
        · exact data.canonical_protocol_path_weights_are_nonnegative rows other
        · exact le_rfl) (Finset.mem_univ history)
    simpa only [if_pos rfl] using included
  exact lt_of_lt_of_le positive lower

theorem actual_endpoint_entropy_has_a_final_nonequilibrium_correction
    {steps : Nat} (data : Data State steps) (betaNonzero : data.beta ≠ 0)
    (history : History State steps) (domain : data.EndpointEntropyDomainAt history) :
    data.actualEndpointEntropy history =
      data.beta * (data.work history - data.freeEnergyDifference) +
        Real.log ((data.canonicalAt (Fin.last steps)).probability (history (Fin.last steps)) /
          data.terminalProbability (history (Fin.last steps))) := by
  rw [← data.canonical_reference_entropy_is_the_work_free_energy_difference betaNonzero,
    Real.log_div
      (ne_of_gt ((data.canonicalAt (Fin.last steps)).finite_canonical_probability_is_positive _))
      (ne_of_gt domain.2)]
  unfold actualEndpointEntropy canonicalReferenceEntropy
  ring

def NonvacuousFiniteReverseWorkAt {steps : Nat} (data : Data State steps) : Prop :=
  data.NonvacuousFiniteDrivenWorkAt ∧ data.DetailedBalanceStepsAt ∧
    data.SeparatedControlAndHeatAt ∧ data.reverse.GibbsPreservingStepsAt ∧
      (∑ history : History State steps, data.reverse.pathWeight history) = 1 ∧
        (∀ history, data.pathWeight history =
          Real.exp (data.beta * (data.work history - data.freeEnergyDifference)) *
            data.reverse.pathWeight (reverseHistory history)) ∧
          ∀ history, 0 < data.pathWeight history ->
            data.reverse.work (reverseHistory history) = -data.work history ∧
              data.reverse.heat (reverseHistory history) = -data.heat history ∧
                data.EndpointEntropyDomainAt history

theorem actual_canonical_schedules_realize_nonvacuous_forward_reverse_work
    {steps : Nat} (data : Data State steps) (positiveBeta : 0 < data.beta)
    (rows : data.StochasticStepsAt) (balance : data.DetailedBalanceStepsAt)
    (separated : data.SeparatedControlAndHeatAt) : data.NonvacuousFiniteReverseWorkAt := by
  have preserving := data.actual_detailed_balance_steps_derive_gibbs_preserving_driving rows balance
  have reverseRows := data.reversing_the_update_order_preserves_stochastic_rows rows
  have reverseBalance :=
    data.separated_schedules_preserve_canonical_detailed_balance_under_reversal balance separated
  refine ⟨data.canonical_preparation_and_actual_updates_realize_nonvacuous_driven_work preserving positiveBeta,
    balance, separated,
    data.reverse.actual_detailed_balance_steps_derive_gibbs_preserving_driving reverseRows reverseBalance,
    data.reverse.canonical_protocol_path_weights_are_normalized reverseRows,
    data.canonical_preparations_and_detailed_balance_derive_path_work_ratio balance (ne_of_gt positiveBeta),
    ?_⟩
  intro history positive
  have supported := data.positive_path_weight_supplies_actual_supported_transitions rows history positive
  exact ⟨data.separated_control_and_heat_make_actual_work_odd_under_reversal separated history supported,
    data.separated_control_and_heat_make_actual_heat_odd_under_reversal separated history supported,
    data.a_positive_weight_path_has_a_genuine_endpoint_entropy_domain rows history positive⟩



end Data

namespace Countermodels

open Data

def flatCanonical : FiniteCanonicalData Bool := ⟨1, fun _ => 0⟩

def splitCanonical : FiniteCanonicalData Bool :=
  ⟨1, fun state => if state then Real.log 2 else 0⟩

def splitRefresh : FiniteTransitionKernel Bool :=
  ⟨fun _ final => if final then 1 / 3 else 2 / 3⟩

def pureQuench : Data Bool 1 where
  beta := 1
  energy := fun stage => if stage = 0 then flatCanonical.energy else splitCanonical.energy
  update := fun _ => FiniteTransitionKernel.identity Bool

def pureHeat : Data Bool 1 where
  beta := 1
  energy := fun _ => splitCanonical.energy
  update := fun _ => splitRefresh

def combinedStep : Data Bool 1 where
  beta := 1
  energy := pureQuench.energy
  update := fun _ => splitRefresh

def heatPath : History Bool 1 := ![false, true]

theorem actual_flat_and_split_canonical_probabilities (state : Bool) :
    flatCanonical.probability state = 1 / 2 ∧
      splitCanonical.probability state = (if state then 1 / 3 else 2 / 3) := by
  constructor <;> unfold FiniteCanonicalData.probability FiniteCanonicalData.partition
  all_goals rw [Fintype.sum_bool]
  all_goals cases state <;>
    norm_num [flatCanonical, splitCanonical, FiniteCanonicalData.boltzmannWeight,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem actual_refresh_is_stochastic_and_canonically_balanced :
    splitRefresh.StochasticAt ∧ splitRefresh.DetailedBalanceAt splitCanonical.probability := by
  constructor
  · constructor
    · intro initial final
      cases final <;> norm_num [splitRefresh]
    · intro initial
      rw [Fintype.sum_bool]
      norm_num [splitRefresh]
      rfl
  · intro initial final
    rw [(actual_flat_and_split_canonical_probabilities initial).2,
      (actual_flat_and_split_canonical_probabilities final).2]
    cases initial <;> cases final <;> norm_num [splitRefresh]

theorem pure_quench_has_actual_nonvacuous_forward_reverse_work :
    pureQuench.NonvacuousFiniteReverseWorkAt := by
  apply pureQuench.actual_canonical_schedules_realize_nonvacuous_forward_reverse_work (by norm_num [pureQuench])
  · intro step
    exact FiniteTransitionKernel.identity_update_is_stochastic
  · intro step
    exact FiniteTransitionKernel.identity_update_obeys_detailed_balance _
  · intro step
    exact Or.inl (fun _ _ => rfl)

theorem pure_heat_has_actual_nonvacuous_forward_reverse_work :
    pureHeat.NonvacuousFiniteReverseWorkAt := by
  apply pureHeat.actual_canonical_schedules_realize_nonvacuous_forward_reverse_work (by norm_num [pureHeat])
  · exact fun _ => actual_refresh_is_stochastic_and_canonically_balanced.1
  · exact fun _ => actual_refresh_is_stochastic_and_canonically_balanced.2
  · exact fun _ => Or.inr rfl

theorem actual_quench_terminal_probability (state : Bool) :
    pureQuench.terminalProbability state = 1 / 2 := by
  classical
  unfold terminalProbability
  simp only [sum_coordinates_splits_first_state, Fintype.sum_unique, Fintype.sum_bool]
  unfold pathWeight conditionalWeight
  have initial : pureQuench.canonicalAt 0 = flatCanonical := rfl
  simp only [initial, (actual_flat_and_split_canonical_probabilities _).1, Fin.prod_univ_one]
  cases state <;> norm_num [pureQuench, FiniteTransitionKernel.identity]

theorem actual_canonical_work_identity_does_not_force_terminal_equilibration :
    pureQuench.NonvacuousFiniteReverseWorkAt ∧
      pureQuench.terminalProbability ≠ (pureQuench.canonicalAt 1).probability := by
  refine ⟨pure_quench_has_actual_nonvacuous_forward_reverse_work, ?_⟩
  intro equal
  have atTrue := congrFun equal true
  rw [actual_quench_terminal_probability] at atTrue
  change (1 / 2 : Real) = splitCanonical.probability true at atTrue
  rw [(actual_flat_and_split_canonical_probabilities true).2] at atTrue
  norm_num at atTrue

theorem actual_thermal_work_is_not_heat_inclusive_energy_change :
    pureHeat.NonvacuousFiniteReverseWorkAt ∧ 0 < pureHeat.pathWeight heatPath ∧
      pureHeat.work heatPath = 0 ∧ pureHeat.heat heatPath = Real.log 2 ∧
        pureHeat.work heatPath ≠
          pureHeat.energy 1 (heatPath 1) - pureHeat.energy 0 (heatPath 0) := by
  refine ⟨pure_heat_has_actual_nonvacuous_forward_reverse_work, ?_, ?_, ?_, ?_⟩
  · unfold pathWeight conditionalWeight
    have initial : pureHeat.canonicalAt 0 = splitCanonical := rfl
    rw [initial, (actual_flat_and_split_canonical_probabilities _).2, Fin.prod_univ_one]
    norm_num [pureHeat, heatPath, splitRefresh]
  · simp [work, pureHeat]
  · simp [heat, pureHeat, heatPath, splitCanonical]
  · have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa [work, pureHeat, heatPath, splitCanonical] using ne_of_lt positiveLog

theorem combined_step_has_actual_gibbs_preserving_updates :
    combinedStep.GibbsPreservingStepsAt ∧ combinedStep.DetailedBalanceStepsAt := by
  have rows : combinedStep.StochasticStepsAt :=
    fun _ => actual_refresh_is_stochastic_and_canonically_balanced.1
  have balanced : combinedStep.DetailedBalanceStepsAt := by
    intro step
    fin_cases step
    exact actual_refresh_is_stochastic_and_canonically_balanced.2
  exact ⟨combinedStep.actual_detailed_balance_steps_derive_gibbs_preserving_driving rows balanced, balanced⟩

theorem combined_control_then_heat_does_not_reverse_the_physical_work :
    combinedStep.NonvacuousFiniteDrivenWorkAt ∧ combinedStep.DetailedBalanceStepsAt ∧
      combinedStep.SupportedHistoryAt heatPath ∧
        combinedStep.reverse.work (reverseHistory heatPath) ≠ -combinedStep.work heatPath := by
  refine ⟨combinedStep.canonical_preparation_and_actual_updates_realize_nonvacuous_driven_work
    combined_step_has_actual_gibbs_preserving_updates.1 (by norm_num [combinedStep]),
    combined_step_has_actual_gibbs_preserving_updates.2, ?_, ?_⟩
  · intro step
    fin_cases step
    norm_num [combinedStep, splitRefresh, heatPath]
  · have nonzeroLog : Real.log (2 : Real) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simpa [work, reverse, reverseHistory, combinedStep, pureQuench, flatCanonical, splitCanonical,
      heatPath] using neg_ne_zero.mpr nonzeroLog

theorem actual_finite_endpoint_entropy_need_not_be_the_canonical_reference_entropy :
    pureQuench.NonvacuousFiniteReverseWorkAt ∧
      pureQuench.EndpointEntropyDomainAt (fun _ => true) ∧
        pureQuench.actualEndpointEntropy (fun _ => true) ≠
          pureQuench.canonicalReferenceEntropy (fun _ => true) := by
  have domain : pureQuench.EndpointEntropyDomainAt (fun _ => true) := by
    constructor
    · exact (pureQuench.canonicalAt 0).finite_canonical_probability_is_positive true
    · rw [actual_quench_terminal_probability]
      norm_num
  refine ⟨pure_quench_has_actual_nonvacuous_forward_reverse_work, domain, ?_⟩
  have correction := pureQuench.actual_endpoint_entropy_has_a_final_nonequilibrium_correction
    (by norm_num [pureQuench]) (fun _ => true) domain
  rw [← pureQuench.canonical_reference_entropy_is_the_work_free_energy_difference
    (by norm_num [pureQuench])] at correction
  have endpoint : pureQuench.canonicalAt (Fin.last 1) = splitCanonical := rfl
  rw [endpoint, (actual_flat_and_split_canonical_probabilities true).2,
    actual_quench_terminal_probability] at correction
  norm_num at correction
  have negativeLog : Real.log (2 / 3 : Real) < 0 := Real.log_neg (by norm_num) (by norm_num)
  intro equal
  rw [equal] at correction
  linarith

end Countermodels


end FiniteDrivenWork

end PhysicsLogic.Framework
