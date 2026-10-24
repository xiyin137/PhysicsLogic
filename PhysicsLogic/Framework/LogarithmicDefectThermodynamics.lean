import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Logarithmic Defect Thermodynamics

Kosterlitz-Thouless, Halperin-Nelson, and Young independently use the same
narrow thermodynamic mechanism: in two dimensions an isolated topological
defect has logarithmic binding energy and logarithmic positional entropy,
while bound pairs screen the long-distance binding coefficient. Their
Hamiltonians, scalar/vector charges, dielectric equations, and recursion
calculations remain paper-local.

The context stores only selected values and validity. Energy, entropy,
free-energy competition, the bare threshold, and screened threshold are
value-level definitions. The sign theorems retain the finite core-energy
qualification: above the bare threshold a sufficiently large system is still
required before positional entropy overcomes a positive core cost.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

noncomputable section

universe uDescription uRegime uDefect uDerivation

/--
Proof-free values selected by one logarithmic-defect thermodynamic route. The
finite scales, core cost, binding coefficients, and entropy exponent remain
explicit rather than being replaced by a named unbinding label.
-/
structure LogarithmicDefectThermodynamicsConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  spatialDimension : Nat
  boltzmannConstant : Real
  temperature : Real
  coreScale : Real
  systemScale : Real
  coreEnergy : Real
  bareBindingCoefficient : Real
  screenedBindingCoefficient : Real
  positionalEntropyExponent : Real

/--
The selected logarithmic-defect constraint paired with one typed paper-local
derivation. The source relation remains independent of the shared
finite-scale competition endpoint.
-/
structure LogarithmicDefectThermodynamicsDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Derivation : Type uDerivation) where
  thermodynamicsConstraint :
    LogarithmicDefectThermodynamicsConstraint Description Regime Defect
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The explained phenomenon: an inhabited finite-scale logarithmic competition
with a screened threshold no higher than the bare threshold.
-/
structure ScreenedLogarithmicCompetitionPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  coreScale : Real
  systemScale : Real
  coreEnergy : Real
  temperature : Real
  logarithmicScaleFactor : Real
  positionalEntropy : Real
  isolatedDefectFreeEnergy : Real
  bareUnbindingTemperature : Real
  screenedUnbindingTemperature : Real

structure LogarithmicDefectThermodynamicsContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedDefect : Defect
  spatialDimension : Nat
  boltzmannConstant : Real
  temperature : Real
  coreScale : Real
  systemScale : Real
  coreEnergy : Real
  bareBindingCoefficient : Real
  screenedBindingCoefficient : Real
  positionalEntropyExponent : Real
  validity : ValidityContext Description Regime

namespace LogarithmicDefectThermodynamicsContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Defect : Type uDefect}

/-- The exact proof-free thermodynamic constraint selected by this context. -/
def selectedLogarithmicDefectThermodynamicsConstraint
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    LogarithmicDefectThermodynamicsConstraint Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  spatialDimension := context.spatialDimension
  boltzmannConstant := context.boltzmannConstant
  temperature := context.temperature
  coreScale := context.coreScale
  systemScale := context.systemScale
  coreEnergy := context.coreEnergy
  bareBindingCoefficient := context.bareBindingCoefficient
  screenedBindingCoefficient := context.screenedBindingCoefficient
  positionalEntropyExponent := context.positionalEntropyExponent

/-- The selected thermodynamic constraint together with one source derivation. -/
def selectedLogarithmicDefectThermodynamicsDerivationConstraint
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    LogarithmicDefectThermodynamicsDerivationConstraint
      Description Regime Defect Derivation where
  thermodynamicsConstraint :=
    context.selectedLogarithmicDefectThermodynamicsConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def LogarithmicDefectDomainAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  context.spatialDimension = 2 ∧
    0 < context.boltzmannConstant ∧ 0 < context.temperature ∧
      0 < context.coreScale ∧ context.coreScale < context.systemScale ∧
        0 ≤ context.coreEnergy ∧ 0 < context.bareBindingCoefficient ∧
          0 < context.positionalEntropyExponent

def logarithmicScaleFactor
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  Real.log (context.systemScale / context.coreScale)

def isolatedDefectEnergy
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  context.coreEnergy +
    context.bareBindingCoefficient * context.logarithmicScaleFactor

def positionalEntropy
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  context.boltzmannConstant * context.positionalEntropyExponent *
    context.logarithmicScaleFactor

def isolatedDefectFreeEnergy
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  context.isolatedDefectEnergy - context.temperature * context.positionalEntropy

def bareUnbindingTemperature
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  context.bareBindingCoefficient /
    (context.boltzmannConstant * context.positionalEntropyExponent)

def screenedUnbindingTemperature
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Real :=
  context.screenedBindingCoefficient /
    (context.boltzmannConstant * context.positionalEntropyExponent)

def PairScreeningAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  0 < context.screenedBindingCoefficient ∧
    context.screenedBindingCoefficient ≤ context.bareBindingCoefficient

def ScopedLogarithmicDefectThermodynamicsAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime ∧
    context.LogarithmicDefectDomainAt ∧ context.PairScreeningAt

def NonvacuousLogarithmicDefectThermodynamicsAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  context.ScopedLogarithmicDefectThermodynamicsAt ∧
    0 < context.logarithmicScaleFactor ∧ 0 < context.positionalEntropy

/-- The selected finite-scale screened logarithmic-competition phenomenon. -/
def selectedScreenedLogarithmicCompetitionPhenomenon
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    ScreenedLogarithmicCompetitionPhenomenon Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  coreScale := context.coreScale
  systemScale := context.systemScale
  coreEnergy := context.coreEnergy
  temperature := context.temperature
  logarithmicScaleFactor := context.logarithmicScaleFactor
  positionalEntropy := context.positionalEntropy
  isolatedDefectFreeEnergy := context.isolatedDefectFreeEnergy
  bareUnbindingTemperature := context.bareUnbindingTemperature
  screenedUnbindingTemperature := context.screenedUnbindingTemperature

/--
Direct content of completed logarithmic thermodynamics: the selected
finite-scale entropy competition is inhabited and screening lowers the
selected threshold bound.
-/
def NonvacuousScreenedLogarithmicCompetitionAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  0 < context.logarithmicScaleFactor ∧
    0 < context.positionalEntropy ∧
      context.screenedUnbindingTemperature ≤
        context.bareUnbindingTemperature ∧
          context.isolatedDefectFreeEnergy =
            context.coreEnergy +
              (context.bareBindingCoefficient -
                context.temperature * context.boltzmannConstant *
                  context.positionalEntropyExponent) *
                context.logarithmicScaleFactor

/--
Ordinary structural explanation requires the complete scoped nonvacuous
thermodynamic route for the exact selected finite-scale data.
-/
def toStructuralExplanationContext
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    StructuralExplanationContext
      (LogarithmicDefectThermodynamicsContext Description Regime Defect)
      (LogarithmicDefectThermodynamicsConstraint Description Regime Defect)
      (ScreenedLogarithmicCompetitionPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          candidate.selectedLogarithmicDefectThermodynamicsConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousLogarithmicDefectThermodynamicsAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon =
          candidate.selectedScreenedLogarithmicCompetitionPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousScreenedLogarithmicCompetitionAt

/--
Source-sensitive explanation adds one independently realized paper-local
derivation to the same complete finite-scale thermodynamic route.
-/
def toSourceStructuralExplanationContext
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (LogarithmicDefectThermodynamicsContext Description Regime Defect)
      (LogarithmicDefectThermodynamicsDerivationConstraint
        Description Regime Defect Derivation)
      (ScreenedLogarithmicCompetitionPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedLogarithmicDefectThermodynamicsDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate
                context.selectedLogarithmicDefectThermodynamicsConstraint
                  regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

/-- Structural explanation of the selected screened logarithmic competition. -/
def DirectStructuralLogarithmicDefectThermodynamicsExplanationAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedScreenedLogarithmicCompetitionPhenomenon
      context.selectedRegime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedScreenedLogarithmicCompetitionPhenomenon
        context.selectedRegime

theorem isolated_defect_free_energy_retains_logarithmic_competition
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect) :
    context.isolatedDefectFreeEnergy =
      context.coreEnergy +
        (context.bareBindingCoefficient -
          context.temperature * context.boltzmannConstant *
            context.positionalEntropyExponent) *
          context.logarithmicScaleFactor := by
  unfold isolatedDefectFreeEnergy isolatedDefectEnergy positionalEntropy
  ring

theorem logarithmic_scale_factor_positive_in_domain
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (domain : context.LogarithmicDefectDomainAt) :
    0 < context.logarithmicScaleFactor := by
  have corePositive : 0 < context.coreScale := domain.2.2.2.1
  have large : context.coreScale < context.systemScale := domain.2.2.2.2.1
  unfold logarithmicScaleFactor
  apply Real.log_pos
  exact (one_lt_div corePositive).2 large

theorem scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (established : context.ScopedLogarithmicDefectThermodynamicsAt) :
    context.NonvacuousLogarithmicDefectThermodynamicsAt := by
  have domain := established.2.1
  have scale := context.logarithmic_scale_factor_positive_in_domain domain
  refine ⟨established, scale, ?_⟩
  unfold positionalEntropy
  exact mul_pos (mul_pos domain.2.1 domain.2.2.2.2.2.2.2) scale

theorem logarithmic_binding_keeps_isolated_defect_cost_positive_below_threshold
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (domain : context.LogarithmicDefectDomainAt)
    (cold : context.temperature < context.bareUnbindingTemperature) :
    0 < context.isolatedDefectFreeEnergy := by
  have boltzmann : 0 < context.boltzmannConstant := domain.2.1
  have entropyExponent : 0 < context.positionalEntropyExponent :=
    domain.2.2.2.2.2.2.2
  have entropyCoefficient :
      0 < context.boltzmannConstant * context.positionalEntropyExponent :=
    mul_pos boltzmann entropyExponent
  have bindingDominates :
      0 < context.bareBindingCoefficient -
        context.temperature * context.boltzmannConstant *
          context.positionalEntropyExponent := by
    have threshold :=
      (lt_div_iff₀ entropyCoefficient).1 cold
    nlinarith
  have scalePositive := context.logarithmic_scale_factor_positive_in_domain domain
  rw [context.isolated_defect_free_energy_retains_logarithmic_competition]
  exact add_pos_of_nonneg_of_pos domain.2.2.2.2.2.1
    (mul_pos bindingDominates scalePositive)

theorem positional_entropy_overcomes_core_cost_above_threshold_at_large_scale
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (domain : context.LogarithmicDefectDomainAt)
    (hot : context.bareUnbindingTemperature < context.temperature)
    (largeEnough :
      context.coreEnergy <
        (context.temperature * context.boltzmannConstant *
            context.positionalEntropyExponent -
          context.bareBindingCoefficient) *
          context.logarithmicScaleFactor) :
    context.isolatedDefectFreeEnergy < 0 := by
  have boltzmann : 0 < context.boltzmannConstant := domain.2.1
  have entropyExponent : 0 < context.positionalEntropyExponent :=
    domain.2.2.2.2.2.2.2
  have entropyCoefficient :
      0 < context.boltzmannConstant * context.positionalEntropyExponent :=
    mul_pos boltzmann entropyExponent
  have entropyDominates :
      context.bareBindingCoefficient <
        context.temperature * context.boltzmannConstant *
          context.positionalEntropyExponent := by
    have threshold := (div_lt_iff₀ entropyCoefficient).1 hot
    nlinarith
  rw [context.isolated_defect_free_energy_retains_logarithmic_competition]
  nlinarith [entropyDominates]

theorem pair_screening_lowers_the_bare_unbinding_temperature_bound
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (domain : context.LogarithmicDefectDomainAt)
    (screening : context.PairScreeningAt) :
    context.screenedUnbindingTemperature ≤ context.bareUnbindingTemperature := by
  have coefficient :
      0 < context.boltzmannConstant * context.positionalEntropyExponent :=
    mul_pos domain.2.1 domain.2.2.2.2.2.2.2
  unfold screenedUnbindingTemperature bareUnbindingTemperature
  exact (div_le_div_iff_of_pos_right coefficient).2 screening.2

theorem nonvacuous_logarithmic_thermodynamics_retains_entropy_and_screening
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (nonvacuous : context.NonvacuousLogarithmicDefectThermodynamicsAt) :
    0 < context.logarithmicScaleFactor ∧
      0 < context.positionalEntropy ∧
        context.screenedUnbindingTemperature ≤
          context.bareUnbindingTemperature :=
  ⟨nonvacuous.2.1, nonvacuous.2.2,
    context.pair_screening_lowers_the_bare_unbinding_temperature_bound
      nonvacuous.1.2.1 nonvacuous.1.2.2⟩

/--
The complete scoped thermodynamic route establishes the direct inhabited
screened logarithmic-competition phenomenon.
-/
theorem
    nonvacuous_logarithmic_thermodynamics_establishes_screened_competition
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (nonvacuous : context.NonvacuousLogarithmicDefectThermodynamicsAt) :
    context.NonvacuousScreenedLogarithmicCompetitionAt := by
  have retained :=
    context.nonvacuous_logarithmic_thermodynamics_retains_entropy_and_screening
      nonvacuous
  exact ⟨retained.1, retained.2.1, retained.2.2,
    context.isolated_defect_free_energy_retains_logarithmic_competition⟩

/--
A complete scoped thermodynamic route structurally explains the selected
inhabited screened logarithmic competition.
-/
theorem
    nonvacuous_logarithmic_thermodynamics_realizes_structural_logarithmic_defect_thermodynamics_explanation
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (nonvacuous : context.NonvacuousLogarithmicDefectThermodynamicsAt) :
    context.DirectStructuralLogarithmicDefectThermodynamicsExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext
    context context.selectedLogarithmicDefectThermodynamicsConstraint
      context.selectedScreenedLogarithmicCompetitionPhenomenon
        context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_logarithmic_thermodynamics_establishes_screened_competition
          candidate candidateNonvacuous⟩

/--
A realized paper-local derivation and raw scoped thermodynamic route give the
source-sensitive explanation without consuming an ordinary explanation.
-/
theorem
    source_derivation_and_nonvacuous_logarithmic_thermodynamics_realize_source_structural_logarithmic_defect_thermodynamics_explanation
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousLogarithmicDefectThermodynamicsAt) :
    context.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedLogarithmicDefectThermodynamicsDerivationConstraint
      sourceDerivation derivationObtains)
    context.selectedScreenedLogarithmicCompetitionPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_logarithmic_thermodynamics_establishes_screened_competition
          candidate candidateNonvacuous⟩

/-- A source-sensitive thermodynamic explanation exposes its derivation. -/
theorem
    source_structural_logarithmic_thermodynamics_explanation_exposes_derivation
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_logarithmic_thermodynamics_explanation_entails_ordinary_explanation
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralLogarithmicDefectThermodynamicsExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameContext, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        nonvacuous⟩
  exact
    context
      |>.nonvacuous_logarithmic_thermodynamics_realizes_structural_logarithmic_defect_thermodynamics_explanation
        nonvacuous

/-- Ordinary structural explanation entails the direct competition result. -/
theorem
    structural_logarithmic_thermodynamics_explanation_entails_screened_competition
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (explanation :
      context.DirectStructuralLogarithmicDefectThermodynamicsExplanationAt) :
    context.NonvacuousScreenedLogarithmicCompetitionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      context.toStructuralExplanationContext
      context context.selectedScreenedLogarithmicCompetitionPhenomenon
        context.selectedRegime explanation
  exact obtains.2.2.2

theorem scoped_logarithmic_defect_data_are_retained
    (context :
      LogarithmicDefectThermodynamicsContext Description Regime Defect)
    (established : context.ScopedLogarithmicDefectThermodynamicsAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime ∧
      context.LogarithmicDefectDomainAt ∧ context.PairScreeningAt :=
  established

namespace Countermodels

private def testValidity : ValidityContext Unit Unit where
  validAt := fun _ _ => True

noncomputable def screenedBoundPair :
    LogarithmicDefectThermodynamicsContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  spatialDimension := 2
  boltzmannConstant := 1
  temperature := 1
  coreScale := 1
  systemScale := Real.exp 2
  coreEnergy := 1
  bareBindingCoefficient := 4
  screenedBindingCoefficient := 2
  positionalEntropyExponent := 2
  validity := testValidity

theorem screened_bound_pair_exhibits_nonvacuous_logarithmic_thermodynamics :
    screenedBoundPair.ScopedLogarithmicDefectThermodynamicsAt ∧
      screenedBoundPair.screenedUnbindingTemperature <
        screenedBoundPair.bareUnbindingTemperature ∧
      0 < screenedBoundPair.isolatedDefectFreeEnergy := by
  norm_num [ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectDomainAt, PairScreeningAt,
    screenedUnbindingTemperature, bareUnbindingTemperature,
    isolatedDefectFreeEnergy, isolatedDefectEnergy, positionalEntropy,
    logarithmicScaleFactor, screenedBoundPair, testValidity,
    Real.log_exp, Real.exp_pos]
  exact ⟨(by norm_num : (1 : Real) < 2), (by norm_num : (0 : Real) < 5)⟩

theorem screened_bound_pair_realizes_nonvacuous_thermodynamic_contract :
    screenedBoundPair.NonvacuousLogarithmicDefectThermodynamicsAt :=
  screenedBoundPair.scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
    screened_bound_pair_exhibits_nonvacuous_logarithmic_thermodynamics.1

/-- A deliberately unrealized source token for the provenance countermodel. -/
inductive MissingLogarithmicDefectDerivation where
  | absent
deriving DecidableEq, Repr

def missingLogarithmicDefectDerivationObtains :
    MissingLogarithmicDefectDerivation -> Prop :=
  fun _sourceDerivation => False

/--
A complete finite-scale thermodynamic route and ordinary explanation do not
manufacture a paper-local derivation.
-/
theorem
    completed_logarithmic_thermodynamics_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    screenedBoundPair.NonvacuousLogarithmicDefectThermodynamicsAt /\
      screenedBoundPair.DirectStructuralLogarithmicDefectThermodynamicsExplanationAt /\
        ¬screenedBoundPair.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
          .absent missingLogarithmicDefectDerivationObtains := by
  have nonvacuous :
      screenedBoundPair.NonvacuousLogarithmicDefectThermodynamicsAt :=
    screened_bound_pair_realizes_nonvacuous_thermodynamic_contract
  refine ⟨nonvacuous, ?_, ?_⟩
  · exact
      screenedBoundPair
        |>.nonvacuous_logarithmic_thermodynamics_realizes_structural_logarithmic_defect_thermodynamics_explanation
          nonvacuous
  · intro sourceExplanation
    have missing :=
      screenedBoundPair
        |>.source_structural_logarithmic_thermodynamics_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

noncomputable def hotFiniteSystemWithLargeCore :
    LogarithmicDefectThermodynamicsContext Unit Unit Unit :=
  { screenedBoundPair with temperature := 3, coreEnergy := 5 }

theorem a_temperature_above_the_bare_threshold_does_not_remove_core_cost_at_finite_scale :
    hotFiniteSystemWithLargeCore.LogarithmicDefectDomainAt ∧
      hotFiniteSystemWithLargeCore.bareUnbindingTemperature <
        hotFiniteSystemWithLargeCore.temperature ∧
      0 < hotFiniteSystemWithLargeCore.isolatedDefectFreeEnergy := by
  norm_num [LogarithmicDefectDomainAt, bareUnbindingTemperature,
    isolatedDefectFreeEnergy, isolatedDefectEnergy, positionalEntropy,
    logarithmicScaleFactor, hotFiniteSystemWithLargeCore,
    screenedBoundPair, Real.log_exp, Real.exp_pos]
  exact ⟨(by norm_num : (2 : Real) < 3), (by norm_num : (0 : Real) < 1)⟩

noncomputable def entropyFreeLogarithmicDefect :
    LogarithmicDefectThermodynamicsContext Unit Unit Unit :=
  { screenedBoundPair with temperature := 3, positionalEntropyExponent := 0 }

theorem logarithmic_binding_without_positional_entropy_does_not_drive_unbinding :
    entropyFreeLogarithmicDefect.isolatedDefectEnergy =
        entropyFreeLogarithmicDefect.isolatedDefectFreeEnergy ∧
      0 < entropyFreeLogarithmicDefect.isolatedDefectFreeEnergy ∧
      ¬entropyFreeLogarithmicDefect.LogarithmicDefectDomainAt := by
  norm_num [LogarithmicDefectDomainAt, isolatedDefectFreeEnergy,
    isolatedDefectEnergy, positionalEntropy, logarithmicScaleFactor,
    entropyFreeLogarithmicDefect, screenedBoundPair, Real.log_exp,
    Real.exp_pos]

theorem logarithmic_scale_without_entropy_is_not_nonvacuous_thermodynamics :
    0 < entropyFreeLogarithmicDefect.logarithmicScaleFactor ∧
      entropyFreeLogarithmicDefect.positionalEntropy = 0 ∧
        ¬entropyFreeLogarithmicDefect.NonvacuousLogarithmicDefectThermodynamicsAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [logarithmicScaleFactor, entropyFreeLogarithmicDefect,
      screenedBoundPair, Real.log_exp, Real.exp_pos]
  · norm_num [positionalEntropy, entropyFreeLogarithmicDefect,
      screenedBoundPair]
  · intro nonvacuous
    have entropy := nonvacuous.2.2
    norm_num [positionalEntropy, entropyFreeLogarithmicDefect,
      screenedBoundPair] at entropy

inductive PhysicalLogDescription where
  | kosterlitzThoulessPlanarXYScalarVortexGas
  | halperinNelsonTriangularElasticDislocationGas
  | halperinNelsonIntermediateHexatic
  | halperinNelsonPinnedEpitaxialSolid
  | youngTriangularVectorCoulombGas
  | youngGeneralAnisotropicVectorCoulombGas
  | squareCrystalExtrapolation
  | screenedChargedSuperconductingFilm
deriving DecidableEq, Repr

inductive PhysicalLogRegime where
  | kosterlitzThoulessColdBoundVortexPhase
  | kosterlitzThoulessHotFreeVortexPhase
  | halperinNelsonColdBoundDislocationSolid
  | halperinNelsonIntermediateFreeDislocationHexatic
  | halperinNelsonHighTemperatureFreeDisclinationFluid
  | halperinNelsonPinnedPeriodicSubstrate
  | youngColdBoundTriangularDislocationSolid
  | youngCriticalSolidSide
  | youngHighDensityUncontrolledFlow
  | screenedChargedFilmRegime
deriving DecidableEq, Repr

inductive PhysicalLogDefect where
  | kosterlitzThoulessPositiveScalarVortex
  | kosterlitzThoulessNegativeScalarAntivortex
  | halperinNelsonPositivePrimitiveBurgersDislocation
  | halperinNelsonNegativePrimitiveBurgersDislocation
  | halperinNelsonPositiveSixfoldDisclination
  | halperinNelsonNegativeSixfoldDisclination
  | youngPositivePrimitiveBurgersDislocation
  | youngNegativePrimitiveBurgersDislocation
  | youngSecondPrimitiveBurgersDislocation
  | youngThirdPrimitiveBurgersDislocation
  | screenedChargedFiniteEnergyFluxLine
deriving DecidableEq, Repr

inductive PhysicalLogSource where
  | kosterlitzThouless1973ScalarVortexEnergyEntropy
  | halperinNelson1978TriangularElasticDislocations
  | young1979TriangularVectorCoulombGas
deriving DecidableEq, Repr

inductive PhysicalLogSourceBridge where
  | kosterlitzThoulessNearestNeighborCompactPlanarAngle
  | kosterlitzThoulessRankOneIntegerVortexCharge
  | kosterlitzThoulessNeutralOppositeVortexPair
  | kosterlitzThoulessAreaCountingPositionalEntropy
  | kosterlitzThoulessZeroCoreEnergyIdealization
  | kosterlitzThoulessMeanFieldDipoleScreening
  | kosterlitzThoulessBareEstimateOnlyUpperBound
  | kosterlitzThoulessNoConventionalPositiveTemperatureOrder
  | halperinNelsonTriangularContinuumElasticity
  | halperinNelsonSmoothPhononAndDislocationDecomposition
  | halperinNelsonRankTwoNeutralBurgersCharges
  | halperinNelsonFiniteDislocationCoreEnergy
  | halperinNelsonEqualRadialAndAngularElasticForces
  | halperinNelsonQuadraticFugacityRecursion
  | halperinNelsonCriticalElasticCouplingSixteenPi
  | halperinNelsonIntermediateSixfoldOrientationalOrder
  | halperinNelsonHigherDisclinationUnbindingTransition
  | halperinNelsonDislocationIsBoundDisclinationDipole
  | halperinNelsonPeriodicSubstrateFloatingAndPinnedPhases
  | halperinNelsonFirstOrderAndPrematureDisclinationsUnexcluded
  | youngTriangularLatticeDualHexagonalDislocations
  | youngRankTwoNeutralVectorCoulombGas
  | youngSixPrimitiveBurgersDirections
  | youngTwoPrimitiveVectorsFuseToThirdPrimitive
  | youngRadialAndAngularForcesBothEssential
  | youngGeneralUnequalRadialAndAngularInteractions
  | youngSelfConsistentDielectricPairScreening
  | youngUniversalRenormalizedCouplingTwoOverPi
  | youngCriticalExponentDependsOnInteractionRatio
  | youngPhysicalTriangularExponentPointThreeSixNineSix
  | youngSolidSideAnalysisOnly
  | youngSquareLatticeCalculationIncomplete
  | youngBulkVacancyAndInterstitialContributionsOmitted
  | youngHighDensityAlternativeFlowNotExcluded
deriving DecidableEq, Repr

inductive PhysicalLogScopeObligation where
  | selectedChargeRank
  | selectedCoreEnergyConvention
  | selectedEntropyCountingConvention
  | strictPairScreening
  | sourceCriticalCouplingNormalization
  | sourceCriticalExponent
  | higherDisclinationTransition
  | periodicSubstrateOrientationalBias
  | exactTransitionFromBareEstimate
  | alternativeFirstOrderMelting
  | prematureDisclinationUnbinding
  | completeSquareLatticeAnalysis
  | completePhysicalBulkModulus
  | highDensityDislocationFlow
deriving DecidableEq, Repr

inductive PhysicalLogScopeStatus where
  | scalarVortexChargeRankOne
  | vectorBurgersChargeRankTwo
  | zeroVortexCoreIsSelectedIdealization
  | positiveCrystalDislocationCoreRetained
  | planarAreaCountingEntropyExponentOne
  | twoDimensionalLengthCountingEntropyExponentTwo
  | positiveDipolesStrictlyReduceBinding
  | bareVortexEstimateIsOnlyAnUpperBound
  | halperinNelsonCriticalElasticNormalizationSixteenPi
  | youngRenormalizedVectorNormalizationTwoOverPi
  | halperinNelsonApproximateExponentPointFourFourEightOneSeven
  | youngApproximateExponentPointThreeSixNineSix
  | higherSixfoldDisclinationTransitionIsSeparate
  | periodicSubstrateCanChangeOrientationalTransition
  | firstOrderMeltingRemainsUnexcluded
  | prematureDisclinationUnbindingRemainsUnexcluded
  | squareLatticeCalculationRemainsIncomplete
  | physicalBulkVacancyAndInterstitialCorrectionsOmitted
  | highDensityDislocationFlowRemainsUncontrolled
  | outsideOriginalSourceScope
deriving DecidableEq, Repr

inductive PhysicalLogInterpretiveClaim where
  | kosterlitzThoulessBareEstimateIsExactTransition
  | halperinNelsonAllMeltingMustBeContinuous
  | halperinNelsonFirstOrderMeltingAlternative
  | halperinNelsonPrematureDisclinationAlternative
  | youngSquareLatticeCriticalExponentFullyDerived
  | youngPhysicalBulkModulusFullyCalculated
  | youngHighDensityAlternativeFlow
  | scalarVortexNeutralityEstablished
  | triangularVectorBurgersNeutralityEstablished
  | physicalTriangularAngularInteractionEstablished
deriving DecidableEq, Repr

def physicalLogSourceBridges :
    PhysicalLogSource → List PhysicalLogSourceBridge
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy =>
      [.kosterlitzThoulessNearestNeighborCompactPlanarAngle,
        .kosterlitzThoulessRankOneIntegerVortexCharge,
        .kosterlitzThoulessNeutralOppositeVortexPair,
        .kosterlitzThoulessAreaCountingPositionalEntropy,
        .kosterlitzThoulessZeroCoreEnergyIdealization,
        .kosterlitzThoulessMeanFieldDipoleScreening,
        .kosterlitzThoulessBareEstimateOnlyUpperBound,
        .kosterlitzThoulessNoConventionalPositiveTemperatureOrder]
  | .halperinNelson1978TriangularElasticDislocations =>
      [.halperinNelsonTriangularContinuumElasticity,
        .halperinNelsonSmoothPhononAndDislocationDecomposition,
        .halperinNelsonRankTwoNeutralBurgersCharges,
        .halperinNelsonFiniteDislocationCoreEnergy,
        .halperinNelsonEqualRadialAndAngularElasticForces,
        .halperinNelsonQuadraticFugacityRecursion,
        .halperinNelsonCriticalElasticCouplingSixteenPi,
        .halperinNelsonIntermediateSixfoldOrientationalOrder,
        .halperinNelsonHigherDisclinationUnbindingTransition,
        .halperinNelsonDislocationIsBoundDisclinationDipole,
        .halperinNelsonPeriodicSubstrateFloatingAndPinnedPhases,
        .halperinNelsonFirstOrderAndPrematureDisclinationsUnexcluded]
  | .young1979TriangularVectorCoulombGas =>
      [.youngTriangularLatticeDualHexagonalDislocations,
        .youngRankTwoNeutralVectorCoulombGas,
        .youngSixPrimitiveBurgersDirections,
        .youngTwoPrimitiveVectorsFuseToThirdPrimitive,
        .youngRadialAndAngularForcesBothEssential,
        .youngGeneralUnequalRadialAndAngularInteractions,
        .youngSelfConsistentDielectricPairScreening,
        .youngUniversalRenormalizedCouplingTwoOverPi,
        .youngCriticalExponentDependsOnInteractionRatio,
        .youngPhysicalTriangularExponentPointThreeSixNineSix,
        .youngSolidSideAnalysisOnly,
        .youngSquareLatticeCalculationIncomplete,
        .youngBulkVacancyAndInterstitialContributionsOmitted,
        .youngHighDensityAlternativeFlowNotExcluded]

def physicalLogSourceBridgeAt
    (source : PhysicalLogSource) (bridge : PhysicalLogSourceBridge) : Prop :=
  bridge ∈ physicalLogSourceBridges source

def physicalLogSourceChargeRankAt : PhysicalLogSource → Nat
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 1
  | .halperinNelson1978TriangularElasticDislocations => 2
  | .young1979TriangularVectorCoulombGas => 2

def physicalLogDefectChargeRankAt : PhysicalLogDefect → Nat
  | .kosterlitzThoulessPositiveScalarVortex => 1
  | .kosterlitzThoulessNegativeScalarAntivortex => 1
  | .halperinNelsonPositiveSixfoldDisclination => 1
  | .halperinNelsonNegativeSixfoldDisclination => 1
  | .screenedChargedFiniteEnergyFluxLine => 1
  | _ => 2

def physicalLogDefectChargeAt : PhysicalLogDefect → Int × Int
  | .kosterlitzThoulessPositiveScalarVortex => (1, 0)
  | .kosterlitzThoulessNegativeScalarAntivortex => (-1, 0)
  | .halperinNelsonPositivePrimitiveBurgersDislocation => (1, 0)
  | .halperinNelsonNegativePrimitiveBurgersDislocation => (-1, 0)
  | .halperinNelsonPositiveSixfoldDisclination => (1, 0)
  | .halperinNelsonNegativeSixfoldDisclination => (-1, 0)
  | .youngPositivePrimitiveBurgersDislocation => (1, 0)
  | .youngNegativePrimitiveBurgersDislocation => (-1, 0)
  | .youngSecondPrimitiveBurgersDislocation => (-1, 1)
  | .youngThirdPrimitiveBurgersDislocation => (0, 1)
  | .screenedChargedFiniteEnergyFluxLine => (1, 0)

def physicalLogSourceDefects : PhysicalLogSource → List PhysicalLogDefect
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy =>
      [.kosterlitzThoulessPositiveScalarVortex,
        .kosterlitzThoulessNegativeScalarAntivortex]
  | .halperinNelson1978TriangularElasticDislocations =>
      [.halperinNelsonPositivePrimitiveBurgersDislocation,
        .halperinNelsonNegativePrimitiveBurgersDislocation,
        .halperinNelsonPositiveSixfoldDisclination,
        .halperinNelsonNegativeSixfoldDisclination]
  | .young1979TriangularVectorCoulombGas =>
      [.youngPositivePrimitiveBurgersDislocation,
        .youngNegativePrimitiveBurgersDislocation,
        .youngSecondPrimitiveBurgersDislocation,
        .youngThirdPrimitiveBurgersDislocation]

def physicalLogSourcePrimaryDefectAt : PhysicalLogSource → PhysicalLogDefect
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy =>
      .kosterlitzThoulessPositiveScalarVortex
  | .halperinNelson1978TriangularElasticDislocations =>
      .halperinNelsonPositivePrimitiveBurgersDislocation
  | .young1979TriangularVectorCoulombGas =>
      .youngPositivePrimitiveBurgersDislocation

def physicalLogSourceOppositeDefectAt : PhysicalLogSource → PhysicalLogDefect
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy =>
      .kosterlitzThoulessNegativeScalarAntivortex
  | .halperinNelson1978TriangularElasticDislocations =>
      .halperinNelsonNegativePrimitiveBurgersDislocation
  | .young1979TriangularVectorCoulombGas =>
      .youngNegativePrimitiveBurgersDislocation

def physicalLogSourceEntropyExponentAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 1
  | .halperinNelson1978TriangularElasticDislocations => 2
  | .young1979TriangularVectorCoulombGas => 2

def physicalLogSourceCoreEnergyAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 0
  | .halperinNelson1978TriangularElasticDislocations => 1
  | .young1979TriangularVectorCoulombGas => 2

def physicalLogSourceBareBindingAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 4
  | .halperinNelson1978TriangularElasticDislocations => 8
  | .young1979TriangularVectorCoulombGas => 6

def physicalLogSourceScreenedBindingAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 2
  | .halperinNelson1978TriangularElasticDislocations => 4
  | .young1979TriangularVectorCoulombGas => 3

def physicalLogSourceCriticalCouplingAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => Real.pi
  | .halperinNelson1978TriangularElasticDislocations => 16 * Real.pi
  | .young1979TriangularVectorCoulombGas => 2 / Real.pi

def physicalLogSourceApproximateExponentAt : PhysicalLogSource → Real
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy => 0
  | .halperinNelson1978TriangularElasticDislocations =>
      (44817 : Real) / 100000
  | .young1979TriangularVectorCoulombGas => (3696 : Real) / 10000

def physicalLogSourceDescriptionAt
    (source : PhysicalLogSource) (description : PhysicalLogDescription) :
    Prop :=
  (source = .kosterlitzThouless1973ScalarVortexEnergyEntropy ∧
      description = .kosterlitzThoulessPlanarXYScalarVortexGas) ∨
    (source = .halperinNelson1978TriangularElasticDislocations ∧
      description = .halperinNelsonTriangularElasticDislocationGas) ∨
      (source = .young1979TriangularVectorCoulombGas ∧
        description = .youngTriangularVectorCoulombGas)

def physicalLogBoundRegimeAt
    (source : PhysicalLogSource) (regime : PhysicalLogRegime) : Prop :=
  (source = .kosterlitzThouless1973ScalarVortexEnergyEntropy ∧
      regime = .kosterlitzThoulessColdBoundVortexPhase) ∨
    (source = .halperinNelson1978TriangularElasticDislocations ∧
      regime = .halperinNelsonColdBoundDislocationSolid) ∨
      (source = .young1979TriangularVectorCoulombGas ∧
        regime = .youngColdBoundTriangularDislocationSolid)

def physicalLogValidity :
    ValidityContext PhysicalLogDescription PhysicalLogRegime where
  validAt := fun description regime =>
    (description = .kosterlitzThoulessPlanarXYScalarVortexGas ∧
        regime = .kosterlitzThoulessColdBoundVortexPhase) ∨
      (description = .halperinNelsonTriangularElasticDislocationGas ∧
        regime = .halperinNelsonColdBoundDislocationSolid) ∨
        (description = .youngTriangularVectorCoulombGas ∧
          regime = .youngColdBoundTriangularDislocationSolid)

def physicalLogNeutralPairAt
    (source : PhysicalLogSource) (left right : PhysicalLogDefect) : Prop :=
  left ∈ physicalLogSourceDefects source ∧
    right ∈ physicalLogSourceDefects source ∧ left ≠ right ∧
      (physicalLogDefectChargeAt left).1 +
          (physicalLogDefectChargeAt right).1 = 0 ∧
        (physicalLogDefectChargeAt left).2 +
          (physicalLogDefectChargeAt right).2 = 0

def physicalLogRequiredBridgeAt : PhysicalLogSource → PhysicalLogSourceBridge
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy =>
      .kosterlitzThoulessRankOneIntegerVortexCharge
  | .halperinNelson1978TriangularElasticDislocations =>
      .halperinNelsonRankTwoNeutralBurgersCharges
  | .young1979TriangularVectorCoulombGas =>
      .youngRadialAndAngularForcesBothEssential

def physicalLogScopeStatusAt :
    PhysicalLogSource → PhysicalLogScopeObligation → PhysicalLogScopeStatus
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy,
      .selectedChargeRank => .scalarVortexChargeRankOne
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy,
      .selectedCoreEnergyConvention => .zeroVortexCoreIsSelectedIdealization
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy,
      .selectedEntropyCountingConvention =>
        .planarAreaCountingEntropyExponentOne
  | .kosterlitzThouless1973ScalarVortexEnergyEntropy,
      .exactTransitionFromBareEstimate =>
        .bareVortexEstimateIsOnlyAnUpperBound
  | .halperinNelson1978TriangularElasticDislocations,
      .selectedChargeRank => .vectorBurgersChargeRankTwo
  | .halperinNelson1978TriangularElasticDislocations,
      .selectedCoreEnergyConvention =>
        .positiveCrystalDislocationCoreRetained
  | .halperinNelson1978TriangularElasticDislocations,
      .selectedEntropyCountingConvention =>
        .twoDimensionalLengthCountingEntropyExponentTwo
  | .halperinNelson1978TriangularElasticDislocations,
      .sourceCriticalCouplingNormalization =>
        .halperinNelsonCriticalElasticNormalizationSixteenPi
  | .halperinNelson1978TriangularElasticDislocations,
      .sourceCriticalExponent =>
        .halperinNelsonApproximateExponentPointFourFourEightOneSeven
  | .halperinNelson1978TriangularElasticDislocations,
      .higherDisclinationTransition =>
        .higherSixfoldDisclinationTransitionIsSeparate
  | .halperinNelson1978TriangularElasticDislocations,
      .periodicSubstrateOrientationalBias =>
        .periodicSubstrateCanChangeOrientationalTransition
  | .halperinNelson1978TriangularElasticDislocations,
      .alternativeFirstOrderMelting => .firstOrderMeltingRemainsUnexcluded
  | .halperinNelson1978TriangularElasticDislocations,
      .prematureDisclinationUnbinding =>
        .prematureDisclinationUnbindingRemainsUnexcluded
  | .young1979TriangularVectorCoulombGas,
      .selectedChargeRank => .vectorBurgersChargeRankTwo
  | .young1979TriangularVectorCoulombGas,
      .selectedCoreEnergyConvention =>
        .positiveCrystalDislocationCoreRetained
  | .young1979TriangularVectorCoulombGas,
      .selectedEntropyCountingConvention =>
        .twoDimensionalLengthCountingEntropyExponentTwo
  | .young1979TriangularVectorCoulombGas,
      .sourceCriticalCouplingNormalization =>
        .youngRenormalizedVectorNormalizationTwoOverPi
  | .young1979TriangularVectorCoulombGas,
      .sourceCriticalExponent =>
        .youngApproximateExponentPointThreeSixNineSix
  | .young1979TriangularVectorCoulombGas,
      .completeSquareLatticeAnalysis =>
        .squareLatticeCalculationRemainsIncomplete
  | .young1979TriangularVectorCoulombGas,
      .completePhysicalBulkModulus =>
        .physicalBulkVacancyAndInterstitialCorrectionsOmitted
  | .young1979TriangularVectorCoulombGas,
      .highDensityDislocationFlow =>
        .highDensityDislocationFlowRemainsUncontrolled
  | _, .strictPairScreening => .positiveDipolesStrictlyReduceBinding
  | _, _ => .outsideOriginalSourceScope

def physicalLogInterpretationPossibility :
    PossibilityStatusContext PhysicalLogInterpretiveClaim PhysicalLogSource
    where
  consideredPossibleAt := fun claim source =>
    (claim = .kosterlitzThoulessBareEstimateIsExactTransition ∧
        source = .kosterlitzThouless1973ScalarVortexEnergyEntropy) ∨
      (claim = .halperinNelsonAllMeltingMustBeContinuous ∧
        source = .halperinNelson1978TriangularElasticDislocations) ∨
        (claim = .halperinNelsonFirstOrderMeltingAlternative ∧
          source = .halperinNelson1978TriangularElasticDislocations) ∨
          (claim = .halperinNelsonPrematureDisclinationAlternative ∧
            source = .halperinNelson1978TriangularElasticDislocations) ∨
            (claim = .youngSquareLatticeCriticalExponentFullyDerived ∧
              source = .young1979TriangularVectorCoulombGas) ∨
              (claim = .youngPhysicalBulkModulusFullyCalculated ∧
                source = .young1979TriangularVectorCoulombGas) ∨
                (claim = .youngHighDensityAlternativeFlow ∧
                  source = .young1979TriangularVectorCoulombGas)

def physicalLogInterpretationEstablishment :
    EstablishmentStatusContext PhysicalLogInterpretiveClaim PhysicalLogSource
    where
  establishedAt := fun claim source =>
    (claim = .scalarVortexNeutralityEstablished ∧
        source = .kosterlitzThouless1973ScalarVortexEnergyEntropy) ∨
      (claim = .triangularVectorBurgersNeutralityEstablished ∧
        (source = .halperinNelson1978TriangularElasticDislocations ∨
          source = .young1979TriangularVectorCoulombGas)) ∨
        (claim = .physicalTriangularAngularInteractionEstablished ∧
          source = .young1979TriangularVectorCoulombGas)

noncomputable def physicalKosterlitzScalarVortexContext :
    LogarithmicDefectThermodynamicsContext
      PhysicalLogDescription PhysicalLogRegime PhysicalLogDefect where
  selectedDescription := .kosterlitzThoulessPlanarXYScalarVortexGas
  selectedRegime := .kosterlitzThoulessColdBoundVortexPhase
  selectedDefect := .kosterlitzThoulessPositiveScalarVortex
  spatialDimension := 2
  boltzmannConstant := 1
  temperature := 1
  coreScale := 1
  systemScale := Real.exp 2
  coreEnergy := 0
  bareBindingCoefficient := 4
  screenedBindingCoefficient := 2
  positionalEntropyExponent := 1
  validity := physicalLogValidity

noncomputable def physicalHalperinNelsonTriangularDislocationContext :
    LogarithmicDefectThermodynamicsContext
      PhysicalLogDescription PhysicalLogRegime PhysicalLogDefect where
  selectedDescription := .halperinNelsonTriangularElasticDislocationGas
  selectedRegime := .halperinNelsonColdBoundDislocationSolid
  selectedDefect := .halperinNelsonPositivePrimitiveBurgersDislocation
  spatialDimension := 2
  boltzmannConstant := 1
  temperature := 1
  coreScale := 1
  systemScale := Real.exp 2
  coreEnergy := 1
  bareBindingCoefficient := 8
  screenedBindingCoefficient := 4
  positionalEntropyExponent := 2
  validity := physicalLogValidity

noncomputable def physicalYoungTriangularVectorDislocationContext :
    LogarithmicDefectThermodynamicsContext
      PhysicalLogDescription PhysicalLogRegime PhysicalLogDefect where
  selectedDescription := .youngTriangularVectorCoulombGas
  selectedRegime := .youngColdBoundTriangularDislocationSolid
  selectedDefect := .youngPositivePrimitiveBurgersDislocation
  spatialDimension := 2
  boltzmannConstant := 1
  temperature := 1
  coreScale := 1
  systemScale := Real.exp 2
  coreEnergy := 2
  bareBindingCoefficient := 6
  screenedBindingCoefficient := 3
  positionalEntropyExponent := 2
  validity := physicalLogValidity

def PhysicalSourceLogarithmicDefectThermodynamicsAt
    (source : PhysicalLogSource)
    (context :
      LogarithmicDefectThermodynamicsContext
        PhysicalLogDescription PhysicalLogRegime PhysicalLogDefect)
    (oppositeDefect : PhysicalLogDefect) : Prop :=
  context.NonvacuousLogarithmicDefectThermodynamicsAt ∧
    physicalLogSourceDescriptionAt source context.selectedDescription ∧
      physicalLogBoundRegimeAt source context.selectedRegime ∧
        context.selectedDefect = physicalLogSourcePrimaryDefectAt source ∧
          oppositeDefect = physicalLogSourceOppositeDefectAt source ∧
            physicalLogNeutralPairAt
                source context.selectedDefect oppositeDefect ∧
              physicalLogDefectChargeRankAt context.selectedDefect =
                  physicalLogSourceChargeRankAt source ∧
                context.coreEnergy = physicalLogSourceCoreEnergyAt source ∧
                  context.positionalEntropyExponent =
                      physicalLogSourceEntropyExponentAt source ∧
                    context.bareBindingCoefficient =
                        physicalLogSourceBareBindingAt source ∧
                      context.screenedBindingCoefficient =
                          physicalLogSourceScreenedBindingAt source ∧
                        context.screenedBindingCoefficient <
                            context.bareBindingCoefficient ∧
                          physicalLogSourceBridgeAt source
                            (physicalLogRequiredBridgeAt source)

noncomputable def physicalKosterlitzVectorDefectSubstitution :=
  { physicalKosterlitzScalarVortexContext with
      selectedDefect :=
        PhysicalLogDefect.halperinNelsonPositivePrimitiveBurgersDislocation }

noncomputable def physicalKosterlitzWithoutPositionalEntropy :=
  { physicalKosterlitzScalarVortexContext with
      positionalEntropyExponent := 0 }

noncomputable def physicalKosterlitzWithoutPairScreening :=
  { physicalKosterlitzScalarVortexContext with
      screenedBindingCoefficient := 4 }

noncomputable def physicalKosterlitzChargedFilmSubstitution :=
  { physicalKosterlitzScalarVortexContext with
      selectedDescription :=
        PhysicalLogDescription.screenedChargedSuperconductingFilm,
      selectedDefect := PhysicalLogDefect.screenedChargedFiniteEnergyFluxLine,
      screenedBindingCoefficient := 0 }

noncomputable def physicalHalperinNelsonScalarVortexSubstitution :=
  { physicalHalperinNelsonTriangularDislocationContext with
      selectedDefect :=
        PhysicalLogDefect.kosterlitzThoulessPositiveScalarVortex }

noncomputable def physicalHalperinNelsonWithoutCoreEnergy :=
  { physicalHalperinNelsonTriangularDislocationContext with
      coreEnergy := 0 }

noncomputable def physicalHalperinNelsonDisclinationSubstitution :=
  { physicalHalperinNelsonTriangularDislocationContext with
      selectedDefect :=
        PhysicalLogDefect.halperinNelsonPositiveSixfoldDisclination }

noncomputable def physicalHalperinNelsonPinnedSubstrateSubstitution :=
  { physicalHalperinNelsonTriangularDislocationContext with
      selectedDescription :=
        PhysicalLogDescription.halperinNelsonPinnedEpitaxialSolid,
      selectedRegime := PhysicalLogRegime.halperinNelsonPinnedPeriodicSubstrate }

noncomputable def physicalYoungScalarVortexSubstitution :=
  { physicalYoungTriangularVectorDislocationContext with
      selectedDefect :=
        PhysicalLogDefect.kosterlitzThoulessPositiveScalarVortex }

noncomputable def physicalYoungWithoutAngularInteraction :=
  { physicalYoungTriangularVectorDislocationContext with
      bareBindingCoefficient := 3 }

noncomputable def physicalYoungWithoutPairScreening :=
  { physicalYoungTriangularVectorDislocationContext with
      screenedBindingCoefficient := 6 }

noncomputable def physicalYoungSquareLatticeExtrapolation :=
  { physicalYoungTriangularVectorDislocationContext with
      selectedDescription := PhysicalLogDescription.squareCrystalExtrapolation }

noncomputable def physicalYoungHighDensityFlowSubstitution :=
  { physicalYoungTriangularVectorDislocationContext with
      selectedRegime := PhysicalLogRegime.youngHighDensityUncontrolledFlow }

noncomputable def physicalHotScalarVortexWithFiniteCoreCost :=
  { physicalKosterlitzScalarVortexContext with
      temperature := 5, coreEnergy := 7 }

theorem physical_scalar_vortex_logarithmic_thermodynamics_is_nonvacuous :
    PhysicalSourceLogarithmicDefectThermodynamicsAt
      .kosterlitzThouless1973ScalarVortexEnergyEntropy
        physicalKosterlitzScalarVortexContext
          .kosterlitzThoulessNegativeScalarAntivortex := by
  norm_num [PhysicalSourceLogarithmicDefectThermodynamicsAt,
    NonvacuousLogarithmicDefectThermodynamicsAt,
    ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectDomainAt, PairScreeningAt, logarithmicScaleFactor,
    positionalEntropy, physicalKosterlitzScalarVortexContext,
    physicalLogValidity, physicalLogSourceDescriptionAt,
    physicalLogBoundRegimeAt, physicalLogSourcePrimaryDefectAt,
    physicalLogSourceOppositeDefectAt, physicalLogNeutralPairAt,
    physicalLogSourceDefects, physicalLogDefectChargeAt,
    physicalLogDefectChargeRankAt, physicalLogSourceChargeRankAt,
    physicalLogSourceCoreEnergyAt, physicalLogSourceEntropyExponentAt,
    physicalLogSourceBareBindingAt, physicalLogSourceScreenedBindingAt,
    physicalLogSourceBridgeAt, physicalLogRequiredBridgeAt,
    physicalLogSourceBridges, Real.log_exp, Real.exp_pos]
  simp

theorem physical_triangular_elastic_dislocation_thermodynamics_is_nonvacuous :
    PhysicalSourceLogarithmicDefectThermodynamicsAt
      .halperinNelson1978TriangularElasticDislocations
        physicalHalperinNelsonTriangularDislocationContext
          .halperinNelsonNegativePrimitiveBurgersDislocation := by
  norm_num [PhysicalSourceLogarithmicDefectThermodynamicsAt,
    NonvacuousLogarithmicDefectThermodynamicsAt,
    ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectDomainAt, PairScreeningAt, logarithmicScaleFactor,
    positionalEntropy, physicalHalperinNelsonTriangularDislocationContext,
    physicalLogValidity, physicalLogSourceDescriptionAt,
    physicalLogBoundRegimeAt, physicalLogSourcePrimaryDefectAt,
    physicalLogSourceOppositeDefectAt, physicalLogNeutralPairAt,
    physicalLogSourceDefects, physicalLogDefectChargeAt,
    physicalLogDefectChargeRankAt, physicalLogSourceChargeRankAt,
    physicalLogSourceCoreEnergyAt, physicalLogSourceEntropyExponentAt,
    physicalLogSourceBareBindingAt, physicalLogSourceScreenedBindingAt,
    physicalLogSourceBridgeAt, physicalLogRequiredBridgeAt,
    physicalLogSourceBridges, Real.log_exp, Real.exp_pos]
  simp

theorem physical_triangular_vector_gas_thermodynamics_is_nonvacuous :
    PhysicalSourceLogarithmicDefectThermodynamicsAt
      .young1979TriangularVectorCoulombGas
        physicalYoungTriangularVectorDislocationContext
          .youngNegativePrimitiveBurgersDislocation := by
  norm_num [PhysicalSourceLogarithmicDefectThermodynamicsAt,
    NonvacuousLogarithmicDefectThermodynamicsAt,
    ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectDomainAt, PairScreeningAt, logarithmicScaleFactor,
    positionalEntropy, physicalYoungTriangularVectorDislocationContext,
    physicalLogValidity, physicalLogSourceDescriptionAt,
    physicalLogBoundRegimeAt, physicalLogSourcePrimaryDefectAt,
    physicalLogSourceOppositeDefectAt, physicalLogNeutralPairAt,
    physicalLogSourceDefects, physicalLogDefectChargeAt,
    physicalLogDefectChargeRankAt, physicalLogSourceChargeRankAt,
    physicalLogSourceCoreEnergyAt, physicalLogSourceEntropyExponentAt,
    physicalLogSourceBareBindingAt, physicalLogSourceScreenedBindingAt,
    physicalLogSourceBridgeAt, physicalLogRequiredBridgeAt,
    physicalLogSourceBridges, Real.log_exp, Real.exp_pos]
  simp

theorem scalar_vortex_and_vector_burgers_neutrality_are_physically_distinct :
    physicalLogSourceChargeRankAt
          .kosterlitzThouless1973ScalarVortexEnergyEntropy = 1 ∧
      physicalLogSourceChargeRankAt
          .halperinNelson1978TriangularElasticDislocations = 2 ∧
        physicalLogSourceChargeRankAt
            .young1979TriangularVectorCoulombGas = 2 ∧
          physicalLogNeutralPairAt
              .kosterlitzThouless1973ScalarVortexEnergyEntropy
                .kosterlitzThoulessPositiveScalarVortex
                  .kosterlitzThoulessNegativeScalarAntivortex ∧
            physicalLogNeutralPairAt
                .halperinNelson1978TriangularElasticDislocations
                  .halperinNelsonPositivePrimitiveBurgersDislocation
                    .halperinNelsonNegativePrimitiveBurgersDislocation ∧
              physicalLogNeutralPairAt
                  .young1979TriangularVectorCoulombGas
                    .youngPositivePrimitiveBurgersDislocation
                      .youngNegativePrimitiveBurgersDislocation ∧
                (physicalLogDefectChargeAt
                      .youngPositivePrimitiveBurgersDislocation).1 +
                    (physicalLogDefectChargeAt
                      .youngSecondPrimitiveBurgersDislocation).1 =
                      (physicalLogDefectChargeAt
                        .youngThirdPrimitiveBurgersDislocation).1 ∧
                  (physicalLogDefectChargeAt
                        .youngPositivePrimitiveBurgersDislocation).2 +
                      (physicalLogDefectChargeAt
                        .youngSecondPrimitiveBurgersDislocation).2 =
                        (physicalLogDefectChargeAt
                          .youngThirdPrimitiveBurgersDislocation).2 ∧
                    ¬physicalLogNeutralPairAt
                        .young1979TriangularVectorCoulombGas
                          .youngPositivePrimitiveBurgersDislocation
                            .youngSecondPrimitiveBurgersDislocation := by
  norm_num [physicalLogSourceChargeRankAt, physicalLogNeutralPairAt,
    physicalLogSourceDefects, physicalLogDefectChargeAt]
  simp

theorem source_core_entropy_screening_and_free_energies_are_distinct :
    physicalKosterlitzScalarVortexContext.coreEnergy = 0 ∧
      physicalHalperinNelsonTriangularDislocationContext.coreEnergy = 1 ∧
        physicalYoungTriangularVectorDislocationContext.coreEnergy = 2 ∧
          physicalKosterlitzScalarVortexContext.positionalEntropyExponent = 1 ∧
            physicalHalperinNelsonTriangularDislocationContext.positionalEntropyExponent =
                2 ∧
              physicalYoungTriangularVectorDislocationContext.positionalEntropyExponent =
                  2 ∧
                physicalKosterlitzScalarVortexContext.isolatedDefectFreeEnergy =
                    6 ∧
                  physicalHalperinNelsonTriangularDislocationContext.isolatedDefectFreeEnergy =
                      13 ∧
                    physicalYoungTriangularVectorDislocationContext.isolatedDefectFreeEnergy =
                        10 ∧
                      physicalKosterlitzScalarVortexContext.screenedUnbindingTemperature <
                        physicalKosterlitzScalarVortexContext.bareUnbindingTemperature ∧
                        physicalHalperinNelsonTriangularDislocationContext.screenedUnbindingTemperature <
                          physicalHalperinNelsonTriangularDislocationContext.bareUnbindingTemperature ∧
                          physicalYoungTriangularVectorDislocationContext.screenedUnbindingTemperature <
                            physicalYoungTriangularVectorDislocationContext.bareUnbindingTemperature := by
  norm_num [physicalKosterlitzScalarVortexContext,
    physicalHalperinNelsonTriangularDislocationContext,
    physicalYoungTriangularVectorDislocationContext,
    isolatedDefectFreeEnergy, isolatedDefectEnergy, positionalEntropy,
    logarithmicScaleFactor, screenedUnbindingTemperature,
    bareUnbindingTemperature, Real.log_exp, Real.exp_pos]
  exact ⟨rfl, rfl, rfl, (by norm_num : (2 : Real) < 4),
    (by norm_num : (3 : Real) / 2 < 3)⟩

theorem triangular_crystal_critical_normalizations_and_exponents_do_not_collapse :
    physicalLogSourceCriticalCouplingAt
          .kosterlitzThouless1973ScalarVortexEnergyEntropy = Real.pi ∧
      physicalLogSourceCriticalCouplingAt
          .halperinNelson1978TriangularElasticDislocations =
            16 * Real.pi ∧
        physicalLogSourceCriticalCouplingAt
            .young1979TriangularVectorCoulombGas = 2 / Real.pi ∧
          physicalLogSourceCriticalCouplingAt
              .halperinNelson1978TriangularElasticDislocations ≠
            physicalLogSourceCriticalCouplingAt
              .young1979TriangularVectorCoulombGas ∧
            physicalLogSourceApproximateExponentAt
                .halperinNelson1978TriangularElasticDislocations =
                  (44817 : Real) / 100000 ∧
              physicalLogSourceApproximateExponentAt
                  .young1979TriangularVectorCoulombGas =
                    (3696 : Real) / 10000 ∧
                physicalLogSourceApproximateExponentAt
                    .halperinNelson1978TriangularElasticDislocations ≠
                  physicalLogSourceApproximateExponentAt
                    .young1979TriangularVectorCoulombGas := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · change 16 * Real.pi ≠ 2 / Real.pi
    have upper : 2 / Real.pi ≤ (1 : Real) :=
      (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])
    have lower : (1 : Real) < 16 * Real.pi := by
      nlinarith [Real.two_le_pi]
    exact ne_of_gt (lt_of_le_of_lt upper lower)
  · norm_num [physicalLogSourceApproximateExponentAt]

theorem positive_core_cost_prevents_automatic_finite_size_hot_unbinding :
    physicalHotScalarVortexWithFiniteCoreCost.LogarithmicDefectDomainAt ∧
      physicalHotScalarVortexWithFiniteCoreCost.bareUnbindingTemperature <
        physicalHotScalarVortexWithFiniteCoreCost.temperature ∧
        0 < physicalHotScalarVortexWithFiniteCoreCost.isolatedDefectFreeEnergy := by
  norm_num [LogarithmicDefectDomainAt, bareUnbindingTemperature,
    isolatedDefectFreeEnergy, isolatedDefectEnergy, positionalEntropy,
    logarithmicScaleFactor, physicalHotScalarVortexWithFiniteCoreCost,
    physicalKosterlitzScalarVortexContext, Real.log_exp, Real.exp_pos]
  exact (by norm_num : (0 : Real) < 5)

theorem melting_mechanisms_and_calculation_limits_remain_epistemically_open :
    physicalLogInterpretationPossibility.TentativeAt
          physicalLogInterpretationEstablishment
            .kosterlitzThoulessBareEstimateIsExactTransition
              .kosterlitzThouless1973ScalarVortexEnergyEntropy ∧
      physicalLogInterpretationPossibility.TentativeAt
          physicalLogInterpretationEstablishment
            .halperinNelsonFirstOrderMeltingAlternative
              .halperinNelson1978TriangularElasticDislocations ∧
        physicalLogInterpretationPossibility.TentativeAt
            physicalLogInterpretationEstablishment
              .halperinNelsonPrematureDisclinationAlternative
                .halperinNelson1978TriangularElasticDislocations ∧
          physicalLogInterpretationPossibility.TentativeAt
              physicalLogInterpretationEstablishment
                .youngSquareLatticeCriticalExponentFullyDerived
                  .young1979TriangularVectorCoulombGas ∧
            physicalLogInterpretationPossibility.TentativeAt
                physicalLogInterpretationEstablishment
                  .youngPhysicalBulkModulusFullyCalculated
                    .young1979TriangularVectorCoulombGas ∧
              physicalLogInterpretationPossibility.TentativeAt
                  physicalLogInterpretationEstablishment
                    .youngHighDensityAlternativeFlow
                      .young1979TriangularVectorCoulombGas := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLogInterpretationPossibility,
    physicalLogInterpretationEstablishment]

theorem logarithmic_defects_distinguish_scalar_vortices_vector_dislocations_screening_core_cost_and_source_scope :
    physicalKosterlitzScalarVortexContext.selectedDescription ≠
        physicalHalperinNelsonTriangularDislocationContext.selectedDescription ∧
      physicalHalperinNelsonTriangularDislocationContext.selectedDescription ≠
          physicalYoungTriangularVectorDislocationContext.selectedDescription ∧
        physicalKosterlitzScalarVortexContext.selectedDefect ≠
            physicalHalperinNelsonTriangularDislocationContext.selectedDefect ∧
          physicalHalperinNelsonTriangularDislocationContext.selectedDefect ≠
              physicalYoungTriangularVectorDislocationContext.selectedDefect ∧
            physicalLogSourceChargeRankAt
                .kosterlitzThouless1973ScalarVortexEnergyEntropy = 1 ∧
              physicalLogSourceChargeRankAt
                  .halperinNelson1978TriangularElasticDislocations = 2 ∧
                physicalLogSourceChargeRankAt
                    .young1979TriangularVectorCoulombGas = 2 ∧
                  physicalLogNeutralPairAt
                      .kosterlitzThouless1973ScalarVortexEnergyEntropy
                        .kosterlitzThoulessPositiveScalarVortex
                          .kosterlitzThoulessNegativeScalarAntivortex ∧
                    physicalLogNeutralPairAt
                        .halperinNelson1978TriangularElasticDislocations
                          .halperinNelsonPositivePrimitiveBurgersDislocation
                            .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                      physicalLogNeutralPairAt
                          .young1979TriangularVectorCoulombGas
                            .youngPositivePrimitiveBurgersDislocation
                              .youngNegativePrimitiveBurgersDislocation ∧
                        physicalKosterlitzScalarVortexContext.coreEnergy = 0 ∧
                          physicalHalperinNelsonTriangularDislocationContext.coreEnergy =
                              1 ∧
                            physicalYoungTriangularVectorDislocationContext.coreEnergy =
                                2 ∧
                              physicalKosterlitzScalarVortexContext.positionalEntropyExponent =
                                  1 ∧
                                physicalHalperinNelsonTriangularDislocationContext.positionalEntropyExponent =
                                    2 ∧
                                  physicalYoungTriangularVectorDislocationContext.positionalEntropyExponent =
                                      2 ∧
                                    physicalLogSourceBridgeAt
                                        .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                          .kosterlitzThoulessRankOneIntegerVortexCharge ∧
                                      ¬physicalLogSourceBridgeAt
                                          .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                            .halperinNelsonRankTwoNeutralBurgersCharges ∧
                                        physicalLogSourceBridgeAt
                                            .halperinNelson1978TriangularElasticDislocations
                                              .halperinNelsonHigherDisclinationUnbindingTransition ∧
                                          ¬physicalLogSourceBridgeAt
                                              .halperinNelson1978TriangularElasticDislocations
                                                .youngSixPrimitiveBurgersDirections ∧
                                            physicalLogSourceBridgeAt
                                                .young1979TriangularVectorCoulombGas
                                                  .youngRadialAndAngularForcesBothEssential ∧
                                              physicalLogSourceBridgeAt
                                                  .young1979TriangularVectorCoulombGas
                                                    .youngTwoPrimitiveVectorsFuseToThirdPrimitive ∧
                                                ¬physicalLogSourceBridgeAt
                                                    .young1979TriangularVectorCoulombGas
                                                      .kosterlitzThoulessAreaCountingPositionalEntropy ∧
                                                  physicalLogScopeStatusAt
                                                      .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                        .exactTransitionFromBareEstimate =
                                                          .bareVortexEstimateIsOnlyAnUpperBound ∧
                                                    physicalLogScopeStatusAt
                                                        .halperinNelson1978TriangularElasticDislocations
                                                          .higherDisclinationTransition =
                                                            .higherSixfoldDisclinationTransitionIsSeparate ∧
                                                      physicalLogScopeStatusAt
                                                          .halperinNelson1978TriangularElasticDislocations
                                                            .alternativeFirstOrderMelting =
                                                              .firstOrderMeltingRemainsUnexcluded ∧
                                                        physicalLogScopeStatusAt
                                                            .young1979TriangularVectorCoulombGas
                                                              .completeSquareLatticeAnalysis =
                                                                .squareLatticeCalculationRemainsIncomplete ∧
                                                          physicalLogScopeStatusAt
                                                              .young1979TriangularVectorCoulombGas
                                                                .completePhysicalBulkModulus =
                                                                  .physicalBulkVacancyAndInterstitialCorrectionsOmitted ∧
                                                            physicalLogInterpretationPossibility.TentativeAt
                                                                physicalLogInterpretationEstablishment
                                                                  .halperinNelsonFirstOrderMeltingAlternative
                                                                    .halperinNelson1978TriangularElasticDislocations ∧
                                                              physicalLogInterpretationPossibility.TentativeAt
                                                                  physicalLogInterpretationEstablishment
                                                                    .youngHighDensityAlternativeFlow
                                                                      .young1979TriangularVectorCoulombGas ∧
                                                                ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                    .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                                      physicalKosterlitzVectorDefectSubstitution
                                                                        .kosterlitzThoulessNegativeScalarAntivortex ∧
                                                                  ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                      .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                                        physicalKosterlitzWithoutPositionalEntropy
                                                                          .kosterlitzThoulessNegativeScalarAntivortex ∧
                                                                    ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                        .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                                          physicalKosterlitzWithoutPairScreening
                                                                            .kosterlitzThoulessNegativeScalarAntivortex ∧
                                                                      ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                          .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                                            physicalKosterlitzChargedFilmSubstitution
                                                                              .kosterlitzThoulessNegativeScalarAntivortex ∧
                                                                        ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                            .halperinNelson1978TriangularElasticDislocations
                                                                              physicalHalperinNelsonScalarVortexSubstitution
                                                                                .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                                                                          ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                              .halperinNelson1978TriangularElasticDislocations
                                                                                physicalHalperinNelsonWithoutCoreEnergy
                                                                                  .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                                                                            ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                .halperinNelson1978TriangularElasticDislocations
                                                                                  physicalHalperinNelsonDisclinationSubstitution
                                                                                    .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                                                                              ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                  .halperinNelson1978TriangularElasticDislocations
                                                                                    physicalHalperinNelsonPinnedSubstrateSubstitution
                                                                                      .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                                                                                ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                    .young1979TriangularVectorCoulombGas
                                                                                      physicalYoungScalarVortexSubstitution
                                                                                        .youngNegativePrimitiveBurgersDislocation ∧
                                                                                  ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                      .young1979TriangularVectorCoulombGas
                                                                                        physicalYoungWithoutAngularInteraction
                                                                                          .youngNegativePrimitiveBurgersDislocation ∧
                                                                                    ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                        .young1979TriangularVectorCoulombGas
                                                                                          physicalYoungWithoutPairScreening
                                                                                            .youngNegativePrimitiveBurgersDislocation ∧
                                                                                      ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                          .young1979TriangularVectorCoulombGas
                                                                                            physicalYoungSquareLatticeExtrapolation
                                                                                              .youngNegativePrimitiveBurgersDislocation ∧
                                                                                        ¬PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                            .young1979TriangularVectorCoulombGas
                                                                                              physicalYoungHighDensityFlowSubstitution
                                                                                                .youngNegativePrimitiveBurgersDislocation ∧
                                                                                          PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                              .kosterlitzThouless1973ScalarVortexEnergyEntropy
                                                                                                physicalKosterlitzScalarVortexContext
                                                                                                  .kosterlitzThoulessNegativeScalarAntivortex ∧
                                                                                            PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                                .halperinNelson1978TriangularElasticDislocations
                                                                                                  physicalHalperinNelsonTriangularDislocationContext
                                                                                                    .halperinNelsonNegativePrimitiveBurgersDislocation ∧
                                                                                              PhysicalSourceLogarithmicDefectThermodynamicsAt
                                                                                                  .young1979TriangularVectorCoulombGas
                                                                                                    physicalYoungTriangularVectorDislocationContext
                                                                                                      .youngNegativePrimitiveBurgersDislocation := by
  have alternatives :=
    melting_mechanisms_and_calculation_limits_remain_epistemically_open
  have scalar := physical_scalar_vortex_logarithmic_thermodynamics_is_nonvacuous
  have elastic :=
    physical_triangular_elastic_dislocation_thermodynamics_is_nonvacuous
  have vector := physical_triangular_vector_gas_thermodynamics_is_nonvacuous
  norm_num [physicalKosterlitzScalarVortexContext,
    physicalHalperinNelsonTriangularDislocationContext,
    physicalYoungTriangularVectorDislocationContext,
    physicalLogSourceChargeRankAt, physicalLogNeutralPairAt,
    physicalLogSourceDefects, physicalLogDefectChargeAt,
    physicalLogSourceBridgeAt, physicalLogSourceBridges,
    physicalLogScopeStatusAt,
    PhysicalSourceLogarithmicDefectThermodynamicsAt,
    NonvacuousLogarithmicDefectThermodynamicsAt,
    ScopedLogarithmicDefectThermodynamicsAt,
    LogarithmicDefectDomainAt, PairScreeningAt,
    logarithmicScaleFactor, positionalEntropy,
    physicalLogValidity, physicalLogSourceDescriptionAt,
    physicalLogBoundRegimeAt, physicalLogSourcePrimaryDefectAt,
    physicalLogSourceOppositeDefectAt, physicalLogDefectChargeRankAt,
    physicalLogSourceCoreEnergyAt, physicalLogSourceEntropyExponentAt,
    physicalLogSourceBareBindingAt, physicalLogSourceScreenedBindingAt,
    physicalLogRequiredBridgeAt,
    physicalKosterlitzVectorDefectSubstitution,
    physicalKosterlitzWithoutPositionalEntropy,
    physicalKosterlitzWithoutPairScreening,
    physicalKosterlitzChargedFilmSubstitution,
    physicalHalperinNelsonScalarVortexSubstitution,
    physicalHalperinNelsonWithoutCoreEnergy,
    physicalHalperinNelsonDisclinationSubstitution,
    physicalHalperinNelsonPinnedSubstrateSubstitution,
    physicalYoungScalarVortexSubstitution,
    physicalYoungWithoutAngularInteraction,
    physicalYoungWithoutPairScreening,
    physicalYoungSquareLatticeExtrapolation,
    physicalYoungHighDensityFlowSubstitution,
    Real.log_exp, Real.exp_pos,
    PossibilityStatusContext.TentativeAt,
    physicalLogInterpretationPossibility,
    physicalLogInterpretationEstablishment]
  simp_all

end Countermodels

end LogarithmicDefectThermodynamicsContext

end

end PhysicsLogic.Framework
