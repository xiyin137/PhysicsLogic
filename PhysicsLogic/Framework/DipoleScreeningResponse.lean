import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dipole Screening Response

The original Kosterlitz-Thouless scalar Coulomb-gas calculation and Young's
vector-Coulomb-gas calculation both use a narrow linear-response step. A
shell of bound dipoles contributes its nonnegative density times
polarizability to the susceptibility, the effective dielectric response
grows, and the logarithmic binding coefficient is reduced by that response.
The microscopic pair-density integrals, angular interactions, and subsequent
flow calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

noncomputable section

universe uDescription uRegime uDefect uDerivation

/--
Proof-free values selected by one dipole-screening route. The shell,
susceptibility, dielectric, and binding readouts stay explicit rather than
being replaced by a named screening label.
-/
structure DipoleScreeningResponseConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  coreScale : Real
  innerScale : Real
  outerScale : Real
  bareBindingCoefficient : Real
  shellMeasure : Real
  shellPairDensity : Real
  shellPolarizability : Real
  susceptibilityPrefactor : Real
  innerSusceptibility : Real
  outerSusceptibility : Real
  innerDielectric : Real
  outerDielectric : Real
  innerBindingCoefficient : Real
  outerBindingCoefficient : Real

/--
The selected screening constraint paired with one typed paper-local
derivation. The source relation remains independent of the shared strict
binding-weakening endpoint.
-/
structure DipoleScreeningResponseDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Derivation : Type uDerivation) where
  screeningConstraint :
    DipoleScreeningResponseConstraint Description Regime Defect
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The explained phenomenon: at the selected two scales, an inhabited positive
dipole shell strictly weakens the selected binding coefficient.
-/
structure StrictBindingWeakeningPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  innerScale : Real
  outerScale : Real
  innerBindingCoefficient : Real
  outerBindingCoefficient : Real

structure DipoleScreeningResponseContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedDefect : Defect
  coreScale : Real
  innerScale : Real
  outerScale : Real
  bareBindingCoefficient : Real
  shellMeasure : Real
  shellPairDensity : Real
  shellPolarizability : Real
  susceptibilityPrefactor : Real
  innerSusceptibility : Real
  outerSusceptibility : Real
  innerDielectric : Real
  outerDielectric : Real
  innerBindingCoefficient : Real
  outerBindingCoefficient : Real
  validity : ValidityContext Description Regime

namespace DipoleScreeningResponseContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Defect : Type uDefect}

/-- The exact proof-free screening constraint selected by this context. -/
def selectedDipoleScreeningResponseConstraint
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    DipoleScreeningResponseConstraint Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  coreScale := context.coreScale
  innerScale := context.innerScale
  outerScale := context.outerScale
  bareBindingCoefficient := context.bareBindingCoefficient
  shellMeasure := context.shellMeasure
  shellPairDensity := context.shellPairDensity
  shellPolarizability := context.shellPolarizability
  susceptibilityPrefactor := context.susceptibilityPrefactor
  innerSusceptibility := context.innerSusceptibility
  outerSusceptibility := context.outerSusceptibility
  innerDielectric := context.innerDielectric
  outerDielectric := context.outerDielectric
  innerBindingCoefficient := context.innerBindingCoefficient
  outerBindingCoefficient := context.outerBindingCoefficient

/-- The selected screening constraint together with one source derivation. -/
def selectedDipoleScreeningResponseDerivationConstraint
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    DipoleScreeningResponseDerivationConstraint
      Description Regime Defect Derivation where
  screeningConstraint := context.selectedDipoleScreeningResponseConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected strict binding-weakening phenomenon. -/
def selectedStrictBindingWeakeningPhenomenon
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    StrictBindingWeakeningPhenomenon Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  innerScale := context.innerScale
  outerScale := context.outerScale
  innerBindingCoefficient := context.innerBindingCoefficient
  outerBindingCoefficient := context.outerBindingCoefficient

def DipoleScreeningDomainAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  0 < context.coreScale ∧ context.coreScale ≤ context.innerScale ∧
    context.innerScale < context.outerScale ∧
      0 < context.bareBindingCoefficient ∧
        0 < context.susceptibilityPrefactor ∧
          0 ≤ context.innerSusceptibility

def DipoleShellResponseAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  0 ≤ context.shellMeasure ∧ 0 ≤ context.shellPairDensity ∧
    0 ≤ context.shellPolarizability ∧
      context.outerSusceptibility =
        context.innerSusceptibility +
          context.shellMeasure * context.shellPairDensity *
            context.shellPolarizability

def DielectricResponseFormulaAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  context.innerDielectric =
      1 + context.susceptibilityPrefactor * context.innerSusceptibility ∧
    context.outerDielectric =
      1 + context.susceptibilityPrefactor * context.outerSusceptibility

def RenormalizedBindingFormulaAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  context.innerBindingCoefficient =
      context.bareBindingCoefficient / context.innerDielectric ∧
    context.outerBindingCoefficient =
      context.bareBindingCoefficient / context.outerDielectric

def ScopedDipoleScreeningResponseAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime ∧
    context.DipoleScreeningDomainAt ∧ context.DipoleShellResponseAt ∧
      context.DielectricResponseFormulaAt ∧
        context.RenormalizedBindingFormulaAt

def NonvacuousDipoleScreeningResponseAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  context.ScopedDipoleScreeningResponseAt ∧
    0 < context.shellMeasure ∧ 0 < context.shellPairDensity ∧
      0 < context.shellPolarizability

/--
Direct content of completed positive-shell screening: the shell is inhabited
and the selected outer binding coefficient is strictly weaker.
-/
def NonvacuousStrictBindingWeakeningAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  0 < context.shellMeasure ∧ 0 < context.shellPairDensity ∧
    0 < context.shellPolarizability ∧
      context.outerBindingCoefficient < context.innerBindingCoefficient

/--
Ordinary structural explanation requires the complete nonvacuous screening
route for the exact selected shell and binding readouts.
-/
def toStructuralExplanationContext
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    StructuralExplanationContext
      (DipoleScreeningResponseContext Description Regime Defect)
      (DipoleScreeningResponseConstraint Description Regime Defect)
      (StrictBindingWeakeningPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedDipoleScreeningResponseConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousDipoleScreeningResponseAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedStrictBindingWeakeningPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousStrictBindingWeakeningAt

/--
Source-sensitive explanation adds one independently realized paper-local
derivation to the same complete screening route.
-/
def toSourceStructuralExplanationContext
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (DipoleScreeningResponseContext Description Regime Defect)
      (DipoleScreeningResponseDerivationConstraint
        Description Regime Defect Derivation)
      (StrictBindingWeakeningPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedDipoleScreeningResponseDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedDipoleScreeningResponseConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

/-- Structural explanation of selected strict binding weakening. -/
def DirectStructuralDipoleScreeningResponseExplanationAt
    (context : DipoleScreeningResponseContext Description Regime Defect) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedStrictBindingWeakeningPhenomenon
      context.selectedRegime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralDipoleScreeningResponseExplanationAt
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedStrictBindingWeakeningPhenomenon
        context.selectedRegime

theorem nonnegative_dipole_shell_increases_susceptibility
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (shell : context.DipoleShellResponseAt) :
    context.innerSusceptibility ≤ context.outerSusceptibility := by
  rw [shell.2.2.2]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg shell.1 shell.2.1) shell.2.2.1)

theorem dipole_screening_increases_dielectric_response
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (domain : context.DipoleScreeningDomainAt)
    (shell : context.DipoleShellResponseAt)
    (dielectric : context.DielectricResponseFormulaAt) :
    context.innerDielectric ≤ context.outerDielectric := by
  rw [dielectric.1, dielectric.2]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      (context.nonnegative_dipole_shell_increases_susceptibility shell)
      (le_of_lt domain.2.2.2.2.1)) 1

theorem larger_scale_screening_weakens_binding
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (domain : context.DipoleScreeningDomainAt)
    (shell : context.DipoleShellResponseAt)
    (dielectric : context.DielectricResponseFormulaAt)
    (binding : context.RenormalizedBindingFormulaAt) :
    context.outerBindingCoefficient ≤ context.innerBindingCoefficient := by
  have innerPositive : 0 < context.innerDielectric := by
    rw [dielectric.1]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (le_of_lt domain.2.2.2.2.1) domain.2.2.2.2.2)
  have response :=
    context.dipole_screening_increases_dielectric_response
      domain shell dielectric
  rw [binding.2, binding.1]
  exact (div_le_div_iff₀ (lt_of_lt_of_le innerPositive response)
    innerPositive).2 (by
      exact mul_le_mul_of_nonneg_left response
        (le_of_lt domain.2.2.2.1))

theorem positive_dipole_shell_strictly_weakens_binding
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (domain : context.DipoleScreeningDomainAt)
    (shell : context.DipoleShellResponseAt)
    (dielectric : context.DielectricResponseFormulaAt)
    (binding : context.RenormalizedBindingFormulaAt)
    (measure : 0 < context.shellMeasure)
    (density : 0 < context.shellPairDensity)
    (polarizability : 0 < context.shellPolarizability) :
    context.outerBindingCoefficient < context.innerBindingCoefficient := by
  have innerPositive : 0 < context.innerDielectric := by
    rw [dielectric.1]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (le_of_lt domain.2.2.2.2.1) domain.2.2.2.2.2)
  have outerResponse :
      context.innerDielectric < context.outerDielectric := by
    rw [dielectric.1, dielectric.2, shell.2.2.2]
    have contribution :
        0 < context.shellMeasure * context.shellPairDensity *
          context.shellPolarizability :=
      mul_pos (mul_pos measure density) polarizability
    nlinarith [domain.2.2.2.2.1]
  rw [binding.2, binding.1]
  exact (div_lt_div_iff₀ (lt_trans innerPositive outerResponse)
    innerPositive).2 (by
      exact mul_lt_mul_of_pos_left outerResponse domain.2.2.2.1)

theorem scoped_positive_shell_realizes_nonvacuous_dipole_response
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (established : context.ScopedDipoleScreeningResponseAt)
    (measure : 0 < context.shellMeasure)
    (density : 0 < context.shellPairDensity)
    (polarizability : 0 < context.shellPolarizability) :
    context.NonvacuousDipoleScreeningResponseAt :=
  ⟨established, measure, density, polarizability⟩

theorem nonvacuous_dipole_screening_strictly_weakens_binding
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (nonvacuous : context.NonvacuousDipoleScreeningResponseAt) :
    context.outerBindingCoefficient < context.innerBindingCoefficient :=
  context.positive_dipole_shell_strictly_weakens_binding
    nonvacuous.1.2.1 nonvacuous.1.2.2.1
      nonvacuous.1.2.2.2.1 nonvacuous.1.2.2.2.2
        nonvacuous.2.1 nonvacuous.2.2.1 nonvacuous.2.2.2

/--
The complete positive-shell screening route establishes the direct inhabited
strict-binding-weakening phenomenon.
-/
theorem
    nonvacuous_dipole_screening_establishes_strict_binding_weakening
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (nonvacuous : context.NonvacuousDipoleScreeningResponseAt) :
    context.NonvacuousStrictBindingWeakeningAt :=
  ⟨nonvacuous.2.1, nonvacuous.2.2.1, nonvacuous.2.2.2,
    context.nonvacuous_dipole_screening_strictly_weakens_binding nonvacuous⟩

/--
A complete positive-shell screening route structurally explains the selected
strict weakening of binding.
-/
theorem
    nonvacuous_dipole_screening_realizes_structural_dipole_screening_response_explanation
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (nonvacuous : context.NonvacuousDipoleScreeningResponseAt) :
    context.DirectStructuralDipoleScreeningResponseExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext
    context context.selectedDipoleScreeningResponseConstraint
      context.selectedStrictBindingWeakeningPhenomenon
        context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_dipole_screening_establishes_strict_binding_weakening
          candidate candidateNonvacuous⟩

/--
A realized paper-local derivation and raw positive-shell route give the
source-sensitive explanation without consuming an ordinary explanation.
-/
theorem
    source_derivation_and_nonvacuous_dipole_screening_realize_source_structural_dipole_screening_response_explanation
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousDipoleScreeningResponseAt) :
    context.SourceStructuralDipoleScreeningResponseExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedDipoleScreeningResponseDerivationConstraint
      sourceDerivation derivationObtains)
    context.selectedStrictBindingWeakeningPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_dipole_screening_establishes_strict_binding_weakening
          candidate candidateNonvacuous⟩

/-- A source-sensitive screening explanation exposes its derivation. -/
theorem source_structural_dipole_screening_explanation_exposes_derivation
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralDipoleScreeningResponseExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_dipole_screening_explanation_entails_ordinary_explanation
    (context : DipoleScreeningResponseContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralDipoleScreeningResponseExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralDipoleScreeningResponseExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameContext, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        nonvacuous⟩
  exact
    context
      |>.nonvacuous_dipole_screening_realizes_structural_dipole_screening_response_explanation
        nonvacuous

/-- Ordinary structural explanation entails the direct screening result. -/
theorem
    structural_dipole_screening_explanation_entails_strict_binding_weakening
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (explanation :
      context.DirectStructuralDipoleScreeningResponseExplanationAt) :
    context.NonvacuousStrictBindingWeakeningAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      context.toStructuralExplanationContext
      context context.selectedStrictBindingWeakeningPhenomenon
        context.selectedRegime explanation
  exact obtains.2.2.2

theorem scoped_dipole_screening_data_are_retained
    (context : DipoleScreeningResponseContext Description Regime Defect)
    (established : context.ScopedDipoleScreeningResponseAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime ∧
      context.DipoleScreeningDomainAt ∧ context.DipoleShellResponseAt ∧
        context.DielectricResponseFormulaAt ∧
          context.RenormalizedBindingFormulaAt :=
  established

namespace Countermodels

private def testValidity : ValidityContext Unit Unit where
  validAt := fun _ _ => True

noncomputable def screenedDipoleShell :
    DipoleScreeningResponseContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  coreScale := 1
  innerScale := 1
  outerScale := 2
  bareBindingCoefficient := 4
  shellMeasure := 1
  shellPairDensity := 1
  shellPolarizability := 1
  susceptibilityPrefactor := 1
  innerSusceptibility := 0
  outerSusceptibility := 1
  innerDielectric := 1
  outerDielectric := 2
  innerBindingCoefficient := 4
  outerBindingCoefficient := 2
  validity := testValidity

theorem screened_dipole_shell_exhibits_nonvacuous_response :
    screenedDipoleShell.ScopedDipoleScreeningResponseAt ∧
      screenedDipoleShell.innerSusceptibility <
        screenedDipoleShell.outerSusceptibility ∧
      screenedDipoleShell.innerDielectric <
        screenedDipoleShell.outerDielectric ∧
      screenedDipoleShell.outerBindingCoefficient <
        screenedDipoleShell.innerBindingCoefficient := by
  norm_num [ScopedDipoleScreeningResponseAt, DipoleScreeningDomainAt,
    DipoleShellResponseAt, DielectricResponseFormulaAt,
    RenormalizedBindingFormulaAt, screenedDipoleShell, testValidity]
  rfl

theorem screened_dipole_shell_realizes_nonvacuous_response_contract :
    screenedDipoleShell.NonvacuousDipoleScreeningResponseAt := by
  refine ⟨screened_dipole_shell_exhibits_nonvacuous_response.1, ?_, ?_, ?_⟩
  all_goals norm_num [screenedDipoleShell]

/-- A deliberately unrealized source token for the provenance countermodel. -/
inductive MissingDipoleScreeningDerivation where
  | absent
deriving DecidableEq, Repr

def missingDipoleScreeningDerivationObtains :
    MissingDipoleScreeningDerivation -> Prop :=
  fun _sourceDerivation => False

/--
A complete positive-shell route and ordinary explanation do not manufacture a
paper-local derivation.
-/
theorem
    completed_dipole_screening_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    screenedDipoleShell.NonvacuousDipoleScreeningResponseAt /\
      screenedDipoleShell.DirectStructuralDipoleScreeningResponseExplanationAt /\
        ¬screenedDipoleShell.SourceStructuralDipoleScreeningResponseExplanationAt
          .absent missingDipoleScreeningDerivationObtains := by
  have nonvacuous :
      screenedDipoleShell.NonvacuousDipoleScreeningResponseAt :=
    screened_dipole_shell_realizes_nonvacuous_response_contract
  refine ⟨nonvacuous, ?_, ?_⟩
  · exact
      screenedDipoleShell
        |>.nonvacuous_dipole_screening_realizes_structural_dipole_screening_response_explanation
          nonvacuous
  · intro sourceExplanation
    have missing :=
      screenedDipoleShell
        |>.source_structural_dipole_screening_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

noncomputable def nonpolarizableDenseShell :
    DipoleScreeningResponseContext Unit Unit Unit :=
  { screenedDipoleShell with
      shellPolarizability := 0
      outerSusceptibility := 0
      outerDielectric := 1
      outerBindingCoefficient := 4 }

theorem pair_density_without_polarizability_does_not_weaken_binding :
    nonpolarizableDenseShell.ScopedDipoleScreeningResponseAt ∧
      0 < nonpolarizableDenseShell.shellPairDensity ∧
      nonpolarizableDenseShell.outerBindingCoefficient =
        nonpolarizableDenseShell.innerBindingCoefficient := by
  norm_num [ScopedDipoleScreeningResponseAt, DipoleScreeningDomainAt,
    DipoleShellResponseAt, DielectricResponseFormulaAt,
    RenormalizedBindingFormulaAt, nonpolarizableDenseShell,
    screenedDipoleShell, testValidity]

theorem a_dense_nonpolarizable_shell_is_not_nonvacuous_screening :
    nonpolarizableDenseShell.ScopedDipoleScreeningResponseAt ∧
      0 < nonpolarizableDenseShell.shellPairDensity ∧
        ¬nonpolarizableDenseShell.NonvacuousDipoleScreeningResponseAt := by
  refine ⟨pair_density_without_polarizability_does_not_weaken_binding.1,
    pair_density_without_polarizability_does_not_weaken_binding.2.1, ?_⟩
  intro nonvacuous
  have polarizability := nonvacuous.2.2.2
  norm_num [nonpolarizableDenseShell, screenedDipoleShell] at polarizability

noncomputable def susceptibilityWithoutDielectricResponse :
    DipoleScreeningResponseContext Unit Unit Unit :=
  { screenedDipoleShell with
      outerDielectric := 1
      outerBindingCoefficient := 4 }

theorem susceptibility_without_dielectric_response_does_not_weaken_binding :
    susceptibilityWithoutDielectricResponse.DipoleScreeningDomainAt ∧
      susceptibilityWithoutDielectricResponse.DipoleShellResponseAt ∧
      susceptibilityWithoutDielectricResponse.RenormalizedBindingFormulaAt ∧
      ¬susceptibilityWithoutDielectricResponse.DielectricResponseFormulaAt ∧
      susceptibilityWithoutDielectricResponse.outerBindingCoefficient =
        susceptibilityWithoutDielectricResponse.innerBindingCoefficient := by
  norm_num [DipoleScreeningDomainAt, DipoleShellResponseAt,
    DielectricResponseFormulaAt, RenormalizedBindingFormulaAt,
    susceptibilityWithoutDielectricResponse, screenedDipoleShell]

noncomputable def dielectricResponseWithoutRenormalizedBinding :
    DipoleScreeningResponseContext Unit Unit Unit :=
  { screenedDipoleShell with outerBindingCoefficient := 4 }

theorem dielectric_response_without_renormalized_binding_does_not_weaken_binding :
    dielectricResponseWithoutRenormalizedBinding.DipoleScreeningDomainAt ∧
      dielectricResponseWithoutRenormalizedBinding.DipoleShellResponseAt ∧
      dielectricResponseWithoutRenormalizedBinding.DielectricResponseFormulaAt ∧
      ¬dielectricResponseWithoutRenormalizedBinding.RenormalizedBindingFormulaAt ∧
      dielectricResponseWithoutRenormalizedBinding.outerBindingCoefficient =
        dielectricResponseWithoutRenormalizedBinding.innerBindingCoefficient := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [DipoleScreeningDomainAt,
      dielectricResponseWithoutRenormalizedBinding, screenedDipoleShell]
  · norm_num [DipoleShellResponseAt,
      dielectricResponseWithoutRenormalizedBinding, screenedDipoleShell]
  · norm_num [DielectricResponseFormulaAt,
      dielectricResponseWithoutRenormalizedBinding, screenedDipoleShell]
  · intro binding
    have outer := binding.2
    norm_num [RenormalizedBindingFormulaAt,
      dielectricResponseWithoutRenormalizedBinding,
      screenedDipoleShell] at outer
    exact (by norm_num : (4 : Real) ≠ 2) outer
  · norm_num [dielectricResponseWithoutRenormalizedBinding,
      screenedDipoleShell]

inductive PhysicalDipoleSource where
  | kosterlitzThouless1973ScalarVortexScreening
  | young1979TriangularVectorDislocationScreening
deriving DecidableEq, Repr

inductive PhysicalDipoleDescription where
  | planarNeutralScalarVortexGas
  | triangularElasticVectorCoulombGas
  | radialOnlyTriangularVectorControl
  | uncontrolledDenseDefectGas
deriving DecidableEq, Repr

inductive PhysicalDipoleRegime where
  | diluteBoundScalarVortexPairs
  | diluteBoundTriangularDislocationPairs
  | uncontrolledHighDensityDefects
deriving DecidableEq, Repr

inductive PhysicalDipoleDefect where
  | positiveScalarVortex
  | negativeScalarAntivortex
  | positivePrimitiveBurgersDislocation
  | negativePrimitiveBurgersDislocation
  | secondPrimitiveBurgersDislocation
  | compositePrimitiveBurgersDislocation
deriving DecidableEq, Repr

inductive PhysicalDipoleDerivation where
  | scalarAnnularPolarizabilityAndIteratedDielectricEquationNineteen
  | triangularAngularBesselPolarizabilityAndCompositeFugacityRecursion
deriving DecidableEq, Repr

inductive PhysicalDipoleSourceBridge where
  | scalarVortexChargesAreRankOneAndNeutral
  | scalarPairPolarizabilityIsHalfBetaChargeSquaredRadiusSquared
  | scalarPairDensityIsLeadingBoltzmannOrder
  | scalarAnnularShellUsesTwoPiRadiusDr
  | scalarDielectricUsesFourPiSusceptibility
  | scalarIteratedEquationNineteenIsDistinctFromItsRescaling
  | scalarSlowDielectricApproximationIsCheckedAfterward
  | scalarMeanFieldCriticalSingularityIsNotExact
  | triangularDislocationChargesHaveRankTwo
  | triangularLatticeHasThreeOppositeBurgersPairSpecies
  | triangularAngularAverageIsModifiedBesselRatio
  | triangularAngularInteractionReducesPairPolarizability
  | triangularPrimitiveBurgersVectorsFuseToThirdPrimitive
  | triangularFusionGeneratesQuadraticFugacityContribution
  | triangularStiffnessAndFugacityRequireSeparateSelfConsistency
  | triangularPeriodicSubstrateProvidesIndependentConsistencyCheck
  | triangularSquareLatticeTreatmentRemainsIncomplete
  | triangularPhysicalBulkVacancyCorrectionsAreOmitted
  | triangularLaterDisclinationTransitionIsNotAnalyzed
deriving DecidableEq, Repr

inductive PhysicalDipoleInterpretiveClaim where
  | sourceQualifiedDiluteDipoleScreeningEstablished
  | positiveDensityWithoutPolarizabilityAlreadyScreens
  | scalarMeanFieldSpecificHeatSingularityIsExact
  | scalarOriginalDielectricEquationIsLaterUniversalBKTRecursion
  | leadingDilutePairExpansionDeterminesDenseDefectRegime
  | triangularAngularInteractionCanBeDroppedWithoutChangingPolarizability
  | triangularCompositeChargeFusionDoesNotContributeToFugacityFlow
  | triangularSourceAlsoCompletesSquareLatticeAnalysis
  | triangularBulkModulusIncludesVacancyAndInterstitialCorrections
  | triangularSourceEstablishesLaterDisclinationTransition
  | oneScreeningShellAloneEstablishesUniversalCriticalBehavior
deriving DecidableEq, Repr

structure PhysicalDipoleScreeningReadout where
  source : PhysicalDipoleSource
  description : PhysicalDipoleDescription
  regime : PhysicalDipoleRegime
  selectedDefect : PhysicalDipoleDefect
  oppositeDefect : PhysicalDipoleDefect
  spatialDimension : Nat
  chargeRank : Nat
  positiveChargeX : Int
  positiveChargeY : Int
  oppositeChargeX : Int
  oppositeChargeY : Int
  oppositePairSpeciesCount : Nat
  coreScale : Real
  innerScale : Real
  outerScale : Real
  radialShellThickness : Real
  shellMeasure : Real
  inverseTemperature : Real
  coreChemicalPotential : Real
  pairFugacity : Real
  leadingPairBoltzmannWeight : Real
  omittedPairBoltzmannWeight : Real
  shellPairDensity : Real
  scalarChargeSquared : Real
  dimensionlessRadialCoupling : Real
  dimensionlessAngularCoupling : Real
  modifiedBesselI0Value : Real
  modifiedBesselI1Value : Real
  angularCosTwoThetaAverage : Real
  angularPolarizationReduction : Real
  shellPolarizability : Real
  innerSusceptibility : Real
  outerSusceptibility : Real
  susceptibilityPrefactor : Real
  innerDielectric : Real
  outerDielectric : Real
  bareBindingCoefficient : Real
  innerBindingCoefficient : Real
  outerBindingCoefficient : Real
  screeningVariable : Real
  logarithmicScale : Real
  originalEquationNineteenDerivative : Real
  rescaledEquationTwentyOneDerivative : Real
  inverseDielectricDerivativeMagnitude : Real
  inverseDielectricDerivativeBound : Real
  angularInteractionIncluded : Bool
  leadingPairCorrectionControlled : Bool
  iteratedScaleDependentDielectricUsed : Bool
  laterUniversalBKTRecursionSubstituted : Bool
  slowInverseDielectricAssumed : Bool
  slowInverseDielectricCheckedAfterward : Bool
  meanFieldCriticalSingularityClaimedExact : Bool
  compositeLeftChargeX : Int
  compositeLeftChargeY : Int
  compositeRightChargeX : Int
  compositeRightChargeY : Int
  compositeResultChargeX : Int
  compositeResultChargeY : Int
  compositeBurgersFusionIncluded : Bool
  quadraticCompositeFugacityContribution : Real
  inverseStiffnessScaleDerivative : Real
  fugacityScaleDerivative : Real
  couplingSelfConsistencyEstablished : Bool
  fugacitySelfConsistencyEstablished : Bool
  independentPeriodicSubstrateAgreement : Bool
  squareLatticeCalculationComplete : Bool
  bulkVacancyCorrectionsIncluded : Bool
  laterDisclinationTransitionAnalyzed : Bool

noncomputable def physicalKosterlitzScalarDipoleReadout :
    PhysicalDipoleScreeningReadout where
  source := .kosterlitzThouless1973ScalarVortexScreening
  description := .planarNeutralScalarVortexGas
  regime := .diluteBoundScalarVortexPairs
  selectedDefect := .positiveScalarVortex
  oppositeDefect := .negativeScalarAntivortex
  spatialDimension := 2
  chargeRank := 1
  positiveChargeX := 1
  positiveChargeY := 0
  oppositeChargeX := -1
  oppositeChargeY := 0
  oppositePairSpeciesCount := 1
  coreScale := 1
  innerScale := 2
  outerScale := 9 / 4
  radialShellThickness := 1 / 4
  shellMeasure := Real.pi
  inverseTemperature := 1
  coreChemicalPotential := Real.log 2
  pairFugacity := 1 / 2
  leadingPairBoltzmannWeight := 1 / 4
  omittedPairBoltzmannWeight := 1 / 16
  shellPairDensity := 1 / 4
  scalarChargeSquared := 2
  dimensionlessRadialCoupling := 0
  dimensionlessAngularCoupling := 0
  modifiedBesselI0Value := 0
  modifiedBesselI1Value := 0
  angularCosTwoThetaAverage := 0
  angularPolarizationReduction := 1
  shellPolarizability := 4
  innerSusceptibility := 0
  outerSusceptibility := Real.pi
  susceptibilityPrefactor := 4 * Real.pi
  innerDielectric := 1
  outerDielectric := 1 + 4 * Real.pi ^ 2
  bareBindingCoefficient := 4
  innerBindingCoefficient := 4
  outerBindingCoefficient := 4 / (1 + 4 * Real.pi ^ 2)
  screeningVariable := 0
  logarithmicScale := 0
  originalEquationNineteenDerivative := -4 * Real.pi ^ 2
  rescaledEquationTwentyOneDerivative := -1
  inverseDielectricDerivativeMagnitude := 1 / 16
  inverseDielectricDerivativeBound := 1 / 4
  angularInteractionIncluded := false
  leadingPairCorrectionControlled := true
  iteratedScaleDependentDielectricUsed := true
  laterUniversalBKTRecursionSubstituted := false
  slowInverseDielectricAssumed := true
  slowInverseDielectricCheckedAfterward := true
  meanFieldCriticalSingularityClaimedExact := false
  compositeLeftChargeX := 0
  compositeLeftChargeY := 0
  compositeRightChargeX := 0
  compositeRightChargeY := 0
  compositeResultChargeX := 0
  compositeResultChargeY := 0
  compositeBurgersFusionIncluded := false
  quadraticCompositeFugacityContribution := 0
  inverseStiffnessScaleDerivative := 0
  fugacityScaleDerivative := 0
  couplingSelfConsistencyEstablished := false
  fugacitySelfConsistencyEstablished := false
  independentPeriodicSubstrateAgreement := false
  squareLatticeCalculationComplete := false
  bulkVacancyCorrectionsIncluded := false
  laterDisclinationTransitionAnalyzed := false

noncomputable def physicalYoungTriangularDipoleReadout :
    PhysicalDipoleScreeningReadout where
  source := .young1979TriangularVectorDislocationScreening
  description := .triangularElasticVectorCoulombGas
  regime := .diluteBoundTriangularDislocationPairs
  selectedDefect := .positivePrimitiveBurgersDislocation
  oppositeDefect := .negativePrimitiveBurgersDislocation
  spatialDimension := 2
  chargeRank := 2
  positiveChargeX := 1
  positiveChargeY := 0
  oppositeChargeX := -1
  oppositeChargeY := 0
  oppositePairSpeciesCount := 3
  coreScale := 1
  innerScale := 2
  outerScale := 9 / 4
  radialShellThickness := 1 / 4
  shellMeasure := Real.pi
  inverseTemperature := 1
  coreChemicalPotential := Real.log 2
  pairFugacity := 1 / 2
  leadingPairBoltzmannWeight := 1 / 4
  omittedPairBoltzmannWeight := 1 / 16
  shellPairDensity := 3 / 4
  scalarChargeSquared := 0
  dimensionlessRadialCoupling := 2
  dimensionlessAngularCoupling := 2
  modifiedBesselI0Value := 2
  modifiedBesselI1Value := 1
  angularCosTwoThetaAverage := 1 / 2
  angularPolarizationReduction := 3 / 4
  shellPolarizability := 3
  innerSusceptibility := 0
  outerSusceptibility := 9 * Real.pi / 4
  susceptibilityPrefactor := 4 * Real.pi
  innerDielectric := 1
  outerDielectric := 1 + 9 * Real.pi ^ 2
  bareBindingCoefficient := 2
  innerBindingCoefficient := 2
  outerBindingCoefficient := 2 / (1 + 9 * Real.pi ^ 2)
  screeningVariable := 0
  logarithmicScale := 0
  originalEquationNineteenDerivative := 0
  rescaledEquationTwentyOneDerivative := 0
  inverseDielectricDerivativeMagnitude := 0
  inverseDielectricDerivativeBound := 0
  angularInteractionIncluded := true
  leadingPairCorrectionControlled := true
  iteratedScaleDependentDielectricUsed := true
  laterUniversalBKTRecursionSubstituted := false
  slowInverseDielectricAssumed := false
  slowInverseDielectricCheckedAfterward := false
  meanFieldCriticalSingularityClaimedExact := false
  compositeLeftChargeX := 1
  compositeLeftChargeY := 0
  compositeRightChargeX := 0
  compositeRightChargeY := -1
  compositeResultChargeX := 1
  compositeResultChargeY := -1
  compositeBurgersFusionIncluded := true
  quadraticCompositeFugacityContribution := Real.pi
  inverseStiffnessScaleDerivative := (9 / 2 : Real) * Real.pi ^ 3
  fugacityScaleDerivative := Real.pi
  couplingSelfConsistencyEstablished := true
  fugacitySelfConsistencyEstablished := true
  independentPeriodicSubstrateAgreement := true
  squareLatticeCalculationComplete := false
  bulkVacancyCorrectionsIncluded := false
  laterDisclinationTransitionAnalyzed := false

noncomputable def physicalDipoleScreeningReadoutAt :
    PhysicalDipoleSource → PhysicalDipoleScreeningReadout
  | .kosterlitzThouless1973ScalarVortexScreening =>
      physicalKosterlitzScalarDipoleReadout
  | .young1979TriangularVectorDislocationScreening =>
      physicalYoungTriangularDipoleReadout

def physicalDipoleValidity :
    ValidityContext PhysicalDipoleDescription PhysicalDipoleRegime where
  validAt := fun description regime =>
    (description = .planarNeutralScalarVortexGas ∧
        regime = .diluteBoundScalarVortexPairs) ∨
      (description = .triangularElasticVectorCoulombGas ∧
        regime = .diluteBoundTriangularDislocationPairs) ∨
        (description = .radialOnlyTriangularVectorControl ∧
          regime = .diluteBoundTriangularDislocationPairs)

noncomputable def physicalDipoleScreeningContextAt
    (readout : PhysicalDipoleScreeningReadout) :
    DipoleScreeningResponseContext
      PhysicalDipoleDescription PhysicalDipoleRegime PhysicalDipoleDefect where
  selectedDescription := readout.description
  selectedRegime := readout.regime
  selectedDefect := readout.selectedDefect
  coreScale := readout.coreScale
  innerScale := readout.innerScale
  outerScale := readout.outerScale
  bareBindingCoefficient := readout.bareBindingCoefficient
  shellMeasure := readout.shellMeasure
  shellPairDensity := readout.shellPairDensity
  shellPolarizability := readout.shellPolarizability
  susceptibilityPrefactor := readout.susceptibilityPrefactor
  innerSusceptibility := readout.innerSusceptibility
  outerSusceptibility := readout.outerSusceptibility
  innerDielectric := readout.innerDielectric
  outerDielectric := readout.outerDielectric
  innerBindingCoefficient := readout.innerBindingCoefficient
  outerBindingCoefficient := readout.outerBindingCoefficient
  validity := physicalDipoleValidity

noncomputable def physicalKosterlitzScalarDipoleContext :=
  physicalDipoleScreeningContextAt physicalKosterlitzScalarDipoleReadout

noncomputable def physicalYoungTriangularDipoleContext :=
  physicalDipoleScreeningContextAt physicalYoungTriangularDipoleReadout

def triangularBurgersNormSquared (chargeX chargeY : Int) : Int :=
  chargeX ^ 2 + chargeY ^ 2 + chargeX * chargeY

def PhysicalDiluteNeutralDipoleShellAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.spatialDimension = 2 ∧
    0 < readout.coreScale ∧
      readout.coreScale ≤ readout.innerScale ∧
        readout.outerScale = readout.innerScale + readout.radialShellThickness ∧
          0 < readout.radialShellThickness ∧
            readout.radialShellThickness < readout.innerScale ∧
              readout.positiveChargeX + readout.oppositeChargeX = 0 ∧
                readout.positiveChargeY + readout.oppositeChargeY = 0 ∧
                  (readout.positiveChargeX ≠ 0 ∨
                    readout.positiveChargeY ≠ 0) ∧
                    0 < readout.inverseTemperature ∧
                      0 < readout.coreChemicalPotential ∧
                        readout.pairFugacity =
                          Real.exp
                            (-readout.inverseTemperature *
                              readout.coreChemicalPotential) ∧
                          readout.leadingPairBoltzmannWeight =
                            Real.exp
                              (-2 * readout.inverseTemperature *
                                readout.coreChemicalPotential) ∧
                            readout.omittedPairBoltzmannWeight =
                              Real.exp
                                (-4 * readout.inverseTemperature *
                                  readout.coreChemicalPotential) ∧
                              0 < readout.leadingPairBoltzmannWeight ∧
                                readout.leadingPairBoltzmannWeight < 1 ∧
                                  readout.omittedPairBoltzmannWeight <
                                    readout.leadingPairBoltzmannWeight ∧
                                    0 < readout.oppositePairSpeciesCount ∧
                                      readout.shellPairDensity =
                                        readout.oppositePairSpeciesCount *
                                          readout.leadingPairBoltzmannWeight ∧
                                        readout.shellMeasure =
                                          2 * Real.pi * readout.innerScale *
                                            readout.radialShellThickness ∧
                                          readout.leadingPairCorrectionControlled =
                                            true

def PhysicalFourPiDielectricScreeningAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.susceptibilityPrefactor = 4 * Real.pi ∧
    readout.outerSusceptibility =
      readout.innerSusceptibility +
        readout.shellMeasure * readout.shellPairDensity *
          readout.shellPolarizability ∧
      readout.innerDielectric =
        1 + 4 * Real.pi * readout.innerSusceptibility ∧
        readout.outerDielectric =
          1 + 4 * Real.pi * readout.outerSusceptibility ∧
          readout.innerBindingCoefficient =
            readout.bareBindingCoefficient / readout.innerDielectric ∧
            readout.outerBindingCoefficient =
              readout.bareBindingCoefficient / readout.outerDielectric

def PhysicalScalarVortexPolarizabilityAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.source = .kosterlitzThouless1973ScalarVortexScreening ∧
    readout.description = .planarNeutralScalarVortexGas ∧
      readout.regime = .diluteBoundScalarVortexPairs ∧
        readout.selectedDefect = .positiveScalarVortex ∧
          readout.oppositeDefect = .negativeScalarAntivortex ∧
            readout.chargeRank = 1 ∧
              readout.positiveChargeY = 0 ∧
                readout.oppositeChargeY = 0 ∧
                  readout.oppositePairSpeciesCount = 1 ∧
                    0 < readout.scalarChargeSquared ∧
                      readout.shellPolarizability =
                        (1 / 2 : Real) * readout.inverseTemperature *
                          readout.scalarChargeSquared *
                            readout.innerScale ^ 2 ∧
                        readout.angularInteractionIncluded = false ∧
                          readout.compositeBurgersFusionIncluded = false

def PhysicalScalarIteratedDielectricEquationAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.iteratedScaleDependentDielectricUsed = true ∧
    readout.laterUniversalBKTRecursionSubstituted = false ∧
      readout.originalEquationNineteenDerivative =
        -Real.pi ^ 2 * readout.leadingPairBoltzmannWeight *
          (readout.screeningVariable + 4) ^ 2 *
            Real.exp
              (-readout.logarithmicScale * readout.screeningVariable) ∧
        readout.rescaledEquationTwentyOneDerivative =
          -Real.exp
            (-readout.logarithmicScale * readout.screeningVariable) ∧
          readout.slowInverseDielectricAssumed = true ∧
            readout.slowInverseDielectricCheckedAfterward = true ∧
              0 ≤ readout.inverseDielectricDerivativeMagnitude ∧
                readout.inverseDielectricDerivativeMagnitude <
                  readout.inverseDielectricDerivativeBound ∧
                  readout.meanFieldCriticalSingularityClaimedExact = false

def PhysicalTriangularVectorAngularPolarizabilityAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.source = .young1979TriangularVectorDislocationScreening ∧
    readout.description = .triangularElasticVectorCoulombGas ∧
      readout.regime = .diluteBoundTriangularDislocationPairs ∧
        readout.selectedDefect = .positivePrimitiveBurgersDislocation ∧
          readout.oppositeDefect = .negativePrimitiveBurgersDislocation ∧
            readout.chargeRank = 2 ∧
              readout.oppositePairSpeciesCount = 3 ∧
                0 < readout.dimensionlessRadialCoupling ∧
                  readout.dimensionlessAngularCoupling =
                    readout.dimensionlessRadialCoupling ∧
                    readout.angularInteractionIncluded = true ∧
                      0 < readout.modifiedBesselI0Value ∧
                        readout.angularCosTwoThetaAverage =
                          readout.modifiedBesselI1Value /
                            readout.modifiedBesselI0Value ∧
                          readout.angularPolarizationReduction =
                            1 - (1 / 2 : Real) *
                              readout.angularCosTwoThetaAverage ∧
                            0 < readout.angularPolarizationReduction ∧
                              readout.angularPolarizationReduction < 1 ∧
                                readout.shellPolarizability =
                                  (1 / 2 : Real) *
                                    readout.dimensionlessRadialCoupling *
                                      readout.innerScale ^ 2 *
                                        readout.angularPolarizationReduction

def PhysicalTriangularCompositeFugacityAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  triangularBurgersNormSquared
      readout.compositeLeftChargeX readout.compositeLeftChargeY = 1 ∧
    triangularBurgersNormSquared
        readout.compositeRightChargeX readout.compositeRightChargeY = 1 ∧
      triangularBurgersNormSquared
          readout.compositeResultChargeX readout.compositeResultChargeY = 1 ∧
        readout.compositeResultChargeX =
            readout.compositeLeftChargeX + readout.compositeRightChargeX ∧
          readout.compositeResultChargeY =
              readout.compositeLeftChargeY + readout.compositeRightChargeY ∧
            readout.compositeBurgersFusionIncluded = true ∧
              readout.quadraticCompositeFugacityContribution =
                2 * Real.pi * readout.modifiedBesselI0Value *
                  readout.pairFugacity ^ 2 ∧
                0 < readout.quadraticCompositeFugacityContribution ∧
                  readout.inverseStiffnessScaleDerivative =
                    12 * Real.pi ^ 3 * readout.pairFugacity ^ 2 *
                      (readout.modifiedBesselI0Value -
                        (1 / 2 : Real) * readout.modifiedBesselI1Value) ∧
                    readout.fugacityScaleDerivative =
                      (2 - readout.dimensionlessRadialCoupling) *
                          readout.pairFugacity +
                        readout.quadraticCompositeFugacityContribution ∧
                      readout.couplingSelfConsistencyEstablished = true ∧
                        readout.fugacitySelfConsistencyEstablished = true

def PhysicalTriangularSourceScopeAt
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  readout.independentPeriodicSubstrateAgreement = true ∧
    readout.squareLatticeCalculationComplete = false ∧
      readout.bulkVacancyCorrectionsIncluded = false ∧
        readout.laterDisclinationTransitionAnalyzed = false

def PhysicalSourceDipoleScreeningAt
    (source : PhysicalDipoleSource)
    (readout : PhysicalDipoleScreeningReadout) : Prop :=
  PhysicalDiluteNeutralDipoleShellAt readout ∧
    PhysicalFourPiDielectricScreeningAt readout ∧
      match source with
      | .kosterlitzThouless1973ScalarVortexScreening =>
          PhysicalScalarVortexPolarizabilityAt readout ∧
            PhysicalScalarIteratedDielectricEquationAt readout
      | .young1979TriangularVectorDislocationScreening =>
          PhysicalTriangularVectorAngularPolarizabilityAt readout ∧
            PhysicalTriangularCompositeFugacityAt readout ∧
              PhysicalTriangularSourceScopeAt readout

def physicalDipoleSourceBridges :
    PhysicalDipoleSource → List PhysicalDipoleSourceBridge
  | .kosterlitzThouless1973ScalarVortexScreening =>
      [.scalarVortexChargesAreRankOneAndNeutral,
        .scalarPairPolarizabilityIsHalfBetaChargeSquaredRadiusSquared,
        .scalarPairDensityIsLeadingBoltzmannOrder,
        .scalarAnnularShellUsesTwoPiRadiusDr,
        .scalarDielectricUsesFourPiSusceptibility,
        .scalarIteratedEquationNineteenIsDistinctFromItsRescaling,
        .scalarSlowDielectricApproximationIsCheckedAfterward,
        .scalarMeanFieldCriticalSingularityIsNotExact]
  | .young1979TriangularVectorDislocationScreening =>
      [.triangularDislocationChargesHaveRankTwo,
        .triangularLatticeHasThreeOppositeBurgersPairSpecies,
        .triangularAngularAverageIsModifiedBesselRatio,
        .triangularAngularInteractionReducesPairPolarizability,
        .triangularPrimitiveBurgersVectorsFuseToThirdPrimitive,
        .triangularFusionGeneratesQuadraticFugacityContribution,
        .triangularStiffnessAndFugacityRequireSeparateSelfConsistency,
        .triangularPeriodicSubstrateProvidesIndependentConsistencyCheck,
        .triangularSquareLatticeTreatmentRemainsIncomplete,
        .triangularPhysicalBulkVacancyCorrectionsAreOmitted,
        .triangularLaterDisclinationTransitionIsNotAnalyzed]

def physicalDipoleSourceBridgeAt
    (source : PhysicalDipoleSource)
    (bridge : PhysicalDipoleSourceBridge) : Prop :=
  bridge ∈ physicalDipoleSourceBridges source

def physicalDipoleInterpretationPossibility :
    PossibilityStatusContext PhysicalDipoleInterpretiveClaim PhysicalDipoleSource where
  consideredPossibleAt := fun claim source =>
    (claim = .positiveDensityWithoutPolarizabilityAlreadyScreens ∧
        source = .kosterlitzThouless1973ScalarVortexScreening) ∨
      (claim = .scalarMeanFieldSpecificHeatSingularityIsExact ∧
          source = .kosterlitzThouless1973ScalarVortexScreening) ∨
        (claim = .scalarOriginalDielectricEquationIsLaterUniversalBKTRecursion ∧
            source = .kosterlitzThouless1973ScalarVortexScreening) ∨
          (claim = .leadingDilutePairExpansionDeterminesDenseDefectRegime ∧
              source = .kosterlitzThouless1973ScalarVortexScreening) ∨
            (claim =
                .triangularAngularInteractionCanBeDroppedWithoutChangingPolarizability ∧
              source = .young1979TriangularVectorDislocationScreening) ∨
              (claim =
                  .triangularCompositeChargeFusionDoesNotContributeToFugacityFlow ∧
                source = .young1979TriangularVectorDislocationScreening) ∨
                (claim = .triangularSourceAlsoCompletesSquareLatticeAnalysis ∧
                    source = .young1979TriangularVectorDislocationScreening) ∨
                  (claim =
                      .triangularBulkModulusIncludesVacancyAndInterstitialCorrections ∧
                    source = .young1979TriangularVectorDislocationScreening) ∨
                    (claim = .triangularSourceEstablishesLaterDisclinationTransition ∧
                        source = .young1979TriangularVectorDislocationScreening) ∨
                      (claim = .oneScreeningShellAloneEstablishesUniversalCriticalBehavior ∧
                          source = .young1979TriangularVectorDislocationScreening)

def physicalDipoleInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalDipoleInterpretiveClaim PhysicalDipoleSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedDiluteDipoleScreeningEstablished

private theorem physical_pair_fugacity_value :
    Real.exp (-Real.log 2) = (1 / 2 : Real) := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
  norm_num

private theorem physical_leading_pair_weight_value :
    Real.exp (-2 * Real.log 2) = (1 / 4 : Real) := by
  rw [show (-2 : Real) * Real.log 2 =
    -(Real.log 2 + Real.log 2) by ring]
  rw [Real.exp_neg, Real.exp_add,
    Real.exp_log (by norm_num : (0 : Real) < 2)]
  norm_num

private theorem physical_omitted_pair_weight_value :
    Real.exp (-4 * Real.log 2) = (1 / 16 : Real) := by
  rw [show (-4 : Real) * Real.log 2 =
    -((Real.log 2 + Real.log 2) +
      (Real.log 2 + Real.log 2)) by ring]
  rw [Real.exp_neg, Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num : (0 : Real) < 2)]
  norm_num

private theorem physical_leading_pair_weight_commuted :
    Real.exp (-(Real.log 2 * 2)) = (1 / 4 : Real) := by
  simpa [mul_comm] using physical_leading_pair_weight_value

private theorem physical_omitted_pair_weight_commuted :
    Real.exp (-(Real.log 2 * 4)) = (1 / 16 : Real) := by
  simpa [mul_comm] using physical_omitted_pair_weight_value

private theorem physical_leading_pair_weight_negated_product :
    Real.exp (-(2 * Real.log 2)) = (1 / 4 : Real) := by
  simpa [neg_mul] using physical_leading_pair_weight_value

private theorem physical_omitted_pair_weight_negated_product :
    Real.exp (-(4 * Real.log 2)) = (1 / 16 : Real) := by
  simpa [neg_mul] using physical_omitted_pair_weight_value

theorem physical_scalar_vortex_dipole_screening_is_nonvacuous :
    PhysicalSourceDipoleScreeningAt
        .kosterlitzThouless1973ScalarVortexScreening
          physicalKosterlitzScalarDipoleReadout ∧
      physicalKosterlitzScalarDipoleContext.NonvacuousDipoleScreeningResponseAt := by
  have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have piPositive : 0 < Real.pi := Real.pi_pos
  norm_num [PhysicalSourceDipoleScreeningAt,
    PhysicalDiluteNeutralDipoleShellAt,
    PhysicalFourPiDielectricScreeningAt,
    PhysicalScalarVortexPolarizabilityAt,
    PhysicalScalarIteratedDielectricEquationAt,
    NonvacuousDipoleScreeningResponseAt,
    ScopedDipoleScreeningResponseAt,
    DipoleScreeningDomainAt,
    DipoleShellResponseAt,
    DielectricResponseFormulaAt,
    RenormalizedBindingFormulaAt,
    physicalKosterlitzScalarDipoleContext,
    physicalDipoleScreeningContextAt,
    physicalKosterlitzScalarDipoleReadout,
    physicalDipoleValidity,
    physical_pair_fugacity_value,
    physical_leading_pair_weight_value,
    physical_omitted_pair_weight_value,
    physical_leading_pair_weight_commuted,
    physical_omitted_pair_weight_commuted,
    Real.pi_pos, Real.pi_ne_zero, logPositive]
  all_goals
    simp [physical_leading_pair_weight_negated_product,
      physical_omitted_pair_weight_negated_product, piPositive.le]
    repeat' constructor
    all_goals ring

theorem physical_triangular_vector_dipole_screening_is_nonvacuous :
    PhysicalSourceDipoleScreeningAt
        .young1979TriangularVectorDislocationScreening
          physicalYoungTriangularDipoleReadout ∧
      physicalYoungTriangularDipoleContext.NonvacuousDipoleScreeningResponseAt := by
  have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have piPositive : 0 < Real.pi := Real.pi_pos
  norm_num [PhysicalSourceDipoleScreeningAt,
    PhysicalDiluteNeutralDipoleShellAt,
    PhysicalFourPiDielectricScreeningAt,
    PhysicalTriangularVectorAngularPolarizabilityAt,
    PhysicalTriangularCompositeFugacityAt,
    PhysicalTriangularSourceScopeAt,
    NonvacuousDipoleScreeningResponseAt,
    ScopedDipoleScreeningResponseAt,
    DipoleScreeningDomainAt,
    DipoleShellResponseAt,
    DielectricResponseFormulaAt,
    RenormalizedBindingFormulaAt,
    triangularBurgersNormSquared,
    physicalYoungTriangularDipoleContext,
    physicalDipoleScreeningContextAt,
    physicalYoungTriangularDipoleReadout,
    physicalDipoleValidity,
    physical_pair_fugacity_value,
    physical_leading_pair_weight_value,
    physical_omitted_pair_weight_value,
    physical_leading_pair_weight_commuted,
    physical_omitted_pair_weight_commuted,
    Real.pi_pos, Real.pi_ne_zero, logPositive]
  all_goals
    simp [physical_leading_pair_weight_negated_product,
      physical_omitted_pair_weight_negated_product, piPositive.le]
    repeat' constructor
    all_goals ring

noncomputable def physicalScalarNonneutralDipoleControl :=
  { physicalKosterlitzScalarDipoleReadout with oppositeChargeX := 1 }

noncomputable def physicalScalarUndilutedPairControl :=
  { physicalKosterlitzScalarDipoleReadout with
    leadingPairCorrectionControlled := false }

noncomputable def physicalScalarWrongPolarizability :=
  { physicalKosterlitzScalarDipoleReadout with shellPolarizability := 2 }

noncomputable def physicalScalarUnscaledEquationSubstitution :=
  { physicalKosterlitzScalarDipoleReadout with
    originalEquationNineteenDerivative := -1 }

noncomputable def physicalScalarUncheckedSlowDielectric :=
  { physicalKosterlitzScalarDipoleReadout with
    slowInverseDielectricCheckedAfterward := false }

noncomputable def physicalScalarExactMeanFieldSingularity :=
  { physicalKosterlitzScalarDipoleReadout with
    meanFieldCriticalSingularityClaimedExact := true }

noncomputable def physicalYoungScalarSpeciesSubstitution :=
  { physicalYoungTriangularDipoleReadout with oppositePairSpeciesCount := 1 }

noncomputable def physicalYoungRadialOnlyScreeningControl :
    PhysicalDipoleScreeningReadout :=
  { physicalYoungTriangularDipoleReadout with
    description := .radialOnlyTriangularVectorControl
    angularInteractionIncluded := false
    angularCosTwoThetaAverage := 0
    angularPolarizationReduction := 1
    shellPolarizability := 4
    outerSusceptibility := 3 * Real.pi
    outerDielectric := 1 + 12 * Real.pi ^ 2
    outerBindingCoefficient := 2 / (1 + 12 * Real.pi ^ 2) }

noncomputable def physicalYoungWrongAngularBesselAverage :=
  { physicalYoungTriangularDipoleReadout with angularCosTwoThetaAverage := 0 }

noncomputable def physicalYoungMissingCompositeFusion :=
  { physicalYoungTriangularDipoleReadout with
    compositeBurgersFusionIncluded := false }

noncomputable def physicalYoungMissingQuadraticFugacityTerm :=
  { physicalYoungTriangularDipoleReadout with
    quadraticCompositeFugacityContribution := 0 }

noncomputable def physicalYoungMissingFugacitySelfConsistency :=
  { physicalYoungTriangularDipoleReadout with
    fugacitySelfConsistencyEstablished := false }

noncomputable def physicalYoungClaimedCompleteSquareLattice :=
  { physicalYoungTriangularDipoleReadout with
    squareLatticeCalculationComplete := true }

noncomputable def physicalYoungClaimedCompleteBulkModulus :=
  { physicalYoungTriangularDipoleReadout with
    bulkVacancyCorrectionsIncluded := true }

noncomputable def physicalYoungClaimedLaterDisclinationAnalysis :=
  { physicalYoungTriangularDipoleReadout with
    laterDisclinationTransitionAnalyzed := true }

theorem scalar_dilute_neutral_pairs_polarizability_and_original_equation_are_independent :
    PhysicalDiluteNeutralDipoleShellAt physicalKosterlitzScalarDipoleReadout ∧
      ¬PhysicalDiluteNeutralDipoleShellAt physicalScalarNonneutralDipoleControl ∧
        ¬PhysicalDiluteNeutralDipoleShellAt physicalScalarUndilutedPairControl ∧
          PhysicalScalarVortexPolarizabilityAt
              physicalKosterlitzScalarDipoleReadout ∧
            ¬PhysicalScalarVortexPolarizabilityAt
                physicalScalarWrongPolarizability ∧
              PhysicalScalarIteratedDielectricEquationAt
                  physicalKosterlitzScalarDipoleReadout ∧
                ¬PhysicalScalarIteratedDielectricEquationAt
                    physicalScalarUnscaledEquationSubstitution ∧
                  ¬PhysicalScalarIteratedDielectricEquationAt
                      physicalScalarUncheckedSlowDielectric ∧
                    ¬PhysicalScalarIteratedDielectricEquationAt
                      physicalScalarExactMeanFieldSingularity := by
  have piSquaredLarge : 1 < 4 * Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have source := physical_scalar_vortex_dipole_screening_is_nonvacuous.1
  have dilute := source.1
  have polarization := source.2.2.1
  have equation := source.2.2.2
  refine ⟨dilute, ?_, ?_, polarization, ?_, equation, ?_, ?_, ?_⟩
  · intro nonneutral
    norm_num [PhysicalDiluteNeutralDipoleShellAt,
      physicalScalarNonneutralDipoleControl,
      physicalKosterlitzScalarDipoleReadout] at nonneutral
  · intro uncontrolled
    norm_num [PhysicalDiluteNeutralDipoleShellAt,
      physicalScalarUndilutedPairControl,
      physicalKosterlitzScalarDipoleReadout] at uncontrolled
  · intro incorrect
    norm_num [PhysicalScalarVortexPolarizabilityAt,
      physicalScalarWrongPolarizability,
      physicalKosterlitzScalarDipoleReadout] at incorrect
  · intro substituted
    have originalFormula := substituted.2.2.1
    norm_num [PhysicalScalarIteratedDielectricEquationAt,
      physicalScalarUnscaledEquationSubstitution,
      physicalKosterlitzScalarDipoleReadout] at originalFormula
    nlinarith
  · intro unchecked
    norm_num [PhysicalScalarIteratedDielectricEquationAt,
      physicalScalarUncheckedSlowDielectric,
      physicalKosterlitzScalarDipoleReadout] at unchecked
  · intro exactMeanField
    norm_num [PhysicalScalarIteratedDielectricEquationAt,
      physicalScalarExactMeanFieldSingularity,
      physicalKosterlitzScalarDipoleReadout] at exactMeanField

theorem triangular_species_angular_bessel_and_composite_fugacity_are_independent :
    PhysicalTriangularVectorAngularPolarizabilityAt
        physicalYoungTriangularDipoleReadout ∧
      ¬PhysicalTriangularVectorAngularPolarizabilityAt
          physicalYoungScalarSpeciesSubstitution ∧
        PhysicalFourPiDielectricScreeningAt
            physicalYoungRadialOnlyScreeningControl ∧
          ¬PhysicalTriangularVectorAngularPolarizabilityAt
              physicalYoungRadialOnlyScreeningControl ∧
            ¬PhysicalTriangularVectorAngularPolarizabilityAt
                physicalYoungWrongAngularBesselAverage ∧
              PhysicalTriangularCompositeFugacityAt
                  physicalYoungTriangularDipoleReadout ∧
                ¬PhysicalTriangularCompositeFugacityAt
                    physicalYoungMissingCompositeFusion ∧
                  ¬PhysicalTriangularCompositeFugacityAt
                      physicalYoungMissingQuadraticFugacityTerm ∧
                    ¬PhysicalTriangularCompositeFugacityAt
                      physicalYoungMissingFugacitySelfConsistency := by
  have source := physical_triangular_vector_dipole_screening_is_nonvacuous.1
  have angular := source.2.2.1
  have composite := source.2.2.2.1
  refine ⟨angular, ?_, ?_, ?_, ?_, composite, ?_, ?_, ?_⟩
  · intro scalarSpecies
    norm_num [PhysicalTriangularVectorAngularPolarizabilityAt,
      physicalYoungScalarSpeciesSubstitution,
      physicalYoungTriangularDipoleReadout] at scalarSpecies
  · norm_num [PhysicalFourPiDielectricScreeningAt,
      physicalYoungRadialOnlyScreeningControl,
      physicalYoungTriangularDipoleReadout]
    repeat' constructor
    all_goals ring
  · intro radialOnly
    norm_num [PhysicalTriangularVectorAngularPolarizabilityAt,
      physicalYoungRadialOnlyScreeningControl,
      physicalYoungTriangularDipoleReadout] at radialOnly
  · intro incorrectAverage
    norm_num [PhysicalTriangularVectorAngularPolarizabilityAt,
      physicalYoungWrongAngularBesselAverage,
      physicalYoungTriangularDipoleReadout] at incorrectAverage
  · intro noFusion
    norm_num [PhysicalTriangularCompositeFugacityAt,
      physicalYoungMissingCompositeFusion,
      physicalYoungTriangularDipoleReadout] at noFusion
  · intro missingTerm
    have positiveContribution := missingTerm.2.2.2.2.2.2.2.1
    norm_num [physicalYoungMissingQuadraticFugacityTerm,
      physicalYoungTriangularDipoleReadout] at positiveContribution
  · intro notSelfConsistent
    norm_num [PhysicalTriangularCompositeFugacityAt,
      physicalYoungMissingFugacitySelfConsistency,
      physicalYoungTriangularDipoleReadout] at notSelfConsistent

theorem triangular_dilute_screening_does_not_complete_square_bulk_or_disclinations :
    PhysicalTriangularSourceScopeAt physicalYoungTriangularDipoleReadout ∧
      ¬PhysicalTriangularSourceScopeAt
          physicalYoungClaimedCompleteSquareLattice ∧
        ¬PhysicalTriangularSourceScopeAt
            physicalYoungClaimedCompleteBulkModulus ∧
          ¬PhysicalTriangularSourceScopeAt
            physicalYoungClaimedLaterDisclinationAnalysis := by
  simp [PhysicalTriangularSourceScopeAt,
    physicalYoungTriangularDipoleReadout,
    physicalYoungClaimedCompleteSquareLattice,
    physicalYoungClaimedCompleteBulkModulus,
    physicalYoungClaimedLaterDisclinationAnalysis]

theorem dipole_screening_source_overclaims_remain_epistemically_open :
    physicalDipoleInterpretationPossibility.TentativeAt
        physicalDipoleInterpretationEstablishment
          .positiveDensityWithoutPolarizabilityAlreadyScreens
            .kosterlitzThouless1973ScalarVortexScreening ∧
      physicalDipoleInterpretationPossibility.TentativeAt
          physicalDipoleInterpretationEstablishment
            .scalarMeanFieldSpecificHeatSingularityIsExact
              .kosterlitzThouless1973ScalarVortexScreening ∧
        physicalDipoleInterpretationPossibility.TentativeAt
            physicalDipoleInterpretationEstablishment
              .scalarOriginalDielectricEquationIsLaterUniversalBKTRecursion
                .kosterlitzThouless1973ScalarVortexScreening ∧
          physicalDipoleInterpretationPossibility.TentativeAt
              physicalDipoleInterpretationEstablishment
                .leadingDilutePairExpansionDeterminesDenseDefectRegime
                  .kosterlitzThouless1973ScalarVortexScreening ∧
            physicalDipoleInterpretationPossibility.TentativeAt
                physicalDipoleInterpretationEstablishment
                  .triangularAngularInteractionCanBeDroppedWithoutChangingPolarizability
                    .young1979TriangularVectorDislocationScreening ∧
              physicalDipoleInterpretationPossibility.TentativeAt
                  physicalDipoleInterpretationEstablishment
                    .triangularCompositeChargeFusionDoesNotContributeToFugacityFlow
                      .young1979TriangularVectorDislocationScreening ∧
                physicalDipoleInterpretationPossibility.TentativeAt
                    physicalDipoleInterpretationEstablishment
                      .triangularSourceAlsoCompletesSquareLatticeAnalysis
                        .young1979TriangularVectorDislocationScreening ∧
                  physicalDipoleInterpretationPossibility.TentativeAt
                      physicalDipoleInterpretationEstablishment
                        .triangularBulkModulusIncludesVacancyAndInterstitialCorrections
                          .young1979TriangularVectorDislocationScreening ∧
                    physicalDipoleInterpretationPossibility.TentativeAt
                        physicalDipoleInterpretationEstablishment
                          .triangularSourceEstablishesLaterDisclinationTransition
                            .young1979TriangularVectorDislocationScreening ∧
                      physicalDipoleInterpretationPossibility.TentativeAt
                          physicalDipoleInterpretationEstablishment
                            .oneScreeningShellAloneEstablishesUniversalCriticalBehavior
                              .young1979TriangularVectorDislocationScreening := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalDipoleInterpretationPossibility,
    physicalDipoleInterpretationEstablishment]

theorem dipole_screening_distinguishes_scalar_annuli_vector_burgers_angular_response_composite_fugacity_and_source_scope :
    PhysicalSourceDipoleScreeningAt
        .kosterlitzThouless1973ScalarVortexScreening
          physicalKosterlitzScalarDipoleReadout ∧
      PhysicalSourceDipoleScreeningAt
          .young1979TriangularVectorDislocationScreening
            physicalYoungTriangularDipoleReadout ∧
        physicalKosterlitzScalarDipoleContext.NonvacuousDipoleScreeningResponseAt ∧
          physicalYoungTriangularDipoleContext.NonvacuousDipoleScreeningResponseAt ∧
            physicalKosterlitzScalarDipoleReadout.chargeRank ≠
                physicalYoungTriangularDipoleReadout.chargeRank ∧
              physicalKosterlitzScalarDipoleReadout.oppositePairSpeciesCount ≠
                  physicalYoungTriangularDipoleReadout.oppositePairSpeciesCount ∧
                physicalKosterlitzScalarDipoleReadout.shellPolarizability ≠
                    physicalYoungTriangularDipoleReadout.shellPolarizability ∧
                  physicalYoungTriangularDipoleReadout.fugacityScaleDerivative =
                      physicalYoungTriangularDipoleReadout.quadraticCompositeFugacityContribution ∧
                    physicalDipoleSourceBridgeAt
                        .kosterlitzThouless1973ScalarVortexScreening
                          .scalarIteratedEquationNineteenIsDistinctFromItsRescaling ∧
                      ¬physicalDipoleSourceBridgeAt
                          .young1979TriangularVectorDislocationScreening
                            .scalarIteratedEquationNineteenIsDistinctFromItsRescaling ∧
                        physicalDipoleSourceBridgeAt
                            .young1979TriangularVectorDislocationScreening
                              .triangularFusionGeneratesQuadraticFugacityContribution ∧
                          ¬physicalDipoleSourceBridgeAt
                              .kosterlitzThouless1973ScalarVortexScreening
                                .triangularFusionGeneratesQuadraticFugacityContribution := by
  obtain ⟨scalar, scalarNonvacuous⟩ :=
    physical_scalar_vortex_dipole_screening_is_nonvacuous
  obtain ⟨triangular, triangularNonvacuous⟩ :=
    physical_triangular_vector_dipole_screening_is_nonvacuous
  refine ⟨scalar, triangular, scalarNonvacuous, triangularNonvacuous, ?_⟩
  simp [physicalKosterlitzScalarDipoleReadout,
    physicalYoungTriangularDipoleReadout,
    physicalDipoleSourceBridgeAt, physicalDipoleSourceBridges]

end Countermodels

end DipoleScreeningResponseContext

end

end PhysicsLogic.Framework
