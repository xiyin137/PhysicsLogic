import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import PhysicsLogic.Framework.CosmologicalPerturbationCollapse

/-!
# Formal Logic of Weinberg 1987

This module parses the logic of Steven Weinberg's original paper
*Anthropic Bound on the Cosmological Constant*. The printed nonlinear
Friedmann-to-collapse equations are retained as value-level propositions.
The remaining spherical-collapse reduction, redshift conversion, and
numerical estimates are represented by explicit proposition-valued
calculation hypotheses.

The formalization keeps separate:

* observer compatibility from a probability distribution over parameters;
* an upper bound from a unique prediction or explanation;
* the nonlinear spherical-collapse result from the rejected linear estimate;
* the perturbation-strength distribution that fixes the cap from the
  distinct intrinsic vacuum-energy distribution used below that cap;
* the then-current observational assessments from conditional future tests;
* the positive-cosmological-constant, nonrecollapsing scope from unanalysed
  negative or recollapsing cases.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Weinberg1987

universe u

structure CosmologicalConstantTypes where
  Model : Type u
  World : Type u
  Perturbation : Type u
  BoundSystem : Type u
  Observation : Type u
  PerturbationDistribution : Type u
  IntrinsicVacuumDistribution : Type u
  Condition : Type u

/-- Typed identity of Weinberg's nonlinear spherical-collapse route. -/
inductive WeinbergCollapseDerivation where
  | nonlinearSphericalVacuumEnergyCriterion
deriving DecidableEq, Repr

noncomputable def nonlinearCollapseCoefficient : ℝ :=
  (500 : ℝ) / 729

noncomputable def linearCollapseCoefficient : ℝ :=
  (297 : ℝ) / 100

noncomputable def redshiftBoundCoefficient : ℝ :=
  (1 : ℝ) / 3

noncomputable def quasarRedshift : ℝ :=
  (9 : ℝ) / 2

noncomputable def quasarLowerBoundFactor : ℝ :=
  550

noncomputable def threeOrdersFactor : ℝ :=
  1000

/--
Value data for Weinberg's journal p. 2608 equations (1)-(7). The readout
stores functions and selected values, never proofs of the Friedmann
calculation, early-time limit, or collapse reduction.
-/
structure NonlinearSphericalFormulaReadout where
  gravitationalConstantValue : ℝ
  cosmologicalConstantValue : ℝ
  vacuumEnergyDensityValue : ℝ
  curvatureIncrementValue : ℝ
  scaleFactorValueAt : ℝ → ℝ
  scaleFactorDerivativeValueAt : ℝ → ℝ
  backgroundMatterDensityValueAt : ℝ → ℝ
  overdensityValueAt : ℝ → ℝ
  massConservationConstantValue : ℝ
  perturbationStrengthValue : ℝ
  minimumTimeValue : ℝ

namespace NonlinearSphericalFormulaReadout

/-- Positivity and nonvanishing conditions for the printed real-valued
fractional powers and the early-time density quotient. -/
def PhysicalFormulaDomainAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  0 < readout.gravitationalConstantValue ∧
    0 < readout.vacuumEnergyDensityValue ∧
      0 < readout.perturbationStrengthValue ∧
        0 < readout.minimumTimeValue ∧
          0 < readout.scaleFactorValueAt readout.minimumTimeValue ∧
            0 <
              readout.backgroundMatterDensityValueAt
                  readout.minimumTimeValue +
                readout.overdensityValueAt readout.minimumTimeValue ∧
              ∀ time,
                0 < time →
                  0 < readout.scaleFactorValueAt time ∧
                    0 <
                      readout.backgroundMatterDensityValueAt time +
                        readout.overdensityValueAt time

/-- The value called da/dt is tied to the derivative of the selected scale
factor, rather than being an unrelated named function. -/
def ScaleFactorDerivativeAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  ∀ time,
    0 < time →
      HasDerivAt readout.scaleFactorValueAt
        (readout.scaleFactorDerivativeValueAt time) time

/-- The right-hand side of journal p. 2608 equation (1). -/
noncomputable def friedmannRightHandSideValueAt
    (readout : NonlinearSphericalFormulaReadout)
    (time : ℝ) : ℝ :=
  (8 / 3 : ℝ) * Real.pi * readout.gravitationalConstantValue *
    readout.scaleFactorValueAt time ^ 2 *
      (readout.backgroundMatterDensityValueAt time +
        readout.overdensityValueAt time +
          readout.vacuumEnergyDensityValue)

/-- Journal p. 2608 equation (1), the perturbed Friedmann equation. -/
def EquationOneFriedmannAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  ∀ time,
    0 < time →
      readout.scaleFactorDerivativeValueAt time ^ 2 +
          readout.curvatureIncrementValue =
        readout.friedmannRightHandSideValueAt time

/-- Journal p. 2608 equation (2), rho_V = Lambda/(8 pi G). -/
def EquationTwoVacuumDensityAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.vacuumEnergyDensityValue =
    readout.cosmologicalConstantValue /
      (8 * Real.pi * readout.gravitationalConstantValue)

/-- Journal p. 2608 equation (3), conservation of the perturbed matter mass. -/
def EquationThreeMassConservationAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  ∀ time,
    0 < time →
      readout.scaleFactorValueAt time ^ 3 *
          (readout.backgroundMatterDensityValueAt time +
            readout.overdensityValueAt time) =
        readout.massConservationConstantValue

/-- Journal p. 2608 equation (4), the early-time definition of rho-tilde. -/
def EquationFourPerturbationStrengthLimitAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  Filter.Tendsto
    (fun time : ℝ =>
      readout.overdensityValueAt time ^ 3 /
        readout.backgroundMatterDensityValueAt time ^ 2)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds readout.perturbationStrengthValue)

/--
Journal p. 2608 equation (5), the first-order early-time curvature
increment expressed using rho-tilde.
-/
def EquationFiveCurvatureIncrementAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  Filter.Tendsto
    (fun time : ℝ =>
      (40 / 9 : ℝ) * Real.pi * readout.gravitationalConstantValue *
        readout.scaleFactorValueAt time ^ 2 *
          Real.rpow
            (readout.backgroundMatterDensityValueAt time +
              readout.overdensityValueAt time)
            (2 / 3 : ℝ) *
            Real.rpow readout.perturbationStrengthValue (1 / 3 : ℝ))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds readout.curvatureIncrementValue)

/--
Journal p. 2608 equation (6): at the minimum of the Friedmann right-hand
side, rho + Delta rho = 2 rho_V and the minimum lies below Delta k.
-/
def EquationSixMinimumExpansionConditionAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  (∀ time,
      0 < time →
        readout.friedmannRightHandSideValueAt readout.minimumTimeValue ≤
          readout.friedmannRightHandSideValueAt time) ∧
    readout.backgroundMatterDensityValueAt readout.minimumTimeValue +
          readout.overdensityValueAt readout.minimumTimeValue =
        2 * readout.vacuumEnergyDensityValue ∧
      8 * Real.pi * readout.gravitationalConstantValue *
            Real.rpow readout.vacuumEnergyDensityValue (1 / 3 : ℝ) *
          Real.rpow
              ((readout.backgroundMatterDensityValueAt readout.minimumTimeValue +
                readout.overdensityValueAt readout.minimumTimeValue) / 2)
              (2 / 3 : ℝ) *
            readout.scaleFactorValueAt readout.minimumTimeValue ^ 2 <
        readout.curvatureIncrementValue

/-- Journal p. 2608 equation (7), the nonlinear condensation threshold. -/
def EquationSevenCondensationBoundAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.vacuumEnergyDensityValue <
    nonlinearCollapseCoefficient * readout.perturbationStrengthValue

/--
The full printed nonlinear formula spine. It preserves equations (1)-(7) as
relations among selected values while leaving the physical reduction from
the first six equations to equation (7) as imported physics.
-/
def OriginalEquationsOneThroughSevenFormulaPackageAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt ∧
    readout.ScaleFactorDerivativeAt ∧
      readout.EquationOneFriedmannAt ∧
        readout.EquationTwoVacuumDensityAt ∧
          readout.EquationThreeMassConservationAt ∧
            readout.EquationFourPerturbationStrengthLimitAt ∧
              readout.EquationFiveCurvatureIncrementAt ∧
                readout.EquationSixMinimumExpansionConditionAt ∧
                  readout.EquationSevenCondensationBoundAt

theorem original_formula_package_retains_equation_seven
    (readout : NonlinearSphericalFormulaReadout)
    (formulas : readout.OriginalEquationsOneThroughSevenFormulaPackageAt) :
    readout.EquationSevenCondensationBoundAt :=
  formulas.2.2.2.2.2.2.2.2

end NonlinearSphericalFormulaReadout

/--
Paper-local physical objects, numerical values, and proposition-valued
relations. No field stores a proof of a desired conclusion.
-/
structure AnthropicBoundFramework (T : CosmologicalConstantTypes) where
  selectedModel : T.Model
  selectedWorld : T.World
  selectedPerturbation : T.Perturbation
  selectedSystem : T.BoundSystem
  selectedObservation : T.Observation
  selectedPerturbationDistribution : T.PerturbationDistribution
  selectedIntrinsicVacuumDistribution : T.IntrinsicVacuumDistribution
  selectedCondition : T.Condition

  vacuumEnergyDensity : T.World → ℝ
  presentMatterDensity : T.World → ℝ
  perturbationStrength : T.Perturbation → ℝ
  maximumPerturbationStrength : T.PerturbationDistribution → ℝ
  anthropicUpperBound : T.PerturbationDistribution → ℝ
  observedRedshift : T.Observation → ℝ
  nonlinearSphericalFormulaReadout : NonlinearSphericalFormulaReadout

  conventionalBigBangModel : T.Model → Prop
  continuallyExpanding : T.Model → Prop
  spatiallyFlat : T.Model → Prop
  matterDominatedSinceRecombination : T.Model → Prop
  initiallySmallPerturbations : T.Model → Prop
  modelDescribesWorld : T.Model → T.World → Prop

  priorAdmissible : T.World → Prop
  observerCompatible : T.World → T.Condition → Prop
  conditionedAdmissible : T.Condition → T.World → Prop
  allowedBySelection : T.Condition → ℝ → Prop

  uniformSphericalOverdensity :
    T.Perturbation → T.World → Prop
  positiveCurvatureInterior :
    T.Perturbation → T.World → Prop
  smoothEarlyTimeBranch :
    T.Perturbation → T.World → Prop
  friedmannEquationAppliedTo :
    T.Perturbation → T.Model → Prop
  massConservationAppliedTo :
    T.Perturbation → T.Model → Prop
  gravitationallyCondenses :
    T.Perturbation → T.World → Prop

  formsIn : T.BoundSystem → T.World → Prop
  sufficientlyLargeForLife : T.BoundSystem → Prop
  vacuumEnergyIrrelevantAfterFormation :
    T.BoundSystem → T.World → Prop

  distributionDescribesActualPerturbations :
    T.PerturbationDistribution → T.World → Prop
  boundedAboveByMaximumStrength :
    T.PerturbationDistribution → T.Perturbation → Prop
  smoothFeaturelessBelowAnthropicBound :
    T.IntrinsicVacuumDistribution → ℝ → Prop
  naturalVacuumScaleSetByPlanckPhysics :
    T.IntrinsicVacuumDistribution → Prop
  vacuumValueLikelyWithinOneOrTwoOrdersOfBound :
    T.IntrinsicVacuumDistribution → T.World → ℝ → Prop

  observationRecordsCondensation :
    T.Observation → T.BoundSystem → T.World → Prop
  observationAtOrAboveRedshift :
    T.Observation → ℝ → Prop
  galaxyCountsFavorVacuumDensityFarBelowBound :
    T.Observation → T.World → T.PerturbationDistribution → Prop
  futureHigherRedshiftCondensationsWouldRaiseBound :
    T.Observation → T.World → T.PerturbationDistribution → Prop

  helpsMissingMassAccounting : T.World → Prop
  helpsCosmicAgeAccounting : T.World → Prop
  observedValueAtLeastThreeOrdersBelowBound :
    T.World → T.PerturbationDistribution → Prop
  selectionExplainsObservedSmallness :
    T.World → T.PerturbationDistribution →
      T.IntrinsicVacuumDistribution → Prop

  negativeVacuumEnergyCaseDeferred : T.Model → Prop
  recollapsingCosmologiesDeferred : T.Model → Prop
  perturbationDistributionUndetermined : T.PerturbationDistribution → Prop
  observationalInterpretationUnsettled : T.Observation → Prop

namespace AnthropicBoundFramework

variable {T : CosmologicalConstantTypes}

def ModelScope
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.conventionalBigBangModel framework.selectedModel ∧
    framework.continuallyExpanding framework.selectedModel ∧
      framework.spatiallyFlat framework.selectedModel ∧
        framework.matterDominatedSinceRecombination
          framework.selectedModel ∧
          framework.initiallySmallPerturbations
            framework.selectedModel ∧
            framework.modelDescribesWorld
              framework.selectedModel framework.selectedWorld

def SelectedWorldConditioned
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.conditionedAdmissible
    framework.selectedCondition framework.selectedWorld

def CorrectConditioning
    (framework : AnthropicBoundFramework T) : Prop :=
  ∀ world,
    framework.conditionedAdmissible framework.selectedCondition world ↔
      framework.priorAdmissible world ∧
        framework.observerCompatible world framework.selectedCondition

def SelectionBoundSound
    (framework : AnthropicBoundFramework T) : Prop :=
  ∀ world,
    framework.priorAdmissible world →
      framework.observerCompatible world framework.selectedCondition →
        framework.allowedBySelection framework.selectedCondition
          (framework.vacuumEnergyDensity world)

theorem selected_world_makes_conditioning_nonvacuous
    (framework : AnthropicBoundFramework T)
    (conditioned : framework.SelectedWorldConditioned) :
    ∃ world,
      framework.conditionedAdmissible framework.selectedCondition world :=
  ⟨framework.selectedWorld, conditioned⟩

/--
The paper's physical bridge: for the positive-vacuum, nonrecollapsing scope,
observer compatibility is identified with prior formation of a sufficiently
large gravitationally bound system.
-/
def BoundSystemSelectionCriterion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.ModelScope →
    (framework.observerCompatible
        framework.selectedWorld framework.selectedCondition ↔
      ∃ system,
        framework.formsIn system framework.selectedWorld ∧
          framework.sufficientlyLargeForLife system ∧
            framework.vacuumEnergyIrrelevantAfterFormation
              system framework.selectedWorld)

def SelectionConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.priorAdmissible framework.selectedWorld ∧
    framework.observerCompatible
      framework.selectedWorld framework.selectedCondition ∧
      framework.allowedBySelection framework.selectedCondition
        (framework.vacuumEnergyDensity framework.selectedWorld) ∧
        ∃ system,
          framework.formsIn system framework.selectedWorld ∧
            framework.sufficientlyLargeForLife system ∧
              framework.vacuumEnergyIrrelevantAfterFormation
                system framework.selectedWorld

theorem correct_conditioning_and_bound_system_criterion_establish_selection
    (framework : AnthropicBoundFramework T)
    (scope : framework.ModelScope)
    (conditioned : framework.SelectedWorldConditioned)
    (correct : framework.CorrectConditioning)
    (bound : framework.SelectionBoundSound)
    (criterion : framework.BoundSystemSelectionCriterion) :
    framework.SelectionConclusion := by
  have requirements := (correct framework.selectedWorld).1 conditioned
  have allowed := bound framework.selectedWorld requirements.1 requirements.2
  have system := (criterion scope).1 requirements.2
  exact
    ⟨requirements.1, requirements.2, allowed, system⟩

def SphericalCollapseSetup
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.ModelScope ∧
    framework.uniformSphericalOverdensity
      framework.selectedPerturbation framework.selectedWorld ∧
      framework.positiveCurvatureInterior
        framework.selectedPerturbation framework.selectedWorld ∧
        framework.smoothEarlyTimeBranch
          framework.selectedPerturbation framework.selectedWorld ∧
          framework.friedmannEquationAppliedTo
            framework.selectedPerturbation framework.selectedModel ∧
            framework.massConservationAppliedTo
              framework.selectedPerturbation framework.selectedModel ∧
              0 <
                framework.perturbationStrength
                  framework.selectedPerturbation ∧
                0 <
                  framework.vacuumEnergyDensity
                    framework.selectedWorld

def NonlinearCondensationBound
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.vacuumEnergyDensity framework.selectedWorld <
    nonlinearCollapseCoefficient *
      framework.perturbationStrength framework.selectedPerturbation

/--
The selected formula readout is tied back to the world and perturbation used
by the paper-local collapse criterion, so equation (7) is not merely an
unattached numerical display.
-/
def SelectedNonlinearSphericalFormulaPackageAt
    (framework : AnthropicBoundFramework T) : Prop :=
  (framework.nonlinearSphericalFormulaReadout
      |>.OriginalEquationsOneThroughSevenFormulaPackageAt) ∧
    framework.nonlinearSphericalFormulaReadout.vacuumEnergyDensityValue =
        framework.vacuumEnergyDensity framework.selectedWorld ∧
      framework.nonlinearSphericalFormulaReadout.perturbationStrengthValue =
        framework.perturbationStrength framework.selectedPerturbation

theorem selected_formula_package_retains_nonlinear_condensation_bound
    (framework : AnthropicBoundFramework T)
    (formulas : framework.SelectedNonlinearSphericalFormulaPackageAt) :
    framework.NonlinearCondensationBound := by
  rcases formulas with ⟨readoutFormulas, vacuumDensity, strength⟩
  have equationSeven :=
    framework.nonlinearSphericalFormulaReadout
      |>.original_formula_package_retains_equation_seven readoutFormulas
  simpa [NonlinearCondensationBound,
    NonlinearSphericalFormulaReadout.EquationSevenCondensationBoundAt,
    vacuumDensity, strength] using equationSeven

def NonlinearCollapseCalculation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.SphericalCollapseSetup →
    (framework.gravitationallyCondenses
        framework.selectedPerturbation framework.selectedWorld ↔
      framework.NonlinearCondensationBound) ∧
      framework.SelectedNonlinearSphericalFormulaPackageAt

/--
Raw source premises for the nonlinear spherical calculation on journal
p. 2608, culminating in Eq. (7). Maximum-perturbation selection, observer
conditioning, redshift conversion, and the intrinsic vacuum prior are not
part of this derivation relation.
-/
def WeinbergCollapseDerivationObtains
    (framework : AnthropicBoundFramework T) :
    WeinbergCollapseDerivation → Prop
  | .nonlinearSphericalVacuumEnergyCriterion =>
      framework.SphericalCollapseSetup ∧
        framework.NonlinearCollapseCalculation

def NonlinearCollapseConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.gravitationallyCondenses
      framework.selectedPerturbation framework.selectedWorld ↔
    framework.NonlinearCondensationBound

/--
The direct paper result on p. 2608: the selected spherical setup is realized
and the nonlinear calculation has produced its exact collapse criterion.
The implication-valued calculation contract is deliberately not retained.
-/
def EstablishedNonlinearSphericalCollapse
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.SphericalCollapseSetup ∧
    framework.NonlinearCollapseConclusion ∧
      framework.SelectedNonlinearSphericalFormulaPackageAt

theorem nonlinear_spherical_collapse_yields_anthropic_condensation_bound
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.NonlinearCollapseCalculation) :
    framework.EstablishedNonlinearSphericalCollapse :=
  ⟨setup, calculation setup⟩

/--
The nonlinear calculation retains Weinberg's actual equations (1)-(7), not
only a named spherical-collapse calculation and the final coefficient.
-/
theorem nonlinear_collapse_calculation_retains_original_equations_one_through_seven
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.NonlinearCollapseCalculation) :
    framework.SelectedNonlinearSphericalFormulaPackageAt :=
  (calculation setup).2

theorem established_nonlinear_collapse_retains_original_equations_one_through_seven
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.SelectedNonlinearSphericalFormulaPackageAt :=
  collapse.2.2

def toSharedCollapseContext
    (framework : AnthropicBoundFramework T) :
    PhysicsLogic.Framework.CosmologicalPerturbationCollapseContext
      T.World T.Perturbation T.Model where
  selectedBackground := framework.selectedWorld
  selectedPerturbation := framework.selectedPerturbation
  selectedRegime := framework.selectedModel
  backgroundModelValidAt := fun world model =>
    world = framework.selectedWorld ∧
      model = framework.selectedModel ∧
        framework.ModelScope
  perturbationRepresentedAt := fun perturbation world model =>
    perturbation = framework.selectedPerturbation ∧
      world = framework.selectedWorld ∧
        model = framework.selectedModel ∧
          framework.uniformSphericalOverdensity
            perturbation world
  expansionAndGravityApplicableAt := fun perturbation world model =>
    perturbation = framework.selectedPerturbation ∧
      world = framework.selectedWorld ∧
        model = framework.selectedModel ∧
          framework.positiveCurvatureInterior perturbation world ∧
            framework.smoothEarlyTimeBranch perturbation world ∧
              framework.friedmannEquationAppliedTo perturbation model ∧
                framework.massConservationAppliedTo perturbation model ∧
                  0 < framework.perturbationStrength perturbation ∧
                    0 < framework.vacuumEnergyDensity world
  collapseCriterionAt := fun perturbation world _model =>
    framework.vacuumEnergyDensity world <
      nonlinearCollapseCoefficient *
        framework.perturbationStrength perturbation
  gravitationallyCollapsesAt := fun perturbation world _model =>
    framework.gravitationallyCondenses perturbation world

def sharedCollapseModel
    (framework : AnthropicBoundFramework T) :
    PhysicsLogic.Framework.CosmologicalPerturbationCollapseModel
      T.World T.Perturbation T.Model :=
  framework.toSharedCollapseContext.calculationModel

theorem collapse_model_retains_paper_semantics
    (framework : AnthropicBoundFramework T) :
    framework.toSharedCollapseContext
      |>.SelectedCosmologicalPerturbationCollapseSemanticsAt
        framework.sharedCollapseModel :=
  rfl

def toSharedCollapseInterpretation
    (framework : AnthropicBoundFramework T) :
    PhysicsLogic.Framework.CosmologicalPerturbationCollapseInterpretation
      (AnthropicBoundFramework T) T.World
        T.World T.Perturbation T.Model where
  theoryUsesCollapseModel := fun theory model =>
    theory = framework ∧ model = framework.sharedCollapseModel
  collapseModelRepresentsWorld := fun model world =>
    model = framework.sharedCollapseModel ∧
      world = framework.selectedWorld
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.sharedCollapseModel ∧
        framework.toSharedCollapseContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedWorld ∧
      model = framework.sharedCollapseModel ∧
        framework.toSharedCollapseContext.ClaimHoldsAt model claim

theorem spherical_setup_realizes_shared_collapse_setup
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext.CollapseSetupAt
      framework.sharedCollapseModel := by
  exact
    ⟨⟨rfl, rfl, setup.1⟩,
      ⟨rfl, rfl, rfl, setup.2.1⟩,
      ⟨rfl, rfl, rfl, setup.2.2.1, setup.2.2.2.1,
        setup.2.2.2.2.1, setup.2.2.2.2.2.1,
        setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2⟩⟩

theorem weinberg_inputs_realize_selected_collapse_setup
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext
      |>.SelectedCosmologicalPerturbationCollapseSetupAt
        framework.sharedCollapseModel :=
  ⟨framework.collapse_model_retains_paper_semantics,
    framework.spherical_setup_realizes_shared_collapse_setup setup⟩

/-- The shared selected setup reconstructs Weinberg's spherical setup. -/
theorem shared_collapse_setup_recovers_spherical_setup
    (framework : AnthropicBoundFramework T)
    (sharedSetup :
      framework.toSharedCollapseContext.CollapseSetupAt
        framework.sharedCollapseModel) :
    framework.SphericalCollapseSetup := by
  simpa [SphericalCollapseSetup, toSharedCollapseContext,
    sharedCollapseModel,
    PhysicsLogic.Framework.CosmologicalPerturbationCollapseContext.calculationModel,
    PhysicsLogic.Framework.CosmologicalPerturbationCollapseContext.CollapseSetupAt]
    using sharedSetup

/--
The raw nonlinear calculation realizes the shared calculation contract by
reconstructing, then consuming, the paper-local spherical setup.
-/
theorem nonlinear_collapse_calculation_realizes_shared_collapse_calculation
    (framework : AnthropicBoundFramework T)
    (calculation : framework.NonlinearCollapseCalculation) :
    framework.toSharedCollapseContext.CollapseCriterionCalculationAt
      framework.sharedCollapseModel := by
  intro sharedSetup
  exact
    (calculation
      (framework.shared_collapse_setup_recovers_spherical_setup sharedSetup)).1

/-- The raw source inputs make the shared collapse route applicable. -/
theorem weinberg_source_inputs_make_shared_collapse_route_applicable
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.NonlinearCollapseCalculation) :
    framework.toSharedCollapseContext.CollapseCriterionRouteApplicableAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.setup_and_calculation_make_route_applicable
      (framework.weinberg_inputs_realize_selected_collapse_setup setup)
      (framework
        |>.nonlinear_collapse_calculation_realizes_shared_collapse_calculation
          calculation)

theorem established_nonlinear_collapse_realizes_shared_collapse_calculation
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.toSharedCollapseContext.CollapseCriterionCalculationAt
      framework.sharedCollapseModel := by
  intro _sharedSetup
  exact collapse.2.1

theorem weinberg_inputs_make_shared_collapse_route_applicable
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.toSharedCollapseContext.CollapseCriterionRouteApplicableAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.setup_and_calculation_make_route_applicable
      (framework.weinberg_inputs_realize_selected_collapse_setup collapse.1)
      (framework
        |>.established_nonlinear_collapse_realizes_shared_collapse_calculation
          collapse)

theorem weinberg_route_realizes_shared_collapse_criterion
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.toSharedCollapseContext.EstablishedCollapseCriterionAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.applicable_route_establishes_exact_collapse_criterion
      (framework
        |>.weinberg_inputs_make_shared_collapse_route_applicable
          collapse)

/--
Original p. 2608 reaches the model-native shared stopping point: the selected
background, spherical perturbation, and regime satisfy the setup, and the
nonlinear calculation identifies collapse exactly with its criterion.
Observer selection and the anthropic bound remain paper-local.
-/
theorem weinberg_route_exhibits_nonvacuous_shared_collapse_criterion
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.sharedCollapseModel
      |>.NonvacuousExactCollapseCriterionAt :=
  framework.toSharedCollapseContext
    |>.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
      (framework
        |>.weinberg_route_realizes_shared_collapse_criterion
          collapse)

/--
The exact nonlinear collapse criterion becomes a structural explanation only
when its selected vacuum-energy bound is also supplied. The established
criterion alone does not assert that this bound is satisfied.
-/
theorem weinberg_satisfied_bound_realizes_structural_collapse_explanation
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse)
    (satisfied : framework.NonlinearCondensationBound) :
    framework.sharedCollapseModel.DirectStructuralCollapseExplanationAt := by
  apply
    framework.toSharedCollapseContext
      |>.applicable_route_and_satisfaction_realize_structural_collapse_explanation
        (framework
          |>.weinberg_inputs_make_shared_collapse_route_applicable collapse)
  change framework.NonlinearCondensationBound
  exact satisfied

/--
Weinberg's raw spherical setup, nonlinear calculation, and separately
satisfied Eq. (7) bound realize source-sensitive structural collapse
explanation. Observer selection, perturbation maxima, redshift conversion, and
the generic established criterion are not inputs.
-/
theorem weinberg_source_inputs_realize_source_structural_collapse_explanation
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.NonlinearCollapseCalculation)
    (satisfied : framework.NonlinearCondensationBound) :
    framework.toSharedCollapseContext.SourceStructuralCollapseExplanationAt
      framework.sharedCollapseModel
      .nonlinearSphericalVacuumEnergyCriterion
      framework.WeinbergCollapseDerivationObtains := by
  have sourceRealized :
      framework.WeinbergCollapseDerivationObtains
        .nonlinearSphericalVacuumEnergyCriterion :=
    ⟨setup, calculation⟩
  apply
    framework.toSharedCollapseContext
      |>.source_derivation_applicable_route_and_satisfaction_realize_source_structural_collapse_explanation
        .nonlinearSphericalVacuumEnergyCriterion
        framework.WeinbergCollapseDerivationObtains sourceRealized
        (framework
          |>.weinberg_source_inputs_make_shared_collapse_route_applicable
            setup calculation)
  change framework.NonlinearCondensationBound
  exact satisfied

theorem weinberg_collapse_model_inputs_establish_theory_model_grounding
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext.TheoryModelGroundingAt
      framework.toSharedCollapseInterpretation
        framework framework.selectedWorld framework.sharedCollapseModel := by
  let shared := framework.toSharedCollapseContext
  let interpretation := framework.toSharedCollapseInterpretation
  have selectedSetup :=
    framework.weinberg_inputs_realize_selected_collapse_setup setup
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation framework framework.selectedWorld
        framework.sharedCollapseModel
  · exact selectedSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem weinberg_route_establishes_grounded_collapse_criterion
    (framework : AnthropicBoundFramework T)
    (collapse : framework.EstablishedNonlinearSphericalCollapse) :
    framework.toSharedCollapseContext
      |>.TheoryModelGroundedCollapseCriterionAt
        framework.toSharedCollapseInterpretation
          framework framework.selectedWorld framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.established_result_and_grounding_establish_grounded_result
      (framework
        |>.weinberg_route_realizes_shared_collapse_criterion
          collapse)
      (framework
        |>.weinberg_collapse_model_inputs_establish_theory_model_grounding
          collapse.1)

theorem grounded_weinberg_collapse_criterion_transfers_every_shared_claim
    (framework : AnthropicBoundFramework T)
    (grounded :
      framework.toSharedCollapseContext
        |>.TheoryModelGroundedCollapseCriterionAt
          framework.toSharedCollapseInterpretation
            framework framework.selectedWorld framework.sharedCollapseModel) :
    ∀ claim,
      (framework.toSharedCollapseContext
        |>.toTheoryModelContext framework.toSharedCollapseInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.CosmologicalPerturbationCollapseContext.collapseTheoryAt
            framework framework.sharedCollapseModel)
          claim ()) ∧
        (framework.toSharedCollapseContext
          |>.toTheoryModelContext framework.toSharedCollapseInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.CosmologicalPerturbationCollapseContext.collapseWorldAt
              framework.selectedWorld framework.sharedCollapseModel)
            claim ()) :=
  framework.toSharedCollapseContext
    |>.grounded_collapse_transfers_all_claims_to_theory_and_world grounded

def LinearAnalysisCalculation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.SphericalCollapseSetup →
    framework.gravitationallyCondenses
        framework.selectedPerturbation framework.selectedWorld →
      framework.vacuumEnergyDensity framework.selectedWorld <
        linearCollapseCoefficient *
          framework.perturbationStrength framework.selectedPerturbation

def LinearAnalysisConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.gravitationallyCondenses
      framework.selectedPerturbation framework.selectedWorld →
    framework.vacuumEnergyDensity framework.selectedWorld <
      linearCollapseCoefficient *
        framework.perturbationStrength framework.selectedPerturbation

def LinearEstimateMatchesNonlinearThreshold
    (framework : AnthropicBoundFramework T) : Prop :=
  linearCollapseCoefficient *
      framework.perturbationStrength framework.selectedPerturbation =
    nonlinearCollapseCoefficient *
      framework.perturbationStrength framework.selectedPerturbation

def LinearComparisonConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.EstablishedNonlinearSphericalCollapse ∧
    framework.LinearAnalysisConclusion ∧
      ¬framework.LinearEstimateMatchesNonlinearThreshold

theorem positive_perturbation_separates_linear_and_nonlinear_thresholds
    (framework : AnthropicBoundFramework T)
    (setup : framework.SphericalCollapseSetup) :
    ¬framework.LinearEstimateMatchesNonlinearThreshold := by
  intro equality
  have positive :
      0 <
        framework.perturbationStrength
          framework.selectedPerturbation :=
    setup.2.2.2.2.2.2.1
  have nonzero :
      framework.perturbationStrength
          framework.selectedPerturbation ≠ 0 :=
    ne_of_gt positive
  have coefficientsEqual :
      linearCollapseCoefficient =
        nonlinearCollapseCoefficient := by
    exact
      (mul_right_cancel₀ nonzero equality)
  have coefficientsDiffer :
      linearCollapseCoefficient ≠
        nonlinearCollapseCoefficient := by
    norm_num [linearCollapseCoefficient,
      nonlinearCollapseCoefficient]
  exact coefficientsDiffer coefficientsEqual

theorem linear_analysis_bound_does_not_recover_nonlinear_collapse_threshold
    (framework : AnthropicBoundFramework T)
    (nonlinear : framework.EstablishedNonlinearSphericalCollapse)
    (linearCalculation : framework.LinearAnalysisCalculation) :
    framework.LinearComparisonConclusion :=
  ⟨nonlinear, linearCalculation nonlinear.1,
    framework.positive_perturbation_separates_linear_and_nonlinear_thresholds
      nonlinear.1⟩

def PerturbationDistributionSetup
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.distributionDescribesActualPerturbations
      framework.selectedPerturbationDistribution framework.selectedWorld ∧
    framework.boundedAboveByMaximumStrength
      framework.selectedPerturbationDistribution
        framework.selectedPerturbation ∧
      0 <
        framework.maximumPerturbationStrength
          framework.selectedPerturbationDistribution

def MaximumStrengthAnthropicBoundCalculation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.EstablishedNonlinearSphericalCollapse →
    framework.PerturbationDistributionSetup →
      framework.anthropicUpperBound
          framework.selectedPerturbationDistribution =
        nonlinearCollapseCoefficient *
          framework.maximumPerturbationStrength
            framework.selectedPerturbationDistribution

def MaximumStrengthAnthropicCapConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.anthropicUpperBound
      framework.selectedPerturbationDistribution =
    nonlinearCollapseCoefficient *
      framework.maximumPerturbationStrength
        framework.selectedPerturbationDistribution

theorem nonlinear_threshold_and_maximum_strength_establish_anthropic_cap
    (framework : AnthropicBoundFramework T)
    (nonlinear : framework.EstablishedNonlinearSphericalCollapse)
    (distribution : framework.PerturbationDistributionSetup)
    (calculation : framework.MaximumStrengthAnthropicBoundCalculation) :
    framework.MaximumStrengthAnthropicCapConclusion :=
  calculation nonlinear distribution

def HighRedshiftObservationSetup
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.ModelScope ∧
    framework.observationRecordsCondensation
      framework.selectedObservation framework.selectedSystem
        framework.selectedWorld ∧
      framework.sufficientlyLargeForLife framework.selectedSystem ∧
        framework.observationAtOrAboveRedshift
          framework.selectedObservation
            (framework.observedRedshift framework.selectedObservation) ∧
          0 <
            framework.presentMatterDensity framework.selectedWorld

def CollapseTimeRedshiftCalculation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.HighRedshiftObservationSetup →
    framework.PerturbationDistributionSetup →
      nonlinearCollapseCoefficient *
          framework.maximumPerturbationStrength
            framework.selectedPerturbationDistribution >
        redshiftBoundCoefficient * Real.pi ^ 2 *
          framework.presentMatterDensity framework.selectedWorld *
            (1 + framework.observedRedshift
              framework.selectedObservation) ^ 3

def QuasarNumericalEvaluation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.HighRedshiftObservationSetup →
    framework.observedRedshift framework.selectedObservation =
        quasarRedshift →
      redshiftBoundCoefficient * Real.pi ^ 2 *
          framework.presentMatterDensity framework.selectedWorld *
            (1 + framework.observedRedshift
              framework.selectedObservation) ^ 3 >
        quasarLowerBoundFactor *
          framework.presentMatterDensity framework.selectedWorld

def QuasarEmpiricalBoundConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.anthropicUpperBound
      framework.selectedPerturbationDistribution >
    quasarLowerBoundFactor *
      framework.presentMatterDensity framework.selectedWorld

theorem high_redshift_quasar_establishes_empirical_lower_bound_on_anthropic_cap
    (framework : AnthropicBoundFramework T)
    (setup : framework.HighRedshiftObservationSetup)
    (quasar : framework.observedRedshift framework.selectedObservation =
      quasarRedshift)
    (distribution : framework.PerturbationDistributionSetup)
    (cap : framework.MaximumStrengthAnthropicCapConclusion)
    (redshiftCalculation : framework.CollapseTimeRedshiftCalculation)
    (numericalEvaluation : framework.QuasarNumericalEvaluation) :
    framework.QuasarEmpiricalBoundConclusion := by
  change
    framework.anthropicUpperBound
        framework.selectedPerturbationDistribution >
      quasarLowerBoundFactor *
        framework.presentMatterDensity framework.selectedWorld
  rw [cap]
  exact gt_trans (redshiftCalculation setup distribution)
    (numericalEvaluation setup quasar)

def IntrinsicVacuumDistributionAssumption
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.smoothFeaturelessBelowAnthropicBound
      framework.selectedIntrinsicVacuumDistribution
      (framework.anthropicUpperBound
        framework.selectedPerturbationDistribution) ∧
    framework.naturalVacuumScaleSetByPlanckPhysics
      framework.selectedIntrinsicVacuumDistribution

def SmoothDistributionSetup
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.PerturbationDistributionSetup ∧
    framework.MaximumStrengthAnthropicCapConclusion ∧
      framework.IntrinsicVacuumDistributionAssumption

theorem computed_cap_and_intrinsic_distribution_establish_smooth_distribution_setup
    (framework : AnthropicBoundFramework T)
    (perturbations : framework.PerturbationDistributionSetup)
    (cap : framework.MaximumStrengthAnthropicCapConclusion)
    (intrinsic : framework.IntrinsicVacuumDistributionAssumption) :
    framework.SmoothDistributionSetup :=
  ⟨perturbations, cap, intrinsic⟩

theorem smooth_distribution_setup_retains_cap_indexed_intrinsic_distribution
    (framework : AnthropicBoundFramework T)
    (setup : framework.SmoothDistributionSetup) :
    framework.smoothFeaturelessBelowAnthropicBound
        framework.selectedIntrinsicVacuumDistribution
        (framework.anthropicUpperBound
          framework.selectedPerturbationDistribution) ∧
      framework.naturalVacuumScaleSetByPlanckPhysics
        framework.selectedIntrinsicVacuumDistribution :=
  setup.2.2

def NearBoundExpectationBridge
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.SmoothDistributionSetup →
    framework.vacuumValueLikelyWithinOneOrTwoOrdersOfBound
      framework.selectedIntrinsicVacuumDistribution
        framework.selectedWorld
        (framework.anthropicUpperBound
          framework.selectedPerturbationDistribution)

def NearBoundExpectationConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.vacuumValueLikelyWithinOneOrTwoOrdersOfBound
    framework.selectedIntrinsicVacuumDistribution
      framework.selectedWorld
      (framework.anthropicUpperBound
        framework.selectedPerturbationDistribution)

theorem smooth_intrinsic_distribution_supports_near_bound_expectation
    (framework : AnthropicBoundFramework T)
    (setup : framework.SmoothDistributionSetup)
    (bridge : framework.NearBoundExpectationBridge) :
    framework.NearBoundExpectationConclusion :=
  bridge setup

def PhenomenologicalBenefitCalculation
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.NearBoundExpectationConclusion →
    framework.helpsMissingMassAccounting framework.selectedWorld ∧
      framework.helpsCosmicAgeAccounting framework.selectedWorld

def DistributionAndBenefitConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.NearBoundExpectationConclusion ∧
    framework.helpsMissingMassAccounting framework.selectedWorld ∧
      framework.helpsCosmicAgeAccounting framework.selectedWorld

theorem near_bound_value_can_address_missing_mass_and_age_assessments
    (framework : AnthropicBoundFramework T)
    (expectation : framework.NearBoundExpectationConclusion)
    (calculation : framework.PhenomenologicalBenefitCalculation) :
    framework.DistributionAndBenefitConclusion := by
  exact ⟨expectation, calculation expectation⟩

def ExplanatoryFailureBridge
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.NearBoundExpectationConclusion →
    framework.observedValueAtLeastThreeOrdersBelowBound
        framework.selectedWorld
          framework.selectedPerturbationDistribution →
      ¬framework.selectionExplainsObservedSmallness
        framework.selectedWorld
          framework.selectedPerturbationDistribution
          framework.selectedIntrinsicVacuumDistribution

def GalaxyCountChallenge
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.galaxyCountsFavorVacuumDensityFarBelowBound
      framework.selectedObservation framework.selectedWorld
        framework.selectedPerturbationDistribution →
    framework.observedValueAtLeastThreeOrdersBelowBound
      framework.selectedWorld
        framework.selectedPerturbationDistribution

def HigherRedshiftChallenge
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.futureHigherRedshiftCondensationsWouldRaiseBound
      framework.selectedObservation framework.selectedWorld
        framework.selectedPerturbationDistribution →
    framework.observedValueAtLeastThreeOrdersBelowBound
      framework.selectedWorld
        framework.selectedPerturbationDistribution

def QualifiedScope
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.negativeVacuumEnergyCaseDeferred framework.selectedModel ∧
    framework.recollapsingCosmologiesDeferred framework.selectedModel ∧
      framework.perturbationDistributionUndetermined
        framework.selectedPerturbationDistribution ∧
        framework.observationalInterpretationUnsettled
          framework.selectedObservation

def ConditionalExplanatoryFailure
    (framework : AnthropicBoundFramework T) : Prop :=
  (framework.galaxyCountsFavorVacuumDensityFarBelowBound
      framework.selectedObservation framework.selectedWorld
        framework.selectedPerturbationDistribution →
    ¬framework.selectionExplainsObservedSmallness
      framework.selectedWorld
        framework.selectedPerturbationDistribution
        framework.selectedIntrinsicVacuumDistribution) ∧
  (framework.futureHigherRedshiftCondensationsWouldRaiseBound
      framework.selectedObservation framework.selectedWorld
        framework.selectedPerturbationDistribution →
    ¬framework.selectionExplainsObservedSmallness
      framework.selectedWorld
        framework.selectedPerturbationDistribution
        framework.selectedIntrinsicVacuumDistribution)

def QualifiedPaperConclusion
    (framework : AnthropicBoundFramework T) : Prop :=
  framework.SelectionConclusion ∧
    framework.EstablishedNonlinearSphericalCollapse ∧
      framework.LinearComparisonConclusion ∧
        framework.QuasarEmpiricalBoundConclusion ∧
          framework.DistributionAndBenefitConclusion ∧
            framework.ConditionalExplanatoryFailure ∧
              framework.QualifiedScope

theorem observations_far_below_the_bound_conditionally_defeat_selection_explanation
    (framework : AnthropicBoundFramework T)
    (expectation : framework.NearBoundExpectationConclusion)
    (failureBridge : framework.ExplanatoryFailureBridge)
    (galaxyChallenge : framework.GalaxyCountChallenge)
    (redshiftChallenge : framework.HigherRedshiftChallenge) :
    framework.ConditionalExplanatoryFailure := by
  constructor
  · intro galaxyCounts
    exact failureBridge expectation (galaxyChallenge galaxyCounts)
  · intro higherRedshift
    exact failureBridge expectation (redshiftChallenge higherRedshift)

theorem complete_qualified_anthropic_bound_argument
    (framework : AnthropicBoundFramework T)
    (selection : framework.SelectionConclusion)
    (nonlinear : framework.EstablishedNonlinearSphericalCollapse)
    (linear : framework.LinearComparisonConclusion)
    (empiricalBound : framework.QuasarEmpiricalBoundConclusion)
    (distributionAndBenefits : framework.DistributionAndBenefitConclusion)
    (failure : framework.ConditionalExplanatoryFailure)
    (scope : framework.QualifiedScope) :
    framework.QualifiedPaperConclusion :=
  ⟨selection, nonlinear, linear, empiricalBound, distributionAndBenefits,
    failure, scope⟩

namespace Countermodels

inductive TestSelectionWorld where
  | lowerVacuumEnergy
  | higherVacuumEnergy
deriving DecidableEq, Repr

def testVacuumEnergyValue : TestSelectionWorld → ℝ
  | .lowerVacuumEnergy => 100
  | .higherVacuumEnergy => 200

def testMaximumPerturbationStrengthValue
    (_world : TestSelectionWorld) : ℝ :=
  729

def testPriorAdmissible (world : TestSelectionWorld) : Prop :=
  0 ≤ testVacuumEnergyValue world ∧
    0 < testMaximumPerturbationStrengthValue world

def testObserverCompatible (world : TestSelectionWorld) : Prop :=
  testVacuumEnergyValue world <
    nonlinearCollapseCoefficient *
      testMaximumPerturbationStrengthValue world

def testConditionedAdmissible (world : TestSelectionWorld) : Prop :=
  testPriorAdmissible world ∧ testObserverCompatible world

def testParameterValue (world : TestSelectionWorld) : ℝ :=
  testVacuumEnergyValue world

def testAllowedBySelection (value : ℝ) : Prop :=
  0 ≤ value ∧ value < 500

def TestCorrectlyConditioned : Prop :=
  ∀ world,
    testConditionedAdmissible world ↔
      testPriorAdmissible world ∧ testObserverCompatible world

def TestSelectionBoundSound : Prop :=
  ∀ world,
    testPriorAdmissible world →
      testObserverCompatible world →
        testAllowedBySelection (testParameterValue world)

def TestSelectionIdentifiesParameter : Prop :=
  (∃ world, testConditionedAdmissible world) ∧
    ∀ first second,
      testConditionedAdmissible first →
        testConditionedAdmissible second →
          testParameterValue first = testParameterValue second

theorem a_sound_selection_bound_need_not_identify_one_parameter :
    TestCorrectlyConditioned ∧
      TestSelectionBoundSound ∧
        ¬TestSelectionIdentifiesParameter := by
  refine ⟨?_, ?_, ?_⟩
  · intro world
    rfl
  · intro world prior compatible
    cases world <;>
      norm_num [testAllowedBySelection, testParameterValue,
        testVacuumEnergyValue]
  · intro identified
    have lowerConditioned :
        testConditionedAdmissible .lowerVacuumEnergy := by
      norm_num [testConditionedAdmissible, testPriorAdmissible,
        testObserverCompatible, testVacuumEnergyValue,
        testMaximumPerturbationStrengthValue, nonlinearCollapseCoefficient]
    have higherConditioned :
        testConditionedAdmissible .higherVacuumEnergy := by
      norm_num [testConditionedAdmissible, testPriorAdmissible,
        testObserverCompatible, testVacuumEnergyValue,
        testMaximumPerturbationStrengthValue, nonlinearCollapseCoefficient]
    have equality :=
      identified.2 .lowerVacuumEnergy .higherVacuumEnergy
        lowerConditioned higherConditioned
    norm_num [testParameterValue, testVacuumEnergyValue] at equality

structure EmptySelectionWorld where
  vacuumEnergyValue : ℝ
  maximumPerturbationStrengthValue : ℝ

def emptyWorld : EmptySelectionWorld where
  vacuumEnergyValue := 1
  maximumPerturbationStrengthValue := 0

def emptyPriorAdmissible (world : EmptySelectionWorld) : Prop :=
  0 ≤ world.vacuumEnergyValue ∧
    0 < world.maximumPerturbationStrengthValue

def emptyObserverCompatible (world : EmptySelectionWorld) : Prop :=
  world.vacuumEnergyValue <
    nonlinearCollapseCoefficient *
      world.maximumPerturbationStrengthValue

def emptyConditionedAdmissible (world : EmptySelectionWorld) : Prop :=
  world = emptyWorld ∧
    emptyPriorAdmissible world ∧ emptyObserverCompatible world

def emptyParameterValue (world : EmptySelectionWorld) : ℝ :=
  world.vacuumEnergyValue

def EmptyCorrectlyConditioned : Prop :=
  ∀ world,
    emptyConditionedAdmissible world ↔
      world = emptyWorld ∧
        emptyPriorAdmissible world ∧ emptyObserverCompatible world

def EmptyConditionedParameterAgreement : Prop :=
  ∀ first second,
    emptyConditionedAdmissible first →
      emptyConditionedAdmissible second →
        emptyParameterValue first = emptyParameterValue second

def EmptySelectionIdentifiesParameter : Prop :=
  (∃ world, emptyConditionedAdmissible world) ∧
    EmptyConditionedParameterAgreement

theorem empty_conditioning_agreement_does_not_identify_parameter :
    EmptyCorrectlyConditioned ∧
      EmptyConditionedParameterAgreement ∧
        ¬EmptySelectionIdentifiesParameter := by
  refine ⟨?_, ?_, ?_⟩
  · intro world
    rfl
  · intro first second firstConditioned
    rcases firstConditioned with ⟨rfl, firstPrior, _firstCompatible⟩
    norm_num [emptyPriorAdmissible, emptyWorld] at firstPrior
  · intro identified
    obtain ⟨world, conditioned⟩ := identified.1
    rcases conditioned with ⟨rfl, prior, _compatible⟩
    norm_num [emptyPriorAdmissible, emptyWorld] at prior

structure ReducedSelectionExpectationModel where
  selectedVacuumEnergyValue : ℝ
  anthropicCapValue : ℝ
  nearBoundOrdersValue : ℝ

def SatisfiesAnthropicSelectionBoundAt
    (model : ReducedSelectionExpectationModel) : Prop :=
  0 ≤ model.selectedVacuumEnergyValue ∧
    model.selectedVacuumEnergyValue ≤ model.anthropicCapValue

def IsNearAnthropicBoundAt
    (model : ReducedSelectionExpectationModel) : Prop :=
  0 < model.anthropicCapValue ∧
    0 < model.nearBoundOrdersValue ∧
      model.anthropicCapValue ≤
        model.nearBoundOrdersValue *
          model.selectedVacuumEnergyValue

def allowedVacuumEnergyFarBelowCap :
    ReducedSelectionExpectationModel where
  selectedVacuumEnergyValue := 1
  anthropicCapValue := 1000
  nearBoundOrdersValue := 100

theorem satisfying_a_permissive_bound_does_not_explain_the_selected_value :
    SatisfiesAnthropicSelectionBoundAt
        allowedVacuumEnergyFarBelowCap ∧
      ¬IsNearAnthropicBoundAt allowedVacuumEnergyFarBelowCap := by
  norm_num [SatisfiesAnthropicSelectionBoundAt,
    IsNearAnthropicBoundAt, allowedVacuumEnergyFarBelowCap]

theorem a_positive_upper_bound_does_not_fix_an_intrinsic_distribution :
    ∃ (bound : ℝ) (first second : ℝ → Prop),
      0 < bound ∧
        first 0 ∧ second 0 ∧
          first ≠ second := by
  refine ⟨1, fun value => value = 0, fun value => value ≤ 0,
    by norm_num, rfl, by norm_num, ?_⟩
  intro equality
  have := congrFun equality (-1)
  norm_num at this

structure ReducedIntrinsicVacuumDistributionModel where
  anthropicCapValue : ℝ
  calculatedCapValue : ℝ
  planckVacuumScaleValue : ℝ
  densityAtZeroValue : ℝ
  densityAtCapValue : ℝ
  allowedDensityVariationValue : ℝ

def HasCalculatedAnthropicCapAt
    (model : ReducedIntrinsicVacuumDistributionModel) : Prop :=
  0 < model.anthropicCapValue ∧
    model.calculatedCapValue = model.anthropicCapValue

def HasNaturalPlanckVacuumScaleAt
    (model : ReducedIntrinsicVacuumDistributionModel) : Prop :=
  model.anthropicCapValue < model.planckVacuumScaleValue

def IsSmoothFeaturelessBelowCapAt
    (model : ReducedIntrinsicVacuumDistributionModel) : Prop :=
  |model.densityAtCapValue - model.densityAtZeroValue| ≤
    model.allowedDensityVariationValue

def structuredIntrinsicDistributionBelowCap :
    ReducedIntrinsicVacuumDistributionModel where
  anthropicCapValue := 1
  calculatedCapValue := 1
  planckVacuumScaleValue := 1000
  densityAtZeroValue := 0
  densityAtCapValue := 1
  allowedDensityVariationValue := 0

/--
A calculated positive cap and a natural Planck scale do not turn a structured
intrinsic vacuum distribution into a featureless one below that cap.
-/
theorem
    an_anthropic_cap_and_planck_scale_do_not_supply_featureless_intrinsic_distribution :
    HasCalculatedAnthropicCapAt
        structuredIntrinsicDistributionBelowCap ∧
      HasNaturalPlanckVacuumScaleAt
          structuredIntrinsicDistributionBelowCap ∧
        ¬IsSmoothFeaturelessBelowCapAt
          structuredIntrinsicDistributionBelowCap := by
  norm_num [HasCalculatedAnthropicCapAt,
    HasNaturalPlanckVacuumScaleAt, IsSmoothFeaturelessBelowCapAt,
    structuredIntrinsicDistributionBelowCap]

noncomputable def countermodelMaximumPerturbationStrength : ℝ := 1

noncomputable def countermodelAnthropicCap : ℝ := 0

theorem maximum_perturbation_distribution_does_not_supply_anthropic_cap_without_nonlinear_threshold :
    0 < countermodelMaximumPerturbationStrength ∧
      ¬countermodelAnthropicCap =
        nonlinearCollapseCoefficient *
          countermodelMaximumPerturbationStrength := by
  constructor
  · norm_num [countermodelMaximumPerturbationStrength]
  · norm_num [countermodelAnthropicCap,
      countermodelMaximumPerturbationStrength,
      nonlinearCollapseCoefficient]

noncomputable def weinbergDistributionWithoutNonlinearCollapseBoundary :
    PhysicsLogic.Framework.CosmologicalCollapseDistributionBoundaryReadout
      Unit Unit where
  background := ()
  perturbation := ()
  perturbationStrength := countermodelMaximumPerturbationStrength
  collapseThreshold := 1
  distributionSupportCount := 1
  selectedPerturbationDensity := 1
  totalProbability := 1
  maximumPerturbationStrength :=
    countermodelMaximumPerturbationStrength
  distributionResidual := 0
  rawCollapsedTailFraction := 0
  abundanceResidual := 1

theorem weinberg_realizes_shared_collapse_distribution_boundary :
    weinbergDistributionWithoutNonlinearCollapseBoundary.HasPerturbationDistributionAt ∧
      ¬weinbergDistributionWithoutNonlinearCollapseBoundary.HasSatisfiedCollapseCriterionAt ∧
        ¬weinbergDistributionWithoutNonlinearCollapseBoundary.HasThresholdedAbundanceAt := by
  norm_num [PhysicsLogic.Framework.CosmologicalCollapseDistributionBoundaryReadout.HasWellFormedCriterionValuesAt,
    PhysicsLogic.Framework.CosmologicalCollapseDistributionBoundaryReadout.HasSatisfiedCollapseCriterionAt,
    PhysicsLogic.Framework.CosmologicalCollapseDistributionBoundaryReadout.HasPerturbationDistributionAt,
    PhysicsLogic.Framework.CosmologicalCollapseDistributionBoundaryReadout.HasThresholdedAbundanceAt,
    weinbergDistributionWithoutNonlinearCollapseBoundary,
    countermodelMaximumPerturbationStrength]

/-- A named nonlinear-collapse output can be true while the selected values
do not satisfy even the physical domain of equations (1)-(7). -/
def zeroNonlinearSphericalFormulaReadout :
    NonlinearSphericalFormulaReadout where
  gravitationalConstantValue := 0
  cosmologicalConstantValue := 0
  vacuumEnergyDensityValue := 0
  curvatureIncrementValue := 0
  scaleFactorValueAt := fun _ => 0
  scaleFactorDerivativeValueAt := fun _ => 0
  backgroundMatterDensityValueAt := fun _ => 0
  overdensityValueAt := fun _ => 0
  massConservationConstantValue := 0
  perturbationStrengthValue := 0
  minimumTimeValue := 0

def wrongNamedNonlinearSphericalFormulaReadout :
    NonlinearSphericalFormulaReadout where
  gravitationalConstantValue := 1
  cosmologicalConstantValue := 0
  vacuumEnergyDensityValue := 1
  curvatureIncrementValue := 0
  scaleFactorValueAt := fun _ => 1
  scaleFactorDerivativeValueAt := fun _ => 0
  backgroundMatterDensityValueAt := fun _ => 1
  overdensityValueAt := fun _ => 0
  massConservationConstantValue := 1
  perturbationStrengthValue := 1
  minimumTimeValue := 1

def HasNamedNonlinearCollapseOutputAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt

theorem named_nonlinear_collapse_output_does_not_supply_equations_one_through_seven :
    HasNamedNonlinearCollapseOutputAt
        wrongNamedNonlinearSphericalFormulaReadout ∧
      ¬(wrongNamedNonlinearSphericalFormulaReadout
        |>.OriginalEquationsOneThroughSevenFormulaPackageAt) := by
  norm_num [HasNamedNonlinearCollapseOutputAt,
    wrongNamedNonlinearSphericalFormulaReadout,
    NonlinearSphericalFormulaReadout.OriginalEquationsOneThroughSevenFormulaPackageAt,
    NonlinearSphericalFormulaReadout.PhysicalFormulaDomainAt,
    NonlinearSphericalFormulaReadout.EquationSevenCondensationBoundAt,
    nonlinearCollapseCoefficient]

def HasSphericalCollapseSetupAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt

def HasNonlinearCollapseConclusionAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  readout.EquationSevenCondensationBoundAt

def NonlinearCollapseCalculationAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  HasSphericalCollapseSetupAt readout ->
    HasNonlinearCollapseConclusionAt readout

def HasEstablishedNonlinearSphericalCollapseAt
    (readout : NonlinearSphericalFormulaReadout) : Prop :=
  HasSphericalCollapseSetupAt readout ∧
    HasNonlinearCollapseConclusionAt readout

/--
An implication-shaped nonlinear calculation is true when its setup is false,
but it does not establish the setup together with the calculated conclusion.
-/
theorem vacuous_nonlinear_calculation_does_not_establish_spherical_collapse :
    NonlinearCollapseCalculationAt
        zeroNonlinearSphericalFormulaReadout ∧
      ¬HasEstablishedNonlinearSphericalCollapseAt
        zeroNonlinearSphericalFormulaReadout := by
  simp [NonlinearCollapseCalculationAt, HasSphericalCollapseSetupAt,
    HasNonlinearCollapseConclusionAt,
    HasEstablishedNonlinearSphericalCollapseAt,
    zeroNonlinearSphericalFormulaReadout,
    NonlinearSphericalFormulaReadout.PhysicalFormulaDomainAt,
    NonlinearSphericalFormulaReadout.EquationSevenCondensationBoundAt]

end Countermodels

end AnthropicBoundFramework

end PhysicsLogic.Papers.Weinberg1987
