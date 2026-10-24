import PhysicsLogic.Framework.BrokenSymmetrySpectrum
import PhysicsLogic.Philosophy.Symmetry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Formal Logic of Goldstone, Salam, and Weinberg 1962

This module parses the logical structure of the original paper
*Broken Symmetries*. It separates the perturbative scalar-field argument,
the current-spectral proof, the charge-and-Lorentz argument, and the paper's
qualified discussion of composite order parameters.

The proper-graph identities, Lehmann spectral representation, distributional
current calculation, and bound-state analysis remain explicit
proposition-valued hypotheses. Their exact logical outputs are consumed by
checked Lean theorems.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GoldstoneSalamWeinberg1962

open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Framework
open scoped BigOperators

universe u

structure BrokenSymmetryTypes where
  Symmetry : Type u
  State : Type u
  Phase : Type u
  Field : Type u
  Current : Type u
  Particle : Type u
  Spectrum : Type u
  SpacetimePoint : Type u
  Momentum : Type u

/--
Paper-local physical objects and predicates. No field contains a proof of a
desired conclusion.
-/
structure BrokenSymmetryFramework (T : BrokenSymmetryTypes) where
  selectedSymmetry : T.Symmetry
  selectedDiscreteSymmetry : T.Symmetry
  selectedVacuum : T.State
  transformedVacuum : T.State
  selectedPhase : T.Phase
  selectedOrderParameterField : T.Field
  selectedGoldstoneField : T.Field
  selectedCurrentProbeField : T.Field
  selectedCompositeOrderParameter : T.Field
  selectedFermionCompositeField : T.Field
  selectedBosonPairField : T.Field
  selectedCurrent : T.Current
  physicalSpectrum : T.Spectrum

  fieldComponents : Finset T.Field
  vacuumExpectationComponentValueAt : T.Field → Real
  effectiveVacuumFirstDerivativeValueAt : T.Field → Real
  effectiveVacuumSecondDerivativeValueAt : T.Field → T.Field → Real
  symmetryGeneratorComponentValueAt :
    T.Symmetry → T.Field → T.Field → Real
  inversePropagatorZeroMomentumValueAt : T.Field → T.Field → Real
  goldstoneDirectionCoefficientValueAt : T.Symmetry → T.Field → Real

  currentFieldCommutatorValueAt :
    T.Current → T.Field → T.SpacetimePoint → T.SpacetimePoint → Real
  spectralRepresentationValueAt :
    T.Current → T.Field → T.SpacetimePoint → T.SpacetimePoint → Real
  causalGreenEquationValueAt :
    T.Current → T.Field → T.SpacetimePoint → T.SpacetimePoint → Real → Real
  momentumSpectralLeftValueAt :
    T.Current → T.Field → T.Momentum → Real
  stateSumSpectralRightValueAt :
    T.Current → T.Field → T.Momentum → Real
  masslessCausalDerivativeValueAt :
    T.Current → T.Field → T.SpacetimePoint → T.SpacetimePoint → Real
  spectralWeightValueAt : T.Current → T.Field → Real → Real
  masslessDeltaWeightValueAt : Real → Real
  spectralCoefficientValueAt : T.Current → T.Field → Real
  equalTimeMasslessCommutatorIntegralValueAt :
    T.Current → T.Field → Real
  chargeFieldCommutatorValueAt : T.Current → T.Field → Real

  continuousTransformation : T.Symmetry → Prop
  lagrangianInvariantUnder : T.Symmetry → Prop
  stateInPhase : T.State → T.Phase → Prop
  symmetryActs : T.Symmetry → T.State → T.State → Prop

  spinlessParticle : T.Particle → Prop
  zeroMassParticle : T.Particle → Prop
  particleInSpectrum : T.Particle → T.Spectrum → Prop

  scalarField : T.Field → Prop
  fieldTransformsNontriviallyUnder : T.Field → T.Symmetry → Prop
  fieldVacuumExpectationNonzero : T.Field → T.State → Prop
  shiftedFieldHasZeroVacuumExpectation : T.Field → T.State → Prop
  tadpolesRemoved : T.Field → Prop
  effectiveVacuumFunctionalStationary : T.Field → Prop
  inversePropagatorSingularAtZeroMomentum : T.Field → Prop
  goldstoneDirectionGeneratedBy :
    T.Symmetry → T.Field → T.Field → Prop
  fieldCreatesParticle : T.Field → T.Particle → Prop

  currentAssociatedWith : T.Current → T.Symmetry → Prop
  currentConserved : T.Current → Prop
  chargeGeneratesFieldTransformation :
    T.Current → T.Symmetry → T.Field → Prop
  localCurrentFieldCommutatorNonzero :
    T.Current → T.Field → T.State → Prop
  lorentzCovariantSpectrum : T.Spectrum → Prop
  positiveSpectralRepresentation : T.Current → T.Field → Prop
  currentFieldSpectralState : T.Current → T.Field → T.Particle → Prop
  formalChargeIntegralUsed : T.Current → Prop
  positiveDefiniteStateSpace : T.Spectrum → Prop
  chargeAnnihilatesVacuum : T.Current → T.State → Prop
  currentProductsMathematicallyControlled : T.Current → Prop
  chargeIntegralConvergenceEstablished : T.Current → Prop
  lowMomentumMasslessStatesRepresentVacuumFamily : T.Phase → Prop

  compositeOrderParameter : T.Field → Prop
  fermionPseudoscalarComposite : T.Field → Prop
  perpendicularToVacuumExpectation : T.Field → T.Field → Prop
  twoBosonCompositeOperator : T.Field → Prop
  approximateBoundStatePoleAtZeroMass : T.Field → Prop
  exactCompositePoleEstablished : T.Field → Prop
  vacuumExpectationChoiceContributesToSymmetryLoss :
    T.Field → T.Symmetry → Prop
  perpendicularFieldZeroMassPoleExpected : T.Field → Prop
  fermionMassChoiceContributesToSymmetryLoss : T.Symmetry → Prop
  fermionCompositeZeroMassPoleExpected : T.Field → Prop
  noninvariantBosonMassChoiceContributesToSymmetryLoss :
    T.Symmetry → Prop
  twoBosonZeroMassPoleExpected : T.Field → Prop
  generalCurrentArgumentAccepted : T.Symmetry → Prop
  compositeScalarFunctionOfElementaryFields : T.Field → Prop
  boundFieldRewritingAvailable : T.Field → Prop
  perturbativeProofExtendedToCompositeScalar : T.Field → Prop

  masslessParticlesRetainedAsPhysical : T.Spectrum → Prop
  particleInterpretationRevisedToExcludeMasslessFinalStates :
    T.Spectrum → Prop
  combinedGaugeSpacetimeEscapeAvailableFor : T.Symmetry → Prop
  revisedParticleInterpretationAttemptSucceeded : T.Spectrum → Prop
  masslessBosonsCarryQuantumNumbers : T.Spectrum → Prop
  eotvosArgumentMayFailForQuantumNumberCarriers : T.Spectrum → Prop
  strongMasslessBosonCouplingExpected : T.Spectrum → Prop
  exoticDecayModesExpected : T.Spectrum → Prop
  discreteVacuumBreakingAvoidsMasslessRequirement : T.Symmetry → Prop

namespace BrokenSymmetryFramework

variable {T : BrokenSymmetryTypes}

def toBreakingContext
    (framework : BrokenSymmetryFramework T) :
    BreakingContext T.Symmetry T.State T.Phase T.Particle where
  continuousSymmetry := framework.continuousTransformation
  exactLawSymmetry := framework.lagrangianInvariantUnder
  stateInPhase := framework.stateInPhase
  symmetryActs := framework.symmetryActs
  gaplessMode := fun symmetry _phase particle =>
    framework.continuousTransformation symmetry ∧
      framework.spinlessParticle particle ∧
        framework.zeroMassParticle particle

def toBrokenSymmetrySpectrumContext
    (framework : BrokenSymmetryFramework T) :
    BrokenSymmetrySpectrumContext
      T.Symmetry T.State T.Phase T.Particle T.Spectrum where
  selectedSymmetry := framework.selectedSymmetry
  selectedPhase := framework.selectedPhase
  selectedSpectrum := framework.physicalSpectrum
  breakingContext := framework.toBreakingContext
  modeInSpectrum := framework.particleInSpectrum

def brokenSymmetrySpectrumModel
    (framework : BrokenSymmetryFramework T) :
    BrokenSymmetrySpectrumCalculationModel
      T.Symmetry T.State T.Phase T.Particle T.Spectrum :=
  framework.toBrokenSymmetrySpectrumContext.selectedModel

theorem broken_symmetry_spectrum_model_retains_paper_selected_data
    (framework : BrokenSymmetryFramework T) :
    framework.toBrokenSymmetrySpectrumContext
      |>.SelectedBrokenSymmetrySpectrumDataAt
        framework.brokenSymmetrySpectrumModel :=
  rfl

def toBrokenSymmetrySpectrumInterpretation
    (framework : BrokenSymmetryFramework T) :
    BrokenSymmetrySpectrumInterpretation
      T.Current T.Spectrum T.Symmetry T.State T.Phase T.Particle
        T.Spectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun current calculation =>
    current = framework.selectedCurrent ∧
      calculation = framework.brokenSymmetrySpectrumModel
  brokenSymmetrySpectrumModelRepresentsWorld := fun calculation spectrum =>
    spectrum = framework.physicalSpectrum ∧
      calculation = framework.brokenSymmetrySpectrumModel
  theoryClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim

def SelectedBrokenVacuumSetup
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.continuousTransformation framework.selectedSymmetry ∧
    framework.lagrangianInvariantUnder framework.selectedSymmetry ∧
      framework.stateInPhase
          framework.selectedVacuum framework.selectedPhase ∧
        framework.stateInPhase
            framework.transformedVacuum framework.selectedPhase ∧
          framework.symmetryActs framework.selectedSymmetry
              framework.selectedVacuum framework.transformedVacuum ∧
            framework.transformedVacuum ≠ framework.selectedVacuum

theorem selected_broken_vacuum_realizes_foundation_breaking
    (framework : BrokenSymmetryFramework T)
    (setup : framework.SelectedBrokenVacuumSetup) :
    framework.brokenSymmetrySpectrumModel.SpontaneouslyBrokenInAt := by
  exact
    ⟨setup.1, setup.2.1, framework.selectedVacuum,
      framework.transformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1, setup.2.2.2.2.2⟩

theorem selected_broken_vacuum_realizes_continuous_exact_symmetry_with_moved_state
    (framework : BrokenSymmetryFramework T)
    (setup : framework.SelectedBrokenVacuumSetup) :
    framework.toBreakingContext.continuousSymmetry
        framework.selectedSymmetry ∧
      ∃ state,
        framework.toBreakingContext.toUnclassifiedSymmetryContext
          |>.LawSymmetricMovedStateAt
            () framework.selectedSymmetry state framework.selectedPhase := by
  apply
    (phase_breaking_iff_continuous_exact_symmetry_with_moved_phase_state
      framework.toBreakingContext framework.selectedSymmetry
        framework.selectedPhase).mp
  exact
    ⟨setup.1, setup.2.1, framework.selectedVacuum,
      framework.transformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1, setup.2.2.2.2.2⟩

theorem the_selected_vacuum_realizes_law_specific_state_selection
    (framework : BrokenSymmetryFramework T)
    (setup : framework.SelectedBrokenVacuumSetup) :
    framework.toBreakingContext.toUnclassifiedSymmetryContext
      |>.LawSymmetricSelectedMovedStateAt () framework.selectedSymmetry
        framework.selectedVacuum framework.selectedPhase := by
  rcases setup with ⟨_continuous, invariant, selected, transformed, acts, distinct⟩
  exact ⟨invariant, ⟨selected, selected⟩,
    framework.transformedVacuum, ⟨transformed, transformed⟩, acts, distinct⟩

def PerturbativeScalarLocalSetup
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.scalarField framework.selectedOrderParameterField ∧
    framework.scalarField framework.selectedGoldstoneField ∧
    framework.fieldTransformsNontriviallyUnder
      framework.selectedOrderParameterField framework.selectedSymmetry ∧
      framework.fieldVacuumExpectationNonzero
        framework.selectedOrderParameterField framework.selectedVacuum ∧
        framework.shiftedFieldHasZeroVacuumExpectation
          framework.selectedGoldstoneField framework.selectedVacuum ∧
          framework.tadpolesRemoved framework.selectedGoldstoneField ∧
            framework.effectiveVacuumFunctionalStationary
              framework.selectedOrderParameterField ∧
              framework.goldstoneDirectionGeneratedBy
                framework.selectedSymmetry
                  framework.selectedOrderParameterField
                    framework.selectedGoldstoneField

/--
The perturbative route inherits the broken vacuum from its predecessor route;
only the scalar-field and stationary-functional data are local to this route.
-/
def PerturbativeScalarSetup
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.SelectedBrokenVacuumSetup ∧
    framework.PerturbativeScalarLocalSetup

/-- Selected component form of `T^alpha eta` in equations (16)-(19). -/
def brokenDirectionComponentValueAt
    (framework : BrokenSymmetryFramework T)
    (symmetry : T.Symmetry)
    (target : T.Field) : Real :=
  Finset.sum framework.fieldComponents (fun source =>
    framework.symmetryGeneratorComponentValueAt symmetry target source *
      framework.vacuumExpectationComponentValueAt source)

/-- Equation (16)'s contracted first derivative. -/
def firstDerivativeAlongBrokenDirectionValueAt
    (framework : BrokenSymmetryFramework T)
    (symmetry : T.Symmetry) : Real :=
  Finset.sum framework.fieldComponents (fun component =>
    framework.effectiveVacuumFirstDerivativeValueAt component *
      framework.brokenDirectionComponentValueAt symmetry component)

/-- Equation (17)'s Hessian term applied to the broken direction. -/
def hessianAppliedToBrokenDirectionValueAt
    (framework : BrokenSymmetryFramework T)
    (symmetry : T.Symmetry)
    (target : T.Field) : Real :=
  Finset.sum framework.fieldComponents (fun source =>
    framework.effectiveVacuumSecondDerivativeValueAt target source *
      framework.brokenDirectionComponentValueAt symmetry source)

/-- Equation (18)'s zero-momentum inverse propagator on the broken direction. -/
def inversePropagatorAppliedToBrokenDirectionValueAt
    (framework : BrokenSymmetryFramework T)
    (symmetry : T.Symmetry)
    (target : T.Field) : Real :=
  Finset.sum framework.fieldComponents (fun source =>
    framework.inversePropagatorZeroMomentumValueAt target source *
      framework.brokenDirectionComponentValueAt symmetry source)

/--
Original pp. 966-967 perturbative spine. The finite component sums are the
paper's contractions in equations (16)-(19): stationarity along `T eta`,
the differentiated invariance identity, the inverse-propagator null vector,
and the Goldstone-field direction. Proper-graph differentiation and the
zero-momentum interpretation remain explicit imported calculations.
-/
def OriginalPerturbativeSingularInverseFormulaPackageAt
    (framework : BrokenSymmetryFramework T) : Prop :=
  let symmetry := framework.selectedSymmetry
  framework.firstDerivativeAlongBrokenDirectionValueAt symmetry = 0 ∧
    (∀ target,
      framework.hessianAppliedToBrokenDirectionValueAt symmetry target +
          Finset.sum framework.fieldComponents (fun source =>
            framework.effectiveVacuumFirstDerivativeValueAt source *
              framework.symmetryGeneratorComponentValueAt
                symmetry target source) = 0) ∧
      (∀ target source,
        framework.inversePropagatorZeroMomentumValueAt target source =
          -framework.effectiveVacuumSecondDerivativeValueAt target source) ∧
        (∀ target,
          framework.inversePropagatorAppliedToBrokenDirectionValueAt
              symmetry target = 0) ∧
          (∃ component,
            framework.brokenDirectionComponentValueAt symmetry component ≠ 0) ∧
            ∀ component,
              framework.goldstoneDirectionCoefficientValueAt
                  symmetry component =
                framework.brokenDirectionComponentValueAt symmetry component

def PerturbativeProperGraphCalculation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.PerturbativeScalarSetup →
    framework.inversePropagatorSingularAtZeroMomentum
      framework.selectedGoldstoneField ∧
    framework.OriginalPerturbativeSingularInverseFormulaPackageAt

def PerturbativeMasslessParticleResult
    (framework : BrokenSymmetryFramework T) : Prop :=
  ∃ particle,
    framework.spinlessParticle particle ∧
      framework.zeroMassParticle particle ∧
        framework.particleInSpectrum particle framework.physicalSpectrum ∧
          framework.fieldCreatesParticle
            framework.selectedGoldstoneField particle

def PerturbativePoleInterpretation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.inversePropagatorSingularAtZeroMomentum
      framework.selectedGoldstoneField →
    framework.PerturbativeMasslessParticleResult

theorem perturbative_graph_and_pole_interpretation_yield_massless_particle
    (framework : BrokenSymmetryFramework T)
    (setup : framework.PerturbativeScalarSetup)
    (calculation : framework.PerturbativeProperGraphCalculation)
    (interpretation : framework.PerturbativePoleInterpretation) :
    framework.inversePropagatorSingularAtZeroMomentum
        framework.selectedGoldstoneField ∧
      framework.PerturbativeMasslessParticleResult := by
  have singular := (calculation setup).1
  exact ⟨singular, interpretation singular⟩

theorem perturbative_proper_graph_calculation_establishes_singular_inverse
    (framework : BrokenSymmetryFramework T)
    (setup : framework.PerturbativeScalarSetup)
    (calculation : framework.PerturbativeProperGraphCalculation) :
    framework.inversePropagatorSingularAtZeroMomentum
      framework.selectedGoldstoneField :=
  (calculation setup).1

/--
The perturbative proper-graph calculation retains the original contracted
equations (16)-(19), not merely a named singular inverse propagator.
-/
theorem perturbative_graph_calculation_retains_original_formula_package
    (framework : BrokenSymmetryFramework T)
    (setup : framework.PerturbativeScalarSetup)
    (calculation : framework.PerturbativeProperGraphCalculation) :
    framework.OriginalPerturbativeSingularInverseFormulaPackageAt :=
  (calculation setup).2

theorem perturbative_graph_calculation_establishes_singular_inverse_and_formulas
    (framework : BrokenSymmetryFramework T)
    (setup : framework.PerturbativeScalarSetup)
    (calculation : framework.PerturbativeProperGraphCalculation) :
    framework.inversePropagatorSingularAtZeroMomentum
        framework.selectedGoldstoneField ∧
      framework.OriginalPerturbativeSingularInverseFormulaPackageAt :=
  calculation setup

/--
The retained equation-(18) package explicitly exhibits a nonzero broken
direction annihilated by the selected zero-momentum inverse propagator.
-/
theorem original_perturbative_formula_exhibits_nonzero_null_direction
    (framework : BrokenSymmetryFramework T)
    (formulas :
      framework.OriginalPerturbativeSingularInverseFormulaPackageAt) :
    (∃ component,
      framework.brokenDirectionComponentValueAt
          framework.selectedSymmetry component ≠ 0) ∧
      ∀ target,
        framework.inversePropagatorAppliedToBrokenDirectionValueAt
            framework.selectedSymmetry target = 0 := by
  unfold OriginalPerturbativeSingularInverseFormulaPackageAt at formulas
  dsimp at formulas
  exact ⟨formulas.2.2.2.2.1, formulas.2.2.2.1⟩

theorem singular_inverse_and_pole_interpretation_yield_massless_particle
    (framework : BrokenSymmetryFramework T)
    (singular :
      framework.inversePropagatorSingularAtZeroMomentum
        framework.selectedGoldstoneField)
    (interpretation : framework.PerturbativePoleInterpretation) :
    framework.PerturbativeMasslessParticleResult :=
  interpretation singular

def GeneralCurrentAssumptions
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.currentAssociatedWith
      framework.selectedCurrent framework.selectedSymmetry ∧
    framework.currentConserved framework.selectedCurrent ∧
      framework.scalarField framework.selectedCurrentProbeField ∧
      framework.chargeGeneratesFieldTransformation
        framework.selectedCurrent framework.selectedSymmetry
          framework.selectedCurrentProbeField ∧
        framework.localCurrentFieldCommutatorNonzero
          framework.selectedCurrent framework.selectedCurrentProbeField
            framework.selectedVacuum ∧
          framework.lorentzCovariantSpectrum framework.physicalSpectrum ∧
            framework.positiveSpectralRepresentation
              framework.selectedCurrent framework.selectedCurrentProbeField

/--
Original p. 968 conserved-current spectral spine. Equation (40)'s
Lehmann-Kallen representation, equation (41)'s causal Green-function
equation, equation (42)'s momentum-state sum, and equation (45)'s massless
causal derivative are retained as imported value readouts; equations (43),
(44), and (46) keep the spectral support at zero mass and the full nonzero
equal-time-integral/charge/broken-direction coefficient chain explicit.
-/
def OriginalCurrentSpectralFormulaPackageAt
    (framework : BrokenSymmetryFramework T) : Prop :=
  let current := framework.selectedCurrent
  let field := framework.selectedCurrentProbeField
  let coefficient := framework.spectralCoefficientValueAt current field
  (∀ x y,
    framework.currentFieldCommutatorValueAt current field x y =
      framework.spectralRepresentationValueAt current field x y) ∧
    (∀ x y massSquared,
      framework.causalGreenEquationValueAt
          current field x y massSquared = 0) ∧
      (∀ momentum,
        framework.momentumSpectralLeftValueAt current field momentum =
          framework.stateSumSpectralRightValueAt current field momentum) ∧
        (∀ massSquared,
          massSquared *
              framework.spectralWeightValueAt current field massSquared = 0) ∧
          (∀ massSquared,
            framework.spectralWeightValueAt current field massSquared =
              coefficient * framework.masslessDeltaWeightValueAt massSquared) ∧
            (∀ x y,
              framework.currentFieldCommutatorValueAt current field x y =
                coefficient *
                  framework.masslessCausalDerivativeValueAt
                    current field x y) ∧
              coefficient =
                  framework.equalTimeMasslessCommutatorIntegralValueAt
                    current field ∧
                framework.equalTimeMasslessCommutatorIntegralValueAt
                    current field =
                  framework.chargeFieldCommutatorValueAt current field ∧
                  framework.chargeFieldCommutatorValueAt current field =
                    framework.brokenDirectionComponentValueAt
                      framework.selectedSymmetry field ∧
                    coefficient ≠ 0

def GeneralCurrentSpectralResult
    (framework : BrokenSymmetryFramework T) : Prop :=
  ∃ particle,
    framework.spinlessParticle particle ∧
      framework.zeroMassParticle particle ∧
        framework.particleInSpectrum particle framework.physicalSpectrum ∧
          framework.currentFieldSpectralState framework.selectedCurrent
            framework.selectedCurrentProbeField particle

def GeneralCurrentSpectralCalculation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.GeneralCurrentAssumptions →
    framework.GeneralCurrentSpectralResult ∧
      framework.OriginalCurrentSpectralFormulaPackageAt

/-- The paper-local current-spectral calculation selected for explanation. -/
def generalCurrentGoldstoneDerivationObtains
    (framework : BrokenSymmetryFramework T) : Unit → Prop :=
  fun _ => framework.GeneralCurrentSpectralCalculation

theorem general_current_calculation_establishes_specific_spectral_state
    (framework : BrokenSymmetryFramework T)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.GeneralCurrentSpectralResult :=
  (calculation assumptions).1

/--
The general proof retains the paper's original equations (40)-(46), rather
than only a named spectral-state conclusion.
-/
theorem general_current_calculation_retains_original_spectral_formulas
    (framework : BrokenSymmetryFramework T)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.OriginalCurrentSpectralFormulaPackageAt :=
  (calculation assumptions).2

/--
The retained equations (43) and (46) expose the zero-mass support equation
and the complete nonzero coefficient chain used to force the massless term.
-/
theorem original_current_spectral_formula_retains_zero_mass_support_and_nonzero_coefficient
    (framework : BrokenSymmetryFramework T)
    (formulas : framework.OriginalCurrentSpectralFormulaPackageAt) :
    (∀ massSquared,
      massSquared *
          framework.spectralWeightValueAt framework.selectedCurrent
            framework.selectedCurrentProbeField massSquared = 0) ∧
      framework.spectralCoefficientValueAt framework.selectedCurrent
          framework.selectedCurrentProbeField =
        framework.equalTimeMasslessCommutatorIntegralValueAt
          framework.selectedCurrent framework.selectedCurrentProbeField ∧
        framework.equalTimeMasslessCommutatorIntegralValueAt
            framework.selectedCurrent framework.selectedCurrentProbeField =
          framework.chargeFieldCommutatorValueAt
            framework.selectedCurrent framework.selectedCurrentProbeField ∧
          framework.chargeFieldCommutatorValueAt
              framework.selectedCurrent framework.selectedCurrentProbeField =
            framework.brokenDirectionComponentValueAt
              framework.selectedSymmetry framework.selectedCurrentProbeField ∧
            framework.spectralCoefficientValueAt framework.selectedCurrent
              framework.selectedCurrentProbeField ≠ 0 := by
  unfold OriginalCurrentSpectralFormulaPackageAt at formulas
  dsimp at formulas
  exact ⟨formulas.2.2.2.1, formulas.2.2.2.2.2.2⟩

theorem general_current_calculation_realizes_shared_spectral_bridge
    (framework : BrokenSymmetryFramework T)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.brokenSymmetrySpectrumModel.GoldstoneSpectrumBridgeAt := by
  intro broken
  rcases framework.general_current_calculation_establishes_specific_spectral_state
      assumptions calculation with
    ⟨particle, spinless, zeroMass, inSpectrum, _spectralState⟩
  exact ⟨particle, ⟨broken.1, spinless, zeroMass⟩, inSpectrum⟩

theorem general_current_calculation_realizes_bridge_and_retains_original_formulas
    (framework : BrokenSymmetryFramework T)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.brokenSymmetrySpectrumModel.GoldstoneSpectrumBridgeAt ∧
      framework.OriginalCurrentSpectralFormulaPackageAt :=
  ⟨framework.general_current_calculation_realizes_shared_spectral_bridge
      assumptions calculation,
    framework.general_current_calculation_retains_original_spectral_formulas
      assumptions calculation⟩

theorem selected_broken_vacuum_and_spectral_bridge_establish_gapless_particle
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (bridge :
      framework.brokenSymmetrySpectrumModel.GoldstoneSpectrumBridgeAt) :
    framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt :=
  bridge
    (framework.selected_broken_vacuum_realizes_foundation_breaking
      brokenSetup)

theorem general_current_inputs_make_shared_goldstone_route_applicable
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.GoldstoneSpectrumRouteApplicableAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.broken_phase_and_spectral_bridge_make_route_applicable
      framework.broken_symmetry_spectrum_model_retains_paper_selected_data
      (framework.selected_broken_vacuum_realizes_foundation_breaking
        brokenSetup)
      (framework.general_current_calculation_realizes_shared_spectral_bridge
        assumptions calculation)

/--
Journal pp. 968-969: the noninvariant vacuum and conserved-current spectral
argument structurally explain the zero-mass state in the selected physical
spectrum. The proper-graph proof, charge construction, convergence caveats,
and proposed evasions remain paper-local.
-/
theorem
    general_current_inputs_realize_structural_goldstone_spectrum_explanation
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
      (framework.general_current_inputs_make_shared_goldstone_route_applicable
        brokenSetup assumptions calculation)

/--
The same journal route with its conserved-current spectral derivation retained
as source provenance.
-/
theorem
    general_current_inputs_realize_source_structural_goldstone_spectrum_explanation
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel ()
        framework.generalCurrentGoldstoneDerivationObtains :=
  framework.toBrokenSymmetrySpectrumContext
    |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
      () framework.generalCurrentGoldstoneDerivationObtains calculation
      (framework.general_current_inputs_make_shared_goldstone_route_applicable
        brokenSetup assumptions calculation)

theorem general_proof_establishes_gapless_particle_in_physical_spectrum
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.toBrokenSymmetrySpectrumContext.EstablishedGoldstoneSpectrumAt
      framework.brokenSymmetrySpectrumModel := by
  rcases framework.selected_broken_vacuum_realizes_foundation_breaking
      brokenSetup with
    ⟨continuous, exact, state, transformed, stateInPhase,
      transformedInPhase, acts, distinct⟩
  rcases framework.general_current_calculation_establishes_specific_spectral_state
      assumptions calculation with
    ⟨particle, spinless, zeroMass, inSpectrum, _spectralState⟩
  exact
    ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
      ⟨continuous, exact, state, transformed, particle, stateInPhase,
        transformedInPhase, acts, distinct,
        ⟨continuous, spinless, zeroMass⟩, inSpectrum⟩⟩

/-- Journal p. 968: the broken vacuum and zero-mass spectral state are
exhibited together rather than retained only as an implication. -/
theorem general_proof_exhibits_nonvacuous_broken_phase_and_gapless_particle
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.brokenSymmetrySpectrumModel
      |>.NonvacuousBrokenSymmetrySpectrumAt :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
      (framework.general_proof_establishes_gapless_particle_in_physical_spectrum
        brokenSetup assumptions calculation)

theorem general_proof_realizes_every_shared_goldstone_spectrum_claim
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    ∀ claim,
      framework.toBrokenSymmetrySpectrumContext
        |>.BrokenSymmetrySpectrumClaimHoldsAt
          framework.brokenSymmetrySpectrumModel
          claim :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_realizes_every_shared_claim
      (framework
        |>.general_proof_establishes_gapless_particle_in_physical_spectrum
          brokenSetup assumptions calculation)

/--
Ground the selected broken-vacuum current-spectrum model without assuming the
current spectral calculation or its Goldstone conclusion.
-/
theorem general_current_model_inputs_establish_theory_model_grounding
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundingAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.selectedCurrent framework.physicalSpectrum
        framework.brokenSymmetrySpectrumModel := by
  apply
    framework.toBrokenSymmetrySpectrumContext
      |>.theory_model_inputs_establish_grounding
        framework.toBrokenSymmetrySpectrumInterpretation
  · exact
      ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
        framework.selected_broken_vacuum_realizes_foundation_breaking
          brokenSetup⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem general_proof_establishes_theory_model_grounded_goldstone_spectrum
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundedGoldstoneSpectrumAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.selectedCurrent framework.physicalSpectrum
        framework.brokenSymmetrySpectrumModel := by
  have established :=
    framework.general_proof_establishes_gapless_particle_in_physical_spectrum
      brokenSetup assumptions calculation
  exact
    framework.toBrokenSymmetrySpectrumContext
      |>.established_spectrum_and_grounding_establish_grounded_spectrum
        framework.toBrokenSymmetrySpectrumInterpretation
        established
        (framework.general_current_model_inputs_establish_theory_model_grounding
          brokenSetup)

theorem grounded_general_current_spectrum_transfers_every_shared_claim
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.GeneralCurrentAssumptions)
    (calculation : framework.GeneralCurrentSpectralCalculation) :
    ∀ claim,
      (framework.toBrokenSymmetrySpectrumContext
        |>.toTheoryModelContext
          framework.toBrokenSymmetrySpectrumInterpretation
        |>.theoryEntails
          (brokenSymmetrySpectrumTheoryAt
            framework.selectedCurrent
            framework.brokenSymmetrySpectrumModel)
          claim ()) ∧
        (framework.toBrokenSymmetrySpectrumContext
          |>.toTheoryModelContext
            framework.toBrokenSymmetrySpectrumInterpretation
          |>.trueIn
            (brokenSymmetrySpectrumWorldAt
              framework.physicalSpectrum
              framework.brokenSymmetrySpectrumModel)
            claim ()) :=
  framework.toBrokenSymmetrySpectrumContext
    |>.grounded_goldstone_spectrum_transfers_all_claims
      (framework.general_proof_establishes_theory_model_grounded_goldstone_spectrum
        brokenSetup assumptions calculation)

def ChargeLorentzAssumptions
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.currentAssociatedWith
      framework.selectedCurrent framework.selectedSymmetry ∧
    framework.currentConserved framework.selectedCurrent ∧
      framework.formalChargeIntegralUsed framework.selectedCurrent ∧
        framework.lorentzCovariantSpectrum framework.physicalSpectrum ∧
          framework.positiveDefiniteStateSpace framework.physicalSpectrum

/--
Inputs behind equation (39): charge generation and the nonzero vacuum
commutator are retained separately rather than inferred from the phrase
"broken symmetry."
-/
def BrokenVacuumChargeAssumptions
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.chargeGeneratesFieldTransformation
      framework.selectedCurrent framework.selectedSymmetry
        framework.selectedCurrentProbeField ∧
    framework.localCurrentFieldCommutatorNonzero
      framework.selectedCurrent framework.selectedCurrentProbeField
        framework.selectedVacuum

/-- Equation (39): the broken vacuum is not annihilated by the integrated charge. -/
def BrokenVacuumChargeCalculation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.SelectedBrokenVacuumSetup →
    framework.BrokenVacuumChargeAssumptions →
      ¬framework.chargeAnnihilatesVacuum
        framework.selectedCurrent framework.selectedVacuum

theorem broken_vacuum_charge_action_establishes_nonannihilating_charge
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (assumptions : framework.BrokenVacuumChargeAssumptions)
    (calculation : framework.BrokenVacuumChargeCalculation) :
    ¬framework.chargeAnnihilatesVacuum
      framework.selectedCurrent framework.selectedVacuum :=
  calculation brokenSetup assumptions

def ChargeLorentzCalculation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.ChargeLorentzAssumptions →
    (¬(framework.brokenSymmetrySpectrumModel
        |>.HasGaplessModeInSpectrumAt)) →
      framework.chargeAnnihilatesVacuum
        framework.selectedCurrent framework.selectedVacuum

theorem charge_argument_excludes_fully_massive_spectrum
    (framework : BrokenSymmetryFramework T)
    (brokenSetup : framework.SelectedBrokenVacuumSetup)
    (brokenChargeAssumptions : framework.BrokenVacuumChargeAssumptions)
    (brokenChargeCalculation : framework.BrokenVacuumChargeCalculation)
    (assumptions : framework.ChargeLorentzAssumptions)
    (calculation : framework.ChargeLorentzCalculation) :
    framework.brokenSymmetrySpectrumModel
      |>.HasGaplessModeInSpectrumAt := by
  have nonannihilating :=
    framework.broken_vacuum_charge_action_establishes_nonannihilating_charge
      brokenSetup brokenChargeAssumptions brokenChargeCalculation
  apply Classical.byContradiction
  intro noGapless
  exact nonannihilating (calculation assumptions noGapless)

theorem nonannihilating_charge_and_lorentz_argument_exclude_fully_massive_spectrum
    (framework : BrokenSymmetryFramework T)
    (nonannihilating :
      ¬framework.chargeAnnihilatesVacuum
        framework.selectedCurrent framework.selectedVacuum)
    (assumptions : framework.ChargeLorentzAssumptions)
    (calculation : framework.ChargeLorentzCalculation) :
    framework.brokenSymmetrySpectrumModel
      |>.HasGaplessModeInSpectrumAt := by
  apply Classical.byContradiction
  intro noGapless
  exact nonannihilating (calculation assumptions noGapless)

/-- Physical Review p. 969: the massless low-momentum sector is interpreted
as giving physical meaning to the family of degenerate vacua. -/
def MasslessVacuumRoleInterpretation
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt →
    framework.lowMomentumMasslessStatesRepresentVacuumFamily
      framework.selectedPhase

theorem massless_spectrum_supports_the_papers_vacuum_family_interpretation
    (framework : BrokenSymmetryFramework T)
    (gapless :
      framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt)
    (interpretation : framework.MasslessVacuumRoleInterpretation) :
    framework.lowMomentumMasslessStatesRepresentVacuumFamily
      framework.selectedPhase :=
  interpretation gapless

/--
Physical Review p. 969: the current proofs remain formal because neither the
products entering the current nor convergence of the spatial charge integral
has been controlled in the quantum field theory argument.
-/
def GeneralProofControlAssessment
    (framework : BrokenSymmetryFramework T) : Prop :=
  ¬framework.currentProductsMathematicallyControlled
      framework.selectedCurrent ∧
    ¬framework.chargeIntegralConvergenceEstablished
      framework.selectedCurrent

theorem general_proofs_retain_operator_and_charge_control_limitations
    (framework : BrokenSymmetryFramework T)
    (assessment : framework.GeneralProofControlAssessment) :
    (¬framework.currentProductsMathematicallyControlled
        framework.selectedCurrent) ∧
      ¬framework.chargeIntegralConvergenceEstablished
        framework.selectedCurrent :=
  assessment

def CompositeNambuAssessment
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.compositeOrderParameter
      framework.selectedCompositeOrderParameter ∧
    framework.fermionPseudoscalarComposite
        framework.selectedFermionCompositeField ∧
      framework.perpendicularToVacuumExpectation
          framework.selectedFermionCompositeField
            framework.selectedCompositeOrderParameter ∧
        framework.approximateBoundStatePoleAtZeroMass
            framework.selectedFermionCompositeField ∧
          ¬framework.exactCompositePoleEstablished
            framework.selectedFermionCompositeField

theorem composite_nambu_route_retains_approximate_status
    (framework : BrokenSymmetryFramework T)
    (assessment : framework.CompositeNambuAssessment) :
    framework.approximateBoundStatePoleAtZeroMass
        framework.selectedFermionCompositeField ∧
      ¬framework.exactCompositePoleEstablished
        framework.selectedFermionCompositeField :=
  ⟨assessment.2.2.2.1, assessment.2.2.2.2⟩

/--
Physical Review pp. 969-970: the paper distinguishes three conditional
sources of symmetry loss and three different zero-mass-pole predictions. They
are conjectures, not one generic pole assertion.
-/
def VacuumExpectationPoleConjecture
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.perpendicularToVacuumExpectation
      framework.selectedGoldstoneField
        framework.selectedOrderParameterField ∧
    (framework.vacuumExpectationChoiceContributesToSymmetryLoss
        framework.selectedOrderParameterField framework.selectedSymmetry →
      framework.perpendicularFieldZeroMassPoleExpected
        framework.selectedGoldstoneField)

def FermionMassPoleConjecture
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.fermionPseudoscalarComposite
      framework.selectedFermionCompositeField ∧
    (framework.fermionMassChoiceContributesToSymmetryLoss
        framework.selectedSymmetry →
      framework.fermionCompositeZeroMassPoleExpected
        framework.selectedFermionCompositeField)

def NoninvariantBosonMassPoleConjecture
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.twoBosonCompositeOperator framework.selectedBosonPairField ∧
    (framework.noninvariantBosonMassChoiceContributesToSymmetryLoss
        framework.selectedSymmetry →
      framework.twoBosonZeroMassPoleExpected framework.selectedBosonPairField)

/--
The authors say that the three conjectures may be treated as proved only if
the nonrigorous general-current argument of section III is accepted.
-/
def SectionThreeConditionalPromotion
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.generalCurrentArgumentAccepted framework.selectedSymmetry →
    framework.VacuumExpectationPoleConjecture ∧
      framework.FermionMassPoleConjecture ∧
        framework.NoninvariantBosonMassPoleConjecture

/--
Note added in proof, p. 970: rewriting the Lagrangian to introduce bound
fields extends the perturbative proof to a scalar function of elementary
fields. This extension is distinct from Nambu's earlier approximate
bound-state calculation.
-/
def CompositePerturbativeExtension
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.compositeScalarFunctionOfElementaryFields
      framework.selectedCompositeOrderParameter ∧
    framework.boundFieldRewritingAvailable
        framework.selectedCompositeOrderParameter ∧
      framework.perturbativeProofExtendedToCompositeScalar
        framework.selectedCompositeOrderParameter

def QualifiedMechanismProspects
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.VacuumExpectationPoleConjecture ∧
    framework.FermionMassPoleConjecture ∧
      framework.NoninvariantBosonMassPoleConjecture ∧
        framework.SectionThreeConditionalPromotion ∧
          framework.CompositePerturbativeExtension

theorem note_added_retains_composite_perturbative_extension
    (framework : BrokenSymmetryFramework T)
    (composite :
      framework.compositeScalarFunctionOfElementaryFields
        framework.selectedCompositeOrderParameter)
    (rewriting :
      framework.boundFieldRewritingAvailable
        framework.selectedCompositeOrderParameter)
    (extension :
      framework.perturbativeProofExtendedToCompositeScalar
        framework.selectedCompositeOrderParameter) :
    framework.CompositePerturbativeExtension :=
  ⟨composite, rewriting, extension⟩

theorem mechanism_conjectures_and_note_added_extension_assemble_qualified_prospects
    (framework : BrokenSymmetryFramework T)
    (vacuumConjecture : framework.VacuumExpectationPoleConjecture)
    (fermionConjecture : framework.FermionMassPoleConjecture)
    (bosonConjecture : framework.NoninvariantBosonMassPoleConjecture)
    (conditionalPromotion : framework.SectionThreeConditionalPromotion)
    (compositeExtension : framework.CompositePerturbativeExtension) :
    framework.QualifiedMechanismProspects :=
  ⟨vacuumConjecture, fermionConjecture, bosonConjecture,
    conditionalPromotion, compositeExtension⟩

def PaperProspects
    (framework : BrokenSymmetryFramework T) : Prop :=
  framework.particleInterpretationRevisedToExcludeMasslessFinalStates
      framework.physicalSpectrum ∨
    framework.masslessParticlesRetainedAsPhysical
        framework.physicalSpectrum ∨
      framework.combinedGaugeSpacetimeEscapeAvailableFor
        framework.selectedSymmetry

/--
The qualifications attached to the three roads on p. 970: attempts at the
Gupta-Bleuler-like revision had failed; quantum numbers weaken the Eotvos
objection; strong couplings are expected to produce exotic decays; and the
massless requirement is not extended to discrete vacuum symmetry breaking.
-/
def PaperProspectsQualifications
    (framework : BrokenSymmetryFramework T) : Prop :=
  ¬framework.revisedParticleInterpretationAttemptSucceeded
      framework.physicalSpectrum ∧
    (framework.masslessBosonsCarryQuantumNumbers
        framework.physicalSpectrum →
      framework.eotvosArgumentMayFailForQuantumNumberCarriers
        framework.physicalSpectrum) ∧
      framework.strongMasslessBosonCouplingExpected
          framework.physicalSpectrum ∧
        framework.exoticDecayModesExpected framework.physicalSpectrum ∧
          framework.discreteVacuumBreakingAvoidsMasslessRequirement
            framework.selectedDiscreteSymmetry

theorem paper_prospects_do_not_select_a_unique_resolution
    (framework : BrokenSymmetryFramework T)
    (prospects : framework.PaperProspects) :
    framework.particleInterpretationRevisedToExcludeMasslessFinalStates
        framework.physicalSpectrum ∨
      framework.masslessParticlesRetainedAsPhysical
          framework.physicalSpectrum ∨
      framework.combinedGaugeSpacetimeEscapeAvailableFor
          framework.selectedSymmetry :=
  prospects

theorem paper_prospects_retain_failed_revision_and_phenomenological_qualifications
    (framework : BrokenSymmetryFramework T)
    (qualifications : framework.PaperProspectsQualifications) :
    (¬framework.revisedParticleInterpretationAttemptSucceeded
        framework.physicalSpectrum) ∧
      (framework.masslessBosonsCarryQuantumNumbers
          framework.physicalSpectrum →
        framework.eotvosArgumentMayFailForQuantumNumberCarriers
          framework.physicalSpectrum) ∧
        framework.strongMasslessBosonCouplingExpected
            framework.physicalSpectrum ∧
          framework.exoticDecayModesExpected framework.physicalSpectrum ∧
            framework.discreteVacuumBreakingAvoidsMasslessRequirement
              framework.selectedDiscreteSymmetry :=
  qualifications

namespace Countermodels

structure ReducedBrokenVacuumChargeReadout where
  continuousGeneratorCount : Nat
  lagrangianInvariantGeneratorCount : Nat
  selectedVacuumIndex : Nat
  transformedVacuumIndex : Nat
  phaseStateCount : Nat
  brokenDirectionValue : Real
  localCurrentFieldCommutatorValue : Real
  integratedChargeActionValue : Real
  controlledCurrentProductCount : Nat
  convergentChargeIntegralCount : Nat

def ReducedBrokenVacuumChargeReadout.HasBrokenVacuumAndLocalChargeData
    (readout : ReducedBrokenVacuumChargeReadout) : Prop :=
  0 < readout.continuousGeneratorCount ∧
    readout.lagrangianInvariantGeneratorCount =
      readout.continuousGeneratorCount ∧
        readout.selectedVacuumIndex ≠ readout.transformedVacuumIndex ∧
          readout.selectedVacuumIndex < readout.phaseStateCount ∧
            readout.transformedVacuumIndex < readout.phaseStateCount ∧
              readout.brokenDirectionValue ≠ 0 ∧
                readout.localCurrentFieldCommutatorValue =
                  readout.brokenDirectionValue

def ReducedBrokenVacuumChargeReadout.HasNonannihilatingIntegratedCharge
    (readout : ReducedBrokenVacuumChargeReadout) : Prop :=
  readout.integratedChargeActionValue ≠ 0

def brokenVacuumWithoutChargeBridge : ReducedBrokenVacuumChargeReadout where
  continuousGeneratorCount := 1
  lagrangianInvariantGeneratorCount := 1
  selectedVacuumIndex := 0
  transformedVacuumIndex := 1
  phaseStateCount := 2
  brokenDirectionValue := 1
  localCurrentFieldCommutatorValue := 1
  integratedChargeActionValue := 0
  controlledCurrentProductCount := 0
  convergentChargeIntegralCount := 0

theorem broken_vacuum_and_nonzero_commutator_do_not_supply_nonannihilation_without_bridge :
    brokenVacuumWithoutChargeBridge.HasBrokenVacuumAndLocalChargeData ∧
      ¬brokenVacuumWithoutChargeBridge.HasNonannihilatingIntegratedCharge ∧
        brokenVacuumWithoutChargeBridge.controlledCurrentProductCount = 0 ∧
          brokenVacuumWithoutChargeBridge.convergentChargeIntegralCount = 0 := by
  norm_num [ReducedBrokenVacuumChargeReadout.HasBrokenVacuumAndLocalChargeData,
    ReducedBrokenVacuumChargeReadout.HasNonannihilatingIntegratedCharge,
    brokenVacuumWithoutChargeBridge]

structure ReducedPerturbativeFormulaReadout where
  fieldComponentCount : Nat
  brokenDirectionValue : Real
  firstDerivativeContractionValue : Real
  hessianAlongBrokenDirectionValue : Real
  firstDerivativeGeneratorTermValue : Real
  inversePropagatorEntryValue : Real
  effectiveHessianEntryValue : Real
  inversePropagatorAppliedValue : Real
  goldstoneDirectionCoefficientValue : Real

def ReducedPerturbativeFormulaReadout.HasNamedSingularInverse
    (readout : ReducedPerturbativeFormulaReadout) : Prop :=
  0 < readout.fieldComponentCount ∧
    readout.brokenDirectionValue ≠ 0 ∧
      readout.inversePropagatorAppliedValue = 0

def ReducedPerturbativeFormulaReadout.RetainsEquationsSixteenThroughNineteen
    (readout : ReducedPerturbativeFormulaReadout) : Prop :=
  readout.firstDerivativeContractionValue = 0 ∧
    readout.hessianAlongBrokenDirectionValue +
        readout.firstDerivativeGeneratorTermValue = 0 ∧
      readout.inversePropagatorEntryValue =
        -readout.effectiveHessianEntryValue ∧
          readout.inversePropagatorAppliedValue = 0 ∧
            readout.brokenDirectionValue ≠ 0 ∧
              readout.goldstoneDirectionCoefficientValue =
                readout.brokenDirectionValue

def singularInverseWithoutPerturbativeFormulas :
    ReducedPerturbativeFormulaReadout where
  fieldComponentCount := 1
  brokenDirectionValue := 1
  firstDerivativeContractionValue := 1
  hessianAlongBrokenDirectionValue := 0
  firstDerivativeGeneratorTermValue := 0
  inversePropagatorEntryValue := 0
  effectiveHessianEntryValue := 0
  inversePropagatorAppliedValue := 0
  goldstoneDirectionCoefficientValue := 1

/--
A genuine zero-momentum null direction does not reconstruct the original
equations (16)-(19): the selected first-derivative contraction is nonzero.
-/
theorem named_singular_inverse_does_not_supply_original_perturbative_formulas :
    singularInverseWithoutPerturbativeFormulas.HasNamedSingularInverse ∧
      ¬ReducedPerturbativeFormulaReadout.RetainsEquationsSixteenThroughNineteen
        singularInverseWithoutPerturbativeFormulas := by
  norm_num [ReducedPerturbativeFormulaReadout.HasNamedSingularInverse,
    ReducedPerturbativeFormulaReadout.RetainsEquationsSixteenThroughNineteen,
    singularInverseWithoutPerturbativeFormulas]

structure ReducedCurrentSpectralReadout where
  spinlessZeroMassStateCount : Nat
  physicalSpectrumMemberCount : Nat
  currentCoupledStateCount : Nat
  commutatorValue : Real
  spectralRepresentationValue : Real
  causalGreenEquationValue : Real
  momentumSpectralLeftValue : Real
  stateSumSpectralRightValue : Real
  positiveMassSquaredValue : Real
  spectralWeightAtPositiveMassValue : Real
  masslessDeltaWeightAtPositiveMassValue : Real
  masslessCausalDerivativeValue : Real
  spectralCoefficientValue : Real
  equalTimeCommutatorIntegralValue : Real
  chargeFieldCommutatorValue : Real
  brokenDirectionValue : Real

def ReducedCurrentSpectralReadout.HasNamedGaplessSpectrumBridge
    (readout : ReducedCurrentSpectralReadout) : Prop :=
  0 < readout.spinlessZeroMassStateCount ∧
    readout.physicalSpectrumMemberCount =
      readout.spinlessZeroMassStateCount ∧
        readout.currentCoupledStateCount =
          readout.spinlessZeroMassStateCount

def ReducedCurrentSpectralReadout.RetainsEquationsFortyThroughFortySix
    (readout : ReducedCurrentSpectralReadout) : Prop :=
  readout.commutatorValue = readout.spectralRepresentationValue ∧
    readout.causalGreenEquationValue = 0 ∧
      readout.momentumSpectralLeftValue =
        readout.stateSumSpectralRightValue ∧
          0 < readout.positiveMassSquaredValue ∧
            readout.positiveMassSquaredValue *
                readout.spectralWeightAtPositiveMassValue = 0 ∧
              readout.spectralWeightAtPositiveMassValue =
                readout.spectralCoefficientValue *
                  readout.masslessDeltaWeightAtPositiveMassValue ∧
                    readout.commutatorValue =
                      readout.spectralCoefficientValue *
                        readout.masslessCausalDerivativeValue ∧
                          readout.spectralCoefficientValue =
                            readout.equalTimeCommutatorIntegralValue ∧
                              readout.equalTimeCommutatorIntegralValue =
                                readout.chargeFieldCommutatorValue ∧
                                  readout.chargeFieldCommutatorValue =
                                    readout.brokenDirectionValue ∧
                                      readout.spectralCoefficientValue ≠ 0

def gaplessBridgeWithoutCurrentFormulas : ReducedCurrentSpectralReadout where
  spinlessZeroMassStateCount := 1
  physicalSpectrumMemberCount := 1
  currentCoupledStateCount := 1
  commutatorValue := 1
  spectralRepresentationValue := 1
  causalGreenEquationValue := 0
  momentumSpectralLeftValue := 1
  stateSumSpectralRightValue := 1
  positiveMassSquaredValue := 1
  spectralWeightAtPositiveMassValue := 1
  masslessDeltaWeightAtPositiveMassValue := 0
  masslessCausalDerivativeValue := 1
  spectralCoefficientValue := 1
  equalTimeCommutatorIntegralValue := 1
  chargeFieldCommutatorValue := 1
  brokenDirectionValue := 1

/--
A concrete current-coupled gapless state does not reconstruct equations
(40)-(46): the selected positive-mass spectral weight violates equation (43).
-/
theorem named_spectral_bridge_does_not_supply_original_current_formulas :
    gaplessBridgeWithoutCurrentFormulas.HasNamedGaplessSpectrumBridge ∧
      ¬ReducedCurrentSpectralReadout.RetainsEquationsFortyThroughFortySix
        gaplessBridgeWithoutCurrentFormulas := by
  norm_num [ReducedCurrentSpectralReadout.HasNamedGaplessSpectrumBridge,
    ReducedCurrentSpectralReadout.RetainsEquationsFortyThroughFortySix,
    gaplessBridgeWithoutCurrentFormulas]

structure ReducedPoleMechanismReadout where
  vacuumExpectationFirstComponent : Real
  vacuumExpectationSecondComponent : Real
  perpendicularFieldFirstComponent : Real
  perpendicularFieldSecondComponent : Real
  oneParticlePoleResidue : Real
  bosonMassAnisotropyValue : Real
  twoBosonPoleResidue : Real

def ReducedPoleMechanismReadout.HasPerpendicularOneParticlePole
    (readout : ReducedPoleMechanismReadout) : Prop :=
  readout.vacuumExpectationFirstComponent ^ 2 +
      readout.vacuumExpectationSecondComponent ^ 2 ≠ 0 ∧
    readout.vacuumExpectationFirstComponent *
        readout.perpendicularFieldFirstComponent +
      readout.vacuumExpectationSecondComponent *
        readout.perpendicularFieldSecondComponent = 0 ∧
          readout.perpendicularFieldFirstComponent ^ 2 +
              readout.perpendicularFieldSecondComponent ^ 2 ≠ 0 ∧
            readout.oneParticlePoleResidue ≠ 0

def ReducedPoleMechanismReadout.HasNoninvariantMassTwoBosonPole
    (readout : ReducedPoleMechanismReadout) : Prop :=
  readout.bosonMassAnisotropyValue ≠ 0 ∧
    readout.twoBosonPoleResidue ≠ 0

def perpendicularPoleWithoutTwoBosonPole : ReducedPoleMechanismReadout where
  vacuumExpectationFirstComponent := 1
  vacuumExpectationSecondComponent := 0
  perpendicularFieldFirstComponent := 0
  perpendicularFieldSecondComponent := 1
  oneParticlePoleResidue := 1
  bosonMassAnisotropyValue := 0
  twoBosonPoleResidue := 0

theorem perpendicular_field_pole_does_not_supply_two_boson_pole :
    perpendicularPoleWithoutTwoBosonPole.HasPerpendicularOneParticlePole ∧
      ¬perpendicularPoleWithoutTwoBosonPole.HasNoninvariantMassTwoBosonPole := by
  norm_num [ReducedPoleMechanismReadout.HasPerpendicularOneParticlePole,
    ReducedPoleMechanismReadout.HasNoninvariantMassTwoBosonPole,
    perpendicularPoleWithoutTwoBosonPole]

def twoBosonPoleWithoutPerpendicularPole : ReducedPoleMechanismReadout where
  vacuumExpectationFirstComponent := 0
  vacuumExpectationSecondComponent := 0
  perpendicularFieldFirstComponent := 0
  perpendicularFieldSecondComponent := 0
  oneParticlePoleResidue := 0
  bosonMassAnisotropyValue := 1
  twoBosonPoleResidue := 1

theorem two_boson_pole_does_not_supply_perpendicular_field_pole :
    twoBosonPoleWithoutPerpendicularPole.HasNoninvariantMassTwoBosonPole ∧
      ¬twoBosonPoleWithoutPerpendicularPole.HasPerpendicularOneParticlePole := by
  norm_num [ReducedPoleMechanismReadout.HasNoninvariantMassTwoBosonPole,
    ReducedPoleMechanismReadout.HasPerpendicularOneParticlePole,
    twoBosonPoleWithoutPerpendicularPole]

end Countermodels

end BrokenSymmetryFramework

end PhysicsLogic.Papers.GoldstoneSalamWeinberg1962
