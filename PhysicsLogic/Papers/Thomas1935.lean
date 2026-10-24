import PhysicsLogic.Framework.ThreeBodyPairwiseInputInsufficiency
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Thomas 1935

This module parses L. H. Thomas's argument in *The Interaction Between a
Neutron and a Proton and the Structure of H^3*. It separates the finite-range
variational collapse, the observed-triton constraint on the range and model
assumptions, the singular-boundary-condition argument with no algebraically
least three-body energy, and the paper's qualified physical alternatives.

The trial-function integrals, variational estimates, limiting calculations,
and numerical range estimates remain explicit proposition-valued hypotheses.
The printed p. 907 equation-(36) lower bound is retained as value-level
semantics before Lean checks how its exact output is used.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Thomas1935

open PhysicsLogic.Framework

universe
  uRange uInteraction uState uEnergy uObservable uRegime

structure ThomasTypes where
  Range : Type uRange
  Interaction : Type uInteraction
  State : Type uState
  Energy : Type uEnergy
  Observable : Type uObservable
  Regime : Type uRegime

/-- Typed name for Thomas's singular-boundary variational derivation. -/
inductive ThomasPairwiseInputDerivation where
  | singularBoundaryVariationalCollapse
deriving DecidableEq, Repr

/-- The finite-range neutron-proton and pairwise triton equations. -/
structure ThomasFiniteRangeSourceReadout where
  planckConstantValue : Real
  nucleonMassValue : Real
  interactionRangeValue : Real
  inverseDeuteronLengthValue : Real
  deuteronEnergyValue : Real
  radialNormalizationAmplitudeValue : Real
  radialNormalizationIntegralValue : Real
  radialWaveFunctionAt : Real → Real
  neutronProtonPotentialAt : Real → Real
  selectedTwoBodyRadiusValue : Real
  firstTwoBodyLaplacianValue : Real
  secondTwoBodyLaplacianValue : Real
  firstNeutronProtonSeparationValue : Real
  secondNeutronProtonSeparationValue : Real
  threeBodyWaveFunctionValue : Real
  firstRelativeLaplacianValue : Real
  mixedRelativeDerivativeValue : Real
  secondRelativeLaplacianValue : Real
  threeBodyEnergyValue : Real
  neutronNeutronPotentialValue : Real

namespace ThomasFiniteRangeSourceReadout

/-- Physical Review pp. 903-904, equations (1)-(6), (10), and (12). -/
def FiniteRangePairwiseEquationsAt
    (readout : ThomasFiniteRangeSourceReadout) : Prop :=
  0 < readout.planckConstantValue ∧
    0 < readout.nucleonMassValue ∧
    0 < readout.interactionRangeValue ∧
    0 < readout.inverseDeuteronLengthValue ∧
    0 < readout.radialNormalizationAmplitudeValue ∧
    readout.deuteronEnergyValue < 0 ∧
    (∀ radius, 0 < radius → radius < readout.interactionRangeValue →
      readout.neutronProtonPotentialAt radius < 0) ∧
    (∀ radius, readout.interactionRangeValue < radius →
      readout.neutronProtonPotentialAt radius = 0) ∧
    (∀ radius, readout.interactionRangeValue < radius →
      readout.radialWaveFunctionAt radius =
        readout.radialNormalizationAmplitudeValue *
          Real.exp (-(readout.inverseDeuteronLengthValue * radius)) / radius) ∧
    4 * Real.pi * readout.radialNormalizationIntegralValue = 1 ∧
    (readout.planckConstantValue ^ 2 /
        (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
      readout.inverseDeuteronLengthValue ^ 2 = -readout.deuteronEnergyValue ∧
    readout.interactionRangeValue < readout.selectedTwoBodyRadiusValue ∧
    -(readout.planckConstantValue ^ 2 /
        (8 * Real.pi ^ 2 * readout.nucleonMassValue)) *
        (readout.firstTwoBodyLaplacianValue +
          readout.secondTwoBodyLaplacianValue) +
      readout.neutronProtonPotentialAt readout.selectedTwoBodyRadiusValue *
        readout.radialWaveFunctionAt readout.selectedTwoBodyRadiusValue -
      readout.deuteronEnergyValue *
        readout.radialWaveFunctionAt readout.selectedTwoBodyRadiusValue = 0 ∧
    readout.neutronNeutronPotentialValue = 0 ∧
    -(readout.planckConstantValue ^ 2 /
        (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
        (readout.firstRelativeLaplacianValue +
          readout.mixedRelativeDerivativeValue +
          readout.secondRelativeLaplacianValue) +
      readout.neutronProtonPotentialAt
          readout.firstNeutronProtonSeparationValue *
        readout.threeBodyWaveFunctionValue +
      readout.neutronProtonPotentialAt
          readout.secondNeutronProtonSeparationValue *
        readout.threeBodyWaveFunctionValue -
      readout.threeBodyEnergyValue * readout.threeBodyWaveFunctionValue = 0

end ThomasFiniteRangeSourceReadout

/-- Zero-range deuteron data and both independent neutron-proton contacts. -/
structure ThomasSingularContactSourceReadout where
  planckConstantValue : Real
  nucleonMassValue : Real
  inverseDeuteronLengthValue : Real
  deuteronEnergyValue : Real
  radialNormalizationAmplitudeValue : Real
  radialNormalizationIntegralValue : Real
  radialWaveFunctionAt : Real → Real
  selectedTwoBodyRadiusValue : Real
  firstTwoBodyLaplacianValue : Real
  secondTwoBodyLaplacianValue : Real
  firstNeutronProtonSeparationValue : Real
  secondNeutronProtonSeparationValue : Real
  threeBodyWaveFunctionAt : Real → Real → Real
  firstSpectatorAmplitudeAt : Real → Real
  secondSpectatorAmplitudeAt : Real → Real
  doubleContactAmplitudeValue : Real
  independentTripleContactConditionValue : Option Real
  firstRelativeLaplacianValue : Real
  mixedRelativeDerivativeValue : Real
  secondRelativeLaplacianValue : Real
  threeBodyEnergyValue : Real

namespace ThomasSingularContactSourceReadout

/-- The exact normalized exponential has Thomas's equation-(38) contact limit. -/
theorem exponential_radial_wave_has_original_contact_boundary
    (amplitude inverseLength : Real) :
    Filter.Tendsto
      (fun radius : Real =>
        amplitude * Real.exp (-(inverseLength * radius)) / radius -
          amplitude * (1 / radius - inverseLength))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have derivative :
      HasDerivAt
        (fun radius : Real => Real.exp (-(inverseLength * radius)))
          (-inverseLength) 0 := by
    convert ((hasDerivAt_id (0 : Real)).const_mul (-inverseLength)).exp using 1 <;>
      simp [mul_comm]
  have slope :
      Filter.Tendsto
        (fun radius : Real =>
          (Real.exp (-(inverseLength * radius)) - 1) / radius)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-inverseLength)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      derivative.tendsto_slope_zero_right
  have identity :
      (fun radius : Real =>
        amplitude * Real.exp (-(inverseLength * radius)) / radius -
          amplitude * (1 / radius - inverseLength)) =
        (fun radius : Real =>
          amplitude *
            ((Real.exp (-(inverseLength * radius)) - 1) / radius +
              inverseLength)) := by
    funext radius
    ring
  rw [identity]
  simpa using (slope.add_const inverseLength).const_mul amplitude

/-- Physical Review pp. 907-908, equations (37)-(49), without a third datum. -/
def SingularPairwiseContactEquationsAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  0 < readout.planckConstantValue ∧
    0 < readout.nucleonMassValue ∧
    0 < readout.inverseDeuteronLengthValue ∧
    0 < readout.radialNormalizationAmplitudeValue ∧
    readout.deuteronEnergyValue < 0 ∧
    (∀ radius, 0 < radius →
      readout.radialWaveFunctionAt radius =
        readout.radialNormalizationAmplitudeValue *
          Real.exp (-(readout.inverseDeuteronLengthValue * radius)) / radius) ∧
    Filter.Tendsto
      (fun radius : Real =>
        readout.radialWaveFunctionAt radius -
          readout.radialNormalizationAmplitudeValue *
            (1 / radius - readout.inverseDeuteronLengthValue))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    4 * Real.pi * readout.radialNormalizationIntegralValue = 1 ∧
    4 * Real.pi * readout.radialNormalizationAmplitudeValue ^ 2 =
      2 * readout.inverseDeuteronLengthValue ∧
    (readout.planckConstantValue ^ 2 /
        (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
      readout.inverseDeuteronLengthValue ^ 2 = -readout.deuteronEnergyValue ∧
    0 < readout.selectedTwoBodyRadiusValue ∧
    -(readout.planckConstantValue ^ 2 /
        (8 * Real.pi ^ 2 * readout.nucleonMassValue)) *
        (readout.firstTwoBodyLaplacianValue +
          readout.secondTwoBodyLaplacianValue) -
      readout.deuteronEnergyValue *
        readout.radialWaveFunctionAt readout.selectedTwoBodyRadiusValue = 0 ∧
    (∀ firstSeparation, 0 < firstSeparation →
      Filter.Tendsto
        (fun secondSeparation : Real =>
          readout.threeBodyWaveFunctionAt firstSeparation secondSeparation -
            readout.firstSpectatorAmplitudeAt firstSeparation *
              (1 / secondSeparation - readout.inverseDeuteronLengthValue))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ secondSeparation, 0 < secondSeparation →
      Filter.Tendsto
        (fun firstSeparation : Real =>
          readout.threeBodyWaveFunctionAt firstSeparation secondSeparation -
            readout.secondSpectatorAmplitudeAt secondSeparation *
              (1 / firstSeparation - readout.inverseDeuteronLengthValue))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    0 < readout.firstNeutronProtonSeparationValue ∧
    0 < readout.secondNeutronProtonSeparationValue ∧
    readout.threeBodyWaveFunctionAt
        readout.firstNeutronProtonSeparationValue
        readout.secondNeutronProtonSeparationValue =
      readout.doubleContactAmplitudeValue *
        (1 / readout.firstNeutronProtonSeparationValue -
          readout.inverseDeuteronLengthValue) *
        (1 / readout.secondNeutronProtonSeparationValue -
          readout.inverseDeuteronLengthValue) ∧
    readout.independentTripleContactConditionValue = none ∧
    readout.threeBodyEnergyValue < 0 ∧
    -(readout.planckConstantValue ^ 2 /
        (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
        (readout.firstRelativeLaplacianValue +
          readout.mixedRelativeDerivativeValue +
          readout.secondRelativeLaplacianValue) -
      readout.threeBodyEnergyValue *
        readout.threeBodyWaveFunctionAt
          readout.firstNeutronProtonSeparationValue
            readout.secondNeutronProtonSeparationValue = 0

end ThomasSingularContactSourceReadout

/-- Equation (51)'s contact-surface correction to the singular trial form. -/
structure ThomasSingularSurfaceSourceReadout where
  planckConstantValue : Real
  nucleonMassValue : Real
  bulkNumeratorValue : Real
  firstContactSurfaceValue : Real
  secondContactSurfaceValue : Real
  outerMatchingSurfaceValue : Real
  correctedNumeratorValue : Real
  trialNormalizationValue : Real
  correctedTrialEnergyValue : Real
  naiveGradientQuadraticIntegralConverges : Bool

namespace ThomasSingularSurfaceSourceReadout

/-- Physical Review pp. 908-909, equations (50)-(52), not equation (13). -/
def SurfaceCorrectedSingularVariationalFormAt
    (readout : ThomasSingularSurfaceSourceReadout) : Prop :=
  0 < readout.planckConstantValue ∧
    0 < readout.nucleonMassValue ∧
    0 < readout.trialNormalizationValue ∧
    readout.naiveGradientQuadraticIntegralConverges = false ∧
    readout.correctedNumeratorValue =
      readout.bulkNumeratorValue + readout.firstContactSurfaceValue +
        readout.secondContactSurfaceValue + readout.outerMatchingSurfaceValue ∧
    readout.correctedTrialEnergyValue =
      (readout.planckConstantValue ^ 2 /
        (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
        (readout.correctedNumeratorValue / readout.trialNormalizationValue)

end ThomasSingularSurfaceSourceReadout

/--
The physical few-body system selected by Thomas's singular argument.  The
particle counts distinguish the triton from a generic three-body problem,
while the two stored states retain the deuteron calibration and the selected
three-body variational sector used by the paper.
-/
structure DeuteronTritonSystem (T : ThomasTypes) where
  protonCount : Nat
  neutronCount : Nat
  twoBodyReferenceState : T.State
  threeBodyTrialState : T.State

/--
Paper-local physical vocabulary. Fields are data and proposition-valued
relations; none stores a proof of collapse, a range bound, or the desired
alternatives.
-/
structure ThomasFramework (T : ThomasTypes) where
  finiteRangeInteraction : T.Interaction
  singularInteraction : T.Interaction
  selectedFiniteRange : T.Range
  inferredLowerRangeBound : T.Range
  deuteronState : T.State
  variationalThreeBodyState : T.State
  deuteronBindingEnergy : T.Energy
  observedTritonBindingEnergy : T.Energy
  tritonBindingObservable : T.Observable
  nuclearRegime : T.Regime

  rangeValueAt : T.Range → Real
  bindingMagnitudeValueAt : T.Energy → Real
  threeBodyEnergyValueAt : T.Energy → Real
  inverseDeuteronLengthValue : Real
  trialEpsilonValue : Real
  kineticBoundConstantValue : Real
  trialOuterLengthValueAt : T.Range → Real
  trialMuValueAt : T.Range → Real
  asymptoticCorrectionValueAt : Real → Real
  asymptoticCorrectionIsOrderEpsilonAt : Real → Prop
  dimensionlessParameterSmallAt : Real → Prop
  finiteRangeSourceReadout : ThomasFiniteRangeSourceReadout
  singularContactSourceReadout : ThomasSingularContactSourceReadout
  singularSurfaceSourceReadout : ThomasSingularSurfaceSourceReadout

  rangeBelow : T.Range → T.Range → Prop
  bindingExceeds : T.Energy → T.Energy → Prop

  finiteRangeInteractionSupportedWithinAt :
    T.Interaction → T.Range → T.Regime → Prop
  deuteronEquationSolvedAt :
    T.State → T.Interaction → T.Energy → T.Regime → Prop
  deuteronStateNormalizedAt : T.State → T.Regime → Prop
  deuteronKineticIntegralBoundAt :
    T.State → T.Range → T.Regime → Prop
  rangeFamilyPreservesDeuteronDatumAt :
    T.Interaction → T.Range → T.Energy → T.Regime → Prop

  neutronNeutronInteractionNeglectedAt :
    T.Interaction → T.Regime → Prop
  threeBodyInteractionPairwiseCompoundedAt :
    T.Interaction → T.Regime → Prop
  symmetricTwoNeutronSpatialStateAllowedAt :
    T.Interaction → T.Regime → Prop

  rangeAdmissibleAt : T.Range → T.Regime → Prop
  variationalStateAdmissibleAt :
    T.State → T.Interaction → T.Range → T.Regime → Prop
  threeBodyBindingPredictedAt :
    T.Interaction → T.Range → T.State → T.Energy → T.Regime → Prop

  observedTritonBindingAt :
    T.Observable → T.Energy → T.Regime → Prop
  finiteRangeLowerBoundRequiredAt :
    T.Interaction → T.Range → T.Regime → Prop
  interactionConfinedFarBelowNuclearScaleAt :
    T.Interaction → T.Regime → Prop
  nonnegligibleNeutronNeutronRepulsionAt : T.Regime → Prop
  twoNeutronSpatialSymmetryProhibitedAt : T.Regime → Prop

  singularTwoBodyBoundaryConditionAt :
    T.Interaction → T.State → T.Energy → T.Regime → Prop
  singularThreeBodyBoundaryConditionAt :
    T.Interaction → T.State → T.Regime → Prop
  singularThreeBodyEigenstateAdmissibleAt :
    T.Interaction → T.Observable → T.State → T.Energy → T.Regime → Prop
  singularThreeBodyTrialEnergyAdmissibleAt :
    T.Interaction → T.Observable → T.State → T.Energy → T.Regime → Prop

  numericalRangeEstimateControlledAt :
    T.Interaction → T.Range → T.Regime → Prop
  majoranaExchangeInteractionAt :
    T.Interaction → T.Regime → Prop
  trialStateSymmetricWhereInteractionNonzeroAt :
    T.State → T.Interaction → T.Regime → Prop
  majoranaExchangeLeavesCollapseArgumentUnchangedAt :
    T.Interaction → T.Regime → Prop

namespace ThomasFramework

variable {T : ThomasTypes}

/-- Finite-range source equations use the paper's selected deuteron data. -/
def SourceFiniteRangePairwiseAt (framework : ThomasFramework T) : Prop :=
  framework.finiteRangeSourceReadout.FiniteRangePairwiseEquationsAt ∧
    framework.finiteRangeSourceReadout.interactionRangeValue =
      framework.rangeValueAt framework.selectedFiniteRange ∧
    framework.finiteRangeSourceReadout.inverseDeuteronLengthValue =
      framework.inverseDeuteronLengthValue ∧
    framework.finiteRangeSourceReadout.deuteronEnergyValue =
      -framework.bindingMagnitudeValueAt framework.deuteronBindingEnergy

/-- Both zero-range contacts retain the same calibrated neutron-proton input. -/
def SourceSingularPairwiseContactAt
    (framework : ThomasFramework T) : Prop :=
  framework.singularContactSourceReadout.SingularPairwiseContactEquationsAt ∧
    framework.singularContactSourceReadout.inverseDeuteronLengthValue =
      framework.inverseDeuteronLengthValue ∧
    framework.singularContactSourceReadout.deuteronEnergyValue =
      -framework.bindingMagnitudeValueAt framework.deuteronBindingEnergy ∧
    framework.singularContactSourceReadout.planckConstantValue =
      framework.finiteRangeSourceReadout.planckConstantValue ∧
    framework.singularContactSourceReadout.nucleonMassValue =
      framework.finiteRangeSourceReadout.nucleonMassValue

/-- Singular trial energies require the source's separate surface terms. -/
def SourceSingularSurfaceCorrectionAt
    (framework : ThomasFramework T) : Prop :=
  framework.singularSurfaceSourceReadout.SurfaceCorrectedSingularVariationalFormAt ∧
    framework.singularSurfaceSourceReadout.planckConstantValue =
      framework.singularContactSourceReadout.planckConstantValue ∧
    framework.singularSurfaceSourceReadout.nucleonMassValue =
      framework.singularContactSourceReadout.nucleonMassValue

/-- A least energy is attained by an admissible singular three-body eigenstate. -/
def algebraicallyLeastThreeBodyEnergyExistsAt
    (framework : ThomasFramework T)
    (interaction : T.Interaction) (observable : T.Observable)
    (regime : T.Regime) : Prop :=
  ∃ groundState groundEnergy,
    framework.singularThreeBodyEigenstateAdmissibleAt
        interaction observable groundState groundEnergy regime ∧
      ∀ candidateState candidateEnergy,
        framework.singularThreeBodyEigenstateAdmissibleAt
            interaction observable candidateState candidateEnergy regime →
          framework.threeBodyEnergyValueAt groundEnergy ≤
            framework.threeBodyEnergyValueAt candidateEnergy

/-- The singular variational family contains energies below every real bound. -/
def SingularThreeBodyVariationalEnergiesUnboundedBelowAt
    (framework : ThomasFramework T)
    (interaction : T.Interaction) (observable : T.Observable)
    (regime : T.Regime) : Prop :=
  ∀ lowerBound : Real,
    ∃ trialState trialEnergy,
      framework.singularThreeBodyTrialEnergyAdmissibleAt
          interaction observable trialState trialEnergy regime ∧
        framework.threeBodyEnergyValueAt trialEnergy < lowerBound

/-- Equation (50): a least eigenenergy bounds every admissible trial energy. -/
def SingularVariationalGroundStateComparisonAt
    (framework : ThomasFramework T)
    (interaction : T.Interaction) (observable : T.Observable)
    (regime : T.Regime) : Prop :=
  ∀ groundState groundEnergy,
    framework.singularThreeBodyEigenstateAdmissibleAt
        interaction observable groundState groundEnergy regime →
      (∀ candidateState candidateEnergy,
        framework.singularThreeBodyEigenstateAdmissibleAt
            interaction observable candidateState candidateEnergy regime →
          framework.threeBodyEnergyValueAt groundEnergy ≤
            framework.threeBodyEnergyValueAt candidateEnergy) →
        ∀ trialState trialEnergy,
          framework.singularThreeBodyTrialEnergyAdmissibleAt
              interaction observable trialState trialEnergy regime →
            framework.threeBodyEnergyValueAt groundEnergy ≤
              framework.threeBodyEnergyValueAt trialEnergy

/-- Unbounded trial values exclude a least eigenvalue only through equation (50). -/
theorem unbounded_singular_variational_energies_exclude_least_ground_state
    (framework : ThomasFramework T)
    (interaction : T.Interaction) (observable : T.Observable)
    (regime : T.Regime)
    (unbounded :
      framework.SingularThreeBodyVariationalEnergiesUnboundedBelowAt
        interaction observable regime)
    (comparison :
      framework.SingularVariationalGroundStateComparisonAt
        interaction observable regime) :
    ¬framework.algebraicallyLeastThreeBodyEnergyExistsAt
      interaction observable regime := by
  rintro ⟨groundState, groundEnergy, groundAdmissible, least⟩
  obtain ⟨trialState, trialEnergy, trialAdmissible, lower⟩ :=
    unbounded (framework.threeBodyEnergyValueAt groundEnergy)
  exact (not_le_of_gt lower)
    (comparison groundState groundEnergy groundAdmissible least
      trialState trialEnergy trialAdmissible)

def FiniteRangePairwiseSetup
    (framework : ThomasFramework T) : Prop :=
  framework.finiteRangeInteractionSupportedWithinAt
      framework.finiteRangeInteraction framework.selectedFiniteRange
        framework.nuclearRegime ∧
    framework.deuteronEquationSolvedAt
        framework.deuteronState framework.finiteRangeInteraction
          framework.deuteronBindingEnergy framework.nuclearRegime ∧
      framework.deuteronStateNormalizedAt
          framework.deuteronState framework.nuclearRegime ∧
        framework.deuteronKineticIntegralBoundAt
            framework.deuteronState framework.selectedFiniteRange
              framework.nuclearRegime ∧
          framework.neutronNeutronInteractionNeglectedAt
              framework.finiteRangeInteraction framework.nuclearRegime ∧
            framework.threeBodyInteractionPairwiseCompoundedAt
                framework.finiteRangeInteraction framework.nuclearRegime ∧
              framework.symmetricTwoNeutronSpatialStateAllowedAt
                framework.finiteRangeInteraction framework.nuclearRegime ∧
              framework.SourceFiniteRangePairwiseAt

/-- The finite setup contains the original potential and Schroedinger equations. -/
theorem finite_range_setup_retains_original_neutron_proton_equations
    (framework : ThomasFramework T)
    (setup : framework.FiniteRangePairwiseSetup) :
    framework.SourceFiniteRangePairwiseAt :=
  setup.2.2.2.2.2.2.2

/--
Thomas's printed equation (36) on p. 907 after the substitutions
`l = a / ε` and `μ = (1 / a) ε exp (-1 / (K ε²))`. The
trial-function and asymptotic estimates remain imported mathematics, but the
bound itself is retained as a value-level inequality rather than a label.
-/
def PrintedEquationThirtySixVariationalBoundAt
    (framework : ThomasFramework T)
    (range : T.Range) (predictedBinding : T.Energy) : Prop :=
  let a := framework.rangeValueAt range
  let lambda := framework.inverseDeuteronLengthValue
  let epsilon := framework.trialEpsilonValue
  let K := framework.kineticBoundConstantValue
  let E0 := framework.bindingMagnitudeValueAt framework.deuteronBindingEnergy
  let E1 := framework.bindingMagnitudeValueAt predictedBinding
  let correction := framework.asymptoticCorrectionValueAt epsilon
  0 < a ∧
    0 < lambda ∧
      0 < epsilon ∧
        framework.dimensionlessParameterSmallAt epsilon ∧
          0 < K ∧
            framework.dimensionlessParameterSmallAt (K * epsilon ^ 2) ∧
              0 < E0 ∧
                framework.trialOuterLengthValueAt range = a / epsilon ∧
                  framework.trialMuValueAt range =
                      (1 / a) * epsilon *
                        Real.exp (-(1 / (K * epsilon ^ 2))) ∧
                    framework.asymptoticCorrectionIsOrderEpsilonAt
                        epsilon ∧
                      0 < 1 + correction ∧
                        E1 / E0 >
                          ((((8 : Real) / 5) / (a ^ 2 * lambda ^ 2)) *
                              Real.exp (-(2 / (K * epsilon ^ 2))) /
                                (K ^ 3 * epsilon ^ 4)) *
                            (1 + correction)

/--
For every requested binding scale, the finite-range variational family
contains a smaller admissible range whose selected prediction satisfies the
printed equation-(36) bound and exceeds that scale.
-/
def PrintedEquationThirtySixVariationalFamily
    (framework : ThomasFramework T) : Prop :=
  ∀ threshold : Real,
    ∃ range trialState predictedBinding,
      framework.rangeAdmissibleAt range framework.nuclearRegime ∧
        0 < framework.rangeValueAt range ∧
          framework.rangeValueAt range <
              framework.rangeValueAt framework.selectedFiniteRange ∧
            framework.rangeFamilyPreservesDeuteronDatumAt
                framework.finiteRangeInteraction range
                  framework.deuteronBindingEnergy framework.nuclearRegime ∧
              framework.variationalStateAdmissibleAt
                  trialState framework.finiteRangeInteraction range
                    framework.nuclearRegime ∧
                framework.threeBodyBindingPredictedAt
                    framework.finiteRangeInteraction range trialState
                      predictedBinding framework.nuclearRegime ∧
                  framework.PrintedEquationThirtySixVariationalBoundAt
                      range predictedBinding ∧
                    threshold <
                      framework.bindingMagnitudeValueAt predictedBinding

/--
Thomas's equations (13)-(36) provide an admissible variational family whose
three-body binding exceeds any selected threshold as the interaction range is
reduced while the deuteron datum is held fixed.
-/
def ArbitrarilyDeepThreeBodyBinding
    (framework : ThomasFramework T) : Prop :=
  ∀ threshold : T.Energy,
    ∃ range trialState predictedBinding,
      framework.rangeAdmissibleAt range framework.nuclearRegime ∧
        framework.rangeFamilyPreservesDeuteronDatumAt
            framework.finiteRangeInteraction range
              framework.deuteronBindingEnergy framework.nuclearRegime ∧
          framework.variationalStateAdmissibleAt
              trialState framework.finiteRangeInteraction range
                framework.nuclearRegime ∧
            framework.threeBodyBindingPredictedAt
                framework.finiteRangeInteraction range trialState
                  predictedBinding framework.nuclearRegime ∧
              framework.bindingExceeds predictedBinding threshold

def FiniteRangeVariationalCalculation
    (framework : ThomasFramework T) : Prop :=
  framework.FiniteRangePairwiseSetup →
    framework.PrintedEquationThirtySixVariationalFamily ∧
      (framework.PrintedEquationThirtySixVariationalFamily →
        framework.ArbitrarilyDeepThreeBodyBinding)

def EstablishedFiniteRangeCollapse
    (framework : ThomasFramework T) : Prop :=
  framework.FiniteRangePairwiseSetup ∧
    framework.ArbitrarilyDeepThreeBodyBinding

theorem finite_range_pairwise_model_has_arbitrarily_deep_binding
    (framework : ThomasFramework T)
    (setup : framework.FiniteRangePairwiseSetup)
    (printed : framework.PrintedEquationThirtySixVariationalFamily)
    (calculation : framework.FiniteRangeVariationalCalculation) :
    framework.EstablishedFiniteRangeCollapse :=
  ⟨setup, (calculation setup).2 printed⟩

theorem finite_range_variational_calculation_retains_printed_equation_thirty_six
    (framework : ThomasFramework T)
    (setup : framework.FiniteRangePairwiseSetup)
    (calculation : framework.FiniteRangeVariationalCalculation) :
    framework.PrintedEquationThirtySixVariationalFamily :=
  (calculation setup).1

def ObservedTritonConstraintSetup
    (framework : ThomasFramework T) : Prop :=
  framework.observedTritonBindingAt
    framework.tritonBindingObservable
      framework.observedTritonBindingEnergy framework.nuclearRegime

/--
The observed finite triton mass defect turns the variational collapse into a
lower bound on the interaction range under the stated model assumptions.
-/
def ObservedBindingConstraintCalculation
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedFiniteRangeCollapse →
    framework.ObservedTritonConstraintSetup →
      framework.finiteRangeLowerBoundRequiredAt
        framework.finiteRangeInteraction
          framework.inferredLowerRangeBound framework.nuclearRegime

def EstablishedObservedRangeConstraint
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedFiniteRangeCollapse ∧
    framework.ObservedTritonConstraintSetup ∧
      framework.finiteRangeLowerBoundRequiredAt
        framework.finiteRangeInteraction
          framework.inferredLowerRangeBound framework.nuclearRegime

theorem observed_triton_binding_imposes_finite_range_constraint
    (framework : ThomasFramework T)
    (collapse : framework.EstablishedFiniteRangeCollapse)
    (observed : framework.ObservedTritonConstraintSetup)
    (calculation : framework.ObservedBindingConstraintCalculation) :
    framework.EstablishedObservedRangeConstraint :=
  ⟨collapse, observed, calculation collapse observed⟩

/--
Thomas's physical conclusion is an alternatives statement. It does not select
one remedy.
-/
def ThomasPhysicalAlternatives
    (framework : ThomasFramework T) : Prop :=
  framework.nonnegligibleNeutronNeutronRepulsionAt
      framework.nuclearRegime ∨
    framework.twoNeutronSpatialSymmetryProhibitedAt
        framework.nuclearRegime ∨
      ¬framework.interactionConfinedFarBelowNuclearScaleAt
        framework.finiteRangeInteraction framework.nuclearRegime

def AlternativeExhaustionCalculation
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedObservedRangeConstraint →
    framework.ThomasPhysicalAlternatives

def EstablishedThomasAlternatives
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedObservedRangeConstraint ∧
    framework.ThomasPhysicalAlternatives

theorem observed_constraint_forces_at_least_one_model_revision
    (framework : ThomasFramework T)
    (constraint : framework.EstablishedObservedRangeConstraint)
    (exhaustion : framework.AlternativeExhaustionCalculation) :
    framework.EstablishedThomasAlternatives :=
  ⟨constraint, exhaustion constraint⟩

def SingularPairwiseSetup
    (framework : ThomasFramework T) : Prop :=
  framework.singularTwoBodyBoundaryConditionAt
      framework.singularInteraction framework.deuteronState
        framework.deuteronBindingEnergy framework.nuclearRegime ∧
    framework.singularThreeBodyBoundaryConditionAt
        framework.singularInteraction framework.variationalThreeBodyState
          framework.nuclearRegime ∧
      framework.neutronNeutronInteractionNeglectedAt
          framework.singularInteraction framework.nuclearRegime ∧
        framework.threeBodyInteractionPairwiseCompoundedAt
            framework.singularInteraction framework.nuclearRegime ∧
          framework.symmetricTwoNeutronSpatialStateAllowedAt
            framework.singularInteraction framework.nuclearRegime ∧
          framework.SourceSingularPairwiseContactAt

/-- The singular setup retains both pair contacts and no third contact datum. -/
theorem singular_pairwise_setup_retains_original_contact_boundary_equations
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup) :
    framework.SourceSingularPairwiseContactAt :=
  setup.2.2.2.2.2

/--
Equations (50)-(58) let the variational parameter approach the singular
limit and show that an algebraically least energy cannot exist.
-/
def SingularVariationalCalculation
    (framework : ThomasFramework T) : Prop :=
  framework.SingularPairwiseSetup →
    framework.SingularThreeBodyVariationalEnergiesUnboundedBelowAt
        framework.singularInteraction framework.tritonBindingObservable
          framework.nuclearRegime ∧
      framework.SingularVariationalGroundStateComparisonAt
        framework.singularInteraction framework.tritonBindingObservable
          framework.nuclearRegime ∧
      framework.SourceSingularSurfaceCorrectionAt

/-- Equations (51)-(58) produce admissible trial energies below every bound. -/
theorem singular_variational_calculation_retains_unbounded_trial_family
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.SingularThreeBodyVariationalEnergiesUnboundedBelowAt
      framework.singularInteraction framework.tritonBindingObservable
        framework.nuclearRegime :=
  (calculation setup).1

/-- Equation (50) is a separate bridge from eigenstates to trial energies. -/
theorem singular_variational_calculation_retains_ground_state_comparison
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.SingularVariationalGroundStateComparisonAt
      framework.singularInteraction framework.tritonBindingObservable
        framework.nuclearRegime :=
  (calculation setup).2.1

/-- Equations (51)-(52) retain the source's indispensable surface correction. -/
theorem singular_variational_calculation_retains_contact_surface_correction
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.SourceSingularSurfaceCorrectionAt :=
  (calculation setup).2.2

def EstablishedSingularThreeBodyCollapse
    (framework : ThomasFramework T) : Prop :=
  framework.SingularPairwiseSetup ∧
    ¬framework.algebraicallyLeastThreeBodyEnergyExistsAt
      framework.singularInteraction framework.tritonBindingObservable
        framework.nuclearRegime

theorem singular_pairwise_model_has_no_lowest_three_body_energy
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.EstablishedSingularThreeBodyCollapse := by
  obtain ⟨unbounded, comparison, _surfaceCorrection⟩ := calculation setup
  exact
    ⟨setup,
      framework.unbounded_singular_variational_energies_exclude_least_ground_state
        framework.singularInteraction framework.tritonBindingObservable
          framework.nuclearRegime unbounded comparison⟩

def PairwiseInputSufficientForStableTritonPrediction
    (framework : ThomasFramework T) : Prop :=
  framework.algebraicallyLeastThreeBodyEnergyExistsAt
    framework.singularInteraction framework.tritonBindingObservable
      framework.nuclearRegime

def selectedTritonSystem
    (framework : ThomasFramework T) : DeuteronTritonSystem T :=
  { protonCount := 1
    neutronCount := 2
    twoBodyReferenceState := framework.deuteronState
    threeBodyTrialState := framework.variationalThreeBodyState }

def toSharedPairwiseInputContext
    (framework : ThomasFramework T) :
    ThreeBodyPairwiseInputContext
      (DeuteronTritonSystem T) T.Interaction T.Observable T.Regime where
  selectedSystem := framework.selectedTritonSystem
  selectedPairwiseInput := framework.singularInteraction
  selectedObservable := framework.tritonBindingObservable
  selectedRegime := framework.nuclearRegime
  validity :=
    { validAt := fun system regime =>
        system = framework.selectedTritonSystem ∧
          regime = framework.nuclearRegime }
  pairwiseInputCalibratedAt := fun system interaction regime =>
    system = framework.selectedTritonSystem ∧
      interaction = framework.singularInteraction ∧
        regime = framework.nuclearRegime ∧
          framework.singularTwoBodyBoundaryConditionAt
            interaction framework.deuteronState
              framework.deuteronBindingEnergy regime ∧
          framework.SourceSingularPairwiseContactAt
  threeBodyConstructionUsesOnlyPairwiseInputAt :=
    fun system interaction observable regime =>
      system = framework.selectedTritonSystem ∧
        interaction = framework.singularInteraction ∧
          observable = framework.tritonBindingObservable ∧
            framework.singularThreeBodyBoundaryConditionAt
                interaction framework.variationalThreeBodyState regime ∧
              framework.neutronNeutronInteractionNeglectedAt
                  interaction regime ∧
                framework.threeBodyInteractionPairwiseCompoundedAt
                    interaction regime ∧
                  framework.symmetricTwoNeutronSpatialStateAllowedAt
                    interaction regime
  pairwiseInputSufficientForAt := fun system interaction observable regime =>
    system = framework.selectedTritonSystem ∧
      interaction = framework.singularInteraction ∧
        observable = framework.tritonBindingObservable ∧
          regime = framework.nuclearRegime ∧
            framework.PairwiseInputSufficientForStableTritonPrediction
  stableThreeBodyPredictionAt := fun system interaction observable regime =>
    system = framework.selectedTritonSystem ∧
      interaction = framework.singularInteraction ∧
        observable = framework.tritonBindingObservable ∧
          regime = framework.nuclearRegime ∧
            framework.algebraicallyLeastThreeBodyEnergyExistsAt
              interaction observable regime
  shortDistanceInstabilityAt := fun system interaction observable regime =>
    system = framework.selectedTritonSystem ∧
      interaction = framework.singularInteraction ∧
        observable = framework.tritonBindingObservable ∧
          regime = framework.nuclearRegime ∧
            ¬framework.algebraicallyLeastThreeBodyEnergyExistsAt
              interaction observable regime

def sharedPairwiseInputModel
    (framework : ThomasFramework T) :
    ThreeBodyPairwiseInputModel
      (DeuteronTritonSystem T) T.Interaction T.Observable T.Regime :=
  framework.toSharedPairwiseInputContext.selectedModel

theorem pairwise_input_model_retains_paper_semantics
    (framework : ThomasFramework T) :
    framework.toSharedPairwiseInputContext
      |>.SelectedThreeBodyPairwiseInputSemanticsAt
        framework.sharedPairwiseInputModel :=
  rfl

theorem shared_pairwise_input_model_retains_triton_system_data
    (framework : ThomasFramework T) :
    framework.sharedPairwiseInputModel.system.protonCount = 1 ∧
      framework.sharedPairwiseInputModel.system.neutronCount = 2 ∧
        framework.sharedPairwiseInputModel.system.twoBodyReferenceState =
            framework.deuteronState ∧
          framework.sharedPairwiseInputModel.system.threeBodyTrialState =
            framework.variationalThreeBodyState :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem singular_setup_realizes_shared_pairwise_setup
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup) :
    framework.toSharedPairwiseInputContext
      |>.PairwiseThreeBodySetupAt
        framework.sharedPairwiseInputModel := by
  exact
    ⟨⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, setup.1, setup.2.2.2.2.2⟩,
      ⟨rfl, rfl, rfl, setup.2.1, setup.2.2.1,
        setup.2.2.2.1, setup.2.2.2.2.1⟩⟩

theorem singular_setup_realizes_shared_selected_pairwise_setup
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup) :
    framework.toSharedPairwiseInputContext
      |>.SelectedPairwiseThreeBodySetupAt
        framework.sharedPairwiseInputModel :=
  ⟨framework.pairwise_input_model_retains_paper_semantics,
    framework.singular_setup_realizes_shared_pairwise_setup setup⟩

/--
The shared setup retains exactly the singular two-body calibration and
pairwise-only three-body construction facts needed by Thomas's variational
calculation. Replaying those facts prevents the shared instability stage from
being discharged by a cached local setup proof.
-/
theorem shared_pairwise_setup_replays_singular_setup
    (framework : ThomasFramework T)
    (sharedSetup :
      framework.toSharedPairwiseInputContext
        |>.PairwiseThreeBodySetupAt
          framework.sharedPairwiseInputModel) :
    framework.SingularPairwiseSetup := by
  rcases sharedSetup with
    ⟨_valid,
      ⟨_calibratedSystem, _calibratedInteraction, _calibratedRegime,
        twoBodyBoundary, sourceContact⟩,
      ⟨_constructionSystem, _constructionInteraction,
        _constructionObservable, threeBodyBoundary, neglected,
        compounded, symmetric⟩⟩
  exact
    ⟨twoBodyBoundary, threeBodyBoundary, neglected, compounded, symmetric,
      sourceContact⟩

/-- Shared calibration actually carries Thomas's two distinct contacts. -/
theorem shared_pairwise_setup_retains_original_singular_contact_equations
    (framework : ThomasFramework T)
    (sharedSetup :
      framework.toSharedPairwiseInputContext
        |>.PairwiseThreeBodySetupAt
          framework.sharedPairwiseInputModel) :
    framework.SourceSingularPairwiseContactAt :=
  framework.singular_pairwise_setup_retains_original_contact_boundary_equations
    (framework.shared_pairwise_setup_replays_singular_setup sharedSetup)

theorem singular_calculation_realizes_shared_instability
    (framework : ThomasFramework T)
    (calculation : framework.SingularVariationalCalculation) :
    framework.toSharedPairwiseInputContext
      |>.ShortDistanceInstabilityCalculationAt
        framework.sharedPairwiseInputModel := by
  intro sharedSetup
  have localSetup :=
    framework.shared_pairwise_setup_replays_singular_setup sharedSetup
  obtain ⟨unbounded, comparison, _surfaceCorrection⟩ := calculation localSetup
  exact
    ⟨rfl, rfl, rfl, rfl,
      framework.unbounded_singular_variational_energies_exclude_least_ground_state
        framework.singularInteraction framework.tritonBindingObservable
          framework.nuclearRegime unbounded comparison⟩

theorem pairwise_sufficiency_realizes_shared_stability_bridge
    (framework : ThomasFramework T) :
    framework.toSharedPairwiseInputContext
      |>.PairwiseSufficiencyStabilityBridgeAt
        framework.sharedPairwiseInputModel := by
  intro _setup sufficient
  exact ⟨rfl, rfl, rfl, rfl, sufficient.2.2.2.2⟩

theorem singular_instability_realizes_shared_exclusion_bridge
    (framework : ThomasFramework T) :
    framework.toSharedPairwiseInputContext
      |>.InstabilityExcludesStabilityAt
        framework.sharedPairwiseInputModel := by
  intro instability stable
  exact instability.2.2.2.2 stable.2.2.2.2

theorem singular_inputs_make_shared_pairwise_route_applicable
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.toSharedPairwiseInputContext
      |>.PairwiseInputInsufficiencyRouteApplicableAt
        framework.sharedPairwiseInputModel :=
  framework.toSharedPairwiseInputContext
    |>.setup_calculation_and_bridges_make_route_applicable
      framework.pairwise_input_model_retains_paper_semantics
      (framework.singular_setup_realizes_shared_pairwise_setup setup)
      (framework
        |>.singular_calculation_realizes_shared_instability
          calculation)
      framework.pairwise_sufficiency_realizes_shared_stability_bridge
      framework.singular_instability_realizes_shared_exclusion_bridge

/--
Thomas's typed source derivation retains the singular pairwise boundary setup
and the variational calculation showing that no algebraically least
three-body energy exists.
-/
def thomasPairwiseInputDerivationObtains
    (framework : ThomasFramework T) :
    ThomasPairwiseInputDerivation → Prop
  | .singularBoundaryVariationalCollapse =>
      framework.SingularPairwiseSetup ∧
        framework.SingularVariationalCalculation

/--
Physical Review pp. 907-909: the singular pairwise boundary conditions and
variational limit realize the ordinary structural explanation of unstable
three-body energy and pairwise-input insufficiency. No remedy or established
shared endpoint is a premise.
-/
theorem
    singular_source_inputs_realize_structural_pairwise_input_insufficiency
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.toSharedPairwiseInputContext
      |>.DirectStructuralPairwiseInputInsufficiencyExplanationAt
        framework.sharedPairwiseInputModel := by
  exact
    framework.toSharedPairwiseInputContext
      |>.applicable_route_realizes_structural_pairwise_input_insufficiency
        framework.sharedPairwiseInputModel
        (framework.singular_inputs_make_shared_pairwise_route_applicable
          setup calculation)

/--
Thomas's typed singular-boundary derivation refines the ordinary explanation
without identifying it with BHvK's later cutoff-obstruction route.
-/
theorem
    singular_source_inputs_realize_source_structural_pairwise_input_insufficiency
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.toSharedPairwiseInputContext
      |>.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
        framework.sharedPairwiseInputModel
        .singularBoundaryVariationalCollapse
        framework.thomasPairwiseInputDerivationObtains := by
  exact
    framework.toSharedPairwiseInputContext
      |>.source_derivation_and_applicable_route_realize_source_structural_pairwise_input_insufficiency
        framework.sharedPairwiseInputModel
        ThomasPairwiseInputDerivation.singularBoundaryVariationalCollapse
        framework.thomasPairwiseInputDerivationObtains
        ⟨setup, calculation⟩
        (framework.singular_inputs_make_shared_pairwise_route_applicable
          setup calculation)

theorem singular_pairwise_model_realizes_shared_input_insufficiency
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.toSharedPairwiseInputContext
      |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
        framework.sharedPairwiseInputModel := by
  have sharedSetup :=
    framework.singular_setup_realizes_shared_pairwise_setup setup
  have instability :=
    framework.singular_calculation_realizes_shared_instability calculation
      sharedSetup
  have notStable :=
    framework.singular_instability_realizes_shared_exclusion_bridge instability
  have insufficient :
      ¬framework.sharedPairwiseInputModel.pairwiseInputSufficientForAt
        framework.sharedPairwiseInputModel.system
          framework.sharedPairwiseInputModel.pairwiseInput
            framework.sharedPairwiseInputModel.observable
              framework.sharedPairwiseInputModel.regime := by
    intro sufficient
    exact notStable
      (framework.pairwise_sufficiency_realizes_shared_stability_bridge
        sharedSetup sufficient)
  exact
    ⟨framework.pairwise_input_model_retains_paper_semantics,
      sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2,
      instability, notStable, insufficient⟩

theorem established_singular_collapse_realizes_shared_input_insufficiency
    (framework : ThomasFramework T)
    (collapse : framework.EstablishedSingularThreeBodyCollapse) :
    framework.toSharedPairwiseInputContext
      |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
        framework.sharedPairwiseInputModel := by
  have sharedSetup :=
    framework.singular_setup_realizes_shared_pairwise_setup collapse.1
  have instability :
      framework.sharedPairwiseInputModel.shortDistanceInstabilityAt
        framework.sharedPairwiseInputModel.system
          framework.sharedPairwiseInputModel.pairwiseInput
            framework.sharedPairwiseInputModel.observable
              framework.sharedPairwiseInputModel.regime :=
    ⟨rfl, rfl, rfl, rfl, collapse.2⟩
  have notStable :=
    framework.singular_instability_realizes_shared_exclusion_bridge
      instability
  have insufficient :
      ¬framework.sharedPairwiseInputModel.pairwiseInputSufficientForAt
        framework.sharedPairwiseInputModel.system
          framework.sharedPairwiseInputModel.pairwiseInput
            framework.sharedPairwiseInputModel.observable
              framework.sharedPairwiseInputModel.regime := by
    intro sufficient
    exact notStable
      (framework.pairwise_sufficiency_realizes_shared_stability_bridge
        sharedSetup sufficient)
  exact
    ⟨framework.pairwise_input_model_retains_paper_semantics,
      sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2,
      instability, notStable, insufficient⟩

theorem established_shared_insufficiency_exposes_singular_source_setup
    (framework : ThomasFramework T)
    (established :
      framework.toSharedPairwiseInputContext
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          framework.sharedPairwiseInputModel) :
    framework.SingularPairwiseSetup :=
  framework.shared_pairwise_setup_replays_singular_setup
    (framework.toSharedPairwiseInputContext
      |>.established_insufficiency_exposes_setup established)

/--
Physical Review pp. 907-909: Thomas's singular pairwise boundary conditions
and variational limit jointly exhibit one direct shared model with calibrated
pairwise input, pairwise-only three-body construction, no least energy, and
therefore no stable pairwise-sufficient prediction.
-/
theorem singular_pairwise_model_exhibits_nonvacuous_shared_input_insufficiency
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.sharedPairwiseInputModel
      |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt :=
  framework.toSharedPairwiseInputContext
    |>.established_insufficiency_exhibits_nonvacuous_pairwise_input_obstruction
      (framework
        |>.singular_pairwise_model_realizes_shared_input_insufficiency
          setup calculation)

/--
The singular pairwise-only triton model has no admissible stable full model at
the selected pairwise input. This refutes substantive stable-prediction
determination without asserting a witnessed noninjective family or selecting
one of Thomas's proposed remedies.
-/
theorem singular_pairwise_model_refutes_stable_prediction_determination
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation) :
    framework.sharedPairwiseInputModel
      |>.DirectStablePredictionDeterminationFailureAt :=
  framework.sharedPairwiseInputModel
    |>.nonvacuous_pairwise_obstruction_refutes_stable_prediction_determination
      (framework
        |>.singular_pairwise_model_exhibits_nonvacuous_shared_input_insufficiency
          setup calculation)

inductive PairwiseInputTheory where
  | thomasSingularPairwiseModel

inductive PairwiseInputWorld where
  | selectedDeuteronTritonSystem

def toSharedPairwiseInputInterpretation
    (framework : ThomasFramework T) :
    ThreeBodyPairwiseInputInterpretation
      PairwiseInputTheory PairwiseInputWorld
        (DeuteronTritonSystem T) T.Interaction T.Observable T.Regime where
  theoryUsesPairwiseInputModel := fun theory model =>
    theory = .thomasSingularPairwiseModel ∧
      model.system = framework.selectedTritonSystem ∧
        model.pairwiseInput = framework.singularInteraction ∧
          model.observable = framework.tritonBindingObservable ∧
            model.regime = framework.nuclearRegime ∧
              framework.SingularPairwiseSetup
  pairwiseInputModelRepresentsWorld := fun model world =>
    model.system = framework.selectedTritonSystem ∧
      model.pairwiseInput = framework.singularInteraction ∧
        model.observable = framework.tritonBindingObservable ∧
          model.regime = framework.nuclearRegime ∧
            world = .selectedDeuteronTritonSystem ∧
              framework.ObservedTritonConstraintSetup
  theoryClaim := fun _ model claim =>
    framework.toSharedPairwiseInputContext
      |>.PairwiseInputClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedPairwiseInputContext
      |>.PairwiseInputClaimHoldsAt model claim

/--
The singular pairwise model is grounded independently of the variational
collapse calculation: Thomas first declares the singular pairwise setup on
pp. 907-908, while the observed deuteron-triton system is fixed by the
empirical setup on pp. 903 and 907.
-/
theorem thomas_model_inputs_establish_theory_model_grounding
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (observed : framework.ObservedTritonConstraintSetup) :
    framework.toSharedPairwiseInputContext
      |>.TheoryModelGroundingAt
        framework.toSharedPairwiseInputInterpretation
          .thomasSingularPairwiseModel .selectedDeuteronTritonSystem
            framework.sharedPairwiseInputModel := by
  have theoryUse :
      framework.toSharedPairwiseInputInterpretation
        |>.theoryUsesPairwiseInputModel
          .thomasSingularPairwiseModel framework.sharedPairwiseInputModel :=
    ⟨rfl, rfl, rfl, rfl, rfl, setup⟩
  have worldRepresentation :
      framework.toSharedPairwiseInputInterpretation
        |>.pairwiseInputModelRepresentsWorld
          framework.sharedPairwiseInputModel .selectedDeuteronTritonSystem :=
    ⟨rfl, rfl, rfl, rfl, rfl, observed⟩
  exact
    framework.toSharedPairwiseInputContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedPairwiseInputInterpretation
          .thomasSingularPairwiseModel .selectedDeuteronTritonSystem
              framework.sharedPairwiseInputModel
              (framework
                |>.singular_setup_realizes_shared_selected_pairwise_setup
                  setup)
                theoryUse worldRepresentation
                (fun _claim conclusion => conclusion)
                (fun _claim conclusion => conclusion)

theorem singular_pairwise_model_establishes_grounded_input_insufficiency
    (framework : ThomasFramework T)
    (setup : framework.SingularPairwiseSetup)
    (calculation : framework.SingularVariationalCalculation)
    (observed : framework.ObservedTritonConstraintSetup) :
    framework.toSharedPairwiseInputContext
      |>.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        framework.toSharedPairwiseInputInterpretation
          .thomasSingularPairwiseModel .selectedDeuteronTritonSystem
            framework.sharedPairwiseInputModel := by
  have established :=
    framework.singular_pairwise_model_realizes_shared_input_insufficiency
      setup calculation
  exact
    framework.toSharedPairwiseInputContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toSharedPairwiseInputInterpretation
          .thomasSingularPairwiseModel .selectedDeuteronTritonSystem
            framework.sharedPairwiseInputModel established
              (framework
                |>.thomas_model_inputs_establish_theory_model_grounding
                  setup observed)

theorem grounded_thomas_insufficiency_transfers_every_shared_claim
    (framework : ThomasFramework T)
    (grounded :
      framework.toSharedPairwiseInputContext
        |>.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
          framework.toSharedPairwiseInputInterpretation
            .thomasSingularPairwiseModel .selectedDeuteronTritonSystem
              framework.sharedPairwiseInputModel) :
    ∀ claim : ThreeBodyPairwiseInputClaim,
      (framework.toSharedPairwiseInputContext.toTheoryModelContext
        framework.toSharedPairwiseInputInterpretation
        |>.theoryEntails
          (ThreeBodyPairwiseInputContext.pairwiseTheoryAt
            PairwiseInputTheory.thomasSingularPairwiseModel
              framework.sharedPairwiseInputModel)
          claim ()) ∧
        (framework.toSharedPairwiseInputContext.toTheoryModelContext
          framework.toSharedPairwiseInputInterpretation
          |>.trueIn
            (ThreeBodyPairwiseInputContext.pairwiseWorldAt
              PairwiseInputWorld.selectedDeuteronTritonSystem
                framework.sharedPairwiseInputModel)
            claim ()) :=
  framework.toSharedPairwiseInputContext
    |>.grounded_insufficiency_transfers_all_claims_to_theory_and_world
      grounded

def RangeEstimateQualification
    (framework : ThomasFramework T) : Prop :=
  ¬framework.numericalRangeEstimateControlledAt
    framework.finiteRangeInteraction framework.inferredLowerRangeBound
      framework.nuclearRegime

def QualitativeRangeConstraintWithUncontrolledEstimate
    (framework : ThomasFramework T) : Prop :=
  framework.finiteRangeLowerBoundRequiredAt
      framework.finiteRangeInteraction framework.inferredLowerRangeBound
        framework.nuclearRegime ∧
    framework.RangeEstimateQualification

theorem qualitative_range_constraint_with_uncontrolled_estimate
    (framework : ThomasFramework T)
    (lowerBound :
      framework.finiteRangeLowerBoundRequiredAt
        framework.finiteRangeInteraction framework.inferredLowerRangeBound
          framework.nuclearRegime)
    (qualification : framework.RangeEstimateQualification) :
    framework.QualitativeRangeConstraintWithUncontrolledEstimate :=
  ⟨lowerBound, qualification⟩

/--
Thomas's note added in proof does not use the word "Majorana" as a bare
license.  It requires both the exchange-type interaction and the stated
symmetry of the variational state wherever that interaction is nonzero.
-/
def MajoranaNoteAddedSetup
    (framework : ThomasFramework T) : Prop :=
  framework.majoranaExchangeInteractionAt
      framework.finiteRangeInteraction framework.nuclearRegime ∧
    framework.trialStateSymmetricWhereInteractionNonzeroAt
      framework.variationalThreeBodyState framework.finiteRangeInteraction
        framework.nuclearRegime

def MajoranaNoteAddedCalculation
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedFiniteRangeCollapse →
    framework.MajoranaNoteAddedSetup →
      framework.majoranaExchangeLeavesCollapseArgumentUnchangedAt
        framework.finiteRangeInteraction framework.nuclearRegime

def EstablishedMajoranaNoteAddedQualification
    (framework : ThomasFramework T) : Prop :=
  framework.EstablishedFiniteRangeCollapse ∧
    framework.MajoranaNoteAddedSetup ∧
      framework.majoranaExchangeLeavesCollapseArgumentUnchangedAt
        framework.finiteRangeInteraction framework.nuclearRegime

theorem majorana_exchange_and_support_symmetry_preserve_collapse_argument
    (framework : ThomasFramework T)
    (collapse : framework.EstablishedFiniteRangeCollapse)
    (setup : framework.MajoranaNoteAddedSetup)
    (calculation : framework.MajoranaNoteAddedCalculation) :
    framework.EstablishedMajoranaNoteAddedQualification :=
  ⟨collapse, setup, calculation collapse setup⟩

theorem established_majorana_note_retains_support_symmetry_reason
    (framework : ThomasFramework T)
    (qualification : framework.EstablishedMajoranaNoteAddedQualification) :
    framework.trialStateSymmetricWhereInteractionNonzeroAt
      framework.variationalThreeBodyState framework.finiteRangeInteraction
        framework.nuclearRegime :=
  qualification.2.1.2

theorem qualitative_range_constraint_survives_uncontrolled_numerical_bound
    (framework : ThomasFramework T)
    (constraint : framework.EstablishedObservedRangeConstraint)
    (_qualification : framework.RangeEstimateQualification) :
    framework.finiteRangeLowerBoundRequiredAt
      framework.finiteRangeInteraction framework.inferredLowerRangeBound
        framework.nuclearRegime :=
  constraint.2.2

namespace Countermodels

noncomputable def sourceNormalizationAmplitude : Real :=
  Real.sqrt (1 / (2 * Real.pi))

/-- A finite attractive neutron-proton potential with the printed scales. -/
noncomputable def originalFiniteRangeWitness :
    ThomasFiniteRangeSourceReadout where
  planckConstantValue := 2 * Real.pi
  nucleonMassValue := 1
  interactionRangeValue := 1
  inverseDeuteronLengthValue := 1
  deuteronEnergyValue := -1
  radialNormalizationAmplitudeValue := sourceNormalizationAmplitude
  radialNormalizationIntegralValue := 1 / (4 * Real.pi)
  radialWaveFunctionAt := fun radius =>
    sourceNormalizationAmplitude * Real.exp (-radius) / radius
  neutronProtonPotentialAt := fun radius =>
    if 0 < radius ∧ radius < 1 then -1 else 0
  selectedTwoBodyRadiusValue := 2
  firstTwoBodyLaplacianValue :=
    sourceNormalizationAmplitude * Real.exp (-2) / 2
  secondTwoBodyLaplacianValue :=
    sourceNormalizationAmplitude * Real.exp (-2) / 2
  firstNeutronProtonSeparationValue := 2
  secondNeutronProtonSeparationValue := 2
  threeBodyWaveFunctionValue := 1
  firstRelativeLaplacianValue := 1
  mixedRelativeDerivativeValue := 2
  secondRelativeLaplacianValue := 7
  threeBodyEnergyValue := -10
  neutronNeutronPotentialValue := 0

theorem finite_range_witness_realizes_original_neutron_proton_equations :
    originalFiniteRangeWitness.FiniteRangePairwiseEquationsAt := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have amplitudePositive : 0 < sourceNormalizationAmplitude := by
    unfold sourceNormalizationAmplitude
    positivity
  unfold ThomasFiniteRangeSourceReadout.FiniteRangePairwiseEquationsAt
  dsimp [originalFiniteRangeWitness]
  refine
    ⟨by positivity, by norm_num, by norm_num, by norm_num, amplitudePositive,
      by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, rfl, ?_⟩
  · intro radius positive below
    simp [positive, below]
  · intro radius above
    have notInside : ¬(0 < radius ∧ radius < (1 : Real)) := by
      intro inside
      linarith
    simp [notInside]
  · intro radius _above
    simp
  · field_simp
  · field_simp
    ring
  · norm_num
    field_simp
    ring
  · norm_num
    field_simp
    ring

/-- One common deuteron datum admits independently chosen double contacts. -/
noncomputable def originalSingularContactWitness
    (doubleContactAmplitude threeBodyEnergy : Real) :
    ThomasSingularContactSourceReadout where
  planckConstantValue := 2 * Real.pi
  nucleonMassValue := 1
  inverseDeuteronLengthValue := 1
  deuteronEnergyValue := -1
  radialNormalizationAmplitudeValue := sourceNormalizationAmplitude
  radialNormalizationIntegralValue := 1 / (4 * Real.pi)
  radialWaveFunctionAt := fun radius =>
    sourceNormalizationAmplitude * Real.exp (-radius) / radius
  selectedTwoBodyRadiusValue := 2
  firstTwoBodyLaplacianValue :=
    sourceNormalizationAmplitude * Real.exp (-2) / 2
  secondTwoBodyLaplacianValue :=
    sourceNormalizationAmplitude * Real.exp (-2) / 2
  firstNeutronProtonSeparationValue := 2
  secondNeutronProtonSeparationValue := 2
  threeBodyWaveFunctionAt := fun first second =>
    doubleContactAmplitude * (1 / first - 1) * (1 / second - 1)
  firstSpectatorAmplitudeAt := fun first =>
    doubleContactAmplitude * (1 / first - 1)
  secondSpectatorAmplitudeAt := fun second =>
    doubleContactAmplitude * (1 / second - 1)
  doubleContactAmplitudeValue := doubleContactAmplitude
  independentTripleContactConditionValue := none
  firstRelativeLaplacianValue := 1
  mixedRelativeDerivativeValue := 2
  secondRelativeLaplacianValue :=
    -(threeBodyEnergy * (doubleContactAmplitude / 4)) - 3
  threeBodyEnergyValue := threeBodyEnergy

theorem singular_witness_realizes_both_contact_boundaries_without_third_datum
    (doubleContactAmplitude threeBodyEnergy : Real)
    (negativeEnergy : threeBodyEnergy < 0) :
    (originalSingularContactWitness doubleContactAmplitude threeBodyEnergy)
      |>.SingularPairwiseContactEquationsAt := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have amplitudePositive : 0 < sourceNormalizationAmplitude := by
    unfold sourceNormalizationAmplitude
    positivity
  have amplitudeSquare :
      sourceNormalizationAmplitude ^ 2 = 1 / (2 * Real.pi) := by
    unfold sourceNormalizationAmplitude
    exact Real.sq_sqrt (by positivity)
  unfold ThomasSingularContactSourceReadout.SingularPairwiseContactEquationsAt
  dsimp [originalSingularContactWitness]
  refine
    ⟨by positivity, by norm_num, by norm_num, amplitudePositive,
      by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_,
      by norm_num, by norm_num, ?_, rfl, negativeEnergy, ?_⟩
  · intro radius _positive
    simp
  · simpa using
      ThomasSingularContactSourceReadout.exponential_radial_wave_has_original_contact_boundary
        sourceNormalizationAmplitude 1
  · field_simp
  · rw [amplitudeSquare]
    field_simp
    norm_num
  · field_simp
    ring
  · norm_num
    field_simp
    ring
  · intro first _positive
    have cancellation :
        (fun second : Real =>
          doubleContactAmplitude * (1 / first - 1) * (1 / second - 1) -
            doubleContactAmplitude * (1 / first - 1) * (1 / second - 1)) =
          fun _ => 0 := by
      funext second
      ring
    rw [cancellation]
    exact tendsto_const_nhds
  · intro second _positive
    have cancellation :
        (fun first : Real =>
          doubleContactAmplitude * (1 / first - 1) * (1 / second - 1) -
            doubleContactAmplitude * (1 / second - 1) * (1 / first - 1)) =
          fun _ => 0 := by
      funext first
      ring
    rw [cancellation]
    exact tendsto_const_nhds
  · ring
  · field_simp
    ring

noncomputable def originalSingularSurfaceWitness :
    ThomasSingularSurfaceSourceReadout where
  planckConstantValue := 2 * Real.pi
  nucleonMassValue := 1
  bulkNumeratorValue := -5
  firstContactSurfaceValue := -3
  secondContactSurfaceValue := -3
  outerMatchingSurfaceValue := 1
  correctedNumeratorValue := -10
  trialNormalizationValue := 1
  correctedTrialEnergyValue := -10
  naiveGradientQuadraticIntegralConverges := false

theorem singular_surface_witness_realizes_corrected_variational_form :
    originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold ThomasSingularSurfaceSourceReadout.SurfaceCorrectedSingularVariationalFormAt
  dsimp [originalSingularSurfaceWitness]
  refine ⟨by positivity, by norm_num, by norm_num, rfl, by norm_num, ?_⟩
  field_simp
  ring

noncomputable def exteriorAttractionViolatesFiniteSupport :
    ThomasFiniteRangeSourceReadout :=
  { originalFiniteRangeWitness with neutronProtonPotentialAt := fun _ => -1 }

theorem finite_range_source_equation_excludes_attraction_outside_its_range :
    originalFiniteRangeWitness.FiniteRangePairwiseEquationsAt ∧
      ¬exteriorAttractionViolatesFiniteSupport.FiniteRangePairwiseEquationsAt := by
  refine ⟨finite_range_witness_realizes_original_neutron_proton_equations, ?_⟩
  intro source
  rcases source with ⟨_, _, _, _, _, _, _, exterior, _⟩
  have outside := exterior 2 (by norm_num [exteriorAttractionViolatesFiniteSupport,
    originalFiniteRangeWitness])
  norm_num [exteriorAttractionViolatesFiniteSupport] at outside

noncomputable def exteriorWaveWithoutRadialDecayFactor :
    ThomasFiniteRangeSourceReadout :=
  { originalFiniteRangeWitness with
    radialWaveFunctionAt := fun radius =>
      sourceNormalizationAmplitude * Real.exp (-radius) }

theorem finite_range_exterior_wave_requires_the_inverse_radius_factor :
    originalFiniteRangeWitness.FiniteRangePairwiseEquationsAt ∧
      ¬exteriorWaveWithoutRadialDecayFactor.FiniteRangePairwiseEquationsAt := by
  refine ⟨finite_range_witness_realizes_original_neutron_proton_equations, ?_⟩
  intro source
  rcases source with ⟨_, _, _, _, _, _, _, _, exteriorWave, _⟩
  have outside := exteriorWave 2 (by
    norm_num [exteriorWaveWithoutRadialDecayFactor, originalFiniteRangeWitness])
  have amplitudePositive : 0 < sourceNormalizationAmplitude := by
    unfold sourceNormalizationAmplitude
    positivity
  have wavePositive := mul_pos amplitudePositive (Real.exp_pos (-2))
  dsimp [exteriorWaveWithoutRadialDecayFactor, originalFiniteRangeWitness]
    at outside
  nlinarith

noncomputable def firstSelectedSingularContactWitness :
    ThomasSingularContactSourceReadout :=
  originalSingularContactWitness 4 (-10)

noncomputable def secondSelectedSingularContactWitness :
    ThomasSingularContactSourceReadout :=
  originalSingularContactWitness 8 (-5)

def HasPositiveDeuteronContactDataAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  0 < readout.inverseDeuteronLengthValue ∧
    0 < readout.radialNormalizationAmplitudeValue

def HasPrintedDeuteronNormalizationAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  4 * Real.pi * readout.radialNormalizationAmplitudeValue ^ 2 =
    2 * readout.inverseDeuteronLengthValue

noncomputable def wrongDeuteronContactNormalizationWitness :
    ThomasSingularContactSourceReadout :=
  { firstSelectedSingularContactWitness with
    radialNormalizationAmplitudeValue := 1 }

theorem positive_deuteron_contact_data_do_not_supply_printed_normalization :
    HasPositiveDeuteronContactDataAt
        wrongDeuteronContactNormalizationWitness ∧
      ¬HasPrintedDeuteronNormalizationAt
        wrongDeuteronContactNormalizationWitness := by
  constructor
  · norm_num [HasPositiveDeuteronContactDataAt,
      wrongDeuteronContactNormalizationWitness,
      firstSelectedSingularContactWitness, originalSingularContactWitness]
  · intro normalized
    dsimp [HasPrintedDeuteronNormalizationAt,
      wrongDeuteronContactNormalizationWitness,
      firstSelectedSingularContactWitness, originalSingularContactWitness]
      at normalized
    nlinarith [Real.pi_gt_three]

def ShiftedInverseLengthContactBoundaryAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  Filter.Tendsto
    (fun radius : Real =>
      readout.radialWaveFunctionAt radius -
        readout.radialNormalizationAmplitudeValue *
          (1 / radius - (readout.inverseDeuteronLengthValue + 1)))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem zero_range_deuteron_boundary_fixes_its_inverse_length :
    firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      ¬ShiftedInverseLengthContactBoundaryAt
        firstSelectedSingularContactWitness := by
  have source :=
    singular_witness_realizes_both_contact_boundaries_without_third_datum
      4 (-10) (by norm_num)
  refine ⟨source, ?_⟩
  intro shifted
  rcases source with ⟨_, _, _, amplitudePositive, _, _, originalBoundary, _⟩
  have shiftedIdentity :
      (fun radius : Real =>
        firstSelectedSingularContactWitness.radialWaveFunctionAt radius -
          firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue *
            (1 / radius -
              (firstSelectedSingularContactWitness.inverseDeuteronLengthValue +
                1))) =
        (fun radius : Real =>
          (firstSelectedSingularContactWitness.radialWaveFunctionAt radius -
            firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue *
              (1 / radius -
                firstSelectedSingularContactWitness.inverseDeuteronLengthValue)) +
            firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue) := by
    funext radius
    ring
  have actualLimit :
      Filter.Tendsto
        (fun radius : Real =>
          firstSelectedSingularContactWitness.radialWaveFunctionAt radius -
            firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue *
              (1 / radius -
                (firstSelectedSingularContactWitness.inverseDeuteronLengthValue +
                  1)))
        (nhdsWithin 0 (Set.Ioi 0))
          (nhds firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue) := by
    rw [shiftedIdentity]
    simpa using
      originalBoundary.add_const
        firstSelectedSingularContactWitness.radialNormalizationAmplitudeValue
  have impossible := tendsto_nhds_unique actualLimit shifted
  exact (ne_of_gt amplitudePositive) impossible

def FirstSelectedNeutronProtonContactAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  readout.threeBodyWaveFunctionAt
      readout.firstNeutronProtonSeparationValue
      readout.secondNeutronProtonSeparationValue =
    readout.firstSpectatorAmplitudeAt
        readout.firstNeutronProtonSeparationValue *
      (1 / readout.secondNeutronProtonSeparationValue -
        readout.inverseDeuteronLengthValue)

def SecondSelectedNeutronProtonContactAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  readout.threeBodyWaveFunctionAt
      readout.firstNeutronProtonSeparationValue
      readout.secondNeutronProtonSeparationValue =
    readout.secondSpectatorAmplitudeAt
        readout.secondNeutronProtonSeparationValue *
      (1 / readout.firstNeutronProtonSeparationValue -
        readout.inverseDeuteronLengthValue)

noncomputable def missingSecondNeutronProtonContactWitness :
    ThomasSingularContactSourceReadout :=
  { firstSelectedSingularContactWitness with
    secondSpectatorAmplitudeAt := fun _ => 0 }

theorem one_neutron_proton_contact_does_not_supply_the_second_contact :
    FirstSelectedNeutronProtonContactAt
        missingSecondNeutronProtonContactWitness ∧
      ¬SecondSelectedNeutronProtonContactAt
        missingSecondNeutronProtonContactWitness := by
  have nonzero : (1 : Real) ≠ 0 := by norm_num
  norm_num [FirstSelectedNeutronProtonContactAt,
    SecondSelectedNeutronProtonContactAt,
    missingSecondNeutronProtonContactWitness,
    firstSelectedSingularContactWitness, originalSingularContactWitness]
  exact nonzero

def HasIndependentTripleContactConditionAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  ∃ condition,
    readout.independentTripleContactConditionValue = some condition

theorem two_original_pair_contacts_do_not_supply_a_triple_contact_condition :
    firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      ¬HasIndependentTripleContactConditionAt
        firstSelectedSingularContactWitness := by
  refine
    ⟨singular_witness_realizes_both_contact_boundaries_without_third_datum
      4 (-10) (by norm_num), ?_⟩
  rintro ⟨condition, imposed⟩
  change none = some condition at imposed
  cases imposed

def SameDeuteronContactCalibrationAt
    (first second : ThomasSingularContactSourceReadout) : Prop :=
  first.planckConstantValue = second.planckConstantValue ∧
    first.nucleonMassValue = second.nucleonMassValue ∧
    first.inverseDeuteronLengthValue = second.inverseDeuteronLengthValue ∧
    first.deuteronEnergyValue = second.deuteronEnergyValue ∧
    first.radialNormalizationAmplitudeValue =
      second.radialNormalizationAmplitudeValue ∧
    first.radialWaveFunctionAt = second.radialWaveFunctionAt

def SameDoubleContactAmplitudeAt
    (first second : ThomasSingularContactSourceReadout) : Prop :=
  first.doubleContactAmplitudeValue = second.doubleContactAmplitudeValue

def SameThreeBodyEnergyPredictionAt
    (first second : ThomasSingularContactSourceReadout) : Prop :=
  first.threeBodyEnergyValue = second.threeBodyEnergyValue

theorem calibrated_pair_contacts_do_not_determine_double_contact_amplitude :
    (firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      secondSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      SameDeuteronContactCalibrationAt
        firstSelectedSingularContactWitness
          secondSelectedSingularContactWitness) ∧
      ¬SameDoubleContactAmplitudeAt
        firstSelectedSingularContactWitness
          secondSelectedSingularContactWitness := by
  refine
    ⟨⟨singular_witness_realizes_both_contact_boundaries_without_third_datum
        4 (-10) (by norm_num),
      singular_witness_realizes_both_contact_boundaries_without_third_datum
        8 (-5) (by norm_num), ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · norm_num [SameDoubleContactAmplitudeAt,
      firstSelectedSingularContactWitness, secondSelectedSingularContactWitness,
      originalSingularContactWitness]

theorem calibrated_pair_contacts_do_not_determine_three_body_energy :
    (firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      secondSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      SameDeuteronContactCalibrationAt
        firstSelectedSingularContactWitness
          secondSelectedSingularContactWitness) ∧
      ¬SameThreeBodyEnergyPredictionAt
        firstSelectedSingularContactWitness
          secondSelectedSingularContactWitness := by
  refine ⟨calibrated_pair_contacts_do_not_determine_double_contact_amplitude.1,
    ?_⟩
  norm_num [SameThreeBodyEnergyPredictionAt,
    firstSelectedSingularContactWitness, secondSelectedSingularContactWitness,
    originalSingularContactWitness]

def OmitsMixedThreeBodyKineticDerivativeAt
    (readout : ThomasSingularContactSourceReadout) : Prop :=
  -(readout.planckConstantValue ^ 2 /
      (4 * Real.pi ^ 2 * readout.nucleonMassValue)) *
      (readout.firstRelativeLaplacianValue +
        readout.secondRelativeLaplacianValue) -
    readout.threeBodyEnergyValue *
      readout.threeBodyWaveFunctionAt
        readout.firstNeutronProtonSeparationValue
          readout.secondNeutronProtonSeparationValue = 0

theorem singular_three_body_equation_requires_the_mixed_kinetic_derivative :
    firstSelectedSingularContactWitness.SingularPairwiseContactEquationsAt ∧
      ¬OmitsMixedThreeBodyKineticDerivativeAt
        firstSelectedSingularContactWitness := by
  refine
    ⟨singular_witness_realizes_both_contact_boundaries_without_third_datum
      4 (-10) (by norm_num), ?_⟩
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  intro noMixed
  dsimp [OmitsMixedThreeBodyKineticDerivativeAt,
    firstSelectedSingularContactWitness, originalSingularContactWitness]
    at noMixed
  field_simp at noMixed
  nlinarith

def UsesConvergentUncorrectedGradientQuadraticFormAt
    (readout : ThomasSingularSurfaceSourceReadout) : Prop :=
  readout.naiveGradientQuadraticIntegralConverges = true

def OmitsEveryContactSurfaceContributionAt
    (readout : ThomasSingularSurfaceSourceReadout) : Prop :=
  readout.correctedNumeratorValue = readout.bulkNumeratorValue

def OmitsSecondContactSurfaceContributionAt
    (readout : ThomasSingularSurfaceSourceReadout) : Prop :=
  readout.correctedNumeratorValue =
    readout.bulkNumeratorValue + readout.firstContactSurfaceValue +
      readout.outerMatchingSurfaceValue

theorem singular_surface_correction_does_not_make_naive_gradient_form_converge :
    originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt ∧
      ¬UsesConvergentUncorrectedGradientQuadraticFormAt
        originalSingularSurfaceWitness := by
  exact
    ⟨singular_surface_witness_realizes_corrected_variational_form,
      by
        intro convergent
        change false = true at convergent
        cases convergent⟩

theorem singular_surface_correction_cannot_be_omitted :
    originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt ∧
      ¬OmitsEveryContactSurfaceContributionAt
        originalSingularSurfaceWitness := by
  refine ⟨singular_surface_witness_realizes_corrected_variational_form, ?_⟩
  norm_num [OmitsEveryContactSurfaceContributionAt,
    originalSingularSurfaceWitness]

theorem one_contact_surface_does_not_replace_both_contact_surfaces :
    originalSingularSurfaceWitness.SurfaceCorrectedSingularVariationalFormAt ∧
      ¬OmitsSecondContactSurfaceContributionAt
        originalSingularSurfaceWitness := by
  refine ⟨singular_surface_witness_realizes_corrected_variational_form, ?_⟩
  norm_num [OmitsSecondContactSurfaceContributionAt,
    originalSingularSurfaceWitness]

noncomputable def calibrationWithoutThreeBodyControl : ThomasFramework
    { Range := Unit, Interaction := Unit, State := Unit, Energy := Unit,
      Observable := Unit, Regime := Unit } where
  finiteRangeInteraction := ()
  singularInteraction := ()
  selectedFiniteRange := ()
  inferredLowerRangeBound := ()
  deuteronState := ()
  variationalThreeBodyState := ()
  deuteronBindingEnergy := ()
  observedTritonBindingEnergy := ()
  tritonBindingObservable := ()
  nuclearRegime := ()
  rangeValueAt := fun _ => 1
  bindingMagnitudeValueAt := fun _ => 1
  threeBodyEnergyValueAt := fun _ => 0
  inverseDeuteronLengthValue := 1
  trialEpsilonValue := 0
  kineticBoundConstantValue := 0
  trialOuterLengthValueAt := fun _ => 0
  trialMuValueAt := fun _ => 0
  asymptoticCorrectionValueAt := fun _ => 0
  asymptoticCorrectionIsOrderEpsilonAt := fun _ => True
  dimensionlessParameterSmallAt := fun _ => True
  finiteRangeSourceReadout := originalFiniteRangeWitness
  singularContactSourceReadout := originalSingularContactWitness 4 (-10)
  singularSurfaceSourceReadout := originalSingularSurfaceWitness
  rangeBelow := fun _ _ => False
  bindingExceeds := fun _ _ => False
  finiteRangeInteractionSupportedWithinAt := fun _ _ _ => True
  deuteronEquationSolvedAt := fun _ _ _ _ => True
  deuteronStateNormalizedAt := fun _ _ => True
  deuteronKineticIntegralBoundAt := fun _ _ _ => True
  rangeFamilyPreservesDeuteronDatumAt := fun _ _ _ _ => True
  neutronNeutronInteractionNeglectedAt := fun _ _ => True
  threeBodyInteractionPairwiseCompoundedAt := fun _ _ => True
  symmetricTwoNeutronSpatialStateAllowedAt := fun _ _ => True
  rangeAdmissibleAt := fun _ _ => False
  variationalStateAdmissibleAt := fun _ _ _ _ => False
  threeBodyBindingPredictedAt := fun _ _ _ _ _ => False
  observedTritonBindingAt := fun _ _ _ => (0 : Real) < 1
  finiteRangeLowerBoundRequiredAt := fun _ _ _ => False
  interactionConfinedFarBelowNuclearScaleAt := fun _ _ => True
  nonnegligibleNeutronNeutronRepulsionAt := fun _ => False
  twoNeutronSpatialSymmetryProhibitedAt := fun _ => False
  singularTwoBodyBoundaryConditionAt := fun _ _ _ _ => True
  singularThreeBodyBoundaryConditionAt := fun _ _ _ => True
  singularThreeBodyEigenstateAdmissibleAt := fun _ _ _ _ _ => True
  singularThreeBodyTrialEnergyAdmissibleAt := fun _ _ _ _ _ => False
  numericalRangeEstimateControlledAt := fun _ _ _ => False
  majoranaExchangeInteractionAt := fun _ _ => (1 : Real) ≠ 0
  trialStateSymmetricWhereInteractionNonzeroAt :=
    fun _ _ _ => (1 : Real) = -1
  majoranaExchangeLeavesCollapseArgumentUnchangedAt :=
    fun _ _ => (1 : Real) = 0

theorem deuteron_calibration_does_not_supply_three_body_collapse :
    calibrationWithoutThreeBodyControl.FiniteRangePairwiseSetup ∧
      ¬(calibrationWithoutThreeBodyControl
        |>.ArbitrarilyDeepThreeBodyBinding) := by
  have source :
      calibrationWithoutThreeBodyControl.SourceFiniteRangePairwiseAt := by
    exact
      ⟨finite_range_witness_realizes_original_neutron_proton_equations,
        rfl, rfl, rfl⟩
  refine
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, source⟩,
      ?_⟩
  intro collapse
  rcases collapse () with
    ⟨range, trial, energy, rangeAdmissible, _⟩
  exact rangeAdmissible

structure ReducedEquationThirtySixModel where
  range : Real
  inverseLength : Real
  epsilon : Real
  kineticConstant : Real
  deuteronBindingMagnitude : Real
  predictedBindingMagnitude : Real
  correction : Real

def hasNamedFiniteRangeCollapse
    (model : ReducedEquationThirtySixModel) : Prop :=
  0 < model.range ∧
    0 < model.inverseLength ∧
      0 < model.epsilon ∧
        model.epsilon < 1 ∧
          0 < model.kineticConstant ∧
            0 < model.deuteronBindingMagnitude ∧
              0 < 1 + model.correction

def realizesPrintedEquationThirtySix
    (model : ReducedEquationThirtySixModel) : Prop :=
  0 < model.range ∧
    0 < model.inverseLength ∧
      0 < model.epsilon ∧
        model.epsilon < 1 ∧
          0 < model.kineticConstant ∧
            0 < model.deuteronBindingMagnitude ∧
              0 < 1 + model.correction ∧
                model.predictedBindingMagnitude /
                    model.deuteronBindingMagnitude >
                  ((((8 : Real) / 5) /
                      (model.range ^ 2 * model.inverseLength ^ 2)) *
                      Real.exp
                        (-(2 /
                          (model.kineticConstant * model.epsilon ^ 2))) /
                        (model.kineticConstant ^ 3 * model.epsilon ^ 4)) *
                    (1 + model.correction)

noncomputable def wrongPrintedEquationThirtySixModel :
    ReducedEquationThirtySixModel where
  range := 1
  inverseLength := 1
  epsilon := 1 / 2
  kineticConstant := 1
  deuteronBindingMagnitude := 1
  predictedBindingMagnitude := 0
  correction := 0

theorem named_finite_range_collapse_does_not_supply_printed_equation_thirty_six :
    hasNamedFiniteRangeCollapse wrongPrintedEquationThirtySixModel ∧
      ¬realizesPrintedEquationThirtySix wrongPrintedEquationThirtySixModel := by
  constructor
  · norm_num [hasNamedFiniteRangeCollapse,
      wrongPrintedEquationThirtySixModel]
  · intro formula
    norm_num [realizesPrintedEquationThirtySix,
      wrongPrintedEquationThirtySixModel] at formula
    have rhsPositive :
        0 < (8 / 5 : Real) * Real.exp (-(8 : Real)) / (1 / 16 : Real) := by
      positivity
    exact (not_lt_of_ge rhsPositive.le) formula

/-- Eigenstate and trial-energy domains must not be silently identified. -/
structure ReducedSingularEnergyFamily where
  eigenenergyAdmissibleAt : Real → Prop
  trialEnergyAdmissibleAt : Real → Prop

def ReducedSingularEnergyFamily.HasAlgebraicallyLeastEigenenergy
    (readout : ReducedSingularEnergyFamily) : Prop :=
  ∃ groundEnergy,
    readout.eigenenergyAdmissibleAt groundEnergy ∧
      ∀ candidate,
        readout.eigenenergyAdmissibleAt candidate →
          groundEnergy ≤ candidate

def ReducedSingularEnergyFamily.HasUnboundedBelowTrialEnergies
    (readout : ReducedSingularEnergyFamily) : Prop :=
  ∀ lowerBound : Real,
    ∃ trialEnergy,
      readout.trialEnergyAdmissibleAt trialEnergy ∧ trialEnergy < lowerBound

def ReducedSingularEnergyFamily.HasVariationalGroundStateComparison
    (readout : ReducedSingularEnergyFamily) : Prop :=
  ∀ groundEnergy,
    readout.eigenenergyAdmissibleAt groundEnergy →
      (∀ candidate,
        readout.eigenenergyAdmissibleAt candidate →
          groundEnergy ≤ candidate) →
        ∀ trialEnergy,
          readout.trialEnergyAdmissibleAt trialEnergy →
            groundEnergy ≤ trialEnergy

def positiveSpectrumWithoutLowestEnergy : ReducedSingularEnergyFamily where
  eigenenergyAdmissibleAt := fun energy => 0 < energy
  trialEnergyAdmissibleAt := fun energy => 0 < energy

theorem no_lowest_eigenenergy_does_not_imply_unbounded_trial_family :
    ¬positiveSpectrumWithoutLowestEnergy.HasAlgebraicallyLeastEigenenergy ∧
      ¬positiveSpectrumWithoutLowestEnergy.HasUnboundedBelowTrialEnergies := by
  constructor
  · rintro ⟨groundEnergy, positive, least⟩
    change 0 < groundEnergy at positive
    have halfPositive : 0 < groundEnergy / 2 := half_pos positive
    have below : groundEnergy / 2 < groundEnergy := half_lt_self positive
    exact (not_le_of_gt below) (least (groundEnergy / 2) halfPositive)
  · intro unbounded
    obtain ⟨trialEnergy, positive, negative⟩ := unbounded 0
    change 0 < trialEnergy at positive
    exact (not_lt_of_ge (le_of_lt positive)) negative

def unboundedTrialFamilyWithUncoupledGroundState :
    ReducedSingularEnergyFamily where
  eigenenergyAdmissibleAt := fun energy => energy = 0
  trialEnergyAdmissibleAt := fun _ => True

theorem
    unbounded_trial_family_does_not_supply_variational_ground_state_comparison :
    ReducedSingularEnergyFamily.HasUnboundedBelowTrialEnergies
        unboundedTrialFamilyWithUncoupledGroundState ∧
      ReducedSingularEnergyFamily.HasAlgebraicallyLeastEigenenergy
          unboundedTrialFamilyWithUncoupledGroundState ∧
        ¬ReducedSingularEnergyFamily.HasVariationalGroundStateComparison
          unboundedTrialFamilyWithUncoupledGroundState := by
  refine ⟨?_, ?_, ?_⟩
  · intro lowerBound
    exact ⟨lowerBound - 1, trivial, sub_lt_self lowerBound zero_lt_one⟩
  · refine ⟨0, rfl, ?_⟩
    intro candidate admissible
    change candidate = 0 at admissible
    simp [admissible]
  · intro comparison
    have contradiction := comparison 0 (by rfl) (by
      intro candidate admissible
      change candidate = 0 at admissible
      simp [admissible]) (-1) (by trivial)
    norm_num at contradiction

theorem observed_constraint_does_not_select_one_thomas_alternative :
    calibrationWithoutThreeBodyControl.ObservedTritonConstraintSetup ∧
      ¬calibrationWithoutThreeBodyControl.ThomasPhysicalAlternatives := by
  constructor
  · norm_num [ObservedTritonConstraintSetup,
      calibrationWithoutThreeBodyControl]
  · simp [ThomasPhysicalAlternatives, calibrationWithoutThreeBodyControl]

noncomputable def thomasAlternativesWithoutSelectionReadout :
    PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout Unit Unit Unit Unit where
  system := ()
  pairwiseInput := ()
  observable := ()
  regime := ()
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue := 1
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 3
  finiteRangeRevisionCount := 1
  repulsiveInteractionRevisionCount := 1
  symmetryRevisionCount := 1
  runningCountertermCount := 0
  selectedRemedyCount := 0
  firstCutoffValue := 1
  secondCutoffValue := 2
  firstPredictionValue := 0
  secondPredictionValue := 1
  remedyResidualValue := 1

/--
Thomas's calibrated pairwise obstruction admits finite range, neutron-neutron
repulsion, or a symmetry restriction as distinct revisions; the observed
constraint alone does not select one of them.
-/
theorem thomas_realizes_shared_three_body_remedy_boundary :
    thomasAlternativesWithoutSelectionReadout.HasCalibratedPairwiseObstructionAt ∧
      thomasAlternativesWithoutSelectionReadout.HasCandidateRemediesAt ∧
        calibrationWithoutThreeBodyControl.ObservedTritonConstraintSetup ∧
          ¬thomasAlternativesWithoutSelectionReadout.HasUniqueSelectedRemedyAt ∧
            ¬calibrationWithoutThreeBodyControl.ThomasPhysicalAlternatives := by
  refine ⟨?_, ?_,
    observed_constraint_does_not_select_one_thomas_alternative.1,
    ?_,
    observed_constraint_does_not_select_one_thomas_alternative.2⟩
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      thomasAlternativesWithoutSelectionReadout]
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCandidateRemediesAt,
      PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      thomasAlternativesWithoutSelectionReadout]
  · norm_num [PhysicsLogic.Framework.ThreeBodyRemedyBoundaryReadout.HasUniqueSelectedRemedyAt,
      thomasAlternativesWithoutSelectionReadout]

theorem majorana_exchange_type_without_support_symmetry_does_not_preserve_argument :
    calibrationWithoutThreeBodyControl.majoranaExchangeInteractionAt
        calibrationWithoutThreeBodyControl.finiteRangeInteraction
          calibrationWithoutThreeBodyControl.nuclearRegime ∧
      ¬calibrationWithoutThreeBodyControl.MajoranaNoteAddedSetup ∧
        ¬(calibrationWithoutThreeBodyControl
          |>.majoranaExchangeLeavesCollapseArgumentUnchangedAt
            calibrationWithoutThreeBodyControl.finiteRangeInteraction
              calibrationWithoutThreeBodyControl.nuclearRegime) := by
  norm_num [MajoranaNoteAddedSetup, calibrationWithoutThreeBodyControl]

noncomputable def majoranaWithoutSupportSymmetry : ThomasFramework
    { Range := Unit, Interaction := Unit, State := Unit, Energy := Unit,
      Observable := Unit, Regime := Unit } :=
  { calibrationWithoutThreeBodyControl with
    rangeAdmissibleAt := fun _ _ => True
    variationalStateAdmissibleAt := fun _ _ _ _ => True
    threeBodyBindingPredictedAt := fun _ _ _ _ _ => True
    bindingExceeds := fun _ _ => True }

theorem finite_collapse_and_majorana_type_do_not_supply_unchanged_argument_without_support_symmetry :
    majoranaWithoutSupportSymmetry.EstablishedFiniteRangeCollapse ∧
      majoranaWithoutSupportSymmetry.majoranaExchangeInteractionAt
          majoranaWithoutSupportSymmetry.finiteRangeInteraction
            majoranaWithoutSupportSymmetry.nuclearRegime ∧
        ¬(majoranaWithoutSupportSymmetry
          |>.trialStateSymmetricWhereInteractionNonzeroAt
            majoranaWithoutSupportSymmetry.variationalThreeBodyState
              majoranaWithoutSupportSymmetry.finiteRangeInteraction
                majoranaWithoutSupportSymmetry.nuclearRegime) ∧
          ¬(majoranaWithoutSupportSymmetry
            |>.majoranaExchangeLeavesCollapseArgumentUnchangedAt
              majoranaWithoutSupportSymmetry.finiteRangeInteraction
                majoranaWithoutSupportSymmetry.nuclearRegime) := by
  have finiteSetup : majoranaWithoutSupportSymmetry.FiniteRangePairwiseSetup :=
    deuteron_calibration_does_not_supply_three_body_collapse.1
  have deepBinding : majoranaWithoutSupportSymmetry.ArbitrarilyDeepThreeBodyBinding := by
    intro threshold
    exact ⟨(), (), (), trivial, trivial, trivial, trivial, trivial⟩
  refine
    ⟨⟨finiteSetup, deepBinding⟩,
      by norm_num [majoranaWithoutSupportSymmetry,
        calibrationWithoutThreeBodyControl],
      by norm_num [majoranaWithoutSupportSymmetry,
        calibrationWithoutThreeBodyControl],
      by norm_num [majoranaWithoutSupportSymmetry,
        calibrationWithoutThreeBodyControl]⟩

end Countermodels

end ThomasFramework

end PhysicsLogic.Papers.Thomas1935
