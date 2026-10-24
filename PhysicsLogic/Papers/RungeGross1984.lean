import PhysicsLogic.Framework.DensityPotentialGaugeDetermination
import PhysicsLogic.Philosophy.Determination
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Runge and Gross 1984

This module parses the four theorems of Runge and Gross,
*Density-Functional Theory for Time-Dependent Systems*. The Taylor,
commutator, continuity, boundary, functional-variation, and effective-orbital
calculations remain explicit proposition-valued hypotheses. Lean checks their
logical composition while preserving the time-analytic potential domain,
fixed initial state, gauge qualification, v-representability restriction,
and unresolved practical construction of the exact functionals. The printed
equation (6) density-separation relation is retained as value-level data
rather than compressed to a named derivative-separation predicate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RungeGross1984

open PhysicsLogic.Philosophy.Determination
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Framework

universe u uDerivation

structure RungeGrossTypes where
  Potential : Type u
  Density : Type u
  Current : Type u
  Space : Type u
  SpatialVector : Type u
  InitialState : Type u
  InitialStateDomain : Type u
  Interaction : Type u
  Time : Type u
  WaveFunction : Type u
  Observable : Type u
  VectorFunctional : Type u
  ActionFunctional : Type u
  OrbitalFamily : Type u
  EffectivePotential : Type u
  Regime : Type u

namespace TimeDependentDensityFramework

/-- The first nonconstant potential jet and the source's distinct
`k + 1` current and `k + 2` density derivative orders. -/
structure TaylorCurrentReadout where
  minimalPotentialDifferenceOrder : Nat
  currentDifferenceDerivativeOrder : Nat
  densityDifferenceDerivativeOrder : Nat
  initialDensityValue : Real
  potentialDifferenceGradientValue : Real
  weightedGradientValue : Real
  currentDifferenceDerivativeValue : Real
  weightedDivergenceValue : Real
  densityDifferenceDerivativeValue : Real

/-- The weighted integration-by-parts identity and surface term used on
p. 999 to complete theorem one's reductio. -/
structure BoundaryIntegrationReadout where
  initialDensityValue : Real
  potentialDifferenceGradientValue : Real
  weightedGradientSquareBulkIntegralValue : Real
  weightedDivergenceIntegralValue : Real
  boundarySurfaceFluxValue : Real

/-- Equations (7)-(8), including both initial conditions, in a selected
finite real-valued observation. -/
structure HydrodynamicReadout where
  fixedInitialDensityValue : Real
  fixedInitialCurrentValue : Real
  selectedInitialDensityValue : Real
  selectedInitialCurrentValue : Real
  densityTimeDerivativeValue : Real
  currentDivergenceValue : Real
  currentTimeDerivativeValue : Real
  densityFunctionalForceValue : Real

/-- Equation (10)'s universal action minus the external density-potential
coupling, with the stationary first variation kept separate. -/
structure DensityActionReadout where
  densityValue : Real
  externalPotentialValue : Real
  spacetimeMeasureValue : Real
  externalDensityPotentialCouplingValue : Real
  universalActionValue : Real
  totalDensityActionValue : Real
  firstDensityVariationValue : Real
  secondDensityVariationValue : Real
  selectedInteractionValue : Real
  comparisonInteractionValue : Real
  comparisonUniversalActionValue : Real

/-- Equations (15)-(17) at one spacetime point, with two complex orbital
components represented by their real and imaginary parts. -/
structure EffectiveOrbitalReadout where
  firstOrbitalRealValue : Real
  firstOrbitalImaginaryValue : Real
  secondOrbitalRealValue : Real
  secondOrbitalImaginaryValue : Real
  firstOrbitalTimeDerivativeRealValue : Real
  firstOrbitalTimeDerivativeImaginaryValue : Real
  secondOrbitalTimeDerivativeRealValue : Real
  secondOrbitalTimeDerivativeImaginaryValue : Real
  firstOrbitalLaplacianRealValue : Real
  firstOrbitalLaplacianImaginaryValue : Real
  secondOrbitalLaplacianRealValue : Real
  secondOrbitalLaplacianImaginaryValue : Real
  reconstructedDensityValue : Real
  interactionKernelValue : Real
  hartreeSourceDensityValue : Real
  hartreePotentialValue : Real
  externalPotentialValue : Real
  exchangeCorrelationDerivativeValue : Real
  effectivePotentialValue : Real

end TimeDependentDensityFramework

/--
The fixed initial-value problem relative to which the potential-to-density
map is defined. This structure contains only selected physical data.
-/
structure FixedEvolutionCondition (T : RungeGrossTypes) where
  initialState : T.InitialState
  interaction : T.Interaction
  initialTime : T.Time
  regime : T.Regime

/--
Proof-free input carrier for theorem one's potential-to-density route. It
retains the fixed initial-value problem and selected potential, but no
classification, wave-function, or observable-functional output.
-/
structure GaugeQualifiedDensityDeterminationConstraint
    (T : RungeGrossTypes) where
  initialState : T.InitialState
  interaction : T.Interaction
  initialTime : T.Time
  potential : T.Potential
  regime : T.Regime

/--
Source-sensitive refinement of theorem one's input carrier. The derivation
token and proposition-valued realization relation record which paper-local
argument supplied the route without storing proof evidence or its endpoint.
-/
structure GaugeQualifiedDensityDeterminationSourceConstraint
    (T : RungeGrossTypes) (Derivation : Type uDerivation) where
  determinationConstraint : GaugeQualifiedDensityDeterminationConstraint T
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
Direct output-side content of theorem one. Classification of the admissible
potential domain stays distinct from the selected wave-function and
observable-functional consequences.
-/
structure GaugeQualifiedDensityDeterminationPhenomenon
    (T : RungeGrossTypes) where
  condition : FixedEvolutionCondition T
  potential : T.Potential
  density : T.Density
  waveFunction : T.WaveFunction
  observable : T.Observable

/--
Paper-local objects and proposition-valued physical relations. No field is a
proof of one of the four desired theorem conclusions.
-/
structure TimeDependentDensityFramework (T : RungeGrossTypes) where
  initialState : T.InitialState
  groundStateInitialDomain : T.InitialStateDomain
  interaction : T.Interaction
  initialTime : T.Time
  exactRegime : T.Regime

  selectedPotential : T.Potential
  comparisonPotential : T.Potential
  selectedDensity : T.Density
  selectedCurrent : T.Current
  selectedObservable : T.Observable
  hydrodynamicFunctional : T.VectorFunctional
  densityAction : T.ActionFunctional
  universalAction : T.ActionFunctional
  noninteractingAction : T.ActionFunctional
  exchangeCorrelationAction : T.ActionFunctional
  selectedOrbitals : T.OrbitalFamily
  effectivePotential : T.EffectivePotential
  taylorCurrentReadoutAt :
    T.Potential → T.Potential → Nat →
      TimeDependentDensityFramework.TaylorCurrentReadout
  boundaryIntegrationReadoutAt :
    T.Potential → T.Potential → Nat →
      TimeDependentDensityFramework.BoundaryIntegrationReadout
  selectedHydrodynamicReadout :
    TimeDependentDensityFramework.HydrodynamicReadout
  selectedDensityActionReadout :
    TimeDependentDensityFramework.DensityActionReadout
  selectedEffectiveOrbitalReadout :
    TimeDependentDensityFramework.EffectiveOrbitalReadout

  densityFromPotential :
    T.InitialState → T.Interaction → T.Potential → T.Density
  currentFromPotential :
    T.InitialState → T.Interaction → T.Potential → T.Current
  waveFunctionFromPotential :
    T.InitialState → T.Interaction → T.Potential → T.WaveFunction

  densityValueAt : T.Density → T.Space → T.Time → Real
  densityDifferenceTimeDerivativeValueAt :
    T.Density → T.Density → Nat → T.Space → T.Time → Real
  potentialDifferenceTimeDerivativeValueAt :
    T.Potential → T.Potential → Nat → T.Space → T.Time → Real
  spatialGradientValueAt :
    (T.Space → Real) → T.Space → T.SpatialVector
  spatialDivergenceValueAt :
    (T.Space → T.SpatialVector) → T.Space → Real
  scalarMultiplySpatialVectorValue :
    Real → T.SpatialVector → T.SpatialVector

  fixedInitialStateAt : T.InitialState → T.Time → T.Regime → Prop
  fixedInteractionAt : T.Interaction → T.Regime → Prop
  potentialAdmissibleAt :
    T.Potential → T.InitialState → T.Interaction → T.Time → T.Regime → Prop
  potentialTimeAnalyticAt : T.Potential → T.Time → T.Regime → Prop
  requiredSpatialDerivativesExistAt : T.Potential → T.Regime → Prop
  initialDensityFallsOffAt : T.Density → T.Time → T.Regime → Prop

  potentialGaugeEquivalentAt :
    T.Potential → T.Potential → T.Time → T.Regime → Prop
  waveFunctionPhaseEquivalentAt :
    T.WaveFunction → T.WaveFunction → T.Regime → Prop
  minimalTaylorDifferenceOrderAt :
    T.Potential → T.Potential → Nat → T.Time → T.Regime → Prop
  currentDerivativeDistinguishedAt :
    T.Current → T.Current → Nat → T.Time → T.Regime → Prop
  continuityEquationHoldsAt : T.Density → T.Current → T.Regime → Prop
  densityDerivativeDistinguishedAt :
    T.Density → T.Density → Nat → T.Time → T.Regime → Prop
  boundaryReductioValidAt :
    T.Density → T.Potential → T.Potential → T.Time → T.Regime → Prop
  densityDeterminesWaveFunctionUpToPhaseAt :
    T.Density → T.WaveFunction → T.Regime → Prop
  observableExpectationIsDensityFunctionalAt :
    T.Observable → T.Density → T.Regime → Prop

  densityVRepresentableAt :
    T.Density → T.InitialState → T.Interaction → T.Regime → Prop
  densityCurrentInitialConditionsAt :
    T.Density → T.Current → T.InitialState → T.Time → T.Regime → Prop
  currentDerivativeGivenByDensityFunctionalAt :
    T.Current → T.VectorFunctional → T.Density → T.Regime → Prop
  hydrodynamicInitialValueProblemDeterminesAt :
    T.Density → T.Current → T.VectorFunctional → T.InitialState →
      T.Time → T.Regime → Prop

  potentialHasNoRemovableTimeOnlyPartAt :
    T.Potential → T.Time → T.Regime → Prop
  actionRepresentedAsDensityFunctionalAt :
    T.ActionFunctional → T.Density → T.Potential → T.Regime → Prop
  densityActionDecomposesIntoUniversalAndExternalPotentialAt :
    T.ActionFunctional → T.ActionFunctional → T.Density → T.Potential →
      T.Regime → Prop
  universalDensityActionAt :
    T.ActionFunctional → T.Interaction → T.Regime → Prop
  exactDensityStationaryForActionAt :
    T.Density → T.ActionFunctional → T.Regime → Prop
  actionMinimumPrincipleAvailableAt :
    T.ActionFunctional → T.Regime → Prop

  noninteractingReferenceActionAt :
    T.ActionFunctional → T.Density → T.Regime → Prop
  exchangeCorrelationActionDefinedAt :
    T.ActionFunctional → T.ActionFunctional → T.ActionFunctional →
      T.Density → T.Regime → Prop
  orbitalsSolveEffectiveEquationAt :
    T.OrbitalFamily → T.EffectivePotential → T.Regime → Prop
  effectivePotentialHasInteractingAndXCPartsAt :
    T.EffectivePotential → T.Potential → T.Density →
      T.ActionFunctional → T.Regime → Prop
  densityReconstructedFromOrbitalsAt :
    T.Density → T.OrbitalFamily → T.Regime → Prop

  functionalsDefinedOnlyForVRepresentableDensitiesAt :
    T.InitialState → T.Interaction → T.Regime → Prop
  vRepresentableDomainCharacterizedAt :
    T.InitialState → T.Interaction → T.Regime → Prop
  functionalsShareFixedInitialStateAt :
    T.InitialState → T.Regime → Prop
  functionalsDependOnInteractionAt :
    T.Interaction → T.Regime → Prop
  initialStatesRangeOverNondegenerateGroundStatesAt :
    T.InitialStateDomain → T.Interaction → T.Regime → Prop
  extendedInitialPotentialMapInvertibleUpToGaugeAt :
    T.InitialStateDomain → T.Interaction → T.Time → T.Regime → Prop
  theoremsTwoThroughFourHoldOnExtendedDomainAt :
    T.InitialStateDomain → T.Interaction → T.Regime → Prop
  stationaryGroundStateLimitRecoveredAt :
    T.InitialStateDomain → T.Interaction → T.Regime → Prop
  exactHydrodynamicActionOrbitalSchemesEquivalentAt :
    T.VectorFunctional → T.ActionFunctional → T.OrbitalFamily →
      T.Regime → Prop
  practicalApproximationProvidedForExactFunctionalsAt : T.Regime → Prop

namespace TimeDependentDensityFramework

variable {T : RungeGrossTypes}

namespace TaylorCurrentReadout

/-- The p. 998 current equation has derivative order `k + 1`; continuity
then places the corresponding density difference at order `k + 2`. -/
def HasPrintedTaylorCurrentEquation
    (readout : TaylorCurrentReadout) (order : Nat) : Prop :=
  readout.minimalPotentialDifferenceOrder = order ∧
    readout.currentDifferenceDerivativeOrder = order + 1 ∧
      readout.densityDifferenceDerivativeOrder = order + 2 ∧
        0 < readout.initialDensityValue ∧
          readout.potentialDifferenceGradientValue ≠ 0 ∧
            readout.weightedGradientValue =
                readout.initialDensityValue *
                  readout.potentialDifferenceGradientValue ∧
              readout.currentDifferenceDerivativeValue =
                readout.weightedGradientValue

def HasPrintedContinuityDensityEquation
    (readout : TaylorCurrentReadout) : Prop :=
  readout.densityDifferenceDerivativeValue =
    -readout.weightedDivergenceValue

theorem current_and_density_derivative_orders_are_distinct
    (readout : TaylorCurrentReadout) (order : Nat)
    (source : readout.HasPrintedTaylorCurrentEquation order) :
    readout.densityDifferenceDerivativeOrder =
        readout.currentDifferenceDerivativeOrder + 1 ∧
      readout.currentDifferenceDerivativeValue ≠ 0 := by
  constructor
  · rw [source.2.1, source.2.2.1]
  · rw [source.2.2.2.2.2.2, source.2.2.2.2.2.1]
    exact mul_ne_zero source.2.2.2.1.ne' source.2.2.2.2.1

end TaylorCurrentReadout

namespace BoundaryIntegrationReadout

/-- `∫u div(n grad u) = -∫n|grad u|² + surface`, exactly the identity
used on p. 999 before the falloff assumption removes the surface term. -/
def HasPrintedIntegrationByPartsIdentity
    (readout : BoundaryIntegrationReadout) : Prop :=
  readout.weightedDivergenceIntegralValue =
    -readout.weightedGradientSquareBulkIntegralValue +
      readout.boundarySurfaceFluxValue

def HasOccupiedNonconstantPotentialGradient
    (readout : BoundaryIntegrationReadout) : Prop :=
  0 < readout.initialDensityValue ∧
    readout.potentialDifferenceGradientValue ≠ 0 ∧
      readout.weightedGradientSquareBulkIntegralValue =
        readout.initialDensityValue *
          readout.potentialDifferenceGradientValue ^ 2

def HasVanishingBoundarySurfaceFlux
    (readout : BoundaryIntegrationReadout) : Prop :=
  readout.boundarySurfaceFluxValue = 0

def MatchesSelectedTaylorCurrentReadout
    (readout : BoundaryIntegrationReadout)
    (taylor : TaylorCurrentReadout) : Prop :=
  readout.initialDensityValue = taylor.initialDensityValue ∧
    readout.potentialDifferenceGradientValue =
      taylor.potentialDifferenceGradientValue

def RetainsPrintedBoundaryReductio
    (readout : BoundaryIntegrationReadout)
    (taylor : TaylorCurrentReadout) : Prop :=
  readout.HasPrintedIntegrationByPartsIdentity ∧
    readout.HasOccupiedNonconstantPotentialGradient ∧
      readout.HasVanishingBoundarySurfaceFlux ∧
        readout.MatchesSelectedTaylorCurrentReadout taylor

theorem occupied_gradient_and_zero_surface_force_nonzero_divergence
    (readout : BoundaryIntegrationReadout)
    (identity : readout.HasPrintedIntegrationByPartsIdentity)
    (occupied : readout.HasOccupiedNonconstantPotentialGradient)
    (surface : readout.HasVanishingBoundarySurfaceFlux) :
    readout.weightedDivergenceIntegralValue < 0 := by
  rw [identity, surface, occupied.2.2]
  have gradientSquarePositive := sq_pos_of_ne_zero occupied.2.1
  simpa using
    (neg_lt_zero.mpr (mul_pos occupied.1 gradientSquarePositive))

end BoundaryIntegrationReadout

namespace HydrodynamicReadout

/-- Equations (7)-(8) are two equations with two fixed initial conditions,
not an instantaneous density-only closure. -/
def RetainsEquationsSevenAndEight
    (readout : HydrodynamicReadout) : Prop :=
  readout.selectedInitialDensityValue = readout.fixedInitialDensityValue ∧
    readout.selectedInitialCurrentValue = readout.fixedInitialCurrentValue ∧
      readout.densityTimeDerivativeValue = -readout.currentDivergenceValue ∧
        readout.currentTimeDerivativeValue =
          readout.densityFunctionalForceValue

end HydrodynamicReadout

namespace DensityActionReadout

/-- Equation (10): `A[n] = B[n] - ∫ n(r,t) v(r,t) d³r dt`. -/
def HasPrintedActionDecomposition
    (readout : DensityActionReadout) : Prop :=
  0 < readout.spacetimeMeasureValue ∧
    readout.externalDensityPotentialCouplingValue =
        readout.densityValue * readout.externalPotentialValue *
          readout.spacetimeMeasureValue ∧
      readout.totalDensityActionValue =
        readout.universalActionValue -
          readout.externalDensityPotentialCouplingValue

/-- Equation (11) asserts stationarity only. Its second variation is not
required to be nonnegative. -/
def HasPrintedStationaryDensityVariation
    (readout : DensityActionReadout) : Prop :=
  readout.firstDensityVariationValue = 0

def RetainsEquationsTenAndEleven
    (readout : DensityActionReadout) : Prop :=
  readout.HasPrintedActionDecomposition ∧
    readout.HasPrintedStationaryDensityVariation

def HasInteractionDependentUniversalAction
    (readout : DensityActionReadout) : Prop :=
  readout.selectedInteractionValue ≠ readout.comparisonInteractionValue ∧
    readout.universalActionValue ≠
      readout.comparisonUniversalActionValue

end DensityActionReadout

namespace EffectiveOrbitalReadout

/-- Equation (15): the density sums the squared moduli of occupied orbitals. -/
def HasPrintedOrbitalDensityFormula
    (readout : EffectiveOrbitalReadout) : Prop :=
  readout.reconstructedDensityValue =
    readout.firstOrbitalRealValue ^ 2 +
      readout.firstOrbitalImaginaryValue ^ 2 +
      readout.secondOrbitalRealValue ^ 2 +
      readout.secondOrbitalImaginaryValue ^ 2

/-- Equation (17): the source interaction integral and exchange-correlation
action derivative are separate contributions to the effective potential. -/
def HasPrintedEffectivePotentialFormula
    (readout : EffectiveOrbitalReadout) : Prop :=
  readout.hartreePotentialValue =
      readout.hartreeSourceDensityValue * readout.interactionKernelValue ∧
    readout.effectivePotentialValue =
      readout.externalPotentialValue + readout.hartreePotentialValue +
        readout.exchangeCorrelationDerivativeValue

/-- Equation (16), separated into real and imaginary parts for both
occupied orbitals in the source's atomic units. -/
def HasPrintedSingleParticleOrbitalEquations
    (readout : EffectiveOrbitalReadout) : Prop :=
  -readout.firstOrbitalTimeDerivativeImaginaryValue =
      -(1 / 2 : Real) * readout.firstOrbitalLaplacianRealValue +
        readout.effectivePotentialValue * readout.firstOrbitalRealValue ∧
    readout.firstOrbitalTimeDerivativeRealValue =
        -(1 / 2 : Real) * readout.firstOrbitalLaplacianImaginaryValue +
          readout.effectivePotentialValue *
            readout.firstOrbitalImaginaryValue ∧
      -readout.secondOrbitalTimeDerivativeImaginaryValue =
          -(1 / 2 : Real) * readout.secondOrbitalLaplacianRealValue +
            readout.effectivePotentialValue * readout.secondOrbitalRealValue ∧
        readout.secondOrbitalTimeDerivativeRealValue =
          -(1 / 2 : Real) * readout.secondOrbitalLaplacianImaginaryValue +
            readout.effectivePotentialValue *
              readout.secondOrbitalImaginaryValue

def RetainsEquationsFifteenSixteenAndSeventeen
    (readout : EffectiveOrbitalReadout) : Prop :=
  readout.HasPrintedOrbitalDensityFormula ∧
    readout.HasPrintedEffectivePotentialFormula ∧
      readout.HasPrintedSingleParticleOrbitalEquations

end EffectiveOrbitalReadout

/--
Typed provenance for Runge and Gross's theorem-one argument. The constructor
names the paper-local Taylor-current, continuity, and boundary-reductio route
rather than a generic density-functional endpoint.
-/
inductive RungeGrossDensityDeterminationDerivation where
  | timeAnalyticTaylorCurrentContinuityBoundaryReductio
deriving DecidableEq, Repr

def selectedCondition
    (framework : TimeDependentDensityFramework T) :
    FixedEvolutionCondition T where
  initialState := framework.initialState
  interaction := framework.interaction
  initialTime := framework.initialTime
  regime := framework.exactRegime

def gaugeDeterminationContext
    (framework : TimeDependentDensityFramework T) :
    EquivalenceQualifiedDeterminationContext
      T.Potential T.Density (FixedEvolutionCondition T) where
  reduce := fun potential =>
    framework.densityFromPotential
      framework.initialState framework.interaction potential
  admissible := fun potential condition =>
    framework.potentialAdmissibleAt potential condition.initialState
      condition.interaction condition.initialTime condition.regime ∧
    framework.potentialTimeAnalyticAt
      potential condition.initialTime condition.regime ∧
    framework.requiredSpatialDerivativesExistAt potential condition.regime
  equivalent := fun left right condition =>
    framework.potentialGaugeEquivalentAt
      left right condition.initialTime condition.regime

/-- Exact proof-free input carrier selected by theorem one. -/
def selectedGaugeQualifiedDensityDeterminationConstraint
    (framework : TimeDependentDensityFramework T) :
    GaugeQualifiedDensityDeterminationConstraint T where
  initialState := framework.initialState
  interaction := framework.interaction
  initialTime := framework.initialTime
  potential := framework.selectedPotential
  regime := framework.exactRegime

/-- The exact theorem-one input carrier paired with one source derivation. -/
def selectedGaugeQualifiedDensityDeterminationSourceConstraint
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GaugeQualifiedDensityDeterminationSourceConstraint T Derivation where
  determinationConstraint :=
    framework.selectedGaugeQualifiedDensityDeterminationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- Exact direct phenomenon selected by theorem one. -/
def selectedGaugeQualifiedDensityDeterminationPhenomenon
    (framework : TimeDependentDensityFramework T) :
    GaugeQualifiedDensityDeterminationPhenomenon T where
  condition := framework.selectedCondition
  potential := framework.selectedPotential
  density :=
    framework.densityFromPotential framework.initialState
      framework.interaction framework.selectedPotential
  waveFunction :=
    framework.waveFunctionFromPotential framework.initialState
      framework.interaction framework.selectedPotential
  observable := framework.selectedObservable

def PotentialDomainSetup
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.fixedInitialStateAt
      framework.initialState framework.initialTime framework.exactRegime ∧
    framework.fixedInteractionAt framework.interaction framework.exactRegime ∧
    framework.gaugeDeterminationContext.admissible
      framework.selectedPotential framework.selectedCondition ∧
    framework.initialDensityFallsOffAt
      (framework.densityFromPotential framework.initialState
        framework.interaction framework.selectedPotential)
      framework.initialTime framework.exactRegime

def GaugeEquivalenceCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.gaugeDeterminationContext.EquivalenceLawsAt
      framework.selectedCondition ∧
    (framework.gaugeDeterminationContext
      |>.EquivalentDescriptionsHaveSameReductionAt framework.selectedCondition)

def TaylorCurrentSeparationCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  ∀ left right,
    framework.gaugeDeterminationContext.admissible
        left framework.selectedCondition →
      framework.gaugeDeterminationContext.admissible
          right framework.selectedCondition →
        ¬framework.gaugeDeterminationContext.equivalent
          left right framework.selectedCondition →
          ∃ order,
            framework.minimalTaylorDifferenceOrderAt
                left right order framework.initialTime framework.exactRegime ∧
              framework.currentDerivativeDistinguishedAt
                (framework.currentFromPotential framework.initialState
                  framework.interaction left)
                (framework.currentFromPotential framework.initialState
                  framework.interaction right)
                order framework.initialTime framework.exactRegime ∧
                TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
                  (framework.taylorCurrentReadoutAt left right order) order

def ContinuityDensitySeparationCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  ∀ left right order,
    framework.gaugeDeterminationContext.admissible
        left framework.selectedCondition →
      framework.gaugeDeterminationContext.admissible
          right framework.selectedCondition →
        framework.currentDerivativeDistinguishedAt
            (framework.currentFromPotential framework.initialState
              framework.interaction left)
            (framework.currentFromPotential framework.initialState
              framework.interaction right)
            order framework.initialTime framework.exactRegime →
          framework.continuityEquationHoldsAt
              (framework.densityFromPotential framework.initialState
                framework.interaction left)
              (framework.currentFromPotential framework.initialState
                framework.interaction left)
              framework.exactRegime ∧
            framework.continuityEquationHoldsAt
                (framework.densityFromPotential framework.initialState
                  framework.interaction right)
                (framework.currentFromPotential framework.initialState
                  framework.interaction right)
                framework.exactRegime ∧
              framework.densityDerivativeDistinguishedAt
                (framework.densityFromPotential framework.initialState
                  framework.interaction left)
                (framework.densityFromPotential framework.initialState
                  framework.interaction right)
                order framework.initialTime framework.exactRegime ∧
                TaylorCurrentReadout.HasPrintedContinuityDensityEquation
                  (framework.taylorCurrentReadoutAt left right order)

/--
The right-hand side printed in equation (6) on p. 998. The spatial
differential operators are imported mathematical structure; this paper layer
retains their composition without attempting to prove the underlying
commutator or calculus facts.
-/
def equationSixRightHandSideValueAt
    (framework : TimeDependentDensityFramework T)
    (left right : T.Potential) (order : Nat) (point : T.Space) : Real :=
  -framework.spatialDivergenceValueAt
      (fun probe =>
        framework.scalarMultiplySpatialVectorValue
          (framework.densityValueAt
            (framework.densityFromPotential framework.initialState
              framework.interaction left)
            probe framework.initialTime)
          (framework.spatialGradientValueAt
            (fun spatialPoint =>
              framework.potentialDifferenceTimeDerivativeValueAt
                left right order spatialPoint framework.initialTime)
            probe))
      point

/--
Value-level retention of Runge and Gross's printed equation (6): the two
histories agree initially, their `(k + 2)`nd density-difference derivative is
the divergence expression built from the `k`th potential-difference jet, and
the p. 999 boundary reductio makes that right-hand side nonzero somewhere.
-/
def PrintedEquationSixDensitySeparationFormulaAt
    (framework : TimeDependentDensityFramework T)
    (left right : T.Potential) (order : Nat) : Prop :=
  let leftDensity :=
    framework.densityFromPotential framework.initialState
      framework.interaction left
  let rightDensity :=
    framework.densityFromPotential framework.initialState
      framework.interaction right
  framework.minimalTaylorDifferenceOrderAt
      left right order framework.initialTime framework.exactRegime ∧
    (∀ point,
      framework.densityValueAt leftDensity point framework.initialTime =
        framework.densityValueAt rightDensity point framework.initialTime) ∧
      (∀ point,
        framework.densityDifferenceTimeDerivativeValueAt
            leftDensity rightDensity (order + 2) point framework.initialTime =
          framework.equationSixRightHandSideValueAt left right order point) ∧
        ∃ point,
          framework.equationSixRightHandSideValueAt left right order point ≠ 0

/--
The printed equation-(6) formula is retained for every admissible pair that
is not related by the time-only gauge.
-/
def AllPrintedEquationSixDensitySeparationFormulas
    (framework : TimeDependentDensityFramework T) : Prop :=
  ∀ left right,
    framework.gaugeDeterminationContext.admissible
        left framework.selectedCondition →
      framework.gaugeDeterminationContext.admissible
          right framework.selectedCondition →
        ¬framework.gaugeDeterminationContext.equivalent
          left right framework.selectedCondition →
          ∃ order,
            framework.PrintedEquationSixDensitySeparationFormulaAt
              left right order

def BoundaryReductioCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.initialDensityFallsOffAt
      (framework.densityFromPotential framework.initialState
        framework.interaction framework.selectedPotential)
      framework.initialTime framework.exactRegime →
    ∀ left right order,
      framework.gaugeDeterminationContext.admissible
          left framework.selectedCondition →
        framework.gaugeDeterminationContext.admissible
            right framework.selectedCondition →
          framework.minimalTaylorDifferenceOrderAt
              left right order framework.initialTime framework.exactRegime →
            framework.densityDerivativeDistinguishedAt
                (framework.densityFromPotential framework.initialState
                  framework.interaction left)
                (framework.densityFromPotential framework.initialState
                  framework.interaction right)
                order framework.initialTime framework.exactRegime →
              framework.boundaryReductioValidAt
                  (framework.densityFromPotential framework.initialState
                    framework.interaction left)
                  left right framework.initialTime framework.exactRegime ∧
                framework.PrintedEquationSixDensitySeparationFormulaAt
                    left right order ∧
                  framework.densityFromPotential framework.initialState
                      framework.interaction left ≠
                    framework.densityFromPotential framework.initialState
                      framework.interaction right ∧
                    BoundaryIntegrationReadout.RetainsPrintedBoundaryReductio
                      (framework.boundaryIntegrationReadoutAt left right order)
                      (framework.taylorCurrentReadoutAt left right order)

def DensityFunctionalConsequenceCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.gaugeDeterminationContext
      |>.ReducedClassifiesFullUpToAt framework.selectedCondition →
    framework.gaugeDeterminationContext.admissible
        framework.selectedPotential framework.selectedCondition →
      framework.densityDeterminesWaveFunctionUpToPhaseAt
          (framework.densityFromPotential framework.initialState
            framework.interaction framework.selectedPotential)
          (framework.waveFunctionFromPotential framework.initialState
            framework.interaction framework.selectedPotential)
          framework.exactRegime ∧
        framework.observableExpectationIsDensityFunctionalAt
          framework.selectedObservable
          (framework.densityFromPotential framework.initialState
            framework.interaction framework.selectedPotential)
          framework.exactRegime

/--
Paper-local source relation for theorem one. It retains the six source-order
inputs from pp. 997-999 and deliberately contains neither the theorem-one
endpoint nor either structural explanation.
-/
def RungeGrossDensityDeterminationDerivationObtains
    (framework : TimeDependentDensityFramework T) :
    RungeGrossDensityDeterminationDerivation -> Prop
  | .timeAnalyticTaylorCurrentContinuityBoundaryReductio =>
      framework.PotentialDomainSetup ∧
        framework.GaugeEquivalenceCalculation ∧
          framework.TaylorCurrentSeparationCalculation ∧
            framework.ContinuityDensitySeparationCalculation ∧
              framework.BoundaryReductioCalculation ∧
                framework.DensityFunctionalConsequenceCalculation

def EstablishedGaugeQualifiedDensityDetermination
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.PotentialDomainSetup ∧
    framework.GaugeEquivalenceCalculation ∧
    framework.TaylorCurrentSeparationCalculation ∧
    framework.ContinuityDensitySeparationCalculation ∧
    framework.BoundaryReductioCalculation ∧
    framework.AllPrintedEquationSixDensitySeparationFormulas ∧
    (framework.gaugeDeterminationContext
      |>.ReducedClassifiesFullUpToAt framework.selectedCondition) ∧
    framework.densityDeterminesWaveFunctionUpToPhaseAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        (framework.waveFunctionFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.exactRegime ∧
      framework.observableExpectationIsDensityFunctionalAt
        framework.selectedObservable
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.exactRegime

/--
Ordinary structural semantics for theorem one. Satisfaction requires the
complete source-order route; the explained phenomenon is the direct
classification plus the selected wave-function and observable consequences.
-/
def toStructuralDensityDeterminationExplanationContext
    (framework : TimeDependentDensityFramework T) :
    StructuralExplanationContext
      (TimeDependentDensityFramework T)
      (GaugeQualifiedDensityDeterminationConstraint T)
      (GaugeQualifiedDensityDeterminationPhenomenon T)
      T.Regime where
  satisfies := fun candidate constraint regime =>
    candidate = framework ∧
      constraint =
          framework.selectedGaugeQualifiedDensityDeterminationConstraint ∧
        regime = framework.exactRegime ∧
          candidate.PotentialDomainSetup ∧
            candidate.GaugeEquivalenceCalculation ∧
              candidate.TaylorCurrentSeparationCalculation ∧
                candidate.ContinuityDensitySeparationCalculation ∧
                  candidate.BoundaryReductioCalculation ∧
                    candidate.DensityFunctionalConsequenceCalculation
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = framework ∧
      phenomenon =
          framework.selectedGaugeQualifiedDensityDeterminationPhenomenon ∧
        regime = framework.exactRegime ∧
          (candidate.gaugeDeterminationContext
            |>.ReducedClassifiesFullUpToAt candidate.selectedCondition) ∧
            candidate.densityDeterminesWaveFunctionUpToPhaseAt
              (candidate.densityFromPotential candidate.initialState
                candidate.interaction candidate.selectedPotential)
              (candidate.waveFunctionFromPotential candidate.initialState
                candidate.interaction candidate.selectedPotential)
              candidate.exactRegime ∧
              candidate.observableExpectationIsDensityFunctionalAt
                candidate.selectedObservable
                (candidate.densityFromPotential candidate.initialState
                  candidate.interaction candidate.selectedPotential)
                candidate.exactRegime

/-- The complete theorem-one route structurally explains its direct outputs. -/
def DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt
    (framework : TimeDependentDensityFramework T) : Prop :=
  (framework.toStructuralDensityDeterminationExplanationContext)
    |>.StructurallyExplains framework
      framework.selectedGaugeQualifiedDensityDeterminationPhenomenon
      framework.exactRegime

/--
Source-sensitive structural semantics retain the ordinary theorem-one route
while independently requiring one typed paper-local derivation.
-/
def toSourceStructuralDensityDeterminationExplanationContext
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (TimeDependentDensityFramework T)
      (GaugeQualifiedDensityDeterminationSourceConstraint T Derivation)
      (GaugeQualifiedDensityDeterminationPhenomenon T)
      T.Regime where
  satisfies := fun candidate constraint regime =>
    candidate = framework ∧
      constraint =
          framework.selectedGaugeQualifiedDensityDeterminationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = framework.exactRegime ∧
          derivationObtains sourceDerivation ∧
            (framework.toStructuralDensityDeterminationExplanationContext
              |>.satisfies candidate
                framework.selectedGaugeQualifiedDensityDeterminationConstraint
                  regime)
  phenomenonObtains :=
    framework.toStructuralDensityDeterminationExplanationContext.phenomenonObtains

/-- Source-sensitive theorem-one explanation retaining its paper derivation. -/
def DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (framework.toSourceStructuralDensityDeterminationExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains framework
      framework.selectedGaugeQualifiedDensityDeterminationPhenomenon
      framework.exactRegime

theorem non_gauge_equivalent_potentials_generate_distinct_densities
    (framework : TimeDependentDensityFramework T)
    (falloff :
      framework.initialDensityFallsOffAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.initialTime framework.exactRegime)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation) :
    ∀ left right,
      framework.gaugeDeterminationContext.admissible
          left framework.selectedCondition →
        framework.gaugeDeterminationContext.admissible
            right framework.selectedCondition →
          ¬framework.gaugeDeterminationContext.equivalent
            left right framework.selectedCondition →
            framework.densityFromPotential framework.initialState
                framework.interaction left ≠
              framework.densityFromPotential framework.initialState
                framework.interaction right := by
  intro left right leftAdmissible rightAdmissible notEquivalent
  rcases taylor left right leftAdmissible rightAdmissible notEquivalent with
    ⟨order, minimal, currentDifference, _printedTaylorEquation⟩
  have densityCalculation :=
    continuity left right order leftAdmissible rightAdmissible
      currentDifference
  exact
    (boundary falloff left right order leftAdmissible rightAdmissible minimal
      densityCalculation.2.2.1).2.2.1

/--
The Taylor-current, continuity, and boundary steps retain the actual printed
equation (6) for every non-gauge-equivalent admissible potential pair.
-/
theorem taylor_continuity_boundary_route_retains_printed_equation_six
    (framework : TimeDependentDensityFramework T)
    (falloff :
      framework.initialDensityFallsOffAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.initialTime framework.exactRegime)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation) :
    framework.AllPrintedEquationSixDensitySeparationFormulas := by
  intro left right leftAdmissible rightAdmissible notEquivalent
  rcases taylor left right leftAdmissible rightAdmissible notEquivalent with
    ⟨order, minimal, currentDifference, _printedTaylorEquation⟩
  have densityCalculation :=
    continuity left right order leftAdmissible rightAdmissible
      currentDifference
  have boundaryCalculation :=
    boundary falloff left right order leftAdmissible rightAdmissible minimal
      densityCalculation.2.2.1
  exact ⟨order, boundaryCalculation.2.1⟩

/-- The theorem-one source route retains both derivative orders, the signed
continuity equation, the occupied-support condition, the surface term, and
the strict negative integration-by-parts conclusion. -/
theorem taylor_continuity_boundary_route_retains_occupied_support_and_surface_flux
    (framework : TimeDependentDensityFramework T)
    (falloff :
      framework.initialDensityFallsOffAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.initialTime framework.exactRegime)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation) :
    ∀ left right,
      framework.gaugeDeterminationContext.admissible
          left framework.selectedCondition →
        framework.gaugeDeterminationContext.admissible
            right framework.selectedCondition →
          ¬framework.gaugeDeterminationContext.equivalent
            left right framework.selectedCondition →
            ∃ order,
              TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
                  (framework.taylorCurrentReadoutAt left right order) order ∧
                TaylorCurrentReadout.HasPrintedContinuityDensityEquation
                    (framework.taylorCurrentReadoutAt left right order) ∧
                  BoundaryIntegrationReadout.RetainsPrintedBoundaryReductio
                      (framework.boundaryIntegrationReadoutAt left right order)
                      (framework.taylorCurrentReadoutAt left right order) ∧
                    BoundaryIntegrationReadout.weightedDivergenceIntegralValue
                      (framework.boundaryIntegrationReadoutAt left right order) <
                        0 := by
  intro left right leftAdmissible rightAdmissible notEquivalent
  rcases taylor left right leftAdmissible rightAdmissible notEquivalent with
    ⟨order, minimal, currentDifference, printedTaylor⟩
  have densityCalculation :=
    continuity left right order leftAdmissible rightAdmissible
      currentDifference
  have boundaryCalculation :=
    boundary falloff left right order leftAdmissible rightAdmissible minimal
      densityCalculation.2.2.1
  have sourceBoundary := boundaryCalculation.2.2.2
  exact
    ⟨order, printedTaylor, densityCalculation.2.2.2, sourceBoundary,
      BoundaryIntegrationReadout.occupied_gradient_and_zero_surface_force_nonzero_divergence
        (framework.boundaryIntegrationReadoutAt left right order)
        sourceBoundary.1 sourceBoundary.2.1 sourceBoundary.2.2.1⟩

theorem density_history_determines_potential_up_to_time_gauge
    (framework : TimeDependentDensityFramework T)
    (selectedAdmissible :
      framework.gaugeDeterminationContext.admissible
        framework.selectedPotential framework.selectedCondition)
    (equivalenceLaws :
      framework.gaugeDeterminationContext.EquivalenceLawsAt
        framework.selectedCondition)
    (falloff :
      framework.initialDensityFallsOffAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.initialTime framework.exactRegime)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation) :
    framework.gaugeDeterminationContext
      |>.ReducedDeterminesFullUpToAt framework.selectedCondition := by
  refine ⟨⟨framework.selectedPotential, selectedAdmissible⟩,
    equivalenceLaws, ?_⟩
  intro left right leftAdmissible rightAdmissible sameDensity
  apply Classical.byContradiction
  intro notEquivalent
  exact
    framework.non_gauge_equivalent_potentials_generate_distinct_densities
      falloff taylor continuity boundary left right leftAdmissible
        rightAdmissible notEquivalent sameDensity

theorem theorem_one_establishes_gauge_qualified_density_determination
    (framework : TimeDependentDensityFramework T)
    (setup : framework.PotentialDomainSetup)
    (gauge : framework.GaugeEquivalenceCalculation)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation)
    (equationSix : framework.AllPrintedEquationSixDensitySeparationFormulas)
    (consequences : framework.DensityFunctionalConsequenceCalculation) :
    framework.EstablishedGaugeQualifiedDensityDetermination := by
  have determines :=
    framework.density_history_determines_potential_up_to_time_gauge
      setup.2.2.1 gauge.1 setup.2.2.2 taylor continuity boundary
  have classification :=
    EquivalenceQualifiedDeterminationContext.determination_and_soundness_classify_up_to_equivalence
      framework.gaugeDeterminationContext framework.selectedCondition
        determines gauge.2
  have selectedConsequences := consequences classification setup.2.2.1
  exact
    ⟨setup, gauge, taylor, continuity, boundary, equationSix, classification,
      selectedConsequences⟩

theorem established_gauge_qualified_determination_exposes_classification
    (framework : TimeDependentDensityFramework T)
    (established : framework.EstablishedGaugeQualifiedDensityDetermination) :
    framework.gaugeDeterminationContext
      |>.ReducedClassifiesFullUpToAt framework.selectedCondition := by
  rcases established with
    ⟨_setup, _gauge, _taylor, _continuity, _boundary, _equationSix,
      classification,
      _consequences⟩
  exact classification

/-- The theorem-one result keeps the printed equation-(6) route, not only
the terminal gauge-qualified classification. -/
theorem established_gauge_qualified_determination_retains_printed_equation_six
    (framework : TimeDependentDensityFramework T)
    (established : framework.EstablishedGaugeQualifiedDensityDetermination) :
    framework.AllPrintedEquationSixDensitySeparationFormulas := by
  rcases established with
    ⟨_setup, _gauge, _taylor, _continuity, _boundary, equationSix,
      _classification, _consequences⟩
  exact equationSix

/--
The six theorem-one inputs directly realize a structural explanation of the
gauge-qualified density-determination outputs. The proof reconstructs theorem
one from its raw route rather than consuming its established endpoint.
-/
theorem
    theorem_one_inputs_realize_structural_density_determination_explanation
    (framework : TimeDependentDensityFramework T)
    (setup : framework.PotentialDomainSetup)
    (gauge : framework.GaugeEquivalenceCalculation)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation)
    (consequences : framework.DensityFunctionalConsequenceCalculation) :
    framework.DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    framework.toStructuralDensityDeterminationExplanationContext
      framework framework.selectedGaugeQualifiedDensityDeterminationConstraint
        framework.selectedGaugeQualifiedDensityDeterminationPhenomenon
          framework.exactRegime
  · exact
      ⟨rfl, rfl, rfl, setup, gauge, taylor, continuity, boundary,
        consequences⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateSetup, candidateGauge,
        candidateTaylor, candidateContinuity, candidateBoundary,
        candidateConsequences⟩
    have established :=
      theorem_one_establishes_gauge_qualified_density_determination
        candidate candidateSetup candidateGauge candidateTaylor
          candidateContinuity candidateBoundary
          (candidate.taylor_continuity_boundary_route_retains_printed_equation_six
            candidateSetup.2.2.2 candidateTaylor candidateContinuity
              candidateBoundary)
          candidateConsequences
    rcases established with
      ⟨_setup, _gauge, _taylor, _continuity, _boundary, _equationSix,
        classification,
        waveFunction, observable⟩
    exact ⟨rfl, rfl, rfl, classification, waveFunction, observable⟩

/--
A realized paper-local derivation and the same six raw theorem-one inputs
yield the source-sensitive explanation directly.
-/
theorem
    source_derivation_and_theorem_one_inputs_realize_source_structural_density_determination_explanation
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (setup : framework.PotentialDomainSetup)
    (gauge : framework.GaugeEquivalenceCalculation)
    (taylor : framework.TaylorCurrentSeparationCalculation)
    (continuity : framework.ContinuityDensitySeparationCalculation)
    (boundary : framework.BoundaryReductioCalculation)
    (consequences : framework.DensityFunctionalConsequenceCalculation) :
    framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (framework.toSourceStructuralDensityDeterminationExplanationContext
      sourceDerivation derivationObtains)
    framework
      (framework.selectedGaugeQualifiedDensityDeterminationSourceConstraint
        sourceDerivation derivationObtains)
      framework.selectedGaugeQualifiedDensityDeterminationPhenomenon
        framework.exactRegime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, setup, gauge, taylor, continuity, boundary,
          consequences⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _source,
        ordinarySatisfies⟩
    rcases ordinarySatisfies with
      ⟨_candidate, _constraint, _regime, candidateSetup, candidateGauge,
        candidateTaylor, candidateContinuity, candidateBoundary,
        candidateConsequences⟩
    have established :=
      theorem_one_establishes_gauge_qualified_density_determination
        candidate candidateSetup candidateGauge candidateTaylor
          candidateContinuity candidateBoundary
          (candidate.taylor_continuity_boundary_route_retains_printed_equation_six
            candidateSetup.2.2.2 candidateTaylor candidateContinuity
              candidateBoundary)
          candidateConsequences
    rcases established with
      ⟨_setup, _gauge, _taylor, _continuity, _boundary, _equationSix,
        classification,
        waveFunction, observable⟩
    exact ⟨rfl, rfl, rfl, classification, waveFunction, observable⟩

/--
Runge and Gross's typed theorem-one source route reconstructs the stronger
source-sensitive explanation from the six pp. 997-999 inputs.
-/
theorem
    time_analytic_taylor_current_continuity_boundary_route_realizes_source_structural_density_determination_explanation
    (framework : TimeDependentDensityFramework T)
    (sourceRealized :
      framework.RungeGrossDensityDeterminationDerivationObtains
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio) :
    framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
      .timeAnalyticTaylorCurrentContinuityBoundaryReductio
        framework.RungeGrossDensityDeterminationDerivationObtains := by
  rcases sourceRealized with
    ⟨setup, gauge, taylor, continuity, boundary, consequences⟩
  exact
    framework
      |>.source_derivation_and_theorem_one_inputs_realize_source_structural_density_determination_explanation
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio
        framework.RungeGrossDensityDeterminationDerivationObtains
        ⟨setup, gauge, taylor, continuity, boundary, consequences⟩
        setup gauge taylor continuity boundary consequences

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_density_determination_explanation_exposes_derivation
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance recovers the ordinary theorem-one explanation. -/
theorem
    source_structural_density_determination_explanation_entails_ordinary_explanation
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
        sourceDerivation derivationObtains) :
    framework.DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt := by
  rcases explanation with ⟨_sourceConstraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_candidate, _constraint, _regime, _source, ordinarySatisfies⟩
  rcases ordinarySatisfies with
    ⟨_candidate, _constraint, _regime, setup, gauge, taylor, continuity,
      boundary, consequences⟩
  exact
    framework
      |>.theorem_one_inputs_realize_structural_density_determination_explanation
        setup gauge taylor continuity boundary consequences

/--
The source-sensitive explanation entails the direct theorem-one outputs:
classification up to gauge, wave-function recovery up to phase, and the
selected observable as a density functional.
-/
theorem
    source_structural_density_determination_explanation_entails_direct_outputs
    (framework : TimeDependentDensityFramework T)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
        sourceDerivation derivationObtains) :
    (framework.gaugeDeterminationContext
      |>.ReducedClassifiesFullUpToAt framework.selectedCondition) ∧
      framework.densityDeterminesWaveFunctionUpToPhaseAt
        (framework.densityFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        (framework.waveFunctionFromPotential framework.initialState
          framework.interaction framework.selectedPotential)
        framework.exactRegime ∧
        framework.observableExpectationIsDensityFunctionalAt
          framework.selectedObservable
          (framework.densityFromPotential framework.initialState
            framework.interaction framework.selectedPotential)
          framework.exactRegime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (framework.toSourceStructuralDensityDeterminationExplanationContext
        sourceDerivation derivationObtains)
      framework framework.selectedGaugeQualifiedDensityDeterminationPhenomenon
        framework.exactRegime explanation
  exact obtains.2.2.2

def HydrodynamicSetup
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.selectedDensity =
    framework.densityFromPotential framework.initialState
      framework.interaction framework.selectedPotential ∧
  framework.selectedCurrent =
    framework.currentFromPotential framework.initialState
      framework.interaction framework.selectedPotential ∧
  framework.densityVRepresentableAt
    framework.selectedDensity framework.initialState framework.interaction
      framework.exactRegime

def HydrodynamicCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedGaugeQualifiedDensityDetermination →
    framework.HydrodynamicSetup →
      framework.continuityEquationHoldsAt
          framework.selectedDensity framework.selectedCurrent
            framework.exactRegime ∧
        framework.currentDerivativeGivenByDensityFunctionalAt
            framework.selectedCurrent framework.hydrodynamicFunctional
              framework.selectedDensity framework.exactRegime ∧
          framework.densityCurrentInitialConditionsAt
            framework.selectedDensity framework.selectedCurrent
              framework.initialState framework.initialTime framework.exactRegime ∧
            framework.hydrodynamicInitialValueProblemDeterminesAt
              framework.selectedDensity framework.selectedCurrent
                framework.hydrodynamicFunctional framework.initialState
                  framework.initialTime framework.exactRegime ∧
              HydrodynamicReadout.RetainsEquationsSevenAndEight
                framework.selectedHydrodynamicReadout

def EstablishedDensityHydrodynamics
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedGaugeQualifiedDensityDetermination ∧
    framework.HydrodynamicSetup ∧
      framework.HydrodynamicCalculation ∧
      framework.continuityEquationHoldsAt
          framework.selectedDensity framework.selectedCurrent
            framework.exactRegime ∧
        framework.currentDerivativeGivenByDensityFunctionalAt
            framework.selectedCurrent framework.hydrodynamicFunctional
              framework.selectedDensity framework.exactRegime ∧
          framework.densityCurrentInitialConditionsAt
            framework.selectedDensity framework.selectedCurrent
              framework.initialState framework.initialTime framework.exactRegime ∧
            framework.hydrodynamicInitialValueProblemDeterminesAt
              framework.selectedDensity framework.selectedCurrent
                framework.hydrodynamicFunctional framework.initialState
                  framework.initialTime framework.exactRegime ∧
              HydrodynamicReadout.RetainsEquationsSevenAndEight
                framework.selectedHydrodynamicReadout

theorem theorem_two_establishes_density_functional_hydrodynamics
    (framework : TimeDependentDensityFramework T)
    (determination : framework.EstablishedGaugeQualifiedDensityDetermination)
    (setup : framework.HydrodynamicSetup)
    (calculation : framework.HydrodynamicCalculation) :
    framework.EstablishedDensityHydrodynamics :=
  ⟨determination, setup, calculation, calculation determination setup⟩

theorem hydrodynamic_result_retains_continuity_force_and_both_initial_conditions
    (framework : TimeDependentDensityFramework T)
    (result : framework.EstablishedDensityHydrodynamics) :
    HydrodynamicReadout.RetainsEquationsSevenAndEight
      framework.selectedHydrodynamicReadout := by
  exact result.2.2.2.2.2.2.2

def DensityActionSetup
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.selectedDensity =
    framework.densityFromPotential framework.initialState
      framework.interaction framework.selectedPotential ∧
  framework.densityVRepresentableAt
    framework.selectedDensity framework.initialState framework.interaction
      framework.exactRegime ∧
  framework.potentialHasNoRemovableTimeOnlyPartAt
    framework.selectedPotential framework.initialTime framework.exactRegime

def DensityActionCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedGaugeQualifiedDensityDetermination →
    framework.DensityActionSetup →
      framework.actionRepresentedAsDensityFunctionalAt
          framework.densityAction framework.selectedDensity
            framework.selectedPotential framework.exactRegime ∧
        framework.densityActionDecomposesIntoUniversalAndExternalPotentialAt
            framework.densityAction framework.universalAction
              framework.selectedDensity framework.selectedPotential
                framework.exactRegime
          ∧ framework.universalDensityActionAt
              framework.universalAction framework.interaction
                framework.exactRegime ∧
            framework.exactDensityStationaryForActionAt
                framework.selectedDensity framework.densityAction
                  framework.exactRegime ∧
              DensityActionReadout.RetainsEquationsTenAndEleven
                framework.selectedDensityActionReadout

def EstablishedStationaryDensityAction
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedGaugeQualifiedDensityDetermination ∧
    framework.DensityActionSetup ∧
      framework.DensityActionCalculation ∧
      framework.actionRepresentedAsDensityFunctionalAt
          framework.densityAction framework.selectedDensity
            framework.selectedPotential framework.exactRegime ∧
        framework.densityActionDecomposesIntoUniversalAndExternalPotentialAt
            framework.densityAction framework.universalAction
              framework.selectedDensity framework.selectedPotential
                framework.exactRegime ∧
          framework.universalDensityActionAt
              framework.universalAction framework.interaction
                framework.exactRegime ∧
            framework.exactDensityStationaryForActionAt
                framework.selectedDensity framework.densityAction
                  framework.exactRegime ∧
              DensityActionReadout.RetainsEquationsTenAndEleven
                  framework.selectedDensityActionReadout ∧
                ¬framework.actionMinimumPrincipleAvailableAt
                  framework.densityAction framework.exactRegime

theorem theorem_three_establishes_stationary_density_action
    (framework : TimeDependentDensityFramework T)
    (determination : framework.EstablishedGaugeQualifiedDensityDetermination)
    (setup : framework.DensityActionSetup)
    (calculation : framework.DensityActionCalculation)
    (noMinimum :
      ¬framework.actionMinimumPrincipleAvailableAt
        framework.densityAction framework.exactRegime) :
    framework.EstablishedStationaryDensityAction :=
  by
    rcases calculation determination setup with
      ⟨represented, decomposed, universal, stationary, printedEquations⟩
    exact
      ⟨determination, setup, calculation, represented, decomposed, universal,
        stationary, printedEquations, noMinimum⟩

theorem stationary_action_retains_printed_universal_minus_external_formula
    (framework : TimeDependentDensityFramework T)
    (result : framework.EstablishedStationaryDensityAction) :
    DensityActionReadout.RetainsEquationsTenAndEleven
      framework.selectedDensityActionReadout := by
  exact result.2.2.2.2.2.2.2.1

theorem stationary_action_keeps_external_density_potential_coupling
    (framework : TimeDependentDensityFramework T)
    (result : framework.EstablishedStationaryDensityAction) :
    framework.selectedDensityActionReadout.totalDensityActionValue =
      framework.selectedDensityActionReadout.universalActionValue -
        framework.selectedDensityActionReadout.densityValue *
          framework.selectedDensityActionReadout.externalPotentialValue *
          framework.selectedDensityActionReadout.spacetimeMeasureValue := by
  have source :=
    (framework.stationary_action_retains_printed_universal_minus_external_formula
      result).1
  rw [source.2.2, source.2.1]

def EffectiveOrbitalSetup
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.noninteractingReferenceActionAt
    framework.noninteractingAction framework.selectedDensity
      framework.exactRegime

def EffectiveOrbitalCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedStationaryDensityAction →
    framework.EffectiveOrbitalSetup →
      framework.exchangeCorrelationActionDefinedAt
          framework.exchangeCorrelationAction framework.universalAction
            framework.noninteractingAction framework.selectedDensity
              framework.exactRegime ∧
        framework.effectivePotentialHasInteractingAndXCPartsAt
            framework.effectivePotential framework.selectedPotential
              framework.selectedDensity framework.exchangeCorrelationAction
                framework.exactRegime ∧
          framework.orbitalsSolveEffectiveEquationAt
              framework.selectedOrbitals framework.effectivePotential
                framework.exactRegime ∧
            framework.densityReconstructedFromOrbitalsAt
              framework.selectedDensity framework.selectedOrbitals
                framework.exactRegime ∧
              EffectiveOrbitalReadout.RetainsEquationsFifteenSixteenAndSeventeen
                framework.selectedEffectiveOrbitalReadout

def EstablishedTimeDependentKohnSham
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedStationaryDensityAction ∧
    framework.EffectiveOrbitalSetup ∧
      framework.EffectiveOrbitalCalculation ∧
      framework.exchangeCorrelationActionDefinedAt
          framework.exchangeCorrelationAction framework.universalAction
            framework.noninteractingAction framework.selectedDensity
              framework.exactRegime ∧
        framework.effectivePotentialHasInteractingAndXCPartsAt
            framework.effectivePotential framework.selectedPotential
              framework.selectedDensity framework.exchangeCorrelationAction
                framework.exactRegime ∧
          framework.orbitalsSolveEffectiveEquationAt
              framework.selectedOrbitals framework.effectivePotential
                framework.exactRegime ∧
            framework.densityReconstructedFromOrbitalsAt
              framework.selectedDensity framework.selectedOrbitals
                framework.exactRegime ∧
              EffectiveOrbitalReadout.RetainsEquationsFifteenSixteenAndSeventeen
                framework.selectedEffectiveOrbitalReadout

theorem theorem_four_establishes_exact_effective_orbital_construction
    (framework : TimeDependentDensityFramework T)
    (action : framework.EstablishedStationaryDensityAction)
    (setup : framework.EffectiveOrbitalSetup)
    (calculation : framework.EffectiveOrbitalCalculation) :
    framework.EstablishedTimeDependentKohnSham :=
  ⟨action, setup, calculation, calculation action setup⟩

theorem effective_orbitals_retain_printed_density_orbital_and_potential_equations
    (framework : TimeDependentDensityFramework T)
    (result : framework.EstablishedTimeDependentKohnSham) :
    EffectiveOrbitalReadout.RetainsEquationsFifteenSixteenAndSeventeen
      framework.selectedEffectiveOrbitalReadout := by
  exact result.2.2.2.2.2.2.2

theorem effective_potential_retains_separate_external_hartree_and_xc_terms
    (framework : TimeDependentDensityFramework T)
    (result : framework.EstablishedTimeDependentKohnSham) :
    framework.selectedEffectiveOrbitalReadout.effectivePotentialValue =
      framework.selectedEffectiveOrbitalReadout.externalPotentialValue +
        framework.selectedEffectiveOrbitalReadout.hartreeSourceDensityValue *
          framework.selectedEffectiveOrbitalReadout.interactionKernelValue +
        framework.selectedEffectiveOrbitalReadout.exchangeCorrelationDerivativeValue := by
  have potential :=
    (framework
      |>.effective_orbitals_retain_printed_density_orbital_and_potential_equations
        result).2.1
  rw [potential.2, potential.1]

def ExactSchemeComparisonCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedDensityHydrodynamics →
    framework.EstablishedStationaryDensityAction →
      framework.EstablishedTimeDependentKohnSham →
        framework.exactHydrodynamicActionOrbitalSchemesEquivalentAt
          framework.hydrodynamicFunctional framework.densityAction
            framework.selectedOrbitals framework.exactRegime

def EstablishedExactSchemeEquivalence
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedDensityHydrodynamics ∧
    framework.EstablishedStationaryDensityAction ∧
      framework.EstablishedTimeDependentKohnSham ∧
        framework.ExactSchemeComparisonCalculation ∧
          framework.exactHydrodynamicActionOrbitalSchemesEquivalentAt
            framework.hydrodynamicFunctional framework.densityAction
              framework.selectedOrbitals framework.exactRegime

theorem exact_routes_establish_equivalence_of_the_three_schemes
    (framework : TimeDependentDensityFramework T)
    (hydrodynamics : framework.EstablishedDensityHydrodynamics)
    (action : framework.EstablishedStationaryDensityAction)
    (orbitals : framework.EstablishedTimeDependentKohnSham)
    (calculation : framework.ExactSchemeComparisonCalculation) :
    framework.EstablishedExactSchemeEquivalence :=
  ⟨hydrodynamics, action, orbitals, calculation,
    calculation hydrodynamics action orbitals⟩

def GroundStateInitialExtensionSetup
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.initialStatesRangeOverNondegenerateGroundStatesAt
    framework.groundStateInitialDomain framework.interaction
      framework.exactRegime

def GroundStateInitialExtensionCalculation
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.GroundStateInitialExtensionSetup →
    framework.extendedInitialPotentialMapInvertibleUpToGaugeAt
        framework.groundStateInitialDomain framework.interaction
          framework.initialTime framework.exactRegime ∧
      framework.theoremsTwoThroughFourHoldOnExtendedDomainAt
          framework.groundStateInitialDomain framework.interaction
            framework.exactRegime ∧
        framework.stationaryGroundStateLimitRecoveredAt
          framework.groundStateInitialDomain framework.interaction
            framework.exactRegime

def EstablishedGroundStateInitialExtension
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.GroundStateInitialExtensionSetup ∧
    framework.GroundStateInitialExtensionCalculation ∧
      framework.extendedInitialPotentialMapInvertibleUpToGaugeAt
          framework.groundStateInitialDomain framework.interaction
            framework.initialTime framework.exactRegime ∧
        framework.theoremsTwoThroughFourHoldOnExtendedDomainAt
            framework.groundStateInitialDomain framework.interaction
              framework.exactRegime ∧
          framework.stationaryGroundStateLimitRecoveredAt
            framework.groundStateInitialDomain framework.interaction
              framework.exactRegime

theorem nondegenerate_ground_state_extension_establishes_stationary_limit
    (framework : TimeDependentDensityFramework T)
    (setup : framework.GroundStateInitialExtensionSetup)
    (calculation : framework.GroundStateInitialExtensionCalculation) :
    framework.EstablishedGroundStateInitialExtension :=
  ⟨setup, calculation, calculation setup⟩

def QualifiedScope
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.functionalsDefinedOnlyForVRepresentableDensitiesAt
      framework.initialState framework.interaction framework.exactRegime ∧
    ¬framework.vRepresentableDomainCharacterizedAt
      framework.initialState framework.interaction framework.exactRegime ∧
    framework.functionalsShareFixedInitialStateAt
      framework.initialState framework.exactRegime ∧
    framework.functionalsDependOnInteractionAt
      framework.interaction framework.exactRegime ∧
    framework.EstablishedGroundStateInitialExtension ∧
    framework.EstablishedExactSchemeEquivalence ∧
      ¬framework.practicalApproximationProvidedForExactFunctionalsAt
        framework.exactRegime

theorem scope_retains_representability_initial_state_and_practical_limits
    (framework : TimeDependentDensityFramework T)
    (representableOnly :
      framework.functionalsDefinedOnlyForVRepresentableDensitiesAt
        framework.initialState framework.interaction framework.exactRegime)
    (domainOpen :
      ¬framework.vRepresentableDomainCharacterizedAt
        framework.initialState framework.interaction framework.exactRegime)
    (fixedInitial :
      framework.functionalsShareFixedInitialStateAt
        framework.initialState framework.exactRegime)
    (interactionDependent :
      framework.functionalsDependOnInteractionAt
        framework.interaction framework.exactRegime)
    (groundStateExtension :
      framework.EstablishedGroundStateInitialExtension)
    (exactSchemeEquivalence :
      framework.EstablishedExactSchemeEquivalence)
    (noPracticalConstruction :
      ¬framework.practicalApproximationProvidedForExactFunctionalsAt
        framework.exactRegime) :
    framework.QualifiedScope :=
  ⟨representableOnly, domainOpen, fixedInitial, interactionDependent,
    groundStateExtension, exactSchemeEquivalence, noPracticalConstruction⟩

def CompleteScopedResult
    (framework : TimeDependentDensityFramework T) : Prop :=
  framework.EstablishedGaugeQualifiedDensityDetermination ∧
    framework.EstablishedDensityHydrodynamics ∧
      framework.EstablishedStationaryDensityAction ∧
        framework.EstablishedTimeDependentKohnSham ∧
          framework.QualifiedScope

theorem all_four_theorems_and_scope_establish_complete_result
    (framework : TimeDependentDensityFramework T)
    (determination : framework.EstablishedGaugeQualifiedDensityDetermination)
    (hydrodynamics : framework.EstablishedDensityHydrodynamics)
    (action : framework.EstablishedStationaryDensityAction)
    (orbitals : framework.EstablishedTimeDependentKohnSham)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨determination, hydrodynamics, action, orbitals, scope⟩

/--
The shared density-potential route keeps the actual fixed initial condition,
interaction, analytic potential domain, additive time gauge, and source
Taylor/current/continuity/boundary calculation. Static energy minimization
and global representability are not selected.
-/
def toDensityPotentialGaugeContext
    (framework : TimeDependentDensityFramework T) :
    DensityPotentialGaugeContext
      T.Potential T.Potential T.Density
        (FixedEvolutionCondition T) T.Interaction T.Regime where
  selectedDescription := framework.selectedPotential
  selectedPotential := framework.selectedPotential
  selectedDensity :=
    framework.densityFromPotential
      framework.initialState framework.interaction framework.selectedPotential
  selectedCondition := framework.selectedCondition
  selectedSystem := framework.interaction
  selectedRegime := framework.exactRegime
  selectedBranch := .fixedInitialStateTimeDependentGauge
  potentialOf := id
  densityOf := framework.gaugeDeterminationContext.reduce
  validity.validAt := fun interaction regime =>
    interaction = framework.interaction /\
      regime = framework.exactRegime /\
        framework.fixedInteractionAt interaction regime
  conditionFixedAt := fun condition interaction regime =>
    condition = framework.selectedCondition /\
      interaction = framework.interaction /\
        regime = framework.exactRegime /\
          framework.fixedInitialStateAt
              condition.initialState condition.initialTime regime /\
            framework.fixedInteractionAt interaction regime
  gaugeBranchAppliesAt := fun branch condition interaction regime =>
    branch = .fixedInitialStateTimeDependentGauge /\
      condition = framework.selectedCondition /\
        interaction = framework.interaction /\
          regime = framework.exactRegime /\
            framework.potentialTimeAnalyticAt
              framework.selectedPotential condition.initialTime regime
  descriptionAdmissibleAt := fun potential condition interaction regime =>
    condition = framework.selectedCondition /\
      interaction = framework.interaction /\
        regime = framework.exactRegime /\
          framework.gaugeDeterminationContext.admissible potential condition
  gaugeEquivalentAt := fun first second condition interaction regime =>
    interaction = framework.interaction /\
      regime = framework.exactRegime /\
        framework.potentialGaugeEquivalentAt
          first second condition.initialTime regime
  sourceSeparationCalculationCompletedAt :=
    fun branch description potential density condition interaction regime =>
      branch = .fixedInitialStateTimeDependentGauge /\
        description = framework.selectedPotential /\
          potential = framework.selectedPotential /\
            density =
                framework.densityFromPotential
                  framework.initialState framework.interaction
                    framework.selectedPotential /\
              condition = framework.selectedCondition /\
                interaction = framework.interaction /\
                  regime = framework.exactRegime /\
                    framework.GaugeEquivalenceCalculation /\
                      framework.TaylorCurrentSeparationCalculation /\
                        framework.ContinuityDensitySeparationCalculation /\
                          framework.BoundaryReductioCalculation /\
                            framework.AllPrintedEquationSixDensitySeparationFormulas

theorem
    theorem_one_realizes_nonvacuous_time_gauge_density_potential_determination
    (framework : TimeDependentDensityFramework T)
    (established : framework.EstablishedGaugeQualifiedDensityDetermination) :
    framework.toDensityPotentialGaugeContext
      |>.NonvacuousDensityPotentialGaugeDeterminationAt := by
  obtain ⟨setup, gauge, taylor, continuity, boundary, equationSix,
      classification, _waveFunction, _observable⟩ := established
  obtain ⟨fixedInitial, fixedInteraction, selectedAdmissible,
      _falloff⟩ := setup
  have selectedAnalytic :=
    selectedAdmissible.2.1
  have sharedClassification :
      framework.toDensityPotentialGaugeContext.toGaugeDeterminationContext
        |>.ReducedClassificationLawUpToAt framework.selectedCondition := by
    intro left right leftAdmissible rightAdmissible
    change
      framework.densityFromPotential framework.initialState framework.interaction left =
          framework.densityFromPotential framework.initialState framework.interaction right ↔
        framework.interaction = framework.interaction /\
          framework.exactRegime = framework.exactRegime /\
            framework.potentialGaugeEquivalentAt
              left right framework.initialTime framework.exactRegime
    have leftOriginal :
        framework.gaugeDeterminationContext.admissible
          left framework.selectedCondition :=
      leftAdmissible.2.2.2
    have rightOriginal :
        framework.gaugeDeterminationContext.admissible
          right framework.selectedCondition :=
      rightAdmissible.2.2.2
    constructor
    · intro equal
      exact
        ⟨rfl, rfl,
          (classification.2 left right leftOriginal rightOriginal).mp equal⟩
    · intro equivalent
      exact
        (classification.2 left right leftOriginal rightOriginal).mpr
          equivalent.2.2
  refine ⟨?_, ?_, ?_⟩
  · have analytic :
        framework.potentialTimeAnalyticAt
          framework.selectedPotential framework.initialTime
            framework.exactRegime := selectedAnalytic
    change
      (_ /\ _ /\ _) /\
        (_ /\ _ /\ _ /\ _ /\ _) /\
          (_ /\ _ /\ _ /\ _ /\ _) /\
            (_ /\ _ /\ _ /\ _) /\
              _ = _ /\ _ = _
    exact
      ⟨⟨rfl, rfl, fixedInteraction⟩,
        ⟨rfl, rfl, rfl, fixedInitial, fixedInteraction⟩,
        ⟨rfl, rfl, rfl, rfl, analytic⟩,
        ⟨rfl, rfl, rfl, selectedAdmissible⟩,
        rfl, rfl⟩
  · simp [toDensityPotentialGaugeContext, gauge, taylor, continuity,
      boundary, equationSix]
  · exact
      ⟨⟨framework.selectedPotential,
          by
            simp [DensityPotentialGaugeContext.toGaugeDeterminationContext,
              toDensityPotentialGaugeContext, selectedAdmissible]⟩,
        sharedClassification⟩

theorem
    runge_gross_source_derivation_realizes_shared_source_density_potential_explanation
    (framework : TimeDependentDensityFramework T)
    (source :
      framework.RungeGrossDensityDeterminationDerivationObtains
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio) :
    framework.toDensityPotentialGaugeContext
      |>.SourceStructuralDensityPotentialGaugeExplanationAt
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio
          framework.RungeGrossDensityDeterminationDerivationObtains := by
  obtain ⟨setup, gauge, taylor, continuity, boundary, consequences⟩ := source
  have equationSix :=
    framework.taylor_continuity_boundary_route_retains_printed_equation_six
      setup.2.2.2 taylor continuity boundary
  have established :=
    framework.theorem_one_establishes_gauge_qualified_density_determination
      setup gauge taylor continuity boundary equationSix consequences
  exact
    framework.toDensityPotentialGaugeContext
      |>.source_derivation_and_nonvacuous_density_potential_gauge_realize_source_explanation
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio
          framework.RungeGrossDensityDeterminationDerivationObtains
            ⟨setup, gauge, taylor, continuity, boundary, consequences⟩
              (framework
                |>.theorem_one_realizes_nonvacuous_time_gauge_density_potential_determination
                  established)

theorem shared_source_runge_gross_density_route_retains_full_original_derivation
    (framework : TimeDependentDensityFramework T)
    (explanation :
      framework.toDensityPotentialGaugeContext
        |>.SourceStructuralDensityPotentialGaugeExplanationAt
          .timeAnalyticTaylorCurrentContinuityBoundaryReductio
            framework.RungeGrossDensityDeterminationDerivationObtains) :
    framework.PotentialDomainSetup /\
      framework.GaugeEquivalenceCalculation /\
        framework.TaylorCurrentSeparationCalculation /\
          framework.ContinuityDensitySeparationCalculation /\
            framework.BoundaryReductioCalculation /\
              framework.DensityFunctionalConsequenceCalculation :=
  (framework.toDensityPotentialGaugeContext
    |>.source_structural_density_potential_gauge_explanation_exposes_derivation
      (sourceDerivation :=
        .timeAnalyticTaylorCurrentContinuityBoundaryReductio)
      (derivationObtains :=
        framework.RungeGrossDensityDeterminationDerivationObtains)
      explanation)

theorem shared_runge_gross_density_route_retains_equation_six_and_open_scope
    (framework : TimeDependentDensityFramework T)
    (complete : framework.CompleteScopedResult) :
    (framework.toDensityPotentialGaugeContext
        |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
      framework.AllPrintedEquationSixDensitySeparationFormulas /\
        ¬framework.vRepresentableDomainCharacterizedAt
            framework.initialState framework.interaction framework.exactRegime /\
          ¬framework.practicalApproximationProvidedForExactFunctionalsAt
            framework.exactRegime := by
  have established := complete.1
  have scope := complete.2.2.2.2
  exact
    ⟨framework
        |>.theorem_one_realizes_nonvacuous_time_gauge_density_potential_determination
          established,
      framework
        |>.established_gauge_qualified_determination_retains_printed_equation_six
          established,
      scope.2.1, scope.2.2.2.2.2.2⟩

namespace Countermodels

def physicalTaylorCurrentReadout : TaylorCurrentReadout where
  minimalPotentialDifferenceOrder := 1
  currentDifferenceDerivativeOrder := 2
  densityDifferenceDerivativeOrder := 3
  initialDensityValue := 2
  potentialDifferenceGradientValue := 3
  weightedGradientValue := 6
  currentDifferenceDerivativeValue := 6
  weightedDivergenceValue := 4
  densityDifferenceDerivativeValue := -4

theorem original_taylor_current_and_continuity_equations_have_distinct_derivative_orders :
    TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
        physicalTaylorCurrentReadout 1 ∧
      TaylorCurrentReadout.HasPrintedContinuityDensityEquation
        physicalTaylorCurrentReadout ∧
        physicalTaylorCurrentReadout.currentDifferenceDerivativeOrder = 2 ∧
          physicalTaylorCurrentReadout.densityDifferenceDerivativeOrder = 3 ∧
            physicalTaylorCurrentReadout.densityDifferenceDerivativeValue =
              -4 := by
  norm_num [TaylorCurrentReadout.HasPrintedTaylorCurrentEquation,
    TaylorCurrentReadout.HasPrintedContinuityDensityEquation,
    physicalTaylorCurrentReadout]

def nonzeroCurrentWithWrongDerivativeOrder : TaylorCurrentReadout :=
  { physicalTaylorCurrentReadout with
    currentDifferenceDerivativeOrder := 1 }

def HasNonzeroWeightedCurrentDifference
    (readout : TaylorCurrentReadout) : Prop :=
  0 < readout.initialDensityValue ∧
    readout.currentDifferenceDerivativeValue =
        readout.initialDensityValue *
          readout.potentialDifferenceGradientValue ∧
      readout.currentDifferenceDerivativeValue ≠ 0

theorem nonzero_current_difference_does_not_supply_the_printed_taylor_derivative_order :
    HasNonzeroWeightedCurrentDifference nonzeroCurrentWithWrongDerivativeOrder ∧
      nonzeroCurrentWithWrongDerivativeOrder.currentDifferenceDerivativeOrder =
          1 ∧
        ¬TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
          nonzeroCurrentWithWrongDerivativeOrder 1 := by
  norm_num [HasNonzeroWeightedCurrentDifference,
    TaylorCurrentReadout.HasPrintedTaylorCurrentEquation,
    nonzeroCurrentWithWrongDerivativeOrder, physicalTaylorCurrentReadout]

def taylorCurrentWithWrongContinuitySign : TaylorCurrentReadout :=
  { physicalTaylorCurrentReadout with
    densityDifferenceDerivativeValue := 4 }

theorem printed_current_derivative_does_not_supply_the_signed_continuity_equation :
    TaylorCurrentReadout.HasPrintedTaylorCurrentEquation
        taylorCurrentWithWrongContinuitySign 1 ∧
      taylorCurrentWithWrongContinuitySign.densityDifferenceDerivativeValue =
          4 ∧
        ¬TaylorCurrentReadout.HasPrintedContinuityDensityEquation
          taylorCurrentWithWrongContinuitySign := by
  norm_num [TaylorCurrentReadout.HasPrintedTaylorCurrentEquation,
    TaylorCurrentReadout.HasPrintedContinuityDensityEquation,
    taylorCurrentWithWrongContinuitySign, physicalTaylorCurrentReadout]

def physicalBoundaryIntegrationReadout : BoundaryIntegrationReadout where
  initialDensityValue := 2
  potentialDifferenceGradientValue := 3
  weightedGradientSquareBulkIntegralValue := 18
  weightedDivergenceIntegralValue := -18
  boundarySurfaceFluxValue := 0

theorem occupied_support_and_zero_surface_realize_the_original_boundary_reductio :
    BoundaryIntegrationReadout.RetainsPrintedBoundaryReductio
        physicalBoundaryIntegrationReadout physicalTaylorCurrentReadout ∧
      BoundaryIntegrationReadout.weightedGradientSquareBulkIntegralValue
          physicalBoundaryIntegrationReadout = 18 ∧
        physicalBoundaryIntegrationReadout.weightedDivergenceIntegralValue =
          -18 := by
  norm_num [BoundaryIntegrationReadout.RetainsPrintedBoundaryReductio,
    BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity,
    BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient,
    BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux,
    BoundaryIntegrationReadout.MatchesSelectedTaylorCurrentReadout,
    physicalBoundaryIntegrationReadout, physicalTaylorCurrentReadout]

def occupiedGradientCanceledByBoundaryFlux : BoundaryIntegrationReadout :=
  { physicalBoundaryIntegrationReadout with
    weightedDivergenceIntegralValue := 0
    boundarySurfaceFluxValue := 18 }

def HasNonzeroWeightedDivergence
    (readout : BoundaryIntegrationReadout) : Prop :=
  readout.weightedDivergenceIntegralValue ≠ 0

theorem occupied_nonconstant_gradient_does_not_force_nonzero_divergence_without_boundary_falloff :
    BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
        occupiedGradientCanceledByBoundaryFlux ∧
      BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
        occupiedGradientCanceledByBoundaryFlux ∧
        occupiedGradientCanceledByBoundaryFlux.boundarySurfaceFluxValue =
            18 ∧
          ¬HasNonzeroWeightedDivergence
            occupiedGradientCanceledByBoundaryFlux := by
  norm_num [BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity,
    BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient,
    HasNonzeroWeightedDivergence, occupiedGradientCanceledByBoundaryFlux,
    physicalBoundaryIntegrationReadout]

def nonconstantGradientOutsideOccupiedDensity : BoundaryIntegrationReadout :=
  { physicalBoundaryIntegrationReadout with
    initialDensityValue := 0
    weightedGradientSquareBulkIntegralValue := 0
    weightedDivergenceIntegralValue := 0 }

theorem vanishing_surface_and_nonconstant_potential_do_not_supply_occupied_density_support :
    BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
        nonconstantGradientOutsideOccupiedDensity ∧
      BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux
        nonconstantGradientOutsideOccupiedDensity ∧
        BoundaryIntegrationReadout.potentialDifferenceGradientValue
            nonconstantGradientOutsideOccupiedDensity = 3 ∧
          ¬BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
            nonconstantGradientOutsideOccupiedDensity := by
  norm_num [BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity,
    BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux,
    BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient,
    nonconstantGradientOutsideOccupiedDensity,
    physicalBoundaryIntegrationReadout]

def occupiedGradientWithMissingIntegrationIdentity :
    BoundaryIntegrationReadout :=
  { physicalBoundaryIntegrationReadout with
    weightedDivergenceIntegralValue := 0 }

theorem occupied_support_and_falloff_do_not_supply_integration_by_parts :
    BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient
        occupiedGradientWithMissingIntegrationIdentity ∧
      BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux
        occupiedGradientWithMissingIntegrationIdentity ∧
        ¬BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity
          occupiedGradientWithMissingIntegrationIdentity := by
  norm_num [BoundaryIntegrationReadout.HasOccupiedNonconstantPotentialGradient,
    BoundaryIntegrationReadout.HasVanishingBoundarySurfaceFlux,
    BoundaryIntegrationReadout.HasPrintedIntegrationByPartsIdentity,
    occupiedGradientWithMissingIntegrationIdentity,
    physicalBoundaryIntegrationReadout]

structure AnalyticPotentialComparisonReadout where
  potentialDifferenceTaylorCoefficientAt : Nat → Real
  laterPotentialDifferenceValue : Real
  analyticContinuationResidualValue : Real

def HasAllVanishingInitialTaylorCoefficients
    (readout : AnalyticPotentialComparisonReadout) : Prop :=
  ∀ order, readout.potentialDifferenceTaylorCoefficientAt order = 0

def IsAdmissiblyTimeAnalytic
    (readout : AnalyticPotentialComparisonReadout) : Prop :=
  readout.analyticContinuationResidualValue = 0 ∧
    (HasAllVanishingInitialTaylorCoefficients readout →
      readout.laterPotentialDifferenceValue = 0)

def flatButNonanalyticPotentialDifference :
    AnalyticPotentialComparisonReadout where
  potentialDifferenceTaylorCoefficientAt := fun _ => 0
  laterPotentialDifferenceValue := 1
  analyticContinuationResidualValue := 1

theorem identical_taylor_jets_do_not_determine_nonanalytic_future_potentials :
    HasAllVanishingInitialTaylorCoefficients
        flatButNonanalyticPotentialDifference ∧
      flatButNonanalyticPotentialDifference.laterPotentialDifferenceValue =
          1 ∧
        ¬IsAdmissiblyTimeAnalytic
          flatButNonanalyticPotentialDifference := by
  constructor
  · intro order
    rfl
  · norm_num [IsAdmissiblyTimeAnalytic,
      flatButNonanalyticPotentialDifference]

structure TimeDependentGaugeReadout where
  initialReferenceFirstPotentialValue : Real
  initialReferenceSecondPotentialValue : Real
  initialShiftedFirstPotentialValue : Real
  initialShiftedSecondPotentialValue : Real
  laterReferenceFirstPotentialValue : Real
  laterReferenceSecondPotentialValue : Real
  laterShiftedFirstPotentialValue : Real
  laterShiftedSecondPotentialValue : Real
  initialTimeOnlyShiftValue : Real
  laterTimeOnlyShiftValue : Real
  initialPhaseDerivativeValue : Real
  laterPhaseDerivativeValue : Real
  referenceDensityValue : Real
  shiftedDensityValue : Real

def HasPrintedTimeDependentGaugeAndPhase
    (readout : TimeDependentGaugeReadout) : Prop :=
  readout.initialShiftedFirstPotentialValue -
        readout.initialReferenceFirstPotentialValue =
      readout.initialTimeOnlyShiftValue ∧
    readout.initialShiftedSecondPotentialValue -
          readout.initialReferenceSecondPotentialValue =
        readout.initialTimeOnlyShiftValue ∧
      readout.laterShiftedFirstPotentialValue -
            readout.laterReferenceFirstPotentialValue =
          readout.laterTimeOnlyShiftValue ∧
        readout.laterShiftedSecondPotentialValue -
              readout.laterReferenceSecondPotentialValue =
            readout.laterTimeOnlyShiftValue ∧
          readout.initialPhaseDerivativeValue =
              readout.initialTimeOnlyShiftValue ∧
            readout.laterPhaseDerivativeValue =
                readout.laterTimeOnlyShiftValue ∧
              readout.referenceDensityValue = readout.shiftedDensityValue

def HasTimeIndependentGaugeShift
    (readout : TimeDependentGaugeReadout) : Prop :=
  readout.initialTimeOnlyShiftValue = readout.laterTimeOnlyShiftValue

def genuinelyTimeDependentGaugeShift : TimeDependentGaugeReadout where
  initialReferenceFirstPotentialValue := 0
  initialReferenceSecondPotentialValue := 1
  initialShiftedFirstPotentialValue := 2
  initialShiftedSecondPotentialValue := 3
  laterReferenceFirstPotentialValue := 1
  laterReferenceSecondPotentialValue := 2
  laterShiftedFirstPotentialValue := 4
  laterShiftedSecondPotentialValue := 5
  initialTimeOnlyShiftValue := 2
  laterTimeOnlyShiftValue := 3
  initialPhaseDerivativeValue := 2
  laterPhaseDerivativeValue := 3
  referenceDensityValue := 1
  shiftedDensityValue := 1

theorem time_only_gauge_equivalence_does_not_mean_a_time_independent_constant :
    HasPrintedTimeDependentGaugeAndPhase genuinelyTimeDependentGaugeShift ∧
      genuinelyTimeDependentGaugeShift.initialTimeOnlyShiftValue = 2 ∧
        genuinelyTimeDependentGaugeShift.laterTimeOnlyShiftValue = 3 ∧
          ¬HasTimeIndependentGaugeShift genuinelyTimeDependentGaugeShift := by
  norm_num [HasPrintedTimeDependentGaugeAndPhase,
    HasTimeIndependentGaugeShift, genuinelyTimeDependentGaugeShift]
  exact ⟨rfl, rfl⟩

def physicalHydrodynamicReadout : HydrodynamicReadout where
  fixedInitialDensityValue := 2
  fixedInitialCurrentValue := 3
  selectedInitialDensityValue := 2
  selectedInitialCurrentValue := 3
  densityTimeDerivativeValue := -5
  currentDivergenceValue := 5
  currentTimeDerivativeValue := 7
  densityFunctionalForceValue := 7

theorem original_hydrodynamic_equations_retain_both_initial_conditions :
    HydrodynamicReadout.RetainsEquationsSevenAndEight
        physicalHydrodynamicReadout ∧
      physicalHydrodynamicReadout.fixedInitialCurrentValue = 3 ∧
        physicalHydrodynamicReadout.densityTimeDerivativeValue = -5 := by
  norm_num [HydrodynamicReadout.RetainsEquationsSevenAndEight,
    physicalHydrodynamicReadout]

def matchingDensityWithDifferentInitialCurrent : HydrodynamicReadout :=
  { physicalHydrodynamicReadout with selectedInitialCurrentValue := 4 }

def HasFixedInitialDensityAndHydrodynamicEquations
    (readout : HydrodynamicReadout) : Prop :=
  readout.selectedInitialDensityValue = readout.fixedInitialDensityValue ∧
    readout.densityTimeDerivativeValue = -readout.currentDivergenceValue ∧
      readout.currentTimeDerivativeValue = readout.densityFunctionalForceValue

theorem a_fixed_initial_density_does_not_fix_the_initial_current :
    HasFixedInitialDensityAndHydrodynamicEquations
        matchingDensityWithDifferentInitialCurrent ∧
      matchingDensityWithDifferentInitialCurrent.selectedInitialCurrentValue =
          4 ∧
        ¬HydrodynamicReadout.RetainsEquationsSevenAndEight
          matchingDensityWithDifferentInitialCurrent := by
  norm_num [HasFixedInitialDensityAndHydrodynamicEquations,
    HydrodynamicReadout.RetainsEquationsSevenAndEight,
    matchingDensityWithDifferentInitialCurrent,
    physicalHydrodynamicReadout]

def physicalStationaryDensityAction : DensityActionReadout where
  densityValue := 2
  externalPotentialValue := 3
  spacetimeMeasureValue := 1
  externalDensityPotentialCouplingValue := 6
  universalActionValue := 10
  totalDensityActionValue := 4
  firstDensityVariationValue := 0
  secondDensityVariationValue := -2
  selectedInteractionValue := 1
  comparisonInteractionValue := 2
  comparisonUniversalActionValue := 14

theorem original_density_action_retains_external_coupling_and_interaction_dependence :
    DensityActionReadout.RetainsEquationsTenAndEleven
        physicalStationaryDensityAction ∧
      DensityActionReadout.HasInteractionDependentUniversalAction
        physicalStationaryDensityAction ∧
        physicalStationaryDensityAction.externalDensityPotentialCouplingValue =
            6 ∧
          physicalStationaryDensityAction.totalDensityActionValue = 4 := by
  norm_num [DensityActionReadout.RetainsEquationsTenAndEleven,
    DensityActionReadout.HasPrintedActionDecomposition,
    DensityActionReadout.HasPrintedStationaryDensityVariation,
    DensityActionReadout.HasInteractionDependentUniversalAction,
    physicalStationaryDensityAction]
  rfl

def stationaryDensityWithWrongActionDecomposition : DensityActionReadout :=
  { physicalStationaryDensityAction with totalDensityActionValue := 5 }

theorem stationarity_does_not_supply_the_universal_minus_external_density_action :
    DensityActionReadout.HasPrintedStationaryDensityVariation
        stationaryDensityWithWrongActionDecomposition ∧
      stationaryDensityWithWrongActionDecomposition.totalDensityActionValue =
          5 ∧
        ¬DensityActionReadout.HasPrintedActionDecomposition
          stationaryDensityWithWrongActionDecomposition := by
  norm_num [DensityActionReadout.HasPrintedStationaryDensityVariation,
    DensityActionReadout.HasPrintedActionDecomposition,
    stationaryDensityWithWrongActionDecomposition,
    physicalStationaryDensityAction]
  intro impossible
  change (5 : Real) = 4 at impossible
  norm_num at impossible

def HasInteractionIndependentUniversalAction
    (readout : DensityActionReadout) : Prop :=
  readout.universalActionValue = readout.comparisonUniversalActionValue

theorem universal_density_action_is_not_independent_of_the_particle_interaction :
    DensityActionReadout.HasPrintedActionDecomposition
        physicalStationaryDensityAction ∧
      DensityActionReadout.HasInteractionDependentUniversalAction
        physicalStationaryDensityAction ∧
        ¬HasInteractionIndependentUniversalAction
          physicalStationaryDensityAction := by
  have source :=
    original_density_action_retains_external_coupling_and_interaction_dependence
  exact ⟨source.1.1, source.2.1, source.2.1.2⟩

def HasNonnegativeSecondActionVariation
    (readout : DensityActionReadout) : Prop :=
  0 ≤ readout.secondDensityVariationValue

theorem the_printed_stationary_density_action_allows_negative_second_variation :
    DensityActionReadout.RetainsEquationsTenAndEleven
        physicalStationaryDensityAction ∧
      physicalStationaryDensityAction.secondDensityVariationValue = -2 ∧
        ¬HasNonnegativeSecondActionVariation
          physicalStationaryDensityAction := by
  refine
    ⟨original_density_action_retains_external_coupling_and_interaction_dependence.1,
      ?_, ?_⟩
  · norm_num [physicalStationaryDensityAction]
  · norm_num [HasNonnegativeSecondActionVariation,
      physicalStationaryDensityAction]

def physicalEffectiveOrbitalReadout : EffectiveOrbitalReadout where
  firstOrbitalRealValue := 1
  firstOrbitalImaginaryValue := 0
  secondOrbitalRealValue := 0
  secondOrbitalImaginaryValue := 1
  firstOrbitalTimeDerivativeRealValue := 0
  firstOrbitalTimeDerivativeImaginaryValue := -6
  secondOrbitalTimeDerivativeRealValue := 6
  secondOrbitalTimeDerivativeImaginaryValue := 0
  firstOrbitalLaplacianRealValue := 0
  firstOrbitalLaplacianImaginaryValue := 0
  secondOrbitalLaplacianRealValue := 0
  secondOrbitalLaplacianImaginaryValue := 0
  reconstructedDensityValue := 2
  interactionKernelValue := 1
  hartreeSourceDensityValue := 2
  hartreePotentialValue := 2
  externalPotentialValue := 1
  exchangeCorrelationDerivativeValue := 3
  effectivePotentialValue := 6

theorem original_effective_orbitals_realize_density_hartree_xc_and_both_orbital_equations :
    EffectiveOrbitalReadout.RetainsEquationsFifteenSixteenAndSeventeen
        physicalEffectiveOrbitalReadout ∧
      physicalEffectiveOrbitalReadout.reconstructedDensityValue = 2 ∧
        physicalEffectiveOrbitalReadout.hartreePotentialValue = 2 ∧
          physicalEffectiveOrbitalReadout.exchangeCorrelationDerivativeValue =
              3 ∧
            physicalEffectiveOrbitalReadout.effectivePotentialValue = 6 := by
  norm_num [EffectiveOrbitalReadout.RetainsEquationsFifteenSixteenAndSeventeen,
    EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula,
    EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula,
    EffectiveOrbitalReadout.HasPrintedSingleParticleOrbitalEquations,
    physicalEffectiveOrbitalReadout]

def densityOrbitalsWithoutTheirEvolutionEquation : EffectiveOrbitalReadout :=
  { physicalEffectiveOrbitalReadout with
    firstOrbitalTimeDerivativeImaginaryValue := 0 }

theorem reconstructed_density_does_not_supply_the_single_particle_orbital_equations :
    EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula
        densityOrbitalsWithoutTheirEvolutionEquation ∧
      EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
        densityOrbitalsWithoutTheirEvolutionEquation ∧
        ¬EffectiveOrbitalReadout.HasPrintedSingleParticleOrbitalEquations
          densityOrbitalsWithoutTheirEvolutionEquation := by
  norm_num [EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula,
    EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula,
    EffectiveOrbitalReadout.HasPrintedSingleParticleOrbitalEquations,
    densityOrbitalsWithoutTheirEvolutionEquation,
    physicalEffectiveOrbitalReadout]

def externalAndHartreeWithoutExchangeCorrelation : EffectiveOrbitalReadout :=
  { physicalEffectiveOrbitalReadout with effectivePotentialValue := 3 }

def HasOnlyExternalAndHartreePotential
    (readout : EffectiveOrbitalReadout) : Prop :=
  readout.effectivePotentialValue =
    readout.externalPotentialValue + readout.hartreePotentialValue

theorem external_and_hartree_terms_do_not_supply_the_exchange_correlation_action_derivative :
    EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula
        externalAndHartreeWithoutExchangeCorrelation ∧
      HasOnlyExternalAndHartreePotential
        externalAndHartreeWithoutExchangeCorrelation ∧
        EffectiveOrbitalReadout.exchangeCorrelationDerivativeValue
            externalAndHartreeWithoutExchangeCorrelation = 3 ∧
          ¬EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
            externalAndHartreeWithoutExchangeCorrelation := by
  norm_num [EffectiveOrbitalReadout.HasPrintedOrbitalDensityFormula,
    EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula,
    HasOnlyExternalAndHartreePotential,
    externalAndHartreeWithoutExchangeCorrelation,
    physicalEffectiveOrbitalReadout]

def effectivePotentialWithWrongHartreeIntegral : EffectiveOrbitalReadout :=
  { physicalEffectiveOrbitalReadout with
    hartreePotentialValue := 1
    effectivePotentialValue := 5 }

def HasSummedExternalHartreeAndExchangeCorrelationValues
    (readout : EffectiveOrbitalReadout) : Prop :=
  readout.effectivePotentialValue =
    readout.externalPotentialValue + readout.hartreePotentialValue +
      readout.exchangeCorrelationDerivativeValue

theorem a_named_hartree_contribution_does_not_supply_its_density_interaction_integral :
    HasSummedExternalHartreeAndExchangeCorrelationValues
        effectivePotentialWithWrongHartreeIntegral ∧
      effectivePotentialWithWrongHartreeIntegral.hartreePotentialValue = 1 ∧
        ¬EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula
          effectivePotentialWithWrongHartreeIntegral := by
  norm_num [HasSummedExternalHartreeAndExchangeCorrelationValues,
    EffectiveOrbitalReadout.HasPrintedEffectivePotentialFormula,
    effectivePotentialWithWrongHartreeIntegral,
    physicalEffectiveOrbitalReadout]

structure DensityRepresentabilityReadout where
  selectedDensityValue : Real
  otherCandidateDensityValue : Real
  selectedPotentialRealizationResidualValue : Real
  otherPotentialRealizationResidualValue : Real

def HasSelectedVRepresentableDensity
    (readout : DensityRepresentabilityReadout) : Prop :=
  0 < readout.selectedDensityValue ∧
    readout.selectedPotentialRealizationResidualValue = 0

def HasUniversallyVRepresentableCandidates
    (readout : DensityRepresentabilityReadout) : Prop :=
  readout.selectedPotentialRealizationResidualValue = 0 ∧
    readout.otherPotentialRealizationResidualValue = 0

def selectedRepresentableDensityWithOpenOtherCandidate :
    DensityRepresentabilityReadout where
  selectedDensityValue := 2
  otherCandidateDensityValue := 3
  selectedPotentialRealizationResidualValue := 0
  otherPotentialRealizationResidualValue := 1

theorem selected_density_representability_does_not_characterize_all_candidate_densities :
    HasSelectedVRepresentableDensity
        selectedRepresentableDensityWithOpenOtherCandidate ∧
      DensityRepresentabilityReadout.otherCandidateDensityValue
          selectedRepresentableDensityWithOpenOtherCandidate = 3 ∧
        ¬HasUniversallyVRepresentableCandidates
          selectedRepresentableDensityWithOpenOtherCandidate := by
  norm_num [HasSelectedVRepresentableDensity,
    HasUniversallyVRepresentableCandidates,
    selectedRepresentableDensityWithOpenOtherCandidate]

structure ReducedEquationSixModel where
  minimalTaylorDifferenceOrder : Nat
  initialDensityValue : Real
  potentialJetGradientValue : Real
  weightedGradientValue : Real
  divergenceValue : Real
  densityDifferenceDerivativeValue : Real
  divergenceRightHandSideValue : Real
  namedDensitySeparationResidualValue : Real

/--
A label saying that a density derivative was distinguished carries no
equation-(6) value content by itself.
-/
def hasNamedDensityDerivativeSeparation
    (model : ReducedEquationSixModel) : Prop :=
  0 < model.initialDensityValue ∧
    model.weightedGradientValue =
        model.initialDensityValue * model.potentialJetGradientValue ∧
      model.namedDensitySeparationResidualValue = 0

def realizesPrintedEquationSix
    (model : ReducedEquationSixModel) : Prop :=
  model.densityDifferenceDerivativeValue =
      model.divergenceRightHandSideValue ∧
    model.divergenceRightHandSideValue = -model.divergenceValue ∧
      model.divergenceRightHandSideValue ≠ 0

def wrongPrintedEquationSixModel : ReducedEquationSixModel where
  minimalTaylorDifferenceOrder := 0
  initialDensityValue := 1
  potentialJetGradientValue := 1
  weightedGradientValue := 1
  divergenceValue := 1
  densityDifferenceDerivativeValue := 0
  divergenceRightHandSideValue := -1
  namedDensitySeparationResidualValue := 0

theorem named_density_separation_does_not_supply_printed_equation_six :
    hasNamedDensityDerivativeSeparation wrongPrintedEquationSixModel ∧
      wrongPrintedEquationSixModel.divergenceRightHandSideValue = -1 ∧
        ¬realizesPrintedEquationSix wrongPrintedEquationSixModel := by
  norm_num [hasNamedDensityDerivativeSeparation, realizesPrintedEquationSix,
    wrongPrintedEquationSixModel]

structure TestPotential where
  firstSpatialPotentialValue : Real
  secondSpatialPotentialValue : Real
  densityValue : Real
  waveFunctionPhaseValue : Real

namespace TestPotential

def reference : TestPotential where
  firstSpatialPotentialValue := 0
  secondSpatialPotentialValue := 1
  densityValue := 1
  waveFunctionPhaseValue := 0

def shifted : TestPotential where
  firstSpatialPotentialValue := 2
  secondSpatialPotentialValue := 3
  densityValue := 1
  waveFunctionPhaseValue := 2

end TestPotential

def densityMap (potential : TestPotential) : Real :=
  potential.densityValue

def gaugeEquivalent (left right : TestPotential) : Prop :=
  right.firstSpatialPotentialValue - left.firstSpatialPotentialValue =
      right.secondSpatialPotentialValue - left.secondSpatialPotentialValue ∧
    right.waveFunctionPhaseValue - left.waveFunctionPhaseValue =
      right.firstSpatialPotentialValue - left.firstSpatialPotentialValue

theorem gauge_qualified_uniqueness_does_not_identify_potentials :
    densityMap TestPotential.reference = densityMap TestPotential.shifted ∧
      gaugeEquivalent TestPotential.reference TestPotential.shifted ∧
      TestPotential.shifted.firstSpatialPotentialValue -
          TestPotential.reference.firstSpatialPotentialValue = 2 ∧
      TestPotential.reference ≠ TestPotential.shifted :=
  by
    refine ⟨rfl, ?_, by norm_num [TestPotential.reference,
      TestPotential.shifted], ?_⟩
    · change ((2 : Real) - 0 = 3 - 1) ∧ (2 - 0 = 2 - 0)
      norm_num
    · intro equality
      have firstValue :=
        congrArg TestPotential.firstSpatialPotentialValue equality
      norm_num [TestPotential.reference, TestPotential.shifted] at firstValue

structure StationaryActionReadout where
  stationaryDensityIndex : Nat
  firstVariationFirstDirectionValue : Real
  firstVariationSecondDirectionValue : Real
  firstHessianDirectionValue : Real
  secondHessianDirectionValue : Real
  actionAtStationaryDensityValue : Real
  actionAtNearbyDensityValue : Real

def stationaryAction (readout : StationaryActionReadout) : Prop :=
  readout.firstVariationFirstDirectionValue = 0 ∧
    readout.firstVariationSecondDirectionValue = 0

def minimumPrincipleAvailable (readout : StationaryActionReadout) : Prop :=
  0 ≤ readout.firstHessianDirectionValue ∧
    0 ≤ readout.secondHessianDirectionValue ∧
      readout.actionAtStationaryDensityValue ≤
        readout.actionAtNearbyDensityValue

def stationarySaddleAction : StationaryActionReadout where
  stationaryDensityIndex := 0
  firstVariationFirstDirectionValue := 0
  firstVariationSecondDirectionValue := 0
  firstHessianDirectionValue := 2
  secondHessianDirectionValue := -2
  actionAtStationaryDensityValue := 0
  actionAtNearbyDensityValue := -1

theorem stationary_action_does_not_supply_a_minimum_principle :
    stationaryAction stationarySaddleAction ∧
      stationarySaddleAction.secondHessianDirectionValue = -2 ∧
        stationarySaddleAction.actionAtNearbyDensityValue <
            stationarySaddleAction.actionAtStationaryDensityValue ∧
          ¬minimumPrincipleAvailable stationarySaddleAction := by
  norm_num [stationaryAction, minimumPrincipleAvailable,
    stationarySaddleAction]

structure FunctionalConstructionReadout where
  exactDensityResidualValue : Real
  exactActionResidualValue : Real
  exchangeCorrelationFunctionalResidualValue : Real
  approximationOrder : Nat
  approximationErrorValue : Real
  requestedErrorToleranceValue : Real

def exactFunctionalExists (readout : FunctionalConstructionReadout) : Prop :=
  readout.exactDensityResidualValue = 0 ∧
    readout.exactActionResidualValue = 0 ∧
      readout.exchangeCorrelationFunctionalResidualValue = 0

def usableApproximationProvided
    (readout : FunctionalConstructionReadout) : Prop :=
  0 < readout.approximationOrder ∧
    0 < readout.requestedErrorToleranceValue ∧
      readout.approximationErrorValue ≤
        readout.requestedErrorToleranceValue

noncomputable def exactFunctionalWithoutApproximation :
    FunctionalConstructionReadout where
  exactDensityResidualValue := 0
  exactActionResidualValue := 0
  exchangeCorrelationFunctionalResidualValue := 0
  approximationOrder := 0
  approximationErrorValue := 1
  requestedErrorToleranceValue := 1 / 10

theorem formal_exact_functionals_do_not_supply_practical_approximations :
    exactFunctionalExists exactFunctionalWithoutApproximation ∧
      exactFunctionalWithoutApproximation.approximationOrder = 0 ∧
        exactFunctionalWithoutApproximation.approximationErrorValue = 1 ∧
          ¬usableApproximationProvided exactFunctionalWithoutApproximation := by
  norm_num [exactFunctionalExists, usableApproximationProvided,
    exactFunctionalWithoutApproximation]

structure InitialStateScopeReadout where
  selectedInitialStateIndex : Nat
  differentInitialStateIndex : Nat
  selectedInitialDensityValue : Real
  differentInitialDensityValue : Real
  selectedDeterminationResidualValue : Real
  differentDeterminationResidualValue : Real

def determinedAtSelectedInitialState
    (readout : InitialStateScopeReadout) : Prop :=
  readout.selectedInitialStateIndex ≠ readout.differentInitialStateIndex ∧
    0 < readout.selectedInitialDensityValue ∧
      readout.selectedDeterminationResidualValue = 0

def determinedAtDifferentInitialState
    (readout : InitialStateScopeReadout) : Prop :=
  0 < readout.differentInitialDensityValue ∧
    readout.differentDeterminationResidualValue = 0

def fixedInitialStateOnly : InitialStateScopeReadout where
  selectedInitialStateIndex := 0
  differentInitialStateIndex := 1
  selectedInitialDensityValue := 1
  differentInitialDensityValue := 2
  selectedDeterminationResidualValue := 0
  differentDeterminationResidualValue := 1

theorem fixed_initial_state_determination_does_not_imply_global_initial_state_scope :
    determinedAtSelectedInitialState fixedInitialStateOnly ∧
      fixedInitialStateOnly.selectedInitialDensityValue ≠
          fixedInitialStateOnly.differentInitialDensityValue ∧
        ¬determinedAtDifferentInitialState fixedInitialStateOnly := by
  norm_num [determinedAtSelectedInitialState,
    determinedAtDifferentInitialState, fixedInitialStateOnly]

structure SourceDerivationReadout where
  taylorCurrentResidualValue : Real
  continuityResidualValue : Real
  boundaryReductioResidualValue : Real
  gaugeClassificationResidualValue : Real

def sourceDerivationObtains (readout : SourceDerivationReadout) : Prop :=
  readout.taylorCurrentResidualValue = 0 ∧
    readout.continuityResidualValue = 0 ∧
      readout.boundaryReductioResidualValue = 0 ∧
        readout.gaugeClassificationResidualValue = 0

def missingTaylorContinuityBoundaryDerivation : SourceDerivationReadout where
  taylorCurrentResidualValue := 1
  continuityResidualValue := 1
  boundaryReductioResidualValue := 1
  gaugeClassificationResidualValue := 1

/--
Completed theorem-one outputs and their ordinary structural explanation do not
choose a source derivation. A false provenance relation therefore blocks the
source-sensitive explanation even when those outputs are supplied.
-/
theorem
    completed_theorem_one_and_ordinary_explanation_without_source_derivation_have_no_source_explanation
    {T : RungeGrossTypes}
    (framework : TimeDependentDensityFramework T)
    (completed : framework.EstablishedGaugeQualifiedDensityDetermination)
    (ordinary :
      framework.DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt) :
    framework.EstablishedGaugeQualifiedDensityDetermination ∧
      framework.DirectStructuralGaugeQualifiedDensityDeterminationExplanationAt ∧
        ¬framework.DirectSourceStructuralGaugeQualifiedDensityDeterminationExplanationAt
          missingTaylorContinuityBoundaryDerivation sourceDerivationObtains := by
  refine ⟨completed, ordinary, ?_⟩
  intro sourced
  exact
    (by
      norm_num [sourceDerivationObtains,
        missingTaylorContinuityBoundaryDerivation] :
      ¬sourceDerivationObtains missingTaylorContinuityBoundaryDerivation)
      (framework.source_structural_density_determination_explanation_exposes_derivation
        sourced)

end Countermodels

end TimeDependentDensityFramework

end PhysicsLogic.Papers.RungeGross1984
