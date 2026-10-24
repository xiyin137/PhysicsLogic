import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

/-!
# Source-Qualified Incompressible Velocity Correlations

Kolmogorov's 1941 local high-Reynolds-number turbulence argument and
Forster, Nelson, and Stephen's 1977 long-distance, long-time randomly stirred
fluid calculation both constrain nonzero velocity correlations through
incompressibility. Their representations and regimes are different.

Kolmogorov uses the radial position-space relation
`r B_LL'(r) = 2(B_NN(r)-B_LL(r))` for locally isotropic increments. Forster
et al. use `P_ij(k)=delta_ij-k_i k_j/k^2` to project a Fourier-space velocity
correlation transverse to a nonzero wave vector. The latter paper expressly
does not solve fully developed high-Reynolds-number turbulence.

Only selected incompressibility, a nonzero direction, a nonzero physical
correlation tensor, the appropriate representation-sensitive transverse
residual, and an independent source calculation are shared. Similarity
hypotheses, inertial-range exponents, dynamic renormalization-group flow,
forcing spectra, and global turbulence control remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uSystem uCorrelation uDirection uRegime uDerivation

inductive IncompressibleVelocityCorrelationBranch where
  | localRadialIncrementDifferential
  | infraredFourierSolenoidalProjector
deriving DecidableEq, Repr

/-- Numerical representations, without independently assignable branch tags,
norms, or transverse residuals. The radial relation is three-dimensional;
Fourier transversality makes sense in any finite dimension. -/
inductive IncompressibleVelocityCorrelationData
    (Correlation : Type uCorrelation) (Direction : Type uDirection) where
  | radial (radius : Direction -> Real)
      (longitudinal transverse : Correlation -> Real -> Real)
  | fourier (dimension : Nat) (wave : Direction -> Fin dimension -> Real)
      (tensor : Correlation -> Matrix (Fin dimension) (Fin dimension) Real)

namespace IncompressibleVelocityCorrelationData

variable {Correlation : Type uCorrelation} {Direction : Type uDirection}

abbrev dimension : IncompressibleVelocityCorrelationData Correlation Direction -> Nat
  | .radial _ _ _ => 3
  | .fourier dimension _ _ => dimension

def branch : IncompressibleVelocityCorrelationData Correlation Direction ->
    IncompressibleVelocityCorrelationBranch
  | .radial _ _ _ => .localRadialIncrementDifferential
  | .fourier _ _ _ => .infraredFourierSolenoidalProjector

noncomputable def squaredMagnitude :
    IncompressibleVelocityCorrelationData Correlation Direction -> Direction -> Real
  | .radial radius _ _, direction => radius direction ^ 2
  | .fourier _ wave _, direction => ∑ component, wave direction component ^ 2

noncomputable def tensorAt :
    (data : IncompressibleVelocityCorrelationData Correlation Direction) ->
      Correlation -> Direction -> Matrix (Fin data.dimension) (Fin data.dimension) Real
  | .radial radius longitudinal transverse, correlation, direction =>
      Matrix.diagonal (fun component =>
        if component = 0 then longitudinal correlation (radius direction)
        else transverse correlation (radius direction))
  | .fourier _ _ tensor, correlation, _ => tensor correlation

noncomputable def residualAt :
    (data : IncompressibleVelocityCorrelationData Correlation Direction) ->
      Correlation -> Direction -> Fin data.dimension -> Real
  | .radial radius longitudinal transverse, correlation, direction, component =>
      if component = 0 then
        radius direction * deriv (longitudinal correlation) (radius direction) -
          2 * (transverse correlation (radius direction) -
            longitudinal correlation (radius direction))
      else 0
  | .fourier _ wave tensor, correlation, direction, component =>
      ∑ first, wave direction first * tensor correlation first component

/-- Totalized derivatives at nonsmooth points and negative variances cannot
serve as physical radial or Fourier correlation data. These are selected-mode
conditions, not an existence theorem for a turbulent flow. -/
def AdmissibleAt : IncompressibleVelocityCorrelationData Correlation Direction ->
    Correlation -> Direction -> Prop
  | .radial radius longitudinal transverse, correlation, direction =>
      0 < radius direction ∧
        DifferentiableAt Real (longitudinal correlation) (radius direction) ∧
          0 ≤ longitudinal correlation (radius direction) ∧
            0 ≤ transverse correlation (radius direction)
  | .fourier _ wave tensor, correlation, direction =>
      0 < ∑ component, wave direction component ^ 2 ∧
        (tensor correlation).PosSemidef

theorem admissible_tensor_is_positive_semidefinite
    (data : IncompressibleVelocityCorrelationData Correlation Direction)
    (correlation : Correlation) (direction : Direction)
    (admissible : data.AdmissibleAt correlation direction) :
    (data.tensorAt correlation direction).PosSemidef := by
  cases data with
  | radial radius longitudinal transverse =>
      apply Matrix.PosSemidef.diagonal
      intro component
      change 0 ≤ if component = 0 then longitudinal correlation (radius direction)
        else transverse correlation (radius direction)
      split_ifs
      · exact admissible.2.2.1
      · exact admissible.2.2.2
  | fourier dimension wave tensor => exact admissible.2

end IncompressibleVelocityCorrelationData

structure IncompressibleVelocityCorrelationConstraint
    (System : Type uSystem)
    (Correlation : Type uCorrelation)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  system : System
  correlation : Correlation
  direction : Direction
  regime : Regime
  branch : IncompressibleVelocityCorrelationBranch

structure IncompressibleVelocityCorrelationSourceConstraint
    (System : Type uSystem)
    (Correlation : Type uCorrelation)
    (Direction : Type uDirection)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  correlationConstraint :
    IncompressibleVelocityCorrelationConstraint
      System Correlation Direction Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure IncompressibleVelocityCorrelationPhenomenon
    (System : Type uSystem)
    (Correlation : Type uCorrelation)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  system : System
  correlation : Correlation
  direction : Direction
  regime : Regime
  branch : IncompressibleVelocityCorrelationBranch

/-- Selected fluid, tensor, direction, branch, and actual physical readouts;
no field contains a proof of incompressibility or a completed calculation. -/
structure IncompressibleVelocityCorrelationContext
    (System : Type uSystem)
    (Correlation : Type uCorrelation)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedCorrelation : Correlation
  selectedDirection : Direction
  selectedRegime : Regime
  realization : IncompressibleVelocityCorrelationData Correlation Direction
  validity : ValidityContext System Regime
  incompressibilityHoldsAt : System -> Regime -> Prop
  correlationSelectedAt : Correlation -> System -> Regime -> Prop
  directionAdmissibleAt : Direction -> System -> Regime -> Prop
  sourceRepresentationAppliesAt :
    IncompressibleVelocityCorrelationBranch -> Correlation -> Direction ->
      System -> Regime -> Prop
  sourceTransverseCalculationCompletedAt :
    IncompressibleVelocityCorrelationBranch -> Correlation -> Direction ->
      System -> Regime -> Prop

namespace IncompressibleVelocityCorrelationContext

variable
  {System : Type uSystem}
  {Correlation : Type uCorrelation}
  {Direction : Type uDirection}
  {Regime : Type uRegime}

def selectedBranch
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime) : IncompressibleVelocityCorrelationBranch :=
  context.realization.branch

noncomputable def directionSquaredMagnitudeValueAt
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime) : Direction -> Real :=
  context.realization.squaredMagnitude

noncomputable def correlationComponentValueAt
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime) (correlation : Correlation) :
    Matrix (Fin context.realization.dimension) (Fin context.realization.dimension) Real :=
  context.realization.tensorAt correlation context.selectedDirection

noncomputable def transverseResidualValueAt
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime) :
    Correlation -> Direction -> Fin context.realization.dimension -> Real :=
  context.realization.residualAt

def representationBranchAppliesAt
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime)
    (branch : IncompressibleVelocityCorrelationBranch)
    (correlation : Correlation) (direction : Direction)
    (system : System) (regime : Regime) : Prop :=
  branch = context.realization.branch ∧
    context.realization.AdmissibleAt correlation direction ∧
      context.sourceRepresentationAppliesAt branch correlation direction system regime

def selectedIncompressibleVelocityCorrelationConstraint
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) :
    IncompressibleVelocityCorrelationConstraint
      System Correlation Direction Regime where
  system := context.selectedSystem
  correlation := context.selectedCorrelation
  direction := context.selectedDirection
  regime := context.selectedRegime
  branch := context.selectedBranch

def selectedIncompressibleVelocityCorrelationSourceConstraint
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    IncompressibleVelocityCorrelationSourceConstraint
      System Correlation Direction Regime Derivation where
  correlationConstraint :=
    context.selectedIncompressibleVelocityCorrelationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedIncompressibleVelocityCorrelationPhenomenon
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) :
    IncompressibleVelocityCorrelationPhenomenon
      System Correlation Direction Regime where
  system := context.selectedSystem
  correlation := context.selectedCorrelation
  direction := context.selectedDirection
  regime := context.selectedRegime
  branch := context.selectedBranch

/-- Actual incompressibility and the correct representation hold on an
inhabited domain with a nonzero direction and nonzero correlation tensor. -/
def SelectedIncompressibleVelocityCorrelationSetupAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) : Prop :=
  context.validity.validAt context.selectedSystem context.selectedRegime /\
    context.incompressibilityHoldsAt
        context.selectedSystem context.selectedRegime /\
      context.correlationSelectedAt
          context.selectedCorrelation context.selectedSystem
            context.selectedRegime /\
        context.directionAdmissibleAt
            context.selectedDirection context.selectedSystem
              context.selectedRegime /\
          context.representationBranchAppliesAt
              context.selectedBranch context.selectedCorrelation
                context.selectedDirection context.selectedSystem
                  context.selectedRegime /\
            0 < context.directionSquaredMagnitudeValueAt
                  context.selectedDirection /\
              exists first second,
                context.correlationComponentValueAt
                  context.selectedCorrelation first second ≠ 0

/-- Position-space radial divergence and Fourier longitudinal projection are
different residual functions, but each vanishes in every tensor component. -/
def SelectedIncompressibleVelocityTransversalityAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) : Prop :=
  forall component,
    context.transverseResidualValueAt
      context.selectedCorrelation context.selectedDirection component = 0

def SelectedIncompressibleVelocitySourceCalculationAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) : Prop :=
  context.sourceTransverseCalculationCompletedAt
    context.selectedBranch context.selectedCorrelation
      context.selectedDirection context.selectedSystem context.selectedRegime

def NonvacuousIncompressibleVelocityCorrelationAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) : Prop :=
  context.SelectedIncompressibleVelocityCorrelationSetupAt /\
    context.SelectedIncompressibleVelocityTransversalityAt /\
      context.SelectedIncompressibleVelocitySourceCalculationAt

theorem
    selected_setup_transversality_and_calculation_realize_nonvacuous_incompressible_correlation
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    (setup : context.SelectedIncompressibleVelocityCorrelationSetupAt)
    (transversality : context.SelectedIncompressibleVelocityTransversalityAt)
    (calculation : context.SelectedIncompressibleVelocitySourceCalculationAt) :
    context.NonvacuousIncompressibleVelocityCorrelationAt :=
  ⟨setup, transversality, calculation⟩

theorem nonvacuous_incompressible_velocity_correlation_retains_every_component
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    context.SelectedIncompressibleVelocityCorrelationSetupAt /\
      context.SelectedIncompressibleVelocityTransversalityAt /\
        context.SelectedIncompressibleVelocitySourceCalculationAt :=
  realized

theorem nonvacuous_incompressible_velocity_correlation_has_nonzero_tensor
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    exists first second,
      context.correlationComponentValueAt
        context.selectedCorrelation first second ≠ 0 :=
  realized.1.2.2.2.2.2.2

theorem nonvacuous_incompressible_velocity_correlation_has_positive_semidefinite_tensor
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    (context.correlationComponentValueAt context.selectedCorrelation).PosSemidef :=
  context.realization.admissible_tensor_is_positive_semidefinite
    context.selectedCorrelation context.selectedDirection realized.1.2.2.2.2.1.2.1

theorem nonvacuous_fourier_correlation_annihilates_the_actual_wave_vector
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime)
    (dimension : Nat) (wave : Direction -> Fin dimension -> Real)
    (tensor : Correlation -> Matrix (Fin dimension) (Fin dimension) Real)
    (fourier : context.realization = .fourier dimension wave tensor)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    ∀ component, ∑ first, wave context.selectedDirection first *
      tensor context.selectedCorrelation first component = 0 := by
  have transverse := realized.2.1
  change ∀ component, context.realization.residualAt
    context.selectedCorrelation context.selectedDirection component = 0 at transverse
  rw [fourier] at transverse
  exact transverse

theorem nonvacuous_radial_correlation_has_an_actual_derivative
    (context : IncompressibleVelocityCorrelationContext
      System Correlation Direction Regime)
    (radius : Direction -> Real) (longitudinal transverse : Correlation -> Real -> Real)
    (radial : context.realization = .radial radius longitudinal transverse)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    HasDerivAt (longitudinal context.selectedCorrelation)
      (2 * (transverse context.selectedCorrelation (radius context.selectedDirection) -
        longitudinal context.selectedCorrelation (radius context.selectedDirection)) /
          radius context.selectedDirection) (radius context.selectedDirection) := by
  have admissible := realized.1.2.2.2.2.1.2.1
  rw [radial] at admissible
  have equation := realized.2.1
  change ∀ component, context.realization.residualAt
    context.selectedCorrelation context.selectedDirection component = 0 at equation
  rw [radial] at equation
  have radialEquation := equation (0 : Fin 3)
  simp [IncompressibleVelocityCorrelationData.residualAt, sub_eq_zero] at radialEquation
  have derivativeValue : deriv (longitudinal context.selectedCorrelation)
      (radius context.selectedDirection) =
      2 * (transverse context.selectedCorrelation (radius context.selectedDirection) -
        longitudinal context.selectedCorrelation (radius context.selectedDirection)) /
          radius context.selectedDirection := by
    apply (eq_div_iff admissible.1.ne').2
    simpa only [mul_comm] using radialEquation
  simpa only [derivativeValue] using admissible.2.1.hasDerivAt

def toStructuralExplanationContext
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) :
    StructuralExplanationContext
      (IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
      (IncompressibleVelocityCorrelationConstraint
        System Correlation Direction Regime)
      (IncompressibleVelocityCorrelationPhenomenon
        System Correlation Direction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedIncompressibleVelocityCorrelationConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousIncompressibleVelocityCorrelationAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedIncompressibleVelocityCorrelationPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedIncompressibleVelocityTransversalityAt

def toSourceStructuralExplanationContext
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
      (IncompressibleVelocityCorrelationSourceConstraint
        System Correlation Direction Regime Derivation)
      (IncompressibleVelocityCorrelationPhenomenon
        System Correlation Direction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedIncompressibleVelocityCorrelationSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedIncompressibleVelocityCorrelationConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralIncompressibleVelocityExplanationAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime) : Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedIncompressibleVelocityCorrelationPhenomenon
      context.selectedRegime

def SourceStructuralIncompressibleVelocityExplanationAt
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedIncompressibleVelocityCorrelationPhenomenon
        context.selectedRegime

theorem nonvacuous_incompressible_velocity_realizes_structural_explanation
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    context.DirectStructuralIncompressibleVelocityExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedIncompressibleVelocityCorrelationConstraint
        context.selectedIncompressibleVelocityCorrelationPhenomenon
          context.selectedRegime
  · exact ⟨rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem
    source_derivation_and_nonvacuous_incompressible_velocity_realize_source_explanation
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (realized : context.NonvacuousIncompressibleVelocityCorrelationAt) :
    context.SourceStructuralIncompressibleVelocityExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedIncompressibleVelocityCorrelationSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedIncompressibleVelocityCorrelationPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem source_structural_incompressible_velocity_explanation_exposes_derivation
    (context :
      IncompressibleVelocityCorrelationContext
        System Correlation Direction Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralIncompressibleVelocityExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

namespace Countermodels

noncomputable section

inductive PhysicalIncompressibleFluidSystem where
  | highReynoldsLocalIncrementFlow
  | infraredRandomlyForcedFluid
  | excludedCompressibleFluid
deriving DecidableEq, Repr

inductive PhysicalVelocityCorrelation where
  | localLongitudinalTransverseIncrementTensor
  | transverseFourierVelocityTensor
  | vanishingControlTensor
deriving DecidableEq, Repr

inductive PhysicalVelocityDirection where
  | positiveLocalSeparation
  | nonzeroFourierWaveVector
  | zeroControlDirection
deriving DecidableEq, Repr

inductive PhysicalIncompressibleRegime where
  | localHighReynoldsInterior
  | infraredLongDistanceLongTime
  | excludedGlobalRegime
deriving DecidableEq, Repr

abbrev PhysicalIncompressibleVelocityContext :=
  IncompressibleVelocityCorrelationContext
    PhysicalIncompressibleFluidSystem PhysicalVelocityCorrelation
      PhysicalVelocityDirection PhysicalIncompressibleRegime

def physicalKolmogorovIncompressibleVelocityContext :
    PhysicalIncompressibleVelocityContext where
  selectedSystem := .highReynoldsLocalIncrementFlow
  selectedCorrelation := .localLongitudinalTransverseIncrementTensor
  selectedDirection := .positiveLocalSeparation
  selectedRegime := .localHighReynoldsInterior
  realization := .radial
    (fun direction => if direction = .positiveLocalSeparation then 2 else 0)
    (fun correlation radius =>
      if correlation = .localLongitudinalTransverseIncrementTensor then radius ^ 2 else 0)
    (fun correlation radius =>
      if correlation = .localLongitudinalTransverseIncrementTensor then 2 * radius ^ 2 else 0)
  validity.validAt := fun system regime =>
    match system, regime with
    | .highReynoldsLocalIncrementFlow, .localHighReynoldsInterior => True
    | .infraredRandomlyForcedFluid, .infraredLongDistanceLongTime => True
    | _, _ => False
  incompressibilityHoldsAt := fun system regime =>
    match system, regime with
    | .highReynoldsLocalIncrementFlow, .localHighReynoldsInterior => True
    | .infraredRandomlyForcedFluid, .infraredLongDistanceLongTime => True
    | _, _ => False
  correlationSelectedAt := fun correlation system regime =>
    match correlation, system, regime with
    | .localLongitudinalTransverseIncrementTensor,
        .highReynoldsLocalIncrementFlow, .localHighReynoldsInterior => True
    | .transverseFourierVelocityTensor,
        .infraredRandomlyForcedFluid, .infraredLongDistanceLongTime => True
    | _, _, _ => False
  directionAdmissibleAt := fun direction system regime =>
    match direction, system, regime with
    | .positiveLocalSeparation,
        .highReynoldsLocalIncrementFlow, .localHighReynoldsInterior => True
    | .nonzeroFourierWaveVector,
        .infraredRandomlyForcedFluid, .infraredLongDistanceLongTime => True
    | _, _, _ => False
  sourceRepresentationAppliesAt :=
    fun branch correlation direction system regime =>
      match branch, correlation, direction, system, regime with
      | .localRadialIncrementDifferential,
          .localLongitudinalTransverseIncrementTensor,
          .positiveLocalSeparation, .highReynoldsLocalIncrementFlow,
          .localHighReynoldsInterior => True
      | .infraredFourierSolenoidalProjector,
          .transverseFourierVelocityTensor,
          .nonzeroFourierWaveVector, .infraredRandomlyForcedFluid,
          .infraredLongDistanceLongTime => True
      | _, _, _, _, _ => False
  sourceTransverseCalculationCompletedAt :=
    fun branch correlation direction system regime =>
      match branch, correlation, direction, system, regime with
      | .localRadialIncrementDifferential,
          .localLongitudinalTransverseIncrementTensor,
          .positiveLocalSeparation, .highReynoldsLocalIncrementFlow,
          .localHighReynoldsInterior => True
      | .infraredFourierSolenoidalProjector,
          .transverseFourierVelocityTensor,
          .nonzeroFourierWaveVector, .infraredRandomlyForcedFluid,
          .infraredLongDistanceLongTime => True
      | _, _, _, _, _ => False

def physicalForsterNelsonStephenIncompressibleVelocityContext :
    PhysicalIncompressibleVelocityContext :=
  { physicalKolmogorovIncompressibleVelocityContext with
    selectedSystem := .infraredRandomlyForcedFluid
    selectedCorrelation := .transverseFourierVelocityTensor
    selectedDirection := .nonzeroFourierWaveVector
    selectedRegime := .infraredLongDistanceLongTime
    realization := .fourier 3
      (fun direction component =>
        if direction = .nonzeroFourierWaveVector ∧ component = 0 then 1 else 0)
      (fun correlation => Matrix.diagonal (fun component =>
        if correlation = .transverseFourierVelocityTensor ∧ component ≠ 0 then 1 else 0)) }

theorem physical_kolmogorov_incompressible_velocity_correlation_is_nonvacuous :
    physicalKolmogorovIncompressibleVelocityContext
      |>.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨(0 : Fin 3), (0 : Fin 3), ?_⟩⟩ <;>
      norm_num [physicalKolmogorovIncompressibleVelocityContext,
        representationBranchAppliesAt, selectedBranch, directionSquaredMagnitudeValueAt,
        correlationComponentValueAt, IncompressibleVelocityCorrelationData.branch,
        IncompressibleVelocityCorrelationData.AdmissibleAt,
        IncompressibleVelocityCorrelationData.squaredMagnitude,
        IncompressibleVelocityCorrelationData.tensorAt]
    change (2 : Real) ^ 2 ≠ 0
    norm_num
  · change ∀ component : Fin 3, (if component = 0 then
      (2 : Real) * deriv (fun radius : Real => radius ^ 2) 2 -
        2 * (2 * 2 ^ 2 - 2 ^ 2) else 0) = 0
    intro component
    split_ifs <;> norm_num [deriv_pow]
    change (8 : Real) - 8 = 0
    norm_num
  · simp [SelectedIncompressibleVelocitySourceCalculationAt,
      physicalKolmogorovIncompressibleVelocityContext, selectedBranch,
      IncompressibleVelocityCorrelationData.branch]

theorem physical_fns_incompressible_velocity_correlation_is_nonvacuous :
    physicalForsterNelsonStephenIncompressibleVelocityContext
      |>.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨(1 : Fin 3), (1 : Fin 3), ?_⟩⟩ <;>
      norm_num [physicalForsterNelsonStephenIncompressibleVelocityContext,
        physicalKolmogorovIncompressibleVelocityContext,
        representationBranchAppliesAt, selectedBranch, directionSquaredMagnitudeValueAt,
        correlationComponentValueAt, IncompressibleVelocityCorrelationData.branch,
        IncompressibleVelocityCorrelationData.AdmissibleAt,
        IncompressibleVelocityCorrelationData.squaredMagnitude,
        IncompressibleVelocityCorrelationData.tensorAt, Matrix.posSemidef_diagonal_iff,
        Fin.sum_univ_three]
    · intro component
      split_ifs <;> norm_num
    · change (1 : Real) ≠ 0
      norm_num
  · intro component
    simp [transverseResidualValueAt, physicalForsterNelsonStephenIncompressibleVelocityContext,
      IncompressibleVelocityCorrelationData.residualAt, Fin.sum_univ_three,
      Matrix.diagonal_apply]
  · simp [SelectedIncompressibleVelocitySourceCalculationAt,
      physicalForsterNelsonStephenIncompressibleVelocityContext,
      physicalKolmogorovIncompressibleVelocityContext, selectedBranch,
      IncompressibleVelocityCorrelationData.branch]

def kolmogorovWithZeroDirection : PhysicalIncompressibleVelocityContext :=
  { physicalKolmogorovIncompressibleVelocityContext with
    selectedDirection := .zeroControlDirection }

def fnsWithVanishingCorrelation : PhysicalIncompressibleVelocityContext :=
  { physicalForsterNelsonStephenIncompressibleVelocityContext with
    selectedCorrelation := .vanishingControlTensor }

def kolmogorovWithFourierBranch : PhysicalIncompressibleVelocityContext :=
  { physicalKolmogorovIncompressibleVelocityContext with
    realization := physicalForsterNelsonStephenIncompressibleVelocityContext.realization }

def fnsWithRadialBranch : PhysicalIncompressibleVelocityContext :=
  { physicalForsterNelsonStephenIncompressibleVelocityContext with
    realization := physicalKolmogorovIncompressibleVelocityContext.realization }

def fnsWithoutSourceCalculation : PhysicalIncompressibleVelocityContext :=
  { physicalForsterNelsonStephenIncompressibleVelocityContext with
    sourceTransverseCalculationCompletedAt := fun _ _ _ _ _ => False }

theorem zero_direction_does_not_realize_nonvacuous_incompressible_correlation :
    Not (kolmogorovWithZeroDirection
      |>.NonvacuousIncompressibleVelocityCorrelationAt) := by
  intro realized
  have positive := realized.1.2.2.2.2.2.1
  have different : PhysicalVelocityDirection.zeroControlDirection ≠
      PhysicalVelocityDirection.positiveLocalSeparation := by decide
  norm_num [kolmogorovWithZeroDirection,
    physicalKolmogorovIncompressibleVelocityContext, directionSquaredMagnitudeValueAt,
    IncompressibleVelocityCorrelationData.squaredMagnitude, different] at positive

theorem vanishing_velocity_tensor_does_not_realize_nonvacuous_transversality :
    Not (fnsWithVanishingCorrelation
      |>.NonvacuousIncompressibleVelocityCorrelationAt) := by
  intro realized
  obtain ⟨first, second, nonzero⟩ := realized.1.2.2.2.2.2.2
  apply nonzero
  simp [correlationComponentValueAt, fnsWithVanishingCorrelation,
    physicalForsterNelsonStephenIncompressibleVelocityContext,
    IncompressibleVelocityCorrelationData.tensorAt, Matrix.diagonal_apply]

theorem local_increment_differential_is_not_fourier_projector_branch :
    Not (kolmogorovWithFourierBranch
      |>.NonvacuousIncompressibleVelocityCorrelationAt) := by
  intro realized
  exact realized.1.2.2.2.2.1.2.2

theorem fourier_projector_is_not_local_increment_differential_branch :
    Not (fnsWithRadialBranch
      |>.NonvacuousIncompressibleVelocityCorrelationAt) := by
  intro realized
  exact realized.1.2.2.2.2.1.2.2

theorem selected_fourier_tensor_does_not_supply_missing_source_calculation :
    Not (fnsWithoutSourceCalculation
      |>.NonvacuousIncompressibleVelocityCorrelationAt) := by
  intro realized
  exact realized.2.2

/-- A covariance can be nonzero and positive while retaining a longitudinal
component. The computed contraction must reject it. -/
def fnsWithLongitudinalCovariance : PhysicalIncompressibleVelocityContext :=
  { physicalForsterNelsonStephenIncompressibleVelocityContext with
    realization := .fourier 3
      (fun _ component => if component = 0 then 1 else 0)
      (fun _ => 1) }

theorem positive_covariance_does_not_supply_fourier_transversality :
    (fnsWithLongitudinalCovariance.correlationComponentValueAt
      .transverseFourierVelocityTensor).PosSemidef ∧
      ¬fnsWithLongitudinalCovariance.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨Matrix.PosSemidef.one, ?_⟩
  intro realized
  have contraction :=
    fnsWithLongitudinalCovariance.nonvacuous_fourier_correlation_annihilates_the_actual_wave_vector
      3 (fun _ component => if component = 0 then 1 else 0) (fun _ => 1) rfl realized
  have longitudinal := contraction 0
  norm_num [Fin.sum_univ_three, Matrix.one_apply] at longitudinal

def fnsWithNegativeTransverseCovariance : PhysicalIncompressibleVelocityContext :=
  { physicalForsterNelsonStephenIncompressibleVelocityContext with
    realization := .fourier 3
      (fun _ component => if component = 0 then 1 else 0)
      (fun _ => Matrix.diagonal (fun component => if component = 0 then 0 else -1)) }

theorem transverse_nonzero_matrix_need_not_be_a_covariance :
    fnsWithNegativeTransverseCovariance.SelectedIncompressibleVelocityTransversalityAt ∧
      (fnsWithNegativeTransverseCovariance.correlationComponentValueAt
        .transverseFourierVelocityTensor (1 : Fin 3) (1 : Fin 3) = -1) ∧
      ¬fnsWithNegativeTransverseCovariance.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro component
    simp [transverseResidualValueAt, fnsWithNegativeTransverseCovariance,
      IncompressibleVelocityCorrelationData.residualAt, Matrix.diagonal_apply]
  · change (if (1 : Fin 3) = 0 then (0 : Real) else -1) = -1
    norm_num
  · intro realized
    have covariance := fnsWithNegativeTransverseCovariance
      |>.nonvacuous_incompressible_velocity_correlation_has_positive_semidefinite_tensor realized
    have nonnegative := covariance.diag_nonneg (i := (1 : Fin 3))
    change (0 : Real) ≤ -1 at nonnegative
    norm_num at nonnegative

def radialCusp (radius : Real) : Real := 1 + |radius - 2|

theorem radial_cusp_is_not_differentiable :
    ¬DifferentiableAt Real radialCusp 2 := by
  intro differentiable
  change DifferentiableAt Real (fun radius : Real => 1 + |radius - 2|) 2 at differentiable
  have absolute : DifferentiableAt Real (abs : Real -> Real) 0 := by
    simpa [differentiableAt_const_add_iff,
      differentiableAt_comp_sub_const] using differentiable
  exact not_differentiableAt_abs_zero absolute

def kolmogorovWithNondifferentiableProfile : PhysicalIncompressibleVelocityContext :=
  { physicalKolmogorovIncompressibleVelocityContext with
    realization := .radial (fun _ => 2) (fun _ => radialCusp) (fun _ _ => 1) }

theorem totalized_zero_derivative_does_not_supply_radial_incompressibility :
    kolmogorovWithNondifferentiableProfile.SelectedIncompressibleVelocityTransversalityAt ∧
      (kolmogorovWithNondifferentiableProfile.correlationComponentValueAt
        .localLongitudinalTransverseIncrementTensor (0 : Fin 3) (0 : Fin 3) = 1) ∧
      ¬kolmogorovWithNondifferentiableProfile.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ component : Fin 3,
      (if component = 0 then (2 : Real) * deriv radialCusp 2 - 2 * (1 - radialCusp 2)
        else 0) = 0
    intro component
    rw [deriv_zero_of_not_differentiableAt radial_cusp_is_not_differentiable]
    split_ifs <;> norm_num [radialCusp] <;> rfl
  · change radialCusp 2 = 1
    norm_num [radialCusp] <;> rfl
  · intro realized
    exact radial_cusp_is_not_differentiable realized.1.2.2.2.2.1.2.1.2.1

def kolmogorovWithWrongTransverseProfile : PhysicalIncompressibleVelocityContext :=
  { physicalKolmogorovIncompressibleVelocityContext with
    realization := .radial (fun _ => 2) (fun _ radius => radius ^ 2)
      (fun _ radius => radius ^ 2) }

theorem smooth_positive_profiles_need_not_satisfy_radial_incompressibility :
    kolmogorovWithWrongTransverseProfile.realization.AdmissibleAt
      .localLongitudinalTransverseIncrementTensor .positiveLocalSeparation ∧
      ¬kolmogorovWithWrongTransverseProfile.NonvacuousIncompressibleVelocityCorrelationAt := by
  refine ⟨?_, ?_⟩
  · exact ⟨by norm_num, differentiableAt_pow (𝕜 := Real) 2, by norm_num, by norm_num⟩
  · intro realized
    have actual :=
      kolmogorovWithWrongTransverseProfile.nonvacuous_radial_correlation_has_an_actual_derivative
        (fun _ => 2) (fun _ radius => radius ^ 2) (fun _ radius => radius ^ 2) rfl realized
    have derivativeValue := actual.deriv
    norm_num [deriv_pow] at derivativeValue
    change (4 : Real) = 0 at derivativeValue
    norm_num at derivativeValue

inductive PhysicalIncompressibleVelocitySource where
  | kolmogorov1941
  | forsterNelsonStephen1977
deriving DecidableEq, Repr

inductive PhysicalIncompressibleVelocityScopeClaim where
  | localRadialIncrementConstraint
  | infraredFourierTransversality
  | globalWholeFlowIsotropy
  | provedInertialCascade
  | sharedTwoThirdsInertialExponent
  | infraredControlsUltravioletTurbulence
  | arbitraryForcingUniversality
deriving DecidableEq, Repr

structure PhysicalIncompressibleVelocitySourceReadout where
  source : PhysicalIncompressibleVelocitySource
  branch : IncompressibleVelocityCorrelationBranch
  separationValue : Real
  longitudinalMomentValue : Real
  transverseMomentValue : Real
  longitudinalDerivativeValue : Real
  waveVectorFirstValue : Real
  waveVectorSecondValue : Real
  waveVectorThirdValue : Real
  waveNumberSquaredValue : Real
  projectorFirstFirstValue : Real
  projectorFirstSecondValue : Real
  projectorSecondSecondValue : Real
  spectralAmplitudeValue : Real
  correlationFirstFirstValue : Real
  correlationFirstSecondValue : Real
  correlationSecondSecondValue : Real
  localHighReynoldsRegime : Bool
  infraredLongDistanceRegime : Bool
  localIsotropyAssumed : Bool
  gaussianRandomForcingAssumed : Bool
  wholeFlowIsotropyEstablished : Bool
  rigorousCascadeEstablished : Bool
  inertialTwoThirdsLawEstablishedByIncompressibilityAlone : Bool
  ultravioletTurbulenceControlled : Bool
  arbitraryForcingUniversalityEstablished : Bool

def PhysicalKolmogorovRadialIncrementIncompressibilityAt
    (readout : PhysicalIncompressibleVelocitySourceReadout) : Prop :=
  readout.source = .kolmogorov1941 /\
    readout.branch = .localRadialIncrementDifferential /\
      0 < readout.separationValue /\
        0 < readout.longitudinalMomentValue /\
          readout.separationValue * readout.longitudinalDerivativeValue =
              2 *
                (readout.transverseMomentValue -
                  readout.longitudinalMomentValue) /\
            readout.localHighReynoldsRegime = true /\
              readout.localIsotropyAssumed = true /\
                readout.gaussianRandomForcingAssumed = false /\
                  readout.wholeFlowIsotropyEstablished = false /\
                    readout.rigorousCascadeEstablished = false /\
                      readout.inertialTwoThirdsLawEstablishedByIncompressibilityAlone =
                        false

def PhysicalFNSFourierProjectorIncompressibilityAt
    (readout : PhysicalIncompressibleVelocitySourceReadout) : Prop :=
  readout.source = .forsterNelsonStephen1977 /\
    readout.branch = .infraredFourierSolenoidalProjector /\
      0 < readout.waveNumberSquaredValue /\
        readout.waveNumberSquaredValue =
            readout.waveVectorFirstValue ^ 2 +
              readout.waveVectorSecondValue ^ 2 +
                readout.waveVectorThirdValue ^ 2 /\
          0 < readout.spectralAmplitudeValue /\
            readout.projectorFirstFirstValue =
                1 - readout.waveVectorFirstValue ^ 2 /
                  readout.waveNumberSquaredValue /\
              readout.projectorFirstSecondValue =
                  -(readout.waveVectorFirstValue *
                      readout.waveVectorSecondValue /
                    readout.waveNumberSquaredValue) /\
                readout.projectorSecondSecondValue =
                    1 - readout.waveVectorSecondValue ^ 2 /
                      readout.waveNumberSquaredValue /\
                  readout.correlationFirstFirstValue =
                      readout.spectralAmplitudeValue *
                        readout.projectorFirstFirstValue /\
                    readout.correlationFirstSecondValue =
                        readout.spectralAmplitudeValue *
                          readout.projectorFirstSecondValue /\
                      readout.correlationSecondSecondValue =
                          readout.spectralAmplitudeValue *
                            readout.projectorSecondSecondValue /\
                        readout.waveVectorFirstValue *
                              readout.correlationFirstFirstValue +
                            readout.waveVectorSecondValue *
                              readout.correlationFirstSecondValue = 0 /\
                          readout.infraredLongDistanceRegime = true /\
                            readout.gaussianRandomForcingAssumed = true /\
                              readout.localHighReynoldsRegime = false /\
                                readout.rigorousCascadeEstablished = false /\
                                  readout.ultravioletTurbulenceControlled =
                                      false /\
                                    readout.arbitraryForcingUniversalityEstablished =
                                      false

def physicalKolmogorov1941IncompressibleReadout :
    PhysicalIncompressibleVelocitySourceReadout where
  source := .kolmogorov1941
  branch := .localRadialIncrementDifferential
  separationValue := 2
  longitudinalMomentValue := 3
  transverseMomentValue := 4
  longitudinalDerivativeValue := 1
  waveVectorFirstValue := 0
  waveVectorSecondValue := 0
  waveVectorThirdValue := 0
  waveNumberSquaredValue := 0
  projectorFirstFirstValue := 0
  projectorFirstSecondValue := 0
  projectorSecondSecondValue := 0
  spectralAmplitudeValue := 0
  correlationFirstFirstValue := 0
  correlationFirstSecondValue := 0
  correlationSecondSecondValue := 0
  localHighReynoldsRegime := true
  infraredLongDistanceRegime := false
  localIsotropyAssumed := true
  gaussianRandomForcingAssumed := false
  wholeFlowIsotropyEstablished := false
  rigorousCascadeEstablished := false
  inertialTwoThirdsLawEstablishedByIncompressibilityAlone := false
  ultravioletTurbulenceControlled := false
  arbitraryForcingUniversalityEstablished := false

def physicalFNS1977IncompressibleReadout :
    PhysicalIncompressibleVelocitySourceReadout where
  source := .forsterNelsonStephen1977
  branch := .infraredFourierSolenoidalProjector
  separationValue := 0
  longitudinalMomentValue := 0
  transverseMomentValue := 0
  longitudinalDerivativeValue := 0
  waveVectorFirstValue := 3
  waveVectorSecondValue := 4
  waveVectorThirdValue := 0
  waveNumberSquaredValue := 25
  projectorFirstFirstValue := 16 / 25
  projectorFirstSecondValue := -12 / 25
  projectorSecondSecondValue := 9 / 25
  spectralAmplitudeValue := 25
  correlationFirstFirstValue := 16
  correlationFirstSecondValue := -12
  correlationSecondSecondValue := 9
  localHighReynoldsRegime := false
  infraredLongDistanceRegime := true
  localIsotropyAssumed := false
  gaussianRandomForcingAssumed := true
  wholeFlowIsotropyEstablished := false
  rigorousCascadeEstablished := false
  inertialTwoThirdsLawEstablishedByIncompressibilityAlone := false
  ultravioletTurbulenceControlled := false
  arbitraryForcingUniversalityEstablished := false

theorem physical_kolmogorov_values_retain_equation_twelve_and_local_scope :
    PhysicalKolmogorovRadialIncrementIncompressibilityAt
      physicalKolmogorov1941IncompressibleReadout := by
  norm_num [PhysicalKolmogorovRadialIncrementIncompressibilityAt,
    physicalKolmogorov1941IncompressibleReadout]
  rfl

theorem physical_fns_values_retain_equation_three_five_projector_and_ir_scope :
    PhysicalFNSFourierProjectorIncompressibilityAt
      physicalFNS1977IncompressibleReadout := by
  norm_num [PhysicalFNSFourierProjectorIncompressibilityAt,
    physicalFNS1977IncompressibleReadout]
  exact ⟨rfl, rfl⟩

def kolmogorovWrongRadialDerivativeReadout :=
  { physicalKolmogorov1941IncompressibleReadout with
    longitudinalDerivativeValue := 2 }

def kolmogorovGlobalIsotropyOverclaimReadout :=
  { physicalKolmogorov1941IncompressibleReadout with
    wholeFlowIsotropyEstablished := true }

def kolmogorovCascadeProofOverclaimReadout :=
  { physicalKolmogorov1941IncompressibleReadout with
    rigorousCascadeEstablished := true }

def kolmogorovInertialLawFromIncompressibilityReadout :=
  { physicalKolmogorov1941IncompressibleReadout with
    inertialTwoThirdsLawEstablishedByIncompressibilityAlone := true }

def fnsWrongProjectorCrossTermReadout :=
  { physicalFNS1977IncompressibleReadout with
    projectorFirstSecondValue := 12 / 25 }

def fnsWrongWaveNumberDenominatorReadout :=
  { physicalFNS1977IncompressibleReadout with
    waveNumberSquaredValue := 9 }

def fnsLongitudinalCorrelationReadout :=
  { physicalFNS1977IncompressibleReadout with
    correlationFirstSecondValue := 12 }

def fnsHighReTurbulenceOverclaimReadout :=
  { physicalFNS1977IncompressibleReadout with
    localHighReynoldsRegime := true }

def fnsUltravioletControlOverclaimReadout :=
  { physicalFNS1977IncompressibleReadout with
    ultravioletTurbulenceControlled := true }

def fnsArbitraryForcingUniversalityReadout :=
  { physicalFNS1977IncompressibleReadout with
    arbitraryForcingUniversalityEstablished := true }

theorem
    incompressible_velocity_source_derivative_projector_regime_and_scope_mutations_are_rejected :
    Not (PhysicalKolmogorovRadialIncrementIncompressibilityAt
        kolmogorovWrongRadialDerivativeReadout) /\
      Not (PhysicalKolmogorovRadialIncrementIncompressibilityAt
          kolmogorovGlobalIsotropyOverclaimReadout) /\
        Not (PhysicalKolmogorovRadialIncrementIncompressibilityAt
            kolmogorovCascadeProofOverclaimReadout) /\
          Not (PhysicalKolmogorovRadialIncrementIncompressibilityAt
              kolmogorovInertialLawFromIncompressibilityReadout) /\
            Not (PhysicalFNSFourierProjectorIncompressibilityAt
                fnsWrongProjectorCrossTermReadout) /\
              Not (PhysicalFNSFourierProjectorIncompressibilityAt
                  fnsWrongWaveNumberDenominatorReadout) /\
                Not (PhysicalFNSFourierProjectorIncompressibilityAt
                    fnsLongitudinalCorrelationReadout) /\
                  Not (PhysicalFNSFourierProjectorIncompressibilityAt
                      fnsHighReTurbulenceOverclaimReadout) /\
                    Not (PhysicalFNSFourierProjectorIncompressibilityAt
                        fnsUltravioletControlOverclaimReadout) /\
                      Not (PhysicalFNSFourierProjectorIncompressibilityAt
                        fnsArbitraryForcingUniversalityReadout) := by
  constructor
  · intro wrong
    have incorrect := wrong.2.2.2.2.1
    have correct :=
      physical_kolmogorov_values_retain_equation_twelve_and_local_scope
        |>.2.2.2.2.1
    change (2 : Real) * 2 = 2 * ((4 : Real) - 3) at incorrect
    change (2 : Real) * 1 = 2 * ((4 : Real) - 3) at correct
    have impossible := incorrect.trans correct.symm
    norm_num at impossible
  · norm_num [PhysicalKolmogorovRadialIncrementIncompressibilityAt,
      PhysicalFNSFourierProjectorIncompressibilityAt,
      kolmogorovGlobalIsotropyOverclaimReadout,
      kolmogorovCascadeProofOverclaimReadout,
      kolmogorovInertialLawFromIncompressibilityReadout,
      fnsWrongProjectorCrossTermReadout,
      fnsWrongWaveNumberDenominatorReadout,
      fnsLongitudinalCorrelationReadout,
      fnsHighReTurbulenceOverclaimReadout,
      fnsUltravioletControlOverclaimReadout,
      fnsArbitraryForcingUniversalityReadout,
      physicalKolmogorov1941IncompressibleReadout,
      physicalFNS1977IncompressibleReadout]

def physicalIncompressibleVelocityEstablishment :
    EstablishmentStatusContext
      PhysicalIncompressibleVelocityScopeClaim
        PhysicalIncompressibleVelocitySource where
  establishedAt := fun claim source =>
    match claim, source with
    | .localRadialIncrementConstraint, .kolmogorov1941 => True
    | .infraredFourierTransversality, .forsterNelsonStephen1977 => True
    | _, _ => False

theorem incompressible_velocity_source_overclaims_remain_unestablished :
    Not (physicalIncompressibleVelocityEstablishment.establishedAt
        .globalWholeFlowIsotropy .kolmogorov1941) /\
      Not (physicalIncompressibleVelocityEstablishment.establishedAt
          .provedInertialCascade .kolmogorov1941) /\
        Not (physicalIncompressibleVelocityEstablishment.establishedAt
            .sharedTwoThirdsInertialExponent .forsterNelsonStephen1977) /\
          Not (physicalIncompressibleVelocityEstablishment.establishedAt
              .infraredControlsUltravioletTurbulence
                .forsterNelsonStephen1977) /\
            Not (physicalIncompressibleVelocityEstablishment.establishedAt
              .arbitraryForcingUniversality .forsterNelsonStephen1977) := by
  simp [physicalIncompressibleVelocityEstablishment]

inductive MissingIncompressibleVelocitySourceDerivation where
  | absent

def missingIncompressibleVelocitySourceDerivationObtains :
    MissingIncompressibleVelocitySourceDerivation -> Prop :=
  fun _ => False

theorem
    completed_incompressible_velocity_constraint_without_derivation_has_no_source_explanation :
    (physicalForsterNelsonStephenIncompressibleVelocityContext
        |>.NonvacuousIncompressibleVelocityCorrelationAt) /\
      (physicalForsterNelsonStephenIncompressibleVelocityContext
          |>.DirectStructuralIncompressibleVelocityExplanationAt) /\
        Not (physicalForsterNelsonStephenIncompressibleVelocityContext
            |>.SourceStructuralIncompressibleVelocityExplanationAt
              .absent missingIncompressibleVelocitySourceDerivationObtains) := by
  have realized := physical_fns_incompressible_velocity_correlation_is_nonvacuous
  refine ⟨realized,
    physicalForsterNelsonStephenIncompressibleVelocityContext
      |>.nonvacuous_incompressible_velocity_realizes_structural_explanation
        realized,
    ?_⟩
  intro explanation
  exact
    physicalForsterNelsonStephenIncompressibleVelocityContext
      |>.source_structural_incompressible_velocity_explanation_exposes_derivation
        explanation

theorem
    incompressible_velocity_sources_distinguish_kolmogorov_radial_derivatives_fns_fourier_projectors_and_open_regimes :
    PhysicalKolmogorovRadialIncrementIncompressibilityAt
        physicalKolmogorov1941IncompressibleReadout /\
      PhysicalFNSFourierProjectorIncompressibilityAt
          physicalFNS1977IncompressibleReadout /\
        (physicalKolmogorovIncompressibleVelocityContext
            |>.NonvacuousIncompressibleVelocityCorrelationAt) /\
          (physicalForsterNelsonStephenIncompressibleVelocityContext
              |>.NonvacuousIncompressibleVelocityCorrelationAt) /\
            Not (PhysicalKolmogorovRadialIncrementIncompressibilityAt
                kolmogorovWrongRadialDerivativeReadout) /\
              Not (PhysicalFNSFourierProjectorIncompressibilityAt
                  fnsWrongProjectorCrossTermReadout) /\
                Not (PhysicalFNSFourierProjectorIncompressibilityAt
                    fnsHighReTurbulenceOverclaimReadout) /\
                  Not (physicalIncompressibleVelocityEstablishment.establishedAt
                      .provedInertialCascade .kolmogorov1941) /\
                    Not (physicalIncompressibleVelocityEstablishment.establishedAt
                      .infraredControlsUltravioletTurbulence
                        .forsterNelsonStephen1977) := by
  obtain ⟨wrongDerivative, _globalIsotropy, _cascade, _inertial,
      wrongProjector, _wrongDenominator, _longitudinal,
      wrongReynolds, _ultraviolet, _universality⟩ :=
    incompressible_velocity_source_derivative_projector_regime_and_scope_mutations_are_rejected
  obtain ⟨_global, noCascade, _noInertial, noUltraviolet,
      _noForcingUniversality⟩ :=
    incompressible_velocity_source_overclaims_remain_unestablished
  exact
    ⟨physical_kolmogorov_values_retain_equation_twelve_and_local_scope,
      physical_fns_values_retain_equation_three_five_projector_and_ir_scope,
      physical_kolmogorov_incompressible_velocity_correlation_is_nonvacuous,
      physical_fns_incompressible_velocity_correlation_is_nonvacuous,
      wrongDerivative, wrongProjector, wrongReynolds,
      noCascade, noUltraviolet⟩

end

end Countermodels

end IncompressibleVelocityCorrelationContext

end PhysicsLogic.Framework
