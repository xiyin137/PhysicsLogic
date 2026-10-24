import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collisionless Electrostatic Kinetic-Poisson Self-Consistency

Landau's 1946 linearized electronic-plasma initial-value problem and
Bernstein, Greene, and Kruskal's 1957 exact stationary nonlinear waves share
only a narrow technical setup. A selected collisionless phase-space
distribution obeys its selected kinetic equation, and its electrostatic
potential is coupled back to the distribution by the selected Poisson
closure.

The equation branch and background treatment are physical indices. Landau
uses a time-dependent Fourier component, fixed neutralizing ions, and an
equilibrium electron reference. BGK uses a stationary wave frame, nonlinear
electron and ion distributions, and trapped populations. Analytic initial
data, contour continuation, collective damping, orbit trapping, inversion,
distribution positivity, and actual-plasma existence are not consequences of
the common contract.

Paper-local differential and integral calculations remain independent
hypotheses. Source-sensitive explanations require an independently obtained
typed derivation rather than inferring provenance from the common endpoint.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uDescription uPlasma uDistribution uPotential uRegime uDerivation

/-- The linear initial-value and stationary nonlinear equations are distinct. -/
inductive CollisionlessKineticEquationBranch where
  | linearizedFourierInitialValue
  | stationaryNonlinearWaveFrame
deriving DecidableEq, Repr

/-- A fixed neutralizing background is not a dynamical ion distribution. -/
inductive CollisionlessKineticBackgroundTreatment where
  | fixedNeutralizingIonBackground
  | dynamicalElectronIonPopulations
deriving DecidableEq, Repr

/-- The selected physical indices, without a proof of either equation. -/
structure CollisionlessKineticPoissonConstraint
    (Description : Type uDescription)
    (Plasma : Type uPlasma)
    (Distribution : Type uDistribution)
    (Potential : Type uPotential)
    (Regime : Type uRegime) where
  description : Description
  plasma : Plasma
  primaryDistribution : Distribution
  backgroundDistribution : Distribution
  potential : Potential
  regime : Regime
  equationBranch : CollisionlessKineticEquationBranch
  backgroundTreatment : CollisionlessKineticBackgroundTreatment

/-- The same selected indices paired with independent source provenance. -/
structure CollisionlessKineticPoissonSourceConstraint
    (Description : Type uDescription)
    (Plasma : Type uPlasma)
    (Distribution : Type uDistribution)
    (Potential : Type uPotential)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  kineticConstraint :
    CollisionlessKineticPoissonConstraint
      Description Plasma Distribution Potential Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- A self-consistent electrostatic state, distinct from its explanation. -/
structure CollisionlessElectrostaticKineticPhenomenon
    (Description : Type uDescription)
    (Plasma : Type uPlasma)
    (Distribution : Type uDistribution)
    (Potential : Type uPotential)
    (Regime : Type uRegime) where
  description : Description
  plasma : Plasma
  primaryDistribution : Distribution
  backgroundDistribution : Distribution
  potential : Potential
  regime : Regime
  equationBranch : CollisionlessKineticEquationBranch
  backgroundTreatment : CollisionlessKineticBackgroundTreatment

/--
Proof-free selected plasma data and proposition-valued physical relations.
In particular, neither the kinetic equation nor the Poisson closure is a
stored proof.
-/
structure CollisionlessKineticPoissonContext
    (Description : Type uDescription)
    (Plasma : Type uPlasma)
    (Distribution : Type uDistribution)
    (Potential : Type uPotential)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedPlasma : Plasma
  selectedPrimaryDistribution : Distribution
  selectedBackgroundDistribution : Distribution
  selectedPotential : Potential
  selectedRegime : Regime
  selectedEquationBranch : CollisionlessKineticEquationBranch
  selectedBackgroundTreatment : CollisionlessKineticBackgroundTreatment
  validity : ValidityContext Description Regime
  descriptionModelsPlasmaAt : Description -> Plasma -> Regime -> Prop
  equationBranchSupportsBackgroundAt :
    CollisionlessKineticEquationBranch ->
      CollisionlessKineticBackgroundTreatment ->
        Description -> Plasma -> Regime -> Prop
  primaryDistributionSelectedAt :
    Distribution -> Description -> Plasma -> Regime -> Prop
  backgroundDistributionSelectedAt :
    Distribution -> Description -> Plasma -> Regime -> Prop
  electrostaticPotentialSelectedAt :
    Potential -> Description -> Plasma -> Regime -> Prop
  interparticleCollisionsNeglectedAt :
    Description -> Plasma -> Regime -> Prop
  collisionlessKineticEquationSatisfiedAt :
    CollisionlessKineticEquationBranch -> Distribution -> Distribution ->
      Potential -> Description -> Plasma -> Regime -> Prop
  electrostaticPoissonClosureSatisfiedAt :
    CollisionlessKineticBackgroundTreatment -> Distribution -> Distribution ->
      Potential -> Description -> Plasma -> Regime -> Prop
  kineticPoissonSelfConsistencyCalculatedAt :
    CollisionlessKineticEquationBranch ->
      CollisionlessKineticBackgroundTreatment -> Distribution -> Distribution ->
        Potential -> Description -> Plasma -> Regime -> Prop

namespace CollisionlessKineticPoissonContext

variable
  {Description : Type uDescription}
  {Plasma : Type uPlasma}
  {Distribution : Type uDistribution}
  {Potential : Type uPotential}
  {Regime : Type uRegime}

/-- Exact proof-free indices selected by the collisionless plasma context. -/
def selectedCollisionlessKineticPoissonConstraint
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) :
    CollisionlessKineticPoissonConstraint
      Description Plasma Distribution Potential Regime where
  description := context.selectedDescription
  plasma := context.selectedPlasma
  primaryDistribution := context.selectedPrimaryDistribution
  backgroundDistribution := context.selectedBackgroundDistribution
  potential := context.selectedPotential
  regime := context.selectedRegime
  equationBranch := context.selectedEquationBranch
  backgroundTreatment := context.selectedBackgroundTreatment

/-- The exact selected collisionless state plus its source derivation. -/
def selectedCollisionlessKineticPoissonSourceConstraint
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CollisionlessKineticPoissonSourceConstraint
      Description Plasma Distribution Potential Regime Derivation where
  kineticConstraint := context.selectedCollisionlessKineticPoissonConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected self-consistent plasma state whose explanation is tracked. -/
def selectedCollisionlessElectrostaticKineticPhenomenon
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) :
    CollisionlessElectrostaticKineticPhenomenon
      Description Plasma Distribution Potential Regime where
  description := context.selectedDescription
  plasma := context.selectedPlasma
  primaryDistribution := context.selectedPrimaryDistribution
  backgroundDistribution := context.selectedBackgroundDistribution
  potential := context.selectedPotential
  regime := context.selectedRegime
  equationBranch := context.selectedEquationBranch
  backgroundTreatment := context.selectedBackgroundTreatment

/-- Scope, physical roles, and a genuinely collisionless approximation. -/
def SelectedCollisionlessKineticPlasmaSetupAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.validity.validAt context.selectedDescription context.selectedRegime /\
    context.descriptionModelsPlasmaAt
        context.selectedDescription context.selectedPlasma
          context.selectedRegime /\
      context.equationBranchSupportsBackgroundAt
          context.selectedEquationBranch context.selectedBackgroundTreatment
            context.selectedDescription context.selectedPlasma
              context.selectedRegime /\
        context.primaryDistributionSelectedAt
            context.selectedPrimaryDistribution context.selectedDescription
              context.selectedPlasma context.selectedRegime /\
          context.backgroundDistributionSelectedAt
              context.selectedBackgroundDistribution
                context.selectedDescription context.selectedPlasma
                  context.selectedRegime /\
            context.electrostaticPotentialSelectedAt
                context.selectedPotential context.selectedDescription
                  context.selectedPlasma context.selectedRegime /\
              context.interparticleCollisionsNeglectedAt
                context.selectedDescription context.selectedPlasma
                  context.selectedRegime

/-- The selected branch satisfies its actual collisionless kinetic equation. -/
def SelectedCollisionlessKineticEquationAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.collisionlessKineticEquationSatisfiedAt
    context.selectedEquationBranch context.selectedPrimaryDistribution
      context.selectedBackgroundDistribution context.selectedPotential
        context.selectedDescription context.selectedPlasma
          context.selectedRegime

/-- The selected potential is closed by the actual selected distributions. -/
def SelectedElectrostaticPoissonClosureAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.electrostaticPoissonClosureSatisfiedAt
    context.selectedBackgroundTreatment context.selectedPrimaryDistribution
      context.selectedBackgroundDistribution context.selectedPotential
        context.selectedDescription context.selectedPlasma
          context.selectedRegime

/-- Kinetic evolution, Poisson closure, and their independent joint bridge. -/
def SelectedSelfConsistentCollisionlessKineticPoissonAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.SelectedCollisionlessKineticEquationAt /\
    context.SelectedElectrostaticPoissonClosureAt /\
      context.kineticPoissonSelfConsistencyCalculatedAt
        context.selectedEquationBranch context.selectedBackgroundTreatment
          context.selectedPrimaryDistribution
            context.selectedBackgroundDistribution context.selectedPotential
              context.selectedDescription context.selectedPlasma
                context.selectedRegime

/-- A physically selected, inhabited collisionless kinetic/Poisson solution. -/
def NonvacuousCollisionlessKineticPoissonAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.SelectedCollisionlessKineticPlasmaSetupAt /\
    context.SelectedSelfConsistentCollisionlessKineticPoissonAt

/-- An exact selected collisionless state structurally explains its closure. -/
def toStructuralExplanationContext
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) :
    StructuralExplanationContext
      (CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
      (CollisionlessKineticPoissonConstraint
        Description Plasma Distribution Potential Regime)
      (CollisionlessElectrostaticKineticPhenomenon
        Description Plasma Distribution Potential Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedCollisionlessKineticPoissonConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousCollisionlessKineticPoissonAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedCollisionlessElectrostaticKineticPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedSelfConsistentCollisionlessKineticPoissonAt

/-- Source provenance is separate from the common physical endpoint. -/
def toSourceStructuralExplanationContext
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
      (CollisionlessKineticPoissonSourceConstraint
        Description Plasma Distribution Potential Regime Derivation)
      (CollisionlessElectrostaticKineticPhenomenon
        Description Plasma Distribution Potential Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedCollisionlessKineticPoissonSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedCollisionlessKineticPoissonConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralCollisionlessKineticPoissonExplanationAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime) : Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedCollisionlessElectrostaticKineticPhenomenon
      context.selectedRegime

def SourceStructuralCollisionlessKineticPoissonExplanationAt
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedCollisionlessElectrostaticKineticPhenomenon
        context.selectedRegime

theorem
    selected_setup_and_coupled_equations_realize_nonvacuous_collisionless_kinetic_poisson
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    (setup : context.SelectedCollisionlessKineticPlasmaSetupAt)
    (kinetic : context.SelectedCollisionlessKineticEquationAt)
    (poisson : context.SelectedElectrostaticPoissonClosureAt)
    (coupled :
      context.kineticPoissonSelfConsistencyCalculatedAt
        context.selectedEquationBranch context.selectedBackgroundTreatment
          context.selectedPrimaryDistribution
            context.selectedBackgroundDistribution context.selectedPotential
              context.selectedDescription context.selectedPlasma
                context.selectedRegime) :
    context.NonvacuousCollisionlessKineticPoissonAt :=
  ⟨setup, kinetic, poisson, coupled⟩

theorem
    nonvacuous_collisionless_kinetic_poisson_retains_distribution_potential_and_both_equations
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    (nonvacuous : context.NonvacuousCollisionlessKineticPoissonAt) :
    context.primaryDistributionSelectedAt
        context.selectedPrimaryDistribution context.selectedDescription
          context.selectedPlasma context.selectedRegime /\
      context.backgroundDistributionSelectedAt
          context.selectedBackgroundDistribution context.selectedDescription
            context.selectedPlasma context.selectedRegime /\
        context.electrostaticPotentialSelectedAt
            context.selectedPotential context.selectedDescription
              context.selectedPlasma context.selectedRegime /\
          context.interparticleCollisionsNeglectedAt
              context.selectedDescription context.selectedPlasma
                context.selectedRegime /\
            context.SelectedCollisionlessKineticEquationAt /\
              context.SelectedElectrostaticPoissonClosureAt :=
  ⟨nonvacuous.1.2.2.2.1, nonvacuous.1.2.2.2.2.1,
    nonvacuous.1.2.2.2.2.2.1, nonvacuous.1.2.2.2.2.2.2,
    nonvacuous.2.1, nonvacuous.2.2.1⟩

theorem nonvacuous_collisionless_kinetic_poisson_retains_every_component
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    (nonvacuous : context.NonvacuousCollisionlessKineticPoissonAt) :
    context.SelectedCollisionlessKineticPlasmaSetupAt /\
      context.SelectedCollisionlessKineticEquationAt /\
        context.SelectedElectrostaticPoissonClosureAt /\
          context.kineticPoissonSelfConsistencyCalculatedAt
            context.selectedEquationBranch context.selectedBackgroundTreatment
              context.selectedPrimaryDistribution
                context.selectedBackgroundDistribution context.selectedPotential
                  context.selectedDescription context.selectedPlasma
                    context.selectedRegime :=
  ⟨nonvacuous.1, nonvacuous.2.1, nonvacuous.2.2.1,
    nonvacuous.2.2.2⟩

theorem
    nonvacuous_collisionless_kinetic_poisson_realizes_structural_explanation
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    (nonvacuous : context.NonvacuousCollisionlessKineticPoissonAt) :
    context.DirectStructuralCollisionlessKineticPoissonExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedCollisionlessKineticPoissonConstraint
        context.selectedCollisionlessElectrostaticKineticPhenomenon
          context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateNonvacuous⟩
    exact ⟨rfl, rfl, rfl, candidateNonvacuous.2⟩

theorem
    source_derivation_and_nonvacuous_collisionless_kinetic_poisson_realize_source_structural_explanation
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousCollisionlessKineticPoissonAt) :
    context.SourceStructuralCollisionlessKineticPoissonExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedCollisionlessKineticPoissonSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedCollisionlessElectrostaticKineticPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateNonvacuous⟩
    exact ⟨rfl, rfl, rfl, candidateNonvacuous.2⟩

theorem source_structural_collisionless_kinetic_poisson_explanation_exposes_derivation
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCollisionlessKineticPoissonExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem source_structural_collisionless_kinetic_poisson_explanation_entails_ordinary_explanation
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCollisionlessKineticPoissonExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralCollisionlessKineticPoissonExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.nonvacuous_collisionless_kinetic_poisson_realizes_structural_explanation
      satisfies.2.2.2.2.2.2.2

theorem structural_collisionless_kinetic_poisson_explanation_entails_both_equations
    (context :
      CollisionlessKineticPoissonContext
        Description Plasma Distribution Potential Regime)
    (explanation :
      context.DirectStructuralCollisionlessKineticPoissonExplanationAt) :
    context.SelectedCollisionlessKineticEquationAt /\
      context.SelectedElectrostaticPoissonClosureAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      context.toStructuralExplanationContext context
        context.selectedCollisionlessElectrostaticKineticPhenomenon
          context.selectedRegime explanation
  exact ⟨obtains.2.2.2.1, obtains.2.2.2.2.1⟩

namespace Countermodels

inductive PhysicalCollisionlessPlasmaDescription where
  | linearizedFixedIonFourierInitialValue
  | stationaryNonlinearTwoSpeciesWave
  | collisionIncludingControl
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaSystem where
  | fixedIonElectronicPlasma
  | twoSpeciesStationaryPlasma
  | collisionalControlPlasma
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaDistribution where
  | landauEvolvedElectronPerturbation
  | landauEquilibriumElectronReference
  | bgkStationaryElectronPopulation
  | bgkStationaryIonPopulation
  | bgkTrappedElectronPopulation
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaPotential where
  | timeDependentFourierElectricPotential
  | stationaryNonlinearElectrostaticPotential
  | uncoupledControlPotential
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaRegime where
  | collisionlessLinearInitialValue
  | collisionlessStationaryNonlinearWave
  | collisionalControl
deriving DecidableEq, Repr

abbrev PhysicalCollisionlessKineticPoissonContext :=
  CollisionlessKineticPoissonContext
    PhysicalCollisionlessPlasmaDescription PhysicalCollisionlessPlasmaSystem
      PhysicalCollisionlessPlasmaDistribution
        PhysicalCollisionlessPlasmaPotential PhysicalCollisionlessPlasmaRegime

/-- One source-discriminating relation family supports both real plasma routes. -/
def physicalLandauKineticPoissonContext :
    PhysicalCollisionlessKineticPoissonContext where
  selectedDescription := .linearizedFixedIonFourierInitialValue
  selectedPlasma := .fixedIonElectronicPlasma
  selectedPrimaryDistribution := .landauEvolvedElectronPerturbation
  selectedBackgroundDistribution := .landauEquilibriumElectronReference
  selectedPotential := .timeDependentFourierElectricPotential
  selectedRegime := .collisionlessLinearInitialValue
  selectedEquationBranch := .linearizedFourierInitialValue
  selectedBackgroundTreatment := .fixedNeutralizingIonBackground
  validity.validAt
    | .linearizedFixedIonFourierInitialValue,
        .collisionlessLinearInitialValue => True
    | .stationaryNonlinearTwoSpeciesWave,
        .collisionlessStationaryNonlinearWave => True
    | _, _ => False
  descriptionModelsPlasmaAt
    | .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
        .collisionlessLinearInitialValue => True
    | .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
        .collisionlessStationaryNonlinearWave => True
    | _, _, _ => False
  equationBranchSupportsBackgroundAt
    | .linearizedFourierInitialValue, .fixedNeutralizingIonBackground,
        .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
          .collisionlessLinearInitialValue => True
    | .stationaryNonlinearWaveFrame, .dynamicalElectronIonPopulations,
        .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
          .collisionlessStationaryNonlinearWave => True
    | _, _, _, _, _ => False
  primaryDistributionSelectedAt
    | .landauEvolvedElectronPerturbation,
        .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
          .collisionlessLinearInitialValue => True
    | .bgkStationaryElectronPopulation,
        .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
          .collisionlessStationaryNonlinearWave => True
    | _, _, _, _ => False
  backgroundDistributionSelectedAt
    | .landauEquilibriumElectronReference,
        .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
          .collisionlessLinearInitialValue => True
    | .bgkStationaryIonPopulation,
        .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
          .collisionlessStationaryNonlinearWave => True
    | _, _, _, _ => False
  electrostaticPotentialSelectedAt
    | .timeDependentFourierElectricPotential,
        .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
          .collisionlessLinearInitialValue => True
    | .stationaryNonlinearElectrostaticPotential,
        .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
          .collisionlessStationaryNonlinearWave => True
    | _, _, _, _ => False
  interparticleCollisionsNeglectedAt
    | .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
        .collisionlessLinearInitialValue => True
    | .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
        .collisionlessStationaryNonlinearWave => True
    | _, _, _ => False
  collisionlessKineticEquationSatisfiedAt
    | .linearizedFourierInitialValue, .landauEvolvedElectronPerturbation,
        .landauEquilibriumElectronReference,
          .timeDependentFourierElectricPotential,
            .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
              .collisionlessLinearInitialValue => True
    | .stationaryNonlinearWaveFrame, .bgkStationaryElectronPopulation,
        .bgkStationaryIonPopulation,
          .stationaryNonlinearElectrostaticPotential,
            .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
              .collisionlessStationaryNonlinearWave => True
    | _, _, _, _, _, _, _ => False
  electrostaticPoissonClosureSatisfiedAt
    | .fixedNeutralizingIonBackground, .landauEvolvedElectronPerturbation,
        .landauEquilibriumElectronReference,
          .timeDependentFourierElectricPotential,
            .linearizedFixedIonFourierInitialValue, .fixedIonElectronicPlasma,
              .collisionlessLinearInitialValue => True
    | .dynamicalElectronIonPopulations, .bgkStationaryElectronPopulation,
        .bgkStationaryIonPopulation,
          .stationaryNonlinearElectrostaticPotential,
            .stationaryNonlinearTwoSpeciesWave, .twoSpeciesStationaryPlasma,
              .collisionlessStationaryNonlinearWave => True
    | _, _, _, _, _, _, _ => False
  kineticPoissonSelfConsistencyCalculatedAt
    | .linearizedFourierInitialValue, .fixedNeutralizingIonBackground,
        .landauEvolvedElectronPerturbation,
          .landauEquilibriumElectronReference,
            .timeDependentFourierElectricPotential,
              .linearizedFixedIonFourierInitialValue,
                .fixedIonElectronicPlasma,
                  .collisionlessLinearInitialValue => True
    | .stationaryNonlinearWaveFrame, .dynamicalElectronIonPopulations,
        .bgkStationaryElectronPopulation, .bgkStationaryIonPopulation,
          .stationaryNonlinearElectrostaticPotential,
            .stationaryNonlinearTwoSpeciesWave,
              .twoSpeciesStationaryPlasma,
                .collisionlessStationaryNonlinearWave => True
    | _, _, _, _, _, _, _, _ => False

/-- BGK changes every relevant physical role, not just the source label. -/
def physicalBGKKineticPoissonContext :
    PhysicalCollisionlessKineticPoissonContext :=
  { physicalLandauKineticPoissonContext with
    selectedDescription := .stationaryNonlinearTwoSpeciesWave
    selectedPlasma := .twoSpeciesStationaryPlasma
    selectedPrimaryDistribution := .bgkStationaryElectronPopulation
    selectedBackgroundDistribution := .bgkStationaryIonPopulation
    selectedPotential := .stationaryNonlinearElectrostaticPotential
    selectedRegime := .collisionlessStationaryNonlinearWave
    selectedEquationBranch := .stationaryNonlinearWaveFrame
    selectedBackgroundTreatment := .dynamicalElectronIonPopulations }

theorem physical_landau_linear_kinetic_poisson_state_is_nonvacuous :
    physicalLandauKineticPoissonContext.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    SelectedSelfConsistentCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticEquationAt,
    SelectedElectrostaticPoissonClosureAt,
    physicalLandauKineticPoissonContext]

theorem physical_bgk_stationary_kinetic_poisson_state_is_nonvacuous :
    physicalBGKKineticPoissonContext.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    SelectedSelfConsistentCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticEquationAt,
    SelectedElectrostaticPoissonClosureAt,
    physicalBGKKineticPoissonContext, physicalLandauKineticPoissonContext]

def landauWithoutPoissonClosure :
    PhysicalCollisionlessKineticPoissonContext :=
  { physicalLandauKineticPoissonContext with
    electrostaticPoissonClosureSatisfiedAt := fun _ _ _ _ _ _ _ => False }

def landauWithCollisions :
    PhysicalCollisionlessKineticPoissonContext :=
  { physicalLandauKineticPoissonContext with
    interparticleCollisionsNeglectedAt := fun _ _ _ => False }

def landauWithBGKIonBackground :
    PhysicalCollisionlessKineticPoissonContext :=
  { physicalLandauKineticPoissonContext with
    selectedBackgroundDistribution := .bgkStationaryIonPopulation }

def bgkWithLinearInitialValueBranch :
    PhysicalCollisionlessKineticPoissonContext :=
  { physicalBGKKineticPoissonContext with
    selectedEquationBranch := .linearizedFourierInitialValue }

theorem kinetic_evolution_without_poisson_closure_does_not_supply_self_consistency :
    landauWithoutPoissonClosure.SelectedCollisionlessKineticPlasmaSetupAt /\
      landauWithoutPoissonClosure.SelectedCollisionlessKineticEquationAt /\
        ¬landauWithoutPoissonClosure.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    SelectedSelfConsistentCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticEquationAt,
    SelectedElectrostaticPoissonClosureAt,
    landauWithoutPoissonClosure, physicalLandauKineticPoissonContext]

theorem collisionful_plasma_does_not_realize_the_collisionless_kinetic_route :
    landauWithCollisions.SelectedCollisionlessKineticEquationAt /\
      landauWithCollisions.SelectedElectrostaticPoissonClosureAt /\
        ¬landauWithCollisions.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    SelectedSelfConsistentCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticEquationAt,
    SelectedElectrostaticPoissonClosureAt,
    landauWithCollisions, physicalLandauKineticPoissonContext]

theorem fixed_ion_electron_equilibrium_is_not_a_dynamical_bgk_ion_population :
    ¬landauWithBGKIonBackground.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    landauWithBGKIonBackground, physicalLandauKineticPoissonContext]

theorem stationary_bgk_wave_does_not_satisfy_landau_linear_initial_value_branch :
    ¬bgkWithLinearInitialValueBranch.NonvacuousCollisionlessKineticPoissonAt := by
  simp [NonvacuousCollisionlessKineticPoissonAt,
    SelectedCollisionlessKineticPlasmaSetupAt,
    bgkWithLinearInitialValueBranch, physicalBGKKineticPoissonContext,
    physicalLandauKineticPoissonContext]

inductive PhysicalCollisionlessPlasmaSource where
  | landau1946
  | bernsteinGreeneKruskal1957
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaDerivation where
  | fixedIonLinearFourierInitialValueAndAnalyticFieldDamping
  | nonlinearStationaryTwoSpeciesTrappedPopulationAndPoissonInversion
deriving DecidableEq, Repr

inductive PhysicalCollisionlessPlasmaScopeClaim where
  | analyticInitialDataCollectiveFieldDamping
  | stationaryNonlinearCollisionlessTrappedWave
  | actualCollisionalPlasmaWaveExistence
  | collisionsAndStabilityWereResolved
  | allInitialDataIncludingSingularSurrogatesDamp
  | singularSurrogateRefutesAnalyticLandauDamping
  | collectiveFieldDampingImpliesVelocityDistributionDamping
deriving DecidableEq, Repr

/--
Source-valued finite plasma witness. Rates, streaming and force terms,
signed Poisson densities, field/distribution amplitudes, trapped occupation,
regularity class, and physical-existence status remain concrete values.
-/
structure PhysicalCollisionlessPlasmaSourceReadout where
  source : PhysicalCollisionlessPlasmaSource
  derivation : PhysicalCollisionlessPlasmaDerivation
  context : PhysicalCollisionlessKineticPoissonContext
  waveNumberValue : Real
  electronChargeMagnitudeValue : Real
  electronMassValue : Real
  ionMassValue : Real
  electronElectronCollisionRateValue : Real
  electronIonCollisionRateValue : Real
  ionBackgroundDynamic : Bool
  stationaryWaveFrame : Bool
  timeDerivativeContributionValue : Real
  electronStreamingContributionValue : Real
  electronElectricForceContributionValue : Real
  ionStreamingContributionValue : Real
  ionElectricForceContributionValue : Real
  potentialAmplitudeValue : Real
  potentialCurvatureValue : Real
  electronDensityContributionValue : Real
  ionDensityContributionValue : Real
  initialDatumAnalytic : Bool
  singularFirstOrderSurrogate : Bool
  initialCollectiveFieldAmplitudeValue : Real
  lateCollectiveFieldAmplitudeValue : Real
  initialVelocityDistributionAmplitudeValue : Real
  lateVelocityDistributionAmplitudeValue : Real
  trappedElectronPopulationValue : Real
  trappedPopulationNonnegative : Bool
  actualPlasmaWaveExistenceEstablished : Bool
  collisionEffectsResolved : Bool
  perturbativeStabilityEstablished : Bool

/-- Landau's actual linearized, fixed-ion, analytic initial-value branch. -/
def PhysicalLandauLinearInitialValueAndCollectiveDampingAt
    (readout : PhysicalCollisionlessPlasmaSourceReadout) : Prop :=
  readout.source = .landau1946 /\
    readout.derivation =
        .fixedIonLinearFourierInitialValueAndAnalyticFieldDamping /\
      readout.context = physicalLandauKineticPoissonContext /\
        0 < readout.waveNumberValue /\
          0 < readout.electronChargeMagnitudeValue /\
            0 < readout.electronMassValue /\
              readout.electronElectronCollisionRateValue = 0 /\
                readout.electronIonCollisionRateValue = 0 /\
                  readout.ionBackgroundDynamic = false /\
                    readout.stationaryWaveFrame = false /\
                      readout.timeDerivativeContributionValue +
                          readout.electronStreamingContributionValue -
                            readout.electronElectricForceContributionValue = 0 /\
                        readout.waveNumberValue ^ 2 *
                            readout.potentialAmplitudeValue =
                          4 * Real.pi * readout.electronChargeMagnitudeValue *
                            readout.electronDensityContributionValue /\
                          readout.initialDatumAnalytic = true /\
                            0 < readout.lateCollectiveFieldAmplitudeValue /\
                              readout.lateCollectiveFieldAmplitudeValue <
                                  readout.initialCollectiveFieldAmplitudeValue /\
                                readout.lateVelocityDistributionAmplitudeValue =
                                    readout.initialVelocityDistributionAmplitudeValue /\
                                  readout.trappedElectronPopulationValue = 0

/-- BGK's actual nonlinear stationary electron/ion and trapped-wave branch. -/
def PhysicalBGKStationaryNonlinearTrappedWaveAt
    (readout : PhysicalCollisionlessPlasmaSourceReadout) : Prop :=
  readout.source = .bernsteinGreeneKruskal1957 /\
    readout.derivation =
        .nonlinearStationaryTwoSpeciesTrappedPopulationAndPoissonInversion /\
      readout.context = physicalBGKKineticPoissonContext /\
        0 < readout.electronChargeMagnitudeValue /\
          0 < readout.electronMassValue /\
            0 < readout.ionMassValue /\
              readout.electronElectronCollisionRateValue = 0 /\
                readout.electronIonCollisionRateValue = 0 /\
                  readout.ionBackgroundDynamic = true /\
                    readout.stationaryWaveFrame = true /\
                      readout.timeDerivativeContributionValue = 0 /\
                        readout.electronStreamingContributionValue +
                            readout.electronElectricForceContributionValue = 0 /\
                          readout.ionStreamingContributionValue -
                              readout.ionElectricForceContributionValue = 0 /\
                            readout.potentialCurvatureValue =
                                4 * Real.pi *
                                  readout.electronChargeMagnitudeValue *
                                    (readout.electronDensityContributionValue -
                                      readout.ionDensityContributionValue) /\
                              0 < readout.trappedElectronPopulationValue /\
                                readout.trappedPopulationNonnegative = true /\
                                  readout.initialDatumAnalytic = false /\
                                    readout.singularFirstOrderSurrogate = true /\
                                      readout.actualPlasmaWaveExistenceEstablished =
                                          false /\
                                        readout.collisionEffectsResolved = false /\
                                          readout.perturbativeStabilityEstablished =
                                            false

noncomputable def physicalLandau1946CollisionlessReadout :
    PhysicalCollisionlessPlasmaSourceReadout where
  source := .landau1946
  derivation := .fixedIonLinearFourierInitialValueAndAnalyticFieldDamping
  context := physicalLandauKineticPoissonContext
  waveNumberValue := 1
  electronChargeMagnitudeValue := 1
  electronMassValue := 1
  ionMassValue := 1
  electronElectronCollisionRateValue := 0
  electronIonCollisionRateValue := 0
  ionBackgroundDynamic := false
  stationaryWaveFrame := false
  timeDerivativeContributionValue := 1
  electronStreamingContributionValue := 2
  electronElectricForceContributionValue := 3
  ionStreamingContributionValue := 0
  ionElectricForceContributionValue := 0
  potentialAmplitudeValue := 4 * Real.pi
  potentialCurvatureValue := 4 * Real.pi
  electronDensityContributionValue := 1
  ionDensityContributionValue := 0
  initialDatumAnalytic := true
  singularFirstOrderSurrogate := false
  initialCollectiveFieldAmplitudeValue := 1
  lateCollectiveFieldAmplitudeValue := 1 / 2
  initialVelocityDistributionAmplitudeValue := 1
  lateVelocityDistributionAmplitudeValue := 1
  trappedElectronPopulationValue := 0
  trappedPopulationNonnegative := true
  actualPlasmaWaveExistenceEstablished := false
  collisionEffectsResolved := false
  perturbativeStabilityEstablished := false

noncomputable def physicalBGK1957StationaryReadout :
    PhysicalCollisionlessPlasmaSourceReadout :=
  { physicalLandau1946CollisionlessReadout with
    source := .bernsteinGreeneKruskal1957
    derivation :=
      .nonlinearStationaryTwoSpeciesTrappedPopulationAndPoissonInversion
    context := physicalBGKKineticPoissonContext
    ionBackgroundDynamic := true
    stationaryWaveFrame := true
    timeDerivativeContributionValue := 0
    electronStreamingContributionValue := 2
    electronElectricForceContributionValue := -2
    ionStreamingContributionValue := 3
    ionElectricForceContributionValue := 3
    electronDensityContributionValue := 2
    ionDensityContributionValue := 1
    initialDatumAnalytic := false
    singularFirstOrderSurrogate := true
    lateCollectiveFieldAmplitudeValue := 1
    trappedElectronPopulationValue := 1 }

noncomputable def landauWrongFourierPoissonSignReadout :=
  { physicalLandau1946CollisionlessReadout with
    potentialAmplitudeValue := -(4 * Real.pi) }

noncomputable def landauCollisionRateRestoredReadout :=
  { physicalLandau1946CollisionlessReadout with
    electronIonCollisionRateValue := 1 }

noncomputable def landauVelocityDistributionFalselyDampedReadout :=
  { physicalLandau1946CollisionlessReadout with
    lateVelocityDistributionAmplitudeValue := 1 / 2 }

noncomputable def bgkWrongTwoSpeciesPoissonSignReadout :=
  { physicalBGK1957StationaryReadout with
    potentialCurvatureValue := -(4 * Real.pi) }

noncomputable def bgkNegativeTrappedPopulationReadout :=
  { physicalBGK1957StationaryReadout with
    trappedElectronPopulationValue := -1 }

noncomputable def bgkAnalyticDataSubstitutionReadout :=
  { physicalBGK1957StationaryReadout with initialDatumAnalytic := true }

noncomputable def bgkActualWaveDeclaredEstablishedReadout :=
  { physicalBGK1957StationaryReadout with
    actualPlasmaWaveExistenceEstablished := true }

theorem physical_landau_collective_field_damping_preserves_velocity_distribution :
    PhysicalLandauLinearInitialValueAndCollectiveDampingAt
        physicalLandau1946CollisionlessReadout /\
      (physicalLandau1946CollisionlessReadout.context
          |>.NonvacuousCollisionlessKineticPoissonAt) /\
        physicalLandau1946CollisionlessReadout.lateCollectiveFieldAmplitudeValue =
            1 / 2 /\
          physicalLandau1946CollisionlessReadout.lateVelocityDistributionAmplitudeValue =
            1 := by
  refine ⟨?_, physical_landau_linear_kinetic_poisson_state_is_nonvacuous,
    ?_, ?_⟩
  · norm_num [PhysicalLandauLinearInitialValueAndCollectiveDampingAt,
      physicalLandau1946CollisionlessReadout]
  · norm_num [physicalLandau1946CollisionlessReadout]
  · norm_num [physicalLandau1946CollisionlessReadout]

theorem physical_bgk_stationary_trapped_wave_retains_two_species_poisson_closure :
    PhysicalBGKStationaryNonlinearTrappedWaveAt
        physicalBGK1957StationaryReadout /\
      (physicalBGK1957StationaryReadout.context
          |>.NonvacuousCollisionlessKineticPoissonAt) /\
        physicalBGK1957StationaryReadout.trappedElectronPopulationValue = 1 /\
          physicalBGK1957StationaryReadout.ionDensityContributionValue = 1 := by
  refine ⟨?_, physical_bgk_stationary_kinetic_poisson_state_is_nonvacuous,
    ?_, ?_⟩
  · norm_num [PhysicalBGKStationaryNonlinearTrappedWaveAt,
      physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]
    rfl
  · norm_num [physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]
  · norm_num [physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]

theorem singular_bgk_population_does_not_refute_analytic_landau_field_damping :
    PhysicalLandauLinearInitialValueAndCollectiveDampingAt
        physicalLandau1946CollisionlessReadout /\
      PhysicalBGKStationaryNonlinearTrappedWaveAt
          physicalBGK1957StationaryReadout /\
        physicalLandau1946CollisionlessReadout.initialDatumAnalytic = true /\
          physicalBGK1957StationaryReadout.initialDatumAnalytic = false /\
            physicalBGK1957StationaryReadout.singularFirstOrderSurrogate = true :=
  ⟨physical_landau_collective_field_damping_preserves_velocity_distribution.1,
    physical_bgk_stationary_trapped_wave_retains_two_species_poisson_closure.1,
    rfl, rfl, rfl⟩

theorem exact_bgk_collisionless_wave_leaves_actual_existence_collisions_and_stability_open :
    PhysicalBGKStationaryNonlinearTrappedWaveAt
        physicalBGK1957StationaryReadout /\
      physicalBGK1957StationaryReadout.actualPlasmaWaveExistenceEstablished =
          false /\
        physicalBGK1957StationaryReadout.collisionEffectsResolved = false /\
          physicalBGK1957StationaryReadout.perturbativeStabilityEstablished =
            false :=
  ⟨physical_bgk_stationary_trapped_wave_retains_two_species_poisson_closure.1,
    rfl, rfl, rfl⟩

theorem plasma_source_equation_collision_trapping_and_scope_mutations_are_rejected :
    ¬PhysicalLandauLinearInitialValueAndCollectiveDampingAt
        landauWrongFourierPoissonSignReadout /\
      ¬PhysicalLandauLinearInitialValueAndCollectiveDampingAt
          landauCollisionRateRestoredReadout /\
        ¬PhysicalLandauLinearInitialValueAndCollectiveDampingAt
            landauVelocityDistributionFalselyDampedReadout /\
          ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
              bgkWrongTwoSpeciesPoissonSignReadout /\
            ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
                bgkNegativeTrappedPopulationReadout /\
              ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
                  bgkAnalyticDataSubstitutionReadout /\
                ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
                  bgkActualWaveDeclaredEstablishedReadout := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  constructor
  · intro accepted
    have poisson := accepted.2.2.2.2.2.2.2.2.2.2.2.1
    simp [landauWrongFourierPoissonSignReadout,
      physicalLandau1946CollisionlessReadout] at poisson
    linarith
  constructor
  · norm_num [PhysicalLandauLinearInitialValueAndCollectiveDampingAt,
      landauCollisionRateRestoredReadout,
      physicalLandau1946CollisionlessReadout]
  constructor
  · norm_num [PhysicalLandauLinearInitialValueAndCollectiveDampingAt,
      landauVelocityDistributionFalselyDampedReadout,
      physicalLandau1946CollisionlessReadout]
  constructor
  · intro accepted
    have poisson := accepted.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [bgkWrongTwoSpeciesPoissonSignReadout,
      physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout] at poisson
    linarith
  constructor
  · norm_num [PhysicalBGKStationaryNonlinearTrappedWaveAt,
      bgkNegativeTrappedPopulationReadout,
      physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]
  constructor
  · norm_num [PhysicalBGKStationaryNonlinearTrappedWaveAt,
      bgkAnalyticDataSubstitutionReadout,
      physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]
  · norm_num [PhysicalBGKStationaryNonlinearTrappedWaveAt,
      bgkActualWaveDeclaredEstablishedReadout,
      physicalBGK1957StationaryReadout,
      physicalLandau1946CollisionlessReadout]

def physicalCollisionlessPlasmaPossibility :
    PossibilityStatusContext
      PhysicalCollisionlessPlasmaScopeClaim PhysicalCollisionlessPlasmaSource where
  consideredPossibleAt
    | .actualCollisionalPlasmaWaveExistence,
        .bernsteinGreeneKruskal1957 => True
    | .collisionsAndStabilityWereResolved,
        .bernsteinGreeneKruskal1957 => True
    | _, _ => False

def physicalCollisionlessPlasmaEstablishment :
    EstablishmentStatusContext
      PhysicalCollisionlessPlasmaScopeClaim PhysicalCollisionlessPlasmaSource where
  establishedAt
    | .analyticInitialDataCollectiveFieldDamping, .landau1946 => True
    | .stationaryNonlinearCollisionlessTrappedWave,
        .bernsteinGreeneKruskal1957 => True
    | _, _ => False

theorem collisionless_plasma_source_overclaims_remain_epistemically_unestablished :
    physicalCollisionlessPlasmaPossibility.consideredPossibleAt
        .actualCollisionalPlasmaWaveExistence
          .bernsteinGreeneKruskal1957 /\
      ¬physicalCollisionlessPlasmaEstablishment.establishedAt
          .actualCollisionalPlasmaWaveExistence
            .bernsteinGreeneKruskal1957 /\
        ¬physicalCollisionlessPlasmaEstablishment.establishedAt
            .collisionsAndStabilityWereResolved
              .bernsteinGreeneKruskal1957 /\
          ¬physicalCollisionlessPlasmaEstablishment.establishedAt
              .allInitialDataIncludingSingularSurrogatesDamp
                .landau1946 /\
            ¬physicalCollisionlessPlasmaEstablishment.establishedAt
                .singularSurrogateRefutesAnalyticLandauDamping
                  .bernsteinGreeneKruskal1957 /\
              ¬physicalCollisionlessPlasmaEstablishment.establishedAt
                .collectiveFieldDampingImpliesVelocityDistributionDamping
                  .landau1946 := by
  simp [physicalCollisionlessPlasmaPossibility,
    physicalCollisionlessPlasmaEstablishment]

inductive MissingCollisionlessKineticPoissonDerivation where
  | absent

def missingCollisionlessKineticPoissonDerivationObtains :
    MissingCollisionlessKineticPoissonDerivation -> Prop :=
  fun _ => False

theorem completed_collisionless_poisson_route_without_source_derivation_has_no_source_explanation :
    physicalLandauKineticPoissonContext.NonvacuousCollisionlessKineticPoissonAt /\
      (physicalLandauKineticPoissonContext
          |>.DirectStructuralCollisionlessKineticPoissonExplanationAt) /\
        ¬(physicalLandauKineticPoissonContext
            |>.SourceStructuralCollisionlessKineticPoissonExplanationAt
              .absent missingCollisionlessKineticPoissonDerivationObtains) := by
  have nonvacuous :=
    physical_landau_linear_kinetic_poisson_state_is_nonvacuous
  refine ⟨nonvacuous,
    physicalLandauKineticPoissonContext
      |>.nonvacuous_collisionless_kinetic_poisson_realizes_structural_explanation
        nonvacuous,
    ?_⟩
  intro explanation
  exact
    physicalLandauKineticPoissonContext
      |>.source_structural_collisionless_kinetic_poisson_explanation_exposes_derivation
        explanation

theorem
    collisionless_plasma_sources_distinguish_linear_landau_damping_stationary_bgk_trapping_poisson_signs_and_open_scope :
    PhysicalLandauLinearInitialValueAndCollectiveDampingAt
        physicalLandau1946CollisionlessReadout /\
      PhysicalBGKStationaryNonlinearTrappedWaveAt
          physicalBGK1957StationaryReadout /\
        (physicalLandau1946CollisionlessReadout.context
            |>.NonvacuousCollisionlessKineticPoissonAt) /\
          (physicalBGK1957StationaryReadout.context
              |>.NonvacuousCollisionlessKineticPoissonAt) /\
            ¬PhysicalLandauLinearInitialValueAndCollectiveDampingAt
                landauWrongFourierPoissonSignReadout /\
              ¬PhysicalLandauLinearInitialValueAndCollectiveDampingAt
                  landauVelocityDistributionFalselyDampedReadout /\
                ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
                    bgkWrongTwoSpeciesPoissonSignReadout /\
                  ¬PhysicalBGKStationaryNonlinearTrappedWaveAt
                      bgkNegativeTrappedPopulationReadout /\
                    ¬physicalCollisionlessPlasmaEstablishment.establishedAt
                        .actualCollisionalPlasmaWaveExistence
                          .bernsteinGreeneKruskal1957 /\
                      ¬physicalCollisionlessPlasmaEstablishment.establishedAt
                          .singularSurrogateRefutesAnalyticLandauDamping
                            .bernsteinGreeneKruskal1957 := by
  obtain ⟨wrongLandauSign, _collisions, wrongLandauDistribution,
      wrongBGKSign, negativeTrapped, _analytic, _actualDeclared⟩ :=
    plasma_source_equation_collision_trapping_and_scope_mutations_are_rejected
  obtain ⟨_possible, noActual, _noCollisions, _noUniversal,
      noRefutation, _noVelocityDamping⟩ :=
    collisionless_plasma_source_overclaims_remain_epistemically_unestablished
  exact
    ⟨physical_landau_collective_field_damping_preserves_velocity_distribution.1,
      physical_bgk_stationary_trapped_wave_retains_two_species_poisson_closure.1,
      physical_landau_linear_kinetic_poisson_state_is_nonvacuous,
      physical_bgk_stationary_kinetic_poisson_state_is_nonvacuous,
      wrongLandauSign, wrongLandauDistribution, wrongBGKSign,
      negativeTrapped, noActual, noRefutation⟩

end Countermodels

end CollisionlessKineticPoissonContext

/-! Actual one-dimensional electrostatic mechanics underlying the two source
branches. Derivatives and velocity integrals here are mathematical operations,
not independently assignable equation readouts. -/
namespace ElectrostaticKinetic

-- Keep the Poisson numeral's auxiliary proof independent of source controls.
private theorem poissonCoefficientNumeral : Nat.AtLeastTwo 4 := inferInstance
attribute [local instance] poissonCoefficientNumeral

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators

structure Species where
  charge : Real
  mass : Real

def Species.Physical (particle : Species) : Prop := 0 < particle.mass

abbrev Distribution := Real -> Real -> Real -> Real
abbrev Potential := Real -> Real -> Real

/-- `E = -d phi / dx`; the charge is signed, not its magnitude. -/
def residual (particle : Species) (density : Distribution)
    (potential : Potential) (time position velocity : Real) : Real :=
  deriv (fun t => density t position velocity) time +
    velocity * deriv (fun x => density time x velocity) position -
      particle.charge / particle.mass * deriv (potential time) position *
        deriv (density time position) velocity

def RegularAt (density : Distribution) (potential : Potential)
    (time position velocity : Real) : Prop :=
  DifferentiableAt Real (fun t => density t position velocity) time /\
    DifferentiableAt Real (fun x => density time x velocity) position /\
      DifferentiableAt Real (density time position) velocity /\
        DifferentiableAt Real (potential time) position

def CollisionlessAt (particle : Species) (density : Distribution)
    (potential : Potential) (time position velocity : Real) : Prop :=
  particle.Physical /\ RegularAt density potential time position velocity /\
    residual particle density potential time position velocity = 0

def energy (particle : Species) (potential : Real -> Real)
    (position velocity : Real) : Real :=
  particle.mass * velocity ^ 2 / 2 + particle.charge * potential position

def stationaryResidual (particle : Species) (density : Real -> Real -> Real)
    (potential : Real -> Real) (position velocity : Real) : Real :=
  velocity * deriv (fun x => density x velocity) position -
    particle.charge / particle.mass * deriv potential position *
      deriv (density position) velocity

def StationaryRegularAt (density : Real -> Real -> Real)
    (potential : Real -> Real) (position velocity : Real) : Prop :=
  DifferentiableAt Real (fun x => density x velocity) position /\
    DifferentiableAt Real (density position) velocity /\
      DifferentiableAt Real potential position

def StationaryAt (particle : Species) (density : Real -> Real -> Real)
    (potential : Real -> Real) (position velocity : Real) : Prop :=
  particle.Physical /\ StationaryRegularAt density potential position velocity /\
    stationaryResidual particle density potential position velocity = 0

theorem stationary_state_is_time_independent_collisionless
    (particle : Species) (density : Real -> Real -> Real)
    (potential : Real -> Real) (time position velocity : Real)
    (stationary : StationaryAt particle density potential position velocity) :
    CollisionlessAt particle (fun _ => density) (fun _ => potential)
      time position velocity := by
  refine ⟨stationary.1, ⟨differentiableAt_const _, stationary.2.1⟩, ?_⟩
  simpa [residual, stationaryResidual] using stationary.2.2

def energyDensity (particle : Species) (potential profile : Real -> Real) :
    Real -> Real -> Real :=
  fun position velocity => profile (energy particle potential position velocity)

theorem energy_density_spatial_derivative
    (particle : Species) (potential profile : Real -> Real)
    (position velocity : Real)
    (potentialRegular : DifferentiableAt Real potential position)
    (profileRegular : DifferentiableAt Real profile
      (energy particle potential position velocity)) :
    HasDerivAt (fun x => energyDensity particle potential profile x velocity)
      (deriv profile (energy particle potential position velocity) *
        (particle.charge * deriv potential position)) position := by
  exact profileRegular.hasDerivAt.comp position
    ((potentialRegular.hasDerivAt.const_mul particle.charge).const_add
      (particle.mass * velocity ^ 2 / 2))

theorem energy_density_velocity_derivative
    (particle : Species) (potential profile : Real -> Real)
    (position velocity : Real)
    (profileRegular : DifferentiableAt Real profile
      (energy particle potential position velocity)) :
    HasDerivAt (energyDensity particle potential profile position)
      (deriv profile (energy particle potential position velocity) *
        (particle.mass * velocity)) velocity := by
  have squared : HasDerivAt (fun v : Real => v ^ 2) (2 * velocity) velocity := by
    convert (hasDerivAt_id velocity).mul (hasDerivAt_id velocity) using 1
    · ext v
      simp [pow_two]
    · simp only [id_eq, mul_one, one_mul]
      ring
  have kinetic : HasDerivAt (fun v : Real => particle.mass * v ^ 2 / 2)
      (particle.mass * velocity) velocity := by
    convert (squared.const_mul particle.mass).div_const 2 using 1
    ring
  exact profileRegular.hasDerivAt.comp velocity
    (kinetic.add_const (particle.charge * potential position))

theorem differentiable_energy_branch_is_stationary
    (particle : Species) (potential profile : Real -> Real)
    (position velocity : Real) (physical : particle.Physical)
    (potentialRegular : DifferentiableAt Real potential position)
    (profileRegular : DifferentiableAt Real profile
      (energy particle potential position velocity)) :
    StationaryAt particle (energyDensity particle potential profile)
      potential position velocity := by
  have hx := energy_density_spatial_derivative particle potential profile
    position velocity potentialRegular profileRegular
  have hv := energy_density_velocity_derivative particle potential profile
    position velocity profileRegular
  refine ⟨physical, ⟨hx.differentiableAt, hv.differentiableAt, potentialRegular⟩, ?_⟩
  unfold stationaryResidual
  rw [hx.deriv, hv.deriv]
  have massNe : particle.mass ≠ 0 := ne_of_gt physical
  field_simp [massNe]
  ring

/-- Different connected or direction branches may use different profiles.
Only a local branch, not a global direction-blind energy function, is needed. -/
def LocalEnergyBranchAt (particle : Species)
    (density : Real -> Real -> Real) (potential profile : Real -> Real)
    (position velocity : Real) : Prop :=
  (fun x => density x velocity) =ᶠ[nhds position]
      (fun x => energyDensity particle potential profile x velocity) /\
    density position =ᶠ[nhds velocity]
      energyDensity particle potential profile position

theorem local_energy_branch_is_stationary
    (particle : Species) (density : Real -> Real -> Real)
    (potential profile : Real -> Real) (position velocity : Real)
    (physical : particle.Physical)
    (potentialRegular : DifferentiableAt Real potential position)
    (profileRegular : DifferentiableAt Real profile
      (energy particle potential position velocity))
    (branch : LocalEnergyBranchAt particle density potential profile position velocity) :
    StationaryAt particle density potential position velocity := by
  have hx := (energy_density_spatial_derivative particle potential profile
    position velocity potentialRegular profileRegular).congr_of_eventuallyEq branch.1
  have hv := (energy_density_velocity_derivative particle potential profile
    position velocity profileRegular).congr_of_eventuallyEq branch.2
  refine ⟨physical, ⟨hx.differentiableAt, hv.differentiableAt, potentialRegular⟩, ?_⟩
  unfold stationaryResidual
  rw [hx.deriv, hv.deriv]
  have massNe : particle.mass ≠ 0 := ne_of_gt physical
  field_simp [massNe]
  ring

def perturbedDensity (amplitude : Real) (equilibrium : Real -> Real)
    (perturbation : Distribution) : Distribution :=
  fun time position velocity =>
    equilibrium velocity + amplitude * perturbation time position velocity

def perturbedPotential (amplitude : Real) (potential : Potential) : Potential :=
  fun time position => amplitude * potential time position

def linearizedResidual (particle : Species) (equilibrium : Real -> Real)
    (perturbation : Distribution) (potential : Potential)
    (time position velocity : Real) : Real :=
  deriv (fun t => perturbation t position velocity) time +
    velocity * deriv (fun x => perturbation time x velocity) position -
      particle.charge / particle.mass * deriv (potential time) position *
        deriv equilibrium velocity

def quadraticForceTerm (particle : Species) (perturbation : Distribution)
    (potential : Potential) (time position velocity : Real) : Real :=
  -(particle.charge / particle.mass) * deriv (potential time) position *
    deriv (perturbation time position) velocity

/-- The discarded term is exactly quadratic in the disturbance amplitude. -/
theorem exact_perturbation_residual
    (particle : Species) (equilibrium : Real -> Real)
    (perturbation : Distribution) (potential : Potential)
    (time position velocity amplitude : Real)
    (equilibriumRegular : DifferentiableAt Real equilibrium velocity)
    (regular : RegularAt perturbation potential time position velocity) :
    residual particle (perturbedDensity amplitude equilibrium perturbation)
        (perturbedPotential amplitude potential) time position velocity =
      amplitude * linearizedResidual particle equilibrium perturbation potential
        time position velocity +
        amplitude ^ 2 * quadraticForceTerm particle perturbation potential
          time position velocity := by
  rcases regular with ⟨ht, hx, hv, hp⟩
  have hdt := (ht.hasDerivAt.const_mul amplitude).const_add (equilibrium velocity)
  have hdx := (hx.hasDerivAt.const_mul amplitude).const_add (equilibrium velocity)
  have hdv : HasDerivAt
      (perturbedDensity amplitude equilibrium perturbation time position)
      (deriv equilibrium velocity + amplitude * deriv (perturbation time position) velocity)
      velocity :=
    equilibriumRegular.hasDerivAt.add (hv.hasDerivAt.const_mul amplitude)
  have hdp : HasDerivAt (perturbedPotential amplitude potential time)
      (amplitude * deriv (potential time) position) position :=
    hp.hasDerivAt.const_mul amplitude
  dsimp only [residual, perturbedDensity, perturbedPotential,
    linearizedResidual, quadraticForceTerm]
  rw [hdt.deriv, hdx.deriv, hdv.deriv, hdp.deriv]
  ring

/-- The linearized kinetic equation is the actual first variation at zero. -/
theorem linearized_residual_is_first_variation
    (particle : Species) (equilibrium : Real -> Real)
    (perturbation : Distribution) (potential : Potential)
    (time position velocity : Real)
    (equilibriumRegular : DifferentiableAt Real equilibrium velocity)
    (regular : RegularAt perturbation potential time position velocity) :
    HasDerivAt
      (fun amplitude => residual particle
        (perturbedDensity amplitude equilibrium perturbation)
        (perturbedPotential amplitude potential) time position velocity)
      (linearizedResidual particle equilibrium perturbation potential
        time position velocity) 0 := by
  have equation := funext (fun amplitude => exact_perturbation_residual particle
    equilibrium perturbation potential time position velocity amplitude
      equilibriumRegular regular)
  rw [equation]
  convert ((hasDerivAt_id (0 : Real)).mul_const
    (linearizedResidual particle equilibrium perturbation potential time position velocity)).add
      (((hasDerivAt_id (0 : Real)).pow 2).mul_const
        (quadraticForceTerm particle perturbation potential time position velocity)) using 1
  norm_num

def fourierPhase (waveNumber position : Real) : Complex :=
  Complex.exp (Complex.I * (waveNumber : Complex) * (position : Complex))

theorem fourier_phase_has_derivative (waveNumber position : Real) :
    HasDerivAt (fourierPhase waveNumber)
      (Complex.I * (waveNumber : Complex) * fourierPhase waveNumber position)
      position := by
  have exponent := (Complex.ofRealCLM.hasDerivAt (x := position)).const_mul
    (Complex.I * (waveNumber : Complex))
  convert exponent.cexp using 1
  simp only [fourierPhase, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
  ring

theorem fourier_phase_ne_zero (waveNumber position : Real) :
    fourierPhase waveNumber position ≠ 0 := Complex.exp_ne_zero _

theorem fourier_phase_norm (waveNumber position : Real) :
    ‖fourierPhase waveNumber position‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp]

theorem fourier_phase_add (waveNumber first second : Real) :
    fourierPhase waveNumber (first + second) =
      fourierPhase waveNumber first * fourierPhase waveNumber second := by
  simp [fourierPhase, mul_add, Complex.exp_add]

/-- Free streaming changes each velocity component's phase, not its modulus. -/
def freeStreamingAmplitude (waveNumber : Real) (initial : Real -> Complex)
    (time velocity : Real) : Complex :=
  fourierPhase (-waveNumber * velocity) time * initial velocity

theorem free_streaming_amplitude_has_derivative
    (waveNumber : Real) (initial : Real -> Complex) (time velocity : Real) :
    HasDerivAt (fun t => freeStreamingAmplitude waveNumber initial t velocity)
      (-Complex.I * ((waveNumber * velocity : Real) : Complex) *
        freeStreamingAmplitude waveNumber initial time velocity) time := by
  convert (fourier_phase_has_derivative (-waveNumber * velocity) time).mul_const
    (initial velocity) using 1
  simp only [freeStreamingAmplitude]
  push_cast
  ring

theorem free_streaming_preserves_velocity_modulus
    (waveNumber : Real) (initial : Real -> Complex) (time velocity : Real) :
    ‖freeStreamingAmplitude waveNumber initial time velocity‖ = ‖initial velocity‖ := by
  simp [freeStreamingAmplitude, fourier_phase_norm]

theorem free_streaming_composes
    (waveNumber : Real) (initial : Real -> Complex) (first second : Real) :
    freeStreamingAmplitude waveNumber (freeStreamingAmplitude waveNumber initial first) second =
      freeStreamingAmplitude waveNumber initial (first + second) := by
  ext velocity
  simp only [freeStreamingAmplitude, fourier_phase_add]
  ring

theorem free_streaming_is_reversible
    (waveNumber : Real) (initial : Real -> Complex) (time : Real) :
    freeStreamingAmplitude waveNumber (freeStreamingAmplitude waveNumber initial time) (-time) =
      initial := by
  rw [free_streaming_composes]
  ext velocity
  simp [freeStreamingAmplitude, fourierPhase]

/-- An imposed velocity reversal converts subsequent forward streaming into
retracing the earlier phases. The operation is not autonomous relaxation. -/
theorem velocity_reversal_conjugates_free_streaming
    (waveNumber : Real) (initial : Real -> Complex) (turn elapsed velocity : Real) :
    freeStreamingAmplitude waveNumber
        (fun v => freeStreamingAmplitude waveNumber initial turn (-v)) elapsed velocity =
      freeStreamingAmplitude waveNumber initial (turn - elapsed) (-velocity) := by
  simp only [freeStreamingAmplitude, fourierPhase, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem velocity_reversal_and_forward_streaming_recover_reflected_initial
    (waveNumber : Real) (initial : Real -> Complex) (turn velocity : Real) :
    freeStreamingAmplitude waveNumber
        (fun v => freeStreamingAmplitude waveNumber initial turn (-v)) turn velocity =
      initial (-velocity) := by
  rw [velocity_reversal_conjugates_free_streaming, sub_self]
  simp [freeStreamingAmplitude, fourierPhase]

def fourierDistribution (waveNumber : Real)
    (amplitude : Real -> Real -> Complex) : Real -> Real -> Real -> Complex :=
  fun time position velocity => fourierPhase waveNumber position * amplitude time velocity

def fourierPotential (waveNumber : Real)
    (amplitude : Real -> Complex) : Real -> Real -> Complex :=
  fun time position => fourierPhase waveNumber position * amplitude time

theorem fourier_potential_second_derivative (waveNumber time position : Real)
    (amplitude : Real -> Complex) :
    deriv (deriv (fourierPotential waveNumber amplitude time)) position =
      -((waveNumber ^ 2 : Real) : Complex) * fourierPhase waveNumber position *
        amplitude time := by
  have first : deriv (fourierPotential waveNumber amplitude time) =
      fun x => Complex.I * (waveNumber : Complex) * fourierPhase waveNumber x *
        amplitude time :=
    funext (fun x => ((fourier_phase_has_derivative waveNumber x).mul_const
      (amplitude time)).deriv)
  rw [first]
  have second := ((fourier_phase_has_derivative waveNumber position).const_mul
    (Complex.I * (waveNumber : Complex))).mul_const (amplitude time)
  rw [second.deriv]
  push_cast
  calc
    _ = Complex.I ^ 2 * (waveNumber : Complex) ^ 2 *
        fourierPhase waveNumber position * amplitude time := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- The sign in the Fourier Poisson equation follows from differentiating
the same spatial phase twice. This also works for the original 3D velocity
integral rather than only its longitudinal marginal. -/
theorem fourier_poisson_equation_iff
    {Velocity : Type*} [MeasureSpace Velocity]
    (charge waveNumber position : Real) (distribution : Velocity -> Complex)
    (potential : Complex) :
    deriv (deriv (fun x => fourierPhase waveNumber x * potential)) position =
        -((4 * Real.pi * charge : Real) : Complex) *
          (∫ velocity : Velocity, fourierPhase waveNumber position * distribution velocity) ↔
      ((waveNumber ^ 2 : Real) : Complex) * potential =
        ((4 * Real.pi * charge : Real) : Complex) *
          ∫ velocity : Velocity, distribution velocity := by
  have second := fourier_potential_second_derivative waveNumber 0 position (fun _ => potential)
  change deriv (deriv (fun x => fourierPhase waveNumber x * potential)) position = _ at second
  rw [second, MeasureTheory.integral_const_mul]
  constructor
  · intro equation
    apply mul_left_cancel₀ (fourier_phase_ne_zero waveNumber position)
    calc
      _ = -(-((waveNumber ^ 2 : Real) : Complex) *
          fourierPhase waveNumber position * potential) := by ring
      _ = -(-((4 * Real.pi * charge : Real) : Complex) *
          (fourierPhase waveNumber position * ∫ velocity : Velocity, distribution velocity)) :=
        congrArg Neg.neg equation
      _ = _ := by ring
  · intro equation
    calc
      _ = -fourierPhase waveNumber position *
          (((waveNumber ^ 2 : Real) : Complex) * potential) := by ring
      _ = -fourierPhase waveNumber position *
          (((4 * Real.pi * charge : Real) : Complex) *
            ∫ velocity : Velocity, distribution velocity) := by rw [equation]
      _ = _ := by ring

def complexLinearizedResidual (particle : Species) (equilibrium : Real -> Real)
    (perturbation : Real -> Real -> Real -> Complex)
    (potential : Real -> Real -> Complex) (time position velocity : Real) : Complex :=
  deriv (fun t => perturbation t position velocity) time +
    (velocity : Complex) * deriv (fun x => perturbation time x velocity) position -
      ((particle.charge / particle.mass : Real) : Complex) *
        deriv (potential time) position * ((deriv equilibrium velocity : Real) : Complex)

/-- The longitudinal velocity can also be one slice of a three-dimensional
distribution, with the two transverse velocities fixed. -/
structure FourierKineticMode where
  particle : Species
  waveNumber : Real
  equilibrium : Real -> Real
  distribution : Real -> Real -> Complex
  potential : Real -> Complex

namespace FourierKineticMode

def residual (mode : FourierKineticMode) (time velocity : Real) : Complex :=
  deriv (fun t => mode.distribution t velocity) time +
    Complex.I * ((mode.waveNumber * velocity : Real) : Complex) *
      mode.distribution time velocity -
    Complex.I * (mode.waveNumber : Complex) *
      ((mode.particle.charge / mode.particle.mass : Real) : Complex) *
        mode.potential time * ((deriv mode.equilibrium velocity : Real) : Complex)

def KineticAt (mode : FourierKineticMode) (time velocity : Real) : Prop :=
  mode.particle.Physical /\ mode.waveNumber ≠ 0 /\
    DifferentiableAt Real mode.equilibrium velocity /\
      DifferentiableAt Real (fun t => mode.distribution t velocity) time /\
        mode.residual time velocity = 0

def PoissonAt (mode : FourierKineticMode) (time : Real) : Prop :=
  Integrable (mode.distribution time) /\
    ((mode.waveNumber ^ 2 : Real) : Complex) * mode.potential time =
      ((4 * Real.pi * mode.particle.charge : Real) : Complex) *
        ∫ velocity : Real, mode.distribution time velocity

theorem fourier_mode_factors_actual_linearized_equation
    (mode : FourierKineticMode) (time position velocity : Real)
    (timeRegular : DifferentiableAt Real
      (fun t => mode.distribution t velocity) time) :
    complexLinearizedResidual mode.particle mode.equilibrium
        (fourierDistribution mode.waveNumber mode.distribution)
        (fourierPotential mode.waveNumber mode.potential)
          time position velocity =
      fourierPhase mode.waveNumber position * mode.residual time velocity := by
  have ht := timeRegular.hasDerivAt.const_mul (fourierPhase mode.waveNumber position)
  have hx := (fourier_phase_has_derivative mode.waveNumber position).mul_const
    (mode.distribution time velocity)
  have hp : HasDerivAt (fourierPotential mode.waveNumber mode.potential time)
      (Complex.I * (mode.waveNumber : Complex) *
        fourierPhase mode.waveNumber position * mode.potential time) position :=
    (fourier_phase_has_derivative mode.waveNumber position).mul_const
      (mode.potential time)
  dsimp only [complexLinearizedResidual, fourierDistribution, residual]
  rw [ht.deriv, hx.deriv, hp.deriv]
  push_cast
  ring

theorem kinetic_mode_iff_actual_linearized_equation
    (mode : FourierKineticMode) (time position velocity : Real)
    (timeRegular : DifferentiableAt Real
      (fun t => mode.distribution t velocity) time) :
    complexLinearizedResidual mode.particle mode.equilibrium
        (fourierDistribution mode.waveNumber mode.distribution)
        (fourierPotential mode.waveNumber mode.potential)
          time position velocity = 0 ↔ mode.residual time velocity = 0 := by
  rw [fourier_mode_factors_actual_linearized_equation mode time position velocity
    timeRegular, mul_eq_zero]
  simp [fourier_phase_ne_zero]

end FourierKineticMode

/-- A finite collection of actual phase-space distributions, with a distinct
fixed charge background for sources such as Landau's immobile ions. -/
structure FinitePlasma (SpeciesIndex : Type*) where
  particle : SpeciesIndex -> Species
  density : SpeciesIndex -> Distribution
  potential : Potential
  fixedChargeDensity : Real -> Real

namespace FinitePlasma

variable {SpeciesIndex : Type*} [Fintype SpeciesIndex]

def chargeDensity (model : FinitePlasma SpeciesIndex)
    (time position : Real) : Real :=
  model.fixedChargeDensity position +
    ∑ species, (model.particle species).charge *
      ∫ velocity : Real, model.density species time position velocity

def PoissonAt (model : FinitePlasma SpeciesIndex)
    (time position : Real) : Prop :=
  DifferentiableAt Real (model.potential time) position /\
    DifferentiableAt Real (deriv (model.potential time)) position /\
      deriv (deriv (model.potential time)) position =
        -4 * Real.pi * model.chargeDensity time position

def NonvacuousVlasovPoissonAt (model : FinitePlasma SpeciesIndex)
    (time position : Real) : Prop :=
  (∃ species velocity, 0 < model.density species time position velocity) /\
    (∀ species,
      Integrable (model.density species time position) /\
        (∀ velocity, 0 <= model.density species time position velocity) /\
          (∀ velocity, CollisionlessAt (model.particle species)
            (model.density species) model.potential time position velocity)) /\
      model.PoissonAt time position

theorem nonvacuous_vlasov_poisson_retains_actual_charge_density
    (model : FinitePlasma SpeciesIndex) (time position : Real)
    (physical : model.NonvacuousVlasovPoissonAt time position) :
    deriv (deriv (model.potential time)) position =
      -4 * Real.pi *
        (model.fixedChargeDensity position +
          ∑ species, (model.particle species).charge *
            ∫ velocity : Real, model.density species time position velocity) :=
  physical.2.2.2.2

end FinitePlasma

namespace Countermodels

/-- An integrable positive velocity density, not a symbolic occupation label. -/
def cauchyDensity (velocity : Real) : Real := (1 + velocity ^ 2)⁻¹

theorem cauchy_density_positive (velocity : Real) : 0 < cauchyDensity velocity := by
  exact inv_pos.mpr (by nlinarith [sq_nonneg velocity])

theorem cauchy_density_differentiable (velocity : Real) :
    DifferentiableAt Real cauchyDensity velocity := by
  unfold cauchyDensity
  fun_prop (disch := nlinarith [sq_nonneg velocity])

theorem cauchy_density_integrable : Integrable cauchyDensity :=
  integrable_inv_one_add_sq

theorem cauchy_density_integral : (∫ velocity : Real, cauchyDensity velocity) = Real.pi :=
  integral_univ_inv_one_add_sq

/-- `false` is the electron and `true` the ion; the second population can be
varied without changing either species' stationary kinetic equation. -/
def homogeneousPlasma (ionMultiplicity : Real) : FinitePlasma Bool where
  particle := fun species => ⟨if species then 1 else -1, 1⟩
  density := fun species _time _position velocity =>
    (if species then ionMultiplicity else 1) * cauchyDensity velocity
  potential := fun _time _position => 0
  fixedChargeDensity := fun _position => 0

theorem homogeneous_density_obeys_actual_kinetic_equation
    (ionMultiplicity time position velocity : Real) (species : Bool) :
    CollisionlessAt ((homogeneousPlasma ionMultiplicity).particle species)
      ((homogeneousPlasma ionMultiplicity).density species)
      (homogeneousPlasma ionMultiplicity).potential time position velocity := by
  refine ⟨by norm_num [Species.Physical, homogeneousPlasma], ?_, ?_⟩
  · exact ⟨differentiableAt_const _, differentiableAt_const _,
      (cauchy_density_differentiable velocity).const_mul _, differentiableAt_const _⟩
  · simp [residual, homogeneousPlasma]

theorem homogeneous_charge_density (ionMultiplicity time position : Real) :
    (homogeneousPlasma ionMultiplicity).chargeDensity time position =
      (ionMultiplicity - 1) * Real.pi := by
  have scaled : (∫ velocity : Real, ionMultiplicity * cauchyDensity velocity) =
      ionMultiplicity * Real.pi := by
    rw [MeasureTheory.integral_const_mul, cauchy_density_integral]
  simp [FinitePlasma.chargeDensity, homogeneousPlasma,
    cauchy_density_integral, scaled]
  ring

theorem neutral_homogeneous_plasma_is_nonvacuous (time position : Real) :
    (homogeneousPlasma 1).NonvacuousVlasovPoissonAt time position := by
  refine ⟨⟨false, 0, ?_⟩, ?_, ?_⟩
  · simpa [homogeneousPlasma] using cauchy_density_positive 0
  · intro species
    refine ⟨cauchy_density_integrable.const_mul _, ?_, ?_⟩
    · intro velocity
      simpa [homogeneousPlasma] using (cauchy_density_positive velocity).le
    · intro velocity
      exact homogeneous_density_obeys_actual_kinetic_equation 1 time position velocity species
  · refine ⟨differentiableAt_const _, ?_, ?_⟩
    · simp [homogeneousPlasma]
    · change deriv (deriv (fun _ : Real => (0 : Real))) position =
        -4 * Real.pi * (homogeneousPlasma 1).chargeDensity time position
      rw [homogeneous_charge_density]
      norm_num

theorem stationary_positive_populations_do_not_supply_poisson_closure :
    (∀ species velocity, CollisionlessAt ((homogeneousPlasma 2).particle species)
      ((homogeneousPlasma 2).density species) (homogeneousPlasma 2).potential 0 0 velocity) /\
    (∀ species velocity, 0 < (homogeneousPlasma 2).density species 0 0 velocity) /\
    ¬(homogeneousPlasma 2).PoissonAt 0 0 := by
  refine ⟨fun species velocity =>
    homogeneous_density_obeys_actual_kinetic_equation 2 0 0 velocity species, ?_, ?_⟩
  · intro species velocity
    cases species
    · simpa [homogeneousPlasma] using cauchy_density_positive velocity
    · change 0 < 2 * cauchyDensity velocity
      exact mul_pos (by norm_num) (cauchy_density_positive velocity)
  · intro poisson
    have charge := homogeneous_charge_density 2 0 0
    have equation := poisson.2.2
    rw [charge] at equation
    norm_num [homogeneousPlasma, ne_of_gt Real.pi_pos] at equation

end Countermodels

end

end ElectrostaticKinetic

end PhysicsLogic.Framework
