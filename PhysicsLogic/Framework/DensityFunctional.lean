import PhysicsLogic.Philosophy.DescriptiveCompleteness
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Ground-Density Variational Semantics

Hohenberg-Kohn 1964 derives, and Kohn-Sham 1965 explicitly imports, the same
narrow exact inference. A selected physical ground state has a density at a
fixed particle number. External-potential energy plus a universal internal
functional attains the physical ground energy at that density and is minimal
over the paper-declared representable density domain.

The context owns the selected state, potential, and particle number. Its
proof-free selected model derives the density from that state and retains the
density and particle-number maps, both route-used physical predicates, and all
three energy functions. Thus a candidate cannot choose its own physical
indices or silently change the functional, admissible domain, or meaning of a
selected ground state while continuing to count as the same route.

The reusable variational API does not promote density determination,
nondegeneracy, orbitals, or approximation schemes into shared hypotheses.
Source-qualified countermodels separately retain the original Hohenberg-Kohn
and Kohn-Sham assumptions, constructions, limitations, and rejected overclaims.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.ExplanationModes

universe uPotential uGroundState uDensity uTheory uWorld uDerivation

/--
Proof-free data and proposition families selected by one exact
ground-density variational route.

No field supplies a proof of setup, variational calculation, attainment,
minimization, applicability, or interpretation.
-/
structure GroundDensityModel
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  state : GroundState
  potential : Potential
  density : Density
  particleNumber : Nat
  densityOf : GroundState → Density
  particleNumberOf : Density → Nat
  groundStateAt : GroundState → Potential → Nat → Prop
  admissibleDensityAt : Density → Nat → Prop
  externalPotentialEnergy : Potential → Density → Real
  universalInternalEnergy : Density → Real
  physicalGroundEnergy : Potential → Real

/--
The selected state, external potential, density, and particle-number sector
constrained by one complete ground-density variational route. Satisfaction
additionally requires the exact selected setup and variational calculation.
-/
structure GroundDensityVariationalConstraint
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  state : GroundState
  potential : Potential
  density : Density
  particleNumber : Nat

/--
The exact fixed-particle-number energy-minimum phenomenon explained by the
ground-density variational route.
-/
structure GroundDensityEnergyMinimumPhenomenon
    (Potential : Type uPotential) (Density : Type uDensity) where
  potential : Potential
  density : Density
  particleNumber : Nat
  physicalGroundEnergy : Real

/--
Proof-free source constraint for one paper-local ground-density variational
route. The typed token and its paper-local interpretation are retained without
storing either a proof that the source route obtains or a variational output.
This distinguishes an original derivation from a later paper's imported use of
the same exact minimum.
-/
structure GroundDensityVariationalSourceConstraint
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity)
    (Derivation : Type uDerivation) where
  model : GroundDensityModel Potential GroundState Density
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- A paper-local theory object paired with the selected exact model. -/
structure GroundDensityTheory
    (Theory : Type uTheory)
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  theory : Theory
  model : GroundDensityModel Potential GroundState Density

/-- A represented physical system paired with the selected exact model. -/
structure GroundDensityWorld
    (World : Type uWorld)
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  world : World
  model : GroundDensityModel Potential GroundState Density

/-- Exactly the claims retained by the shared variational route. -/
inductive GroundDensityVariationalClaim where
  | selectedGroundDensitySemantics
  | selectedGroundDensitySetup
  | variationalCalculation
  | variationalRouteApplicable
  | attainsPhysicalGroundEnergy
  | minimumOnAdmissibleDomain
  | groundDensityVariational
  | establishedGroundDensityVariational
deriving DecidableEq, Repr

/-- Paper-local theory and world meanings for the exact shared model. -/
structure GroundDensityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  theoryUsesGroundDensityModel :
    Theory → GroundDensityModel Potential GroundState Density → Prop
  groundDensityModelRepresentsWorld :
    GroundDensityModel Potential GroundState Density → World → Prop
  theoryClaim :
    Theory →
      GroundDensityModel Potential GroundState Density →
        GroundDensityVariationalClaim → Prop
  physicalClaim :
    World →
      GroundDensityModel Potential GroundState Density →
        GroundDensityVariationalClaim → Prop

/--
The shared semantic boundary for the repeated variational route. Ground-state
determination is intentionally absent: Hohenberg-Kohn proves it only in a
paper-local nondegenerate scope, while Kohn-Sham reuses the variational input
without independently realizing that determination argument.
-/
structure DensityFunctionalContext
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity) where
  selectedState : GroundState
  selectedPotential : Potential
  selectedParticleNumber : Nat
  densityOf : GroundState → Density
  particleNumber : Density → Nat
  groundStateAt : GroundState → Potential → Nat → Prop
  admissibleDensityAt : Density → Nat → Prop
  externalPotentialEnergy : Potential → Density → Real
  universalInternalEnergy : Density → Real
  physicalGroundEnergy : Potential → Real

namespace GroundDensityModel

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}

def TotalEnergy
    (model : GroundDensityModel Potential GroundState Density)
    (potential : Potential) (density : Density) : Real :=
  model.externalPotentialEnergy potential density +
    model.universalInternalEnergy density

/--
The selected state, density, and particle-number sector are mutually
consistent under the exact maps stored in the model.
-/
def SelectedGroundDensitySetup
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.groundStateAt
      model.state model.potential model.particleNumber ∧
    model.density = model.densityOf model.state ∧
      model.particleNumberOf model.density = model.particleNumber ∧
        model.admissibleDensityAt model.density model.particleNumber

def AttainsPhysicalGroundEnergy
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.TotalEnergy model.potential model.density =
    model.physicalGroundEnergy model.potential

def MinimizesOverAdmissibleDensities
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  ∀ candidateDensity,
    model.admissibleDensityAt candidateDensity model.particleNumber →
      model.TotalEnergy model.potential model.density ≤
        model.TotalEnergy model.potential candidateDensity

/--
The paper-local exact calculation, stated as an implication so that its
premise and output remain visible. Applicability separately requires the
selected setup and therefore cannot be obtained vacuously.
-/
def VariationalCalculation
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.SelectedGroundDensitySetup →
    model.AttainsPhysicalGroundEnergy ∧
      model.MinimizesOverAdmissibleDensities

def TechnicalRouteApplicable
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.SelectedGroundDensitySetup ∧ model.VariationalCalculation

def GroundDensityVariational
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.SelectedGroundDensitySetup ∧
    model.AttainsPhysicalGroundEnergy ∧
      model.MinimizesOverAdmissibleDensities

/--
The complete inhabited ground-density route at one selected model.

The proposition keeps the physical ground-state selection, density and
particle-number consistency, membership of the selected density in the
declared admissible domain, exact energy attainment, and minimization
together. It cannot be satisfied merely because the implication-valued
variational calculation has a false setup or an empty admissible domain.
-/
def NonvacuousGroundDensityVariationalAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.groundStateAt
      model.state model.potential model.particleNumber ∧
    model.density = model.densityOf model.state ∧
      model.particleNumberOf model.density = model.particleNumber ∧
        model.admissibleDensityAt model.density model.particleNumber ∧
          model.AttainsPhysicalGroundEnergy ∧
            model.MinimizesOverAdmissibleDensities

/-- A read-back into the model's primitive physical relations and energy maps.
No setup, attainment, or minimization predicate remains hidden on the right. -/
theorem nonvacuous_ground_density_iff_primitive_specification
    (model : GroundDensityModel Potential GroundState Density) :
    model.NonvacuousGroundDensityVariationalAt ↔
      model.groundStateAt model.state model.potential model.particleNumber ∧
        model.density = model.densityOf model.state ∧
          model.particleNumberOf model.density = model.particleNumber ∧
            model.admissibleDensityAt model.density model.particleNumber ∧
              model.externalPotentialEnergy model.potential model.density +
                  model.universalInternalEnergy model.density = model.physicalGroundEnergy model.potential ∧
                ∀ candidate, model.admissibleDensityAt candidate model.particleNumber →
                  model.externalPotentialEnergy model.potential model.density + model.universalInternalEnergy model.density ≤
                    model.externalPotentialEnergy model.potential candidate + model.universalInternalEnergy candidate :=
  Iff.rfl

/--
The density is a mathematical representative of a physical ground state at a
fixed external potential and particle number. Admissibility, representation,
and physical possibility remain separate relations.
-/
def toGroundStateRepresentationContext
    (model : GroundDensityModel Potential GroundState Density) :
    MathematicalRepresentationContext
      Potential GroundState Density Nat where
  physicallyPossibleAt := model.groundStateAt
  mathematicallyAdmissibleAt := model.admissibleDensityAt
  representsAt := fun density state _potential particleNumber =>
    density = model.densityOf state ∧
      model.particleNumberOf density = particleNumber

/--
Compare a candidate's energy functional with the selected reference model on
the reference's declared density domain. This interpretation of completeness
requires the same potential and number sector, candidate coverage of that
domain, and pointwise equality of total energies. It does not itself certify
either functional against the Hamiltonian or nature, constrain extra candidate
densities, or extend the reference domain to arbitrary normalized densities.
-/
def toAdmissibleDensityCompletenessContext
    (model : GroundDensityModel Potential GroundState Density) :
    CompletenessContext
      (GroundDensityModel Potential GroundState Density) Density Nat where
  physicallyAdmissible := model.admissibleDensityAt
  representedBy := fun candidate density particleNumber =>
    candidate.potential = model.potential ∧
      candidate.particleNumber = particleNumber ∧
        candidate.admissibleDensityAt density particleNumber ∧
          candidate.TotalEnergy candidate.potential density =
            model.TotalEnergy model.potential density

/-- Full readback of this energy-functional interpretation of completeness.
The reference's physical validity remains a separate obligation. -/
theorem density_completeness_iff_domain_coverage_and_energy_agreement
    (model candidate : GroundDensityModel Potential GroundState Density)
    (particleNumber : Nat) :
    model.toAdmissibleDensityCompletenessContext.CompleteAt candidate particleNumber ↔
      (∃ density, model.admissibleDensityAt density particleNumber) ∧
        candidate.potential = model.potential ∧ candidate.particleNumber = particleNumber ∧
          ∀ density, model.admissibleDensityAt density particleNumber →
            candidate.admissibleDensityAt density particleNumber ∧
              candidate.externalPotentialEnergy candidate.potential density +
                  candidate.universalInternalEnergy density =
                model.externalPotentialEnergy model.potential density +
                  model.universalInternalEnergy density := by
  constructor
  · rintro ⟨⟨density, admitted⟩, covers⟩
    have represented := covers density admitted
    refine ⟨⟨density, admitted⟩, represented.1, represented.2.1, ?_⟩
    intro alternative admissible
    exact (covers alternative admissible).2.2
  · rintro ⟨inhabited, samePotential, sameNumber, agrees⟩
    exact ⟨inhabited, fun density admitted =>
      ⟨samePotential, sameNumber, agrees density admitted⟩⟩

/-- Self-comparison is only inhabited domain coverage in the selected number
sector. Even a physically incorrect functional satisfies this identity. -/
theorem self_density_completeness_iff_inhabited_selected_domain
    (model : GroundDensityModel Potential GroundState Density) (particleNumber : Nat) :
    model.toAdmissibleDensityCompletenessContext.CompleteAt model particleNumber ↔
      (∃ density, model.admissibleDensityAt density particleNumber) ∧
        model.particleNumber = particleNumber := by
  rw [density_completeness_iff_domain_coverage_and_energy_agreement]
  constructor
  · rintro ⟨inhabited, _, number, _⟩
    exact ⟨inhabited, number⟩
  · rintro ⟨inhabited, number⟩
    exact ⟨inhabited, rfl, number, fun _ admitted => ⟨admitted, rfl⟩⟩

/--
An inhabited selected ground-density setup supplies the self-coverage
identity on the paper-declared admissible density domain. This does not prove
that the functional is exact or that a different candidate is complete.
-/
theorem selected_ground_density_setup_establishes_scoped_descriptive_completeness
    (model : GroundDensityModel Potential GroundState Density)
    (setup : model.SelectedGroundDensitySetup) :
    model.toAdmissibleDensityCompletenessContext.CompleteAt
      model model.particleNumber := by
  refine ⟨⟨model.density, setup.2.2.2⟩, ?_⟩
  intro density admissible
  exact ⟨rfl, rfl, admissible, rfl⟩

/-- The selected density is an admissible representative of a physical ground state. -/
def DirectPhysicallySoundGroundDensityRepresentationAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.toGroundStateRepresentationContext
    |>.PhysicallySoundRepresentationAt
      model.density model.state model.potential model.particleNumber

/-- The typed variational constraint selected by this exact model. -/
def selectedGroundDensityVariationalConstraint
    (model : GroundDensityModel Potential GroundState Density) :
    GroundDensityVariationalConstraint Potential GroundState Density where
  state := model.state
  potential := model.potential
  density := model.density
  particleNumber := model.particleNumber

/-- The typed energy-minimum phenomenon selected by this exact model. -/
def selectedGroundDensityEnergyMinimumPhenomenon
    (model : GroundDensityModel Potential GroundState Density) :
    GroundDensityEnergyMinimumPhenomenon Potential Density where
  potential := model.potential
  density := model.density
  particleNumber := model.particleNumber
  physicalGroundEnergy := model.physicalGroundEnergy model.potential

/-- Exact proof-free source constraint selected by a model and source token. -/
def selectedGroundDensityVariationalSourceConstraint
    (model : GroundDensityModel Potential GroundState Density)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GroundDensityVariationalSourceConstraint
      Potential GroundState Density Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

theorem selected_ground_density_setup_realizes_physically_sound_representation
    (model : GroundDensityModel Potential GroundState Density)
    (setup : model.SelectedGroundDensitySetup) :
    model.DirectPhysicallySoundGroundDensityRepresentationAt :=
  ⟨setup.2.2.2, ⟨setup.2.1, setup.2.2.1⟩, setup.1⟩

end GroundDensityModel

namespace DensityFunctionalContext

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}
  (context : DensityFunctionalContext Potential GroundState Density)

def TotalEnergy
    (potential : Potential) (density : Density) : Real :=
  context.externalPotentialEnergy potential density +
    context.universalInternalEnergy density

/-- The exact proof-free model induced by this context at selected indices. -/
def modelAt
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    GroundDensityModel Potential GroundState Density :=
  {
    state := state
    potential := potential
    density := context.densityOf state
    particleNumber := particleNumber
    densityOf := context.densityOf
    particleNumberOf := context.particleNumber
    groundStateAt := context.groundStateAt
    admissibleDensityAt := context.admissibleDensityAt
    externalPotentialEnergy := context.externalPotentialEnergy
    universalInternalEnergy := context.universalInternalEnergy
    physicalGroundEnergy := context.physicalGroundEnergy
  }

/--
The unique proof-free model fixed by the context's selected ground state,
external potential, and particle-number sector.
-/
def selectedModel :
    GroundDensityModel Potential GroundState Density :=
  context.modelAt
    context.selectedState context.selectedPotential
      context.selectedParticleNumber

/--
The selected model is exactly the context-owned model. This equality retains
all seven route-used maps, predicates, and energy functions in addition to the
selected state, potential, derived density, and particle number.
-/
def SelectedGroundDensitySemanticsAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model = context.selectedModel

def GroundDensitySetupAt
    (_context : DensityFunctionalContext Potential GroundState Density)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.SelectedGroundDensitySetup

/--
The exact pre-output setup used for theory/model/world grounding. It fixes the
context-selected model together with its physical ground state, derived
density, fixed particle-number sector, and selected-density admissibility. It
assumes neither energy attainment nor minimization.
-/
def SelectedGroundDensitySetupAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  context.SelectedGroundDensitySemanticsAt model ∧
    context.GroundDensitySetupAt model

def AttainsGroundEnergyAt
    (_context : DensityFunctionalContext Potential GroundState Density)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.AttainsPhysicalGroundEnergy

def MinimizesOverAdmissibleDensitiesAt
    (_context : DensityFunctionalContext Potential GroundState Density)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.MinimizesOverAdmissibleDensities

def VariationalCalculationAt
    (_context : DensityFunctionalContext Potential GroundState Density)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.VariationalCalculation

def GroundDensityVariationalAt
    (_context : DensityFunctionalContext Potential GroundState Density)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  model.GroundDensityVariational

/--
A global paper-local helper from which selected calculations may be
instantiated. It is not itself part of route applicability: the selected
model consumes only the implication at its own state, potential, density, and
particle number.
-/
def GroundDensityVariationalBridge : Prop :=
  ∀ state potential particleNumber,
    let model := context.modelAt state potential particleNumber
    model.SelectedGroundDensitySetup →
      model.AttainsPhysicalGroundEnergy ∧
        model.MinimizesOverAdmissibleDensities

def GroundDensityVariationalRouteApplicableAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  context.SelectedGroundDensitySemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedGroundDensityVariationalAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  context.SelectedGroundDensitySemanticsAt model ∧
    model.NonvacuousGroundDensityVariationalAt

/-!
The structural projection is deliberately route-bounded. A candidate
satisfies the selected constraint only when its exact selected ground-state,
density, fixed-particle-number setup, and variational calculation are
applicable. Energy equality or a declared minimum by itself is therefore not
an explanation.
-/
def toStructuralExplanationContext
    (model : GroundDensityModel Potential GroundState Density) :
    StructuralExplanationContext
      (GroundDensityModel Potential GroundState Density)
      (GroundDensityVariationalConstraint Potential GroundState Density)
      (GroundDensityEnergyMinimumPhenomenon Potential Density)
      Nat where
  satisfies := fun candidate constraint particleNumber =>
    candidate = model ∧
      constraint = model.selectedGroundDensityVariationalConstraint ∧
        particleNumber = model.particleNumber ∧
          context.GroundDensityVariationalRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon particleNumber =>
    candidate = model ∧
      phenomenon = model.selectedGroundDensityEnergyMinimumPhenomenon ∧
        particleNumber = model.particleNumber ∧
          candidate.TotalEnergy phenomenon.potential phenomenon.density =
              phenomenon.physicalGroundEnergy ∧
            ∀ candidateDensity,
              candidate.admissibleDensityAt
                  candidateDensity phenomenon.particleNumber →
                candidate.TotalEnergy phenomenon.potential phenomenon.density ≤
                  candidate.TotalEnergy phenomenon.potential candidateDensity

/--
The complete selected route structurally explains why the exact ground
density attains the physical energy and minimizes the functional on the
declared fixed-particle-number domain.
-/
def DirectStructuralGroundDensityVariationalExplanationAt
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedGroundDensityEnergyMinimumPhenomenon
      model.particleNumber

/-!
The source-sensitive projection retains the same exact selected route and
energy-minimum phenomenon while requiring a realized typed paper source. An
original universal-functional derivation and a later imported variational
foundation therefore cannot be exchanged merely because their shared output
is extensionally identical.
-/
def toSourceStructuralExplanationContext
    (model : GroundDensityModel Potential GroundState Density)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (GroundDensityModel Potential GroundState Density)
      (GroundDensityVariationalSourceConstraint
        Potential GroundState Density Derivation)
      (GroundDensityEnergyMinimumPhenomenon Potential Density)
      Nat where
  satisfies := fun candidate constraint particleNumber =>
    candidate = model ∧
      constraint =
          model.selectedGroundDensityVariationalSourceConstraint
            sourceDerivation derivationObtains ∧
        particleNumber = model.particleNumber ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedGroundDensityVariationalConstraint
                particleNumber
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local route. -/
def SourceStructuralGroundDensityVariationalExplanationAt
    (model : GroundDensityModel Potential GroundState Density)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedGroundDensityEnergyMinimumPhenomenon model.particleNumber

theorem established_ground_density_iff_selected_and_nonvacuous
    {model : GroundDensityModel Potential GroundState Density} :
    context.EstablishedGroundDensityVariationalAt model ↔
      context.SelectedGroundDensitySemanticsAt model ∧
        model.NonvacuousGroundDensityVariationalAt :=
  Iff.rfl

def ClaimHoldsAt
    (model : GroundDensityModel Potential GroundState Density) :
    GroundDensityVariationalClaim → Prop
  | .selectedGroundDensitySemantics =>
      context.SelectedGroundDensitySemanticsAt model
  | .selectedGroundDensitySetup =>
      context.GroundDensitySetupAt model
  | .variationalCalculation =>
      context.VariationalCalculationAt model
  | .variationalRouteApplicable =>
      context.GroundDensityVariationalRouteApplicableAt model
  | .attainsPhysicalGroundEnergy =>
      context.AttainsGroundEnergyAt model
  | .minimumOnAdmissibleDomain =>
      context.MinimizesOverAdmissibleDensitiesAt model
  | .groundDensityVariational =>
      context.GroundDensityVariationalAt model
  | .establishedGroundDensityVariational =>
      context.EstablishedGroundDensityVariationalAt model

def groundDensityTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : GroundDensityModel Potential GroundState Density) :
    GroundDensityTheory Theory Potential GroundState Density :=
  ⟨theory, model⟩

def groundDensityWorldAt
    {World : Type uWorld}
    (world : World)
    (model : GroundDensityModel Potential GroundState Density) :
    GroundDensityWorld World Potential GroundState Density :=
  ⟨world, model⟩

/--
Theory use and physical representation require the selected exact model and
its inhabited ground-density setup. They do not presuppose energy attainment,
minimization, or any particular calculation route.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density) :
    TheoryModelContext
      (GroundDensityWorld World Potential GroundState Density)
      (GroundDensityTheory Theory Potential GroundState Density)
      (GroundDensityModel Potential GroundState Density)
      GroundDensityVariationalClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedGroundDensitySetupAt model ∧
        interpretation.theoryUsesGroundDensityModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedGroundDensitySetupAt model ∧
        interpretation.groundDensityModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesGroundDensityModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.groundDensityModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density)
    (theory : Theory)
    (world : World)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (groundDensityTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (groundDensityWorldAt world model) ()

def TheoryModelGroundedGroundDensityVariationalAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density)
    (theory : Theory)
    (world : World)
    (model : GroundDensityModel Potential GroundState Density) : Prop :=
  context.EstablishedGroundDensityVariationalAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem variational_bridge_realizes_calculation_at
    (bridge : context.GroundDensityVariationalBridge)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    context.VariationalCalculationAt
      (context.modelAt state potential particleNumber) :=
  bridge state potential particleNumber

theorem setup_and_calculation_make_ground_density_route_applicable
    {model : GroundDensityModel Potential GroundState Density}
    (selected : context.SelectedGroundDensitySemanticsAt model)
    (setup : context.GroundDensitySetupAt model)
    (calculation : context.VariationalCalculationAt model) :
    context.GroundDensityVariationalRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_ground_density_variational_principle
    {model : GroundDensityModel Potential GroundState Density}
    (applicable :
      context.GroundDensityVariationalRouteApplicableAt model) :
    context.EstablishedGroundDensityVariationalAt model := by
  have outputs := applicable.2.2 applicable.2.1
  exact
    ⟨applicable.1, applicable.2.1.1, applicable.2.1.2.1,
      applicable.2.1.2.2.1, applicable.2.1.2.2.2,
      outputs.1, outputs.2⟩

/--
The applicable fixed-particle-number route is a satisfied structural
constraint necessitating exact energy attainment and minimization. This
source-facing theorem executes the calculation directly and does not consume
an already established variational endpoint.
-/
theorem
    applicable_route_realizes_structural_ground_density_variational_explanation
    {model : GroundDensityModel Potential GroundState Density}
    (applicable :
      context.GroundDensityVariationalRouteApplicableAt model) :
    context.DirectStructuralGroundDensityVariationalExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGroundDensityVariationalConstraint
        model.selectedGroundDensityEnergyMinimumPhenomenon
          model.particleNumber
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedParticleNumber, candidateRoute⟩
    have outputs := candidateRoute.2.2 candidateRoute.2.1
    exact ⟨rfl, rfl, rfl, outputs.1, outputs.2⟩

/--
A realized paper source and the raw applicable route explain the selected
fixed-particle-number minimum without consuming an established endpoint or an
ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_ground_density_variational_explanation
    {model : GroundDensityModel Potential GroundState Density}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.GroundDensityVariationalRouteApplicableAt model) :
    context.SourceStructuralGroundDensityVariationalExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedGroundDensityVariationalSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedGroundDensityEnergyMinimumPhenomenon model.particleNumber
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceParticleNumber, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryParticleNumber,
          candidateRoute⟩
    have outputs := candidateRoute.2.2 candidateRoute.2.1
    exact ⟨rfl, rfl, rfl, outputs.1, outputs.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_ground_density_variational_explanation_exposes_derivation
    {model : GroundDensityModel Potential GroundState Density}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGroundDensityVariationalExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary fixed-
particle-number variational explanation.
-/
theorem
    source_structural_ground_density_variational_explanation_entails_ordinary_explanation
    {model : GroundDensityModel Potential GroundState Density}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGroundDensityVariationalExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralGroundDensityVariationalExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_ground_density_variational_explanation
        ordinarySatisfies.2.2.2

/-- A source-sensitive explanation entails the same direct shared output. -/
theorem
    source_structural_ground_density_variational_explanation_entails_nonvacuous_variational_principle
    {model : GroundDensityModel Potential GroundState Density}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGroundDensityVariationalExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousGroundDensityVariationalAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedGroundDensityEnergyMinimumPhenomenon
        model.particleNumber explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2.2.2.2.2
  exact
    ⟨route.2.1.1, route.2.1.2.1, route.2.1.2.2.1,
      route.2.1.2.2.2, obtains.2.2.2.1, obtains.2.2.2.2⟩

theorem established_variational_and_grounding_establish_theory_model_grounded_variational_principle
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density)
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedGroundDensityVariationalAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem variational_calculation_establishes_ground_density_principle
    {model : GroundDensityModel Potential GroundState Density}
    (setup : context.GroundDensitySetupAt model)
    (calculation : context.VariationalCalculationAt model) :
    context.GroundDensityVariationalAt model := by
  exact ⟨setup, calculation setup⟩

theorem established_variational_principle_exposes_selected_semantics
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.SelectedGroundDensitySemanticsAt model :=
  established.1

theorem established_variational_principle_exposes_complete_route
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.GroundDensityVariationalRouteApplicableAt model := by
  rcases established with
    ⟨selected, ground, density, particleNumber, admissible, attains,
      minimizes⟩
  let setup : context.GroundDensitySetupAt model :=
    ⟨ground, density, particleNumber, admissible⟩
  exact ⟨selected, setup, fun _setup => ⟨attains, minimizes⟩⟩

theorem established_variational_principle_exposes_variational_calculation
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.VariationalCalculationAt model := by
  rcases established.2 with
    ⟨_ground, _density, _particleNumber, _admissible, attains, minimizes⟩
  exact fun _setup => ⟨attains, minimizes⟩

theorem established_variational_principle_exposes_all_components
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.SelectedGroundDensitySemanticsAt model ∧
      context.GroundDensitySetupAt model ∧
        context.VariationalCalculationAt model ∧
          context.AttainsGroundEnergyAt model ∧
            context.MinimizesOverAdmissibleDensitiesAt model :=
  let route :=
    context.established_variational_principle_exposes_complete_route established
  ⟨established.1, route.2.1, route.2.2,
    established.2.2.2.2.2.1, established.2.2.2.2.2.2⟩

theorem
    established_variational_principle_exhibits_nonvacuous_ground_density_variational
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    model.NonvacuousGroundDensityVariationalAt :=
  established.2

/-- Exact selected setup is sufficient for the representation conclusion. -/
theorem selected_context_ground_density_setup_realizes_physically_sound_representation
    {model : GroundDensityModel Potential GroundState Density}
    (setup : context.SelectedGroundDensitySetupAt model) :
    model.DirectPhysicallySoundGroundDensityRepresentationAt :=
  model.selected_ground_density_setup_realizes_physically_sound_representation
    setup.2

/--
An established variational route realizes a physically sound selected density
representation. It does not assert converse representability or density-based
determination of the ground state.
-/
theorem established_variational_principle_realizes_physically_sound_representation
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    model.DirectPhysicallySoundGroundDensityRepresentationAt := by
  let route :=
    context.established_variational_principle_exposes_complete_route established
  exact
    context
      |>.selected_context_ground_density_setup_realizes_physically_sound_representation
        ⟨route.1, route.2.1⟩

theorem established_ground_density_attains_physical_energy
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.AttainsGroundEnergyAt model :=
  established.2.2.2.2.2.1

theorem established_ground_density_minimizes_on_declared_domain
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    context.MinimizesOverAdmissibleDensitiesAt model :=
  established.2.2.2.2.2.2

/-- An established route realizes every proposition in the shared language. -/
theorem established_variational_principle_realizes_every_shared_claim
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route :=
    context.established_variational_principle_exposes_complete_route established
  intro claim
  cases claim with
  | selectedGroundDensitySemantics => exact established.1
  | selectedGroundDensitySetup => exact route.2.1
  | variationalCalculation => exact route.2.2
  | variationalRouteApplicable => exact route
  | attainsPhysicalGroundEnergy => exact established.2.2.2.2.2.1
  | minimumOnAdmissibleDomain => exact established.2.2.2.2.2.2
  | groundDensityVariational =>
      exact
        ⟨route.2.1, established.2.2.2.2.2.1,
          established.2.2.2.2.2.2⟩
  | establishedGroundDensityVariational => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density)
    (theory : Theory)
    (world : World)
    (model : GroundDensityModel Potential GroundState Density)
    (selectedSetup : context.SelectedGroundDensitySetupAt model)
    (theoryUses :
      interpretation.theoryUsesGroundDensityModel theory model)
    (represents :
      interpretation.groundDensityModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedGroundDensitySetupAt model :=
  grounding.1.1.2.1

theorem grounded_variational_principle_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounded :
      context.TheoryModelGroundedGroundDensityVariationalAt
        interpretation theory world model) :
    context.GroundDensityVariationalRouteApplicableAt model :=
  context.established_variational_principle_exposes_complete_route grounded.1

theorem grounded_variational_principle_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounded :
      context.TheoryModelGroundedGroundDensityVariationalAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_variational_principle_transfers_every_shared_claim
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounded :
      context.TheoryModelGroundedGroundDensityVariationalAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (groundDensityTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (groundDensityWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_variational_principle_realizes_every_shared_claim
      grounded.1 claim
  exact
    grounded_model_conclusion_is_theory_and_world_sound
      (context.toTheoryModelContext interpretation)
      model (groundDensityTheoryAt theory model)
      (groundDensityWorldAt world model)
      claim () ⟨modelClaim, grounded.2.1, grounded.2.2⟩

theorem grounded_functional_energy_is_physical_in_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounded :
      context.TheoryModelGroundedGroundDensityVariationalAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (groundDensityTheoryAt theory model)
        .attainsPhysicalGroundEnergy () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (groundDensityWorldAt world model)
        .attainsPhysicalGroundEnergy () :=
  context.grounded_variational_principle_transfers_every_shared_claim
    grounded .attainsPhysicalGroundEnergy

theorem grounded_functional_minimum_is_physical_in_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GroundDensityInterpretation
        Theory World Potential GroundState Density}
    {theory : Theory}
    {world : World}
    {model : GroundDensityModel Potential GroundState Density}
    (grounded :
      context.TheoryModelGroundedGroundDensityVariationalAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (groundDensityTheoryAt theory model)
        .minimumOnAdmissibleDomain () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (groundDensityWorldAt world model)
        .minimumOnAdmissibleDomain () :=
  context.grounded_variational_principle_transfers_every_shared_claim
    grounded .minimumOnAdmissibleDomain

theorem admissible_candidate_is_bounded_by_established_ground_density
    {model : GroundDensityModel Potential GroundState Density}
    (established :
      context.EstablishedGroundDensityVariationalAt model)
    {candidateDensity : Density}
    (candidateAdmissible :
      model.admissibleDensityAt
        candidateDensity model.particleNumber) :
    model.TotalEnergy model.potential model.density ≤
      model.TotalEnergy model.potential candidateDensity :=
  context.established_ground_density_minimizes_on_declared_domain
    established candidateDensity candidateAdmissible

namespace Countermodels

inductive TestDensity where
  | selected
  | competitor
deriving DecidableEq

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def setupWithoutVariationalCalculation :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun _ _ => True
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 1
    | .competitor => 0
  physicalGroundEnergy := fun _ => 1

def setupWithoutVariationalCalculationModel :
    GroundDensityModel Unit Unit TestDensity :=
  setupWithoutVariationalCalculation.selectedModel

theorem ground_state_setup_does_not_supply_variational_calculation :
    setupWithoutVariationalCalculation.GroundDensitySetupAt
        setupWithoutVariationalCalculationModel ∧
      ¬setupWithoutVariationalCalculation.VariationalCalculationAt
        setupWithoutVariationalCalculationModel ∧
      ¬(setupWithoutVariationalCalculation
        |>.GroundDensityVariationalRouteApplicableAt
          setupWithoutVariationalCalculationModel) ∧
      ¬(setupWithoutVariationalCalculation
        |>.EstablishedGroundDensityVariationalAt
          setupWithoutVariationalCalculationModel) := by
  have setup :
      setupWithoutVariationalCalculation.GroundDensitySetupAt
        setupWithoutVariationalCalculationModel := by
    simp [
      GroundDensitySetupAt, GroundDensityModel.SelectedGroundDensitySetup,
      setupWithoutVariationalCalculationModel,
      setupWithoutVariationalCalculation, selectedModel, modelAt]
  have noCalculation :
      ¬setupWithoutVariationalCalculation.VariationalCalculationAt
        setupWithoutVariationalCalculationModel := by
    intro calculation
    have output :=
      calculation setup
    have bound := output.2 .competitor trivial
    norm_num [
      VariationalCalculationAt,
      GroundDensityModel.VariationalCalculation,
      GroundDensityModel.MinimizesOverAdmissibleDensities,
      GroundDensityModel.TotalEnergy,
      setupWithoutVariationalCalculationModel,
      setupWithoutVariationalCalculation, selectedModel, modelAt] at bound
    exact (by norm_num : ¬((1 : Real) ≤ 0)) bound
  refine ⟨setup, noCalculation, ?_, ?_⟩
  · intro route
    exact noCalculation route.2.2
  · intro established
    exact
      noCalculation
        (setupWithoutVariationalCalculation
          |>.established_variational_principle_exposes_variational_calculation
            established)

def declaredGroundDensityClaimsInterpretation :
    GroundDensityInterpretation
      TestTheory TestWorld Unit Unit TestDensity where
  theoryUsesGroundDensityModel := fun _ _ => True
  groundDensityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutVariationalRoute :
    setupWithoutVariationalCalculation.TheoryModelGroundingAt
      declaredGroundDensityClaimsInterpretation
      TestTheory.selected TestWorld.selected
      setupWithoutVariationalCalculationModel := by
  apply
    setupWithoutVariationalCalculation
      |>.theory_model_inputs_establish_grounding
  · exact
      ⟨rfl,
        ground_state_setup_does_not_supply_variational_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_variational_route :
    setupWithoutVariationalCalculation.TheoryModelGroundingAt
        declaredGroundDensityClaimsInterpretation
        TestTheory.selected TestWorld.selected
        setupWithoutVariationalCalculationModel ∧
      ¬(setupWithoutVariationalCalculation
        |>.GroundDensityVariationalRouteApplicableAt
          setupWithoutVariationalCalculationModel) :=
  ⟨declaredClaimsGroundingWithoutVariationalRoute,
    ground_state_setup_does_not_supply_variational_calculation.2.2.1⟩

theorem theory_and_world_variational_claims_do_not_reconstruct_route :
    let semantics :=
      setupWithoutVariationalCalculation.toTheoryModelContext
        declaredGroundDensityClaimsInterpretation
    semantics.theoryEntails
        (groundDensityTheoryAt
          TestTheory.selected setupWithoutVariationalCalculationModel)
        .establishedGroundDensityVariational () ∧
      semantics.trueIn
          (groundDensityWorldAt
            TestWorld.selected setupWithoutVariationalCalculationModel)
          .establishedGroundDensityVariational () ∧
        ¬(setupWithoutVariationalCalculation
          |>.GroundDensityVariationalRouteApplicableAt
            setupWithoutVariationalCalculationModel) := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      ground_state_setup_does_not_supply_variational_calculation.2.2.1⟩

def vacuousCalculationWithoutGroundStateSetup :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => False
  admissibleDensityAt := fun _ _ => True
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 1
    | .competitor => 0
  physicalGroundEnergy := fun _ => 1

def vacuousCalculationWithoutGroundStateSetupModel :
    GroundDensityModel Unit Unit TestDensity :=
  vacuousCalculationWithoutGroundStateSetup.selectedModel

theorem implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculationWithoutGroundStateSetup.VariationalCalculationAt
        vacuousCalculationWithoutGroundStateSetupModel ∧
      ¬vacuousCalculationWithoutGroundStateSetup.GroundDensitySetupAt
        vacuousCalculationWithoutGroundStateSetupModel ∧
      ¬(vacuousCalculationWithoutGroundStateSetup
        |>.GroundDensityVariationalRouteApplicableAt
          vacuousCalculationWithoutGroundStateSetupModel) ∧
      ¬(vacuousCalculationWithoutGroundStateSetup
        |>.EstablishedGroundDensityVariationalAt
          vacuousCalculationWithoutGroundStateSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro route
    exact route.2.1.1
  · intro established
    exact established.2.1

theorem absent_ground_density_setup_cannot_supply_theory_model_grounding :
    ¬vacuousCalculationWithoutGroundStateSetup.TheoryModelGroundingAt
      declaredGroundDensityClaimsInterpretation
      TestTheory.selected TestWorld.selected
      vacuousCalculationWithoutGroundStateSetupModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationWithoutGroundStateSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

theorem
    implication_valued_calculation_without_setup_does_not_exhibit_nonvacuous_ground_density_variational :
    vacuousCalculationWithoutGroundStateSetup.VariationalCalculationAt
        vacuousCalculationWithoutGroundStateSetupModel ∧
      ¬(vacuousCalculationWithoutGroundStateSetupModel
        |>.NonvacuousGroundDensityVariationalAt) := by
  constructor
  · exact implication_valued_calculation_without_setup_is_not_applicable.1
  · simp [GroundDensityModel.NonvacuousGroundDensityVariationalAt,
      vacuousCalculationWithoutGroundStateSetupModel,
      vacuousCalculationWithoutGroundStateSetup, selectedModel, modelAt]

theorem admissible_representation_without_ground_state_is_not_physically_sound :
    let model := vacuousCalculationWithoutGroundStateSetupModel
    let representation := model.toGroundStateRepresentationContext
    representation.mathematicallyAdmissibleAt
        model.density model.particleNumber ∧
      representation.representsAt
          model.density model.state model.potential model.particleNumber ∧
        ¬representation.physicallyPossibleAt
            model.state model.potential model.particleNumber ∧
          ¬model.DirectPhysicallySoundGroundDensityRepresentationAt := by
  simp [vacuousCalculationWithoutGroundStateSetupModel,
    vacuousCalculationWithoutGroundStateSetup, selectedModel, modelAt,
    GroundDensityModel.toGroundStateRepresentationContext,
    GroundDensityModel.DirectPhysicallySoundGroundDensityRepresentationAt,
    MathematicalRepresentationContext.PhysicallySoundRepresentationAt]

def groundStateWithInadmissibleDensity :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun _ _ => False
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy := fun _ => 0
  physicalGroundEnergy := fun _ => 0

def groundStateWithInadmissibleDensityModel :
    GroundDensityModel Unit Unit TestDensity :=
  groundStateWithInadmissibleDensity.selectedModel

theorem physical_ground_state_with_inadmissible_density_is_not_physically_sound :
    let model := groundStateWithInadmissibleDensityModel
    let representation := model.toGroundStateRepresentationContext
    representation.representsAt
        model.density model.state model.potential model.particleNumber ∧
      representation.physicallyPossibleAt
          model.state model.potential model.particleNumber ∧
        ¬representation.mathematicallyAdmissibleAt
            model.density model.particleNumber ∧
          ¬model.DirectPhysicallySoundGroundDensityRepresentationAt := by
  simp [groundStateWithInadmissibleDensityModel,
    groundStateWithInadmissibleDensity, selectedModel, modelAt,
    GroundDensityModel.toGroundStateRepresentationContext,
    GroundDensityModel.DirectPhysicallySoundGroundDensityRepresentationAt,
    MathematicalRepresentationContext.PhysicallySoundRepresentationAt]

def completedVariationalContext :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun density _ => density = .selected
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 0
    | .competitor => 1
  physicalGroundEnergy := fun _ => 0

def completedVariationalModel :
    GroundDensityModel Unit Unit TestDensity :=
  completedVariationalContext.selectedModel

/-- A complete selected variational route constructed from raw setup and calculation. -/
def completedVariationalRoute :
    completedVariationalContext.GroundDensityVariationalRouteApplicableAt
      completedVariationalModel := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [
      GroundDensityModel.SelectedGroundDensitySetup,
      completedVariationalModel, completedVariationalContext, selectedModel,
      modelAt]
  · intro _setup
    constructor
    · norm_num [
        GroundDensityModel.AttainsPhysicalGroundEnergy,
        GroundDensityModel.TotalEnergy,
        completedVariationalModel, completedVariationalContext, selectedModel,
        modelAt]
    · intro density admissible
      cases admissible
      exact le_rfl

/-- The same complete route supplies the ordinary structural explanation. -/
def completedVariationalOrdinaryExplanation :
    completedVariationalContext
      |>.DirectStructuralGroundDensityVariationalExplanationAt
        completedVariationalModel :=
  completedVariationalContext
    |>.applicable_route_realizes_structural_ground_density_variational_explanation
      completedVariationalRoute

/--
A complete route, established output, ordinary explanation, and the direct
energy-minimum phenomenon do not manufacture a paper-local source route.
-/
theorem
    complete_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_ground_density_explanation :
    completedVariationalContext.EstablishedGroundDensityVariationalAt
        completedVariationalModel ∧
      completedVariationalContext.GroundDensityVariationalRouteApplicableAt
          completedVariationalModel ∧
        (completedVariationalContext
            |>.DirectStructuralGroundDensityVariationalExplanationAt
              completedVariationalModel) ∧
          ((completedVariationalContext.toSourceStructuralExplanationContext
              completedVariationalModel () (fun _ : Unit => False))
            |>.phenomenonObtains completedVariationalModel
              completedVariationalModel.selectedGroundDensityEnergyMinimumPhenomenon
              completedVariationalModel.particleNumber) ∧
            ¬(completedVariationalContext
              |>.SourceStructuralGroundDensityVariationalExplanationAt
                completedVariationalModel () (fun _ : Unit => False)) := by
  have established :=
    completedVariationalContext
      |>.applicable_route_establishes_ground_density_variational_principle
        completedVariationalRoute
  have phenomenon :
      (completedVariationalContext.toSourceStructuralExplanationContext
          completedVariationalModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedVariationalModel
          completedVariationalModel.selectedGroundDensityEnergyMinimumPhenomenon
            completedVariationalModel.particleNumber := by
    exact
      structural_explanation_entails_explained_phenomenon
        (completedVariationalContext.toStructuralExplanationContext
          completedVariationalModel)
        completedVariationalModel
          completedVariationalModel.selectedGroundDensityEnergyMinimumPhenomenon
            completedVariationalModel.particleNumber
              completedVariationalOrdinaryExplanation
  refine
    ⟨established, completedVariationalRoute,
      completedVariationalOrdinaryExplanation, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

def rejectedGroundDensityInterpretation :
    GroundDensityInterpretation
      TestTheory TestWorld Unit Unit TestDensity where
  theoryUsesGroundDensityModel := fun _ _ => True
  groundDensityModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .attainsPhysicalGroundEnergy => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_variational_result_does_not_supply_theory_model_grounding :
    completedVariationalContext.EstablishedGroundDensityVariationalAt
        completedVariationalModel ∧
      ¬completedVariationalContext.TheoryModelGroundingAt
        rejectedGroundDensityInterpretation
        TestTheory.selected TestWorld.selected completedVariationalModel := by
  constructor
  · exact
      completedVariationalContext
        |>.applicable_route_establishes_ground_density_variational_principle
          completedVariationalRoute
  · intro grounding
    have modelConclusion :
        (completedVariationalContext.toTheoryModelContext
          rejectedGroundDensityInterpretation).modelEntails
            completedVariationalModel .attainsPhysicalGroundEnergy () := by
      norm_num [
        toTheoryModelContext, ClaimHoldsAt, AttainsGroundEnergyAt,
        GroundDensityModel.AttainsPhysicalGroundEnergy,
        GroundDensityModel.TotalEnergy, completedVariationalModel,
        completedVariationalContext, selectedModel, modelAt]
    exact
      (grounding.1.2
        .attainsPhysicalGroundEnergy modelConclusion).2

def attainingButNotMinimizing :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun _ _ => True
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 1
    | .competitor => 0
  physicalGroundEnergy := fun _ => 1

def attainingButNotMinimizingModel :
    GroundDensityModel Unit Unit TestDensity :=
  attainingButNotMinimizing.selectedModel

theorem energy_attainment_does_not_imply_minimization :
    attainingButNotMinimizing.AttainsGroundEnergyAt
        attainingButNotMinimizingModel ∧
      ¬attainingButNotMinimizing.MinimizesOverAdmissibleDensitiesAt
        attainingButNotMinimizingModel := by
  constructor
  · norm_num [
      AttainsGroundEnergyAt,
      GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.TotalEnergy,
      attainingButNotMinimizingModel, attainingButNotMinimizing,
      selectedModel, modelAt]
  · intro minimizes
    have bound := minimizes .competitor trivial
    norm_num [
      MinimizesOverAdmissibleDensitiesAt,
      GroundDensityModel.MinimizesOverAdmissibleDensities,
      GroundDensityModel.TotalEnergy,
      attainingButNotMinimizingModel, attainingButNotMinimizing,
      selectedModel, modelAt]
      at bound
    exact (by norm_num : ¬((1 : Real) ≤ 0)) bound

/--
Exact equality with the declared physical ground energy does not structurally
explain the fixed-particle-number minimum when an admissible lower-energy
density remains. The complete variational route, not its first output alone,
is required by the explanatory constraint.
-/
theorem
    energy_attainment_without_minimization_is_not_structural_ground_density_explanation :
    attainingButNotMinimizing.AttainsGroundEnergyAt
        attainingButNotMinimizingModel ∧
      ¬(attainingButNotMinimizing
        |>.DirectStructuralGroundDensityVariationalExplanationAt
          attainingButNotMinimizingModel) := by
  constructor
  · exact energy_attainment_does_not_imply_minimization.1
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    exact
      energy_attainment_does_not_imply_minimization.2
        ((route.2.2 route.2.1).2)

def minimizingButWrongPhysicalEnergy :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber := fun _ => 1
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun density _ => density = .selected
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 0
    | .competitor => 1
  physicalGroundEnergy := fun _ => 2

def minimizingButWrongPhysicalEnergyModel :
    GroundDensityModel Unit Unit TestDensity :=
  minimizingButWrongPhysicalEnergy.selectedModel

theorem minimization_does_not_identify_physical_ground_energy :
    minimizingButWrongPhysicalEnergy.MinimizesOverAdmissibleDensitiesAt
        minimizingButWrongPhysicalEnergyModel ∧
      ¬minimizingButWrongPhysicalEnergy.AttainsGroundEnergyAt
        minimizingButWrongPhysicalEnergyModel := by
  constructor
  · intro density admissible
    cases admissible
    exact le_rfl
  · norm_num [
      AttainsGroundEnergyAt,
      GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.TotalEnergy,
      minimizingButWrongPhysicalEnergyModel,
      minimizingButWrongPhysicalEnergy, selectedModel, modelAt]

def scopedDensityDomain :
    DensityFunctionalContext Unit Unit TestDensity where
  selectedState := ()
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := fun _ => .selected
  particleNumber
    | .selected => 1
    | .competitor => 2
  groundStateAt := fun _ _ _ => True
  admissibleDensityAt := fun density particleNumber =>
    density = .selected ∧ particleNumber = 1
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy
    | .selected => 1
    | .competitor => 0
  physicalGroundEnergy := fun _ => 1

def scopedDensityDomainModel :
    GroundDensityModel Unit Unit TestDensity :=
  scopedDensityDomain.selectedModel

theorem lower_energy_outside_declared_domain_does_not_refute_scoped_minimum :
    scopedDensityDomain.MinimizesOverAdmissibleDensitiesAt
        scopedDensityDomainModel ∧
      scopedDensityDomainModel.TotalEnergy () .competitor <
        scopedDensityDomainModel.TotalEnergy () .selected ∧
      ¬scopedDensityDomainModel.admissibleDensityAt .competitor 1 := by
  constructor
  · intro density admissible
    rcases admissible with ⟨rfl, _⟩
    exact le_rfl
  · exact
      ⟨by norm_num [
          GroundDensityModel.TotalEnergy,
          scopedDensityDomainModel, scopedDensityDomain, selectedModel,
          modelAt],
        by simp [
          scopedDensityDomainModel, scopedDensityDomain, selectedModel,
          modelAt]⟩

/--
Completeness of the exact functional on its physical density domain does not
promote a mathematically expressible lower-energy competitor to a physically
admissible density.
-/
theorem scoped_descriptive_completeness_does_not_admit_an_excluded_density :
    (scopedDensityDomainModel.toAdmissibleDensityCompletenessContext
      |>.CompleteAt scopedDensityDomainModel 1) ∧
      ¬(scopedDensityDomainModel.toAdmissibleDensityCompletenessContext
        |>.physicallyAdmissible .competitor 1) := by
  have setup : scopedDensityDomainModel.SelectedGroundDensitySetup := by
    simp [GroundDensityModel.SelectedGroundDensitySetup,
      scopedDensityDomainModel, scopedDensityDomain, selectedModel, modelAt]
  exact
    ⟨scopedDensityDomainModel
        |>.selected_ground_density_setup_establishes_scoped_descriptive_completeness
          setup,
      lower_energy_outside_declared_domain_does_not_refute_scoped_minimum.2.2⟩

/-- A context used to audit every component retained by exact model equality. -/
def selectedSemanticsContext :
    DensityFunctionalContext Bool Bool Bool where
  selectedState := false
  selectedPotential := false
  selectedParticleNumber := 0
  densityOf := fun state => state
  particleNumber := fun density => if density then 1 else 0
  groundStateAt := fun state potential particleNumber =>
    state = false ∧ potential = false ∧ particleNumber = 0
  admissibleDensityAt := fun density particleNumber =>
    density = false ∧ particleNumber = 0
  externalPotentialEnergy := fun potential density =>
    if potential = false ∧ density = false then 0 else 1
  universalInternalEnergy := fun density =>
    if density = false then 0 else 1
  physicalGroundEnergy := fun potential =>
    if potential = false then 0 else 1

def selectedSemanticsModel :
    GroundDensityModel Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedStateModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with state := true }

def changedPotentialModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with potential := true }

def changedDensityModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with density := true }

def changedParticleNumberModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with particleNumber := 1 }

def changedDensityOfModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with densityOf := fun _ => true }

def changedParticleNumberOfModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with particleNumberOf := fun _ => 1 }

def changedGroundStateRelationModel : GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with groundStateAt := fun _ _ _ => False }

def changedAdmissibleDensityRelationModel :
    GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with admissibleDensityAt := fun _ _ => False }

def changedExternalPotentialEnergyModel :
    GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with externalPotentialEnergy := fun _ _ => 1 }

def changedUniversalInternalEnergyModel :
    GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with universalInternalEnergy := fun _ => 1 }

def changedPhysicalGroundEnergyModel :
    GroundDensityModel Bool Bool Bool :=
  { selectedSemanticsModel with physicalGroundEnergy := fun _ => 1 }

theorem selected_ground_density_indices_are_distinct :
    selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedStateModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedPotentialModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedDensityModel) ∧
      ¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedParticleNumberModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.state) selected
    simp [
      changedStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.potential) selected
    simp [
      changedPotentialModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.density) selected
    simp [
      changedDensityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.particleNumber) selected
    simp [
      changedParticleNumberModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_ground_density_maps_and_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedDensityOfModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedParticleNumberOfModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedGroundStateRelationModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedAdmissibleDensityRelationModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedExternalPotentialEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedUniversalInternalEnergyModel) ∧
      ¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedPhysicalGroundEnergyModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.densityOf false) selected
    simp [
      changedDensityOfModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.particleNumberOf false) selected
    simp [
      changedParticleNumberOfModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.groundStateAt false false 0)
        selected
    simp [
      changedGroundStateRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.admissibleDensityAt false 0)
        selected
    simp [
      changedAdmissibleDensityRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.externalPotentialEnergy false false)
        selected
    norm_num [
      changedExternalPotentialEnergyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.universalInternalEnergy false)
        selected
    norm_num [
      changedUniversalInternalEnergyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.physicalGroundEnergy false)
        selected
    norm_num [
      changedPhysicalGroundEnergyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_ground_density_indices_maps_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedStateModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedPotentialModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedDensityModel) ∧
      ¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedParticleNumberModel) ∧
    ((¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedDensityOfModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedParticleNumberOfModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedGroundStateRelationModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedAdmissibleDensityRelationModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedExternalPotentialEnergyModel) ∧
      (¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedUniversalInternalEnergyModel) ∧
      ¬selectedSemanticsContext.SelectedGroundDensitySemanticsAt
        changedPhysicalGroundEnergyModel) :=
  ⟨selected_ground_density_indices_are_distinct,
    selected_ground_density_maps_and_relations_are_not_semantically_inert⟩

inductive SelectedGroundDensityIndex where
  | state
  | potential
  | density
  | particleNumber
deriving DecidableEq, Repr

def mutateSelectedGroundDensityIndex :
    SelectedGroundDensityIndex → GroundDensityModel Bool Bool Bool
  | .state => changedStateModel
  | .potential => changedPotentialModel
  | .density => changedDensityModel
  | .particleNumber => changedParticleNumberModel

inductive GroundDensityRetainedFamily where
  | densityMap
  | particleNumberMap
  | groundStateRelation
  | admissibleDensityRelation
  | externalPotentialEnergy
  | universalInternalEnergy
  | physicalGroundEnergy
deriving DecidableEq, Repr

def mutateGroundDensityRetainedFamily :
    GroundDensityRetainedFamily → GroundDensityModel Bool Bool Bool
  | .densityMap => changedDensityOfModel
  | .particleNumberMap => changedParticleNumberOfModel
  | .groundStateRelation => changedGroundStateRelationModel
  | .admissibleDensityRelation => changedAdmissibleDensityRelationModel
  | .externalPotentialEnergy => changedExternalPotentialEnergyModel
  | .universalInternalEnergy => changedUniversalInternalEnergyModel
  | .physicalGroundEnergy => changedPhysicalGroundEnergyModel

theorem selected_semantics_model_has_nonvacuous_ground_density_variational :
    selectedSemanticsModel.NonvacuousGroundDensityVariationalAt := by
  simp [GroundDensityModel.NonvacuousGroundDensityVariationalAt,
    GroundDensityModel.AttainsPhysicalGroundEnergy,
    GroundDensityModel.MinimizesOverAdmissibleDensities,
    GroundDensityModel.TotalEnergy, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_four_selected_ground_density_indices_directly_change_nonvacuous_variational_route :
    ∀ index : SelectedGroundDensityIndex,
      selectedSemanticsModel.NonvacuousGroundDensityVariationalAt ∧
        ¬((mutateSelectedGroundDensityIndex index)
          |>.NonvacuousGroundDensityVariationalAt) := by
  intro index
  cases index <;>
    simp [GroundDensityModel.NonvacuousGroundDensityVariationalAt,
      GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.MinimizesOverAdmissibleDensities,
      GroundDensityModel.TotalEnergy, mutateSelectedGroundDensityIndex,
      selectedSemanticsModel, changedStateModel, changedPotentialModel,
      changedDensityModel, changedParticleNumberModel,
      selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_seven_ground_density_retained_families_directly_change_nonvacuous_variational_route :
    ∀ family : GroundDensityRetainedFamily,
      selectedSemanticsModel.NonvacuousGroundDensityVariationalAt ∧
        ¬((mutateGroundDensityRetainedFamily family)
          |>.NonvacuousGroundDensityVariationalAt) := by
  intro family
  cases family <;>
    simp [GroundDensityModel.NonvacuousGroundDensityVariationalAt,
      GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.MinimizesOverAdmissibleDensities,
      GroundDensityModel.TotalEnergy, mutateGroundDensityRetainedFamily,
      selectedSemanticsModel, changedDensityOfModel,
      changedParticleNumberOfModel, changedGroundStateRelationModel,
      changedAdmissibleDensityRelationModel,
      changedExternalPotentialEnergyModel,
      changedUniversalInternalEnergyModel, changedPhysicalGroundEnergyModel,
      selectedSemanticsContext, selectedModel, modelAt]

inductive PhysicalGroundPotential where
  | coulomb
  | harmonic
deriving DecidableEq, Repr

inductive PhysicalGroundState where
  | interactingGround
  | auxiliaryGround
deriving DecidableEq, Repr

inductive PhysicalGroundDensity where
  | physicalDensity
  | trialDensity
  | auxiliaryDensity
  | wrongSectorDensity
deriving DecidableEq, Repr

def physicalGroundDensityContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity where
  selectedState := .interactingGround
  selectedPotential := .coulomb
  selectedParticleNumber := 2
  densityOf
    | .interactingGround => .physicalDensity
    | .auxiliaryGround => .auxiliaryDensity
  particleNumber
    | .physicalDensity => 2
    | .trialDensity => 2
    | .auxiliaryDensity => 2
    | .wrongSectorDensity => 1
  groundStateAt
    | .interactingGround, .coulomb, 2 => True
    | .auxiliaryGround, .harmonic, 2 => True
    | _, _, _ => False
  admissibleDensityAt
    | .physicalDensity, 2 => True
    | .trialDensity, 2 => True
    | .auxiliaryDensity, 2 => True
    | .wrongSectorDensity, 1 => True
    | _, _ => False
  externalPotentialEnergy
    | .coulomb, .physicalDensity => 1
    | .coulomb, .trialDensity => 3
    | .coulomb, .auxiliaryDensity => 2
    | .harmonic, .physicalDensity => 2
    | .harmonic, .trialDensity => 3
    | .harmonic, .auxiliaryDensity => 1
    | _, .wrongSectorDensity => 0
  universalInternalEnergy := fun _ => 0
  physicalGroundEnergy
    | .coulomb => 1
    | .harmonic => 1

def physicalGroundDensityModel := physicalGroundDensityContext.selectedModel

def wrongParticleNumberDensityContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity :=
  { physicalGroundDensityContext with
      densityOf
        | .interactingGround => .wrongSectorDensity
        | .auxiliaryGround => .auxiliaryDensity }

def wrongParticleNumberDensityModel :=
  wrongParticleNumberDensityContext.selectedModel

def minimizingDensityWithoutPhysicalEnergyContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity :=
  { physicalGroundDensityContext with
      physicalGroundEnergy
        | .coulomb => 7
        | .harmonic => 1 }

def minimizingDensityWithoutPhysicalEnergyModel :=
  minimizingDensityWithoutPhysicalEnergyContext.selectedModel

def harmonicGroundDensityControlContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity :=
  { physicalGroundDensityContext with
      selectedState := .auxiliaryGround
      selectedPotential := .harmonic }

def harmonicGroundDensityControlModel :=
  harmonicGroundDensityControlContext.selectedModel

theorem
    density_functional_distinguishes_potentials_states_densities_particle_sectors_and_controls :
    physicalGroundDensityModel.potential ≠
        harmonicGroundDensityControlModel.potential ∧
      physicalGroundDensityModel.state ≠
          harmonicGroundDensityControlModel.state ∧
        physicalGroundDensityModel.density ≠ .trialDensity ∧
          wrongParticleNumberDensityModel.particleNumberOf
              wrongParticleNumberDensityModel.density = 1 ∧
            wrongParticleNumberDensityModel.particleNumber = 2 ∧
              ¬wrongParticleNumberDensityModel.SelectedGroundDensitySetup ∧
                minimizingDensityWithoutPhysicalEnergyModel.MinimizesOverAdmissibleDensities ∧
                  ¬minimizingDensityWithoutPhysicalEnergyModel.AttainsPhysicalGroundEnergy ∧
                    physicalGroundDensityContext.EstablishedGroundDensityVariationalAt
                        physicalGroundDensityModel ∧
                      harmonicGroundDensityControlContext.EstablishedGroundDensityVariationalAt
                          harmonicGroundDensityControlModel := by
  have selectedMinimum :
      physicalGroundDensityModel.MinimizesOverAdmissibleDensities := by
    intro candidate admissible
    cases candidate <;>
      norm_num [physicalGroundDensityModel, physicalGroundDensityContext,
        GroundDensityModel.TotalEnergy, selectedModel, modelAt] at *
  have miscalibratedMinimum :
      minimizingDensityWithoutPhysicalEnergyModel.MinimizesOverAdmissibleDensities := by
    intro candidate admissible
    cases candidate <;>
      norm_num [minimizingDensityWithoutPhysicalEnergyModel,
        minimizingDensityWithoutPhysicalEnergyContext,
        physicalGroundDensityContext, GroundDensityModel.TotalEnergy,
        selectedModel, modelAt] at *
  have controlMinimum :
      harmonicGroundDensityControlModel.MinimizesOverAdmissibleDensities := by
    intro candidate admissible
    cases candidate <;>
      norm_num [harmonicGroundDensityControlModel,
        harmonicGroundDensityControlContext, physicalGroundDensityContext,
        GroundDensityModel.TotalEnergy, selectedModel, modelAt] at *
  refine ⟨by decide, by decide, by decide, rfl, rfl, ?_,
    miscalibratedMinimum, ?_, ?_, ?_⟩
  · intro setup
    have incompatibleParticleNumber := setup.2.2.1
    norm_num [wrongParticleNumberDensityModel,
      wrongParticleNumberDensityContext, physicalGroundDensityContext,
      selectedModel, modelAt] at incompatibleParticleNumber
  · change ¬((1 : Real) + 0 = 7)
    norm_num
  · refine ⟨rfl, ?_⟩
    refine ⟨trivial, rfl, rfl, trivial, ?_, selectedMinimum⟩
    change (1 : Real) + 0 = 1
    simp
  · refine ⟨rfl, ?_⟩
    refine ⟨trivial, rfl, rfl, trivial, ?_, controlMinimum⟩
    change (1 : Real) + 0 = 1
    simp

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalDensitySource where
  | hohenbergKohn1964InteractingVariational
  | kohnSham1965AuxiliaryOrbital
deriving DecidableEq, Repr

inductive PhysicalDensityMechanism where
  | nondegeneratePotentialReductio
  | auxiliaryNoninteractingSelfConsistency
  | controlledLocalExchangeCorrelationApproximation
deriving DecidableEq, Repr

inductive PhysicalDensityScopeClaim where
  | fixedSectorInteractingVariationalMinimum
  | auxiliaryOrbitalDensityReproduction
  | controlledLocalDensityApproximation
  | unrestrictedPositiveDensityRepresentability
  | degenerateGroundStateArgument
  | potentialIdentifiedWithoutAdditiveConstant
  | exactExchangeCorrelationFunctionalKnown
  | localDensityApproximationUniversallyExact
  | gradientExpansionRecoversFriedelOscillations
  | auxiliaryEigenvaluesAreExactInteractingExcitations
  | auxiliaryDeterminantEqualsInteractingGroundState
  | finiteBoundaryErrorsAbsent
deriving DecidableEq, Repr

def physicalKohnShamMatchingDensityContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity :=
  { physicalGroundDensityContext with
    densityOf
      | .interactingGround => .physicalDensity
      | .auxiliaryGround => .physicalDensity
    externalPotentialEnergy
      | .harmonic, .physicalDensity => 1
      | potential, density =>
          physicalGroundDensityContext.externalPotentialEnergy
            potential density }

def physicalKohnShamInteractingDensityModel :=
  physicalKohnShamMatchingDensityContext.selectedModel

def physicalKohnShamAuxiliaryDensityContext :
    DensityFunctionalContext
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity :=
  { physicalKohnShamMatchingDensityContext with
    selectedState := .auxiliaryGround
    selectedPotential := .harmonic }

def physicalKohnShamAuxiliaryDensityModel :=
  physicalKohnShamAuxiliaryDensityContext.selectedModel

structure PhysicalSourceDensityFunctionalReadout where
  source : PhysicalDensitySource
  mechanism : PhysicalDensityMechanism
  interactingModel :
    GroundDensityModel
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity
  auxiliaryModel :
    GroundDensityModel
      PhysicalGroundPotential PhysicalGroundState PhysicalGroundDensity
  selectedPotential : PhysicalGroundPotential
  constantShiftRepresentative : PhysicalGroundPotential
  inequivalentComparisonPotential : PhysicalGroundPotential
  selectedGroundState : PhysicalGroundState
  auxiliaryGroundState : PhysicalGroundState
  selectedDensity : PhysicalGroundDensity
  auxiliaryDensity : PhysicalGroundDensity
  fixedParticleNumber : Nat
  trialParticleNumber : Nat
  occupiedOrbitalCount : Nat
  potentialAdditiveShift : Real
  externalPotentialEnergyValue : Real
  universalInternalEnergyValue : Real
  noninteractingKineticEnergyValue : Real
  hartreeEnergyValue : Real
  exchangeCorrelationEnergyValue : Real
  physicalGroundEnergyValue : Real
  trialDensityEnergyValue : Real
  shiftedGroundEnergyValue : Real
  exchangeCorrelationDerivativeValue : Real
  slaterExchangePotentialValue : Real
  correctLocalExchangePotentialValue : Real
  nondegenerateInteractingGroundState : Bool
  fixedParticleNumberVariation : Bool
  trialDensityPotentialRepresentable : Bool
  everyPositiveNormalizedDensityRepresentable : Bool
  additivePotentialConstantQuotiented : Bool
  inequivalentPotentialsShareDensity : Bool
  strictCrossVariationalInequalitiesRetained : Bool
  reductioContradictionCompleted : Bool
  universalInternalIndependentOfExternalPotential : Bool
  exactUniversalInternalFunctionalExplicitlyKnown : Bool
  importedInteractingVariationalMinimum : Bool
  auxiliarySystemNoninteracting : Bool
  auxiliaryOrbitalsOccupancyFixed : Bool
  auxiliaryDensityReproducesInteractingDensity : Bool
  selfConsistentEffectivePotential : Bool
  hartreeContributionIncluded : Bool
  exchangeCorrelationDerivativeIncluded : Bool
  exactExchangeCorrelationFunctionalKnown : Bool
  localDensityApproximationApplied : Bool
  localDensityApproximationUniversallyExact : Bool
  slowDensityVariationControlled : Bool
  highDensityLimitControlled : Bool
  finiteBoundaryEffectsAbsent : Bool
  gradientExpansionCapturesFriedelOscillations : Bool
  orbitalEigenvaluesAreInteractingExcitations : Bool
  auxiliaryDeterminantIsInteractingWavefunction : Bool
  degenerateGroundStatesCovered : Bool
  arbitraryPotentialRepresentabilityProved : Bool

def physicalHohenbergKohn1964DensityReadout :
    PhysicalSourceDensityFunctionalReadout where
  source := .hohenbergKohn1964InteractingVariational
  mechanism := .nondegeneratePotentialReductio
  interactingModel := physicalGroundDensityModel
  auxiliaryModel := harmonicGroundDensityControlModel
  selectedPotential := .coulomb
  constantShiftRepresentative := .coulomb
  inequivalentComparisonPotential := .harmonic
  selectedGroundState := .interactingGround
  auxiliaryGroundState := .auxiliaryGround
  selectedDensity := .physicalDensity
  auxiliaryDensity := .auxiliaryDensity
  fixedParticleNumber := 2
  trialParticleNumber := 2
  occupiedOrbitalCount := 0
  potentialAdditiveShift := 5
  externalPotentialEnergyValue := 1
  universalInternalEnergyValue := 0
  noninteractingKineticEnergyValue := 3
  hartreeEnergyValue := 2
  exchangeCorrelationEnergyValue := -5
  physicalGroundEnergyValue := 1
  trialDensityEnergyValue := 3
  shiftedGroundEnergyValue := 11
  exchangeCorrelationDerivativeValue := -2
  slaterExchangePotentialValue := -3
  correctLocalExchangePotentialValue := -2
  nondegenerateInteractingGroundState := true
  fixedParticleNumberVariation := true
  trialDensityPotentialRepresentable := true
  everyPositiveNormalizedDensityRepresentable := false
  additivePotentialConstantQuotiented := true
  inequivalentPotentialsShareDensity := false
  strictCrossVariationalInequalitiesRetained := true
  reductioContradictionCompleted := true
  universalInternalIndependentOfExternalPotential := true
  exactUniversalInternalFunctionalExplicitlyKnown := false
  importedInteractingVariationalMinimum := false
  auxiliarySystemNoninteracting := false
  auxiliaryOrbitalsOccupancyFixed := false
  auxiliaryDensityReproducesInteractingDensity := false
  selfConsistentEffectivePotential := false
  hartreeContributionIncluded := false
  exchangeCorrelationDerivativeIncluded := false
  exactExchangeCorrelationFunctionalKnown := false
  localDensityApproximationApplied := false
  localDensityApproximationUniversallyExact := false
  slowDensityVariationControlled := false
  highDensityLimitControlled := false
  finiteBoundaryEffectsAbsent := false
  gradientExpansionCapturesFriedelOscillations := false
  orbitalEigenvaluesAreInteractingExcitations := false
  auxiliaryDeterminantIsInteractingWavefunction := false
  degenerateGroundStatesCovered := false
  arbitraryPotentialRepresentabilityProved := false

def physicalKohnSham1965ExactOrbitalReadout :=
  { physicalHohenbergKohn1964DensityReadout with
    source := .kohnSham1965AuxiliaryOrbital
    mechanism := .auxiliaryNoninteractingSelfConsistency
    interactingModel := physicalKohnShamInteractingDensityModel
    auxiliaryModel := physicalKohnShamAuxiliaryDensityModel
    auxiliaryDensity := .physicalDensity
    occupiedOrbitalCount := 2
    strictCrossVariationalInequalitiesRetained := false
    reductioContradictionCompleted := false
    importedInteractingVariationalMinimum := true
    auxiliarySystemNoninteracting := true
    auxiliaryOrbitalsOccupancyFixed := true
    auxiliaryDensityReproducesInteractingDensity := true
    selfConsistentEffectivePotential := true
    hartreeContributionIncluded := true
    exchangeCorrelationDerivativeIncluded := true }

def physicalKohnSham1965LocalApproximationReadout :=
  { physicalKohnSham1965ExactOrbitalReadout with
    mechanism := .controlledLocalExchangeCorrelationApproximation
    localDensityApproximationApplied := true
    slowDensityVariationControlled := true
    highDensityLimitControlled := true }

def PhysicalFixedSectorDensityMinimumAt
    (readout : PhysicalSourceDensityFunctionalReadout) : Prop :=
  readout.interactingModel.NonvacuousGroundDensityVariationalAt ∧
    readout.interactingModel.potential = readout.selectedPotential ∧
      readout.interactingModel.state = readout.selectedGroundState ∧
        readout.interactingModel.density = readout.selectedDensity ∧
          readout.interactingModel.particleNumber =
              readout.fixedParticleNumber ∧
            readout.trialParticleNumber = readout.fixedParticleNumber ∧
              readout.externalPotentialEnergyValue =
                  readout.interactingModel.externalPotentialEnergy
                    readout.selectedPotential readout.selectedDensity ∧
                readout.universalInternalEnergyValue =
                    readout.interactingModel.universalInternalEnergy
                      readout.selectedDensity ∧
                  readout.physicalGroundEnergyValue =
                      readout.interactingModel.physicalGroundEnergy
                        readout.selectedPotential ∧
                    readout.externalPotentialEnergyValue +
                        readout.universalInternalEnergyValue =
                          readout.physicalGroundEnergyValue ∧
                      readout.physicalGroundEnergyValue <
                          readout.trialDensityEnergyValue ∧
                        readout.fixedParticleNumberVariation = true ∧
                          readout.trialDensityPotentialRepresentable = true ∧
                            readout.universalInternalIndependentOfExternalPotential =
                                true ∧
                              readout.exactUniversalInternalFunctionalExplicitlyKnown =
                                  false ∧
                                readout.everyPositiveNormalizedDensityRepresentable =
                                    false ∧
                                  readout.arbitraryPotentialRepresentabilityProved =
                                    false

def PhysicalHKNondegeneratePotentialEquivalenceAt
    (readout : PhysicalSourceDensityFunctionalReadout) : Prop :=
  PhysicalFixedSectorDensityMinimumAt readout ∧
    readout.source = .hohenbergKohn1964InteractingVariational ∧
      readout.mechanism = .nondegeneratePotentialReductio ∧
        readout.nondegenerateInteractingGroundState = true ∧
          readout.additivePotentialConstantQuotiented = true ∧
            readout.selectedPotential =
                readout.constantShiftRepresentative ∧
              readout.selectedPotential ≠
                  readout.inequivalentComparisonPotential ∧
                readout.inequivalentPotentialsShareDensity = false ∧
                  readout.strictCrossVariationalInequalitiesRetained = true ∧
                    readout.reductioContradictionCompleted = true ∧
                      readout.shiftedGroundEnergyValue =
                          readout.physicalGroundEnergyValue +
                            readout.fixedParticleNumber *
                              readout.potentialAdditiveShift ∧
                        readout.degenerateGroundStatesCovered = false

def PhysicalKohnShamAuxiliaryOrbitalAt
    (readout : PhysicalSourceDensityFunctionalReadout) : Prop :=
  PhysicalFixedSectorDensityMinimumAt readout ∧
    readout.auxiliaryModel.NonvacuousGroundDensityVariationalAt ∧
      readout.source = .kohnSham1965AuxiliaryOrbital ∧
        (readout.mechanism = .auxiliaryNoninteractingSelfConsistency ∨
          readout.mechanism =
            .controlledLocalExchangeCorrelationApproximation) ∧
          readout.importedInteractingVariationalMinimum = true ∧
            readout.auxiliarySystemNoninteracting = true ∧
              readout.auxiliaryOrbitalsOccupancyFixed = true ∧
                readout.occupiedOrbitalCount = readout.fixedParticleNumber ∧
                  readout.auxiliaryGroundState ≠
                      readout.selectedGroundState ∧
                    readout.auxiliaryDensity = readout.selectedDensity ∧
                      readout.auxiliaryModel.density =
                          readout.interactingModel.density ∧
                        readout.auxiliaryDensityReproducesInteractingDensity =
                            true ∧
                          readout.selfConsistentEffectivePotential = true ∧
                            readout.hartreeContributionIncluded = true ∧
                              readout.exchangeCorrelationDerivativeIncluded =
                                  true ∧
                                readout.universalInternalEnergyValue =
                                    readout.noninteractingKineticEnergyValue +
                                      readout.hartreeEnergyValue +
                                        readout.exchangeCorrelationEnergyValue ∧
                                  readout.correctLocalExchangePotentialValue =
                                      (2 / 3 : Real) *
                                        readout.slaterExchangePotentialValue ∧
                                    readout.exactExchangeCorrelationFunctionalKnown =
                                        false ∧
                                      readout.orbitalEigenvaluesAreInteractingExcitations =
                                          false ∧
                                        readout.auxiliaryDeterminantIsInteractingWavefunction =
                                          false

def PhysicalKohnShamControlledLocalApproximationAt
    (readout : PhysicalSourceDensityFunctionalReadout) : Prop :=
  PhysicalKohnShamAuxiliaryOrbitalAt readout ∧
    readout.mechanism =
        .controlledLocalExchangeCorrelationApproximation ∧
      readout.localDensityApproximationApplied = true ∧
        readout.localDensityApproximationUniversallyExact = false ∧
          (readout.slowDensityVariationControlled = true ∨
            readout.highDensityLimitControlled = true) ∧
            readout.finiteBoundaryEffectsAbsent = false ∧
              readout.gradientExpansionCapturesFriedelOscillations = false

def physicalHKDegenerateGroundControl :=
  { physicalHohenbergKohn1964DensityReadout with
    nondegenerateInteractingGroundState := false
    degenerateGroundStatesCovered := true }
def physicalHKPotentialConstantErasedControl :=
  { physicalHohenbergKohn1964DensityReadout with
    additivePotentialConstantQuotiented := false }
def physicalHKInequivalentPotentialSharesDensityControl :=
  { physicalHohenbergKohn1964DensityReadout with
    inequivalentPotentialsShareDensity := true }
def physicalHKCrossInequalityErasedControl :=
  { physicalHohenbergKohn1964DensityReadout with
    strictCrossVariationalInequalitiesRetained := false }
def physicalHKReductioErasedControl :=
  { physicalHohenbergKohn1964DensityReadout with
    reductioContradictionCompleted := false }
def physicalHKWrongPotentialShiftEnergyControl :=
  { physicalHohenbergKohn1964DensityReadout with
    shiftedGroundEnergyValue := 6 }
def physicalHKWrongParticleSectorControl :=
  { physicalHohenbergKohn1964DensityReadout with
    trialParticleNumber := 1 }
def physicalHKUnrepresentableTrialControl :=
  { physicalHohenbergKohn1964DensityReadout with
    trialDensityPotentialRepresentable := false }
def physicalHKUniversalRepresentabilityClaimedControl :=
  { physicalHohenbergKohn1964DensityReadout with
    everyPositiveNormalizedDensityRepresentable := true
    arbitraryPotentialRepresentabilityProved := true }
def physicalHKExplicitUniversalFunctionalClaimedControl :=
  { physicalHohenbergKohn1964DensityReadout with
    exactUniversalInternalFunctionalExplicitlyKnown := true }
def physicalKohnShamInteractingMinimumErasedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    importedInteractingVariationalMinimum := false }
def physicalKohnShamAuxiliaryInteractionConflatedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    auxiliarySystemNoninteracting := false }
def physicalKohnShamOrbitalOccupancyWrongControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    occupiedOrbitalCount := 1 }
def physicalKohnShamDensityMismatchControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    auxiliaryDensity := .auxiliaryDensity }
def physicalKohnShamSelfConsistencyErasedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    selfConsistentEffectivePotential := false }
def physicalKohnShamHartreeErasedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    hartreeContributionIncluded := false }
def physicalKohnShamExchangeCorrelationDerivativeErasedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    exchangeCorrelationDerivativeIncluded := false }
def physicalKohnShamExchangeEnergyDecompositionWrongControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    exchangeCorrelationEnergyValue := -4 }
def physicalKohnShamSlaterExchangeFactorWrongControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    correctLocalExchangePotentialValue := -3 }
def physicalKohnShamExactExchangeCorrelationClaimedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    exactExchangeCorrelationFunctionalKnown := true }
def physicalKohnShamOrbitalExcitationsClaimedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    orbitalEigenvaluesAreInteractingExcitations := true }
def physicalKohnShamDeterminantConflatedControl :=
  { physicalKohnSham1965ExactOrbitalReadout with
    auxiliaryDeterminantIsInteractingWavefunction := true }
def physicalKohnShamLocalApproximationExactControl :=
  { physicalKohnSham1965LocalApproximationReadout with
    localDensityApproximationUniversallyExact := true }
def physicalKohnShamLocalScopeErasedControl :=
  { physicalKohnSham1965LocalApproximationReadout with
    slowDensityVariationControlled := false
    highDensityLimitControlled := false }
def physicalKohnShamBoundaryErrorsErasedControl :=
  { physicalKohnSham1965LocalApproximationReadout with
    finiteBoundaryEffectsAbsent := true }
def physicalKohnShamFriedelGradientClaimedControl :=
  { physicalKohnSham1965LocalApproximationReadout with
    gradientExpansionCapturesFriedelOscillations := true }

def physicalDensityPossibility :
    PossibilityStatusContext PhysicalDensityScopeClaim PhysicalDensitySource where
  consideredPossibleAt := fun _ _ => True

def physicalDensityEstablishment :
    EstablishmentStatusContext PhysicalDensityScopeClaim PhysicalDensitySource where
  establishedAt := fun claim source =>
    (claim = .fixedSectorInteractingVariationalMinimum ∧
        source = .hohenbergKohn1964InteractingVariational) ∨
      (claim = .auxiliaryOrbitalDensityReproduction ∧
          source = .kohnSham1965AuxiliaryOrbital) ∨
        (claim = .controlledLocalDensityApproximation ∧
            source = .kohnSham1965AuxiliaryOrbital)

theorem physical_interacting_ground_density_variational_is_nonvacuous :
    physicalGroundDensityModel.NonvacuousGroundDensityVariationalAt := by
  obtain ⟨_, _, _, _, _, _, _, _, interacting, _⟩ :=
    density_functional_distinguishes_potentials_states_densities_particle_sectors_and_controls
  exact interacting.2

theorem physical_kohn_sham_interacting_density_variational_is_nonvacuous :
    physicalKohnShamInteractingDensityModel.NonvacuousGroundDensityVariationalAt := by
  refine ⟨trivial, rfl, rfl, trivial, ?_, ?_⟩
  · norm_num [GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.TotalEnergy,
      physicalKohnShamInteractingDensityModel,
      physicalKohnShamMatchingDensityContext,
      physicalGroundDensityContext, selectedModel, modelAt]
  · intro density admissible
    cases density <;>
      norm_num [GroundDensityModel.TotalEnergy,
        physicalKohnShamInteractingDensityModel,
        physicalKohnShamMatchingDensityContext,
        physicalGroundDensityContext, selectedModel, modelAt] at *

theorem physical_kohn_sham_auxiliary_density_variational_is_nonvacuous :
    physicalKohnShamAuxiliaryDensityModel.NonvacuousGroundDensityVariationalAt := by
  refine ⟨trivial, rfl, rfl, trivial, ?_, ?_⟩
  · norm_num [GroundDensityModel.AttainsPhysicalGroundEnergy,
      GroundDensityModel.TotalEnergy,
      physicalKohnShamAuxiliaryDensityModel,
      physicalKohnShamAuxiliaryDensityContext,
      physicalKohnShamMatchingDensityContext,
      physicalGroundDensityContext, selectedModel, modelAt]
  · intro density admissible
    cases density <;>
      norm_num [GroundDensityModel.TotalEnergy,
        physicalKohnShamAuxiliaryDensityModel,
        physicalKohnShamAuxiliaryDensityContext,
        physicalKohnShamMatchingDensityContext,
        physicalGroundDensityContext, selectedModel, modelAt] at *

theorem physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous :
    PhysicalHKNondegeneratePotentialEquivalenceAt
      physicalHohenbergKohn1964DensityReadout := by
  refine ⟨⟨physical_interacting_ground_density_variational_is_nonvacuous,
    ?_⟩, ?_⟩
  all_goals
    norm_num [physicalHohenbergKohn1964DensityReadout,
      physicalGroundDensityModel, physicalGroundDensityContext,
      selectedModel, modelAt] <;>
      simp

theorem physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous :
    PhysicalKohnShamAuxiliaryOrbitalAt
      physicalKohnSham1965ExactOrbitalReadout := by
  refine ⟨⟨physical_kohn_sham_interacting_density_variational_is_nonvacuous,
    ?_⟩, physical_kohn_sham_auxiliary_density_variational_is_nonvacuous,
    ?_⟩
  all_goals
    norm_num [physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout,
      physicalKohnShamInteractingDensityModel,
      physicalKohnShamAuxiliaryDensityModel,
      physicalKohnShamAuxiliaryDensityContext,
      physicalKohnShamMatchingDensityContext,
      physicalGroundDensityContext, selectedModel, modelAt] <;>
      simp

theorem physical_kohn_sham_controlled_local_approximation_is_nonvacuous :
    PhysicalKohnShamControlledLocalApproximationAt
      physicalKohnSham1965LocalApproximationReadout := by
  have fixedSector :
      PhysicalFixedSectorDensityMinimumAt
        physicalKohnSham1965LocalApproximationReadout := by
    simpa [PhysicalFixedSectorDensityMinimumAt,
      physicalKohnSham1965LocalApproximationReadout,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout] using
        physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous.1
  refine ⟨⟨fixedSector,
    physical_kohn_sham_auxiliary_density_variational_is_nonvacuous,
    ?_⟩, ?_⟩
  all_goals
    norm_num [physicalKohnSham1965LocalApproximationReadout,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout,
      physicalKohnShamInteractingDensityModel,
      physicalKohnShamAuxiliaryDensityModel,
      physicalKohnShamAuxiliaryDensityContext,
      physicalKohnShamMatchingDensityContext,
      physicalGroundDensityContext, selectedModel, modelAt] <;>
      simp

theorem hk_potential_equivalence_requires_nondegeneracy_and_additive_constant :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      physicalHohenbergKohn1964DensityReadout.potentialAdditiveShift = 5 ∧
        physicalHohenbergKohn1964DensityReadout.shiftedGroundEnergyValue = 11 ∧
          ¬PhysicalHKNondegeneratePotentialEquivalenceAt
              physicalHKDegenerateGroundControl ∧
            ¬PhysicalHKNondegeneratePotentialEquivalenceAt
                physicalHKPotentialConstantErasedControl ∧
              ¬PhysicalHKNondegeneratePotentialEquivalenceAt
                  physicalHKWrongPotentialShiftEnergyControl := by
  refine ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHKNondegeneratePotentialEquivalenceAt,
      physicalHKDegenerateGroundControl,
      physicalHKPotentialConstantErasedControl,
      physicalHKWrongPotentialShiftEnergyControl,
      physicalHohenbergKohn1964DensityReadout] <;>
      simp

theorem hk_cross_variational_reductio_excludes_inequivalent_equal_density :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      physicalHohenbergKohn1964DensityReadout.inequivalentPotentialsShareDensity =
          false ∧
        ¬PhysicalHKNondegeneratePotentialEquivalenceAt
            physicalHKInequivalentPotentialSharesDensityControl ∧
          ¬PhysicalHKNondegeneratePotentialEquivalenceAt
              physicalHKCrossInequalityErasedControl ∧
            ¬PhysicalHKNondegeneratePotentialEquivalenceAt
                physicalHKReductioErasedControl := by
  refine ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHKNondegeneratePotentialEquivalenceAt,
      physicalHKInequivalentPotentialSharesDensityControl,
      physicalHKCrossInequalityErasedControl,
      physicalHKReductioErasedControl,
      physicalHohenbergKohn1964DensityReadout]

theorem hk_variation_is_fixed_sector_and_potential_representability_is_open :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      physicalHohenbergKohn1964DensityReadout.fixedParticleNumber = 2 ∧
        physicalHohenbergKohn1964DensityReadout.everyPositiveNormalizedDensityRepresentable =
            false ∧
          ¬PhysicalFixedSectorDensityMinimumAt
              physicalHKWrongParticleSectorControl ∧
            ¬PhysicalFixedSectorDensityMinimumAt
                physicalHKUnrepresentableTrialControl ∧
              ¬PhysicalFixedSectorDensityMinimumAt
                  physicalHKUniversalRepresentabilityClaimedControl := by
  refine ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalFixedSectorDensityMinimumAt,
      physicalHKWrongParticleSectorControl,
      physicalHKUnrepresentableTrialControl,
      physicalHKUniversalRepresentabilityClaimedControl,
      physicalHohenbergKohn1964DensityReadout]

theorem universal_internal_functional_is_not_an_explicitly_known_formula :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      physicalHohenbergKohn1964DensityReadout.universalInternalIndependentOfExternalPotential =
          true ∧
        physicalHohenbergKohn1964DensityReadout.exactUniversalInternalFunctionalExplicitlyKnown =
            false ∧
          ¬PhysicalFixedSectorDensityMinimumAt
              physicalHKExplicitUniversalFunctionalClaimedControl := by
  refine ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalFixedSectorDensityMinimumAt,
    physicalHKExplicitUniversalFunctionalClaimedControl,
    physicalHohenbergKohn1964DensityReadout]

theorem kohn_sham_auxiliary_density_matches_interacting_density_not_wavefunction :
    PhysicalKohnShamAuxiliaryOrbitalAt
        physicalKohnSham1965ExactOrbitalReadout ∧
      physicalKohnSham1965ExactOrbitalReadout.selectedGroundState ≠
          physicalKohnSham1965ExactOrbitalReadout.auxiliaryGroundState ∧
        physicalKohnSham1965ExactOrbitalReadout.auxiliaryDensity =
            physicalKohnSham1965ExactOrbitalReadout.selectedDensity ∧
          ¬PhysicalKohnShamAuxiliaryOrbitalAt
              physicalKohnShamAuxiliaryInteractionConflatedControl ∧
            ¬PhysicalKohnShamAuxiliaryOrbitalAt
                physicalKohnShamDensityMismatchControl ∧
              ¬PhysicalKohnShamAuxiliaryOrbitalAt
                  physicalKohnShamDeterminantConflatedControl := by
  refine ⟨physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    by decide, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamAuxiliaryOrbitalAt,
      physicalKohnShamAuxiliaryInteractionConflatedControl,
      physicalKohnShamDensityMismatchControl,
      physicalKohnShamDeterminantConflatedControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout] <;>
      simp

theorem kohn_sham_imported_minimum_and_orbital_occupancy_are_indispensable :
    PhysicalKohnShamAuxiliaryOrbitalAt
        physicalKohnSham1965ExactOrbitalReadout ∧
      physicalKohnSham1965ExactOrbitalReadout.occupiedOrbitalCount = 2 ∧
        ¬PhysicalKohnShamAuxiliaryOrbitalAt
            physicalKohnShamInteractingMinimumErasedControl ∧
          ¬PhysicalKohnShamAuxiliaryOrbitalAt
              physicalKohnShamOrbitalOccupancyWrongControl := by
  refine ⟨physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamAuxiliaryOrbitalAt,
      physicalKohnShamInteractingMinimumErasedControl,
      physicalKohnShamOrbitalOccupancyWrongControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]

theorem kohn_sham_energy_decomposition_retains_hartree_kinetic_and_exchange :
    PhysicalKohnShamAuxiliaryOrbitalAt
        physicalKohnSham1965ExactOrbitalReadout ∧
      physicalKohnSham1965ExactOrbitalReadout.noninteractingKineticEnergyValue =
          3 ∧
        physicalKohnSham1965ExactOrbitalReadout.hartreeEnergyValue = 2 ∧
          physicalKohnSham1965ExactOrbitalReadout.exchangeCorrelationEnergyValue =
              -5 ∧
            ¬PhysicalKohnShamAuxiliaryOrbitalAt
                physicalKohnShamHartreeErasedControl ∧
              ¬PhysicalKohnShamAuxiliaryOrbitalAt
                  physicalKohnShamExchangeEnergyDecompositionWrongControl := by
  refine ⟨physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  · norm_num [PhysicalKohnShamAuxiliaryOrbitalAt,
      physicalKohnShamHartreeErasedControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]
  · intro invalid
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, decomposition, _⟩ :=
      invalid
    norm_num [physicalKohnShamExchangeEnergyDecompositionWrongControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout] at decomposition
    exact (by norm_num : (0 : Real) ≠ 1) decomposition

theorem kohn_sham_self_consistency_and_exchange_derivative_are_independent :
    PhysicalKohnShamAuxiliaryOrbitalAt
        physicalKohnSham1965ExactOrbitalReadout ∧
      physicalKohnSham1965ExactOrbitalReadout.correctLocalExchangePotentialValue =
          -2 ∧
        physicalKohnSham1965ExactOrbitalReadout.slaterExchangePotentialValue =
            -3 ∧
          ¬PhysicalKohnShamAuxiliaryOrbitalAt
              physicalKohnShamSelfConsistencyErasedControl ∧
            ¬PhysicalKohnShamAuxiliaryOrbitalAt
                physicalKohnShamExchangeCorrelationDerivativeErasedControl ∧
              ¬PhysicalKohnShamAuxiliaryOrbitalAt
                  physicalKohnShamSlaterExchangeFactorWrongControl := by
  refine ⟨physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamAuxiliaryOrbitalAt,
      physicalKohnShamSelfConsistencyErasedControl,
      physicalKohnShamExchangeCorrelationDerivativeErasedControl,
      physicalKohnShamSlaterExchangeFactorWrongControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]

theorem exact_auxiliary_orbitals_do_not_supply_exact_exchange_or_excitation_spectrum :
    PhysicalKohnShamAuxiliaryOrbitalAt
        physicalKohnSham1965ExactOrbitalReadout ∧
      physicalKohnSham1965ExactOrbitalReadout.exactExchangeCorrelationFunctionalKnown =
          false ∧
        physicalKohnSham1965ExactOrbitalReadout.orbitalEigenvaluesAreInteractingExcitations =
            false ∧
          ¬PhysicalKohnShamAuxiliaryOrbitalAt
              physicalKohnShamExactExchangeCorrelationClaimedControl ∧
            ¬PhysicalKohnShamAuxiliaryOrbitalAt
                physicalKohnShamOrbitalExcitationsClaimedControl := by
  refine ⟨physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamAuxiliaryOrbitalAt,
      physicalKohnShamExactExchangeCorrelationClaimedControl,
      physicalKohnShamOrbitalExcitationsClaimedControl,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]

theorem local_exchange_correlation_approximation_has_controlled_nonuniversal_scope :
    PhysicalKohnShamControlledLocalApproximationAt
        physicalKohnSham1965LocalApproximationReadout ∧
      physicalKohnSham1965LocalApproximationReadout.localDensityApproximationApplied =
          true ∧
        physicalKohnSham1965LocalApproximationReadout.localDensityApproximationUniversallyExact =
            false ∧
          ¬PhysicalKohnShamControlledLocalApproximationAt
              physicalKohnShamLocalApproximationExactControl ∧
            ¬PhysicalKohnShamControlledLocalApproximationAt
                physicalKohnShamLocalScopeErasedControl := by
  refine ⟨physical_kohn_sham_controlled_local_approximation_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamControlledLocalApproximationAt,
      physicalKohnShamLocalApproximationExactControl,
      physicalKohnShamLocalScopeErasedControl,
      physicalKohnSham1965LocalApproximationReadout,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]

theorem local_gradient_approximation_does_not_erase_boundary_or_friedel_errors :
    PhysicalKohnShamControlledLocalApproximationAt
        physicalKohnSham1965LocalApproximationReadout ∧
      physicalKohnSham1965LocalApproximationReadout.finiteBoundaryEffectsAbsent =
          false ∧
        physicalKohnSham1965LocalApproximationReadout.gradientExpansionCapturesFriedelOscillations =
            false ∧
          ¬PhysicalKohnShamControlledLocalApproximationAt
              physicalKohnShamBoundaryErrorsErasedControl ∧
            ¬PhysicalKohnShamControlledLocalApproximationAt
                physicalKohnShamFriedelGradientClaimedControl := by
  refine ⟨physical_kohn_sham_controlled_local_approximation_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKohnShamControlledLocalApproximationAt,
      physicalKohnShamBoundaryErrorsErasedControl,
      physicalKohnShamFriedelGradientClaimedControl,
      physicalKohnSham1965LocalApproximationReadout,
      physicalKohnSham1965ExactOrbitalReadout,
      physicalHohenbergKohn1964DensityReadout]

theorem interacting_reductio_and_auxiliary_orbital_routes_are_distinct :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      PhysicalKohnShamAuxiliaryOrbitalAt
          physicalKohnSham1965ExactOrbitalReadout ∧
        PhysicalKohnShamControlledLocalApproximationAt
            physicalKohnSham1965LocalApproximationReadout ∧
          physicalHohenbergKohn1964DensityReadout.source ≠
              physicalKohnSham1965ExactOrbitalReadout.source ∧
            physicalHohenbergKohn1964DensityReadout.mechanism ≠
                physicalKohnSham1965ExactOrbitalReadout.mechanism ∧
              physicalKohnSham1965ExactOrbitalReadout.mechanism ≠
                  physicalKohnSham1965LocalApproximationReadout.mechanism := by
  exact ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    physical_kohn_sham_controlled_local_approximation_is_nonvacuous,
    by decide, by decide, by decide⟩

theorem density_functional_source_overclaims_remain_epistemically_open :
    physicalDensityPossibility.TentativeAt physicalDensityEstablishment
        .unrestrictedPositiveDensityRepresentability
          .hohenbergKohn1964InteractingVariational ∧
      physicalDensityPossibility.TentativeAt physicalDensityEstablishment
          .degenerateGroundStateArgument
            .hohenbergKohn1964InteractingVariational ∧
        physicalDensityPossibility.TentativeAt physicalDensityEstablishment
            .potentialIdentifiedWithoutAdditiveConstant
              .hohenbergKohn1964InteractingVariational ∧
          physicalDensityPossibility.TentativeAt physicalDensityEstablishment
              .exactExchangeCorrelationFunctionalKnown
                .kohnSham1965AuxiliaryOrbital ∧
            physicalDensityPossibility.TentativeAt physicalDensityEstablishment
                .localDensityApproximationUniversallyExact
                  .kohnSham1965AuxiliaryOrbital ∧
              physicalDensityPossibility.TentativeAt physicalDensityEstablishment
                  .gradientExpansionRecoversFriedelOscillations
                    .kohnSham1965AuxiliaryOrbital ∧
                physicalDensityPossibility.TentativeAt physicalDensityEstablishment
                    .auxiliaryEigenvaluesAreExactInteractingExcitations
                      .kohnSham1965AuxiliaryOrbital ∧
                  physicalDensityPossibility.TentativeAt physicalDensityEstablishment
                      .auxiliaryDeterminantEqualsInteractingGroundState
                        .kohnSham1965AuxiliaryOrbital ∧
                    physicalDensityPossibility.TentativeAt physicalDensityEstablishment
                        .finiteBoundaryErrorsAbsent
                          .kohnSham1965AuxiliaryOrbital := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalDensityPossibility, physicalDensityEstablishment]

theorem
    density_functionals_distinguish_nondegenerate_reductio_fixed_sectors_auxiliary_orbitals_and_local_scope :
    PhysicalHKNondegeneratePotentialEquivalenceAt
        physicalHohenbergKohn1964DensityReadout ∧
      PhysicalKohnShamAuxiliaryOrbitalAt
          physicalKohnSham1965ExactOrbitalReadout ∧
        PhysicalKohnShamControlledLocalApproximationAt
            physicalKohnSham1965LocalApproximationReadout ∧
          physicalHohenbergKohn1964DensityReadout.everyPositiveNormalizedDensityRepresentable =
              false ∧
            physicalKohnSham1965ExactOrbitalReadout.exactExchangeCorrelationFunctionalKnown =
                false ∧
              physicalKohnSham1965LocalApproximationReadout.localDensityApproximationUniversallyExact =
                  false := by
  exact ⟨physical_hohenberg_kohn_nondegenerate_potential_route_is_nonvacuous,
    physical_kohn_sham_auxiliary_orbital_route_is_nonvacuous,
    physical_kohn_sham_controlled_local_approximation_is_nonvacuous,
    rfl, rfl, rfl⟩

end Countermodels

end DensityFunctionalContext

end PhysicsLogic.Framework
