import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Gravitating Equilibrium Mass Limits

Chandrasekhar 1931 and Oppenheimer-Volkoff 1939 independently use one narrow
technical inference. Each selects a cold degeneracy-supported self-gravitating
body in a declared validity regime, calculates a paper-local equation of
state, applies a paper-local equilibrium construction, calculates a finite
mass scale, separately interprets that scale as a maximum equilibrium mass,
and retains the model qualifications on that interpretation.

Their constructions and interpretation bridges are not identified.
Chandrasekhar applies the imported index-three polytrope relation in the
extreme relativistic electron-degeneracy limit and interprets its unique
model mass under ideal conditions. Oppenheimer and Volkoff numerically
integrate relativistic hydrostatic equations for a cold ideal neutron gas and
use the turning-point mass curve to exclude static solutions above its limit.

The abstract route does not construct a star, metric, equation of state, or
collapse process. Source-qualified physical readouts separately retain the
published white-dwarf composition and mass, the cold ideal-neutron
hydrostatic and turning-point data, and the limits of both idealizations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uBody uMatter uGravity uEquationOfState uConstruction uMass uRegime
  uTheory uWorld uDerivation

/-! The two primary papers also independently require actual radial mass
balance. Only that relation is shared here: Newtonian mass density and
geometrized proper energy density enter through different paper-local maps.
This does not equate their pressure laws, volume measures, or rest masses. -/

structure SphericalMassProfile where
  enclosedMass : Real -> Real
  gravitationalSourceDensity : Real -> Real

namespace SphericalMassProfile

noncomputable section

/-- The coordinate-volume gravitational source equation, not a proper rest-mass integral. -/
def MassBalanceAt (profile : SphericalMassProfile) (radius : Real) : Prop :=
  HasDerivAt profile.enclosedMass
    (4 * Real.pi * radius ^ 2 * profile.gravitationalSourceDensity radius) radius

def NonvacuousMassGrowthAt (profile : SphericalMassProfile) (radius : Real) : Prop :=
  0 < radius ∧ 0 < profile.gravitationalSourceDensity radius ∧
    profile.MassBalanceAt radius ∧ 0 < deriv profile.enclosedMass radius

theorem positive_source_and_mass_balance_give_mass_growth (profile : SphericalMassProfile)
    (radius : Real) (radialPositive : 0 < radius)
    (densityPositive : 0 < profile.gravitationalSourceDensity radius)
    (balance : profile.MassBalanceAt radius) : profile.NonvacuousMassGrowthAt radius := by
  refine ⟨radialPositive, densityPositive, balance, ?_⟩
  rw [balance.deriv]
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos radialPositive))
    densityPositive

theorem actual_mass_gradient_recovers_gravitational_source (profile : SphericalMassProfile)
    (radius : Real) (radialPositive : 0 < radius) (balance : profile.MassBalanceAt radius) :
    profile.gravitationalSourceDensity radius =
      deriv profile.enclosedMass radius / (4 * Real.pi * radius ^ 2) := by
  rw [balance.deriv]
  field_simp [Real.pi_ne_zero, ne_of_gt radialPositive]

theorem same_mass_profile_cannot_have_two_gravitational_sources
    (first second : SphericalMassProfile) (sameMass : first.enclosedMass = second.enclosedMass)
    (radius : Real) (positive : 0 < radius)
    (firstBalance : first.MassBalanceAt radius) (secondBalance : second.MassBalanceAt radius) :
    first.gravitationalSourceDensity radius = second.gravitationalSourceDensity radius := by
  rw [first.actual_mass_gradient_recovers_gravitational_source radius positive firstBalance,
    second.actual_mass_gradient_recovers_gravitational_source radius positive secondBalance, sameMass]

theorem nonvacuous_mass_growth_excludes_constant_mass (profile : SphericalMassProfile)
    (radius : Real) (growth : profile.NonvacuousMassGrowthAt radius) (mass : Real) :
    profile.enclosedMass ≠ fun _ => mass := by
  intro constantMass
  have positive := growth.2.2.2
  rw [constantMass, deriv_const] at positive
  exact lt_irrefl (0 : Real) positive

namespace Countermodels

def uniformDensitySphere : SphericalMassProfile where
  enclosedMass := fun radius => radius ^ 3
  gravitationalSourceDensity := fun _ => 3 / (4 * Real.pi)

theorem uniform_sphere_obeys_actual_radial_mass_balance (radius : Real) :
    uniformDensitySphere.MassBalanceAt radius := by
  change HasDerivAt (fun coordinate : Real => coordinate ^ 3)
    (4 * Real.pi * radius ^ 2 * (3 / (4 * Real.pi))) radius
  convert (hasDerivAt_id radius).pow 3 using 1
  change 4 * Real.pi * radius ^ 2 * (3 / (4 * Real.pi)) = 3 * radius ^ (3 - 1) * 1
  field_simp [Real.pi_ne_zero]

/-- At the regular center the area vanishes even when the matter density is positive. -/
theorem positive_central_density_does_not_give_positive_mass_gradient :
    0 < uniformDensitySphere.gravitationalSourceDensity 0 ∧
      uniformDensitySphere.MassBalanceAt 0 ∧ ¬0 < deriv uniformDensitySphere.enclosedMass 0 := by
  refine ⟨div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos),
    uniform_sphere_obeys_actual_radial_mass_balance 0, ?_⟩
  rw [(uniform_sphere_obeys_actual_radial_mass_balance 0).deriv]
  norm_num

def constantMassWithPositiveDensity : SphericalMassProfile where
  enclosedMass := fun _ => 1
  gravitationalSourceDensity := fun _ => 1

theorem positive_density_does_not_supply_actual_gravitational_mass_balance :
    0 < constantMassWithPositiveDensity.gravitationalSourceDensity 1 ∧
      ¬constantMassWithPositiveDensity.MassBalanceAt 1 := by
  refine ⟨by norm_num [constantMassWithPositiveDensity], ?_⟩
  intro balance
  have growth := constantMassWithPositiveDensity.positive_source_and_mass_balance_give_mass_growth
    1 (by norm_num) (by norm_num [constantMassWithPositiveDensity]) balance
  exact constantMassWithPositiveDensity.nonvacuous_mass_growth_excludes_constant_mass 1 growth 1 rfl

end Countermodels

end

end SphericalMassProfile

/--
The complete typed constraint selected by one self-gravitating equilibrium
construction. It carries no setup, calculation, scope, or interpretation
proof.
-/
structure SelfGravitatingEquilibriumMassLimitConstraint
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  body : Body
  matter : Matter
  gravity : Gravity
  equationOfState : EquationOfState
  construction : Construction
  massLimit : Mass
  regime : Regime

/--
The model-scoped maximum-equilibrium-mass phenomenon. Its type is distinct
from the structural constraint so a declared maximum cannot explain itself.
Every model index remains explicit because the selected mass is not a
model-independent bound.
-/
structure ModelScopedMaximumEquilibriumMassPhenomenon
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  body : Body
  matter : Matter
  gravity : Gravity
  equationOfState : EquationOfState
  construction : Construction
  massLimit : Mass
  regime : Regime

structure SelfGravitatingMassLimitModel
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  body : Body
  matter : Matter
  gravity : Gravity
  equationOfState : EquationOfState
  construction : Construction
  massLimit : Mass
  regime : Regime
  physicalBody : Body -> Prop
  validAt : Body -> Regime -> Prop
  coldDegeneracyPressureSupportAt : Matter -> Body -> Regime -> Prop
  gravityDescriptionSelectedAt : Gravity -> Body -> Regime -> Prop
  equationOfStateSelectedAt :
    EquationOfState -> Matter -> Body -> Regime -> Prop
  equilibriumConstructionSelectedAt :
    Construction -> Gravity -> EquationOfState -> Body -> Regime -> Prop
  equationOfStateCalculatedAt :
    EquationOfState -> Matter -> Body -> Regime -> Prop
  equilibriumMassCalculatedAt :
    Construction -> Mass -> Body -> Regime -> Prop
  finiteEquilibriumMassLimitCalculatedAt : Mass -> Body -> Regime -> Prop
  maximumEquilibriumMassInterpretedAt : Mass -> Body -> Regime -> Prop
  modelScopeRetainedAt : Mass -> Body -> Regime -> Prop

/--
Proof-free source constraint for one paper-local equilibrium-mass derivation.
It retains the exact selected mass-limit model, a typed derivation token, and
the proposition-valued interpretation of that token, but no proof that the
derivation obtains and no maximum-mass output.
-/
structure SelfGravitatingMassLimitSourceConstraint
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model : SelfGravitatingMassLimitModel
    Body Matter Gravity EquationOfState Construction Mass Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure SelfGravitatingMassLimitTheory
    (Theory : Type uTheory)
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  theory : Theory
  model : SelfGravitatingMassLimitModel
    Body Matter Gravity EquationOfState Construction Mass Regime

structure SelfGravitatingMassLimitWorld
    (World : Type uWorld)
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  world : World
  model : SelfGravitatingMassLimitModel
    Body Matter Gravity EquationOfState Construction Mass Regime

inductive SelfGravitatingMassLimitClaim where
  | selectedMassLimitSemantics
  | selectedEquilibriumLimitSetup
  | physicalBody
  | regimeValidity
  | coldDegeneracyPressureSupport
  | selectedGravityDescription
  | selectedEquationOfState
  | selectedEquilibriumConstruction
  | equationOfStateCalculation
  | equilibriumMassCalculation
  | finiteMassLimitCalculation
  | maximumEquilibriumInterpretationBridge
  | maximumEquilibriumMassInterpretation
  | retainedModelScope
  | routeApplicable
  | establishedEquilibriumMassLimit
deriving DecidableEq, Repr

structure SelfGravitatingMassLimitInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  theoryUsesMassLimitModel :
    Theory -> SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime -> Prop
  massLimitModelRepresentsWorld :
    SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime ->
      World -> Prop
  theoryClaim :
    Theory -> SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime ->
      SelfGravitatingMassLimitClaim -> Prop
  physicalClaim :
    World -> SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime ->
      SelfGravitatingMassLimitClaim -> Prop

structure SelfGravitatingMassLimitContext
    (Body : Type uBody)
    (Matter : Type uMatter)
    (Gravity : Type uGravity)
    (EquationOfState : Type uEquationOfState)
    (Construction : Type uConstruction)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  selectedBody : Body
  selectedMatter : Matter
  selectedGravity : Gravity
  selectedEquationOfState : EquationOfState
  selectedConstruction : Construction
  selectedMassLimit : Mass
  selectedRegime : Regime
  validity : ValidityContext Body Regime
  physicalBody : Body -> Prop
  coldDegeneracyPressureSupportAt : Matter -> Body -> Regime -> Prop
  gravityDescriptionSelectedAt : Gravity -> Body -> Regime -> Prop
  equationOfStateSelectedAt :
    EquationOfState -> Matter -> Body -> Regime -> Prop
  equilibriumConstructionSelectedAt :
    Construction -> Gravity -> EquationOfState -> Body -> Regime -> Prop
  equationOfStateCalculatedAt :
    EquationOfState -> Matter -> Body -> Regime -> Prop
  equilibriumMassCalculatedAt :
    Construction -> Mass -> Body -> Regime -> Prop
  finiteEquilibriumMassLimitCalculatedAt : Mass -> Body -> Regime -> Prop
  maximumEquilibriumMassInterpretedAt : Mass -> Body -> Regime -> Prop
  modelScopeRetainedAt : Mass -> Body -> Regime -> Prop

namespace SelfGravitatingMassLimitModel

variable
  {Body : Type uBody}
  {Matter : Type uMatter}
  {Gravity : Type uGravity}
  {EquationOfState : Type uEquationOfState}
  {Construction : Type uConstruction}
  {Mass : Type uMass}
  {Regime : Type uRegime}

/-- The complete proof-free constraint selected by one mass-limit model. -/
def selectedSelfGravitatingEquilibriumConstraint
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    SelfGravitatingEquilibriumMassLimitConstraint
      Body Matter Gravity EquationOfState Construction Mass Regime where
  body := model.body
  matter := model.matter
  gravity := model.gravity
  equationOfState := model.equationOfState
  construction := model.construction
  massLimit := model.massLimit
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedSelfGravitatingMassLimitSourceConstraint
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SelfGravitatingMassLimitSourceConstraint
      Body Matter Gravity EquationOfState Construction Mass Regime
        Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact model-scoped maximum-mass phenomenon selected by the model. -/
def selectedModelScopedMaximumEquilibriumMassPhenomenon
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    ModelScopedMaximumEquilibriumMassPhenomenon
      Body Matter Gravity EquationOfState Construction Mass Regime where
  body := model.body
  matter := model.matter
  gravity := model.gravity
  equationOfState := model.equationOfState
  construction := model.construction
  massLimit := model.massLimit
  regime := model.regime

def EquilibriumLimitSetup
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.physicalBody model.body ∧
    model.validAt model.body model.regime ∧
      model.coldDegeneracyPressureSupportAt
          model.matter model.body model.regime ∧
        model.gravityDescriptionSelectedAt
            model.gravity model.body model.regime ∧
          model.equationOfStateSelectedAt
              model.equationOfState model.matter model.body model.regime ∧
            model.equilibriumConstructionSelectedAt
              model.construction model.gravity model.equationOfState
                model.body model.regime

def EquilibriumLimitCalculation
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitSetup ->
    model.equationOfStateCalculatedAt
        model.equationOfState model.matter model.body model.regime ∧
      model.equilibriumMassCalculatedAt
          model.construction model.massLimit model.body model.regime ∧
        model.finiteEquilibriumMassLimitCalculatedAt
            model.massLimit model.body model.regime ∧
          model.modelScopeRetainedAt
            model.massLimit model.body model.regime

/-- The finite mass calculation becomes a maximum-equilibrium statement only
through a paper-local interpretation bridge. Chandrasekhar's bridge uses the
ideal extreme-degeneracy reading; Oppenheimer-Volkoff's uses the turning-point
mass curve and absence of static solutions above it. -/
def MaximumEquilibriumInterpretationBridge
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitSetup ->
    model.equilibriumMassCalculatedAt
        model.construction model.massLimit model.body model.regime ->
      model.finiteEquilibriumMassLimitCalculatedAt
          model.massLimit model.body model.regime ->
        model.modelScopeRetainedAt
            model.massLimit model.body model.regime ->
          model.maximumEquilibriumMassInterpretedAt
            model.massLimit model.body model.regime

def EquilibriumMassLimit
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitSetup ∧
    model.EquilibriumLimitCalculation ∧
      model.MaximumEquilibriumInterpretationBridge ∧
      model.equationOfStateCalculatedAt
          model.equationOfState model.matter model.body model.regime ∧
        model.equilibriumMassCalculatedAt
            model.construction model.massLimit model.body model.regime ∧
          model.finiteEquilibriumMassLimitCalculatedAt
              model.massLimit model.body model.regime ∧
            model.modelScopeRetainedAt
                model.massLimit model.body model.regime ∧
              model.maximumEquilibriumMassInterpretedAt
                model.massLimit model.body model.regime

/--
The complete realized selected-model mass-limit result.

This direct proposition removes the context-equality certificate and the
implication-valued calculation and interpretation wrappers. It keeps the
actual physical setup, equation-of-state calculation, equilibrium-mass
calculation, finite-limit calculation, retained model scope, and explicit
maximum-equilibrium interpretation. It does not claim generic stellar
stability, collapse, a horizon, or a model-independent mass bound.
-/
def NonvacuousSelfGravitatingEquilibriumMassLimitAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitSetup ∧
    model.equationOfStateCalculatedAt
        model.equationOfState model.matter model.body model.regime ∧
      model.equilibriumMassCalculatedAt
          model.construction model.massLimit model.body model.regime ∧
        model.finiteEquilibriumMassLimitCalculatedAt
            model.massLimit model.body model.regime ∧
          model.modelScopeRetainedAt
              model.massLimit model.body model.regime ∧
            model.maximumEquilibriumMassInterpretedAt
              model.massLimit model.body model.regime

/--
The direct phenomenon explained by the selected equilibrium route: a finite
limit is calculated, its model scope is retained, and that limit is
interpreted as the maximum equilibrium mass. This proposition contains no
generic stability, collapse, horizon, or model-independent bound.
-/
def SelectedModelScopedMaximumEquilibriumMassAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.finiteEquilibriumMassLimitCalculatedAt
      model.massLimit model.body model.regime /\
    model.modelScopeRetainedAt model.massLimit model.body model.regime /\
      model.maximumEquilibriumMassInterpretedAt
        model.massLimit model.body model.regime

end SelfGravitatingMassLimitModel

namespace SelfGravitatingMassLimitContext

variable
  {Body : Type uBody}
  {Matter : Type uMatter}
  {Gravity : Type uGravity}
  {EquationOfState : Type uEquationOfState}
  {Construction : Type uConstruction}
  {Mass : Type uMass}
  {Regime : Type uRegime}
  (context : SelfGravitatingMassLimitContext
    Body Matter Gravity EquationOfState Construction Mass Regime)

def modelAt
    (body : Body) (matter : Matter) (gravity : Gravity)
    (equationOfState : EquationOfState) (construction : Construction)
    (massLimit : Mass) (regime : Regime) :
    SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime :=
  { body := body
    matter := matter
    gravity := gravity
    equationOfState := equationOfState
    construction := construction
    massLimit := massLimit
    regime := regime
    physicalBody := context.physicalBody
    validAt := context.validity.validAt
    coldDegeneracyPressureSupportAt :=
      context.coldDegeneracyPressureSupportAt
    gravityDescriptionSelectedAt := context.gravityDescriptionSelectedAt
    equationOfStateSelectedAt := context.equationOfStateSelectedAt
    equilibriumConstructionSelectedAt :=
      context.equilibriumConstructionSelectedAt
    equationOfStateCalculatedAt := context.equationOfStateCalculatedAt
    equilibriumMassCalculatedAt := context.equilibriumMassCalculatedAt
    finiteEquilibriumMassLimitCalculatedAt :=
      context.finiteEquilibriumMassLimitCalculatedAt
    maximumEquilibriumMassInterpretedAt :=
      context.maximumEquilibriumMassInterpretedAt
    modelScopeRetainedAt := context.modelScopeRetainedAt }

/--
The unique mass-limit model fixed by the context's seven selected components
and eleven retained predicate families.
-/
def selectedModel :
    SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime :=
  context.modelAt context.selectedBody context.selectedMatter
    context.selectedGravity context.selectedEquationOfState
      context.selectedConstruction context.selectedMassLimit
        context.selectedRegime

def SelectedMassLimitSemanticsAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model = context.selectedModel

def EquilibriumLimitSetupAt
    (_context : SelfGravitatingMassLimitContext
      Body Matter Gravity EquationOfState Construction Mass Regime)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitSetup

/--
The complete selected physical input boundary for grounding a mass-limit
model. It fixes the exact context-owned model, physical self-gravitating body,
valid cold degeneracy regime, selected gravity and equation of state, and the
paper-local equilibrium construction. Equation-of-state, equilibrium-mass,
finite-limit, scope, and maximum-mass outputs remain outside this setup.
-/
def SelectedEquilibriumLimitSetupAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  context.SelectedMassLimitSemanticsAt model ∧
    context.EquilibriumLimitSetupAt model

def EquilibriumLimitCalculationAt
    (_context : SelfGravitatingMassLimitContext
      Body Matter Gravity EquationOfState Construction Mass Regime)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumLimitCalculation

def MaximumEquilibriumInterpretationBridgeAt
    (_context : SelfGravitatingMassLimitContext
      Body Matter Gravity EquationOfState Construction Mass Regime)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.MaximumEquilibriumInterpretationBridge

def EquilibriumMassLimitAt
    (_context : SelfGravitatingMassLimitContext
      Body Matter Gravity EquationOfState Construction Mass Regime)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  model.EquilibriumMassLimit

def EquilibriumMassLimitRouteApplicableAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  context.SelectedMassLimitSemanticsAt model ∧
    context.EquilibriumLimitSetupAt model ∧
      context.EquilibriumLimitCalculationAt model ∧
        context.MaximumEquilibriumInterpretationBridgeAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
context-selected model, its inhabited cold-degeneracy equilibrium setup, the
paper-local equation-of-state and equilibrium calculations, retained scope,
and the separate maximum-equilibrium interpretation bridge. The explained
phenomenon remains conditional on the selected matter, gravity, equation of
state, construction, and regime.
-/
def toStructuralExplanationContext
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    StructuralExplanationContext
      (SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime)
      (SelfGravitatingEquilibriumMassLimitConstraint
        Body Matter Gravity EquationOfState Construction Mass Regime)
      (ModelScopedMaximumEquilibriumMassPhenomenon
        Body Matter Gravity EquationOfState Construction Mass Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSelfGravitatingEquilibriumConstraint ∧
        regime = model.regime ∧
          context.EquilibriumMassLimitRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedModelScopedMaximumEquilibriumMassPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedModelScopedMaximumEquilibriumMassAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The physical equilibrium route and model-scoped maximum
mass phenomenon remain exactly those of the ordinary projection.
-/
def toSourceStructuralExplanationContext
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime)
      (SelfGravitatingMassLimitSourceConstraint
        Body Matter Gravity EquationOfState Construction Mass Regime
          Derivation)
      (ModelScopedMaximumEquilibriumMassPhenomenon
        Body Matter Gravity EquationOfState Construction Mass Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSelfGravitatingMassLimitSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedSelfGravitatingEquilibriumConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected equilibrium route structurally explains its
model-scoped maximum-equilibrium-mass phenomenon.
-/
def RouteStructuralMassLimitExplanationAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedModelScopedMaximumEquilibriumMassPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralMassLimitExplanationAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedModelScopedMaximumEquilibriumMassPhenomenon model.regime

def EstablishedSelfGravitatingEquilibriumMassLimitAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  context.SelectedMassLimitSemanticsAt model ∧
    model.NonvacuousSelfGravitatingEquilibriumMassLimitAt

theorem established_self_gravitating_mass_limit_iff_selected_and_nonvacuous
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime} :
    context.EstablishedSelfGravitatingEquilibriumMassLimitAt model ↔
      context.SelectedMassLimitSemanticsAt model ∧
        model.NonvacuousSelfGravitatingEquilibriumMassLimitAt := by
  rfl

def SharedClaimHoldsAt
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    SelfGravitatingMassLimitClaim -> Prop
  | .selectedMassLimitSemantics => context.SelectedMassLimitSemanticsAt model
  | .selectedEquilibriumLimitSetup => context.EquilibriumLimitSetupAt model
  | .physicalBody => model.physicalBody model.body
  | .regimeValidity => model.validAt model.body model.regime
  | .coldDegeneracyPressureSupport =>
      model.coldDegeneracyPressureSupportAt
        model.matter model.body model.regime
  | .selectedGravityDescription =>
      model.gravityDescriptionSelectedAt model.gravity model.body model.regime
  | .selectedEquationOfState =>
      model.equationOfStateSelectedAt
        model.equationOfState model.matter model.body model.regime
  | .selectedEquilibriumConstruction =>
      model.equilibriumConstructionSelectedAt
        model.construction model.gravity model.equationOfState
          model.body model.regime
  | .equationOfStateCalculation =>
      model.equationOfStateCalculatedAt
        model.equationOfState model.matter model.body model.regime
  | .equilibriumMassCalculation =>
      model.equilibriumMassCalculatedAt
        model.construction model.massLimit model.body model.regime
  | .finiteMassLimitCalculation =>
      model.finiteEquilibriumMassLimitCalculatedAt
        model.massLimit model.body model.regime
  | .maximumEquilibriumInterpretationBridge =>
      context.MaximumEquilibriumInterpretationBridgeAt model
  | .maximumEquilibriumMassInterpretation =>
      model.maximumEquilibriumMassInterpretedAt
        model.massLimit model.body model.regime
  | .retainedModelScope =>
      model.modelScopeRetainedAt model.massLimit model.body model.regime
  | .routeApplicable => context.EquilibriumMassLimitRouteApplicableAt model
  | .establishedEquilibriumMassLimit =>
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model

def massLimitTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    SelfGravitatingMassLimitTheory
      Theory Body Matter Gravity EquationOfState Construction Mass Regime :=
  ⟨theory, model⟩

def massLimitWorldAt
    {World : Type uWorld}
    (world : World)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    SelfGravitatingMassLimitWorld
      World Body Matter Gravity EquationOfState Construction Mass Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime) :
    TheoryModelContext
      (SelfGravitatingMassLimitWorld
        World Body Matter Gravity EquationOfState Construction Mass Regime)
      (SelfGravitatingMassLimitTheory
        Theory Body Matter Gravity EquationOfState Construction Mass Regime)
      (SelfGravitatingMassLimitModel
        Body Matter Gravity EquationOfState Construction Mass Regime)
      SelfGravitatingMassLimitClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedMassLimitSemanticsAt model ∧
        context.SelectedEquilibriumLimitSetupAt model ∧
          interpretation.theoryUsesMassLimitModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedMassLimitSemanticsAt model ∧
        context.SelectedEquilibriumLimitSetupAt model ∧
          interpretation.massLimitModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedMassLimitSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesMassLimitModel theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.massLimitModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime)
    (theory : Theory) (world : World)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  let theoryUse := massLimitTheoryAt theory model
  let representedWorld := massLimitWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedSelfGravitatingMassLimitAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime)
    (theory : Theory) (world : World)
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) : Prop :=
  context.EstablishedSelfGravitatingEquilibriumMassLimitAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_interpretation_make_mass_limit_route_applicable
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (selected : context.SelectedMassLimitSemanticsAt model)
    (setup : context.EquilibriumLimitSetupAt model)
    (calculation : context.EquilibriumLimitCalculationAt model)
    (interpretationBridge :
      context.MaximumEquilibriumInterpretationBridgeAt model) :
    context.EquilibriumMassLimitRouteApplicableAt model :=
  ⟨selected, setup, calculation, interpretationBridge⟩

theorem applicable_route_establishes_self_gravitating_equilibrium_mass_limit
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (applicable : context.EquilibriumMassLimitRouteApplicableAt model) :
    context.EstablishedSelfGravitatingEquilibriumMassLimitAt model := by
  rcases applicable with
    ⟨selected, setup, calculation, interpretationBridge⟩
  rcases calculation setup with
    ⟨equationOfState, equilibriumMass, finiteLimit, scope⟩
  have maximum :=
    interpretationBridge setup equilibriumMass finiteLimit scope
  exact
    ⟨selected,
      ⟨setup, equationOfState, equilibriumMass, finiteLimit, scope, maximum⟩⟩

/--
Applying the equilibrium calculation and interpretation bridge yields the
direct model-scoped maximum-mass phenomenon. No established or nonvacuous
terminal wrapper is consumed.
-/
theorem applicable_route_establishes_selected_model_scoped_maximum_mass_phenomenon
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (applicable : context.EquilibriumMassLimitRouteApplicableAt model) :
    model.SelectedModelScopedMaximumEquilibriumMassAt := by
  rcases applicable with
    ⟨_selected, setup, calculation, interpretationBridge⟩
  rcases calculation setup with
    ⟨_equationOfState, equilibriumMass, finiteLimit, scope⟩
  exact
    ⟨finiteLimit, scope,
      interpretationBridge setup equilibriumMass finiteLimit scope⟩

/--
The selected equilibrium-mass constraint necessitates the phenomenon by
applying the retained calculation and interpretation bridge to its inhabited
setup.
-/
theorem selected_mass_limit_constraint_necessitates_phenomenon
    (model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime) :
    forall candidate,
      (context.toStructuralExplanationContext model).satisfies candidate
          model.selectedSelfGravitatingEquilibriumConstraint model.regime ->
        (context.toStructuralExplanationContext model).phenomenonObtains
          candidate model.selectedModelScopedMaximumEquilibriumMassPhenomenon
            model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
  exact
    ⟨rfl, rfl, rfl,
      context
        |>.applicable_route_establishes_selected_model_scoped_maximum_mass_phenomenon
          candidateRoute⟩

/--
The exact inhabited equilibrium route is a satisfied constraint that
necessitates the selected model-scoped maximum-mass phenomenon.
-/
theorem applicable_route_realizes_structural_mass_limit_explanation
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (applicable : context.EquilibriumMassLimitRouteApplicableAt model) :
    context.RouteStructuralMassLimitExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedSelfGravitatingEquilibriumConstraint
        model.selectedModelScopedMaximumEquilibriumMassPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · exact context.selected_mass_limit_constraint_necessitates_phenomenon model

/--
A realized paper derivation and the raw applicable equilibrium route explain
the selected model-scoped maximum mass without consuming an established or
nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_mass_limit_explanation
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.EquilibriumMassLimitRouteApplicableAt model) :
    context.SourceStructuralMassLimitExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedSelfGravitatingMassLimitSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedModelScopedMaximumEquilibriumMassPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_mass_limit_constraint_necessitates_phenomenon
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_mass_limit_explanation_exposes_derivation
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralMassLimitExplanationAt model
      sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
model-scoped maximum-mass explanation.
-/
theorem source_structural_mass_limit_explanation_entails_ordinary_explanation
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralMassLimitExplanationAt model
      sourceDerivation derivationObtains) :
    context.RouteStructuralMassLimitExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_mass_limit_explanation
      ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact selected maximum-mass output. -/
theorem structural_mass_limit_explanation_entails_selected_phenomenon
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (explanation : context.RouteStructuralMassLimitExplanationAt model) :
    model.SelectedModelScopedMaximumEquilibriumMassAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedModelScopedMaximumEquilibriumMassPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected maximum-mass output. -/
theorem source_structural_mass_limit_explanation_entails_selected_phenomenon
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralMassLimitExplanationAt model
      sourceDerivation derivationObtains) :
    model.SelectedModelScopedMaximumEquilibriumMassAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedModelScopedMaximumEquilibriumMassPhenomenon
        model.regime explanation
  exact obtains.2.2.2

/--
An output-led established endpoint exposes its direct model-native result
without importing exact context equality or strengthening the scoped
maximum-equilibrium interpretation.
-/
theorem
    established_mass_limit_exhibits_nonvacuous_self_gravitating_equilibrium_mass_limit
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    model.NonvacuousSelfGravitatingEquilibriumMassLimitAt :=
  established.2

theorem established_mass_limit_exposes_complete_route
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    context.EquilibriumMassLimitRouteApplicableAt model := by
  rcases established with
    ⟨selected, ⟨setup, equationOfState, equilibriumMass, finiteLimit, scope,
      maximum⟩⟩
  have calculation : context.EquilibriumLimitCalculationAt model :=
    fun _setup => ⟨equationOfState, equilibriumMass, finiteLimit, scope⟩
  have interpretationBridge :
      context.MaximumEquilibriumInterpretationBridgeAt model :=
    fun _setup _equilibriumMass _finiteLimit _scope => maximum
  exact ⟨selected, setup, calculation, interpretationBridge⟩

/-- An established endpoint reconstructs the route and hence its explanation. -/
theorem established_mass_limit_realizes_structural_explanation
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    context.RouteStructuralMassLimitExplanationAt model :=
  context.applicable_route_realizes_structural_mass_limit_explanation
    (context.established_mass_limit_exposes_complete_route established)

theorem established_mass_limit_exposes_calculation_interpretation_and_scope
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    model.equationOfStateCalculatedAt
          model.equationOfState model.matter model.body model.regime ∧
      model.equilibriumMassCalculatedAt
          model.construction model.massLimit model.body model.regime ∧
        model.finiteEquilibriumMassLimitCalculatedAt
            model.massLimit model.body model.regime ∧
          model.modelScopeRetainedAt
              model.massLimit model.body model.regime ∧
            model.maximumEquilibriumMassInterpretedAt
              model.massLimit model.body model.regime := by
  rcases established.2 with
    ⟨_setup, equationOfState, equilibriumMass, finiteLimit, scope, maximum⟩
  exact ⟨equationOfState, equilibriumMass, finiteLimit, scope, maximum⟩

theorem established_mass_limit_exposes_interpretation_bridge
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    context.MaximumEquilibriumInterpretationBridgeAt model := by
  rcases established.2 with
    ⟨_setup, _equationOfState, _equilibriumMass, _finiteLimit, _scope,
      maximum⟩
  exact fun _setup _equilibriumMass _finiteLimit _scope => maximum

theorem established_mass_limit_realizes_every_shared_claim
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected, ⟨setup, equationOfState, equilibriumMass, finiteLimit, scope,
      maximum⟩⟩
  have calculation : context.EquilibriumLimitCalculationAt model :=
    fun _setup => ⟨equationOfState, equilibriumMass, finiteLimit, scope⟩
  have interpretationBridge :
      context.MaximumEquilibriumInterpretationBridgeAt model :=
    fun _setup _equilibriumMass _finiteLimit _scope => maximum
  have route : context.EquilibriumMassLimitRouteApplicableAt model :=
    ⟨selected, setup, calculation, interpretationBridge⟩
  intro claim
  cases claim with
  | selectedMassLimitSemantics => exact selected
  | selectedEquilibriumLimitSetup => exact setup
  | physicalBody => exact setup.1
  | regimeValidity => exact setup.2.1
  | coldDegeneracyPressureSupport => exact setup.2.2.1
  | selectedGravityDescription => exact setup.2.2.2.1
  | selectedEquationOfState => exact setup.2.2.2.2.1
  | selectedEquilibriumConstruction => exact setup.2.2.2.2.2
  | equationOfStateCalculation => exact equationOfState
  | equilibriumMassCalculation => exact equilibriumMass
  | finiteMassLimitCalculation => exact finiteLimit
  | maximumEquilibriumInterpretationBridge => exact interpretationBridge
  | maximumEquilibriumMassInterpretation => exact maximum
  | retainedModelScope => exact scope
  | routeApplicable => exact route
  | establishedEquilibriumMassLimit =>
      exact
        ⟨selected,
          ⟨setup, equationOfState, equilibriumMass, finiteLimit, scope,
            maximum⟩⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime)
    {theory : Theory} {world : World}
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (selected : context.SelectedMassLimitSemanticsAt model)
    (setup : context.SelectedEquilibriumLimitSetupAt model)
    (theoryUse : interpretation.theoryUsesMassLimitModel theory model)
    (worldRepresentation :
      interpretation.massLimitModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (massLimitTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (massLimitWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim.2⟩

theorem established_mass_limit_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime)
    {theory : Theory} {world : World}
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (established :
      context.EstablishedSelfGravitatingEquilibriumMassLimitAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSelfGravitatingMassLimitAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_mass_limit_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : SelfGravitatingMassLimitInterpretation
      Theory World Body Matter Gravity EquationOfState Construction Mass
        Regime)
    {theory : Theory} {world : World}
    {model : SelfGravitatingMassLimitModel
      Body Matter Gravity EquationOfState Construction Mass Regime}
    (grounded : context.TheoryModelGroundedSelfGravitatingMassLimitAt
      interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (massLimitTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (massLimitWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_mass_limit_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim ⟨grounded.1.1, modelClaim⟩,
      grounded.2.2.2 claim ⟨grounded.1.1, modelClaim⟩⟩

namespace Countermodels

def setupWithoutEquationOfStateContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => True⟩
  physicalBody := fun _ => True
  coldDegeneracyPressureSupportAt := fun _ _ _ => True
  gravityDescriptionSelectedAt := fun _ _ _ => True
  equationOfStateSelectedAt := fun _ _ _ _ => True
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => True
  equationOfStateCalculatedAt := fun _ _ _ _ => False
  equilibriumMassCalculatedAt := fun _ _ _ _ => False
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => False
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => False
  modelScopeRetainedAt := fun _ _ _ => False

def setupWithoutEquationOfStateModel :=
  setupWithoutEquationOfStateContext.selectedModel

theorem selected_setup_does_not_supply_equation_of_state_calculation :
    setupWithoutEquationOfStateContext.EquilibriumLimitSetupAt
        setupWithoutEquationOfStateModel ∧
      ¬setupWithoutEquationOfStateModel.equationOfStateCalculatedAt
        setupWithoutEquationOfStateModel.equationOfState
          setupWithoutEquationOfStateModel.matter
            setupWithoutEquationOfStateModel.body
              setupWithoutEquationOfStateModel.regime :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, id⟩

def massCalculationWithoutLimitContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => True⟩
  physicalBody := fun _ => True
  coldDegeneracyPressureSupportAt := fun _ _ _ => True
  gravityDescriptionSelectedAt := fun _ _ _ => True
  equationOfStateSelectedAt := fun _ _ _ _ => True
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => True
  equationOfStateCalculatedAt := fun _ _ _ _ => True
  equilibriumMassCalculatedAt := fun _ _ _ _ => True
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => False
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => False
  modelScopeRetainedAt := fun _ _ _ => False

def massCalculationWithoutLimitModel :=
  massCalculationWithoutLimitContext.selectedModel

theorem equation_of_state_and_mass_calculation_do_not_supply_finite_limit :
    massCalculationWithoutLimitModel.equationOfStateCalculatedAt
        massCalculationWithoutLimitModel.equationOfState
          massCalculationWithoutLimitModel.matter
            massCalculationWithoutLimitModel.body
              massCalculationWithoutLimitModel.regime ∧
      massCalculationWithoutLimitModel.equilibriumMassCalculatedAt
          massCalculationWithoutLimitModel.construction
            massCalculationWithoutLimitModel.massLimit
              massCalculationWithoutLimitModel.body
                massCalculationWithoutLimitModel.regime ∧
        ¬massCalculationWithoutLimitModel.finiteEquilibriumMassLimitCalculatedAt
          massCalculationWithoutLimitModel.massLimit
            massCalculationWithoutLimitModel.body
              massCalculationWithoutLimitModel.regime :=
  ⟨trivial, trivial, id⟩

def finiteLimitWithoutInterpretationContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => True⟩
  physicalBody := fun _ => True
  coldDegeneracyPressureSupportAt := fun _ _ _ => True
  gravityDescriptionSelectedAt := fun _ _ _ => True
  equationOfStateSelectedAt := fun _ _ _ _ => True
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => True
  equationOfStateCalculatedAt := fun _ _ _ _ => True
  equilibriumMassCalculatedAt := fun _ _ _ _ => True
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => True
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => False
  modelScopeRetainedAt := fun _ _ _ => True

def finiteLimitWithoutInterpretationModel :=
  finiteLimitWithoutInterpretationContext.selectedModel

theorem finite_mass_scale_does_not_supply_maximum_equilibrium_interpretation :
    finiteLimitWithoutInterpretationModel.finiteEquilibriumMassLimitCalculatedAt
        finiteLimitWithoutInterpretationModel.massLimit
          finiteLimitWithoutInterpretationModel.body
            finiteLimitWithoutInterpretationModel.regime ∧
      ¬finiteLimitWithoutInterpretationModel.maximumEquilibriumMassInterpretedAt
        finiteLimitWithoutInterpretationModel.massLimit
          finiteLimitWithoutInterpretationModel.body
            finiteLimitWithoutInterpretationModel.regime :=
  ⟨trivial, id⟩

theorem completed_mass_calculations_do_not_supply_maximum_interpretation_bridge :
    finiteLimitWithoutInterpretationContext.EquilibriumLimitCalculationAt
        finiteLimitWithoutInterpretationModel ∧
      ¬(finiteLimitWithoutInterpretationContext
          |>.MaximumEquilibriumInterpretationBridgeAt
            finiteLimitWithoutInterpretationModel) := by
  constructor
  · intro _
    exact ⟨trivial, trivial, trivial, trivial⟩
  · intro bridge
    exact bridge ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      trivial trivial trivial

/--
A calculated finite mass scale with retained model scope is not yet the
selected maximum-equilibrium-mass phenomenon or its structural explanation
when the paper-local interpretation is absent.
-/
theorem
    finite_mass_scale_without_interpretation_does_not_realize_structural_explanation :
    finiteLimitWithoutInterpretationModel.finiteEquilibriumMassLimitCalculatedAt
        finiteLimitWithoutInterpretationModel.massLimit
          finiteLimitWithoutInterpretationModel.body
            finiteLimitWithoutInterpretationModel.regime ∧
      finiteLimitWithoutInterpretationModel.modelScopeRetainedAt
          finiteLimitWithoutInterpretationModel.massLimit
            finiteLimitWithoutInterpretationModel.body
              finiteLimitWithoutInterpretationModel.regime ∧
        ¬(finiteLimitWithoutInterpretationContext.toStructuralExplanationContext
          finiteLimitWithoutInterpretationModel).phenomenonObtains
            finiteLimitWithoutInterpretationModel
              (finiteLimitWithoutInterpretationModel
                |>.selectedModelScopedMaximumEquilibriumMassPhenomenon)
            finiteLimitWithoutInterpretationModel.regime ∧
          ¬(finiteLimitWithoutInterpretationContext
            |>.RouteStructuralMassLimitExplanationAt
              finiteLimitWithoutInterpretationModel) := by
  have noSelectedPhenomenon :
      ¬(finiteLimitWithoutInterpretationModel
        |>.SelectedModelScopedMaximumEquilibriumMassAt) := by
    intro selected
    exact selected.2.2
  have noPhenomenon :
      ¬(finiteLimitWithoutInterpretationContext.toStructuralExplanationContext
        finiteLimitWithoutInterpretationModel).phenomenonObtains
          finiteLimitWithoutInterpretationModel
            (finiteLimitWithoutInterpretationModel
              |>.selectedModelScopedMaximumEquilibriumMassPhenomenon)
          finiteLimitWithoutInterpretationModel.regime := by
    intro obtains
    exact noSelectedPhenomenon obtains.2.2.2
  have noExplanation :
      ¬(finiteLimitWithoutInterpretationContext
        |>.RouteStructuralMassLimitExplanationAt
          finiteLimitWithoutInterpretationModel) := by
    intro explanation
    exact noSelectedPhenomenon
      (finiteLimitWithoutInterpretationContext
        |>.structural_mass_limit_explanation_entails_selected_phenomenon
          explanation)
  exact ⟨trivial, trivial, noPhenomenon, noExplanation⟩

def completedContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => True⟩
  physicalBody := fun _ => True
  coldDegeneracyPressureSupportAt := fun _ _ _ => True
  gravityDescriptionSelectedAt := fun _ _ _ => True
  equationOfStateSelectedAt := fun _ _ _ _ => True
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => True
  equationOfStateCalculatedAt := fun _ _ _ _ => True
  equilibriumMassCalculatedAt := fun _ _ _ _ => True
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => True
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => True
  modelScopeRetainedAt := fun _ _ _ => True

def completedModel := completedContext.selectedModel

def maximumMassOutputsWithoutSetupContext :=
  { completedContext with validity := ⟨fun _ _ => False⟩ }

def maximumMassOutputsWithoutSetupModel :=
  maximumMassOutputsWithoutSetupContext.selectedModel

/--
Even a declared finite, scoped maximum-mass output does not explain itself
when the selected equilibrium setup is invalid.
-/
theorem maximum_mass_output_without_equilibrium_setup_does_not_explain_itself :
    (maximumMassOutputsWithoutSetupContext.toStructuralExplanationContext
      maximumMassOutputsWithoutSetupModel).phenomenonObtains
        maximumMassOutputsWithoutSetupModel
          (maximumMassOutputsWithoutSetupModel
            |>.selectedModelScopedMaximumEquilibriumMassPhenomenon)
        maximumMassOutputsWithoutSetupModel.regime ∧
      ¬(maximumMassOutputsWithoutSetupContext
        |>.EquilibriumMassLimitRouteApplicableAt
          maximumMassOutputsWithoutSetupModel) ∧
        ¬(maximumMassOutputsWithoutSetupContext
          |>.RouteStructuralMassLimitExplanationAt
            maximumMassOutputsWithoutSetupModel) := by
  have phenomenon :
      (maximumMassOutputsWithoutSetupContext.toStructuralExplanationContext
        maximumMassOutputsWithoutSetupModel).phenomenonObtains
          maximumMassOutputsWithoutSetupModel
            (maximumMassOutputsWithoutSetupModel
              |>.selectedModelScopedMaximumEquilibriumMassPhenomenon)
          maximumMassOutputsWithoutSetupModel.regime := by
    simp [toStructuralExplanationContext,
      SelfGravitatingMassLimitModel.SelectedModelScopedMaximumEquilibriumMassAt,
      maximumMassOutputsWithoutSetupContext,
      maximumMassOutputsWithoutSetupModel, completedContext, selectedModel,
      modelAt]
  have noRoute :
      ¬(maximumMassOutputsWithoutSetupContext
        |>.EquilibriumMassLimitRouteApplicableAt
          maximumMassOutputsWithoutSetupModel) := by
    intro route
    exact route.2.1.2.1
  have noExplanation :
      ¬(maximumMassOutputsWithoutSetupContext
        |>.RouteStructuralMassLimitExplanationAt
          maximumMassOutputsWithoutSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def completedRoute :
    completedContext.EquilibriumMassLimitRouteApplicableAt completedModel :=
  ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    fun _ => ⟨trivial, trivial, trivial, trivial⟩,
    fun _ _ _ _ => trivial⟩

def completedResult :
    completedContext.EstablishedSelfGravitatingEquilibriumMassLimitAt
      completedModel := by
  apply completedContext.applicable_route_establishes_self_gravitating_equilibrium_mass_limit
  exact completedRoute

inductive StellarBody where
  | whiteDwarf
  | neutronStar
  | excluded

inductive StellarMatter where
  | electronDegenerate
  | neutronDegenerate

inductive StellarGravity where
  | newtonian
  | relativistic

inductive StellarEquationOfState where
  | electronGas
  | neutronGas

inductive StellarConstruction where
  | chandrasekharHydrostatic
  | relativisticEquilibrium

inductive StellarMass where
  | chandrasekharLimit
  | oppenheimerVolkoffLimit

inductive StellarRegime where
  | whiteDwarfModel
  | neutronStarModel

def physicalStellarMassLimitContext :
    SelfGravitatingMassLimitContext
      StellarBody StellarMatter StellarGravity StellarEquationOfState
        StellarConstruction StellarMass StellarRegime where
  selectedBody := .whiteDwarf
  selectedMatter := .electronDegenerate
  selectedGravity := .newtonian
  selectedEquationOfState := .electronGas
  selectedConstruction := .chandrasekharHydrostatic
  selectedMassLimit := .chandrasekharLimit
  selectedRegime := .whiteDwarfModel
  validity.validAt
    | .whiteDwarf, .whiteDwarfModel => True
    | .neutronStar, .neutronStarModel => True
    | _, _ => False
  physicalBody
    | .whiteDwarf => True
    | .neutronStar => True
    | .excluded => False
  coldDegeneracyPressureSupportAt
    | .electronDegenerate, .whiteDwarf, .whiteDwarfModel => True
    | .neutronDegenerate, .neutronStar, .neutronStarModel => True
    | _, _, _ => False
  gravityDescriptionSelectedAt
    | .newtonian, .whiteDwarf, .whiteDwarfModel => True
    | .relativistic, .neutronStar, .neutronStarModel => True
    | _, _, _ => False
  equationOfStateSelectedAt
    | .electronGas, .electronDegenerate, .whiteDwarf, .whiteDwarfModel => True
    | .neutronGas, .neutronDegenerate, .neutronStar, .neutronStarModel => True
    | _, _, _, _ => False
  equilibriumConstructionSelectedAt
    | .chandrasekharHydrostatic, .newtonian, .electronGas,
        .whiteDwarf, .whiteDwarfModel => True
    | .relativisticEquilibrium, .relativistic, .neutronGas,
        .neutronStar, .neutronStarModel => True
    | _, _, _, _, _ => False
  equationOfStateCalculatedAt
    | .electronGas, .electronDegenerate, .whiteDwarf, .whiteDwarfModel => True
    | .neutronGas, .neutronDegenerate, .neutronStar, .neutronStarModel => True
    | _, _, _, _ => False
  equilibriumMassCalculatedAt
    | .chandrasekharHydrostatic, .chandrasekharLimit,
        .whiteDwarf, .whiteDwarfModel => True
    | .relativisticEquilibrium, .oppenheimerVolkoffLimit,
        .neutronStar, .neutronStarModel => True
    | _, _, _, _ => False
  finiteEquilibriumMassLimitCalculatedAt
    | .chandrasekharLimit, .whiteDwarf, .whiteDwarfModel => True
    | .oppenheimerVolkoffLimit, .neutronStar, .neutronStarModel => True
    | _, _, _ => False
  maximumEquilibriumMassInterpretedAt
    | .chandrasekharLimit, .whiteDwarf, .whiteDwarfModel => True
    | .oppenheimerVolkoffLimit, .neutronStar, .neutronStarModel => True
    | _, _, _ => False
  modelScopeRetainedAt
    | .chandrasekharLimit, .whiteDwarf, .whiteDwarfModel => True
    | .oppenheimerVolkoffLimit, .neutronStar, .neutronStarModel => True
    | _, _, _ => False

def physicalStellarMassLimitModel :=
  physicalStellarMassLimitContext.selectedModel

def stellarMassLimitWithoutEquationOfState :=
  { physicalStellarMassLimitContext with
      equationOfStateCalculatedAt :=
        fun
          | .neutronGas, .neutronDegenerate, .neutronStar,
              .neutronStarModel => True
          | _, _, _, _ => False }

def stellarMassLimitWithoutEquationOfStateModel :=
  stellarMassLimitWithoutEquationOfState.selectedModel

def stellarFiniteMassWithoutInterpretation :=
  { physicalStellarMassLimitContext with
      maximumEquilibriumMassInterpretedAt :=
        fun
          | .oppenheimerVolkoffLimit, .neutronStar, .neutronStarModel => True
          | _, _, _ => False }

def stellarFiniteMassWithoutInterpretationModel :=
  stellarFiniteMassWithoutInterpretation.selectedModel

def neutronStarMassLimitControl :
    SelfGravitatingMassLimitContext
      StellarBody StellarMatter StellarGravity StellarEquationOfState
        StellarConstruction StellarMass StellarRegime :=
  { physicalStellarMassLimitContext with
      selectedBody := .neutronStar
      selectedMatter := .neutronDegenerate
      selectedGravity := .relativistic
      selectedEquationOfState := .neutronGas
      selectedConstruction := .relativisticEquilibrium
      selectedMassLimit := .oppenheimerVolkoffLimit
      selectedRegime := .neutronStarModel }

def neutronStarMassLimitControlModel := neutronStarMassLimitControl.selectedModel

theorem stellar_mass_limits_distinguish_bodies_matter_gravity_and_scoped_controls :
    physicalStellarMassLimitModel.body ≠
        neutronStarMassLimitControlModel.body ∧
      physicalStellarMassLimitModel.matter ≠
          neutronStarMassLimitControlModel.matter ∧
        physicalStellarMassLimitModel.gravity ≠
            neutronStarMassLimitControlModel.gravity ∧
          physicalStellarMassLimitModel.massLimit ≠
              neutronStarMassLimitControlModel.massLimit ∧
            stellarMassLimitWithoutEquationOfState.EquilibriumLimitSetupAt
                stellarMassLimitWithoutEquationOfStateModel ∧
              ¬stellarMassLimitWithoutEquationOfStateModel.equationOfStateCalculatedAt
                    .electronGas .electronDegenerate .whiteDwarf
                      .whiteDwarfModel ∧
                stellarFiniteMassWithoutInterpretationModel.finiteEquilibriumMassLimitCalculatedAt
                      .chandrasekharLimit .whiteDwarf .whiteDwarfModel ∧
                  ¬stellarFiniteMassWithoutInterpretationModel.maximumEquilibriumMassInterpretedAt
                        .chandrasekharLimit .whiteDwarf .whiteDwarfModel ∧
                    physicalStellarMassLimitContext.EstablishedSelfGravitatingEquilibriumMassLimitAt
                          physicalStellarMassLimitModel ∧
                      neutronStarMassLimitControl.EstablishedSelfGravitatingEquilibriumMassLimitAt
                            neutronStarMassLimitControlModel := by
  simp [physicalStellarMassLimitModel, physicalStellarMassLimitContext,
    stellarMassLimitWithoutEquationOfState,
    stellarMassLimitWithoutEquationOfStateModel,
    stellarFiniteMassWithoutInterpretation,
    stellarFiniteMassWithoutInterpretationModel,
    neutronStarMassLimitControl, neutronStarMassLimitControlModel,
    SelfGravitatingMassLimitContext.EquilibriumLimitSetupAt,
    SelfGravitatingMassLimitContext.EstablishedSelfGravitatingEquilibriumMassLimitAt,
    SelfGravitatingMassLimitContext.SelectedMassLimitSemanticsAt,
    SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
    SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
    selectedModel, modelAt]

/--
A completed equilibrium mass limit and its full shared route do not
manufacture a paper-local derivation. Chandrasekhar and Oppenheimer--Volkoff
therefore remain source-distinct even when viewed through the same scoped
maximum-equilibrium-mass contract.
-/
theorem
    completed_mass_limit_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedSelfGravitatingEquilibriumMassLimitAt
        completedModel ∧
      completedContext.EquilibriumMassLimitRouteApplicableAt completedModel ∧
        ((completedContext.toSourceStructuralExplanationContext
            completedModel () (fun _ : Unit => False))
          |>.phenomenonObtains completedModel
            completedModel.selectedModelScopedMaximumEquilibriumMassPhenomenon
              completedModel.regime) ∧
          ¬(completedContext.SourceStructuralMassLimitExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have outputs : completedModel.SelectedModelScopedMaximumEquilibriumMassAt :=
    completedContext
      |>.applicable_route_establishes_selected_model_scoped_maximum_mass_phenomenon
        completedRoute
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedModelScopedMaximumEquilibriumMassPhenomenon
            completedModel.regime :=
    ⟨rfl, rfl, rfl, outputs⟩
  refine ⟨completedResult, completedRoute, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem
    completed_result_exhibits_nonvacuous_self_gravitating_equilibrium_mass_limit :
    completedModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt :=
  completedContext
    |>.established_mass_limit_exhibits_nonvacuous_self_gravitating_equilibrium_mass_limit
      completedResult

def allClaimsDeclaredTrue :
    SelfGravitatingMassLimitInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMassLimitModel := fun _ _ => True
  massLimitModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def noSetupContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => False⟩
  physicalBody := fun _ => False
  coldDegeneracyPressureSupportAt := fun _ _ _ => False
  gravityDescriptionSelectedAt := fun _ _ _ => False
  equationOfStateSelectedAt := fun _ _ _ _ => False
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => False
  equationOfStateCalculatedAt := fun _ _ _ _ => False
  equilibriumMassCalculatedAt := fun _ _ _ _ => False
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => False
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => False
  modelScopeRetainedAt := fun _ _ _ => False

def noSetupModel := noSetupContext.selectedModel

theorem
    implication_valued_calculation_and_interpretation_without_setup_do_not_establish_mass_limit :
    noSetupContext.EquilibriumLimitCalculationAt noSetupModel ∧
      noSetupContext.MaximumEquilibriumInterpretationBridgeAt noSetupModel ∧
        ¬noSetupModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt ∧
          ¬noSetupContext.EstablishedSelfGravitatingEquilibriumMassLimitAt
            noSetupModel := by
  have noSetup : ¬noSetupContext.EquilibriumLimitSetupAt noSetupModel := by
    intro setup
    exact setup.1
  have noDirect :
      ¬noSetupModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt := by
    intro direct
    exact noSetup direct.1
  exact
    ⟨(fun setup => False.elim (noSetup setup)),
      (fun setup => False.elim (noSetup setup)), noDirect,
      (fun established => noDirect established.2)⟩

def groundingWithoutRouteContext :
    SelfGravitatingMassLimitContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedBody := ()
  selectedMatter := ()
  selectedGravity := ()
  selectedEquationOfState := ()
  selectedConstruction := ()
  selectedMassLimit := ()
  selectedRegime := ()
  validity := ⟨fun _ _ => True⟩
  physicalBody := fun _ => True
  coldDegeneracyPressureSupportAt := fun _ _ _ => True
  gravityDescriptionSelectedAt := fun _ _ _ => True
  equationOfStateSelectedAt := fun _ _ _ _ => True
  equilibriumConstructionSelectedAt := fun _ _ _ _ _ => True
  equationOfStateCalculatedAt := fun _ _ _ _ => False
  equilibriumMassCalculatedAt := fun _ _ _ _ => False
  finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => False
  maximumEquilibriumMassInterpretedAt := fun _ _ _ => False
  modelScopeRetainedAt := fun _ _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  apply groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue (model := groundingWithoutRouteModel)
  · rfl
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_mass_limit_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.EquilibriumMassLimitRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem
    grounding_without_mass_limit_route_does_not_exhibit_nonvacuous_self_gravitating_equilibrium_mass_limit :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteModel
          |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt) ∧
        ¬(groundingWithoutRouteContext
          |>.EstablishedSelfGravitatingEquilibriumMassLimitAt
            groundingWithoutRouteModel) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  have noDirect :
      ¬(groundingWithoutRouteModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt) := by
    intro direct
    exact direct.2.1
  exact ⟨noDirect, fun established => noDirect established.2⟩

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_self_gravitating_equilibrium_mass_limit :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteModel
          |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt) ∧
        ¬(groundingWithoutRouteContext
          |>.EstablishedSelfGravitatingEquilibriumMassLimitAt
            groundingWithoutRouteModel) :=
  grounding_without_mass_limit_route_does_not_exhibit_nonvacuous_self_gravitating_equilibrium_mass_limit

def rejectingInterpretation :
    SelfGravitatingMassLimitInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMassLimitModel := fun _ _ => False
  massLimitModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_mass_limit_does_not_supply_grounding :
    completedContext.EstablishedSelfGravitatingEquilibriumMassLimitAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

theorem theory_and_world_claims_do_not_reconstruct_mass_limit_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim () groundingWithoutRouteModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬groundingWithoutRouteContext.EquilibriumMassLimitRouteApplicableAt
        groundingWithoutRouteModel := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact theory_model_grounding_does_not_supply_mass_limit_route.2

namespace ModelSensitivity

def sensitivityContext :
    SelfGravitatingMassLimitContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedBody := false
  selectedMatter := false
  selectedGravity := false
  selectedEquationOfState := false
  selectedConstruction := false
  selectedMassLimit := false
  selectedRegime := false
  validity := ⟨fun body regime => body = false ∧ regime = false⟩
  physicalBody := fun body => body = false
  coldDegeneracyPressureSupportAt := fun matter body regime =>
    matter = false ∧ body = false ∧ regime = false
  gravityDescriptionSelectedAt := fun gravity body regime =>
    gravity = false ∧ body = false ∧ regime = false
  equationOfStateSelectedAt := fun equation matter body regime =>
    equation = false ∧ matter = false ∧ body = false ∧ regime = false
  equilibriumConstructionSelectedAt :=
    fun construction gravity equation body regime =>
      construction = false ∧ gravity = false ∧ equation = false ∧
        body = false ∧ regime = false
  equationOfStateCalculatedAt := fun equation matter body regime =>
    equation = false ∧ matter = false ∧ body = false ∧ regime = false
  equilibriumMassCalculatedAt := fun construction mass body regime =>
    construction = false ∧ mass = false ∧ body = false ∧ regime = false
  finiteEquilibriumMassLimitCalculatedAt := fun mass body regime =>
    mass = false ∧ body = false ∧ regime = false
  maximumEquilibriumMassInterpretedAt := fun mass body regime =>
    mass = false ∧ body = false ∧ regime = false
  modelScopeRetainedAt := fun mass body regime =>
    mass = false ∧ body = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedBodyModel := { sensitivityModel with body := true }
def changedMatterModel := { sensitivityModel with matter := true }
def changedGravityModel := { sensitivityModel with gravity := true }
def changedEquationOfStateModel :=
  { sensitivityModel with equationOfState := true }
def changedConstructionModel := { sensitivityModel with construction := true }
def changedMassModel := { sensitivityModel with massLimit := true }
def changedRegimeModel := { sensitivityModel with regime := true }
theorem all_seven_selected_indices_are_observable :
    sensitivityContext.SelectedMassLimitSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedBodyModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedMatterModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedGravityModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt
        changedEquationOfStateModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt
        changedConstructionModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedMassModel) ∧
      ¬sensitivityContext.SelectedMassLimitSemanticsAt changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.body) selected
    simp [changedBodyModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.matter) selected
    simp [changedMatterModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.gravity) selected
    simp [changedGravityModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.equationOfState) selected
    simp [changedEquationOfStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.construction) selected
    simp [changedConstructionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.massLimit) selected
    simp [changedMassModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassLimitSemanticsAt at selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

/--
Every selected physical value occurs in a predicate used by the mass-limit
route, independently of exact-model equality.
-/
theorem selected_mass_limit_data_are_semantically_active :
    (sensitivityModel.physicalBody sensitivityModel.body ∧
      ¬changedBodyModel.physicalBody changedBodyModel.body) ∧
    (sensitivityModel.coldDegeneracyPressureSupportAt
        sensitivityModel.matter sensitivityModel.body sensitivityModel.regime ∧
      ¬changedMatterModel.coldDegeneracyPressureSupportAt
        changedMatterModel.matter changedMatterModel.body
          changedMatterModel.regime) ∧
    (sensitivityModel.gravityDescriptionSelectedAt
        sensitivityModel.gravity sensitivityModel.body sensitivityModel.regime ∧
      ¬changedGravityModel.gravityDescriptionSelectedAt
        changedGravityModel.gravity changedGravityModel.body
          changedGravityModel.regime) ∧
    (sensitivityModel.equationOfStateSelectedAt
        sensitivityModel.equationOfState sensitivityModel.matter
          sensitivityModel.body sensitivityModel.regime ∧
      ¬changedEquationOfStateModel.equationOfStateSelectedAt
        changedEquationOfStateModel.equationOfState
          changedEquationOfStateModel.matter changedEquationOfStateModel.body
            changedEquationOfStateModel.regime) ∧
    (sensitivityModel.equilibriumConstructionSelectedAt
        sensitivityModel.construction sensitivityModel.gravity
          sensitivityModel.equationOfState sensitivityModel.body
            sensitivityModel.regime ∧
      ¬changedConstructionModel.equilibriumConstructionSelectedAt
        changedConstructionModel.construction changedConstructionModel.gravity
          changedConstructionModel.equationOfState changedConstructionModel.body
            changedConstructionModel.regime) ∧
    (sensitivityModel.finiteEquilibriumMassLimitCalculatedAt
        sensitivityModel.massLimit sensitivityModel.body sensitivityModel.regime ∧
      ¬changedMassModel.finiteEquilibriumMassLimitCalculatedAt
        changedMassModel.massLimit changedMassModel.body changedMassModel.regime) ∧
    (sensitivityModel.validAt sensitivityModel.body sensitivityModel.regime ∧
      ¬changedRegimeModel.validAt
        changedRegimeModel.body changedRegimeModel.regime) := by
  simp [changedBodyModel, changedMatterModel, changedGravityModel,
    changedEquationOfStateModel, changedConstructionModel, changedMassModel,
    changedRegimeModel, sensitivityModel, sensitivityContext, selectedModel,
    modelAt]

def changedPhysicalBodyModel :=
  { sensitivityModel with physicalBody := fun _ => False }
def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedPressureSupportModel :=
  { sensitivityModel with
      coldDegeneracyPressureSupportAt := fun _ _ _ => False }
def changedGravitySelectionModel :=
  { sensitivityModel with gravityDescriptionSelectedAt := fun _ _ _ => False }
def changedEquationSelectionModel :=
  { sensitivityModel with equationOfStateSelectedAt := fun _ _ _ _ => False }
def changedConstructionSelectionModel :=
  { sensitivityModel with
      equilibriumConstructionSelectedAt := fun _ _ _ _ _ => False }
def changedEquationCalculationModel :=
  { sensitivityModel with
      equationOfStateCalculatedAt := fun _ _ _ _ => False }
def changedEquilibriumMassModel :=
  { sensitivityModel with
      equilibriumMassCalculatedAt := fun _ _ _ _ => False }
def changedFiniteLimitModel :=
  { sensitivityModel with
      finiteEquilibriumMassLimitCalculatedAt := fun _ _ _ => False }
def changedMaximumInterpretationModel :=
  { sensitivityModel with
      maximumEquilibriumMassInterpretedAt := fun _ _ _ => False }
def changedScopeModel :=
  { sensitivityModel with modelScopeRetainedAt := fun _ _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : SelfGravitatingMassLimitModel
      Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      SelfGravitatingMassLimitModel Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedMassLimitSemanticsAt changed := by
  intro selected
  unfold SelectedMassLimitSemanticsAt at selected
  apply changedFalse
  rw [selected]
  exact selectedTrue

theorem all_eleven_relation_families_are_observable :
    ¬sensitivityContext.SelectedMassLimitSemanticsAt
        changedPhysicalBodyModel ∧
      ¬sensitivityContext.SelectedMassLimitSemanticsAt
          changedValidityModel ∧
        ¬sensitivityContext.SelectedMassLimitSemanticsAt
            changedPressureSupportModel ∧
          ¬sensitivityContext.SelectedMassLimitSemanticsAt
              changedGravitySelectionModel ∧
            ¬sensitivityContext.SelectedMassLimitSemanticsAt
                changedEquationSelectionModel ∧
              ¬sensitivityContext.SelectedMassLimitSemanticsAt
                  changedConstructionSelectionModel ∧
                ¬sensitivityContext.SelectedMassLimitSemanticsAt
                    changedEquationCalculationModel ∧
                  ¬sensitivityContext.SelectedMassLimitSemanticsAt
                      changedEquilibriumMassModel ∧
                    ¬sensitivityContext.SelectedMassLimitSemanticsAt
                        changedFiniteLimitModel ∧
                      ¬sensitivityContext.SelectedMassLimitSemanticsAt
                          changedMaximumInterpretationModel ∧
                        ¬sensitivityContext.SelectedMassLimitSemanticsAt
                          changedScopeModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedPhysicalBodyModel (fun model => model.physicalBody false)
    · simp [changedPhysicalBodyModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPressureSupportModel
        (fun model => model.coldDegeneracyPressureSupportAt false false false)
    · simp [changedPressureSupportModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedGravitySelectionModel
        (fun model => model.gravityDescriptionSelectedAt false false false)
    · simp [changedGravitySelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEquationSelectionModel
        (fun model => model.equationOfStateSelectedAt
          false false false false)
    · simp [changedEquationSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedConstructionSelectionModel
        (fun model => model.equilibriumConstructionSelectedAt
          false false false false false)
    · simp [changedConstructionSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEquationCalculationModel
        (fun model => model.equationOfStateCalculatedAt
          false false false false)
    · simp [changedEquationCalculationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEquilibriumMassModel
        (fun model => model.equilibriumMassCalculatedAt
          false false false false)
    · simp [changedEquilibriumMassModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedFiniteLimitModel
        (fun model => model.finiteEquilibriumMassLimitCalculatedAt
          false false false)
    · simp [changedFiniteLimitModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMaximumInterpretationModel
        (fun model => model.maximumEquilibriumMassInterpretedAt
          false false false)
    · simp [changedMaximumInterpretationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedScopeModel
        (fun model => model.modelScopeRetainedAt false false false)
    · simp [changedScopeModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]

theorem all_eighteen_model_components_are_observable :
    (sensitivityContext.SelectedMassLimitSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedBodyModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedMatterModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedGravityModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt
        changedEquationOfStateModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt
        changedConstructionModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt changedMassModel) ∧
      ¬sensitivityContext.SelectedMassLimitSemanticsAt changedRegimeModel) ∧
      (¬sensitivityContext.SelectedMassLimitSemanticsAt
          changedPhysicalBodyModel ∧
        ¬sensitivityContext.SelectedMassLimitSemanticsAt
            changedValidityModel ∧
          ¬sensitivityContext.SelectedMassLimitSemanticsAt
              changedPressureSupportModel ∧
            ¬sensitivityContext.SelectedMassLimitSemanticsAt
                changedGravitySelectionModel ∧
              ¬sensitivityContext.SelectedMassLimitSemanticsAt
                  changedEquationSelectionModel ∧
                ¬sensitivityContext.SelectedMassLimitSemanticsAt
                    changedConstructionSelectionModel ∧
                  ¬sensitivityContext.SelectedMassLimitSemanticsAt
                      changedEquationCalculationModel ∧
                    ¬sensitivityContext.SelectedMassLimitSemanticsAt
                        changedEquilibriumMassModel ∧
                      ¬sensitivityContext.SelectedMassLimitSemanticsAt
                          changedFiniteLimitModel ∧
                        ¬sensitivityContext.SelectedMassLimitSemanticsAt
                            changedMaximumInterpretationModel ∧
                          ¬sensitivityContext.SelectedMassLimitSemanticsAt
                            changedScopeModel) :=
  ⟨all_seven_selected_indices_are_observable,
    all_eleven_relation_families_are_observable⟩

theorem
    sensitivity_model_exhibits_nonvacuous_mass_limit_result :
    sensitivityModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt := by
  simp [
    SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
    SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem
    all_seven_selected_indices_directly_change_nonvacuous_mass_limit_result :
    sensitivityModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt ∧
      (¬(changedBodyModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedMatterModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedGravityModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedEquationOfStateModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedConstructionModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedMassModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
        ¬(changedRegimeModel
          |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt) := by
  refine
    ⟨sensitivity_model_exhibits_nonvacuous_mass_limit_result,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
      SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
      changedBodyModel, changedMatterModel, changedGravityModel,
      changedEquationOfStateModel, changedConstructionModel, changedMassModel,
      changedRegimeModel, sensitivityModel, sensitivityContext, selectedModel,
      modelAt]

theorem
    all_eleven_relation_families_directly_change_nonvacuous_mass_limit_result :
    sensitivityModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt ∧
      (¬(changedPhysicalBodyModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedValidityModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedPressureSupportModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedGravitySelectionModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedEquationSelectionModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedConstructionSelectionModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedEquationCalculationModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedEquilibriumMassModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedFiniteLimitModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
      (¬(changedMaximumInterpretationModel
        |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt)) ∧
        ¬(changedScopeModel
          |>.NonvacuousSelfGravitatingEquilibriumMassLimitAt) := by
  refine
    ⟨sensitivity_model_exhibits_nonvacuous_mass_limit_result,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
      SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
      changedPhysicalBodyModel, changedValidityModel,
      changedPressureSupportModel, changedGravitySelectionModel,
      changedEquationSelectionModel, changedConstructionSelectionModel,
      changedEquationCalculationModel, changedEquilibriumMassModel,
      changedFiniteLimitModel, changedMaximumInterpretationModel,
      changedScopeModel, sensitivityModel, sensitivityContext, selectedModel,
      modelAt]

end ModelSensitivity

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalStellarMassSource where
  | chandrasekhar1931IdealWhiteDwarf
  | oppenheimerVolkoff1939IdealNeutronCore
deriving DecidableEq, Repr

inductive PhysicalStellarSupportMechanism where
  | relativisticElectronIndexThreePolytrope
  | relativisticColdNeutronTurningPoint
deriving DecidableEq, Repr

inductive PhysicalStellarEquilibriumBranch where
  | uniqueIndexThreeWhiteDwarf
  | lowDensityStableNeutronCore
  | condensedUnstableNeutronCore
  | noStaticSupercriticalNeutronCore
  | repulsivelyCorrectedNeutronCore
deriving DecidableEq, Repr

inductive PhysicalStellarMassScopeClaim where
  | compositionSpecificIdealWhiteDwarfMaximum
  | coldIdealNeutronStaticMaximum
  | modernCompositionAdjustedWhiteDwarfMaximum
  | realisticInteractingNeutronMaximum
  | compositionIndependentUniversalWhiteDwarfMaximum
  | equationOfStateIndependentNeutronMaximum
  | finiteTimeDynamicalCollapse
  | blackHoleOrHorizonFormation
  | uniformDensityWhiteDwarfModel
  | stableCondensedNeutronBranch
  | sourceReportsOnePointFourSolarMasses
deriving DecidableEq, Repr

structure PhysicalSourceStellarMassLimitReadout where
  source : PhysicalStellarMassSource
  mechanism : PhysicalStellarSupportMechanism
  model :
    SelfGravitatingMassLimitModel
      StellarBody StellarMatter StellarGravity StellarEquationOfState
        StellarConstruction StellarMass StellarRegime
  selectedBranch : PhysicalStellarEquilibriumBranch
  comparisonBranch : PhysicalStellarEquilibriumBranch
  supercriticalBranch : PhysicalStellarEquilibriumBranch
  molecularWeightValue : Real
  hydrogenAtomMassValue : Real
  ionElectronRatioValue : Real
  electronDensityThresholdValue : Real
  electronNumberDensityValue : Real
  compositionMassDensityValue : Real
  normalizedPolytropicDensityValue : Real
  degeneracyPressureValue : Real
  equationOfStateCoefficientValue : Real
  equationOfStateExponentValue : Real
  polytropicIndexValue : Nat
  centralDensityValue : Real
  meanDensityValue : Real
  reportedMassCoefficientValue : Real
  reportedMassGramsValue : Real
  solarMassReferenceGramsValue : Real
  exactMassInSolarUnitsValue : Real
  reportedMassInSolarUnitsValue : Real
  reportedSolarApproximationResidualValue : Real
  uniformDensityComparisonMassCoefficientValue : Real
  uniformDensityComparisonMassGramsValue : Real
  neutronEquationOfStateScaleValue : Real
  boundaryFermiParameterValue : Real
  boundaryEnergyDensityValue : Real
  boundaryPressureValue : Real
  regularInteriorRadiusValue : Real
  regularInteriorEnclosedMassValue : Real
  regularInteriorEnergyDensityValue : Real
  regularInteriorPressureValue : Real
  regularInteriorMassDerivativeValue : Real
  regularInteriorPressureDerivativeValue : Real
  centralEnclosedMassValue : Real
  exteriorMatchedMassValue : Real
  lowCentralParameterValue : Real
  turningCentralParameterValue : Real
  highCentralParameterValue : Real
  lowDensityBranchMassValue : Real
  numericalMaximumMassSolarValue : Real
  highDensityBranchMassValue : Real
  approximateMaximumMassSolarValue : Real
  maximumMassRoundingResidualValue : Real
  maximumMassRadiusKilometersValue : Real
  maximumRestMassSolarValue : Real
  maximumProperParticleNumberValue : Real
  maximumNeutronRestMassSolarValue : Real
  maximumBindingMassDeficitSolarValue : Real
  maximumBindingFractionApproximationToleranceValue : Real
  lowMassEquilibriumCount : Nat
  intermediateMassEquilibriumCount : Nat
  supercriticalEquilibriumCount : Nat
  lowDensityFreeEnergyCurvatureValue : Real
  condensedFreeEnergyCurvatureValue : Real
  nuclearDensityValue : Real
  criticalCentralDensityValue : Real
  idealNeutronPressureValue : Real
  repulsivelyCorrectedPressureValue : Real
  repulsivelyCorrectedMassBoundSolarValue : Real
  supercriticalMassSolarValue : Real
  fullyIonizedCompositionRetained : Bool
  ionElectronRatioQualitativelyNegligibleRetained : Bool
  coldDegeneracyRetained : Bool
  thermalPressureNeglected : Bool
  interparticleForcesNeglected : Bool
  relativisticElectronEquationOfStateRetained : Bool
  indexThreePolytropeRetained : Bool
  newtonianHydrostaticGravityRetained : Bool
  generalRelativisticHydrostaticsRetained : Bool
  uniformDensityApproximationRetained : Bool
  uniquePolytropicMassCalculated : Bool
  maximumMassInterpretationRetained : Bool
  quotedSolarMassIsApproximate : Bool
  modernTextbookMassSubstituted : Bool
  numericalCentralIntegrationRetained : Bool
  staticSurfaceZeroPressureRetained : Bool
  exteriorSchwarzschildMatchingRetained : Bool
  massTurningPointRetained : Bool
  fixedParticleNumberFreeEnergyRetained : Bool
  freeEnergyContinuityRetained : Bool
  lowDensityBranchStable : Bool
  condensedBranchStable : Bool
  aboveNuclearDensityQualificationRetained : Bool
  repulsiveMatterCorrectionConsidered : Bool
  exactRealisticMatterBoundEstablished : Bool
  noStaticEquilibriumAboveIdealBound : Bool
  finiteTimeCollapseEstablished : Bool
  horizonFormationEstablished : Bool
  dynamicalCollapseSimulationPerformed : Bool

noncomputable section

def physicalChandrasekhar1931WhiteDwarfReadout :
    PhysicalSourceStellarMassLimitReadout where
  source := .chandrasekhar1931IdealWhiteDwarf
  mechanism := .relativisticElectronIndexThreePolytrope
  model := physicalStellarMassLimitModel
  selectedBranch := .uniqueIndexThreeWhiteDwarf
  comparisonBranch := .lowDensityStableNeutronCore
  supercriticalBranch := .noStaticSupercriticalNeutronCore
  molecularWeightValue := (5 / 2 : Real)
  hydrogenAtomMassValue := 1 / (10 : Real) ^ 24
  ionElectronRatioValue := (1 / 10 : Real)
  electronDensityThresholdValue := 6 * (10 : Real) ^ 29
  electronNumberDensityValue := 7 * (10 : Real) ^ 29
  compositionMassDensityValue := 1925 * (10 : Real) ^ 3
  normalizedPolytropicDensityValue := 1
  degeneracyPressureValue := (3619 / 1000 : Real) * (10 : Real) ^ 14
  equationOfStateCoefficientValue := (3619 / 1000 : Real) * (10 : Real) ^ 14
  equationOfStateExponentValue := (4 / 3 : Real)
  polytropicIndexValue := 3
  centralDensityValue := 2
  meanDensityValue := 1
  reportedMassCoefficientValue := (1822 / 1000 : Real)
  reportedMassGramsValue := (1822 / 1000 : Real) * (10 : Real) ^ 33
  solarMassReferenceGramsValue := 2 * (10 : Real) ^ 33
  exactMassInSolarUnitsValue := (911 / 1000 : Real)
  reportedMassInSolarUnitsValue := (91 / 100 : Real)
  reportedSolarApproximationResidualValue := (1 / 1000 : Real)
  uniformDensityComparisonMassCoefficientValue := (22 / 10 : Real)
  uniformDensityComparisonMassGramsValue :=
    (22 / 10 : Real) * (10 : Real) ^ 33
  neutronEquationOfStateScaleValue := 0
  boundaryFermiParameterValue := 0
  boundaryEnergyDensityValue := 0
  boundaryPressureValue := 0
  regularInteriorRadiusValue := 0
  regularInteriorEnclosedMassValue := 0
  regularInteriorEnergyDensityValue := 0
  regularInteriorPressureValue := 0
  regularInteriorMassDerivativeValue := 0
  regularInteriorPressureDerivativeValue := 0
  centralEnclosedMassValue := 0
  exteriorMatchedMassValue := 0
  lowCentralParameterValue := 0
  turningCentralParameterValue := 0
  highCentralParameterValue := 0
  lowDensityBranchMassValue := 0
  numericalMaximumMassSolarValue := 0
  highDensityBranchMassValue := 0
  approximateMaximumMassSolarValue := 0
  maximumMassRoundingResidualValue := 0
  maximumMassRadiusKilometersValue := 0
  maximumRestMassSolarValue := 0
  maximumProperParticleNumberValue := 0
  maximumNeutronRestMassSolarValue := 0
  maximumBindingMassDeficitSolarValue := 0
  maximumBindingFractionApproximationToleranceValue := 0
  lowMassEquilibriumCount := 0
  intermediateMassEquilibriumCount := 0
  supercriticalEquilibriumCount := 0
  lowDensityFreeEnergyCurvatureValue := 0
  condensedFreeEnergyCurvatureValue := 0
  nuclearDensityValue := 0
  criticalCentralDensityValue := 0
  idealNeutronPressureValue := 0
  repulsivelyCorrectedPressureValue := 0
  repulsivelyCorrectedMassBoundSolarValue := 0
  supercriticalMassSolarValue := 0
  fullyIonizedCompositionRetained := true
  ionElectronRatioQualitativelyNegligibleRetained := true
  coldDegeneracyRetained := true
  thermalPressureNeglected := true
  interparticleForcesNeglected := true
  relativisticElectronEquationOfStateRetained := true
  indexThreePolytropeRetained := true
  newtonianHydrostaticGravityRetained := true
  generalRelativisticHydrostaticsRetained := false
  uniformDensityApproximationRetained := false
  uniquePolytropicMassCalculated := true
  maximumMassInterpretationRetained := true
  quotedSolarMassIsApproximate := true
  modernTextbookMassSubstituted := false
  numericalCentralIntegrationRetained := false
  staticSurfaceZeroPressureRetained := false
  exteriorSchwarzschildMatchingRetained := false
  massTurningPointRetained := false
  fixedParticleNumberFreeEnergyRetained := false
  freeEnergyContinuityRetained := false
  lowDensityBranchStable := false
  condensedBranchStable := false
  aboveNuclearDensityQualificationRetained := false
  repulsiveMatterCorrectionConsidered := false
  exactRealisticMatterBoundEstablished := false
  noStaticEquilibriumAboveIdealBound := false
  finiteTimeCollapseEstablished := false
  horizonFormationEstablished := false
  dynamicalCollapseSimulationPerformed := false

def physicalOppenheimerVolkoff1939NeutronCoreReadout :
    PhysicalSourceStellarMassLimitReadout :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    source := .oppenheimerVolkoff1939IdealNeutronCore
    mechanism := .relativisticColdNeutronTurningPoint
    model := neutronStarMassLimitControlModel
    selectedBranch := .lowDensityStableNeutronCore
    comparisonBranch := .condensedUnstableNeutronCore
    molecularWeightValue := 0
    hydrogenAtomMassValue := 0
    ionElectronRatioValue := 0
    electronDensityThresholdValue := 0
    electronNumberDensityValue := 0
    compositionMassDensityValue := 0
    normalizedPolytropicDensityValue := 0
    degeneracyPressureValue := 0
    equationOfStateCoefficientValue := 0
    equationOfStateExponentValue := 0
    polytropicIndexValue := 0
    reportedMassCoefficientValue := 0
    reportedMassGramsValue := 0
    solarMassReferenceGramsValue := 0
    exactMassInSolarUnitsValue := 0
    reportedMassInSolarUnitsValue := 0
    reportedSolarApproximationResidualValue := 0
    uniformDensityComparisonMassCoefficientValue := 0
    uniformDensityComparisonMassGramsValue := 0
    neutronEquationOfStateScaleValue := 1
    boundaryFermiParameterValue := 0
    boundaryEnergyDensityValue := 0
    boundaryPressureValue := 0
    regularInteriorRadiusValue := 3
    regularInteriorEnclosedMassValue := 1
    regularInteriorEnergyDensityValue := 1
    regularInteriorPressureValue := 1
    regularInteriorMassDerivativeValue :=
      4 * Real.pi * 1 * (3 : Real) ^ 2
    regularInteriorPressureDerivativeValue :=
      -(((1 : Real) + 1) / (3 * (3 - 2 * 1))) *
        (4 * Real.pi * 1 * (3 : Real) ^ 3 + 1)
    centralEnclosedMassValue := 0
    exteriorMatchedMassValue := 1
    lowCentralParameterValue := 1
    turningCentralParameterValue := 3
    highCentralParameterValue := 5
    lowDensityBranchMassValue := (3 / 10 : Real)
    numericalMaximumMassSolarValue := (71 / 100 : Real)
    highDensityBranchMassValue := (64 / 100 : Real)
    approximateMaximumMassSolarValue := (7 / 10 : Real)
    maximumMassRoundingResidualValue := (1 / 100 : Real)
    maximumMassRadiusKilometersValue := (95 / 10 : Real)
    maximumRestMassSolarValue := (781 / 1000 : Real)
    maximumProperParticleNumberValue := 781
    maximumNeutronRestMassSolarValue := (1 / 1000 : Real)
    maximumBindingMassDeficitSolarValue := (71 / 1000 : Real)
    maximumBindingFractionApproximationToleranceValue := (1 / 50 : Real)
    lowMassEquilibriumCount := 1
    intermediateMassEquilibriumCount := 2
    supercriticalEquilibriumCount := 0
    lowDensityFreeEnergyCurvatureValue := 1
    condensedFreeEnergyCurvatureValue := -1
    nuclearDensityValue := 2
    criticalCentralDensityValue := 3
    idealNeutronPressureValue := 1
    repulsivelyCorrectedPressureValue := 2
    repulsivelyCorrectedMassBoundSolarValue := 1
    supercriticalMassSolarValue := 1
    fullyIonizedCompositionRetained := false
    ionElectronRatioQualitativelyNegligibleRetained := false
    relativisticElectronEquationOfStateRetained := false
    indexThreePolytropeRetained := false
    newtonianHydrostaticGravityRetained := false
    generalRelativisticHydrostaticsRetained := true
    uniquePolytropicMassCalculated := false
    quotedSolarMassIsApproximate := false
    numericalCentralIntegrationRetained := true
    staticSurfaceZeroPressureRetained := true
    exteriorSchwarzschildMatchingRetained := true
    massTurningPointRetained := true
    fixedParticleNumberFreeEnergyRetained := true
    freeEnergyContinuityRetained := true
    lowDensityBranchStable := true
    condensedBranchStable := false
    aboveNuclearDensityQualificationRetained := true
    repulsiveMatterCorrectionConsidered := true
    noStaticEquilibriumAboveIdealBound := true }

def PhysicalChandrasekharCompositionAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  readout.source = .chandrasekhar1931IdealWhiteDwarf ∧
    readout.mechanism = .relativisticElectronIndexThreePolytrope ∧
      readout.model.NonvacuousSelfGravitatingEquilibriumMassLimitAt ∧
        readout.model.body = .whiteDwarf ∧
          readout.model.matter = .electronDegenerate ∧
            readout.model.gravity = .newtonian ∧
              readout.molecularWeightValue = (5 / 2 : Real) ∧
                0 < readout.ionElectronRatioValue ∧
                  readout.ionElectronRatioQualitativelyNegligibleRetained =
                      true ∧
                    0 < readout.hydrogenAtomMassValue ∧
                      readout.electronDensityThresholdValue =
                          6 * (10 : Real) ^ 29 ∧
                        readout.electronDensityThresholdValue <
                            readout.electronNumberDensityValue ∧
                          readout.electronNumberDensityValue =
                            readout.compositionMassDensityValue /
                              (readout.molecularWeightValue *
                                readout.hydrogenAtomMassValue *
                                  (1 + readout.ionElectronRatioValue)) ∧
                            readout.fullyIonizedCompositionRetained = true ∧
                              readout.coldDegeneracyRetained = true ∧
                                readout.thermalPressureNeglected = true

def PhysicalChandrasekharIndexThreePolytropeAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  PhysicalChandrasekharCompositionAt readout ∧
    readout.selectedBranch = .uniqueIndexThreeWhiteDwarf ∧
      readout.relativisticElectronEquationOfStateRetained = true ∧
        readout.equationOfStateExponentValue = (4 / 3 : Real) ∧
          readout.polytropicIndexValue = 3 ∧
            readout.equationOfStateExponentValue =
                1 + 1 / (readout.polytropicIndexValue : Real) ∧
              readout.equationOfStateCoefficientValue =
                  (3619 / 1000 : Real) * (10 : Real) ^ 14 ∧
                0 < readout.normalizedPolytropicDensityValue ∧
                  0 < readout.degeneracyPressureValue ∧
                    readout.degeneracyPressureValue ^ 3 =
                      readout.equationOfStateCoefficientValue ^ 3 *
                        readout.normalizedPolytropicDensityValue ^ 4 ∧
                      readout.indexThreePolytropeRetained = true ∧
                        readout.newtonianHydrostaticGravityRetained = true ∧
                          readout.generalRelativisticHydrostaticsRetained =
                              false ∧
                            readout.centralDensityValue ≠
                                readout.meanDensityValue ∧
                              readout.uniformDensityApproximationRetained =
                                  false ∧
                                readout.uniquePolytropicMassCalculated = true ∧
                                  readout.maximumMassInterpretationRetained =
                                    true

def PhysicalChandrasekharReportedMassAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  PhysicalChandrasekharIndexThreePolytropeAt readout ∧
    readout.reportedMassCoefficientValue = (1822 / 1000 : Real) ∧
      readout.reportedMassGramsValue =
          readout.reportedMassCoefficientValue * (10 : Real) ^ 33 ∧
        readout.solarMassReferenceGramsValue = 2 * (10 : Real) ^ 33 ∧
          readout.reportedMassGramsValue =
              readout.exactMassInSolarUnitsValue *
                readout.solarMassReferenceGramsValue ∧
            readout.reportedMassInSolarUnitsValue = (91 / 100 : Real) ∧
              readout.reportedSolarApproximationResidualValue =
                |readout.exactMassInSolarUnitsValue -
                  readout.reportedMassInSolarUnitsValue| ∧
                0 < readout.reportedSolarApproximationResidualValue ∧
                  readout.quotedSolarMassIsApproximate = true ∧
                    readout.reportedMassCoefficientValue <
                        readout.uniformDensityComparisonMassCoefficientValue ∧
                      readout.uniformDensityComparisonMassCoefficientValue =
                          (22 / 10 : Real) ∧
                        readout.uniformDensityComparisonMassGramsValue =
                          readout.uniformDensityComparisonMassCoefficientValue *
                            (10 : Real) ^ 33 ∧
                          readout.modernTextbookMassSubstituted = false ∧
                            readout.exactRealisticMatterBoundEstablished = false

def PhysicalOppenheimerVolkoffColdNeutronAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  readout.source = .oppenheimerVolkoff1939IdealNeutronCore ∧
    readout.mechanism = .relativisticColdNeutronTurningPoint ∧
      readout.model.NonvacuousSelfGravitatingEquilibriumMassLimitAt ∧
        readout.model.body = .neutronStar ∧
          readout.model.matter = .neutronDegenerate ∧
            readout.model.gravity = .relativistic ∧
              readout.coldDegeneracyRetained = true ∧
                readout.thermalPressureNeglected = true ∧
                  readout.interparticleForcesNeglected = true ∧
                    readout.generalRelativisticHydrostaticsRetained = true ∧
                      readout.newtonianHydrostaticGravityRetained = false ∧
                        0 < readout.neutronEquationOfStateScaleValue ∧
                          readout.boundaryFermiParameterValue = 0 ∧
                            readout.boundaryEnergyDensityValue =
                              readout.neutronEquationOfStateScaleValue *
                                (Real.sinh readout.boundaryFermiParameterValue -
                                  readout.boundaryFermiParameterValue) ∧
                              readout.boundaryPressureValue =
                                (readout.neutronEquationOfStateScaleValue / 3) *
                                  (Real.sinh
                                        readout.boundaryFermiParameterValue -
                                    8 * Real.sinh
                                        (readout.boundaryFermiParameterValue / 2) +
                                      3 * readout.boundaryFermiParameterValue) ∧
                                0 < readout.regularInteriorRadiusValue ∧
                                  0 < readout.regularInteriorPressureValue ∧
                                    2 * readout.regularInteriorEnclosedMassValue <
                                        readout.regularInteriorRadiusValue ∧
                                      readout.regularInteriorMassDerivativeValue =
                                        4 * Real.pi *
                                          readout.regularInteriorEnergyDensityValue *
                                            readout.regularInteriorRadiusValue ^ 2 ∧
                                        readout.regularInteriorPressureDerivativeValue =
                                          -((readout.regularInteriorPressureValue +
                                                readout.regularInteriorEnergyDensityValue) /
                                              (readout.regularInteriorRadiusValue *
                                                (readout.regularInteriorRadiusValue -
                                                  2 *
                                                    readout.regularInteriorEnclosedMassValue))) *
                                            (4 * Real.pi *
                                                readout.regularInteriorPressureValue *
                                                  readout.regularInteriorRadiusValue ^ 3 +
                                              readout.regularInteriorEnclosedMassValue) ∧
                                          readout.centralEnclosedMassValue = 0 ∧
                                            readout.boundaryPressureValue = 0 ∧
                                              readout.staticSurfaceZeroPressureRetained =
                                                  true ∧
                                                readout.exteriorMatchedMassValue =
                                                    readout.regularInteriorEnclosedMassValue ∧
                                                  readout.exteriorSchwarzschildMatchingRetained =
                                                    true

def PhysicalOppenheimerVolkoffBindingMassAccountingAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  0 < readout.numericalMaximumMassSolarValue ∧
    0 < readout.maximumProperParticleNumberValue ∧
      0 < readout.maximumNeutronRestMassSolarValue ∧
        readout.maximumRestMassSolarValue =
            readout.maximumProperParticleNumberValue *
              readout.maximumNeutronRestMassSolarValue ∧
          readout.maximumBindingMassDeficitSolarValue =
              readout.maximumRestMassSolarValue -
                readout.numericalMaximumMassSolarValue ∧
            0 < readout.maximumBindingMassDeficitSolarValue ∧
              0 < readout.maximumBindingFractionApproximationToleranceValue ∧
                readout.maximumBindingFractionApproximationToleranceValue <
                    (1 / 10 : Real) ∧
                  |readout.maximumBindingMassDeficitSolarValue /
                      readout.numericalMaximumMassSolarValue -
                        (1 / 10 : Real)| <
                    readout.maximumBindingFractionApproximationToleranceValue

def PhysicalOppenheimerVolkoffExactTenPercentMassExcessAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  readout.maximumRestMassSolarValue =
    (11 / 10 : Real) * readout.numericalMaximumMassSolarValue

def PhysicalOppenheimerVolkoffTurningPointAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  PhysicalOppenheimerVolkoffColdNeutronAt readout ∧
    readout.selectedBranch = .lowDensityStableNeutronCore ∧
      readout.comparisonBranch = .condensedUnstableNeutronCore ∧
        readout.lowCentralParameterValue <
            readout.turningCentralParameterValue ∧
          readout.turningCentralParameterValue <
              readout.highCentralParameterValue ∧
            readout.lowDensityBranchMassValue <
                readout.numericalMaximumMassSolarValue ∧
              readout.highDensityBranchMassValue <
                  readout.numericalMaximumMassSolarValue ∧
                readout.numericalMaximumMassSolarValue =
                    (71 / 100 : Real) ∧
                  readout.approximateMaximumMassSolarValue =
                      (7 / 10 : Real) ∧
                    readout.maximumMassRoundingResidualValue =
                      |readout.numericalMaximumMassSolarValue -
                        readout.approximateMaximumMassSolarValue| ∧
                      readout.maximumMassRadiusKilometersValue =
                          (95 / 10 : Real) ∧
                        PhysicalOppenheimerVolkoffBindingMassAccountingAt
                            readout ∧
                          readout.lowMassEquilibriumCount = 1 ∧
                            readout.intermediateMassEquilibriumCount = 2 ∧
                              readout.supercriticalEquilibriumCount = 0 ∧
                                0 < readout.lowDensityFreeEnergyCurvatureValue ∧
                                  readout.condensedFreeEnergyCurvatureValue < 0 ∧
                                    readout.massTurningPointRetained = true ∧
                                      readout.fixedParticleNumberFreeEnergyRetained =
                                          true ∧
                                        readout.freeEnergyContinuityRetained =
                                            true ∧
                                          readout.lowDensityBranchStable = true ∧
                                            readout.condensedBranchStable = false

def PhysicalOppenheimerVolkoffHighDensityScopeAt
    (readout : PhysicalSourceStellarMassLimitReadout) : Prop :=
  PhysicalOppenheimerVolkoffTurningPointAt readout ∧
    readout.nuclearDensityValue < readout.criticalCentralDensityValue ∧
      readout.aboveNuclearDensityQualificationRetained = true ∧
        readout.repulsiveMatterCorrectionConsidered = true ∧
          readout.idealNeutronPressureValue <
              readout.repulsivelyCorrectedPressureValue ∧
            readout.numericalMaximumMassSolarValue <
                readout.repulsivelyCorrectedMassBoundSolarValue ∧
              readout.exactRealisticMatterBoundEstablished = false ∧
                readout.numericalMaximumMassSolarValue <
                    readout.supercriticalMassSolarValue ∧
                  readout.noStaticEquilibriumAboveIdealBound = true ∧
                    readout.supercriticalBranch =
                        .noStaticSupercriticalNeutronCore ∧
                      readout.finiteTimeCollapseEstablished = false ∧
                        readout.horizonFormationEstablished = false ∧
                          readout.dynamicalCollapseSimulationPerformed = false

def physicalChandrasekharCompositionErasedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    molecularWeightValue := 2 }
def physicalChandrasekharIonRatioErasedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    ionElectronRatioValue := 0
    compositionMassDensityValue := 175 * (10 : Real) ^ 4 }
def physicalChandrasekharIonCorrectionDroppedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    compositionMassDensityValue := 175 * (10 : Real) ^ 4 }
def physicalChandrasekharIonApproximationErasedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    ionElectronRatioQualitativelyNegligibleRetained := false }
def physicalChandrasekharRelativisticThresholdErasedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    electronNumberDensityValue := 5 * (10 : Real) ^ 29 }
def physicalChandrasekharWrongPolytropicIndexControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    polytropicIndexValue := 2 }
def physicalChandrasekharNonrelativisticExponentControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    equationOfStateExponentValue := (5 / 3 : Real) }
def physicalChandrasekharUniformDensityClaimedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    uniformDensityApproximationRetained := true }
def physicalChandrasekharUpperLimitInterpretationErasedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    maximumMassInterpretationRetained := false }
def physicalChandrasekharTextbookMassSubstitutedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    reportedMassInSolarUnitsValue := (14 / 10 : Real) }
def physicalChandrasekharExactSolarConversionClaimedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    reportedSolarApproximationResidualValue := 0 }
def physicalChandrasekharUniformStonerMassConflatedControl :=
  { physicalChandrasekhar1931WhiteDwarfReadout with
    uniformDensityComparisonMassCoefficientValue := (1822 / 1000 : Real)
    uniformDensityComparisonMassGramsValue :=
      (1822 / 1000 : Real) * (10 : Real) ^ 33 }
def physicalOppenheimerVolkoffNewtonianGravityControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    generalRelativisticHydrostaticsRetained := false }
def physicalOppenheimerVolkoffInteractingMatterConflatedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    interparticleForcesNeglected := false }
def physicalOppenheimerVolkoffCentralMassNonzeroControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    centralEnclosedMassValue := 1 }
def physicalOppenheimerVolkoffSurfacePressureNonzeroControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    boundaryPressureValue := 1 }
def physicalOppenheimerVolkoffHydrostaticPressureErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    regularInteriorPressureDerivativeValue := 0 }
def physicalOppenheimerVolkoffMassDerivativeErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    regularInteriorMassDerivativeValue := 0 }
def physicalOppenheimerVolkoffTurningPointErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    highDensityBranchMassValue := (71 / 100 : Real) }
def physicalOppenheimerVolkoffTableAndRoundedMassConflatedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    numericalMaximumMassSolarValue := (7 / 10 : Real) }
def physicalOppenheimerVolkoffMaximumRadiusErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumMassRadiusKilometersValue := (7 / 10 : Real) }
def physicalOppenheimerVolkoffBaryonicMassConflatedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumRestMassSolarValue := (71 / 100 : Real) }
def physicalOppenheimerVolkoffApproximateNonexactBindingReadout :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumRestMassSolarValue := (78 / 100 : Real)
    maximumProperParticleNumberValue := 780
    maximumBindingMassDeficitSolarValue := (7 / 100 : Real) }
def physicalOppenheimerVolkoffParticleNumberErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumProperParticleNumberValue := 0 }
def physicalOppenheimerVolkoffNeutronRestMassErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumNeutronRestMassSolarValue := 0 }
def physicalOppenheimerVolkoffBindingDeficitErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumBindingMassDeficitSolarValue := 0 }
def physicalOppenheimerVolkoffApproximationToleranceErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    maximumBindingFractionApproximationToleranceValue := 0 }
def physicalOppenheimerVolkoffFreeEnergyContinuityErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    freeEnergyContinuityRetained := false }
def physicalOppenheimerVolkoffCondensedBranchStableControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    condensedBranchStable := true }
def physicalOppenheimerVolkoffCriticalNuclearScopeErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    criticalCentralDensityValue := 1 }
def physicalOppenheimerVolkoffRepulsiveCorrectionErasedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    repulsivelyCorrectedPressureValue := 1 }
def physicalOppenheimerVolkoffUniversalActualMatterLimitControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    exactRealisticMatterBoundEstablished := true }
def physicalOppenheimerVolkoffFiniteTimeCollapseClaimedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    finiteTimeCollapseEstablished := true }
def physicalOppenheimerVolkoffHorizonClaimedControl :=
  { physicalOppenheimerVolkoff1939NeutronCoreReadout with
    horizonFormationEstablished := true }

def physicalStellarMassPossibility :
    PossibilityStatusContext
      PhysicalStellarMassScopeClaim PhysicalStellarMassSource where
  consideredPossibleAt
    | .modernCompositionAdjustedWhiteDwarfMaximum,
        .chandrasekhar1931IdealWhiteDwarf => True
    | .realisticInteractingNeutronMaximum,
        .oppenheimerVolkoff1939IdealNeutronCore => True
    | .finiteTimeDynamicalCollapse,
        .oppenheimerVolkoff1939IdealNeutronCore => True
    | .blackHoleOrHorizonFormation,
        .oppenheimerVolkoff1939IdealNeutronCore => True
    | _, _ => False

def physicalStellarMassEstablishment :
    EstablishmentStatusContext
      PhysicalStellarMassScopeClaim PhysicalStellarMassSource where
  establishedAt
    | .compositionSpecificIdealWhiteDwarfMaximum,
        .chandrasekhar1931IdealWhiteDwarf => True
    | .coldIdealNeutronStaticMaximum,
        .oppenheimerVolkoff1939IdealNeutronCore => True
    | _, _ => False

theorem physical_chandrasekhar_ideal_white_dwarf_composition_is_nonvacuous :
    PhysicalChandrasekharCompositionAt
        physicalChandrasekhar1931WhiteDwarfReadout ∧
      physicalChandrasekhar1931WhiteDwarfReadout.molecularWeightValue =
        (5 / 2 : Real) := by
  norm_num [PhysicalChandrasekharCompositionAt,
    physicalChandrasekhar1931WhiteDwarfReadout,
    physicalStellarMassLimitModel, physicalStellarMassLimitContext,
    SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
    SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
    selectedModel, modelAt]
  rfl

/-- The source's qualitative neglect is not an exact zero-ratio substitution. -/
theorem chandrasekhar_exact_composition_retains_nonzero_ion_ratio_and_approximation :
    0 < physicalChandrasekhar1931WhiteDwarfReadout.ionElectronRatioValue ∧
      physicalChandrasekhar1931WhiteDwarfReadout.ionElectronRatioQualitativelyNegligibleRetained =
          true ∧
        physicalChandrasekhar1931WhiteDwarfReadout.electronNumberDensityValue =
          physicalChandrasekhar1931WhiteDwarfReadout.compositionMassDensityValue /
            (physicalChandrasekhar1931WhiteDwarfReadout.molecularWeightValue *
              physicalChandrasekhar1931WhiteDwarfReadout.hydrogenAtomMassValue *
                (1 + physicalChandrasekhar1931WhiteDwarfReadout.ionElectronRatioValue)) ∧
          ¬PhysicalChandrasekharCompositionAt
              physicalChandrasekharIonRatioErasedControl ∧
            ¬PhysicalChandrasekharCompositionAt
                physicalChandrasekharIonCorrectionDroppedControl ∧
              ¬PhysicalChandrasekharCompositionAt
                physicalChandrasekharIonApproximationErasedControl := by
  norm_num [PhysicalChandrasekharCompositionAt,
    physicalChandrasekhar1931WhiteDwarfReadout,
    physicalChandrasekharIonRatioErasedControl,
    physicalChandrasekharIonCorrectionDroppedControl,
    physicalChandrasekharIonApproximationErasedControl]
  rfl

theorem physical_chandrasekhar_index_three_polytrope_is_nonvacuous :
    PhysicalChandrasekharIndexThreePolytropeAt
        physicalChandrasekhar1931WhiteDwarfReadout ∧
      physicalChandrasekhar1931WhiteDwarfReadout.polytropicIndexValue =
        3 := by
  refine ⟨⟨physical_chandrasekhar_ideal_white_dwarf_composition_is_nonvacuous.1,
    ?_⟩, rfl⟩
  norm_num [physicalChandrasekhar1931WhiteDwarfReadout]
  change (0 : Real) < 361900000000000
  norm_num

theorem physical_chandrasekhar_published_ideal_mass_is_nonvacuous :
    PhysicalChandrasekharReportedMassAt
        physicalChandrasekhar1931WhiteDwarfReadout ∧
      physicalChandrasekhar1931WhiteDwarfReadout.reportedMassInSolarUnitsValue =
        (91 / 100 : Real) := by
  refine ⟨⟨physical_chandrasekhar_index_three_polytrope_is_nonvacuous.1,
    ?_⟩, rfl⟩
  norm_num [physicalChandrasekhar1931WhiteDwarfReadout]

theorem physical_oppenheimer_volkoff_relativistic_neutron_core_is_nonvacuous :
    PhysicalOppenheimerVolkoffColdNeutronAt
        physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.regularInteriorEnclosedMassValue = 1 := by
  norm_num [PhysicalOppenheimerVolkoffColdNeutronAt,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    neutronStarMassLimitControlModel, neutronStarMassLimitControl,
    physicalStellarMassLimitContext,
    SelfGravitatingMassLimitModel.NonvacuousSelfGravitatingEquilibriumMassLimitAt,
    SelfGravitatingMassLimitModel.EquilibriumLimitSetup,
    selectedModel, modelAt]
  exact Or.inl (by
    congr 1
    norm_num
    rfl)

theorem physical_oppenheimer_volkoff_numerical_turning_point_is_nonvacuous :
    PhysicalOppenheimerVolkoffTurningPointAt
        physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.numericalMaximumMassSolarValue = (71 / 100 : Real) := by
  refine
    ⟨⟨physical_oppenheimer_volkoff_relativistic_neutron_core_is_nonvacuous.1,
      ?_⟩, rfl⟩
  norm_num [physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    PhysicalOppenheimerVolkoffBindingMassAccountingAt]

theorem physical_oppenheimer_volkoff_high_density_scope_is_nonvacuous :
    PhysicalOppenheimerVolkoffHighDensityScopeAt
        physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumMassRadiusKilometersValue = (95 / 10 : Real) := by
  refine
    ⟨⟨physical_oppenheimer_volkoff_numerical_turning_point_is_nonvacuous.1,
      ?_⟩, rfl⟩
  norm_num [physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem chandrasekhar_relativistic_density_threshold_depends_on_composition :
    physicalChandrasekhar1931WhiteDwarfReadout.molecularWeightValue =
        (5 / 2 : Real) ∧
      physicalChandrasekhar1931WhiteDwarfReadout.electronDensityThresholdValue <
        physicalChandrasekhar1931WhiteDwarfReadout.electronNumberDensityValue ∧
        ¬PhysicalChandrasekharCompositionAt
          physicalChandrasekharCompositionErasedControl ∧
          ¬PhysicalChandrasekharCompositionAt
            physicalChandrasekharRelativisticThresholdErasedControl := by
  norm_num [PhysicalChandrasekharCompositionAt,
    physicalChandrasekharCompositionErasedControl,
    physicalChandrasekharRelativisticThresholdErasedControl,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem chandrasekhar_four_thirds_pressure_requires_index_three_polytrope :
    physicalChandrasekhar1931WhiteDwarfReadout.equationOfStateExponentValue =
        (4 / 3 : Real) ∧
      physicalChandrasekhar1931WhiteDwarfReadout.polytropicIndexValue = 3 ∧
        ¬PhysicalChandrasekharIndexThreePolytropeAt
          physicalChandrasekharWrongPolytropicIndexControl ∧
          ¬PhysicalChandrasekharIndexThreePolytropeAt
            physicalChandrasekharNonrelativisticExponentControl := by
  norm_num [PhysicalChandrasekharIndexThreePolytropeAt,
    physicalChandrasekharWrongPolytropicIndexControl,
    physicalChandrasekharNonrelativisticExponentControl,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem chandrasekhar_original_mass_is_point_nine_one_not_modern_textbook_mass :
    physicalChandrasekhar1931WhiteDwarfReadout.reportedMassInSolarUnitsValue =
        (91 / 100 : Real) ∧
      physicalChandrasekhar1931WhiteDwarfReadout.exactMassInSolarUnitsValue =
          (911 / 1000 : Real) ∧
        ¬PhysicalChandrasekharReportedMassAt
          physicalChandrasekharTextbookMassSubstitutedControl ∧
          ¬PhysicalChandrasekharReportedMassAt
            physicalChandrasekharExactSolarConversionClaimedControl := by
  norm_num [PhysicalChandrasekharReportedMassAt,
    physicalChandrasekharTextbookMassSubstitutedControl,
    physicalChandrasekharExactSolarConversionClaimedControl,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem chandrasekhar_polytropic_mass_does_not_validate_uniform_density :
    physicalChandrasekhar1931WhiteDwarfReadout.uniformDensityApproximationRetained = false ∧
      physicalChandrasekhar1931WhiteDwarfReadout.reportedMassCoefficientValue <
        physicalChandrasekhar1931WhiteDwarfReadout.uniformDensityComparisonMassCoefficientValue ∧
        ¬PhysicalChandrasekharIndexThreePolytropeAt
          physicalChandrasekharUniformDensityClaimedControl ∧
          ¬PhysicalChandrasekharReportedMassAt
            physicalChandrasekharUniformStonerMassConflatedControl := by
  norm_num [PhysicalChandrasekharIndexThreePolytropeAt,
    PhysicalChandrasekharReportedMassAt,
    physicalChandrasekharUniformDensityClaimedControl,
    physicalChandrasekharUniformStonerMassConflatedControl,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem chandrasekhar_unique_mass_needs_separate_maximum_interpretation :
    physicalChandrasekhar1931WhiteDwarfReadout.uniquePolytropicMassCalculated = true ∧
      physicalChandrasekhar1931WhiteDwarfReadout.maximumMassInterpretationRetained = true ∧
        ¬PhysicalChandrasekharIndexThreePolytropeAt
          physicalChandrasekharUpperLimitInterpretationErasedControl := by
  norm_num [PhysicalChandrasekharIndexThreePolytropeAt,
    physicalChandrasekharUpperLimitInterpretationErasedControl,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem oppenheimer_volkoff_requires_cold_noninteracting_relativistic_matter :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.generalRelativisticHydrostaticsRetained = true ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.interparticleForcesNeglected = true ∧
        ¬PhysicalOppenheimerVolkoffColdNeutronAt
          physicalOppenheimerVolkoffNewtonianGravityControl ∧
          ¬PhysicalOppenheimerVolkoffColdNeutronAt
            physicalOppenheimerVolkoffInteractingMatterConflatedControl := by
  norm_num [PhysicalOppenheimerVolkoffColdNeutronAt,
    physicalOppenheimerVolkoffNewtonianGravityControl,
    physicalOppenheimerVolkoffInteractingMatterConflatedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem oppenheimer_volkoff_coupled_mass_and_pressure_equations_are_independent :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.regularInteriorMassDerivativeValue =
      4 * Real.pi *
        physicalOppenheimerVolkoff1939NeutronCoreReadout.regularInteriorEnergyDensityValue *
          physicalOppenheimerVolkoff1939NeutronCoreReadout.regularInteriorRadiusValue ^ 2 ∧
      ¬PhysicalOppenheimerVolkoffColdNeutronAt
          physicalOppenheimerVolkoffMassDerivativeErasedControl ∧
        ¬PhysicalOppenheimerVolkoffColdNeutronAt
          physicalOppenheimerVolkoffHydrostaticPressureErasedControl := by
  norm_num [PhysicalOppenheimerVolkoffColdNeutronAt,
    physicalOppenheimerVolkoffMassDerivativeErasedControl,
    physicalOppenheimerVolkoffHydrostaticPressureErasedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]
  intro _ _ _ _
  constructor
  · exact (one_ne_zero : (1 : Real) ≠ 0)
  · have positive : 0 < 4 * Real.pi * 27 + 1 := by
      nlinarith [Real.pi_pos]
    exact ne_of_gt positive

theorem oppenheimer_volkoff_regular_center_and_zero_pressure_surface_are_distinct :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.centralEnclosedMassValue = 0 ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.boundaryPressureValue =
          0 ∧
        ¬PhysicalOppenheimerVolkoffColdNeutronAt
          physicalOppenheimerVolkoffCentralMassNonzeroControl ∧
          ¬PhysicalOppenheimerVolkoffColdNeutronAt
            physicalOppenheimerVolkoffSurfacePressureNonzeroControl := by
  norm_num [PhysicalOppenheimerVolkoffColdNeutronAt,
    physicalOppenheimerVolkoffCentralMassNonzeroControl,
    physicalOppenheimerVolkoffSurfacePressureNonzeroControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem oppenheimer_volkoff_table_mass_and_rounded_prose_are_distinct :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.numericalMaximumMassSolarValue = (71 / 100 : Real) ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.approximateMaximumMassSolarValue = (7 / 10 : Real) ∧
        physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumMassRoundingResidualValue = (1 / 100 : Real) ∧
          ¬PhysicalOppenheimerVolkoffTurningPointAt
            physicalOppenheimerVolkoffTableAndRoundedMassConflatedControl := by
  norm_num [PhysicalOppenheimerVolkoffTurningPointAt,
    physicalOppenheimerVolkoffTableAndRoundedMassConflatedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    PhysicalOppenheimerVolkoffBindingMassAccountingAt]

theorem oppenheimer_volkoff_maximum_radius_and_baryonic_mass_are_retained :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumMassRadiusKilometersValue = (95 / 10 : Real) ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumRestMassSolarValue = (781 / 1000 : Real) ∧
        ¬PhysicalOppenheimerVolkoffTurningPointAt
          physicalOppenheimerVolkoffMaximumRadiusErasedControl ∧
          ¬PhysicalOppenheimerVolkoffTurningPointAt
            physicalOppenheimerVolkoffBaryonicMassConflatedControl := by
  norm_num [PhysicalOppenheimerVolkoffTurningPointAt,
    physicalOppenheimerVolkoffMaximumRadiusErasedControl,
    physicalOppenheimerVolkoffBaryonicMassConflatedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    PhysicalOppenheimerVolkoffBindingMassAccountingAt]

theorem oppenheimer_volkoff_binding_excess_is_approximate_not_exact :
    PhysicalOppenheimerVolkoffTurningPointAt
        physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
      PhysicalOppenheimerVolkoffTurningPointAt
          physicalOppenheimerVolkoffApproximateNonexactBindingReadout ∧
        PhysicalOppenheimerVolkoffExactTenPercentMassExcessAt
            physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
          ¬PhysicalOppenheimerVolkoffExactTenPercentMassExcessAt
              physicalOppenheimerVolkoffApproximateNonexactBindingReadout ∧
            physicalOppenheimerVolkoffApproximateNonexactBindingReadout.numericalMaximumMassSolarValue =
              physicalOppenheimerVolkoff1939NeutronCoreReadout.numericalMaximumMassSolarValue ∧
              0 < physicalOppenheimerVolkoffApproximateNonexactBindingReadout.maximumBindingMassDeficitSolarValue := by
  have baseline :=
    physical_oppenheimer_volkoff_numerical_turning_point_is_nonvacuous.1
  refine ⟨baseline, ?_, ?_, ?_, ?_, ?_⟩
  · change PhysicalOppenheimerVolkoffColdNeutronAt
          physicalOppenheimerVolkoffApproximateNonexactBindingReadout ∧ _
    refine ⟨?_, ?_⟩
    · simpa [PhysicalOppenheimerVolkoffColdNeutronAt,
        physicalOppenheimerVolkoffApproximateNonexactBindingReadout,
        physicalOppenheimerVolkoff1939NeutronCoreReadout,
        physicalChandrasekhar1931WhiteDwarfReadout] using
        physical_oppenheimer_volkoff_relativistic_neutron_core_is_nonvacuous.1
    · norm_num [physicalOppenheimerVolkoffApproximateNonexactBindingReadout,
        physicalOppenheimerVolkoff1939NeutronCoreReadout,
        physicalChandrasekhar1931WhiteDwarfReadout,
        PhysicalOppenheimerVolkoffBindingMassAccountingAt]
  · norm_num [PhysicalOppenheimerVolkoffExactTenPercentMassExcessAt,
      physicalOppenheimerVolkoff1939NeutronCoreReadout,
      physicalChandrasekhar1931WhiteDwarfReadout]
  · norm_num [PhysicalOppenheimerVolkoffExactTenPercentMassExcessAt,
      physicalOppenheimerVolkoffApproximateNonexactBindingReadout,
      physicalOppenheimerVolkoff1939NeutronCoreReadout,
      physicalChandrasekhar1931WhiteDwarfReadout]
  · rfl
  · norm_num [physicalOppenheimerVolkoffApproximateNonexactBindingReadout]

theorem oppenheimer_volkoff_particle_number_rest_mass_and_binding_are_independent :
    PhysicalOppenheimerVolkoffBindingMassAccountingAt
        physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
      ¬PhysicalOppenheimerVolkoffBindingMassAccountingAt
          physicalOppenheimerVolkoffParticleNumberErasedControl ∧
        ¬PhysicalOppenheimerVolkoffBindingMassAccountingAt
            physicalOppenheimerVolkoffNeutronRestMassErasedControl ∧
          ¬PhysicalOppenheimerVolkoffBindingMassAccountingAt
              physicalOppenheimerVolkoffBindingDeficitErasedControl ∧
            ¬PhysicalOppenheimerVolkoffBindingMassAccountingAt
              physicalOppenheimerVolkoffApproximationToleranceErasedControl := by
  norm_num [PhysicalOppenheimerVolkoffBindingMassAccountingAt,
    physicalOppenheimerVolkoffParticleNumberErasedControl,
    physicalOppenheimerVolkoffNeutronRestMassErasedControl,
    physicalOppenheimerVolkoffBindingDeficitErasedControl,
    physicalOppenheimerVolkoffApproximationToleranceErasedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem oppenheimer_volkoff_turning_point_keeps_one_two_and_zero_static_branches :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.lowMassEquilibriumCount = 1 ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.intermediateMassEquilibriumCount = 2 ∧
        physicalOppenheimerVolkoff1939NeutronCoreReadout.supercriticalEquilibriumCount = 0 ∧
          ¬PhysicalOppenheimerVolkoffTurningPointAt
            physicalOppenheimerVolkoffTurningPointErasedControl := by
  norm_num [PhysicalOppenheimerVolkoffTurningPointAt,
    physicalOppenheimerVolkoffTurningPointErasedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    PhysicalOppenheimerVolkoffBindingMassAccountingAt]

theorem oppenheimer_volkoff_free_energy_stability_needs_continuity :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.lowDensityBranchStable = true ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.condensedBranchStable = false ∧
        ¬PhysicalOppenheimerVolkoffTurningPointAt
          physicalOppenheimerVolkoffFreeEnergyContinuityErasedControl ∧
          ¬PhysicalOppenheimerVolkoffTurningPointAt
            physicalOppenheimerVolkoffCondensedBranchStableControl := by
  norm_num [PhysicalOppenheimerVolkoffTurningPointAt,
    physicalOppenheimerVolkoffFreeEnergyContinuityErasedControl,
    physicalOppenheimerVolkoffCondensedBranchStableControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout,
    PhysicalOppenheimerVolkoffBindingMassAccountingAt]

theorem oppenheimer_volkoff_above_nuclear_density_requires_scope_qualification :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.nuclearDensityValue <
        physicalOppenheimerVolkoff1939NeutronCoreReadout.criticalCentralDensityValue ∧
      ¬PhysicalOppenheimerVolkoffHighDensityScopeAt
          physicalOppenheimerVolkoffCriticalNuclearScopeErasedControl ∧
        ¬PhysicalOppenheimerVolkoffHighDensityScopeAt
          physicalOppenheimerVolkoffRepulsiveCorrectionErasedControl ∧
          ¬PhysicalOppenheimerVolkoffHighDensityScopeAt
            physicalOppenheimerVolkoffUniversalActualMatterLimitControl := by
  norm_num [PhysicalOppenheimerVolkoffHighDensityScopeAt,
    physicalOppenheimerVolkoffCriticalNuclearScopeErasedControl,
    physicalOppenheimerVolkoffRepulsiveCorrectionErasedControl,
    physicalOppenheimerVolkoffUniversalActualMatterLimitControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem oppenheimer_volkoff_no_static_solution_does_not_prove_horizon :
    physicalOppenheimerVolkoff1939NeutronCoreReadout.noStaticEquilibriumAboveIdealBound = true ∧
      physicalOppenheimerVolkoff1939NeutronCoreReadout.finiteTimeCollapseEstablished = false ∧
        physicalOppenheimerVolkoff1939NeutronCoreReadout.horizonFormationEstablished = false ∧
          ¬PhysicalOppenheimerVolkoffHighDensityScopeAt
            physicalOppenheimerVolkoffFiniteTimeCollapseClaimedControl ∧
            ¬PhysicalOppenheimerVolkoffHighDensityScopeAt
              physicalOppenheimerVolkoffHorizonClaimedControl := by
  norm_num [PhysicalOppenheimerVolkoffHighDensityScopeAt,
    physicalOppenheimerVolkoffFiniteTimeCollapseClaimedControl,
    physicalOppenheimerVolkoffHorizonClaimedControl,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalChandrasekhar1931WhiteDwarfReadout]

theorem electron_polytrope_and_relativistic_neutron_turning_point_are_distinct :
    physicalChandrasekhar1931WhiteDwarfReadout.source ≠
        physicalOppenheimerVolkoff1939NeutronCoreReadout.source ∧
      physicalChandrasekhar1931WhiteDwarfReadout.mechanism ≠
          physicalOppenheimerVolkoff1939NeutronCoreReadout.mechanism ∧
        physicalChandrasekhar1931WhiteDwarfReadout.model.body ≠
            physicalOppenheimerVolkoff1939NeutronCoreReadout.model.body ∧
          physicalChandrasekhar1931WhiteDwarfReadout.model.gravity ≠
            physicalOppenheimerVolkoff1939NeutronCoreReadout.model.gravity := by
  simp [physicalChandrasekhar1931WhiteDwarfReadout,
    physicalOppenheimerVolkoff1939NeutronCoreReadout,
    physicalStellarMassLimitModel, neutronStarMassLimitControlModel,
    neutronStarMassLimitControl, physicalStellarMassLimitContext,
    selectedModel, modelAt]

theorem stellar_mass_source_overclaims_remain_epistemically_open :
    physicalStellarMassPossibility.TentativeAt physicalStellarMassEstablishment
        .modernCompositionAdjustedWhiteDwarfMaximum
          .chandrasekhar1931IdealWhiteDwarf ∧
      physicalStellarMassPossibility.TentativeAt
          physicalStellarMassEstablishment
          .realisticInteractingNeutronMaximum
            .oppenheimerVolkoff1939IdealNeutronCore ∧
        physicalStellarMassPossibility.TentativeAt
            physicalStellarMassEstablishment
            .finiteTimeDynamicalCollapse
              .oppenheimerVolkoff1939IdealNeutronCore ∧
          physicalStellarMassPossibility.TentativeAt
              physicalStellarMassEstablishment
              .blackHoleOrHorizonFormation
                .oppenheimerVolkoff1939IdealNeutronCore ∧
            ¬physicalStellarMassEstablishment.establishedAt
                .sourceReportsOnePointFourSolarMasses
                  .chandrasekhar1931IdealWhiteDwarf ∧
              ¬physicalStellarMassEstablishment.establishedAt
                  .equationOfStateIndependentNeutronMaximum
                    .oppenheimerVolkoff1939IdealNeutronCore := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalStellarMassPossibility, physicalStellarMassEstablishment]

theorem
    stellar_sources_distinguish_composition_polytropes_relativistic_turning_points_and_scope :
    PhysicalChandrasekharReportedMassAt
        physicalChandrasekhar1931WhiteDwarfReadout ∧
      PhysicalOppenheimerVolkoffHighDensityScopeAt
          physicalOppenheimerVolkoff1939NeutronCoreReadout ∧
        physicalChandrasekhar1931WhiteDwarfReadout.reportedMassInSolarUnitsValue = (91 / 100 : Real) ∧
          physicalOppenheimerVolkoff1939NeutronCoreReadout.numericalMaximumMassSolarValue = (71 / 100 : Real) ∧
            physicalOppenheimerVolkoff1939NeutronCoreReadout.maximumMassRadiusKilometersValue = (95 / 10 : Real) ∧
              physicalOppenheimerVolkoff1939NeutronCoreReadout.condensedBranchStable = false ∧
                physicalStellarMassPossibility.TentativeAt
                    physicalStellarMassEstablishment
                    .realisticInteractingNeutronMaximum
                      .oppenheimerVolkoff1939IdealNeutronCore ∧
                  ¬physicalStellarMassEstablishment.establishedAt
                      .blackHoleOrHorizonFormation
                        .oppenheimerVolkoff1939IdealNeutronCore := by
  exact
    ⟨physical_chandrasekhar_published_ideal_mass_is_nonvacuous.1,
      physical_oppenheimer_volkoff_high_density_scope_is_nonvacuous.1,
      physical_chandrasekhar_published_ideal_mass_is_nonvacuous.2,
      physical_oppenheimer_volkoff_numerical_turning_point_is_nonvacuous.2,
      physical_oppenheimer_volkoff_high_density_scope_is_nonvacuous.2,
      oppenheimer_volkoff_free_energy_stability_needs_continuity.2.1,
      stellar_mass_source_overclaims_remain_epistemically_open.2.1,
      by simp [physicalStellarMassEstablishment]⟩

end

end Countermodels

end SelfGravitatingMassLimitContext

end PhysicsLogic.Framework
