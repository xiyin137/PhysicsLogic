import PhysicsLogic.Framework.TrappedSurfaceStability
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Trapped-Surface Null Incompleteness

Penrose 1965 derives, and Hawking 1965 explicitly reuses, the same narrow
global general-relativistic inference. In a declared spacetime regime, retain a
regular time-oriented spacetime, a noncompact Cauchy hypersurface, and the
null energy condition. A paper-local calculation supplies a closed trapped
surface in a selected time direction. Under the temporary assumption of null
completeness in that direction, focusing and causal-boundary calculations
make the corresponding boundary compact. A separate global-topology result
then contradicts the noncompact Cauchy structure, so null completeness in the
selected direction is impossible.

Both papers separately construct the selected trapped surface through the
lower `TrappedSurfaceStability` route. This module therefore exposes a
conditional composition: an established stability result supplies the target
trapped-surface setup only through a paper-local admissibility bridge. The
global setup and every reductio calculation remain separate inputs.

The module does not define a Lorentzian manifold, curvature, Einstein's
equations, an energy tensor, a Cauchy surface, a trapped surface, affine
parameter, a caustic, a singular point, a black hole, or cosmic censorship.
Those meanings and all geometric calculations remain paper-local. In
particular, null geodesic incompleteness is not identified definitionally
with curvature divergence or with the existence of a black hole.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uConfiguration uSpacetime uHypersurface uSurface uBoundary
  uDirection uRegime uTheory uWorld uDerivation

/--
The proof-free global-causal structure selected by one trapped-surface
reductio. It contains no regularity, trapping, focusing, compactness,
topology, or incompleteness proof.
-/
structure TrappedSurfaceReductioConstraint
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  description : Description
  spacetime : Spacetime
  cauchy : Hypersurface
  surface : Surface
  boundary : Boundary
  direction : Direction
  regime : Regime

/--
The directional null-incompleteness phenomenon. The explanatory Cauchy
hypersurface, trapped surface, and causal boundary are deliberately absent
from this type.
-/
structure DirectionalNullIncompletenessPhenomenon
    (Spacetime : Type uSpacetime)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  spacetime : Spacetime
  direction : Direction
  regime : Regime

/--
The proof-free model retains all seven selected physical indices and all
twelve relation families consumed by the reductio. It carries no proof of
regularity, trapping, focusing, topology, theory use, physical
representation, or incompleteness.
-/
structure TrappedSurfaceIncompletenessCalculationModel
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  description : Description
  spacetime : Spacetime
  cauchy : Hypersurface
  surface : Surface
  boundary : Boundary
  direction : Direction
  regime : Regime
  validity : ValidityContext Description Regime
  nonsingularLorentzian : Spacetime → Regime → Prop
  timeOriented : Spacetime → Regime → Prop
  cauchyHypersurfaceIn : Hypersurface → Spacetime → Regime → Prop
  hypersurfaceNoncompact : Hypersurface → Prop
  nullEnergyCondition : Spacetime → Regime → Prop
  closedSpacelikeSurfaceIn : Surface → Spacetime → Regime → Prop
  trappedToward : Surface → Direction → Spacetime → Regime → Prop
  nullCompleteToward : Spacetime → Direction → Regime → Prop
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :
    Surface → Direction → Spacetime → Regime → Prop
  causalBoundaryOf :
    Boundary → Surface → Direction → Spacetime → Regime → Prop
  boundaryCompact : Boundary → Prop

/--
Proof-free source constraint for one paper-local trapped-surface derivation.
It retains the exact selected model, a typed source token, and a proposition-
valued realization relation, but no evidence that the source obtains and no
incompleteness output.
-/
structure TrappedSurfaceIncompletenessSourceConstraint
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    TrappedSurfaceIncompletenessCalculationModel
      Description Spacetime Hypersurface Surface Boundary Direction Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The gravitational theory using the selected reductio remains distinct from
the calculation itself.
-/
structure TrappedSurfaceIncompletenessTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    TrappedSurfaceIncompletenessCalculationModel
      Description Spacetime Hypersurface Surface Boundary Direction Regime

/--
The represented collapse or cosmological situation remains distinct from
both the theory and the selected reductio calculation.
-/
structure TrappedSurfaceIncompletenessWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  world : World
  model :
    TrappedSurfaceIncompletenessCalculationModel
      Description Spacetime Hypersurface Surface Boundary Direction Regime

/--
The exact shared logical content of the Penrose and Hawking routes. The last
claim is directional null geodesic incompleteness, not curvature divergence,
black-hole existence, or an undirected singularity claim.
-/
inductive TrappedSurfaceIncompletenessClaim where
  | selectedTrappedSurfaceIncompletenessSemantics
  | globalCausalSetup
  | trappedSurface
  | focusingUnderCompleteness
  | compactBoundaryUnderCompleteness
  | noncompactCauchyTopologyObstruction
  | directionalNullIncompleteness
  | nonvacuousDirectionalNullIncompleteness
deriving DecidableEq, Repr

/--
Paper-local interpretation of the selected reductio calculation.

The predicates are explicit bridges from the calculation to its containing
theory and represented physical situation. The shared framework does not
identify a formal spacetime model with either one.
-/
structure TrappedSurfaceIncompletenessInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  theoryUsesIncompletenessModel :
    Theory →
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime →
      Prop
  incompletenessModelRepresentsWorld :
    TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime →
      World → Prop
  theoryClaim :
    Theory →
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime →
      TrappedSurfaceIncompletenessClaim → Prop
  physicalClaim :
    World →
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime →
      TrappedSurfaceIncompletenessClaim → Prop

structure TrappedSurfaceIncompletenessContext
    (Description : Type uDescription)
    (Spacetime : Type uSpacetime)
    (Hypersurface : Type uHypersurface)
    (Surface : Type uSurface)
    (Boundary : Type uBoundary)
    (Direction : Type uDirection)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSpacetime : Spacetime
  selectedCauchy : Hypersurface
  selectedSurface : Surface
  selectedBoundary : Boundary
  selectedDirection : Direction
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  nonsingularLorentzian :
    Spacetime → Regime → Prop
  timeOriented :
    Spacetime → Regime → Prop
  cauchyHypersurfaceIn :
    Hypersurface → Spacetime → Regime → Prop
  hypersurfaceNoncompact :
    Hypersurface → Prop
  nullEnergyCondition :
    Spacetime → Regime → Prop
  closedSpacelikeSurfaceIn :
    Surface → Spacetime → Regime → Prop
  trappedToward :
    Surface → Direction → Spacetime → Regime → Prop
  nullCompleteToward :
    Spacetime → Direction → Regime → Prop
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :
    Surface → Direction → Spacetime → Regime → Prop
  causalBoundaryOf :
    Boundary → Surface → Direction → Spacetime → Regime → Prop
  boundaryCompact :
    Boundary → Prop

namespace TrappedSurfaceIncompletenessCalculationModel

variable
  {Description : Type uDescription}
  {Spacetime : Type uSpacetime}
  {Hypersurface : Type uHypersurface}
  {Surface : Type uSurface}
  {Boundary : Type uBoundary}
  {Direction : Type uDirection}
  {Regime : Type uRegime}

/-- The complete proof-free structure selected by one reductio model. -/
def selectedTrappedSurfaceReductioConstraint
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    TrappedSurfaceReductioConstraint
      Description Spacetime Hypersurface Surface Boundary Direction Regime where
  description := model.description
  spacetime := model.spacetime
  cauchy := model.cauchy
  surface := model.surface
  boundary := model.boundary
  direction := model.direction
  regime := model.regime

/-- Exact source constraint selected by one model and typed derivation. -/
def selectedTrappedSurfaceIncompletenessSourceConstraint
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    TrappedSurfaceIncompletenessSourceConstraint
      Description Spacetime Hypersurface Surface Boundary Direction Regime
        Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact directional phenomenon selected by one reductio model. -/
def selectedDirectionalNullIncompletenessPhenomenon
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    DirectionalNullIncompletenessPhenomenon Spacetime Direction Regime where
  spacetime := model.spacetime
  direction := model.direction
  regime := model.regime

/-- The direct directional phenomenon, with no singularity reinterpretation. -/
def DirectionalNullIncompletenessAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  ¬model.nullCompleteToward model.spacetime model.direction model.regime

end TrappedSurfaceIncompletenessCalculationModel

namespace TrappedSurfaceIncompletenessContext

variable
  {Description : Type uDescription}
  {Spacetime : Type uSpacetime}
  {Hypersurface : Type uHypersurface}
  {Surface : Type uSurface}
  {Boundary : Type uBoundary}
  {Direction : Type uDirection}
  {Regime : Type uRegime}
  (context :
    TrappedSurfaceIncompletenessContext
      Description Spacetime Hypersurface Surface Boundary Direction Regime)

def modelAt
    (description : Description)
    (spacetime : Spacetime)
    (cauchy : Hypersurface)
    (surface : Surface)
    (boundary : Boundary)
    (direction : Direction)
    (regime : Regime) :
    TrappedSurfaceIncompletenessCalculationModel
      Description Spacetime Hypersurface Surface Boundary Direction Regime where
  description := description
  spacetime := spacetime
  cauchy := cauchy
  surface := surface
  boundary := boundary
  direction := direction
  regime := regime
  validity := context.validity
  nonsingularLorentzian := context.nonsingularLorentzian
  timeOriented := context.timeOriented
  cauchyHypersurfaceIn := context.cauchyHypersurfaceIn
  hypersurfaceNoncompact := context.hypersurfaceNoncompact
  nullEnergyCondition := context.nullEnergyCondition
  closedSpacelikeSurfaceIn := context.closedSpacelikeSurfaceIn
  trappedToward := context.trappedToward
  nullCompleteToward := context.nullCompleteToward
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    context.orthogonalNullCongruencesFocusAtFiniteAffineParameter
  causalBoundaryOf := context.causalBoundaryOf
  boundaryCompact := context.boundaryCompact

def calculationModel :
    TrappedSurfaceIncompletenessCalculationModel
      Description Spacetime Hypersurface Surface Boundary Direction Regime :=
  context.modelAt context.selectedDescription context.selectedSpacetime
    context.selectedCauchy context.selectedSurface context.selectedBoundary
      context.selectedDirection context.selectedRegime

def SelectedTrappedSurfaceIncompletenessSemanticsAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  model = context.calculationModel

def ModelGlobalCausalSetupAt
    (_context :
      TrappedSurfaceIncompletenessContext
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  model.validity.validAt model.description model.regime ∧
    model.nonsingularLorentzian model.spacetime model.regime ∧
    model.timeOriented model.spacetime model.regime ∧
    model.cauchyHypersurfaceIn model.cauchy model.spacetime model.regime ∧
    model.hypersurfaceNoncompact model.cauchy ∧
    model.nullEnergyCondition model.spacetime model.regime

def GlobalCausalSetupAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.SelectedTrappedSurfaceIncompletenessSemanticsAt model ∧
    context.ModelGlobalCausalSetupAt model

def ModelTrappedSurfaceSetupAt
    (_context :
      TrappedSurfaceIncompletenessContext
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  model.closedSpacelikeSurfaceIn
      model.surface model.spacetime model.regime ∧
    model.trappedToward
      model.surface model.direction model.spacetime model.regime

def TrappedSurfaceSetupAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.SelectedTrappedSurfaceIncompletenessSemanticsAt model ∧
    context.ModelTrappedSurfaceSetupAt model

/--
The exact selected model together with the actual global-causal and trapped-
surface inputs. This is the physical setup needed to interpret the reductio,
before any focusing, compact-boundary, topology, or incompleteness output is
assumed.
-/
def SelectedTrappedSurfaceIncompletenessSetupAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.SelectedTrappedSurfaceIncompletenessSemanticsAt model ∧
    context.ModelGlobalCausalSetupAt model ∧
      context.ModelTrappedSurfaceSetupAt model

/--
An established lower-level stability calculation is admissible as the
trapped-surface input to one paper's global incompleteness route.

The bridge receives the exact realized lower setup and retained target output
separately. It remains paper-local because the two framework
contexts may interpret closedness and trapping differently even when they
share the same selected spacetime and surface types.
-/
def EstablishedStabilityAdmissibleForIncompletenessTrappingAt
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  stabilityContext.SelectedTrappedSurfaceStabilitySetupAt model →
    stabilityContext.TargetTrappedSurfaceAt model →
      context.TrappedSurfaceSetupAt context.calculationModel

/--
The Raychaudhuri or optical-scalar calculation used under the temporary
completeness hypothesis. If a generator ends before the calculated focusing
parameter, incompleteness has already occurred; otherwise every generator
reaches a caustic in finite affine parameter.
-/
def FocusingUnderCompletenessAt
    (_context :
      TrappedSurfaceIncompletenessContext
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  _context.ModelGlobalCausalSetupAt model →
    _context.ModelTrappedSurfaceSetupAt model →
    model.nullCompleteToward model.spacetime model.direction model.regime →
    model.orthogonalNullCongruencesFocusAtFiniteAffineParameter
      model.surface model.direction model.spacetime model.regime

/--
The paper-local global-causal bridge from finite focusing, under completeness,
to a compact causal boundary generated by finite null segments.
-/
def CompactBoundaryUnderCompletenessAt
    (_context :
      TrappedSurfaceIncompletenessContext
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  _context.ModelGlobalCausalSetupAt model →
    _context.ModelTrappedSurfaceSetupAt model →
    model.nullCompleteToward model.spacetime model.direction model.regime →
    model.orthogonalNullCongruencesFocusAtFiniteAffineParameter
        model.surface model.direction model.spacetime model.regime →
      model.causalBoundaryOf
          model.boundary model.surface model.direction model.spacetime
            model.regime ∧
        model.boundaryCompact model.boundary

/--
The global topology step: the selected compact causal boundary cannot have
the degree-one Cauchy projection required by a noncompact Cauchy hypersurface.
The exact topological theorem remains a client hypothesis.
-/
def NoncompactCauchyTopologyObstructionAt
    (_context :
      TrappedSurfaceIncompletenessContext
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  _context.ModelGlobalCausalSetupAt model →
    _context.ModelTrappedSurfaceSetupAt model →
    model.causalBoundaryOf
        model.boundary model.surface model.direction model.spacetime
          model.regime →
    model.boundaryCompact model.boundary →
    False

def TrappedSurfaceIncompletenessRouteApplicableAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.GlobalCausalSetupAt model ∧
    context.TrappedSurfaceSetupAt model ∧
    context.FocusingUnderCompletenessAt model ∧
    context.CompactBoundaryUnderCompletenessAt model ∧
    context.NoncompactCauchyTopologyObstructionAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, actual global and trapped-surface setup, and every focusing,
causal-boundary, and topology step of the reductio. The explained phenomenon
is only directional null geodesic incompleteness.
-/
def toStructuralExplanationContext
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    StructuralExplanationContext
      (TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
      (TrappedSurfaceReductioConstraint
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
      (DirectionalNullIncompletenessPhenomenon Spacetime Direction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedTrappedSurfaceReductioConstraint ∧
        regime = model.regime ∧
          context.TrappedSurfaceIncompletenessRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedDirectionalNullIncompletenessPhenomenon ∧
        regime = model.regime ∧
          candidate.DirectionalNullIncompletenessAt

/-!
The source-sensitive projection retains the same exact reductio and
directional phenomenon while additionally requiring one realized typed paper
derivation. Penrose's original future-directed optical/topology proof and
Hawking's past-trapped cosmological construction plus imported Penrose theorem
therefore remain distinct.
-/
def toSourceStructuralExplanationContext
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
      (TrappedSurfaceIncompletenessSourceConstraint
        Description Spacetime Hypersurface Surface Boundary Direction Regime
          Derivation)
      (DirectionalNullIncompletenessPhenomenon Spacetime Direction Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedTrappedSurfaceIncompletenessSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedTrappedSurfaceReductioConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected trapped-surface reductio structurally explains its
directional null-incompleteness phenomenon.
-/
def RouteStructuralDirectionalNullIncompletenessExplanationAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedDirectionalNullIncompletenessPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedDirectionalNullIncompletenessPhenomenon model.regime

/--
The established result retains the selected physical setup, the three
conditional reductio outputs, and directional null incompleteness. It does
not store the route object used to derive those outputs.
-/
def EstablishedTrappedSurfaceIncompletenessAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.SelectedTrappedSurfaceIncompletenessSetupAt model ∧
    context.FocusingUnderCompletenessAt model ∧
      context.CompactBoundaryUnderCompletenessAt model ∧
        context.NoncompactCauchyTopologyObstructionAt model ∧
          ¬model.nullCompleteToward model.spacetime model.direction model.regime

/--
The realized stopping point of the reductio. The global causal setup,
trapped surface, conditional focusing/boundary/topology laws, and rejected
directional null completeness all belong to one model. The three reductio
laws remain conditional because the paper discharges completeness rather than
asserting the complete branch as an actual physical state.
-/
def NonvacuousDirectionalNullIncompletenessAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.ModelGlobalCausalSetupAt model ∧
    context.ModelTrappedSurfaceSetupAt model ∧
      context.FocusingUnderCompletenessAt model ∧
        context.CompactBoundaryUnderCompletenessAt model ∧
          context.NoncompactCauchyTopologyObstructionAt model ∧
            ¬model.nullCompleteToward
              model.spacetime model.direction model.regime

/--
Direct physical content of the composed stability-supported reductio.

The generic incompleteness endpoint remains stability-agnostic, since a paper
could supply a trapped surface without a robustness calculation.  The Penrose
and Hawking source-order routes are stronger: their direct nonvacuous
stability child, exact established stability result, paper-local admissibility
bridge, selected trapped-surface setup, and direct incompleteness endpoint
must hold together.  This prevents stable trapping from surviving only in a
theorem's ancestry after the global reductio succeeds.
-/
def NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime) : Prop :=
  stabilityModel.NonvacuousTrappedSurfaceStabilityAt ∧
    stabilityContext.EstablishedTrappedSurfaceStabilityAt stabilityModel ∧
      context.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        stabilityContext stabilityModel ∧
        context.TrappedSurfaceSetupAt context.calculationModel ∧
          context.NonvacuousDirectionalNullIncompletenessAt
            context.calculationModel

/-- The exact technical meaning of every shared claim at one selected route. -/
def ClaimHoldsAt
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    TrappedSurfaceIncompletenessClaim → Prop
  | .selectedTrappedSurfaceIncompletenessSemantics =>
      context.SelectedTrappedSurfaceIncompletenessSemanticsAt model
  | .globalCausalSetup =>
      context.GlobalCausalSetupAt model
  | .trappedSurface =>
      context.TrappedSurfaceSetupAt model
  | .focusingUnderCompleteness =>
      context.FocusingUnderCompletenessAt model
  | .compactBoundaryUnderCompleteness =>
      context.CompactBoundaryUnderCompletenessAt model
  | .noncompactCauchyTopologyObstruction =>
      context.NoncompactCauchyTopologyObstructionAt model
  | .directionalNullIncompleteness =>
      ¬model.nullCompleteToward model.spacetime model.direction model.regime
  | .nonvacuousDirectionalNullIncompleteness =>
      context.NonvacuousDirectionalNullIncompletenessAt model

/--
Interpret the selected reductio without identifying it with either its
containing gravitational theory or the represented collapse or cosmology.
Model and world membership retain the exact selected global and trapped-
surface setup plus explicit paper-local use and representation. The reductio
calculations and incompleteness output remain in model entailment rather than
model membership.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime) :
    TheoryModelContext
      (TrappedSurfaceIncompletenessWorld
        World Description Spacetime Hypersurface Surface Boundary Direction
          Regime)
      (TrappedSurfaceIncompletenessTheory
        Theory Description Spacetime Hypersurface Surface Boundary Direction
          Regime)
      (TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
      TrappedSurfaceIncompletenessClaim
      Unit where
  modelOf calculation theory :=
    theory.model = calculation ∧
      context.SelectedTrappedSurfaceIncompletenessSetupAt calculation ∧
        interpretation.theoryUsesIncompletenessModel
          theory.theory calculation
  represents calculation world _scope :=
    world.model = calculation ∧
      context.SelectedTrappedSurfaceIncompletenessSetupAt calculation ∧
        interpretation.incompletenessModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedTrappedSurfaceIncompletenessSemanticsAt calculation ∧
      context.ClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesIncompletenessModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.incompletenessModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    TrappedSurfaceIncompletenessTheory
      Theory Description Spacetime Hypersurface Surface Boundary Direction
        Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    TrappedSurfaceIncompletenessWorld
      World Description Spacetime Hypersurface Surface Boundary Direction
        Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime)
    (theory : Theory)
    (world : World)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (theoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (worldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime)
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (selectedSetup :
      context.SelectedTrappedSurfaceIncompletenessSetupAt model)
    (theoryUse :
      interpretation.theoryUsesIncompletenessModel theory model)
    (worldRepresentation :
      interpretation.incompletenessModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_incompleteness_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedTrappedSurfaceIncompletenessSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedTrappedSurfaceIncompletenessAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime)
    (theory : Theory)
    (world : World)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime) :
    Prop :=
  context.EstablishedTrappedSurfaceIncompletenessAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem established_stability_and_admissibility_supply_trapped_surface_setup
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {model :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (establishedStability :
      stabilityContext.EstablishedTrappedSurfaceStabilityAt model)
    (admissibility :
      context.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        stabilityContext model) :
    context.TrappedSurfaceSetupAt context.calculationModel :=
  admissibility
    (stabilityContext
      |>.established_stability_exposes_selected_setup establishedStability)
    (stabilityContext
      |>.established_stability_exposes_target_trapped_surface
        establishedStability)

theorem compatible_stability_and_reductio_inputs_make_route_applicable
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (establishedStability :
      stabilityContext.EstablishedTrappedSurfaceStabilityAt stabilityModel)
    (admissibility :
      context.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        stabilityContext stabilityModel)
    (global : context.GlobalCausalSetupAt context.calculationModel)
    (focusing : context.FocusingUnderCompletenessAt context.calculationModel)
    (compactBoundary :
      context.CompactBoundaryUnderCompletenessAt context.calculationModel)
    (topology :
      context.NoncompactCauchyTopologyObstructionAt context.calculationModel) :
    context.TrappedSurfaceIncompletenessRouteApplicableAt
      context.calculationModel :=
  ⟨global,
    context
      |>.established_stability_and_admissibility_supply_trapped_surface_setup
        stabilityContext establishedStability admissibility,
    focusing, compactBoundary, topology⟩

theorem setup_and_bridges_make_incompleteness_route_applicable
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (global : context.GlobalCausalSetupAt model)
    (trapped : context.TrappedSurfaceSetupAt model)
    (focusing : context.FocusingUnderCompletenessAt model)
    (compactBoundary : context.CompactBoundaryUnderCompletenessAt model)
    (topology : context.NoncompactCauchyTopologyObstructionAt model) :
    context.TrappedSurfaceIncompletenessRouteApplicableAt model :=
  ⟨global, trapped, focusing, compactBoundary, topology⟩

theorem applicable_route_establishes_directional_null_incompleteness
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (applicable :
      context.TrappedSurfaceIncompletenessRouteApplicableAt model) :
    context.EstablishedTrappedSurfaceIncompletenessAt model := by
  rcases applicable with
    ⟨global, trapped, focusing, compactBoundary, topology⟩
  refine
    ⟨⟨global.1, global.2, trapped.2⟩, focusing, compactBoundary, topology, ?_⟩
  intro complete
  have focused := focusing global.2 trapped.2 complete
  have compact := compactBoundary global.2 trapped.2 complete focused
  exact topology global.2 trapped.2 compact.1 compact.2

/--
The reductio directly establishes the selected directional phenomenon without
consuming an established or nonvacuous terminal wrapper.
-/
theorem applicable_route_establishes_directional_null_incompleteness_phenomenon
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (applicable :
      context.TrappedSurfaceIncompletenessRouteApplicableAt model) :
    model.DirectionalNullIncompletenessAt := by
  rcases applicable with
    ⟨global, trapped, focusing, compactBoundary, topology⟩
  intro complete
  have focused := focusing global.2 trapped.2 complete
  have compact := compactBoundary global.2 trapped.2 complete focused
  exact topology global.2 trapped.2 compact.1 compact.2

/--
The exact inhabited reductio is a satisfied structure that necessitates the
selected directional null-incompleteness phenomenon.
-/
theorem applicable_route_realizes_structural_directional_null_incompleteness
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (applicable :
      context.TrappedSurfaceIncompletenessRouteApplicableAt model) :
    context.RouteStructuralDirectionalNullIncompletenessExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedTrappedSurfaceReductioConstraint
        model.selectedDirectionalNullIncompletenessPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_directional_null_incompleteness_phenomenon
            candidateRoute⟩

/--
A realized typed source and the raw reductio route structurally explain the
selected directional incompleteness without consuming an established,
nonvacuous, or ordinary explanation endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_directional_null_incompleteness
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.TrappedSurfaceIncompletenessRouteApplicableAt model) :
    context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
      model sourceDerivation derivationObtains := by
  change
    (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      |>.StructurallyExplains model
        model.selectedDirectionalNullIncompletenessPhenomenon model.regime
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        ordinarySatisfaction⟩
    have candidateRoute := ordinarySatisfaction.2.2.2
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_directional_null_incompleteness_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_incompleteness_explanation_exposes_derivation
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary directional
null-incompleteness explanation.
-/
theorem
    source_structural_incompleteness_explanation_entails_ordinary_explanation
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralDirectionalNullIncompletenessExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_directional_null_incompleteness
      ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact directional phenomenon. -/
theorem structural_incompleteness_explanation_entails_directional_phenomenon
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (explanation :
      context.RouteStructuralDirectionalNullIncompletenessExplanationAt
        model) :
    model.DirectionalNullIncompletenessAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedDirectionalNullIncompletenessPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the exact directional phenomenon. -/
theorem
    source_structural_incompleteness_explanation_entails_directional_phenomenon
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        model sourceDerivation derivationObtains) :
    model.DirectionalNullIncompletenessAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedDirectionalNullIncompletenessPhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem established_incompleteness_iff_selected_setup_and_outputs
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime} :
    context.EstablishedTrappedSurfaceIncompletenessAt model ↔
      context.SelectedTrappedSurfaceIncompletenessSetupAt model ∧
        context.FocusingUnderCompletenessAt model ∧
          context.CompactBoundaryUnderCompletenessAt model ∧
            context.NoncompactCauchyTopologyObstructionAt model ∧
              ¬model.nullCompleteToward
                model.spacetime model.direction model.regime :=
  Iff.rfl

theorem established_incompleteness_reconstructs_complete_route
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established :
      context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.TrappedSurfaceIncompletenessRouteApplicableAt model := by
  rcases established with
    ⟨setup, focusing, compactBoundary, topology, _incomplete⟩
  exact
    ⟨⟨setup.1, setup.2.1⟩, ⟨setup.1, setup.2.2⟩,
      focusing, compactBoundary, topology⟩

/-- An established endpoint reconstructs the route and hence its explanation. -/
theorem established_incompleteness_realizes_structural_explanation
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established :
      context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.RouteStructuralDirectionalNullIncompletenessExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_directional_null_incompleteness
      (context.established_incompleteness_reconstructs_complete_route
        established)

/--
An established reductio exposes an actual global setup, actual trapped
surface, and actual directional incompleteness at one model. The
focusing/boundary/topology clauses remain the source's conditional reductio
laws instead of being misreported as facts of a complete spacetime.
-/
theorem
    established_route_exhibits_nonvacuous_directional_null_incompleteness
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established :
      context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.NonvacuousDirectionalNullIncompletenessAt model := by
  rcases established with
    ⟨setup, focusing, compactBoundary, topology, incomplete⟩
  exact
    ⟨setup.2.1, setup.2.2, focusing, compactBoundary, topology, incomplete⟩

theorem compatible_stability_and_reductio_inputs_establish_incompleteness
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (establishedStability :
      stabilityContext.EstablishedTrappedSurfaceStabilityAt stabilityModel)
    (admissibility :
      context.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        stabilityContext stabilityModel)
    (global : context.GlobalCausalSetupAt context.calculationModel)
    (focusing : context.FocusingUnderCompletenessAt context.calculationModel)
    (compactBoundary :
      context.CompactBoundaryUnderCompletenessAt context.calculationModel)
    (topology :
      context.NoncompactCauchyTopologyObstructionAt context.calculationModel) :
    context.EstablishedTrappedSurfaceIncompletenessAt
      context.calculationModel :=
  context.applicable_route_establishes_directional_null_incompleteness
    (context.compatible_stability_and_reductio_inputs_make_route_applicable
      stabilityContext establishedStability admissibility global focusing
        compactBoundary topology)

/--
The source-order Penrose/Hawking composition exposes both stable trapping and
the downstream directional null-incompleteness result as direct content.  The
generic incompleteness endpoint alone is deliberately weaker.
-/
theorem
    compatible_stability_and_reductio_inputs_exhibit_nonvacuous_stability_supported_incompleteness
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    (establishedStability :
      stabilityContext.EstablishedTrappedSurfaceStabilityAt stabilityModel)
    (admissibility :
      context.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        stabilityContext stabilityModel)
    (global : context.GlobalCausalSetupAt context.calculationModel)
    (focusing : context.FocusingUnderCompletenessAt context.calculationModel)
    (compactBoundary :
      context.CompactBoundaryUnderCompletenessAt context.calculationModel)
    (topology :
      context.NoncompactCauchyTopologyObstructionAt context.calculationModel) :
    context.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
      stabilityContext stabilityModel := by
  have establishedIncompleteness :=
    context.compatible_stability_and_reductio_inputs_establish_incompleteness
      stabilityContext establishedStability admissibility global focusing
        compactBoundary topology
  have trappedSurface :=
    context.established_stability_and_admissibility_supply_trapped_surface_setup
      stabilityContext establishedStability admissibility
  exact
    ⟨stabilityContext
        |>.established_stability_exhibits_nonvacuous_trapped_surface_stability
          establishedStability,
      establishedStability, admissibility, trappedSurface,
      context
        |>.established_route_exhibits_nonvacuous_directional_null_incompleteness
          establishedIncompleteness⟩

/--
Source-sensitive stability-supported incompleteness retains the exact selected
stability and global-reductio models, every shared target index, the inhabited
composed physical result, independent paper-local stability and reductio
histories, and a third joining derivation.

In particular, Hawking's homogeneous reference is not silently identified
with his perturbed target, and Penrose's future-directed collapse is not
identified with Hawking's past-directed cosmology.
-/
def SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    (stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime)
    (model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime)
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    (stabilitySource : StabilityDerivation)
    (stabilityObtains : StabilityDerivation → Prop)
    (incompletenessSource : IncompletenessDerivation)
    (incompletenessObtains : IncompletenessDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop) : Prop :=
  stabilityContext.SelectedTrappedSurfaceStabilitySemanticsAt stabilityModel ∧
    context.SelectedTrappedSurfaceIncompletenessSemanticsAt model ∧
      (stabilityModel.description = model.description ∧
        stabilityModel.targetSpacetime = model.spacetime ∧
          stabilityModel.targetSurface = model.surface ∧
            stabilityModel.direction = model.direction ∧
              stabilityModel.regime = model.regime) ∧
        context.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
            stabilityContext stabilityModel ∧
          stabilityContext.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
              stabilityModel stabilitySource stabilityObtains ∧
            context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
                model incompletenessSource incompletenessObtains ∧
              handoffObtains handoffSource

/-- Independently sourced stability and reductio still require their bridge. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_stability_supported_incompleteness
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    (stabilitySource : StabilityDerivation)
    (stabilityObtains : StabilityDerivation → Prop)
    (incompletenessSource : IncompletenessDerivation)
    (incompletenessObtains : IncompletenessDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop)
    (selectedStability :
      stabilityContext.SelectedTrappedSurfaceStabilitySemanticsAt
        stabilityModel)
    (selectedIncompleteness :
      context.SelectedTrappedSurfaceIncompletenessSemanticsAt model)
    (sameTarget :
      stabilityModel.description = model.description ∧
        stabilityModel.targetSpacetime = model.spacetime ∧
          stabilityModel.targetSurface = model.surface ∧
            stabilityModel.direction = model.direction ∧
              stabilityModel.regime = model.regime)
    (supported :
      context.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel)
    (stabilityExplanation :
      stabilityContext.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
        stabilityModel stabilitySource stabilityObtains)
    (incompletenessExplanation :
      context.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
        model incompletenessSource incompletenessObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
      stabilityContext stabilityModel model stabilitySource stabilityObtains
        incompletenessSource incompletenessObtains handoffSource
          handoffObtains :=
  ⟨selectedStability, selectedIncompleteness, sameTarget, supported,
    stabilityExplanation, incompletenessExplanation, handoff⟩

/-- The original trapped-surface robustness derivation remains recoverable. -/
theorem source_sensitive_stability_supported_incompleteness_exposes_stability_derivation
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    {stabilitySource : StabilityDerivation}
    {stabilityObtains : StabilityDerivation → Prop}
    {incompletenessSource : IncompletenessDerivation}
    {incompletenessObtains : IncompletenessDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel model stabilitySource stabilityObtains
          incompletenessSource incompletenessObtains handoffSource
            handoffObtains) :
    stabilityObtains stabilitySource :=
  stabilityContext
    |>.source_structural_trapped_surface_stability_explanation_exposes_derivation
      composition.2.2.2.2.1

/-- The global optical/topological reductio has its own source derivation. -/
theorem
    source_sensitive_stability_supported_incompleteness_exposes_reductio_derivation
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    {stabilitySource : StabilityDerivation}
    {stabilityObtains : StabilityDerivation → Prop}
    {incompletenessSource : IncompletenessDerivation}
    {incompletenessObtains : IncompletenessDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel model stabilitySource stabilityObtains
          incompletenessSource incompletenessObtains handoffSource
            handoffObtains) :
    incompletenessObtains incompletenessSource :=
  context.source_structural_incompleteness_explanation_exposes_derivation
    composition.2.2.2.2.2.1

/-- Completed child histories do not manufacture their source-local handoff. -/
theorem
    source_sensitive_stability_supported_incompleteness_exposes_handoff_derivation
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    {stabilitySource : StabilityDerivation}
    {stabilityObtains : StabilityDerivation → Prop}
    {incompletenessSource : IncompletenessDerivation}
    {incompletenessObtains : IncompletenessDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel model stabilitySource stabilityObtains
          incompletenessSource incompletenessObtains handoffSource
            handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2.2

/-- Historical provenance strengthens the inhabited stability-supported result. -/
theorem
    source_sensitive_stability_supported_incompleteness_entails_nonvacuous_composition
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    {stabilitySource : StabilityDerivation}
    {stabilityObtains : StabilityDerivation → Prop}
    {incompletenessSource : IncompletenessDerivation}
    {incompletenessObtains : IncompletenessDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel model stabilitySource stabilityObtains
          incompletenessSource incompletenessObtains handoffSource
            handoffObtains) :
    context.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
      stabilityContext stabilityModel :=
  composition.2.2.2.1

/--
The composed result retains both closed trapped surfaces, their controlled
departure, the noncompact Cauchy and energy hypotheses, each conditional
global-reductio bridge, and precisely the selected directional failure of
null completeness.
-/
theorem
    source_sensitive_stability_supported_incompleteness_retains_trapping_topology_and_direction
    {Configuration : Type uConfiguration}
    (stabilityContext :
      TrappedSurfaceStabilityContext
        Description Configuration Spacetime Surface Direction Regime)
    {stabilityModel :
      TrappedSurfaceStabilityCalculationModel
        Description Configuration Spacetime Surface Direction Regime}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    {StabilityDerivation IncompletenessDerivation HandoffDerivation :
      Type uDerivation}
    {stabilitySource : StabilityDerivation}
    {stabilityObtains : StabilityDerivation → Prop}
    {incompletenessSource : IncompletenessDerivation}
    {incompletenessObtains : IncompletenessDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
        stabilityContext stabilityModel model stabilitySource stabilityObtains
          incompletenessSource incompletenessObtains handoffSource
            handoffObtains) :
    stabilityModel.closedSpacelikeSurfaceIn
        stabilityModel.referenceSurface stabilityModel.referenceSpacetime
          stabilityModel.regime ∧
      stabilityModel.trappedToward
          stabilityModel.referenceSurface stabilityModel.direction
            stabilityModel.referenceSpacetime stabilityModel.regime ∧
        stabilityModel.controlledDepartureFrom
            stabilityModel.targetConfiguration
              stabilityModel.referenceConfiguration stabilityModel.regime ∧
          stabilityModel.closedSpacelikeSurfaceIn
              stabilityModel.targetSurface stabilityModel.targetSpacetime
                stabilityModel.regime ∧
            stabilityModel.trappedToward
                stabilityModel.targetSurface stabilityModel.direction
                  stabilityModel.targetSpacetime stabilityModel.regime ∧
              model.hypersurfaceNoncompact model.cauchy ∧
                model.nullEnergyCondition model.spacetime model.regime ∧
                  context.FocusingUnderCompletenessAt model ∧
                    context.CompactBoundaryUnderCompletenessAt model ∧
                      context.NoncompactCauchyTopologyObstructionAt model ∧
                        ¬model.nullCompleteToward
                          model.spacetime model.direction model.regime := by
  have selected : model = context.calculationModel := composition.2.1
  subst model
  rcases composition.2.2.2.1 with
    ⟨stable, _established, _admissibility, _trapped,
      ⟨global, _target, focusing, compactBoundary, topology, incomplete⟩⟩
  rcases stable with
    ⟨_valid, _referenceRealized, referenceClosed, referenceTrapped,
      _targetRealized, controlled, targetClosed, targetTrapped⟩
  rcases global with
    ⟨_globalValid, _nonsingular, _oriented, _cauchy, noncompact, energy⟩
  exact
    ⟨referenceClosed, referenceTrapped, controlled, targetClosed,
      targetTrapped, noncompact, energy, focusing, compactBoundary,
      topology, incomplete⟩

theorem established_incompleteness_realizes_every_shared_claim
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established :
      context.EstablishedTrappedSurfaceIncompletenessAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedTrappedSurfaceIncompletenessSemantics => exact established.1.1
  | globalCausalSetup => exact ⟨established.1.1, established.1.2.1⟩
  | trappedSurface => exact ⟨established.1.1, established.1.2.2⟩
  | focusingUnderCompleteness => exact established.2.1
  | compactBoundaryUnderCompleteness => exact established.2.2.1
  | noncompactCauchyTopologyObstruction =>
      exact established.2.2.2.1
  | directionalNullIncompleteness => exact established.2.2.2.2
  | nonvacuousDirectionalNullIncompleteness =>
      exact
        context
          |>.established_route_exhibits_nonvacuous_directional_null_incompleteness
            established

theorem established_route_exposes_selected_semantics
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established :
      context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.SelectedTrappedSurfaceIncompletenessSemanticsAt model :=
  established.1.1

theorem established_route_exposes_complete_setup
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.GlobalCausalSetupAt model ∧
      context.TrappedSurfaceSetupAt model :=
  ⟨⟨established.1.1, established.1.2.1⟩,
    ⟨established.1.1, established.1.2.2⟩⟩

theorem established_route_exposes_reductio_bridges
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.FocusingUnderCompletenessAt model ∧
      context.CompactBoundaryUnderCompletenessAt model ∧
        context.NoncompactCauchyTopologyObstructionAt model :=
  ⟨established.2.1, established.2.2.1, established.2.2.2.1⟩

theorem established_route_exposes_global_and_trapped_inputs
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.GlobalCausalSetupAt model ∧
      context.TrappedSurfaceSetupAt model :=
  context.established_route_exposes_complete_setup established

theorem established_route_is_directional_null_incompleteness
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model) :
    ¬model.nullCompleteToward model.spacetime model.direction model.regime :=
  established.2.2.2.2

theorem established_route_exposes_complete_route
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model) :
    context.TrappedSurfaceIncompletenessRouteApplicableAt model :=
  context.established_incompleteness_reconstructs_complete_route established

theorem established_incompleteness_and_grounding_establish_theory_model_grounded_incompleteness
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime)
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (established : context.EstablishedTrappedSurfaceIncompletenessAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedTrappedSurfaceIncompletenessAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_incompleteness_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceIncompletenessAt
        interpretation theory world model) :
    context.TrappedSurfaceIncompletenessRouteApplicableAt model :=
  context.established_incompleteness_reconstructs_complete_route grounded.1

theorem grounded_incompleteness_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceIncompletenessAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_incompleteness_transfers_complete_route_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TrappedSurfaceIncompletenessInterpretation
        Theory World Description Spacetime Hypersurface Surface Boundary
          Direction Regime}
    {theory : Theory}
    {world : World}
    {model :
      TrappedSurfaceIncompletenessCalculationModel
        Description Spacetime Hypersurface Surface Boundary Direction Regime}
    (grounded :
      context.TheoryModelGroundedTrappedSurfaceIncompletenessAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails (theoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn (worldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_route_exposes_selected_semantics grounded.1,
      context.established_incompleteness_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDirection where
  | past
  | future
deriving DecidableEq

inductive TestSpacetime where
  | complete
  | incomplete
deriving DecidableEq

inductive TestSurface where
  | selected
deriving DecidableEq

inductive TestBoundary where
  | selected
deriving DecidableEq

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeStabilityWithRejectedUpperTrapping :
    TrappedSurfaceStabilityContext
      Unit Unit TestSpacetime TestSurface TestDirection Unit where
  selectedDescription := ()
  selectedReferenceConfiguration := ()
  selectedTargetConfiguration := ()
  selectedReferenceSpacetime := .complete
  selectedTargetSpacetime := .incomplete
  selectedReferenceSurface := .selected
  selectedTargetSurface := .selected
  selectedDirection := .future
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  configurationRealizedBy := fun _ _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  controlledDepartureFrom := fun _ _ _ => True

def trappedWithoutEnergy :
    TrappedSurfaceIncompletenessContext
      Unit TestSpacetime Unit TestSurface TestBoundary TestDirection Unit where
  selectedDescription := ()
  selectedSpacetime := .complete
  selectedCauchy := ()
  selectedSurface := .selected
  selectedBoundary := .selected
  selectedDirection := .future
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  nonsingularLorentzian := fun _ _ => True
  timeOriented := fun _ _ => True
  cauchyHypersurfaceIn := fun _ _ _ => True
  hypersurfaceNoncompact := fun _ => True
  nullEnergyCondition := fun _ _ => False
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  nullCompleteToward := fun _ _ _ => True
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => False
  causalBoundaryOf := fun _ _ _ _ _ => False
  boundaryCompact := fun _ => False

theorem trapped_surface_does_not_supply_null_energy_or_focusing :
    trappedWithoutEnergy.TrappedSurfaceSetupAt
        trappedWithoutEnergy.calculationModel ∧
      ¬trappedWithoutEnergy.nullEnergyCondition .complete () ∧
      ¬(trappedWithoutEnergy
        |>.orthogonalNullCongruencesFocusAtFiniteAffineParameter
          .selected .future .complete ()) := by
  simp [TrappedSurfaceSetupAt,
    SelectedTrappedSurfaceIncompletenessSemanticsAt,
    ModelTrappedSurfaceSetupAt, calculationModel, modelAt,
    trappedWithoutEnergy]

theorem implication_valued_reductio_bridges_without_global_setup_are_not_applicable :
    trappedWithoutEnergy.FocusingUnderCompletenessAt
        trappedWithoutEnergy.calculationModel ∧
      trappedWithoutEnergy.CompactBoundaryUnderCompletenessAt
        trappedWithoutEnergy.calculationModel ∧
      trappedWithoutEnergy.NoncompactCauchyTopologyObstructionAt
        trappedWithoutEnergy.calculationModel ∧
      ¬trappedWithoutEnergy.GlobalCausalSetupAt
        trappedWithoutEnergy.calculationModel ∧
      ¬trappedWithoutEnergy.TrappedSurfaceIncompletenessRouteApplicableAt
        trappedWithoutEnergy.calculationModel := by
  simp [FocusingUnderCompletenessAt,
    CompactBoundaryUnderCompletenessAt,
    NoncompactCauchyTopologyObstructionAt,
    GlobalCausalSetupAt, ModelGlobalCausalSetupAt,
    TrappedSurfaceSetupAt,
    SelectedTrappedSurfaceIncompletenessSemanticsAt,
    ModelTrappedSurfaceSetupAt,
    TrappedSurfaceIncompletenessRouteApplicableAt,
    calculationModel, modelAt, trappedWithoutEnergy]

theorem
    implication_valued_reductio_bridges_without_global_setup_are_not_directly_nonvacuous :
    trappedWithoutEnergy.FocusingUnderCompletenessAt
        trappedWithoutEnergy.calculationModel ∧
      trappedWithoutEnergy.CompactBoundaryUnderCompletenessAt
        trappedWithoutEnergy.calculationModel ∧
      trappedWithoutEnergy.NoncompactCauchyTopologyObstructionAt
        trappedWithoutEnergy.calculationModel ∧
      ¬trappedWithoutEnergy.NonvacuousDirectionalNullIncompletenessAt
        trappedWithoutEnergy.calculationModel := by
  refine
    ⟨implication_valued_reductio_bridges_without_global_setup_are_not_applicable.1,
      implication_valued_reductio_bridges_without_global_setup_are_not_applicable.2.1,
      implication_valued_reductio_bridges_without_global_setup_are_not_applicable.2.2.1,
      ?_⟩
  intro direct
  simpa [ModelGlobalCausalSetupAt, calculationModel, modelAt,
    trappedWithoutEnergy] using direct.1.2.2.2.2.2

def completeWithoutTopologyObstruction :
    TrappedSurfaceIncompletenessContext
      Unit TestSpacetime Unit TestSurface TestBoundary TestDirection Unit where
  selectedDescription := ()
  selectedSpacetime := .complete
  selectedCauchy := ()
  selectedSurface := .selected
  selectedBoundary := .selected
  selectedDirection := .future
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  nonsingularLorentzian := fun spacetime _ => spacetime = .complete
  timeOriented := fun _ _ => True
  cauchyHypersurfaceIn := fun _ _ _ => True
  hypersurfaceNoncompact := fun _ => True
  nullEnergyCondition := fun _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  nullCompleteToward := fun spacetime _ _ => spacetime = .complete
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => True
  causalBoundaryOf := fun _ _ _ _ _ => True
  boundaryCompact := fun _ => True

theorem energy_trapping_and_focusing_do_not_supply_topology_obstruction :
    completeWithoutTopologyObstruction.GlobalCausalSetupAt
        completeWithoutTopologyObstruction.calculationModel ∧
      completeWithoutTopologyObstruction.TrappedSurfaceSetupAt
        completeWithoutTopologyObstruction.calculationModel ∧
      completeWithoutTopologyObstruction.calculationModel.nullCompleteToward
        .complete .future () ∧
      ¬(completeWithoutTopologyObstruction
        |>.NoncompactCauchyTopologyObstructionAt
          completeWithoutTopologyObstruction.calculationModel) := by
  simp [GlobalCausalSetupAt, ModelGlobalCausalSetupAt,
    TrappedSurfaceSetupAt,
    SelectedTrappedSurfaceIncompletenessSemanticsAt,
    ModelTrappedSurfaceSetupAt,
    NoncompactCauchyTopologyObstructionAt,
    calculationModel, modelAt, completeWithoutTopologyObstruction]

/--
Global setup, trapping, focusing, and compact-boundary production do not
realize the structural explanation when the noncompact-Cauchy topology step
is absent.
-/
theorem
    trapping_focusing_and_compactness_without_topology_do_not_realize_structural_explanation :
    completeWithoutTopologyObstruction.GlobalCausalSetupAt
        completeWithoutTopologyObstruction.calculationModel ∧
      completeWithoutTopologyObstruction.TrappedSurfaceSetupAt
          completeWithoutTopologyObstruction.calculationModel ∧
        completeWithoutTopologyObstruction.FocusingUnderCompletenessAt
            completeWithoutTopologyObstruction.calculationModel ∧
          completeWithoutTopologyObstruction.CompactBoundaryUnderCompletenessAt
              completeWithoutTopologyObstruction.calculationModel ∧
            ¬(completeWithoutTopologyObstruction
              |>.TrappedSurfaceIncompletenessRouteApplicableAt
                completeWithoutTopologyObstruction.calculationModel) ∧
              ¬(completeWithoutTopologyObstruction
                |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
                  completeWithoutTopologyObstruction.calculationModel) := by
  have prior :=
    energy_trapping_and_focusing_do_not_supply_topology_obstruction
  have focusing :
      completeWithoutTopologyObstruction.FocusingUnderCompletenessAt
        completeWithoutTopologyObstruction.calculationModel := by
    intro _global _trapped _complete
    trivial
  have compactBoundary :
      completeWithoutTopologyObstruction.CompactBoundaryUnderCompletenessAt
        completeWithoutTopologyObstruction.calculationModel := by
    intro _global _trapped _complete _focused
    exact ⟨trivial, trivial⟩
  have noRoute :
      ¬(completeWithoutTopologyObstruction
        |>.TrappedSurfaceIncompletenessRouteApplicableAt
          completeWithoutTopologyObstruction.calculationModel) := by
    intro route
    exact prior.2.2.2 route.2.2.2.2
  have noExplanation :
      ¬(completeWithoutTopologyObstruction
        |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
          completeWithoutTopologyObstruction.calculationModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact
    ⟨prior.1, prior.2.1, focusing, compactBoundary, noRoute,
      noExplanation⟩

def incompleteWithoutTrapping :
    TrappedSurfaceIncompletenessContext
      Unit TestSpacetime Unit TestSurface TestBoundary TestDirection Unit where
  selectedDescription := ()
  selectedSpacetime := .incomplete
  selectedCauchy := ()
  selectedSurface := .selected
  selectedBoundary := .selected
  selectedDirection := .future
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  nonsingularLorentzian := fun spacetime _ => spacetime = .incomplete
  timeOriented := fun _ _ => True
  cauchyHypersurfaceIn := fun _ _ _ => True
  hypersurfaceNoncompact := fun _ => True
  nullEnergyCondition := fun _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => False
  nullCompleteToward := fun spacetime direction _ =>
    spacetime = .complete ∨ direction = .past
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => False
  causalBoundaryOf := fun _ _ _ _ _ => False
  boundaryCompact := fun _ => False

theorem established_stability_without_admissibility_does_not_supply_upper_trapping :
    (completeStabilityWithRejectedUpperTrapping
        |>.EstablishedTrappedSurfaceStabilityAt
          completeStabilityWithRejectedUpperTrapping.calculationModel) ∧
      ¬(incompleteWithoutTrapping
        |>.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
          completeStabilityWithRejectedUpperTrapping
            completeStabilityWithRejectedUpperTrapping.calculationModel) ∧
      ¬incompleteWithoutTrapping.TrappedSurfaceSetupAt
        incompleteWithoutTrapping.calculationModel := by
  have established :
      completeStabilityWithRejectedUpperTrapping
        |>.EstablishedTrappedSurfaceStabilityAt
          completeStabilityWithRejectedUpperTrapping.calculationModel := by
    simp [TrappedSurfaceStabilityContext.EstablishedTrappedSurfaceStabilityAt,
      TrappedSurfaceStabilityContext.SelectedTrappedSurfaceStabilitySetupAt,
      TrappedSurfaceStabilityContext.SelectedTrappedSurfaceStabilitySemanticsAt,
      TrappedSurfaceStabilityContext.ModelReferenceTrappedSurfaceSetupAt,
      TrappedSurfaceStabilityContext.ModelControlledTargetSetupAt,
      TrappedSurfaceStabilityContext.TargetTrappedSurfaceAt,
      TrappedSurfaceStabilityContext.calculationModel,
      TrappedSurfaceStabilityContext.modelAt,
      completeStabilityWithRejectedUpperTrapping]
  refine ⟨established, ?_, ?_⟩
  · intro admissibility
    exact (admissibility established.1 established.2).2.2
  · intro upperSetup
    exact upperSetup.2.2

theorem null_incompleteness_does_not_reconstruct_a_trapped_surface :
    (¬incompleteWithoutTrapping.calculationModel.nullCompleteToward
        .incomplete .future ()) ∧
      ¬incompleteWithoutTrapping.TrappedSurfaceSetupAt
        incompleteWithoutTrapping.calculationModel := by
  simp [TrappedSurfaceSetupAt,
    SelectedTrappedSurfaceIncompletenessSemanticsAt,
    ModelTrappedSurfaceSetupAt, calculationModel, modelAt,
    incompleteWithoutTrapping]

/--
Directional null incompleteness can obtain without the selected trapped
surface or reductio, so the phenomenon does not structurally explain itself.
-/
theorem directional_null_incompleteness_without_reductio_does_not_explain_itself :
    (incompleteWithoutTrapping.toStructuralExplanationContext
      incompleteWithoutTrapping.calculationModel).phenomenonObtains
        incompleteWithoutTrapping.calculationModel
          (incompleteWithoutTrapping.calculationModel
            |>.selectedDirectionalNullIncompletenessPhenomenon)
        incompleteWithoutTrapping.calculationModel.regime ∧
      ¬incompleteWithoutTrapping.TrappedSurfaceIncompletenessRouteApplicableAt
          incompleteWithoutTrapping.calculationModel ∧
        ¬(incompleteWithoutTrapping
          |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
            incompleteWithoutTrapping.calculationModel) := by
  have phenomenon :
      (incompleteWithoutTrapping.toStructuralExplanationContext
        incompleteWithoutTrapping.calculationModel).phenomenonObtains
          incompleteWithoutTrapping.calculationModel
            (incompleteWithoutTrapping.calculationModel
              |>.selectedDirectionalNullIncompletenessPhenomenon)
          incompleteWithoutTrapping.calculationModel.regime := by
    simp [toStructuralExplanationContext,
      TrappedSurfaceIncompletenessCalculationModel.DirectionalNullIncompletenessAt,
      calculationModel, modelAt, incompleteWithoutTrapping]
  have noRoute :
      ¬incompleteWithoutTrapping.TrappedSurfaceIncompletenessRouteApplicableAt
        incompleteWithoutTrapping.calculationModel := by
    intro route
    exact route.2.1.2.2
  have noExplanation :
      ¬(incompleteWithoutTrapping
        |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
          incompleteWithoutTrapping.calculationModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

theorem future_incompleteness_does_not_imply_past_incompleteness :
    (¬incompleteWithoutTrapping.calculationModel.nullCompleteToward
        .incomplete .future ()) ∧
      incompleteWithoutTrapping.calculationModel.nullCompleteToward
        .incomplete .past () := by
  simp [calculationModel, modelAt, incompleteWithoutTrapping]

def establishedWithoutTheoryModelGrounding :
    TrappedSurfaceIncompletenessContext
      Unit TestSpacetime Unit TestSurface TestBoundary TestDirection Unit where
  selectedDescription := ()
  selectedSpacetime := .incomplete
  selectedCauchy := ()
  selectedSurface := .selected
  selectedBoundary := .selected
  selectedDirection := .future
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  nonsingularLorentzian := fun spacetime _ => spacetime = .incomplete
  timeOriented := fun _ _ => True
  cauchyHypersurfaceIn := fun _ _ _ => True
  hypersurfaceNoncompact := fun _ => True
  nullEnergyCondition := fun _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  nullCompleteToward := fun _ _ _ => False
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => False
  causalBoundaryOf := fun _ _ _ _ _ => False
  boundaryCompact := fun _ => False

def establishedWithoutTheoryModelGroundingResult :
    establishedWithoutTheoryModelGrounding
      |>.EstablishedTrappedSurfaceIncompletenessAt
        establishedWithoutTheoryModelGrounding.calculationModel := by
  apply
    establishedWithoutTheoryModelGrounding
      |>.applicable_route_establishes_directional_null_incompleteness
  simp [TrappedSurfaceIncompletenessRouteApplicableAt,
    GlobalCausalSetupAt, ModelGlobalCausalSetupAt,
    TrappedSurfaceSetupAt,
    SelectedTrappedSurfaceIncompletenessSemanticsAt,
    ModelTrappedSurfaceSetupAt,
    FocusingUnderCompletenessAt,
    CompactBoundaryUnderCompletenessAt,
    NoncompactCauchyTopologyObstructionAt,
    calculationModel, modelAt, establishedWithoutTheoryModelGrounding]

/-- The complete raw reductio constructed directly in the finite model. -/
def completedReductioRoute :
    establishedWithoutTheoryModelGrounding
      |>.TrappedSurfaceIncompletenessRouteApplicableAt
        establishedWithoutTheoryModelGrounding.calculationModel := by
  refine
    ⟨⟨rfl, trivial, rfl, trivial, trivial, trivial, trivial⟩,
      ⟨rfl, trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro _global _trapped complete
    exact False.elim complete
  · intro _global _trapped complete _focused
    exact False.elim complete
  · intro _global _trapped causalBoundary _compact
    exact causalBoundary

/-- Fresh endpoint obtained from the direct source-countermodel route. -/
def completedSourceCountermodelResult :
    establishedWithoutTheoryModelGrounding
      |>.EstablishedTrappedSurfaceIncompletenessAt
        establishedWithoutTheoryModelGrounding.calculationModel :=
  establishedWithoutTheoryModelGrounding
    |>.applicable_route_establishes_directional_null_incompleteness
      completedReductioRoute

/--
A complete reductio, established result, ordinary structural explanation, and
directional phenomenon do not manufacture a paper-local derivation.
-/
theorem
    complete_reductio_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    (establishedWithoutTheoryModelGrounding
      |>.EstablishedTrappedSurfaceIncompletenessAt
        establishedWithoutTheoryModelGrounding.calculationModel) ∧
      (establishedWithoutTheoryModelGrounding
        |>.TrappedSurfaceIncompletenessRouteApplicableAt
          establishedWithoutTheoryModelGrounding.calculationModel) ∧
        (establishedWithoutTheoryModelGrounding
          |>.RouteStructuralDirectionalNullIncompletenessExplanationAt
            establishedWithoutTheoryModelGrounding.calculationModel) ∧
          ((establishedWithoutTheoryModelGrounding
            |>.toSourceStructuralExplanationContext
              establishedWithoutTheoryModelGrounding.calculationModel
                () (fun _ : Unit => False))
            |>.phenomenonObtains
              establishedWithoutTheoryModelGrounding.calculationModel
                (establishedWithoutTheoryModelGrounding.calculationModel
                  |>.selectedDirectionalNullIncompletenessPhenomenon)
              establishedWithoutTheoryModelGrounding.calculationModel.regime) ∧
            ¬(establishedWithoutTheoryModelGrounding
              |>.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
                establishedWithoutTheoryModelGrounding.calculationModel
                  () (fun _ : Unit => False)) := by
  have ordinary :=
    establishedWithoutTheoryModelGrounding
      |>.applicable_route_realizes_structural_directional_null_incompleteness
        completedReductioRoute
  have phenomenon :
      (establishedWithoutTheoryModelGrounding
        |>.toSourceStructuralExplanationContext
          establishedWithoutTheoryModelGrounding.calculationModel
            () (fun _ : Unit => False))
        |>.phenomenonObtains
          establishedWithoutTheoryModelGrounding.calculationModel
            (establishedWithoutTheoryModelGrounding.calculationModel
              |>.selectedDirectionalNullIncompletenessPhenomenon)
          establishedWithoutTheoryModelGrounding.calculationModel.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (establishedWithoutTheoryModelGrounding
          |>.toStructuralExplanationContext
            establishedWithoutTheoryModelGrounding.calculationModel)
        establishedWithoutTheoryModelGrounding.calculationModel
          (establishedWithoutTheoryModelGrounding.calculationModel
            |>.selectedDirectionalNullIncompletenessPhenomenon)
        establishedWithoutTheoryModelGrounding.calculationModel.regime
          ordinary
  refine
    ⟨completedSourceCountermodelResult, completedReductioRoute,
      ordinary, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def completeStabilityAdmissibleForEstablishedIncompleteness :
    establishedWithoutTheoryModelGrounding
      |>.EstablishedStabilityAdmissibleForIncompletenessTrappingAt
        completeStabilityWithRejectedUpperTrapping
          completeStabilityWithRejectedUpperTrapping.calculationModel := by
  intro _route target
  exact ⟨rfl, target⟩

theorem
    complete_stability_and_incompleteness_route_realizes_nonvacuous_stability_supported_incompleteness :
    establishedWithoutTheoryModelGrounding
      |>.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
        completeStabilityWithRejectedUpperTrapping
          completeStabilityWithRejectedUpperTrapping.calculationModel := by
  apply
    establishedWithoutTheoryModelGrounding
      |>.compatible_stability_and_reductio_inputs_exhibit_nonvacuous_stability_supported_incompleteness
        completeStabilityWithRejectedUpperTrapping
  · exact
      established_stability_without_admissibility_does_not_supply_upper_trapping.1
  · exact completeStabilityAdmissibleForEstablishedIncompleteness
  · exact
      ⟨establishedWithoutTheoryModelGroundingResult.1.1,
        establishedWithoutTheoryModelGroundingResult.1.2.1⟩
  · exact establishedWithoutTheoryModelGroundingResult.2.1
  · exact establishedWithoutTheoryModelGroundingResult.2.2.1
  · exact establishedWithoutTheoryModelGroundingResult.2.2.2.1

def theoryRejectsDirectionalIncompleteness :
    TrappedSurfaceIncompletenessInterpretation
      TestTheory TestWorld Unit TestSpacetime Unit TestSurface TestBoundary
        TestDirection Unit where
  theoryUsesIncompletenessModel := fun _ _ => True
  incompletenessModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .directionalNullIncompleteness => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_reductio_does_not_supply_theory_model_grounding :
    (establishedWithoutTheoryModelGrounding
        |>.EstablishedTrappedSurfaceIncompletenessAt
          establishedWithoutTheoryModelGrounding.calculationModel) ∧
      ¬(establishedWithoutTheoryModelGrounding
        |>.TheoryModelGroundingAt
          theoryRejectsDirectionalIncompleteness
          .selected .selected
            establishedWithoutTheoryModelGrounding.calculationModel) := by
  refine ⟨establishedWithoutTheoryModelGroundingResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      TrappedSurfaceIncompletenessClaim.directionalNullIncompleteness
      ⟨rfl,
        establishedWithoutTheoryModelGrounding
          |>.established_route_is_directional_null_incompleteness
            establishedWithoutTheoryModelGroundingResult⟩
  exact transferred.2

def allIncompletenessClaimsDeclaredTrue :
    TrappedSurfaceIncompletenessInterpretation
      TestTheory TestWorld Unit TestSpacetime Unit TestSurface TestBoundary
        TestDirection Unit where
  theoryUsesIncompletenessModel := fun _ _ => True
  incompletenessModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def completeModelGroundingWithoutTopologyRoute :
    completeWithoutTopologyObstruction.TheoryModelGroundingAt
      allIncompletenessClaimsDeclaredTrue .selected .selected
        completeWithoutTopologyObstruction.calculationModel := by
  apply
    completeWithoutTopologyObstruction.theory_model_inputs_establish_grounding
      allIncompletenessClaimsDeclaredTrue
  · exact
      ⟨energy_trapping_and_focusing_do_not_supply_topology_obstruction.1.1,
        energy_trapping_and_focusing_do_not_supply_topology_obstruction.1.2,
        energy_trapping_and_focusing_do_not_supply_topology_obstruction.2.1.2⟩
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_trapped_surface_route :
    completeWithoutTopologyObstruction.TheoryModelGroundingAt
        allIncompletenessClaimsDeclaredTrue .selected .selected
          completeWithoutTopologyObstruction.calculationModel ∧
      ¬completeWithoutTopologyObstruction.TrappedSurfaceIncompletenessRouteApplicableAt
        completeWithoutTopologyObstruction.calculationModel := by
  refine ⟨completeModelGroundingWithoutTopologyRoute, ?_⟩
  intro route
  exact
    energy_trapping_and_focusing_do_not_supply_topology_obstruction.2.2.2
      route.2.2.2.2

def changedDirectionEstablishedModel :=
  { establishedWithoutTheoryModelGrounding.calculationModel with
      direction := TestDirection.past }

theorem exact_incompleteness_outputs_without_selected_setup_cannot_ground :
    establishedWithoutTheoryModelGrounding.NonvacuousDirectionalNullIncompletenessAt
        changedDirectionEstablishedModel ∧
      ¬establishedWithoutTheoryModelGrounding.SelectedTrappedSurfaceIncompletenessSetupAt
        changedDirectionEstablishedModel ∧
      ¬establishedWithoutTheoryModelGrounding.TheoryModelGroundingAt
        allIncompletenessClaimsDeclaredTrue .selected .selected
          changedDirectionEstablishedModel := by
  have direct :
      establishedWithoutTheoryModelGrounding.NonvacuousDirectionalNullIncompletenessAt
        changedDirectionEstablishedModel := by
    simp [NonvacuousDirectionalNullIncompletenessAt,
      ModelGlobalCausalSetupAt, ModelTrappedSurfaceSetupAt,
      FocusingUnderCompletenessAt, CompactBoundaryUnderCompletenessAt,
      NoncompactCauchyTopologyObstructionAt,
      changedDirectionEstablishedModel, calculationModel, modelAt,
      establishedWithoutTheoryModelGrounding]
  have notSelected :
      ¬establishedWithoutTheoryModelGrounding.SelectedTrappedSurfaceIncompletenessSetupAt
        changedDirectionEstablishedModel := by
    simp [SelectedTrappedSurfaceIncompletenessSetupAt,
      SelectedTrappedSurfaceIncompletenessSemanticsAt,
      changedDirectionEstablishedModel, calculationModel, modelAt,
      establishedWithoutTheoryModelGrounding]
  refine ⟨direct, notSelected, ?_⟩
  intro grounding
  exact notSelected
    (establishedWithoutTheoryModelGrounding
      |>.theory_model_grounding_exposes_selected_incompleteness_setup grounding)

theorem theory_and_world_incompleteness_do_not_reconstruct_trapped_surface_route :
    let model := incompleteWithoutTrapping.calculationModel
    let semantic :=
      incompleteWithoutTrapping.toTheoryModelContext
        allIncompletenessClaimsDeclaredTrue
    let theory := theoryAt TestTheory.selected model
    let world := worldAt TestWorld.selected model
    semantic.theoryEntails
        theory .directionalNullIncompleteness () ∧
      semantic.trueIn
          world .directionalNullIncompleteness () ∧
        ¬incompleteWithoutTrapping.EstablishedTrappedSurfaceIncompletenessAt
          model := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact established.1.2.2.2

theorem all_theory_and_world_incompleteness_claims_do_not_reconstruct_trapped_surface_route :
    let model := incompleteWithoutTrapping.calculationModel
    let semantic :=
      incompleteWithoutTrapping.toTheoryModelContext
        allIncompletenessClaimsDeclaredTrue
    let theory := theoryAt TestTheory.selected model
    let world := worldAt TestWorld.selected model
    (∀ claim,
      semantic.theoryEntails theory claim () ∧
        semantic.trueIn world claim ()) ∧
      ¬incompleteWithoutTrapping.EstablishedTrappedSurfaceIncompletenessAt
        model := by
  dsimp
  constructor
  · intro _
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact established.1.2.2.2

def selectedIncompletenessSemanticsSensitive :
    TrappedSurfaceIncompletenessContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSpacetime := false
  selectedCauchy := false
  selectedSurface := false
  selectedBoundary := false
  selectedDirection := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  nonsingularLorentzian := fun _ _ => True
  timeOriented := fun _ _ => True
  cauchyHypersurfaceIn := fun _ _ _ => True
  hypersurfaceNoncompact := fun _ => True
  nullEnergyCondition := fun _ _ => True
  closedSpacelikeSurfaceIn := fun _ _ _ => True
  trappedToward := fun _ _ _ _ => True
  nullCompleteToward := fun _ _ _ => True
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => True
  causalBoundaryOf := fun _ _ _ _ _ => True
  boundaryCompact := fun _ => True

def selectedIncompletenessSemanticsModel :=
  selectedIncompletenessSemanticsSensitive.calculationModel

def changedDescriptionModel :=
  { selectedIncompletenessSemanticsModel with description := true }

def changedSpacetimeModel :=
  { selectedIncompletenessSemanticsModel with spacetime := true }

def changedCauchyModel :=
  { selectedIncompletenessSemanticsModel with cauchy := true }

def changedSurfaceModel :=
  { selectedIncompletenessSemanticsModel with surface := true }

def changedBoundaryModel :=
  { selectedIncompletenessSemanticsModel with boundary := true }

def changedDirectionModel :=
  { selectedIncompletenessSemanticsModel with direction := true }

def changedRegimeModel :=
  { selectedIncompletenessSemanticsModel with regime := true }

def changedValidityModel :=
  { selectedIncompletenessSemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedNonsingularLorentzianModel :=
  { selectedIncompletenessSemanticsModel with
      nonsingularLorentzian := fun _ _ => False }

def changedTimeOrientationModel :=
  { selectedIncompletenessSemanticsModel with
      timeOriented := fun _ _ => False }

def changedCauchyMembershipModel :=
  { selectedIncompletenessSemanticsModel with
      cauchyHypersurfaceIn := fun _ _ _ => False }

def changedNoncompactnessModel :=
  { selectedIncompletenessSemanticsModel with
      hypersurfaceNoncompact := fun _ => False }

def changedNullEnergyModel :=
  { selectedIncompletenessSemanticsModel with
      nullEnergyCondition := fun _ _ => False }

def changedClosedSurfaceModel :=
  { selectedIncompletenessSemanticsModel with
      closedSpacelikeSurfaceIn := fun _ _ _ => False }

def changedTrappingModel :=
  { selectedIncompletenessSemanticsModel with
      trappedToward := fun _ _ _ _ => False }

def changedNullCompletenessModel :=
  { selectedIncompletenessSemanticsModel with
      nullCompleteToward := fun _ _ _ => False }

def changedFocusingModel :=
  { selectedIncompletenessSemanticsModel with
      orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
        fun _ _ _ _ => False }

def changedCausalBoundaryModel :=
  { selectedIncompletenessSemanticsModel with
      causalBoundaryOf := fun _ _ _ _ _ => False }

def changedBoundaryCompactnessModel :=
  { selectedIncompletenessSemanticsModel with
      boundaryCompact := fun _ => False }

theorem selected_incompleteness_indices_and_relations_are_not_semantically_inert :
    selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          selectedIncompletenessSemanticsModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedDescriptionModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedSpacetimeModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedCauchyModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedSurfaceModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedBoundaryModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedDirectionModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedRegimeModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedValidityModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedNonsingularLorentzianModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedTimeOrientationModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedCauchyMembershipModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedNoncompactnessModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedNullEnergyModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedClosedSurfaceModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedTrappingModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedNullCompletenessModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedFocusingModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedCausalBoundaryModel ∧
      ¬selectedIncompletenessSemanticsSensitive.SelectedTrappedSurfaceIncompletenessSemanticsAt
          changedBoundaryCompactnessModel := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.description selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.spacetime selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.cauchy selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.surface selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.boundary selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.direction selected
    cases changed
  · intro selected
    have changed := congrArg
      TrappedSurfaceIncompletenessCalculationModel.regime selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.validity.validAt false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.nonsingularLorentzian false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.timeOriented false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.cauchyHypersurfaceIn false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.hypersurfaceNoncompact false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.nullEnergyCondition false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.closedSpacelikeSurfaceIn false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.trappedToward false false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.nullCompleteToward false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.orthogonalNullCongruencesFocusAtFiniteAffineParameter
          false false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.causalBoundaryOf false false false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.boundaryCompact false) selected
    change False = True at changed
    exact Eq.mpr changed trivial

/--
This finite model realizes the actual side of the reductio: the global setup
and trapped surface hold while directional null completeness is false. The
focusing, compact-boundary, and topology clauses remain conditional laws, so
the model does not pretend that the discharged complete branch is actual.
-/
def directIncompletenessContext :
    TrappedSurfaceIncompletenessContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSpacetime := false
  selectedCauchy := false
  selectedSurface := false
  selectedBoundary := false
  selectedDirection := false
  selectedRegime := false
  validity := {
    validAt := fun description regime =>
      description = false ∧ regime = false
  }
  nonsingularLorentzian := fun spacetime regime =>
    spacetime = false ∧ regime = false
  timeOriented := fun spacetime regime =>
    spacetime = false ∧ regime = false
  cauchyHypersurfaceIn := fun cauchy spacetime regime =>
    cauchy = false ∧ spacetime = false ∧ regime = false
  hypersurfaceNoncompact := fun cauchy => cauchy = false
  nullEnergyCondition := fun spacetime regime =>
    spacetime = false ∧ regime = false
  closedSpacelikeSurfaceIn := fun surface spacetime regime =>
    surface = false ∧ spacetime = false ∧ regime = false
  trappedToward := fun surface direction spacetime regime =>
    surface = false ∧
      direction = false ∧ spacetime = false ∧ regime = false
  nullCompleteToward := fun spacetime direction regime =>
    spacetime = true ∨ direction = true ∨ regime = true
  orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
    fun _ _ _ _ => True
  causalBoundaryOf := fun _ _ _ _ _ => False
  boundaryCompact := fun _ => False

def directIncompletenessModel :
    TrappedSurfaceIncompletenessCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  directIncompletenessContext.calculationModel

theorem
    direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness :
    directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
      directIncompletenessModel := by
  simp [
    NonvacuousDirectionalNullIncompletenessAt,
    ModelGlobalCausalSetupAt, ModelTrappedSurfaceSetupAt,
    FocusingUnderCompletenessAt, CompactBoundaryUnderCompletenessAt,
    NoncompactCauchyTopologyObstructionAt,
    directIncompletenessModel, directIncompletenessContext,
    calculationModel, modelAt]

/--
Directional incompleteness by itself does not manufacture a nonvacuous
stability route for the trapped surface that entered the reductio.
-/
theorem
    nonvacuous_incompleteness_without_nonvacuous_stability_is_not_stability_supported :
    directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
        directIncompletenessModel ∧
      ¬(directIncompletenessContext
        |>.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
          TrappedSurfaceStabilityContext.Countermodels.vacuousCalculationWithoutSetups
            TrappedSurfaceStabilityContext.Countermodels.vacuousCalculationWithoutSetups.calculationModel) := by
  refine
    ⟨direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness,
      ?_⟩
  intro composite
  exact
    (TrappedSurfaceStabilityContext.Countermodels.implication_valued_calculation_without_setups_is_not_directly_nonvacuous).2
      composite.1

inductive DirectRealizedIncompletenessIndex where
  | description
  | spacetime
  | cauchy
  | surface
  | direction
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectRealizedIncompletenessIndex
    (index : DirectRealizedIncompletenessIndex) :
    TrappedSurfaceIncompletenessCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directIncompletenessModel with description := true }
  | .spacetime => { directIncompletenessModel with spacetime := true }
  | .cauchy => { directIncompletenessModel with cauchy := true }
  | .surface => { directIncompletenessModel with surface := true }
  | .direction => { directIncompletenessModel with direction := true }
  | .regime => { directIncompletenessModel with regime := true }

inductive DirectRealizedIncompletenessRelation where
  | validity
  | nonsingularLorentzian
  | timeOrientation
  | cauchyMembership
  | noncompactness
  | nullEnergy
  | closedSurface
  | trapping
  | nullCompleteness
deriving DecidableEq, Repr

def modelWithChangedDirectRealizedIncompletenessRelation
    (relation : DirectRealizedIncompletenessRelation) :
    TrappedSurfaceIncompletenessCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directIncompletenessModel with
          validity := { validAt := fun _ _ => False } }
  | .nonsingularLorentzian =>
      { directIncompletenessModel with
          nonsingularLorentzian := fun _ _ => False }
  | .timeOrientation =>
      { directIncompletenessModel with timeOriented := fun _ _ => False }
  | .cauchyMembership =>
      { directIncompletenessModel with
          cauchyHypersurfaceIn := fun _ _ _ => False }
  | .noncompactness =>
      { directIncompletenessModel with
          hypersurfaceNoncompact := fun _ => False }
  | .nullEnergy =>
      { directIncompletenessModel with
          nullEnergyCondition := fun _ _ => False }
  | .closedSurface =>
      { directIncompletenessModel with
          closedSpacelikeSurfaceIn := fun _ _ _ => False }
  | .trapping =>
      { directIncompletenessModel with
          trappedToward := fun _ _ _ _ => False }
  | .nullCompleteness =>
      { directIncompletenessModel with
          nullCompleteToward := fun _ _ _ => True }

theorem
    every_realized_incompleteness_index_directly_changes_nonvacuous_incompleteness :
    ∀ index : DirectRealizedIncompletenessIndex,
      directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          directIncompletenessModel ∧
        ¬directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          (modelWithChangedDirectRealizedIncompletenessIndex index) := by
  intro index
  constructor
  · exact
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness
  · cases index <;>
      simp [
        NonvacuousDirectionalNullIncompletenessAt,
        ModelGlobalCausalSetupAt, ModelTrappedSurfaceSetupAt,
        FocusingUnderCompletenessAt, CompactBoundaryUnderCompletenessAt,
        NoncompactCauchyTopologyObstructionAt,
        modelWithChangedDirectRealizedIncompletenessIndex,
        directIncompletenessModel, directIncompletenessContext,
        calculationModel, modelAt]

theorem
    every_realized_incompleteness_relation_directly_changes_nonvacuous_incompleteness :
    ∀ relation : DirectRealizedIncompletenessRelation,
      directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          directIncompletenessModel ∧
        ¬directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          (modelWithChangedDirectRealizedIncompletenessRelation relation) := by
  intro relation
  constructor
  · exact
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness
  · cases relation <;>
      simp [
        NonvacuousDirectionalNullIncompletenessAt,
        ModelGlobalCausalSetupAt, ModelTrappedSurfaceSetupAt,
        FocusingUnderCompletenessAt, CompactBoundaryUnderCompletenessAt,
        NoncompactCauchyTopologyObstructionAt,
        modelWithChangedDirectRealizedIncompletenessRelation,
        directIncompletenessModel, directIncompletenessContext,
        calculationModel, modelAt]

theorem
    all_fifteen_realized_incompleteness_components_directly_change_nonvacuous_incompleteness :
    directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
        directIncompletenessModel ∧
      (∀ index : DirectRealizedIncompletenessIndex,
        ¬directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          (modelWithChangedDirectRealizedIncompletenessIndex index)) ∧
        ∀ relation : DirectRealizedIncompletenessRelation,
          ¬directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
            (modelWithChangedDirectRealizedIncompletenessRelation relation) := by
  constructor
  · exact
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness
  constructor
  · intro index
    exact
      (every_realized_incompleteness_index_directly_changes_nonvacuous_incompleteness
        index).2
  · intro relation
    exact
      (every_realized_incompleteness_relation_directly_changes_nonvacuous_incompleteness
        relation).2

/--
The boundary index and three bridge-only relations live in the discharged
complete branch. They remain exact selected-model data, but changing one of
them alone need not alter the realized incomplete endpoint.
-/
inductive DischargedReductioComponent where
  | boundary
  | focusing
  | causalBoundary
  | boundaryCompactness
deriving DecidableEq, Repr

def modelWithChangedDischargedReductioComponent
    (component : DischargedReductioComponent) :
    TrappedSurfaceIncompletenessCalculationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  match component with
  | .boundary => { directIncompletenessModel with boundary := true }
  | .focusing =>
      { directIncompletenessModel with
          orthogonalNullCongruencesFocusAtFiniteAffineParameter :=
            fun _ _ _ _ => False }
  | .causalBoundary =>
      { directIncompletenessModel with
          causalBoundaryOf := fun _ _ _ _ _ => True }
  | .boundaryCompactness =>
      { directIncompletenessModel with
          boundaryCompact := fun _ => True }

theorem
    discharged_reductio_components_are_not_individually_direct_facts :
    ∀ component : DischargedReductioComponent,
      directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          directIncompletenessModel ∧
        directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
          (modelWithChangedDischargedReductioComponent component) := by
  intro component
  constructor
  · exact
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness
  · cases component <;>
      simp [
        NonvacuousDirectionalNullIncompletenessAt,
        ModelGlobalCausalSetupAt, ModelTrappedSurfaceSetupAt,
        FocusingUnderCompletenessAt, CompactBoundaryUnderCompletenessAt,
        NoncompactCauchyTopologyObstructionAt,
        modelWithChangedDischargedReductioComponent,
        directIncompletenessModel, directIncompletenessContext,
        calculationModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalTrappedSurfaceSource where
  | penrose1965NonsphericalCollapse
  | hawking1965OpenCosmology
deriving DecidableEq, Repr

inductive PhysicalTrappedSurfaceGeometry where
  | nonsphericalGravitationalCollapse
  | spatiallyFlatCosmology
  | negativelyCurvedOpenCosmology
  | positivelyCurvedClosedCosmology
deriving DecidableEq, Repr

inductive PhysicalTrappedSurfaceDirection where
  | future
  | past
deriving DecidableEq, Repr

inductive PhysicalTrappedSurfaceGlobalRoute where
  | directNoncompactCauchy
  | noncompactCoveringCauchy
  | timelikeMatterFlowReplacement
deriving DecidableEq, Repr

inductive PhysicalTrappedSurfaceSourceBridge where
  | penroseBothFutureNullFamiliesConvergeOnClosedTrappedSurface
  | penroseTimelikePositiveEnergyControlsNullRicciFocusing
  | penroseOpticalScalarShearAndRicciGiveFiniteAffineCaustic
  | penroseCompactBoundaryExistsOnlyOnDischargedCompleteBranch
  | penroseDegreeOneProjectionContradictsNoncompactCauchySurface
  | penroseDirectionalIncompletenessDoesNotEstablishCurvatureBlowup
  | hawkingBothPastNullConvergencesRetainOppositeRadialSigns
  | hawkingPositiveDensityAndFlatOrOpenCurvaturePermitLargeTrappedSpheres
  | hawkingStrictConvergenceMarginSurvivesControlledIrregularities
  | hawkingCompactHyperbolicSliceRequiresNoncompactCoveringBridge
  | hawkingCoveringIncompletenessRequiresDescentToOriginalSpacetime
  | hawkingMatterFlowConditionsCanReplaceCauchyHypothesis
  | hawkingPastIncompletenessDoesNotEstablishFutureOrClosedUniverse
deriving DecidableEq, Repr

inductive PhysicalTrappedSurfaceInterpretiveClaim where
  | selectedDirectionalNullIncompletenessIsEstablished
  | incompletenessAutomaticallyProvesCurvatureDivergence
  | futureCollapseIncompletenessAutomaticallyProvesBlackHoleExistence
  | compactBoundaryUnderCompletenessIsAnActualBoundaryFact
  | quotedCollapseCalculationAssumesExactSphericalSymmetry
  | onePositiveNullConvergenceIsAlreadyATrappedSurface
  | nonnegativeConvergenceWithoutStrictMarginSurvivesPerturbations
  | compactHyperbolicSliceIsItselfNoncompact
  | coveringSpaceIncompletenessDescendsWithoutIndependentBridge
  | matterFlowReplacementRequiresNoGlobalHypotheses
  | pastCosmologicalIncompletenessProvesFutureIncompleteness
  | flatAndOpenCosmologyResultAlsoEstablishesClosedUniverse
deriving DecidableEq, Repr

structure PhysicalTrappedSurfaceReadout where
  source : PhysicalTrappedSurfaceSource
  geometry : PhysicalTrappedSurfaceGeometry
  direction : PhysicalTrappedSurfaceDirection
  globalRoute : PhysicalTrappedSurfaceGlobalRoute
  spacetimeNonsingular : Bool
  timeOrientable : Bool
  einsteinFieldEquationsAssumed : Bool
  positiveLocalEnergy : Bool
  nullRicciFocusingDerived : Bool
  closedSpacelikeSurface : Bool
  highSymmetryAssumed : Bool
  controlledDepartureFromSymmetry : Bool
  cauchySurfaceAssumed : Bool
  cauchySurfaceNoncompact : Bool
  originalSpatialSliceCompact : Bool
  coveringSpaceUsed : Bool
  coveringSpaceNoncompact : Bool
  coveringIncompletenessDescends : Bool
  uniqueTimelikeMatterFlow : Bool
  coveringHasNoClosedTimelikeLines : Bool
  completeConnectedNoncompactSlice : Bool
  positiveDensityLowerBound : Bool
  normalFlowScalarProductBounded : Bool
  matterFlowReplacementBridgeEstablished : Bool
  inwardNullConvergence : ℚ
  outwardNullConvergence : ℚ
  strictConvergenceMargin : ℚ
  initialAffineParameter : ℚ
  causticAffineParameter : ℚ
  opticalAreaRoot : ℚ
  opticalShearSquared : ℚ
  opticalRicciFocusing : ℚ
  opticalSecondAreaRootDerivative : ℚ
  completenessAssumedOnlyForReductio : Bool
  actualDirectionalNullIncomplete : Bool
  oppositeDirectionalNullIncomplete : Bool
  focusingDerivedUnderCompleteness : Bool
  boundaryCompactUnderCompleteness : Bool
  actualBoundaryCompactnessEstablished : Bool
  degreeOneCauchyProjection : Bool
  topologyContradictionDerived : Bool
  curvatureIndex : ℚ
  scaleFactor : ℚ
  scaleFactorDerivative : ℚ
  comovingSphereRadius : ℚ
  matterDensity : ℚ
  radialRadicand : ℚ
  radialRoot : ℚ
  densityRoot : ℚ
  expansionConvergenceTerm : ℚ
  radialConvergenceTerm : ℚ
  perturbationSize : ℚ
  perturbedInwardConvergence : ℚ
  perturbedOutwardConvergence : ℚ
  strictMarginPreservedUnderPerturbation : Bool
  exactHomogeneityRequired : Bool
  cosmologicalConstantIncluded : Bool
  curvatureDivergenceEstablished : Bool
  blackHoleExistenceEstablished : Bool
  futureIncompletenessEstablished : Bool
  closedUniverseExtensionEstablished : Bool
  physicalAlternativeUniquelySelected : Bool

noncomputable def physicalPenrose1965FutureCollapseReadout :
    PhysicalTrappedSurfaceReadout where
  source := .penrose1965NonsphericalCollapse
  geometry := .nonsphericalGravitationalCollapse
  direction := .future
  globalRoute := .directNoncompactCauchy
  spacetimeNonsingular := true
  timeOrientable := true
  einsteinFieldEquationsAssumed := true
  positiveLocalEnergy := true
  nullRicciFocusingDerived := true
  closedSpacelikeSurface := true
  highSymmetryAssumed := false
  controlledDepartureFromSymmetry := true
  cauchySurfaceAssumed := true
  cauchySurfaceNoncompact := true
  originalSpatialSliceCompact := false
  coveringSpaceUsed := false
  coveringSpaceNoncompact := false
  coveringIncompletenessDescends := false
  uniqueTimelikeMatterFlow := false
  coveringHasNoClosedTimelikeLines := false
  completeConnectedNoncompactSlice := false
  positiveDensityLowerBound := false
  normalFlowScalarProductBounded := false
  matterFlowReplacementBridgeEstablished := false
  inwardNullConvergence := 2
  outwardNullConvergence := 1
  strictConvergenceMargin := 1
  initialAffineParameter := 0
  causticAffineParameter := 1
  opticalAreaRoot := 1
  opticalShearSquared := 1 / 4
  opticalRicciFocusing := 3 / 4
  opticalSecondAreaRootDerivative := -1
  completenessAssumedOnlyForReductio := true
  actualDirectionalNullIncomplete := true
  oppositeDirectionalNullIncomplete := false
  focusingDerivedUnderCompleteness := true
  boundaryCompactUnderCompleteness := true
  actualBoundaryCompactnessEstablished := false
  degreeOneCauchyProjection := true
  topologyContradictionDerived := true
  curvatureIndex := 0
  scaleFactor := 0
  scaleFactorDerivative := 0
  comovingSphereRadius := 0
  matterDensity := 0
  radialRadicand := 0
  radialRoot := 0
  densityRoot := 0
  expansionConvergenceTerm := 0
  radialConvergenceTerm := 0
  perturbationSize := 0
  perturbedInwardConvergence := 0
  perturbedOutwardConvergence := 0
  strictMarginPreservedUnderPerturbation := false
  exactHomogeneityRequired := false
  cosmologicalConstantIncluded := false
  curvatureDivergenceEstablished := false
  blackHoleExistenceEstablished := false
  futureIncompletenessEstablished := true
  closedUniverseExtensionEstablished := false
  physicalAlternativeUniquelySelected := false

noncomputable def physicalHawking1965OpenCoveringReadout :
    PhysicalTrappedSurfaceReadout where
  source := .hawking1965OpenCosmology
  geometry := .negativelyCurvedOpenCosmology
  direction := .past
  globalRoute := .noncompactCoveringCauchy
  spacetimeNonsingular := true
  timeOrientable := true
  einsteinFieldEquationsAssumed := true
  positiveLocalEnergy := true
  nullRicciFocusingDerived := true
  closedSpacelikeSurface := true
  highSymmetryAssumed := false
  controlledDepartureFromSymmetry := true
  cauchySurfaceAssumed := true
  cauchySurfaceNoncompact := true
  originalSpatialSliceCompact := true
  coveringSpaceUsed := true
  coveringSpaceNoncompact := true
  coveringIncompletenessDescends := true
  uniqueTimelikeMatterFlow := false
  coveringHasNoClosedTimelikeLines := false
  completeConnectedNoncompactSlice := false
  positiveDensityLowerBound := false
  normalFlowScalarProductBounded := false
  matterFlowReplacementBridgeEstablished := false
  inwardNullConvergence := 3 / 2
  outwardNullConvergence := 13 / 2
  strictConvergenceMargin := 1
  initialAffineParameter := 0
  causticAffineParameter := 1
  opticalAreaRoot := 0
  opticalShearSquared := 0
  opticalRicciFocusing := 0
  opticalSecondAreaRootDerivative := 0
  completenessAssumedOnlyForReductio := true
  actualDirectionalNullIncomplete := true
  oppositeDirectionalNullIncomplete := false
  focusingDerivedUnderCompleteness := true
  boundaryCompactUnderCompleteness := true
  actualBoundaryCompactnessEstablished := false
  degreeOneCauchyProjection := true
  topologyContradictionDerived := true
  curvatureIndex := -1
  scaleFactor := 1
  scaleFactorDerivative := 2
  comovingSphereRadius := 4 / 3
  matterDensity := 9
  radialRadicand := 25 / 9
  radialRoot := 5 / 3
  densityRoot := 2
  expansionConvergenceTerm := 4
  radialConvergenceTerm := 5 / 2
  perturbationSize := 1 / 4
  perturbedInwardConvergence := 5 / 4
  perturbedOutwardConvergence := 25 / 4
  strictMarginPreservedUnderPerturbation := true
  exactHomogeneityRequired := false
  cosmologicalConstantIncluded := false
  curvatureDivergenceEstablished := false
  blackHoleExistenceEstablished := false
  futureIncompletenessEstablished := false
  closedUniverseExtensionEstablished := false
  physicalAlternativeUniquelySelected := false

noncomputable def physicalHawking1965FlatUniverseReadout :
    PhysicalTrappedSurfaceReadout :=
  { physicalHawking1965OpenCoveringReadout with
    geometry := .spatiallyFlatCosmology
    globalRoute := .directNoncompactCauchy
    originalSpatialSliceCompact := false
    coveringSpaceUsed := false
    coveringSpaceNoncompact := false
    coveringIncompletenessDescends := false
    inwardNullConvergence := 1
    outwardNullConvergence := 3
    strictConvergenceMargin := 1 / 2
    curvatureIndex := 0
    scaleFactorDerivative := 1
    comovingSphereRadius := 2
    matterDensity := 3
    radialRadicand := 1
    radialRoot := 1
    densityRoot := 1
    expansionConvergenceTerm := 2
    radialConvergenceTerm := 1
    perturbedInwardConvergence := 3 / 4
    perturbedOutwardConvergence := 11 / 4 }

noncomputable def physicalHawking1965MatterFlowReplacementReadout :
    PhysicalTrappedSurfaceReadout :=
  { physicalHawking1965OpenCoveringReadout with
    globalRoute := .timelikeMatterFlowReplacement
    cauchySurfaceAssumed := false
    uniqueTimelikeMatterFlow := true
    coveringHasNoClosedTimelikeLines := true
    completeConnectedNoncompactSlice := true
    positiveDensityLowerBound := true
    normalFlowScalarProductBounded := true
    matterFlowReplacementBridgeEstablished := true }

def PhysicalTrappedSurfaceGlobalRouteAt
    (readout : PhysicalTrappedSurfaceReadout) : Prop :=
  readout.spacetimeNonsingular = true ∧
    readout.timeOrientable = true ∧
      readout.einsteinFieldEquationsAssumed = true ∧
        readout.positiveLocalEnergy = true ∧
          readout.nullRicciFocusingDerived = true ∧
            match readout.globalRoute with
            | .directNoncompactCauchy =>
                readout.cauchySurfaceAssumed = true ∧
                  readout.cauchySurfaceNoncompact = true ∧
                    readout.coveringSpaceUsed = false
            | .noncompactCoveringCauchy =>
                readout.cauchySurfaceAssumed = true ∧
                  readout.originalSpatialSliceCompact = true ∧
                    readout.coveringSpaceUsed = true ∧
                      readout.coveringSpaceNoncompact = true ∧
                        readout.cauchySurfaceNoncompact = true ∧
                          readout.coveringIncompletenessDescends = true
            | .timelikeMatterFlowReplacement =>
                readout.cauchySurfaceAssumed = false ∧
                  readout.uniqueTimelikeMatterFlow = true ∧
                    readout.coveringHasNoClosedTimelikeLines = true ∧
                      readout.completeConnectedNoncompactSlice = true ∧
                        readout.positiveDensityLowerBound = true ∧
                          readout.normalFlowScalarProductBounded = true ∧
                            readout.matterFlowReplacementBridgeEstablished = true

def PhysicalDirectionalTrappedIncompletenessAt
    (readout : PhysicalTrappedSurfaceReadout) : Prop :=
  PhysicalTrappedSurfaceGlobalRouteAt readout ∧
    readout.closedSpacelikeSurface = true ∧
      0 < readout.strictConvergenceMargin ∧
        readout.strictConvergenceMargin ≤ readout.inwardNullConvergence ∧
          readout.strictConvergenceMargin ≤ readout.outwardNullConvergence ∧
            readout.completenessAssumedOnlyForReductio = true ∧
              readout.focusingDerivedUnderCompleteness = true ∧
                readout.boundaryCompactUnderCompleteness = true ∧
                  readout.actualBoundaryCompactnessEstablished = false ∧
                    readout.degreeOneCauchyProjection = true ∧
                      readout.topologyContradictionDerived = true ∧
                        readout.actualDirectionalNullIncomplete = true ∧
                          readout.oppositeDirectionalNullIncomplete = false ∧
                            directIncompletenessContext.NonvacuousDirectionalNullIncompletenessAt
                              directIncompletenessModel

def PhysicalPenroseFutureCollapseAt
    (readout : PhysicalTrappedSurfaceReadout) : Prop :=
  readout.source = .penrose1965NonsphericalCollapse ∧
    readout.geometry = .nonsphericalGravitationalCollapse ∧
      readout.direction = .future ∧
        readout.globalRoute = .directNoncompactCauchy ∧
          PhysicalDirectionalTrappedIncompletenessAt readout ∧
            readout.highSymmetryAssumed = false ∧
              readout.controlledDepartureFromSymmetry = true ∧
                readout.initialAffineParameter = 0 ∧
                  readout.initialAffineParameter < readout.causticAffineParameter ∧
                    0 < readout.opticalAreaRoot ∧
                      0 ≤ readout.opticalShearSquared ∧
                        0 ≤ readout.opticalRicciFocusing ∧
                          readout.opticalSecondAreaRootDerivative =
                              -readout.opticalAreaRoot *
                                (readout.opticalShearSquared +
                                  readout.opticalRicciFocusing) ∧
                            readout.futureIncompletenessEstablished = true ∧
                              readout.curvatureDivergenceEstablished = false ∧
                                readout.blackHoleExistenceEstablished = false ∧
                                  readout.physicalAlternativeUniquelySelected = false

def PhysicalHawkingPastCosmologyAt
    (readout : PhysicalTrappedSurfaceReadout) : Prop :=
  readout.source = .hawking1965OpenCosmology ∧
    readout.direction = .past ∧
      ((readout.geometry = .spatiallyFlatCosmology ∧
          readout.curvatureIndex = 0) ∨
        (readout.geometry = .negativelyCurvedOpenCosmology ∧
          readout.curvatureIndex = -1)) ∧
        PhysicalDirectionalTrappedIncompletenessAt readout ∧
          0 < readout.scaleFactor ∧
            0 < readout.scaleFactorDerivative ∧
              0 < readout.comovingSphereRadius ∧
                0 < readout.matterDensity ∧
                  readout.radialRadicand =
                      1 - readout.curvatureIndex *
                        readout.comovingSphereRadius ^ 2 ∧
                    0 ≤ readout.radialRoot ∧
                      readout.radialRoot ^ 2 = readout.radialRadicand ∧
                        0 ≤ readout.densityRoot ∧
                          readout.densityRoot ^ 2 =
                              readout.matterDensity * readout.scaleFactor ^ 2 / 3 -
                                readout.curvatureIndex ∧
                            3 * (readout.curvatureIndex +
                                  readout.scaleFactorDerivative ^ 2) /
                                readout.scaleFactor ^ 2 = readout.matterDensity ∧
                              readout.expansionConvergenceTerm =
                                  2 * readout.scaleFactorDerivative /
                                    readout.scaleFactor ∧
                                readout.expansionConvergenceTerm =
                                    2 * readout.densityRoot / readout.scaleFactor ∧
                                  readout.radialConvergenceTerm =
                                      2 * readout.radialRoot /
                                        (readout.comovingSphereRadius *
                                          readout.scaleFactor) ∧
                                    readout.inwardNullConvergence =
                                        readout.expansionConvergenceTerm -
                                          readout.radialConvergenceTerm ∧
                                      readout.outwardNullConvergence =
                                          readout.expansionConvergenceTerm +
                                            readout.radialConvergenceTerm ∧
                                        0 < readout.perturbationSize ∧
                                          readout.perturbationSize <
                                              readout.strictConvergenceMargin ∧
                                            |readout.perturbedInwardConvergence -
                                                readout.inwardNullConvergence| ≤
                                              readout.perturbationSize ∧
                                              |readout.perturbedOutwardConvergence -
                                                  readout.outwardNullConvergence| ≤
                                                readout.perturbationSize ∧
                                                0 < readout.perturbedInwardConvergence ∧
                                                  0 < readout.perturbedOutwardConvergence ∧
                                                    readout.strictMarginPreservedUnderPerturbation = true ∧
                                                      readout.exactHomogeneityRequired = false ∧
                                                        readout.cosmologicalConstantIncluded = false ∧
                                                          readout.futureIncompletenessEstablished = false ∧
                                                            readout.curvatureDivergenceEstablished = false ∧
                                                              readout.closedUniverseExtensionEstablished = false

def PhysicalSourceTrappedSurfaceIncompletenessAt
    (source : PhysicalTrappedSurfaceSource)
    (readout : PhysicalTrappedSurfaceReadout) : Prop :=
  readout.source = source ∧
    PhysicalDirectionalTrappedIncompletenessAt readout ∧
      ((source = .penrose1965NonsphericalCollapse ∧
          PhysicalPenroseFutureCollapseAt readout) ∨
        (source = .hawking1965OpenCosmology ∧
          PhysicalHawkingPastCosmologyAt readout))

def physicalTrappedSurfaceSourceBridges :
    PhysicalTrappedSurfaceSource → List PhysicalTrappedSurfaceSourceBridge
  | .penrose1965NonsphericalCollapse =>
      [.penroseBothFutureNullFamiliesConvergeOnClosedTrappedSurface,
        .penroseTimelikePositiveEnergyControlsNullRicciFocusing,
        .penroseOpticalScalarShearAndRicciGiveFiniteAffineCaustic,
        .penroseCompactBoundaryExistsOnlyOnDischargedCompleteBranch,
        .penroseDegreeOneProjectionContradictsNoncompactCauchySurface,
        .penroseDirectionalIncompletenessDoesNotEstablishCurvatureBlowup]
  | .hawking1965OpenCosmology =>
      [.hawkingBothPastNullConvergencesRetainOppositeRadialSigns,
        .hawkingPositiveDensityAndFlatOrOpenCurvaturePermitLargeTrappedSpheres,
        .hawkingStrictConvergenceMarginSurvivesControlledIrregularities,
        .hawkingCompactHyperbolicSliceRequiresNoncompactCoveringBridge,
        .hawkingCoveringIncompletenessRequiresDescentToOriginalSpacetime,
        .hawkingMatterFlowConditionsCanReplaceCauchyHypothesis,
        .hawkingPastIncompletenessDoesNotEstablishFutureOrClosedUniverse]

def physicalTrappedSurfaceInterpretationPossibility :
    PossibilityStatusContext
      PhysicalTrappedSurfaceInterpretiveClaim PhysicalTrappedSurfaceSource where
  consideredPossibleAt
    | .incompletenessAutomaticallyProvesCurvatureDivergence,
        .penrose1965NonsphericalCollapse => True
    | .futureCollapseIncompletenessAutomaticallyProvesBlackHoleExistence,
        .penrose1965NonsphericalCollapse => True
    | .compactBoundaryUnderCompletenessIsAnActualBoundaryFact,
        .penrose1965NonsphericalCollapse => True
    | .quotedCollapseCalculationAssumesExactSphericalSymmetry,
        .penrose1965NonsphericalCollapse => True
    | .onePositiveNullConvergenceIsAlreadyATrappedSurface,
        .hawking1965OpenCosmology => True
    | .nonnegativeConvergenceWithoutStrictMarginSurvivesPerturbations,
        .hawking1965OpenCosmology => True
    | .compactHyperbolicSliceIsItselfNoncompact,
        .hawking1965OpenCosmology => True
    | .coveringSpaceIncompletenessDescendsWithoutIndependentBridge,
        .hawking1965OpenCosmology => True
    | .matterFlowReplacementRequiresNoGlobalHypotheses,
        .hawking1965OpenCosmology => True
    | .pastCosmologicalIncompletenessProvesFutureIncompleteness,
        .hawking1965OpenCosmology => True
    | .flatAndOpenCosmologyResultAlsoEstablishesClosedUniverse,
        .hawking1965OpenCosmology => True
    | _, _ => False

def physicalTrappedSurfaceInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalTrappedSurfaceInterpretiveClaim PhysicalTrappedSurfaceSource where
  establishedAt claim _ :=
    claim = .selectedDirectionalNullIncompletenessIsEstablished

noncomputable def physicalPenrosePastDirectionControl :=
  { physicalPenrose1965FutureCollapseReadout with direction := .past }

noncomputable def physicalPenroseMissingPositiveEnergyControl :=
  { physicalPenrose1965FutureCollapseReadout with positiveLocalEnergy := false }

noncomputable def physicalPenroseMissingFieldEquationControl :=
  { physicalPenrose1965FutureCollapseReadout with
    einsteinFieldEquationsAssumed := false }

noncomputable def physicalPenroseCompactCauchyControl :=
  { physicalPenrose1965FutureCollapseReadout with
    cauchySurfaceNoncompact := false }

noncomputable def physicalPenroseMissingRicciFocusingControl :=
  { physicalPenrose1965FutureCollapseReadout with opticalRicciFocusing := 0 }

noncomputable def physicalPenroseNoFiniteCausticControl :=
  { physicalPenrose1965FutureCollapseReadout with causticAffineParameter := 0 }

noncomputable def physicalPenroseActuallyCompactBoundaryControl :=
  { physicalPenrose1965FutureCollapseReadout with
    actualBoundaryCompactnessEstablished := true }

noncomputable def physicalPenroseExactSymmetryControl :=
  { physicalPenrose1965FutureCollapseReadout with highSymmetryAssumed := true }

noncomputable def physicalPenroseCurvatureDivergenceControl :=
  { physicalPenrose1965FutureCollapseReadout with
    curvatureDivergenceEstablished := true }

noncomputable def physicalPenroseBlackHoleControl :=
  { physicalPenrose1965FutureCollapseReadout with
    blackHoleExistenceEstablished := true }

noncomputable def physicalPenroseOppositeDirectionControl :=
  { physicalPenrose1965FutureCollapseReadout with
    oppositeDirectionalNullIncomplete := true }

noncomputable def physicalHawkingFutureDirectionControl :=
  { physicalHawking1965OpenCoveringReadout with direction := .future }

noncomputable def physicalHawkingClosedCurvatureControl :=
  { physicalHawking1965OpenCoveringReadout with
    geometry := .positivelyCurvedClosedCosmology
    curvatureIndex := 1 }

noncomputable def physicalHawkingZeroMatterDensityControl :=
  { physicalHawking1965OpenCoveringReadout with matterDensity := 0 }

noncomputable def physicalHawkingWrongInwardConvergenceControl :=
  { physicalHawking1965OpenCoveringReadout with inwardNullConvergence := 13 / 2 }

noncomputable def physicalHawkingOneUntrappedNullFamilyControl :=
  { physicalHawking1965OpenCoveringReadout with inwardNullConvergence := 0 }

noncomputable def physicalHawkingZeroConvergenceMarginControl :=
  { physicalHawking1965OpenCoveringReadout with strictConvergenceMargin := 0 }

noncomputable def physicalHawkingUncontrolledPerturbationControl :=
  { physicalHawking1965OpenCoveringReadout with perturbationSize := 1 }

noncomputable def physicalHawkingPerturbationDestroysTrappingControl :=
  { physicalHawking1965OpenCoveringReadout with
    perturbedInwardConvergence := -1 / 4 }

noncomputable def physicalHawkingMissingCoveringSpaceControl :=
  { physicalHawking1965OpenCoveringReadout with coveringSpaceUsed := false }

noncomputable def physicalHawkingMissingCoveringDescentControl :=
  { physicalHawking1965OpenCoveringReadout with
    coveringIncompletenessDescends := false }

noncomputable def physicalHawkingCompactSliceTreatedAsNoncompactControl :=
  { physicalHawking1965OpenCoveringReadout with
    originalSpatialSliceCompact := false }

noncomputable def physicalHawkingMissingMatterFlowControl :=
  { physicalHawking1965MatterFlowReplacementReadout with
    uniqueTimelikeMatterFlow := false }

noncomputable def physicalHawkingMissingReplacementBridgeControl :=
  { physicalHawking1965MatterFlowReplacementReadout with
    matterFlowReplacementBridgeEstablished := false }

noncomputable def physicalHawkingActuallyCompactBoundaryControl :=
  { physicalHawking1965OpenCoveringReadout with
    actualBoundaryCompactnessEstablished := true }

noncomputable def physicalHawkingFutureIncompletenessControl :=
  { physicalHawking1965OpenCoveringReadout with
    futureIncompletenessEstablished := true }

noncomputable def physicalHawkingCurvatureDivergenceControl :=
  { physicalHawking1965OpenCoveringReadout with
    curvatureDivergenceEstablished := true }

noncomputable def physicalHawkingClosedUniverseExtensionControl :=
  { physicalHawking1965OpenCoveringReadout with
    closedUniverseExtensionEstablished := true }

theorem physical_penrose_future_collapse_reductio_is_nonvacuous :
    PhysicalSourceTrappedSurfaceIncompletenessAt
        .penrose1965NonsphericalCollapse
          physicalPenrose1965FutureCollapseReadout ∧
      PhysicalPenroseFutureCollapseAt
        physicalPenrose1965FutureCollapseReadout := by
  have common : PhysicalDirectionalTrappedIncompletenessAt
      physicalPenrose1965FutureCollapseReadout := by
    norm_num [PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalPenrose1965FutureCollapseReadout,
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness]
  have source : PhysicalPenroseFutureCollapseAt
      physicalPenrose1965FutureCollapseReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalPenrose1965FutureCollapseReadout]
  exact ⟨⟨rfl, common, Or.inl ⟨rfl, source⟩⟩, source⟩

theorem physical_hawking_flat_past_cosmology_reductio_is_nonvacuous :
    PhysicalSourceTrappedSurfaceIncompletenessAt
        .hawking1965OpenCosmology physicalHawking1965FlatUniverseReadout ∧
      PhysicalHawkingPastCosmologyAt
        physicalHawking1965FlatUniverseReadout := by
  have common : PhysicalDirectionalTrappedIncompletenessAt
      physicalHawking1965FlatUniverseReadout := by
    norm_num [PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawking1965FlatUniverseReadout,
      physicalHawking1965OpenCoveringReadout,
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness]
  have source : PhysicalHawkingPastCosmologyAt
      physicalHawking1965FlatUniverseReadout := by
    refine ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, common, ?_⟩
    norm_num [physicalHawking1965FlatUniverseReadout,
      physicalHawking1965OpenCoveringReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem physical_hawking_open_covering_past_cosmology_reductio_is_nonvacuous :
    PhysicalSourceTrappedSurfaceIncompletenessAt
        .hawking1965OpenCosmology physicalHawking1965OpenCoveringReadout ∧
      PhysicalHawkingPastCosmologyAt
        physicalHawking1965OpenCoveringReadout := by
  have common : PhysicalDirectionalTrappedIncompletenessAt
      physicalHawking1965OpenCoveringReadout := by
    norm_num [PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawking1965OpenCoveringReadout,
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness]
  have source : PhysicalHawkingPastCosmologyAt
      physicalHawking1965OpenCoveringReadout := by
    refine ⟨rfl, rfl, Or.inr ⟨rfl, by
      norm_num [physicalHawking1965OpenCoveringReadout]⟩, common, ?_⟩
    norm_num [physicalHawking1965OpenCoveringReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem physical_hawking_matter_flow_replacement_reductio_is_nonvacuous :
    PhysicalSourceTrappedSurfaceIncompletenessAt
        .hawking1965OpenCosmology
          physicalHawking1965MatterFlowReplacementReadout ∧
      PhysicalHawkingPastCosmologyAt
        physicalHawking1965MatterFlowReplacementReadout := by
  have common : PhysicalDirectionalTrappedIncompletenessAt
      physicalHawking1965MatterFlowReplacementReadout := by
    norm_num [PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawking1965MatterFlowReplacementReadout,
      physicalHawking1965OpenCoveringReadout,
      direct_incompleteness_model_exhibits_nonvacuous_directional_null_incompleteness]
  have source : PhysicalHawkingPastCosmologyAt
      physicalHawking1965MatterFlowReplacementReadout := by
    refine ⟨rfl, rfl, Or.inr ⟨rfl, by
      norm_num [physicalHawking1965MatterFlowReplacementReadout,
        physicalHawking1965OpenCoveringReadout]⟩, common, ?_⟩
    norm_num [physicalHawking1965MatterFlowReplacementReadout,
      physicalHawking1965OpenCoveringReadout]
  exact ⟨⟨rfl, common, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem future_collapse_requires_optical_focusing_noncompact_topology_and_counterfactual_boundary :
    PhysicalPenroseFutureCollapseAt physicalPenrose1965FutureCollapseReadout ∧
      physicalPenrose1965FutureCollapseReadout.opticalSecondAreaRootDerivative =
          -physicalPenrose1965FutureCollapseReadout.opticalAreaRoot *
            (physicalPenrose1965FutureCollapseReadout.opticalShearSquared +
              physicalPenrose1965FutureCollapseReadout.opticalRicciFocusing) ∧
        physicalPenrose1965FutureCollapseReadout.initialAffineParameter <
            physicalPenrose1965FutureCollapseReadout.causticAffineParameter ∧
          ¬PhysicalPenroseFutureCollapseAt physicalPenrosePastDirectionControl ∧
            ¬PhysicalPenroseFutureCollapseAt physicalPenroseMissingPositiveEnergyControl ∧
              ¬PhysicalPenroseFutureCollapseAt physicalPenroseMissingFieldEquationControl ∧
                ¬PhysicalPenroseFutureCollapseAt physicalPenroseCompactCauchyControl ∧
                  ¬PhysicalPenroseFutureCollapseAt
                      physicalPenroseMissingRicciFocusingControl ∧
                    ¬PhysicalPenroseFutureCollapseAt
                        physicalPenroseNoFiniteCausticControl ∧
                      ¬PhysicalPenroseFutureCollapseAt
                          physicalPenroseActuallyCompactBoundaryControl ∧
                        ¬PhysicalPenroseFutureCollapseAt
                          physicalPenroseExactSymmetryControl := by
  obtain ⟨_, source⟩ := physical_penrose_future_collapse_reductio_is_nonvacuous
  refine ⟨source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalPenrose1965FutureCollapseReadout]
  · norm_num [physicalPenrose1965FutureCollapseReadout]
  · simp [PhysicalPenroseFutureCollapseAt, physicalPenrosePastDirectionControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalPenroseMissingPositiveEnergyControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalPenroseMissingFieldEquationControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalPenroseCompactCauchyControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      physicalPenroseMissingRicciFocusingControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      physicalPenroseNoFiniteCausticControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      physicalPenroseActuallyCompactBoundaryControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      physicalPenroseExactSymmetryControl,
      physicalPenrose1965FutureCollapseReadout]

theorem past_cosmology_requires_both_null_families_positive_density_and_strict_margin :
    PhysicalHawkingPastCosmologyAt physicalHawking1965OpenCoveringReadout ∧
      physicalHawking1965OpenCoveringReadout.expansionConvergenceTerm = 4 ∧
        physicalHawking1965OpenCoveringReadout.radialConvergenceTerm = 5 / 2 ∧
          physicalHawking1965OpenCoveringReadout.inwardNullConvergence = 3 / 2 ∧
            physicalHawking1965OpenCoveringReadout.outwardNullConvergence = 13 / 2 ∧
              ¬PhysicalHawkingPastCosmologyAt physicalHawkingFutureDirectionControl ∧
                ¬PhysicalHawkingPastCosmologyAt physicalHawkingClosedCurvatureControl ∧
                  ¬PhysicalHawkingPastCosmologyAt physicalHawkingZeroMatterDensityControl ∧
                    ¬PhysicalHawkingPastCosmologyAt
                        physicalHawkingWrongInwardConvergenceControl ∧
                      ¬PhysicalHawkingPastCosmologyAt
                          physicalHawkingOneUntrappedNullFamilyControl ∧
                        ¬PhysicalHawkingPastCosmologyAt
                            physicalHawkingZeroConvergenceMarginControl ∧
                          ¬PhysicalHawkingPastCosmologyAt
                              physicalHawkingUncontrolledPerturbationControl ∧
                            ¬PhysicalHawkingPastCosmologyAt
                              physicalHawkingPerturbationDestroysTrappingControl := by
  obtain ⟨_, source⟩ :=
    physical_hawking_open_covering_past_cosmology_reductio_is_nonvacuous
  refine ⟨source, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PhysicalHawkingPastCosmologyAt,
      physicalHawkingFutureDirectionControl,
      physicalHawking1965OpenCoveringReadout]
  · simp [PhysicalHawkingPastCosmologyAt,
      physicalHawkingClosedCurvatureControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingZeroMatterDensityControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingWrongInwardConvergenceControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      physicalHawkingOneUntrappedNullFamilyControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      physicalHawkingZeroConvergenceMarginControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingUncontrolledPerturbationControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingPerturbationDestroysTrappingControl,
      physicalHawking1965OpenCoveringReadout]

theorem open_covering_and_matter_flow_replacement_require_independent_global_bridges :
    PhysicalHawkingPastCosmologyAt physicalHawking1965FlatUniverseReadout ∧
      PhysicalHawkingPastCosmologyAt physicalHawking1965OpenCoveringReadout ∧
        PhysicalHawkingPastCosmologyAt
            physicalHawking1965MatterFlowReplacementReadout ∧
          physicalHawking1965OpenCoveringReadout.originalSpatialSliceCompact = true ∧
            physicalHawking1965OpenCoveringReadout.coveringSpaceNoncompact = true ∧
              physicalHawking1965MatterFlowReplacementReadout.cauchySurfaceAssumed =
                  false ∧
                ¬PhysicalHawkingPastCosmologyAt
                    physicalHawkingMissingCoveringSpaceControl ∧
                  ¬PhysicalHawkingPastCosmologyAt
                      physicalHawkingMissingCoveringDescentControl ∧
                    ¬PhysicalHawkingPastCosmologyAt
                        physicalHawkingCompactSliceTreatedAsNoncompactControl ∧
                      ¬PhysicalHawkingPastCosmologyAt
                          physicalHawkingMissingMatterFlowControl ∧
                        ¬PhysicalHawkingPastCosmologyAt
                          physicalHawkingMissingReplacementBridgeControl := by
  obtain ⟨_, flat⟩ := physical_hawking_flat_past_cosmology_reductio_is_nonvacuous
  obtain ⟨_, openUniverse⟩ :=
    physical_hawking_open_covering_past_cosmology_reductio_is_nonvacuous
  obtain ⟨_, replacement⟩ :=
    physical_hawking_matter_flow_replacement_reductio_is_nonvacuous
  refine ⟨flat, openUniverse, replacement, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawkingMissingCoveringSpaceControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawkingMissingCoveringDescentControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawkingCompactSliceTreatedAsNoncompactControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawkingMissingMatterFlowControl,
      physicalHawking1965MatterFlowReplacementReadout,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      PhysicalTrappedSurfaceGlobalRouteAt,
      physicalHawkingMissingReplacementBridgeControl,
      physicalHawking1965MatterFlowReplacementReadout,
      physicalHawking1965OpenCoveringReadout]

theorem directional_incompleteness_does_not_establish_curvature_black_holes_or_closed_cosmology :
    physicalPenrose1965FutureCollapseReadout.direction = .future ∧
      physicalHawking1965OpenCoveringReadout.direction = .past ∧
        ¬PhysicalPenroseFutureCollapseAt physicalPenroseCurvatureDivergenceControl ∧
          ¬PhysicalPenroseFutureCollapseAt physicalPenroseBlackHoleControl ∧
            ¬PhysicalPenroseFutureCollapseAt physicalPenroseOppositeDirectionControl ∧
              ¬PhysicalHawkingPastCosmologyAt
                  physicalHawkingActuallyCompactBoundaryControl ∧
                ¬PhysicalHawkingPastCosmologyAt
                    physicalHawkingFutureIncompletenessControl ∧
                  ¬PhysicalHawkingPastCosmologyAt
                      physicalHawkingCurvatureDivergenceControl ∧
                    ¬PhysicalHawkingPastCosmologyAt
                      physicalHawkingClosedUniverseExtensionControl := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalPenroseFutureCollapseAt,
      physicalPenroseCurvatureDivergenceControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt, physicalPenroseBlackHoleControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalPenroseFutureCollapseAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      physicalPenroseOppositeDirectionControl,
      physicalPenrose1965FutureCollapseReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      PhysicalDirectionalTrappedIncompletenessAt,
      physicalHawkingActuallyCompactBoundaryControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingFutureIncompletenessControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingCurvatureDivergenceControl,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [PhysicalHawkingPastCosmologyAt,
      physicalHawkingClosedUniverseExtensionControl,
      physicalHawking1965OpenCoveringReadout]

theorem trapped_surface_source_overclaims_remain_epistemically_open :
    physicalTrappedSurfaceInterpretationPossibility.TentativeAt
        physicalTrappedSurfaceInterpretationEstablishment
          .incompletenessAutomaticallyProvesCurvatureDivergence
            .penrose1965NonsphericalCollapse ∧
      physicalTrappedSurfaceInterpretationPossibility.TentativeAt
          physicalTrappedSurfaceInterpretationEstablishment
            .futureCollapseIncompletenessAutomaticallyProvesBlackHoleExistence
              .penrose1965NonsphericalCollapse ∧
        physicalTrappedSurfaceInterpretationPossibility.TentativeAt
            physicalTrappedSurfaceInterpretationEstablishment
              .compactBoundaryUnderCompletenessIsAnActualBoundaryFact
                .penrose1965NonsphericalCollapse ∧
          physicalTrappedSurfaceInterpretationPossibility.TentativeAt
              physicalTrappedSurfaceInterpretationEstablishment
                .nonnegativeConvergenceWithoutStrictMarginSurvivesPerturbations
                  .hawking1965OpenCosmology ∧
            physicalTrappedSurfaceInterpretationPossibility.TentativeAt
                physicalTrappedSurfaceInterpretationEstablishment
                  .coveringSpaceIncompletenessDescendsWithoutIndependentBridge
                    .hawking1965OpenCosmology ∧
              physicalTrappedSurfaceInterpretationPossibility.TentativeAt
                  physicalTrappedSurfaceInterpretationEstablishment
                    .pastCosmologicalIncompletenessProvesFutureIncompleteness
                      .hawking1965OpenCosmology ∧
                physicalTrappedSurfaceInterpretationPossibility.TentativeAt
                    physicalTrappedSurfaceInterpretationEstablishment
                      .flatAndOpenCosmologyResultAlsoEstablishesClosedUniverse
                        .hawking1965OpenCosmology := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalTrappedSurfaceInterpretationPossibility,
    physicalTrappedSurfaceInterpretationEstablishment]

theorem
    trapped_surface_incompleteness_distinguishes_future_collapse_past_cosmology_coverings_and_scope :
    PhysicalSourceTrappedSurfaceIncompletenessAt
        .penrose1965NonsphericalCollapse
          physicalPenrose1965FutureCollapseReadout ∧
      PhysicalSourceTrappedSurfaceIncompletenessAt
          .hawking1965OpenCosmology physicalHawking1965FlatUniverseReadout ∧
        PhysicalSourceTrappedSurfaceIncompletenessAt
            .hawking1965OpenCosmology physicalHawking1965OpenCoveringReadout ∧
          PhysicalSourceTrappedSurfaceIncompletenessAt
              .hawking1965OpenCosmology
                physicalHawking1965MatterFlowReplacementReadout ∧
            physicalPenrose1965FutureCollapseReadout.direction = .future ∧
              physicalHawking1965OpenCoveringReadout.direction = .past ∧
                physicalHawking1965FlatUniverseReadout.curvatureIndex = 0 ∧
                  physicalHawking1965OpenCoveringReadout.curvatureIndex = -1 ∧
                    physicalHawking1965OpenCoveringReadout.inwardNullConvergence =
                        3 / 2 ∧
                      physicalHawking1965OpenCoveringReadout.outwardNullConvergence =
                          13 / 2 ∧
                        physicalHawking1965OpenCoveringReadout.actualBoundaryCompactnessEstablished =
                            false ∧
                          physicalHawking1965MatterFlowReplacementReadout.cauchySurfaceAssumed =
                            false := by
  obtain ⟨penrose, _⟩ := physical_penrose_future_collapse_reductio_is_nonvacuous
  obtain ⟨flat, _⟩ := physical_hawking_flat_past_cosmology_reductio_is_nonvacuous
  obtain ⟨openUniverse, _⟩ :=
    physical_hawking_open_covering_past_cosmology_reductio_is_nonvacuous
  obtain ⟨replacement, _⟩ :=
    physical_hawking_matter_flow_replacement_reductio_is_nonvacuous
  refine ⟨penrose, flat, openUniverse, replacement, rfl, rfl, ?_, ?_, rfl, rfl,
    rfl, rfl⟩
  · norm_num [physicalHawking1965FlatUniverseReadout,
      physicalHawking1965OpenCoveringReadout]
  · norm_num [physicalHawking1965OpenCoveringReadout]

/--
The original future-collapse optical equation and the past-directed open-
cosmology's unequal null convergences, strict perturbation margin, and
noncompact covering are physically distinct. Even a completed inhabited
composition and both independently realized child derivations cannot supply a
missing paper-local stability-to-global-reductio bridge.
-/
theorem
    completed_directional_incompleteness_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalPenrose1965FutureCollapseReadout.geometry ≠
        physicalHawking1965OpenCoveringReadout.geometry ∧
      physicalPenrose1965FutureCollapseReadout.direction ≠
          physicalHawking1965OpenCoveringReadout.direction ∧
        physicalPenrose1965FutureCollapseReadout.globalRoute ≠
            physicalHawking1965OpenCoveringReadout.globalRoute ∧
          physicalPenrose1965FutureCollapseReadout.opticalSecondAreaRootDerivative =
              -1 ∧
            physicalHawking1965OpenCoveringReadout.inwardNullConvergence =
                3 / 2 ∧
              physicalHawking1965OpenCoveringReadout.outwardNullConvergence =
                  13 / 2 ∧
                physicalHawking1965OpenCoveringReadout.perturbationSize =
                    1 / 4 ∧
                  physicalHawking1965OpenCoveringReadout.strictMarginPreservedUnderPerturbation =
                      true ∧
                    (establishedWithoutTheoryModelGrounding
                      |>.NonvacuousStabilitySupportedDirectionalNullIncompletenessAt
                        completeStabilityWithRejectedUpperTrapping
                          completeStabilityWithRejectedUpperTrapping.calculationModel) ∧
                      (completeStabilityWithRejectedUpperTrapping
                        |>.DirectSourceStructuralTrappedSurfaceStabilityExplanationAt
                          completeStabilityWithRejectedUpperTrapping.calculationModel
                            () (fun _ : Unit => True)) ∧
                        (establishedWithoutTheoryModelGrounding
                          |>.RouteSourceStructuralDirectionalNullIncompletenessExplanationAt
                            establishedWithoutTheoryModelGrounding.calculationModel
                              () (fun _ : Unit => True)) ∧
                          ¬(establishedWithoutTheoryModelGrounding
                            |>.SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt
                              completeStabilityWithRejectedUpperTrapping
                                completeStabilityWithRejectedUpperTrapping.calculationModel
                                  establishedWithoutTheoryModelGrounding.calculationModel
                                    () (fun _ : Unit => True)
                                    () (fun _ : Unit => True)
                                    () (fun _ : Unit => False)) := by
  have stabilityExplanation :=
    completeStabilityWithRejectedUpperTrapping
      |>.source_derivation_and_applicable_route_realize_source_structural_trapped_surface_stability_explanation
        completeStabilityWithRejectedUpperTrapping.calculationModel
          () (fun _ : Unit => True) trivial
            (completeStabilityWithRejectedUpperTrapping
              |>.established_stability_exposes_complete_route
                established_stability_without_admissibility_does_not_supply_upper_trapping.1)
  have incompletenessExplanation :=
    establishedWithoutTheoryModelGrounding
      |>.source_derivation_and_applicable_route_realize_source_structural_directional_null_incompleteness
        () (fun _ : Unit => True) trivial completedReductioRoute
  refine
    ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
      complete_stability_and_incompleteness_route_realizes_nonvacuous_stability_supported_incompleteness,
      stabilityExplanation, incompletenessExplanation, ?_⟩
  intro composition
  exact
    establishedWithoutTheoryModelGrounding
      |>.source_sensitive_stability_supported_incompleteness_exposes_handoff_derivation
        completeStabilityWithRejectedUpperTrapping composition

end Countermodels

end TrappedSurfaceIncompletenessContext

end PhysicsLogic.Framework
