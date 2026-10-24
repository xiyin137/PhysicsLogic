import PhysicsLogic.Framework.GravitationalFrequencyShift
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Gravitational Ray-Deflection Semantics

Einstein 1911 and Einstein 1916 independently use the same narrow inference:
a light-propagation setup is selected in a valid gravitational description, a
paper-local calculation supplies a deflection magnitude, and a separate
assessment establishes that the reported magnitude is nonzero.

The ordinary inference does not identify the source calculations. A separate
value-bearing readout retains Einstein 1911's potential-dependent coordinate
speed and Huygens construction, and Einstein 1916's static metric, null
condition, Huygens step, independent temporal and spatial contributions, and
original 0.83-versus-1.7-arcsecond solar reports.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uRegime uPropagationSetup uDeflection uTheory uWorld
  uLocation uSignal uPhenomenon uDerivation

/--
Proof-free ordinary structure for a gravitational ray-deflection explanation.
It retains the selected propagation problem, but no paper-local derivation,
calculated deflection, or nonzero output.
-/
structure GravitationalRayPropagationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup) where
  description : Description
  regime : Regime
  propagationSetup : PropagationSetup
  validAt : Description → Regime → Prop
  gravitationalLightPropagationAt : PropagationSetup → Regime → Prop

/--
Source-sensitive refinement pairing the exact ordinary propagation constraint
with one typed paper-local derivation and its proposition-valued realization
relation.
-/
structure GravitationalRayPropagationDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Derivation : Type uDerivation) where
  propagationConstraint :
    GravitationalRayPropagationConstraint Description Regime PropagationSetup
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The calculated nonzero bending phenomenon kept distinct from the source
constraint and derivation that explain it.
-/
structure NonzeroGravitationalRayDeflectionPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  description : Description
  regime : Regime
  propagationSetup : PropagationSetup
  deflection : Deflection
  deflectionCalculatedAt :
    Description → PropagationSetup → Deflection → Regime → Prop
  deflectionMagnitudeNonzero : Deflection → Prop

/--
Proof-free data selected from one gravitational ray-deflection calculation.
It retains all four selected objects and all four relation families used by
the shared route. It stores no proof of validity, propagation, calculation,
or nonzero deflection.
-/
structure GravitationalRayDeflectionModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  description : Description
  regime : Regime
  propagationSetup : PropagationSetup
  deflection : Deflection
  validAt : Description → Regime → Prop
  gravitationalLightPropagationAt : PropagationSetup → Regime → Prop
  deflectionCalculatedAt :
    Description → PropagationSetup → Deflection → Regime → Prop
  deflectionMagnitudeNonzero : Deflection → Prop

namespace GravitationalRayDeflectionModel

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {PropagationSetup : Type uPropagationSetup}
  {Deflection : Type uDeflection}

/--
Direct physical content of one gravitational ray-deflection route. Unlike the
implication-valued calculation and nonzero-assessment bridges, this proposition
requires validity, gravitational propagation, the calculated deflection, and
its nonzero magnitude to hold together at one actual model.
-/
def NonvacuousGravitationalRayDeflectionAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  model.validAt model.description model.regime /\
    model.gravitationalLightPropagationAt
        model.propagationSetup model.regime /\
      model.deflectionCalculatedAt
          model.description model.propagationSetup model.deflection
            model.regime /\
        model.deflectionMagnitudeNonzero model.deflection

/-- The ordinary propagation constraint selected by one model. -/
def selectedGravitationalRayPropagationConstraint
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    GravitationalRayPropagationConstraint
      Description Regime PropagationSetup where
  description := model.description
  regime := model.regime
  propagationSetup := model.propagationSetup
  validAt := model.validAt
  gravitationalLightPropagationAt :=
    model.gravitationalLightPropagationAt

/-- The source-sensitive propagation constraint selected by one model. -/
def selectedGravitationalRayPropagationDerivationConstraint
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    GravitationalRayPropagationDerivationConstraint
      Description Regime PropagationSetup Derivation where
  propagationConstraint := model.selectedGravitationalRayPropagationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side calculated nonzero deflection selected by one model. -/
def selectedNonzeroGravitationalRayDeflectionPhenomenon
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    NonzeroGravitationalRayDeflectionPhenomenon
      Description Regime PropagationSetup Deflection where
  description := model.description
  regime := model.regime
  propagationSetup := model.propagationSetup
  deflection := model.deflection
  deflectionCalculatedAt := model.deflectionCalculatedAt
  deflectionMagnitudeNonzero := model.deflectionMagnitudeNonzero

/-- Direct occurrence of the selected calculated nonzero deflection. -/
def SelectedNonzeroGravitationalRayDeflectionPhenomenonAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  model.deflectionCalculatedAt
      model.description model.propagationSetup model.deflection model.regime ∧
    model.deflectionMagnitudeNonzero model.deflection

end GravitationalRayDeflectionModel

/-- A paper-local theory role paired with the selected deflection model. -/
structure GravitationalRayDeflectionTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  theory : Theory
  model :
    GravitationalRayDeflectionModel
      Description Regime PropagationSetup Deflection

/--
A represented-world role kept distinct from both the model and the theory
using it.
-/
structure GravitationalRayDeflectionWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  world : World
  model :
    GravitationalRayDeflectionModel
      Description Regime PropagationSetup Deflection

/-- The complete shared claim family attached to the selected calculation. -/
inductive GravitationalRayDeflectionClaim where
  | selectedRayDeflectionSemantics
  | validDescription
  | gravitationalPropagationSetup
  | deflectionCalculationBridge
  | calculatedDeflection
  | nonzeroAssessmentBridge
  | nonzeroDeflection
  | routeApplicable
  | establishedDeflection
deriving DecidableEq, Repr

/--
Paper-local interpretation of the selected deflection model.

The shared framework does not identify a calculation with a theory, a solar
ray, a point-mass situation, or an observed world.
-/
structure GravitationalRayDeflectionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  theoryUsesRayDeflectionModel :
    Theory →
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection → Prop
  rayDeflectionModelRepresentsWorld :
    GravitationalRayDeflectionModel
      Description Regime PropagationSetup Deflection →
        World → Prop
  theoryClaim :
    Theory →
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection →
          GravitationalRayDeflectionClaim → Prop
  physicalClaim :
    World →
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection →
          GravitationalRayDeflectionClaim → Prop

def gravitationalRayDeflectionTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {PropagationSetup : Type uPropagationSetup}
    {Deflection : Type uDeflection}
    (theory : Theory)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    GravitationalRayDeflectionTheory
      Theory Description Regime PropagationSetup Deflection :=
  ⟨theory, model⟩

def gravitationalRayDeflectionWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {PropagationSetup : Type uPropagationSetup}
    {Deflection : Type uDeflection}
    (world : World)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    GravitationalRayDeflectionWorld
      World Description Regime PropagationSetup Deflection :=
  ⟨world, model⟩

/--
The shared physical vocabulary. Each paper supplies the meaning of a
gravitational light-propagation setup, its calculation, and its magnitude
assessment.
-/
structure GravitationalRayDeflectionContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedPropagationSetup : PropagationSetup
  selectedDeflection : Deflection
  validity : ValidityContext Description Regime
  gravitationalLightPropagationAt :
    PropagationSetup → Regime → Prop
  deflectionCalculatedAt :
    Description → PropagationSetup → Deflection → Regime → Prop
  deflectionMagnitudeNonzero :
    Deflection → Prop

namespace GravitationalRayDeflectionContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {PropagationSetup : Type uPropagationSetup}
  {Deflection : Type uDeflection}
  (context :
    GravitationalRayDeflectionContext
      Description Regime PropagationSetup Deflection)

def modelAt
    (description : Description)
    (regime : Regime)
    (propagationSetup : PropagationSetup)
    (deflection : Deflection) :
    GravitationalRayDeflectionModel
      Description Regime PropagationSetup Deflection :=
  {
    description := description
    regime := regime
    propagationSetup := propagationSetup
    deflection := deflection
    validAt := context.validity.validAt
    gravitationalLightPropagationAt :=
      context.gravitationalLightPropagationAt
    deflectionCalculatedAt := context.deflectionCalculatedAt
    deflectionMagnitudeNonzero := context.deflectionMagnitudeNonzero
  }

def SelectedRayDeflectionSemanticsAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  model = context.modelAt
    context.selectedDescription context.selectedRegime
      context.selectedPropagationSetup context.selectedDeflection

def ModelSetupAt
    (_context :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  model.validAt model.description model.regime ∧
    model.gravitationalLightPropagationAt
      model.propagationSetup model.regime

def SelectedRayDeflectionSetupAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  context.SelectedRayDeflectionSemanticsAt model ∧
    context.ModelSetupAt model

def ModelDeflectionCalculationBridgeAt
    (_context :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  _context.ModelSetupAt model →
    model.deflectionCalculatedAt
      model.description model.propagationSetup model.deflection model.regime

def ModelNonzeroDeflectionAssessmentBridgeAt
    (_context :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  model.deflectionCalculatedAt
      model.description model.propagationSetup model.deflection model.regime →
    model.deflectionMagnitudeNonzero model.deflection

def RayDeflectionSetupAt
    (description : Description)
    (propagationSetup : PropagationSetup)
    (regime : Regime) : Prop :=
  context.validity.validAt description regime ∧
    context.gravitationalLightPropagationAt propagationSetup regime

/--
The imported physical or mathematical calculation. Declaring the light
propagation setup does not perform it.
-/
def DeflectionCalculationBridgeAt
    (description : Description)
    (propagationSetup : PropagationSetup)
    (deflection : Deflection)
    (regime : Regime) : Prop :=
  context.RayDeflectionSetupAt description propagationSetup regime →
    context.deflectionCalculatedAt
      description propagationSetup deflection regime

/--
The paper-local assessment that the reported magnitude is physically
nonzero. A calculation predicate by itself does not supply this fact.
-/
def NonzeroDeflectionAssessmentBridgeAt
    (description : Description)
    (propagationSetup : PropagationSetup)
    (deflection : Deflection)
    (regime : Regime) : Prop :=
  context.deflectionCalculatedAt
      description propagationSetup deflection regime →
    context.deflectionMagnitudeNonzero deflection

def GravitationalRayDeflectionRouteApplicableAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  context.SelectedRayDeflectionSetupAt model ∧
    context.ModelDeflectionCalculationBridgeAt model ∧
      context.ModelNonzeroDeflectionAssessmentBridgeAt model

/-!
The shared structural explanation is bounded by the independently repeated
dependency: a selected gravitational propagation problem and the applicable
calculation route yield a calculated nonzero bending phenomenon. The
source-sensitive refinement additionally requires one independently realized
paper-local derivation. The 1911 coordinate-light-speed/Huygens derivation and
the 1916 static-metric/null-ray derivation remain distinct tokens and
proposition-valued relations in the paper adapters.
-/
def toStructuralExplanationContext
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    StructuralExplanationContext
      (GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
      (GravitationalRayPropagationConstraint
        Description Regime PropagationSetup)
      (NonzeroGravitationalRayDeflectionPhenomenon
        Description Regime PropagationSetup Deflection)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGravitationalRayPropagationConstraint ∧
        regime = model.regime ∧
          context.SelectedRayDeflectionSemanticsAt candidate ∧
            context.GravitationalRayDeflectionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedNonzeroGravitationalRayDeflectionPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedNonzeroGravitationalRayDeflectionPhenomenonAt

/-- The selected complete route structurally explains nonzero ray deflection. -/
def DirectStructuralGravitationalRayDeflectionExplanationAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedNonzeroGravitationalRayDeflectionPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
      (GravitationalRayPropagationDerivationConstraint
        Description Regime PropagationSetup Derivation)
      (NonzeroGravitationalRayDeflectionPhenomenon
        Description Regime PropagationSetup Deflection)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGravitationalRayPropagationDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedGravitationalRayPropagationConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The selected route and independently realized paper derivation
source-sensitively explain the selected calculated nonzero ray deflection.
-/
def DirectSourceStructuralGravitationalRayDeflectionExplanationAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedNonzeroGravitationalRayDeflectionPhenomenon model.regime

def EstablishedGravitationalRayDeflectionAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  context.SelectedRayDeflectionSemanticsAt model ∧
    model.NonvacuousGravitationalRayDeflectionAt

theorem established_gravitational_ray_deflection_iff_selected_nonvacuous
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    context.EstablishedGravitationalRayDeflectionAt model ↔
      context.SelectedRayDeflectionSemanticsAt model ∧
        model.NonvacuousGravitationalRayDeflectionAt :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) :
    GravitationalRayDeflectionClaim → Prop
  | .selectedRayDeflectionSemantics =>
      context.SelectedRayDeflectionSemanticsAt model
  | .validDescription =>
      model.validAt model.description model.regime
  | .gravitationalPropagationSetup =>
      model.gravitationalLightPropagationAt
        model.propagationSetup model.regime
  | .deflectionCalculationBridge =>
      context.ModelDeflectionCalculationBridgeAt model
  | .calculatedDeflection =>
      model.deflectionCalculatedAt
        model.description model.propagationSetup model.deflection model.regime
  | .nonzeroAssessmentBridge =>
      context.ModelNonzeroDeflectionAssessmentBridgeAt model
  | .nonzeroDeflection =>
      model.deflectionMagnitudeNonzero model.deflection
  | .routeApplicable =>
      context.GravitationalRayDeflectionRouteApplicableAt model
  | .establishedDeflection =>
      context.EstablishedGravitationalRayDeflectionAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection) :
    TheoryModelContext
      (GravitationalRayDeflectionWorld
        World Description Regime PropagationSetup Deflection)
      (GravitationalRayDeflectionTheory
        Theory Description Regime PropagationSetup Deflection)
      (GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
      GravitationalRayDeflectionClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedRayDeflectionSetupAt model ∧
        interpretation.theoryUsesRayDeflectionModel
          theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedRayDeflectionSetupAt model ∧
        interpretation.rayDeflectionModelRepresentsWorld
          model world.world
  modelEntails model claim _ :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesRayDeflectionModel
        theory.theory theory.model ∧
      interpretation.theoryClaim
        theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.rayDeflectionModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim
        world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection)
    (theory : Theory)
    (world : World)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (gravitationalRayDeflectionTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
      model
      (gravitationalRayDeflectionWorldAt world model)
      ())

def TheoryModelGroundedGravitationalRayDeflectionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection)
    (theory : Theory)
    (world : World)
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection) : Prop :=
  context.EstablishedGravitationalRayDeflectionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

def SelectedRayDeflectionSetup : Prop :=
  context.RayDeflectionSetupAt
    context.selectedDescription context.selectedPropagationSetup
      context.selectedRegime

def SelectedDeflectionCalculationBridge : Prop :=
  context.DeflectionCalculationBridgeAt
    context.selectedDescription context.selectedPropagationSetup
      context.selectedDeflection context.selectedRegime

def SelectedNonzeroDeflectionAssessmentBridge : Prop :=
  context.NonzeroDeflectionAssessmentBridgeAt
    context.selectedDescription context.selectedPropagationSetup
      context.selectedDeflection context.selectedRegime

theorem setup_and_bridges_make_ray_deflection_route_applicable
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (selected : context.SelectedRayDeflectionSemanticsAt model)
    (setup : context.SelectedRayDeflectionSetup)
    (calculation : context.SelectedDeflectionCalculationBridge)
    (nonzeroAssessment :
      context.SelectedNonzeroDeflectionAssessmentBridge) :
    context.GravitationalRayDeflectionRouteApplicableAt model := by
  refine ⟨⟨selected, ?_⟩, ?_, ?_⟩
  · rw [selected]
    simpa [ModelSetupAt, SelectedRayDeflectionSetup,
      RayDeflectionSetupAt, modelAt] using setup
  · rw [selected]
    simpa [ModelDeflectionCalculationBridgeAt,
      SelectedDeflectionCalculationBridge, DeflectionCalculationBridgeAt,
      ModelSetupAt, RayDeflectionSetupAt, modelAt] using calculation
  · rw [selected]
    simpa [ModelNonzeroDeflectionAssessmentBridgeAt,
      SelectedNonzeroDeflectionAssessmentBridge,
      NonzeroDeflectionAssessmentBridgeAt, modelAt] using nonzeroAssessment

theorem applicable_route_establishes_gravitational_ray_deflection
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (applicable :
      context.GravitationalRayDeflectionRouteApplicableAt model) :
    context.EstablishedGravitationalRayDeflectionAt model := by
  rcases applicable with ⟨setup, calculation, nonzeroAssessment⟩
  have calculated := calculation setup.2
  exact
    ⟨setup.1, setup.2.1, setup.2.2, calculated,
      nonzeroAssessment calculated⟩

/--
The applicable route directly exhibits the output phenomenon by applying the
calculation and nonzero-assessment bridges in source order. It does not pass
through the packaged established endpoint.
-/
theorem applicable_route_exhibits_nonzero_ray_deflection_phenomenon
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (applicable :
      context.GravitationalRayDeflectionRouteApplicableAt model) :
    model.SelectedNonzeroGravitationalRayDeflectionPhenomenonAt := by
  rcases applicable with ⟨setup, calculation, nonzeroAssessment⟩
  have calculated := calculation setup.2
  exact ⟨calculated, nonzeroAssessment calculated⟩

/-- The applicable shared route realizes the ordinary structural explanation. -/
theorem
    applicable_route_realizes_structural_gravitational_ray_deflection_explanation
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    (applicable :
      context.GravitationalRayDeflectionRouteApplicableAt model) :
    context.DirectStructuralGravitationalRayDeflectionExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedGravitationalRayPropagationConstraint
      model.selectedNonzeroGravitationalRayDeflectionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable.1.1, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonzero_ray_deflection_phenomenon
            candidateRoute⟩

/--
An independently realized paper-local derivation plus the applicable shared
route yields source-sensitive structural explanation. Neither the established
endpoint nor ordinary explanation is an input.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_gravitational_ray_deflection_explanation
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.GravitationalRayDeflectionRouteApplicableAt model) :
    context.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedGravitationalRayPropagationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedNonzeroGravitationalRayDeflectionPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable.1.1, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonzero_ray_deflection_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_gravitational_ray_deflection_explanation_exposes_derivation
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_gravitational_ray_deflection_explanation_entails_ordinary_explanation
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralGravitationalRayDeflectionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedGravitationalRayPropagationConstraint
      model.selectedNonzeroGravitationalRayDeflectionPhenomenon model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨rfl, _constraint, _regime, _candidateSemantics, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonzero_ray_deflection_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the calculated nonzero deflection. -/
theorem structural_explanation_entails_nonzero_ray_deflection_phenomenon
    (model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection)
    (explanation :
      context.DirectStructuralGravitationalRayDeflectionExplanationAt
        model) :
    model.SelectedNonzeroGravitationalRayDeflectionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedNonzeroGravitationalRayDeflectionPhenomenon
        model.regime explanation
  exact obtains.2.2.2

/--
An established result exhibits the direct valid-description, gravitational
propagation, calculated-deflection, and nonzero-magnitude content at its
selected model. The imported bridges have therefore been applied to an actual
setup rather than remaining vacuous implications.
-/
theorem
    established_deflection_exhibits_nonvacuous_gravitational_ray_deflection
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    model.NonvacuousGravitationalRayDeflectionAt :=
  established.2

theorem established_deflection_exposes_selected_semantics
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    context.SelectedRayDeflectionSemanticsAt model :=
  established.1

theorem established_deflection_realizes_every_shared_claim
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route :
      context.GravitationalRayDeflectionRouteApplicableAt model :=
    ⟨⟨established.1, established.2.1, established.2.2.1⟩,
      (fun _setup => established.2.2.2.1),
      (fun _calculated => established.2.2.2.2)⟩
  intro claim
  cases claim with
  | selectedRayDeflectionSemantics => exact established.1
  | validDescription => exact established.2.1
  | gravitationalPropagationSetup => exact established.2.2.1
  | deflectionCalculationBridge => exact route.2.1
  | calculatedDeflection => exact established.2.2.2.1
  | nonzeroAssessmentBridge => exact route.2.2
  | nonzeroDeflection => exact established.2.2.2.2
  | routeApplicable => exact route
  | establishedDeflection => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection)
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (selectedSetup : context.SelectedRayDeflectionSetupAt model)
    (theoryUse :
      interpretation.theoryUsesRayDeflectionModel theory model)
    (worldRepresentation :
      interpretation.rayDeflectionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (gravitationalRayDeflectionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (gravitationalRayDeflectionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedRayDeflectionSetupAt model :=
  grounding.1.1.2.1

theorem established_deflection_and_grounding_establish_grounded_deflection
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection)
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedGravitationalRayDeflectionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_deflection_exposes_complete_setup
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    context.SelectedRayDeflectionSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1⟩

theorem established_deflection_exposes_calculation_bridge
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    context.ModelDeflectionCalculationBridgeAt model :=
  fun _setup => established.2.2.2.1

theorem established_deflection_exposes_nonzero_assessment_bridge
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    context.ModelNonzeroDeflectionAssessmentBridgeAt model :=
  fun _calculated => established.2.2.2.2

theorem established_deflection_exposes_calculated_nonzero_result
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    model.deflectionCalculatedAt
        model.description model.propagationSetup model.deflection model.regime ∧
      model.deflectionMagnitudeNonzero model.deflection :=
  ⟨established.2.2.2.1, established.2.2.2.2⟩

theorem established_deflection_exposes_complete_route
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (established :
      context.EstablishedGravitationalRayDeflectionAt model) :
    context.GravitationalRayDeflectionRouteApplicableAt model :=
  ⟨context.established_deflection_exposes_complete_setup established,
    context.established_deflection_exposes_calculation_bridge established,
    context.established_deflection_exposes_nonzero_assessment_bridge
      established⟩

theorem grounded_deflection_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (grounded :
      context.TheoryModelGroundedGravitationalRayDeflectionAt
        interpretation theory world model) :
    context.GravitationalRayDeflectionRouteApplicableAt model :=
  context.established_deflection_exposes_complete_route grounded.1

theorem grounded_deflection_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (grounded :
      context.TheoryModelGroundedGravitationalRayDeflectionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_deflection_transfers_all_selected_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      GravitationalRayDeflectionInterpretation
        Theory World Description Regime PropagationSetup Deflection}
    {theory : Theory}
    {world : World}
    {model :
      GravitationalRayDeflectionModel
        Description Regime PropagationSetup Deflection}
    (grounded :
      context.TheoryModelGroundedGravitationalRayDeflectionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (gravitationalRayDeflectionTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (gravitationalRayDeflectionWorldAt world model) claim () := by
  intro claim
  have claimConclusion :=
    context.established_deflection_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    claimConclusion
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (gravitationalRayDeflectionTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (gravitationalRayDeflectionWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDescription where
  | firstOrder
deriving DecidableEq

inductive TestRegime where
  | solar
deriving DecidableEq

inductive TestPropagationSetup where
  | grazingRay
deriving DecidableEq

inductive TestDeflection where
  | reported
deriving DecidableEq

def setupWithoutCalculation :
    GravitationalRayDeflectionContext
      TestDescription TestRegime TestPropagationSetup TestDeflection where
  selectedDescription := .firstOrder
  selectedRegime := .solar
  selectedPropagationSetup := .grazingRay
  selectedDeflection := .reported
  validity := { validAt := fun _ _ => True }
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => False
  deflectionMagnitudeNonzero := fun _ => True

theorem gravitational_setup_does_not_perform_deflection_calculation :
    setupWithoutCalculation.RayDeflectionSetupAt
        .firstOrder .grazingRay .solar ∧
      ¬setupWithoutCalculation.DeflectionCalculationBridgeAt
        .firstOrder .grazingRay .reported .solar := by
  constructor
  · exact ⟨trivial, trivial⟩
  · intro bridge
    exact bridge ⟨trivial, trivial⟩

def calculatedWithoutNonzeroAssessment :
    GravitationalRayDeflectionContext
      TestDescription TestRegime TestPropagationSetup TestDeflection where
  selectedDescription := .firstOrder
  selectedRegime := .solar
  selectedPropagationSetup := .grazingRay
  selectedDeflection := .reported
  validity := { validAt := fun _ _ => True }
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => True
  deflectionMagnitudeNonzero := fun _ => False

theorem a_calculated_deflection_need_not_be_nonzero :
    calculatedWithoutNonzeroAssessment.deflectionCalculatedAt
        .firstOrder .grazingRay .reported .solar ∧
      ¬(calculatedWithoutNonzeroAssessment
        |>.NonzeroDeflectionAssessmentBridgeAt
          .firstOrder .grazingRay .reported .solar) := by
  constructor
  · trivial
  · intro bridge
    exact bridge trivial

def nonzeroMagnitudeWithoutSetup :
    GravitationalRayDeflectionContext
      TestDescription TestRegime TestPropagationSetup TestDeflection where
  selectedDescription := .firstOrder
  selectedRegime := .solar
  selectedPropagationSetup := .grazingRay
  selectedDeflection := .reported
  validity := { validAt := fun _ _ => False }
  gravitationalLightPropagationAt := fun _ _ => False
  deflectionCalculatedAt := fun _ _ _ _ => False
  deflectionMagnitudeNonzero := fun _ => True

theorem a_nonzero_magnitude_does_not_supply_a_gravitational_setup :
    nonzeroMagnitudeWithoutSetup.deflectionMagnitudeNonzero .reported ∧
      ¬nonzeroMagnitudeWithoutSetup.RayDeflectionSetupAt
        .firstOrder .grazingRay .solar :=
  ⟨trivial, fun setup => setup.1⟩

def vacuousBridgesWithoutSetup :
    GravitationalRayDeflectionContext
      TestDescription TestRegime TestPropagationSetup TestDeflection where
  selectedDescription := .firstOrder
  selectedRegime := .solar
  selectedPropagationSetup := .grazingRay
  selectedDeflection := .reported
  validity := { validAt := fun _ _ => False }
  gravitationalLightPropagationAt := fun _ _ => False
  deflectionCalculatedAt := fun _ _ _ _ => False
  deflectionMagnitudeNonzero := fun _ => False

def vacuousModel :
    GravitationalRayDeflectionModel
      TestDescription TestRegime TestPropagationSetup TestDeflection :=
  vacuousBridgesWithoutSetup.modelAt
    .firstOrder .solar .grazingRay .reported

theorem implication_valued_bridges_without_setup_are_not_applicable :
    vacuousBridgesWithoutSetup.DeflectionCalculationBridgeAt
        .firstOrder .grazingRay .reported .solar ∧
      vacuousBridgesWithoutSetup.NonzeroDeflectionAssessmentBridgeAt
        .firstOrder .grazingRay .reported .solar ∧
      ¬vacuousBridgesWithoutSetup.RayDeflectionSetupAt
        .firstOrder .grazingRay .solar ∧
      ¬(vacuousBridgesWithoutSetup
        |>.GravitationalRayDeflectionRouteApplicableAt vacuousModel) ∧
      ¬(vacuousBridgesWithoutSetup
        |>.EstablishedGravitationalRayDeflectionAt vacuousModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro calculated
    exact False.elim calculated
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.1.2.1
  · intro established
    exact established.2.1

theorem
    implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousBridgesWithoutSetup.DeflectionCalculationBridgeAt
        .firstOrder .grazingRay .reported .solar /\
      vacuousBridgesWithoutSetup.NonzeroDeflectionAssessmentBridgeAt
          .firstOrder .grazingRay .reported .solar /\
        ¬vacuousModel.NonvacuousGravitationalRayDeflectionAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro calculated
    exact False.elim calculated
  · intro direct
    exact direct.1

/-!
The direct witness below is deliberately finite. Every selected Bool datum and
every route-used relation is true exactly at one gravitational ray-deflection
model, so mutating any retained component breaks the realized deflection
itself rather than merely changing an exact-record equality.
-/

def directRayDeflectionContext :
    GravitationalRayDeflectionContext Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedPropagationSetup := false
  selectedDeflection := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  gravitationalLightPropagationAt :=
    fun propagationSetup regime =>
      propagationSetup = false ∧ regime = false
  deflectionCalculatedAt :=
    fun description propagationSetup deflection regime =>
      description = false ∧ propagationSetup = false ∧
        deflection = false ∧ regime = false
  deflectionMagnitudeNonzero :=
    fun deflection => deflection = false

def directRayDeflectionModel :
    GravitationalRayDeflectionModel Bool Bool Bool Bool :=
  directRayDeflectionContext.modelAt false false false false

theorem
    direct_ray_deflection_model_realizes_nonvacuous_gravitational_ray_deflection :
    directRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt := by
  simp [GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
    directRayDeflectionModel, directRayDeflectionContext, modelAt]

inductive DirectGravitationalRayDeflectionIndex where
  | description
  | regime
  | propagationSetup
  | deflection
deriving DecidableEq, Repr

def modelWithChangedDirectGravitationalRayDeflectionIndex
    (index : DirectGravitationalRayDeflectionIndex) :
    GravitationalRayDeflectionModel Bool Bool Bool Bool :=
  match index with
  | .description => { directRayDeflectionModel with description := true }
  | .regime => { directRayDeflectionModel with regime := true }
  | .propagationSetup =>
      { directRayDeflectionModel with propagationSetup := true }
  | .deflection => { directRayDeflectionModel with deflection := true }

inductive DirectGravitationalRayDeflectionRelation where
  | validity
  | gravitationalPropagation
  | deflectionCalculation
  | nonzeroMagnitude
deriving DecidableEq, Repr

def modelWithChangedDirectGravitationalRayDeflectionRelation
    (relation : DirectGravitationalRayDeflectionRelation) :
    GravitationalRayDeflectionModel Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directRayDeflectionModel with validAt := fun _ _ => False }
  | .gravitationalPropagation =>
      { directRayDeflectionModel with
          gravitationalLightPropagationAt := fun _ _ => False }
  | .deflectionCalculation =>
      { directRayDeflectionModel with
          deflectionCalculatedAt := fun _ _ _ _ => False }
  | .nonzeroMagnitude =>
      { directRayDeflectionModel with
          deflectionMagnitudeNonzero := fun _ => False }

theorem
    all_four_gravitational_ray_deflection_indices_change_direct_semantics :
    directRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt /\
      forall index,
        ¬(modelWithChangedDirectGravitationalRayDeflectionIndex index
          |>.NonvacuousGravitationalRayDeflectionAt) := by
  constructor
  · exact
      direct_ray_deflection_model_realizes_nonvacuous_gravitational_ray_deflection
  · intro index
    cases index <;>
      simp [modelWithChangedDirectGravitationalRayDeflectionIndex,
        GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
        directRayDeflectionModel, directRayDeflectionContext, modelAt]

theorem
    all_four_gravitational_ray_deflection_relations_change_direct_semantics :
    directRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt /\
      forall relation,
        ¬(modelWithChangedDirectGravitationalRayDeflectionRelation relation
          |>.NonvacuousGravitationalRayDeflectionAt) := by
  constructor
  · exact
      direct_ray_deflection_model_realizes_nonvacuous_gravitational_ray_deflection
  · intro relation
    cases relation <;>
      simp [modelWithChangedDirectGravitationalRayDeflectionRelation,
        GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
        directRayDeflectionModel, directRayDeflectionContext, modelAt]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completedDeflection :
    GravitationalRayDeflectionContext
      TestDescription TestRegime TestPropagationSetup TestDeflection where
  selectedDescription := .firstOrder
  selectedRegime := .solar
  selectedPropagationSetup := .grazingRay
  selectedDeflection := .reported
  validity := { validAt := fun _ _ => True }
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => True
  deflectionMagnitudeNonzero := fun _ => True

def completedModel :
    GravitationalRayDeflectionModel
      TestDescription TestRegime TestPropagationSetup TestDeflection :=
  completedDeflection.modelAt .firstOrder .solar .grazingRay .reported

theorem completed_deflection_is_established :
    completedDeflection.EstablishedGravitationalRayDeflectionAt
      completedModel := by
  apply completedDeflection.applicable_route_establishes_gravitational_ray_deflection
  apply completedDeflection.setup_and_bridges_make_ray_deflection_route_applicable
      (model := completedModel)
  · rfl
  · exact ⟨trivial, trivial⟩
  · exact fun _ => trivial
  · exact fun _ => trivial

theorem completed_deflection_route_is_applicable :
    completedDeflection.GravitationalRayDeflectionRouteApplicableAt
      completedModel :=
  completedDeflection.established_deflection_exposes_complete_route
    completed_deflection_is_established

theorem completed_deflection_realizes_ordinary_structural_explanation :
    completedDeflection.DirectStructuralGravitationalRayDeflectionExplanationAt
      completedModel :=
  completedDeflection
    |>.applicable_route_realizes_structural_gravitational_ray_deflection_explanation
      completedModel completed_deflection_route_is_applicable

def absentGravitationalRayDeflectionDerivation : Unit → Prop :=
  fun _ => False

/--
The complete calculated nonzero deflection and its ordinary explanation do not
reconstruct a missing paper-local derivation. The output therefore cannot
serve as source provenance for the physical argument that produced it.
-/
theorem
    completed_deflection_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedDeflection.EstablishedGravitationalRayDeflectionAt
        completedModel ∧
      completedDeflection.DirectStructuralGravitationalRayDeflectionExplanationAt
        completedModel ∧
        ¬(completedDeflection
          |>.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
            completedModel () absentGravitationalRayDeflectionDerivation) := by
  refine
    ⟨completed_deflection_is_established,
      completed_deflection_realizes_ordinary_structural_explanation, ?_⟩
  intro sourceExplanation
  exact
    completedDeflection
      |>.source_structural_gravitational_ray_deflection_explanation_exposes_derivation
        completedModel sourceExplanation

def rejectedTheoryInterpretation :
    GravitationalRayDeflectionInterpretation
      TestTheory TestWorld TestDescription TestRegime
        TestPropagationSetup TestDeflection where
  theoryUsesRayDeflectionModel := fun _ _ => True
  rayDeflectionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .calculatedDeflection => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_deflection_does_not_supply_theory_model_grounding :
    completedDeflection.EstablishedGravitationalRayDeflectionAt
        completedModel ∧
      ¬completedDeflection.TheoryModelGroundingAt
        rejectedTheoryInterpretation .selected .selected completedModel := by
  refine ⟨completed_deflection_is_established, ?_⟩
  intro grounding
  have modelConclusion :
      (completedDeflection.toTheoryModelContext
        rejectedTheoryInterpretation).modelEntails
          completedModel .calculatedDeflection () :=
    trivial
  exact grounding.1.2 .calculatedDeflection modelConclusion |>.2

def declaredClaimsInterpretation :
    GravitationalRayDeflectionInterpretation
      TestTheory TestWorld TestDescription TestRegime
        TestPropagationSetup TestDeflection where
  theoryUsesRayDeflectionModel := fun _ _ => True
  rayDeflectionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def uncalculatedModel :
    GravitationalRayDeflectionModel
      TestDescription TestRegime TestPropagationSetup TestDeflection :=
  setupWithoutCalculation.modelAt
    .firstOrder .solar .grazingRay .reported

theorem exact_selection_without_ray_deflection_setup_cannot_ground_model :
    vacuousBridgesWithoutSetup.SelectedRayDeflectionSemanticsAt vacuousModel ∧
      ¬vacuousBridgesWithoutSetup.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected vacuousModel := by
  constructor
  · rfl
  · intro grounding
    exact
      (vacuousBridgesWithoutSetup
        |>.theory_model_grounding_exposes_selected_setup grounding).2.1

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected uncalculatedModel ∧
      ¬setupWithoutCalculation.GravitationalRayDeflectionRouteApplicableAt
        uncalculatedModel := by
  constructor
  · exact
      setupWithoutCalculation.theory_model_inputs_establish_grounding
        declaredClaimsInterpretation (model := uncalculatedModel)
          ⟨rfl, trivial, trivial⟩ trivial trivial
          (fun _ _ => trivial) (fun _ _ => trivial)
  · intro route
    exact route.2.1 route.1.2

theorem inhabited_ray_deflection_setup_can_be_grounded_without_outputs :
    setupWithoutCalculation.SelectedRayDeflectionSetupAt uncalculatedModel ∧
      setupWithoutCalculation.TheoryModelGroundingAt
          declaredClaimsInterpretation .selected .selected uncalculatedModel ∧
        ¬setupWithoutCalculation.GravitationalRayDeflectionRouteApplicableAt
            uncalculatedModel ∧
          ¬uncalculatedModel.NonvacuousGravitationalRayDeflectionAt := by
  refine
    ⟨⟨rfl, trivial, trivial⟩,
      theory_model_grounding_does_not_supply_technical_route.1,
      theory_model_grounding_does_not_supply_technical_route.2, ?_⟩
  intro direct
  exact direct.2.2.1

theorem theory_and_world_deflection_claims_do_not_reconstruct_route :
    (∀ claim,
      (setupWithoutCalculation.toTheoryModelContext
        declaredClaimsInterpretation).theoryEntails
          (gravitationalRayDeflectionTheoryAt TestTheory.selected
            uncalculatedModel)
          claim () ∧
        (setupWithoutCalculation.toTheoryModelContext
          declaredClaimsInterpretation).trueIn
            (gravitationalRayDeflectionWorldAt TestWorld.selected
              uncalculatedModel)
            claim ()) ∧
      ¬setupWithoutCalculation.GravitationalRayDeflectionRouteApplicableAt
        uncalculatedModel := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.1 route.1.2

inductive PhysicalRayDescription where
  | acceleratedCoordinateLight
  | staticMetricNullGeometry
deriving DecidableEq, Repr

inductive PhysicalRayRegime where
  | firstOrderSolar
  | staticMetricSolar
deriving DecidableEq, Repr

inductive PhysicalRayPropagation where
  | huygensGrazingRay
  | metricNullRay
deriving DecidableEq, Repr

inductive PhysicalRayAngle where
  | firstOrderSolarAngle
  | metricSolarAngle
  | zeroAngle
deriving DecidableEq, Repr

def physicalSolarAngleHundredths : PhysicalRayAngle → Nat
  | .firstOrderSolarAngle => 83
  | .metricSolarAngle => 170
  | .zeroAngle => 0

def physicalFirstOrderRayContext :
    GravitationalRayDeflectionContext
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle where
  selectedDescription := .acceleratedCoordinateLight
  selectedRegime := .firstOrderSolar
  selectedPropagationSetup := .huygensGrazingRay
  selectedDeflection := .firstOrderSolarAngle
  validity :=
    { validAt := fun description regime =>
        match description, regime with
        | .acceleratedCoordinateLight, .firstOrderSolar => True
        | .staticMetricNullGeometry, .staticMetricSolar => True
        | _, _ => False }
  gravitationalLightPropagationAt := fun propagation regime =>
    match propagation, regime with
    | .huygensGrazingRay, .firstOrderSolar => True
    | .metricNullRay, .staticMetricSolar => True
    | _, _ => False
  deflectionCalculatedAt := fun description propagation angle regime =>
    match description, propagation, angle, regime with
    | .acceleratedCoordinateLight, .huygensGrazingRay,
        .firstOrderSolarAngle, .firstOrderSolar => True
    | .staticMetricNullGeometry, .metricNullRay,
        .metricSolarAngle, .staticMetricSolar => True
    | _, _, _, _ => False
  deflectionMagnitudeNonzero := fun angle =>
    match angle with
    | .firstOrderSolarAngle | .metricSolarAngle => True
    | .zeroAngle => False

def physicalFirstOrderRayModel :
    GravitationalRayDeflectionModel
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  physicalFirstOrderRayContext.modelAt
    .acceleratedCoordinateLight .firstOrderSolar
      .huygensGrazingRay .firstOrderSolarAngle

def physicalRayPropagationWithoutCalculationContext :
    GravitationalRayDeflectionContext
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  { physicalFirstOrderRayContext with
    deflectionCalculatedAt := fun description propagation angle regime =>
      match description, propagation, angle, regime with
      | .staticMetricNullGeometry, .metricNullRay,
          .metricSolarAngle, .staticMetricSolar => True
      | _, _, _, _ => False }

def physicalRayPropagationWithoutCalculationModel :
    GravitationalRayDeflectionModel
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  physicalRayPropagationWithoutCalculationContext.modelAt
    .acceleratedCoordinateLight .firstOrderSolar
      .huygensGrazingRay .firstOrderSolarAngle

def physicalCalculatedZeroRayContext :
    GravitationalRayDeflectionContext
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  { physicalFirstOrderRayContext with
    selectedDeflection := .zeroAngle
    deflectionCalculatedAt := fun description propagation angle regime =>
      match description, propagation, angle, regime with
      | .acceleratedCoordinateLight, .huygensGrazingRay,
          .zeroAngle, .firstOrderSolar => True
      | _, _, _, _ => False }

def physicalCalculatedZeroRayModel :
    GravitationalRayDeflectionModel
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  physicalCalculatedZeroRayContext.modelAt
    .acceleratedCoordinateLight .firstOrderSolar
      .huygensGrazingRay .zeroAngle

def staticMetricRayControlContext :
    GravitationalRayDeflectionContext
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  { physicalFirstOrderRayContext with
    selectedDescription := .staticMetricNullGeometry
    selectedRegime := .staticMetricSolar
    selectedPropagationSetup := .metricNullRay
    selectedDeflection := .metricSolarAngle }

def staticMetricRayControlModel :
    GravitationalRayDeflectionModel
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle :=
  staticMetricRayControlContext.modelAt
    .staticMetricNullGeometry .staticMetricSolar
      .metricNullRay .metricSolarAngle

theorem gravitational_ray_deflection_distinguishes_descriptions_rays_angles_and_metric_controls :
    physicalFirstOrderRayModel.description ≠
        staticMetricRayControlModel.description ∧
      physicalFirstOrderRayModel.propagationSetup ≠
          staticMetricRayControlModel.propagationSetup ∧
        physicalFirstOrderRayModel.deflection ≠
            staticMetricRayControlModel.deflection ∧
          physicalSolarAngleHundredths
              physicalFirstOrderRayModel.deflection = 83 ∧
            physicalSolarAngleHundredths
                staticMetricRayControlModel.deflection = 170 ∧
              physicalRayPropagationWithoutCalculationModel.gravitationalLightPropagationAt
                  .huygensGrazingRay .firstOrderSolar ∧
                ¬physicalRayPropagationWithoutCalculationModel.deflectionCalculatedAt
                    .acceleratedCoordinateLight .huygensGrazingRay
                      .firstOrderSolarAngle .firstOrderSolar ∧
                  physicalCalculatedZeroRayModel.deflectionCalculatedAt
                      .acceleratedCoordinateLight .huygensGrazingRay
                        .zeroAngle .firstOrderSolar ∧
                    ¬physicalCalculatedZeroRayModel.deflectionMagnitudeNonzero
                        .zeroAngle ∧
                      physicalFirstOrderRayContext.EstablishedGravitationalRayDeflectionAt
                          physicalFirstOrderRayModel ∧
                        staticMetricRayControlContext.EstablishedGravitationalRayDeflectionAt
                            staticMetricRayControlModel := by
  simp [physicalFirstOrderRayModel, staticMetricRayControlModel,
    physicalRayPropagationWithoutCalculationModel,
    physicalCalculatedZeroRayModel, physicalFirstOrderRayContext,
    staticMetricRayControlContext,
    physicalRayPropagationWithoutCalculationContext,
    physicalCalculatedZeroRayContext, physicalSolarAngleHundredths,
    EstablishedGravitationalRayDeflectionAt,
    SelectedRayDeflectionSemanticsAt,
    GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
    modelAt]

inductive PhysicalGravitationalRaySource where
  | einstein1911
  | einstein1916
deriving DecidableEq

inductive PhysicalGravitationalRaySourceDerivation where
  | coordinateSpeedPotentialGradientHuygens
  | staticMetricNullConditionAndHuygens
deriving DecidableEq

inductive PhysicalGravitationalRaySourceEvidence where
  | coordinateSpeedEquationThree
  | huygensWavefrontEquationFour
  | firstOrderPointMassSolarReduction
  | staticMetricComponentsEquationSeventy
  | nullPropagationEquationSeventyThree
  | fullMetricDeflectionEquationSeventyFour
  | proposedSolarEclipseObservation
deriving DecidableEq

inductive PhysicalGravitationalRayScopeClaim where
  | sourceQualifiedWeakFieldSolarDeflection
  | equivalenceAloneYieldsFullMetricFactorOfTwo
  | staticMetricDerivationDoesNotUseHuygensPrinciple
  | temporalMetricComponentAloneYieldsFullDeflection
  | roundedSolarReportsAreExactlyRelatedByTwo
  | originalPapersAlreadyConfirmedBendingByEclipse
  | firstOrderPointMassLawIsExactAtArbitraryFieldStrength
  | gravitationalRedshiftAloneDerivesLightBending
deriving DecidableEq

/-- Original potential, wavefront, metric, null-ray, and reported-angle data. -/
structure PhysicalSourceGravitationalRayReadout where
  source : PhysicalGravitationalRaySource
  derivation : PhysicalGravitationalRaySourceDerivation
  selectedEvidence : PhysicalGravitationalRaySourceEvidence
  model :
    GravitationalRayDeflectionModel
      PhysicalRayDescription PhysicalRayRegime
        PhysicalRayPropagation PhysicalRayAngle
  referenceLightSpeedValue : Real
  potentialDifferenceValue : Real
  lowerPointCoordinateSpeedValue : Real
  upperPointCoordinateSpeedValue : Real
  phasePointSeparationValue : Real
  timeIncrementValue : Real
  normalCoordinateSpeedDerivativeValue : Real
  normalPotentialDerivativeValue : Real
  localCurvaturePerPathLengthValue : Real
  potentialGradientPathIntegralValue : Real
  gravitationalConstantValue : Real
  sourceMassValue : Real
  impactParameterValue : Real
  radialPotentialIntegralValue : Real
  temporalMetricContributionValue : Real
  spatialMetricContributionValue : Real
  totalDeflectionAngleValue : Real
  reportedSolarDeflectionRadianValue : Real
  reportedSolarDeflectionHundredthsValue : Nat
  reportedJupiterDeflectionHundredthsValue : Nat
  pointMassParameterValue : Real
  einsteinCouplingValue : Real
  sourceRadiusValue : Real
  propagationCoordinateValue : Real
  temporalMetricComponentValue : Real
  radialSpatialMetricComponentValue : Real
  propagationSpatialMetricComponentValue : Real
  coordinateRaySpeedSquaredValue : Real
  printedMetricSpeedExpansionValue : Real
  nullMetricConsistentFirstOrderSpeedValue : Real
  integratedMetricSpeedGradientValue : Real
  positionDependentCoordinateSpeedRetained : Bool
  potentialGradientCalculationRetained : Bool
  huygensWavefrontConstructionRetained : Bool
  staticPointMassMetricRetained : Bool
  metricNullPropagationRetained : Bool
  printedMetricSpeedExpansionRetained : Bool
  temporalMetricContributionRetained : Bool
  spatialMetricContributionRetained : Bool
  controlledFirstOrderApproximationRetained : Bool
  eclipseObservationProposed : Bool
  eclipseObservationAlreadyConfirmed : Bool
  exactStrongFieldDeflectionEstablished : Bool

def PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
    (readout : PhysicalSourceGravitationalRayReadout) : Prop :=
  readout.source = .einstein1911 ∧
    readout.derivation = .coordinateSpeedPotentialGradientHuygens ∧
      readout.model.NonvacuousGravitationalRayDeflectionAt ∧
        0 < readout.referenceLightSpeedValue ∧
          0 < readout.phasePointSeparationValue ∧
            0 < readout.timeIncrementValue ∧
              0 < readout.sourceMassValue ∧
                0 < readout.impactParameterValue ∧
                  readout.positionDependentCoordinateSpeedRetained = true ∧
                    readout.potentialGradientCalculationRetained = true ∧
                      readout.huygensWavefrontConstructionRetained = true ∧
                        (readout.lowerPointCoordinateSpeedValue -
                            readout.upperPointCoordinateSpeedValue) *
                              readout.timeIncrementValue /
                                readout.phasePointSeparationValue =
                          -readout.normalCoordinateSpeedDerivativeValue *
                            readout.timeIncrementValue ∧
                          readout.localCurvaturePerPathLengthValue =
                            -(1 / readout.referenceLightSpeedValue) *
                              readout.normalCoordinateSpeedDerivativeValue ∧
                            readout.localCurvaturePerPathLengthValue =
                              -(1 / readout.referenceLightSpeedValue ^ 2) *
                                readout.normalPotentialDerivativeValue ∧
                              readout.totalDeflectionAngleValue =
                                -(1 / readout.referenceLightSpeedValue ^ 2) *
                                  readout.potentialGradientPathIntegralValue ∧
                                readout.radialPotentialIntegralValue =
                                  2 * readout.gravitationalConstantValue *
                                    readout.sourceMassValue /
                                      readout.impactParameterValue ∧
                                  readout.totalDeflectionAngleValue =
                                    readout.radialPotentialIntegralValue /
                                      readout.referenceLightSpeedValue ^ 2 ∧
                                    readout.temporalMetricContributionValue =
                                      readout.totalDeflectionAngleValue ∧
                                      readout.spatialMetricContributionValue =
                                        0 ∧
                                        readout.reportedSolarDeflectionRadianValue =
                                          (4 : Real) / 10 ^ 6 ∧
                                          readout.totalDeflectionAngleValue =
                                            readout.reportedSolarDeflectionRadianValue ∧
                                            readout.reportedSolarDeflectionHundredthsValue =
                                              83 ∧
                                              readout.staticPointMassMetricRetained =
                                                false ∧
                                                readout.eclipseObservationProposed =
                                                  true ∧
                                                  readout.eclipseObservationAlreadyConfirmed =
                                                    false

def PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
    (readout : PhysicalSourceGravitationalRayReadout) : Prop :=
  readout.source = .einstein1916 ∧
    readout.derivation = .staticMetricNullConditionAndHuygens ∧
      readout.model.NonvacuousGravitationalRayDeflectionAt ∧
        0 < readout.pointMassParameterValue ∧
          0 < readout.sourceRadiusValue ∧
            0 < readout.impactParameterValue ∧
              readout.staticPointMassMetricRetained = true ∧
                readout.metricNullPropagationRetained = true ∧
                  readout.huygensWavefrontConstructionRetained = true ∧
                    readout.temporalMetricContributionRetained = true ∧
                      readout.spatialMetricContributionRetained = true ∧
                        readout.controlledFirstOrderApproximationRetained =
                          true ∧
                          readout.temporalMetricComponentValue =
                            1 - readout.pointMassParameterValue /
                              readout.sourceRadiusValue ∧
                            readout.radialSpatialMetricComponentValue =
                              -(1 + readout.pointMassParameterValue /
                                readout.sourceRadiusValue) ∧
                              readout.propagationSpatialMetricComponentValue =
                                -(1 + readout.pointMassParameterValue *
                                  readout.propagationCoordinateValue ^ 2 /
                                    readout.sourceRadiusValue ^ 3) ∧
                                readout.propagationSpatialMetricComponentValue *
                                    readout.coordinateRaySpeedSquaredValue +
                                  readout.temporalMetricComponentValue = 0 ∧
                                  readout.printedMetricSpeedExpansionRetained =
                                    true ∧
                                    readout.printedMetricSpeedExpansionValue =
                                      1 + readout.pointMassParameterValue /
                                        (2 * readout.sourceRadiusValue) *
                                          (1 + readout.propagationCoordinateValue ^ 2 /
                                            readout.sourceRadiusValue ^ 2) ∧
                                      readout.nullMetricConsistentFirstOrderSpeedValue =
                                        1 - readout.pointMassParameterValue /
                                          (2 * readout.sourceRadiusValue) *
                                            (1 + readout.propagationCoordinateValue ^ 2 /
                                              readout.sourceRadiusValue ^ 2) ∧
                                        readout.printedMetricSpeedExpansionValue ≠
                                          readout.nullMetricConsistentFirstOrderSpeedValue ∧
                                          readout.einsteinCouplingValue *
                                              readout.sourceMassValue =
                                            8 * Real.pi *
                                              readout.pointMassParameterValue ∧
                                            readout.totalDeflectionAngleValue =
                                              2 * readout.pointMassParameterValue /
                                                readout.impactParameterValue ∧
                                              4 * Real.pi *
                                                  readout.impactParameterValue *
                                                  readout.totalDeflectionAngleValue =
                                                readout.einsteinCouplingValue *
                                                  readout.sourceMassValue ∧
                                                readout.totalDeflectionAngleValue =
                                                  readout.temporalMetricContributionValue +
                                                    readout.spatialMetricContributionValue ∧
                                                  readout.temporalMetricContributionValue =
                                                    readout.spatialMetricContributionValue ∧
                                                    0 < readout.spatialMetricContributionValue ∧
                                                      readout.integratedMetricSpeedGradientValue =
                                                        readout.totalDeflectionAngleValue ∧
                                                        readout.reportedSolarDeflectionHundredthsValue =
                                                          170 ∧
                                                          readout.reportedJupiterDeflectionHundredthsValue =
                                                            2 ∧
                                                            readout.eclipseObservationAlreadyConfirmed =
                                                              false

def PhysicalEinsteinSolarDeflectionOpenEvidenceAt
    (readout : PhysicalSourceGravitationalRayReadout) : Prop :=
  0 < readout.totalDeflectionAngleValue ∧
    0 < readout.reportedSolarDeflectionHundredthsValue ∧
      readout.eclipseObservationAlreadyConfirmed = false ∧
        readout.controlledFirstOrderApproximationRetained = true ∧
          readout.exactStrongFieldDeflectionEstablished = false

noncomputable def physicalEinstein1911RayReadout :
    PhysicalSourceGravitationalRayReadout where
  source := .einstein1911
  derivation := .coordinateSpeedPotentialGradientHuygens
  selectedEvidence := .huygensWavefrontEquationFour
  model := physicalFirstOrderRayModel
  referenceLightSpeedValue := 1
  potentialDifferenceValue := -(2 : Real) / 10 ^ 6
  lowerPointCoordinateSpeedValue := 1 - (2 : Real) / 10 ^ 6
  upperPointCoordinateSpeedValue := 1
  phasePointSeparationValue := 1
  timeIncrementValue := 1
  normalCoordinateSpeedDerivativeValue := (2 : Real) / 10 ^ 6
  normalPotentialDerivativeValue := (2 : Real) / 10 ^ 6
  localCurvaturePerPathLengthValue := -(2 : Real) / 10 ^ 6
  potentialGradientPathIntegralValue := -(4 : Real) / 10 ^ 6
  gravitationalConstantValue := 1
  sourceMassValue := (2 : Real) / 10 ^ 6
  impactParameterValue := 1
  radialPotentialIntegralValue := (4 : Real) / 10 ^ 6
  temporalMetricContributionValue := (4 : Real) / 10 ^ 6
  spatialMetricContributionValue := 0
  totalDeflectionAngleValue := (4 : Real) / 10 ^ 6
  reportedSolarDeflectionRadianValue := (4 : Real) / 10 ^ 6
  reportedSolarDeflectionHundredthsValue := 83
  reportedJupiterDeflectionHundredthsValue := 1
  pointMassParameterValue := 0
  einsteinCouplingValue := 0
  sourceRadiusValue := 1
  propagationCoordinateValue := 0
  temporalMetricComponentValue := 1
  radialSpatialMetricComponentValue := -1
  propagationSpatialMetricComponentValue := -1
  coordinateRaySpeedSquaredValue := 1
  printedMetricSpeedExpansionValue := 1
  nullMetricConsistentFirstOrderSpeedValue := 1
  integratedMetricSpeedGradientValue := 0
  positionDependentCoordinateSpeedRetained := true
  potentialGradientCalculationRetained := true
  huygensWavefrontConstructionRetained := true
  staticPointMassMetricRetained := false
  metricNullPropagationRetained := false
  printedMetricSpeedExpansionRetained := false
  temporalMetricContributionRetained := true
  spatialMetricContributionRetained := false
  controlledFirstOrderApproximationRetained := true
  eclipseObservationProposed := true
  eclipseObservationAlreadyConfirmed := false
  exactStrongFieldDeflectionEstablished := false

noncomputable def physicalEinstein1916RayReadout :
    PhysicalSourceGravitationalRayReadout where
  source := .einstein1916
  derivation := .staticMetricNullConditionAndHuygens
  selectedEvidence := .fullMetricDeflectionEquationSeventyFour
  model := staticMetricRayControlModel
  referenceLightSpeedValue := 1
  potentialDifferenceValue := 0
  lowerPointCoordinateSpeedValue := 1
  upperPointCoordinateSpeedValue := 1
  phasePointSeparationValue := 1
  timeIncrementValue := 1
  normalCoordinateSpeedDerivativeValue := 0
  normalPotentialDerivativeValue := 0
  localCurvaturePerPathLengthValue := 0
  potentialGradientPathIntegralValue := 0
  gravitationalConstantValue := (2 : Real) / 10 ^ 6
  sourceMassValue := 1
  impactParameterValue := 1
  radialPotentialIntegralValue := 0
  temporalMetricContributionValue := (4 : Real) / 10 ^ 6
  spatialMetricContributionValue := (4 : Real) / 10 ^ 6
  totalDeflectionAngleValue := (8 : Real) / 10 ^ 6
  reportedSolarDeflectionRadianValue := (8 : Real) / 10 ^ 6
  reportedSolarDeflectionHundredthsValue := 170
  reportedJupiterDeflectionHundredthsValue := 2
  pointMassParameterValue := (4 : Real) / 10 ^ 6
  einsteinCouplingValue := 8 * Real.pi * ((4 : Real) / 10 ^ 6)
  sourceRadiusValue := 1
  propagationCoordinateValue := 0
  temporalMetricComponentValue := 1 - (4 : Real) / 10 ^ 6
  radialSpatialMetricComponentValue := -(1 + (4 : Real) / 10 ^ 6)
  propagationSpatialMetricComponentValue := -1
  coordinateRaySpeedSquaredValue := 1 - (4 : Real) / 10 ^ 6
  printedMetricSpeedExpansionValue := 1 + (2 : Real) / 10 ^ 6
  nullMetricConsistentFirstOrderSpeedValue := 1 - (2 : Real) / 10 ^ 6
  integratedMetricSpeedGradientValue := (8 : Real) / 10 ^ 6
  positionDependentCoordinateSpeedRetained := true
  potentialGradientCalculationRetained := false
  huygensWavefrontConstructionRetained := true
  staticPointMassMetricRetained := true
  metricNullPropagationRetained := true
  printedMetricSpeedExpansionRetained := true
  temporalMetricContributionRetained := true
  spatialMetricContributionRetained := true
  controlledFirstOrderApproximationRetained := true
  eclipseObservationProposed := true
  eclipseObservationAlreadyConfirmed := false
  exactStrongFieldDeflectionEstablished := false

theorem physical_einstein_1911_coordinate_speed_huygens_solar_deflection_is_nonvacuous :
    PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
      physicalEinstein1911RayReadout := by
  dsimp [PhysicalEinstein1911PotentialGradientHuygensDeflectionAt,
    physicalEinstein1911RayReadout, physicalFirstOrderRayModel,
    physicalFirstOrderRayContext,
    GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
    modelAt]
  norm_num

theorem physical_einstein_1916_static_metric_null_huygens_deflection_is_nonvacuous :
    PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
      physicalEinstein1916RayReadout := by
  dsimp [PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt,
    physicalEinstein1916RayReadout, staticMetricRayControlModel,
    staticMetricRayControlContext, physicalFirstOrderRayContext,
    GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
    modelAt]
  norm_num
  constructor
  · rfl
  · constructor
    · field_simp
      change (500001 : Real) = 500000 + (1 + 0)
      norm_num
    · constructor
      · field_simp
        change (499999 : Real) = 500000 - (1 + 0)
        norm_num
      · ring

theorem physical_original_solar_deflection_predictions_remain_unconfirmed :
    PhysicalEinsteinSolarDeflectionOpenEvidenceAt
        physicalEinstein1911RayReadout ∧
      PhysicalEinsteinSolarDeflectionOpenEvidenceAt
        physicalEinstein1916RayReadout := by
  norm_num [PhysicalEinsteinSolarDeflectionOpenEvidenceAt,
    physicalEinstein1911RayReadout, physicalEinstein1916RayReadout]

noncomputable def physical1911MissingHuygensWavefrontControl :=
  { physicalEinstein1911RayReadout with
    huygensWavefrontConstructionRetained := false }

noncomputable def physical1911MissingPotentialGradientControl :=
  { physicalEinstein1911RayReadout with
    potentialGradientCalculationRetained := false }

noncomputable def physical1911WrongReportedSolarAngleControl :=
  { physicalEinstein1911RayReadout with
    reportedSolarDeflectionHundredthsValue := 170 }

noncomputable def physical1911RetrofittedSpatialMetricControl :=
  { physicalEinstein1911RayReadout with
    spatialMetricContributionValue := (4 : Real) / 10 ^ 6 }

noncomputable def physical1911ClaimedConfirmedEclipseControl :=
  { physicalEinstein1911RayReadout with
    eclipseObservationAlreadyConfirmed := true }

noncomputable def physical1916MissingHuygensPrincipleControl :=
  { physicalEinstein1916RayReadout with
    huygensWavefrontConstructionRetained := false }

noncomputable def physical1916MissingSpatialMetricContributionControl :=
  { physicalEinstein1916RayReadout with
    spatialMetricContributionValue := 0
    spatialMetricContributionRetained := false }

noncomputable def physical1916MissingNullMetricConditionControl :=
  { physicalEinstein1916RayReadout with
    metricNullPropagationRetained := false }

noncomputable def physical1916MissingPrintedMetricSpeedControl :=
  { physicalEinstein1916RayReadout with
    printedMetricSpeedExpansionRetained := false }

noncomputable def physical1916SignCorrectedPrintedMetricSpeedControl :=
  { physicalEinstein1916RayReadout with
    printedMetricSpeedExpansionValue := 1 - (2 : Real) / 10 ^ 6 }

noncomputable def physical1916WrongFullDeflectionCoefficientControl :=
  { physicalEinstein1916RayReadout with
    totalDeflectionAngleValue := (4 : Real) / 10 ^ 6 }

noncomputable def physical1916WrongReportedSolarAngleControl :=
  { physicalEinstein1916RayReadout with
    reportedSolarDeflectionHundredthsValue := 83 }

noncomputable def physical1916ClaimedConfirmedEclipseControl :=
  { physicalEinstein1916RayReadout with
    eclipseObservationAlreadyConfirmed := true }

noncomputable def physical1916ClaimedExactStrongFieldControl :=
  { physicalEinstein1916RayReadout with
    exactStrongFieldDeflectionEstablished := true }

/-- The plus sign printed on p. 822 differs from the metric/null expansion. -/
theorem printed_1916_coordinate_speed_sign_differs_from_metric_null_expansion :
    physicalEinstein1916RayReadout.printedMetricSpeedExpansionValue ≠
      physicalEinstein1916RayReadout.nullMetricConsistentFirstOrderSpeedValue := by
  norm_num [physicalEinstein1916RayReadout]

theorem einstein_1916_printed_speed_and_metric_null_signs_are_independently_retained :
    PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
        physicalEinstein1916RayReadout ∧
      ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
          physical1916MissingPrintedMetricSpeedControl ∧
        ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
            physical1916SignCorrectedPrintedMetricSpeedControl ∧
          physicalEinstein1916RayReadout.printedMetricSpeedExpansionValue ≠
            physicalEinstein1916RayReadout.nullMetricConsistentFirstOrderSpeedValue := by
  refine ⟨physical_einstein_1916_static_metric_null_huygens_deflection_is_nonvacuous,
    ?_, ?_, printed_1916_coordinate_speed_sign_differs_from_metric_null_expansion⟩
  all_goals
    norm_num [PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt,
      physical1916MissingPrintedMetricSpeedControl,
      physical1916SignCorrectedPrintedMetricSpeedControl,
      physicalEinstein1916RayReadout, staticMetricRayControlModel,
      staticMetricRayControlContext, physicalFirstOrderRayContext,
      GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
      modelAt]

theorem einstein_1916_eclipse_and_strong_field_overclaims_are_independent :
    PhysicalEinsteinSolarDeflectionOpenEvidenceAt
        physicalEinstein1916RayReadout ∧
      ¬PhysicalEinsteinSolarDeflectionOpenEvidenceAt
          physical1916ClaimedConfirmedEclipseControl ∧
        ¬PhysicalEinsteinSolarDeflectionOpenEvidenceAt
            physical1916ClaimedExactStrongFieldControl := by
  refine ⟨physical_original_solar_deflection_predictions_remain_unconfirmed.2,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalEinsteinSolarDeflectionOpenEvidenceAt,
      physical1916ClaimedConfirmedEclipseControl,
      physical1916ClaimedExactStrongFieldControl,
      physicalEinstein1916RayReadout]

theorem einstein_1911_huygens_gradient_half_deflection_and_eclipse_scope_are_independent :
    PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
        physicalEinstein1911RayReadout ∧
      ¬PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
          physical1911MissingHuygensWavefrontControl ∧
        ¬PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
            physical1911MissingPotentialGradientControl ∧
          ¬PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
              physical1911WrongReportedSolarAngleControl ∧
            ¬PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
                physical1911RetrofittedSpatialMetricControl ∧
              ¬PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
                  physical1911ClaimedConfirmedEclipseControl := by
  refine ⟨physical_einstein_1911_coordinate_speed_huygens_solar_deflection_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalEinstein1911PotentialGradientHuygensDeflectionAt,
      physical1911MissingHuygensWavefrontControl,
      physical1911MissingPotentialGradientControl,
      physical1911WrongReportedSolarAngleControl,
      physical1911RetrofittedSpatialMetricControl,
      physical1911ClaimedConfirmedEclipseControl,
      physicalEinstein1911RayReadout, physicalFirstOrderRayModel,
      physicalFirstOrderRayContext,
      GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
      modelAt]

theorem einstein_1916_metric_null_huygens_spatial_bending_and_reports_are_independent :
    PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
        physicalEinstein1916RayReadout ∧
      ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
          physical1916MissingHuygensPrincipleControl ∧
        ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
            physical1916MissingSpatialMetricContributionControl ∧
          ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
              physical1916MissingNullMetricConditionControl ∧
            ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
                physical1916WrongFullDeflectionCoefficientControl ∧
              ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
                  physical1916WrongReportedSolarAngleControl ∧
                ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
                    physical1916ClaimedConfirmedEclipseControl := by
  refine ⟨physical_einstein_1916_static_metric_null_huygens_deflection_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt,
      physical1916MissingHuygensPrincipleControl,
      physical1916MissingSpatialMetricContributionControl,
      physical1916MissingNullMetricConditionControl,
      physical1916WrongFullDeflectionCoefficientControl,
      physical1916WrongReportedSolarAngleControl,
      physical1916ClaimedConfirmedEclipseControl,
      physicalEinstein1916RayReadout, staticMetricRayControlModel,
      staticMetricRayControlContext, physicalFirstOrderRayContext,
      GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
      modelAt]

theorem temporal_and_spatial_metric_bending_double_first_order_unrounded_prediction :
    physicalEinstein1916RayReadout.temporalMetricContributionValue =
        physicalEinstein1911RayReadout.totalDeflectionAngleValue ∧
      physicalEinstein1916RayReadout.spatialMetricContributionValue =
          physicalEinstein1911RayReadout.totalDeflectionAngleValue ∧
        physicalEinstein1916RayReadout.totalDeflectionAngleValue =
          2 * physicalEinstein1911RayReadout.totalDeflectionAngleValue ∧
          physicalEinstein1911RayReadout.reportedSolarDeflectionHundredthsValue =
              83 ∧
            physicalEinstein1916RayReadout.reportedSolarDeflectionHundredthsValue =
                170 ∧
              physicalEinstein1916RayReadout.reportedSolarDeflectionHundredthsValue ≠
                2 * physicalEinstein1911RayReadout.reportedSolarDeflectionHundredthsValue := by
  norm_num [physicalEinstein1911RayReadout, physicalEinstein1916RayReadout]

def physicalGravitationalRayScopePossibility :
    PossibilityStatusContext
      PhysicalGravitationalRayScopeClaim PhysicalGravitationalRaySource where
  consideredPossibleAt := fun claim source =>
    (source = .einstein1911 ∧
      (claim = .equivalenceAloneYieldsFullMetricFactorOfTwo ∨
        claim = .roundedSolarReportsAreExactlyRelatedByTwo ∨
        claim = .originalPapersAlreadyConfirmedBendingByEclipse ∨
        claim = .firstOrderPointMassLawIsExactAtArbitraryFieldStrength ∨
        claim = .gravitationalRedshiftAloneDerivesLightBending)) ∨
      (source = .einstein1916 ∧
        (claim = .staticMetricDerivationDoesNotUseHuygensPrinciple ∨
          claim = .temporalMetricComponentAloneYieldsFullDeflection ∨
          claim = .roundedSolarReportsAreExactlyRelatedByTwo ∨
          claim = .originalPapersAlreadyConfirmedBendingByEclipse ∨
          claim = .firstOrderPointMassLawIsExactAtArbitraryFieldStrength ∨
          claim = .gravitationalRedshiftAloneDerivesLightBending))

def physicalGravitationalRayScopeEstablishment :
    EstablishmentStatusContext
      PhysicalGravitationalRayScopeClaim PhysicalGravitationalRaySource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedWeakFieldSolarDeflection

theorem gravitational_ray_source_overclaims_remain_epistemically_open :
    physicalGravitationalRayScopePossibility.TentativeAt
        physicalGravitationalRayScopeEstablishment
          .equivalenceAloneYieldsFullMetricFactorOfTwo .einstein1911 ∧
      physicalGravitationalRayScopePossibility.TentativeAt
          physicalGravitationalRayScopeEstablishment
            .staticMetricDerivationDoesNotUseHuygensPrinciple .einstein1916 ∧
        physicalGravitationalRayScopePossibility.TentativeAt
            physicalGravitationalRayScopeEstablishment
              .temporalMetricComponentAloneYieldsFullDeflection .einstein1916 ∧
          physicalGravitationalRayScopePossibility.TentativeAt
              physicalGravitationalRayScopeEstablishment
                .roundedSolarReportsAreExactlyRelatedByTwo .einstein1916 ∧
            physicalGravitationalRayScopePossibility.TentativeAt
                physicalGravitationalRayScopeEstablishment
                  .originalPapersAlreadyConfirmedBendingByEclipse
                    .einstein1911 ∧
              physicalGravitationalRayScopePossibility.TentativeAt
                  physicalGravitationalRayScopeEstablishment
                    .firstOrderPointMassLawIsExactAtArbitraryFieldStrength
                      .einstein1916 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGravitationalRayScopePossibility,
    physicalGravitationalRayScopeEstablishment]

theorem
    gravitational_ray_sources_distinguish_huygens_temporal_spatial_metric_and_rounded_angles :
    physicalEinstein1911RayReadout.source ≠
        physicalEinstein1916RayReadout.source ∧
      physicalEinstein1911RayReadout.derivation ≠
          physicalEinstein1916RayReadout.derivation ∧
        PhysicalEinstein1911PotentialGradientHuygensDeflectionAt
            physicalEinstein1911RayReadout ∧
          PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
              physicalEinstein1916RayReadout ∧
            physicalEinstein1916RayReadout.totalDeflectionAngleValue =
              2 * physicalEinstein1911RayReadout.totalDeflectionAngleValue ∧
              ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
                  physical1916MissingHuygensPrincipleControl ∧
                ¬PhysicalEinstein1916StaticMetricNullHuygensDeflectionAt
                    physical1916MissingSpatialMetricContributionControl ∧
                  physicalEinstein1911RayReadout.reportedSolarDeflectionHundredthsValue =
                      83 ∧
                    physicalEinstein1916RayReadout.reportedSolarDeflectionHundredthsValue =
                      170 := by
  refine ⟨by simp [physicalEinstein1911RayReadout,
      physicalEinstein1916RayReadout],
    by simp [physicalEinstein1911RayReadout,
      physicalEinstein1916RayReadout],
    physical_einstein_1911_coordinate_speed_huygens_solar_deflection_is_nonvacuous,
    physical_einstein_1916_static_metric_null_huygens_deflection_is_nonvacuous,
    temporal_and_spatial_metric_bending_double_first_order_unrounded_prediction.2.2.1,
    einstein_1916_metric_null_huygens_spatial_bending_and_reports_are_independent.2.1,
    einstein_1916_metric_null_huygens_spatial_bending_and_reports_are_independent.2.2.1,
    by rfl, by rfl⟩

end Countermodels

namespace ModelSensitivity

def retainedContext :
    GravitationalRayDeflectionContext Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedPropagationSetup := false
  selectedDeflection := false
  validity := { validAt := fun _ _ => True }
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => True
  deflectionMagnitudeNonzero := fun _ => True

def retainedModel :
    GravitationalRayDeflectionModel Bool Bool Bool Bool :=
  retainedContext.modelAt false false false false

def changedDescriptionModel := { retainedModel with description := true }
def changedRegimeModel := { retainedModel with regime := true }
def changedPropagationSetupModel :=
  { retainedModel with propagationSetup := true }
def changedDeflectionModel := { retainedModel with deflection := true }
def changedValidityModel :=
  { retainedModel with validAt := fun _ _ => False }
def changedPropagationRelationModel :=
  { retainedModel with gravitationalLightPropagationAt := fun _ _ => False }
def changedCalculationRelationModel :=
  { retainedModel with deflectionCalculatedAt := fun _ _ _ _ => False }
def changedNonzeroRelationModel :=
  { retainedModel with deflectionMagnitudeNonzero := fun _ => False }

theorem description_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedDescriptionModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg GravitationalRayDeflectionModel.description selected)

theorem regime_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt changedRegimeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg GravitationalRayDeflectionModel.regime selected)

theorem propagation_setup_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedPropagationSetupModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg GravitationalRayDeflectionModel.propagationSetup selected)

theorem deflection_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedDeflectionModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg GravitationalRayDeflectionModel.deflection selected)

theorem validity_relation_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedValidityModel := by
  intro selected
  have functionEquality :=
    congrArg GravitationalRayDeflectionModel.validAt selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem propagation_relation_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedPropagationRelationModel := by
  intro selected
  have functionEquality :=
    congrArg
      GravitationalRayDeflectionModel.gravitationalLightPropagationAt selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem calculation_relation_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedCalculationRelationModel := by
  intro selected
  have functionEquality :=
    congrArg GravitationalRayDeflectionModel.deflectionCalculatedAt selected
  have pointEquality :=
    congrFun
      (congrFun (congrFun (congrFun functionEquality false) false) false)
      false
  exact Eq.mpr pointEquality trivial

theorem nonzero_relation_is_retained :
    ¬retainedContext.SelectedRayDeflectionSemanticsAt
      changedNonzeroRelationModel := by
  intro selected
  have functionEquality :=
    congrArg GravitationalRayDeflectionModel.deflectionMagnitudeNonzero selected
  have pointEquality := congrFun functionEquality false
  exact Eq.mpr pointEquality trivial

theorem all_eight_ray_deflection_model_components_are_observable :
    (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedDescriptionModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedRegimeModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedPropagationSetupModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedDeflectionModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedValidityModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedPropagationRelationModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedCalculationRelationModel) ∧
      (¬retainedContext.SelectedRayDeflectionSemanticsAt
        changedNonzeroRelationModel) := by
  exact
    ⟨description_is_retained, regime_is_retained,
      propagation_setup_is_retained, deflection_is_retained,
      validity_relation_is_retained, propagation_relation_is_retained,
      calculation_relation_is_retained, nonzero_relation_is_retained⟩

end ModelSensitivity

end GravitationalRayDeflectionContext

/-- Physically distinct source routes leading from clocks to solar bending. -/
inductive GravitationalOpticalDerivationMode where
  | acceleratedCoordinateSpeedHuygens
  | staticMetricNullRay
deriving DecidableEq

/--
Proof-free comparison of an actual local-clock frequency shift with an
independent gravitational ray-deflection calculation. The propagation
identification, source-specific derivation, and calibrated reported angle
remain separate from both technical endpoints.
-/
structure GravitationalFrequencyRayHandoff
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Location : Type uLocation)
    (Signal : Type uSignal)
    (Phenomenon : Type uPhenomenon)
    (PropagationSetup : Type uPropagationSetup)
    (Deflection : Type uDeflection) where
  frequencyModel :
    GravitationalFrequencyShiftModel
      Description Regime Location Signal Phenomenon
  rayModel :
    GravitationalRayDeflectionModel
      Description Regime PropagationSetup Deflection
  derivationMode : GravitationalOpticalDerivationMode
  signalAndRayRepresentCommonPropagationAt :
    Signal -> PropagationSetup -> Description -> Regime -> Prop
  deflectionHundredthsAt : Deflection -> Nat
  reportedSolarDeflectionHundredths : Nat
  paperLocalOpticalDerivationAt :
    GravitationalFrequencyShiftModel
        Description Regime Location Signal Phenomenon ->
      GravitationalRayDeflectionModel
          Description Regime PropagationSetup Deflection ->
        GravitationalOpticalDerivationMode -> Prop

namespace GravitationalFrequencyRayHandoff

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Location : Type uLocation}
  {Signal : Type uSignal}
  {Phenomenon : Type uPhenomenon}
  {PropagationSetup : Type uPropagationSetup}
  {Deflection : Type uDeflection}

/-- The two routes share actual optical data and one positive source value. -/
def SelectedGravitationalFrequencyRayAlignmentAt
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection) : Prop :=
  handoff.frequencyModel.description = handoff.rayModel.description /\
    handoff.frequencyModel.regime = handoff.rayModel.regime /\
      handoff.signalAndRayRepresentCommonPropagationAt
          handoff.frequencyModel.signal handoff.rayModel.propagationSetup
          handoff.frequencyModel.description handoff.frequencyModel.regime /\
        handoff.deflectionHundredthsAt handoff.rayModel.deflection =
            handoff.reportedSolarDeflectionHundredths /\
          0 < handoff.reportedSolarDeflectionHundredths

/-- Matching indices and an angle still do not supply the source derivation. -/
def SelectedGravitationalFrequencyRayHandoffAt
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection) : Prop :=
  handoff.SelectedGravitationalFrequencyRayAlignmentAt /\
    handoff.paperLocalOpticalDerivationAt
      handoff.frequencyModel handoff.rayModel handoff.derivationMode

/-- Both actual optical predictions, their source bridge, and angle coexist. -/
def NonvacuousGravitationalFrequencyAndRayDeflectionAt
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection) : Prop :=
  handoff.frequencyModel.NonvacuousGravitationalFrequencyShiftAt /\
    handoff.SelectedGravitationalFrequencyRayHandoffAt /\
      handoff.rayModel.NonvacuousGravitationalRayDeflectionAt

/--
The sourced optical handoff selects both child models exactly, retains their
independent frequency-shift and ray-deflection derivations, and separately
requires the paper-local argument connecting the signal to the solar ray.
-/
def SourceSensitiveGravitationalFrequencyRayHandoffAt
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon)
    (rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    (frequencySourceDerivation : FrequencyDerivation)
    (frequencyDerivationObtains : FrequencyDerivation -> Prop)
    (raySourceDerivation : RayDerivation)
    (rayDerivationObtains : RayDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  frequencyContext.SelectedGravitationalFrequencyShiftSemanticsAt
      handoff.frequencyModel ∧
    rayContext.SelectedRayDeflectionSemanticsAt handoff.rayModel ∧
      handoff.SelectedGravitationalFrequencyRayHandoffAt ∧
        (frequencyContext
          |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
            handoff.frequencyModel frequencySourceDerivation
              frequencyDerivationObtains) ∧
          (rayContext
            |>.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
              handoff.rayModel raySourceDerivation rayDerivationObtains) ∧
            handoffDerivationObtains handoffSourceDerivation

/--
The actual clock shift, calculated nonzero bending, calibrated historical
angle, and independently sourced optical comparison coexist.
-/
def SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon)
    (rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    (frequencySourceDerivation : FrequencyDerivation)
    (frequencyDerivationObtains : FrequencyDerivation -> Prop)
    (raySourceDerivation : RayDerivation)
    (rayDerivationObtains : RayDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt ∧
    handoff.SourceSensitiveGravitationalFrequencyRayHandoffAt
      frequencyContext rayContext
        frequencySourceDerivation frequencyDerivationObtains
          raySourceDerivation rayDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

theorem frequency_handoff_and_ray_deflection_realize_composed_optical_prediction
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (frequency :
      handoff.frequencyModel.NonvacuousGravitationalFrequencyShiftAt)
    (optical : handoff.SelectedGravitationalFrequencyRayHandoffAt)
    (deflection :
      handoff.rayModel.NonvacuousGravitationalRayDeflectionAt) :
    handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt :=
  ⟨frequency, optical, deflection⟩

/-- Separately sourced children still require a sourced optical comparison. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_optical_handoff
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon)
    (rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    (frequencySourceDerivation : FrequencyDerivation)
    (frequencyDerivationObtains : FrequencyDerivation -> Prop)
    (raySourceDerivation : RayDerivation)
    (rayDerivationObtains : RayDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (frequencySelected :
      frequencyContext.SelectedGravitationalFrequencyShiftSemanticsAt
        handoff.frequencyModel)
    (raySelected :
      rayContext.SelectedRayDeflectionSemanticsAt handoff.rayModel)
    (optical : handoff.SelectedGravitationalFrequencyRayHandoffAt)
    (frequencyExplanation :
      frequencyContext
        |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
          handoff.frequencyModel frequencySourceDerivation
            frequencyDerivationObtains)
    (rayExplanation :
      rayContext.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        handoff.rayModel raySourceDerivation rayDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveGravitationalFrequencyRayHandoffAt
      frequencyContext rayContext
        frequencySourceDerivation frequencyDerivationObtains
          raySourceDerivation rayDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨frequencySelected, raySelected, optical, frequencyExplanation,
    rayExplanation, handoffSourceRealized⟩

/-- Source-sensitive optical composition keeps the actual calibrated result. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_optical_composition
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon)
    (rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection)
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    (frequencySourceDerivation : FrequencyDerivation)
    (frequencyDerivationObtains : FrequencyDerivation -> Prop)
    (raySourceDerivation : RayDerivation)
    (rayDerivationObtains : RayDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed :
      handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt)
    (frequencySelected :
      frequencyContext.SelectedGravitationalFrequencyShiftSemanticsAt
        handoff.frequencyModel)
    (raySelected :
      rayContext.SelectedRayDeflectionSemanticsAt handoff.rayModel)
    (frequencyExplanation :
      frequencyContext
        |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
          handoff.frequencyModel frequencySourceDerivation
            frequencyDerivationObtains)
    (rayExplanation :
      rayContext.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
        handoff.rayModel raySourceDerivation rayDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
      frequencyContext rayContext
        frequencySourceDerivation frequencyDerivationObtains
          raySourceDerivation rayDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_optical_handoff
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                frequencySelected raySelected composed.2.1
                  frequencyExplanation rayExplanation handoffSourceRealized⟩

/-- Forgetting all three source derivations keeps the physical predictions. -/
theorem source_sensitive_optical_composition_entails_ordinary_composition
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    {frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon}
    {rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection}
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    {frequencySourceDerivation : FrequencyDerivation}
    {frequencyDerivationObtains : FrequencyDerivation -> Prop}
    {raySourceDerivation : RayDerivation}
    {rayDerivationObtains : RayDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt :=
  sourceSensitive.1

/-- The sourced optical comparison exposes its local-clock derivation. -/
theorem source_sensitive_optical_handoff_exposes_frequency_derivation
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    {frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon}
    {rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection}
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    {frequencySourceDerivation : FrequencyDerivation}
    {frequencyDerivationObtains : FrequencyDerivation -> Prop}
    {raySourceDerivation : RayDerivation}
    {rayDerivationObtains : RayDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGravitationalFrequencyRayHandoffAt
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    frequencyDerivationObtains frequencySourceDerivation :=
  frequencyContext.source_structural_explanation_exposes_derivation
    handoff.frequencyModel sourceSensitive.2.2.2.1

/-- The sourced optical comparison exposes its solar-ray derivation. -/
theorem source_sensitive_optical_handoff_exposes_ray_derivation
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    {frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon}
    {rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection}
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    {frequencySourceDerivation : FrequencyDerivation}
    {frequencyDerivationObtains : FrequencyDerivation -> Prop}
    {raySourceDerivation : RayDerivation}
    {rayDerivationObtains : RayDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGravitationalFrequencyRayHandoffAt
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    rayDerivationObtains raySourceDerivation :=
  rayContext
    |>.source_structural_gravitational_ray_deflection_explanation_exposes_derivation
      handoff.rayModel sourceSensitive.2.2.2.2.1

/-- Independently sourced child arguments cannot manufacture their join. -/
theorem source_sensitive_optical_handoff_exposes_handoff_derivation
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    {frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon}
    {rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection}
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    {frequencySourceDerivation : FrequencyDerivation}
    {frequencyDerivationObtains : FrequencyDerivation -> Prop}
    {raySourceDerivation : RayDerivation}
    {rayDerivationObtains : RayDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGravitationalFrequencyRayHandoffAt
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

theorem composed_optical_prediction_retains_nonvacuous_frequency_shift
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (composed : handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt) :
    handoff.frequencyModel.NonvacuousGravitationalFrequencyShiftAt :=
  composed.1

theorem composed_optical_prediction_retains_nonvacuous_ray_deflection
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (composed : handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt) :
    handoff.rayModel.NonvacuousGravitationalRayDeflectionAt :=
  composed.2.2

theorem composed_optical_prediction_retains_positive_calibrated_solar_angle
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    (composed : handoff.NonvacuousGravitationalFrequencyAndRayDeflectionAt) :
    handoff.deflectionHundredthsAt handoff.rayModel.deflection =
        handoff.reportedSolarDeflectionHundredths /\
      0 < handoff.reportedSolarDeflectionHundredths :=
  composed.2.1.1.2.2.2

/-- Paper provenance does not erase the exact positive historical angle. -/
theorem source_sensitive_optical_composition_retains_calibrated_solar_angle
    (handoff :
      GravitationalFrequencyRayHandoff
        Description Regime Location Signal Phenomenon
          PropagationSetup Deflection)
    {frequencyContext :
      GravitationalFrequencyShiftContext
        Description Regime Location Signal Phenomenon}
    {rayContext :
      GravitationalRayDeflectionContext
        Description Regime PropagationSetup Deflection}
    {FrequencyDerivation RayDerivation HandoffDerivation : Type uDerivation}
    {frequencySourceDerivation : FrequencyDerivation}
    {frequencyDerivationObtains : FrequencyDerivation -> Prop}
    {raySourceDerivation : RayDerivation}
    {rayDerivationObtains : RayDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
        frequencyContext rayContext
          frequencySourceDerivation frequencyDerivationObtains
            raySourceDerivation rayDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.deflectionHundredthsAt handoff.rayModel.deflection =
        handoff.reportedSolarDeflectionHundredths ∧
      0 < handoff.reportedSolarDeflectionHundredths :=
  handoff.composed_optical_prediction_retains_positive_calibrated_solar_angle
    sourceSensitive.1

namespace Countermodels

def completedFrequencyShift :
    GravitationalFrequencyShiftModel Unit Unit Bool Unit Unit where
  description := ()
  regime := ()
  emitter := false
  receiver := true
  signal := ()
  phenomenon := ()
  validAt := fun _ _ => True
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => True

def firstOrderSolarRay :
    GravitationalRayDeflectionModel Unit Unit Unit Nat where
  description := ()
  regime := ()
  propagationSetup := ()
  deflection := 83
  validAt := fun _ _ => True
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => True
  deflectionMagnitudeNonzero := fun value => value ≠ 0

def staticMetricSolarRay :
    GravitationalRayDeflectionModel Unit Unit Unit Nat :=
  { firstOrderSolarRay with deflection := 170 }

def firstOrderOpticalHandoff :
    GravitationalFrequencyRayHandoff Unit Unit Bool Unit Unit Unit Nat where
  frequencyModel := completedFrequencyShift
  rayModel := firstOrderSolarRay
  derivationMode := .acceleratedCoordinateSpeedHuygens
  signalAndRayRepresentCommonPropagationAt := fun _ _ _ _ => True
  deflectionHundredthsAt := id
  reportedSolarDeflectionHundredths := 83
  paperLocalOpticalDerivationAt := fun frequency ray mode =>
    mode = .acceleratedCoordinateSpeedHuygens /\
      frequency.frequencyShiftRelativeToLocalClocks
          frequency.signal frequency.emitter frequency.receiver
            frequency.regime /\
        ray.deflectionCalculatedAt
          ray.description ray.propagationSetup ray.deflection ray.regime

def staticMetricOpticalHandoff :
    GravitationalFrequencyRayHandoff Unit Unit Bool Unit Unit Unit Nat where
  frequencyModel := completedFrequencyShift
  rayModel := staticMetricSolarRay
  derivationMode := .staticMetricNullRay
  signalAndRayRepresentCommonPropagationAt := fun _ _ _ _ => True
  deflectionHundredthsAt := id
  reportedSolarDeflectionHundredths := 170
  paperLocalOpticalDerivationAt := fun frequency ray mode =>
    mode = .staticMetricNullRay /\
      frequency.frequencyShiftRelativeToLocalClocks
          frequency.signal frequency.emitter frequency.receiver
            frequency.regime /\
        ray.deflectionCalculatedAt
          ray.description ray.propagationSetup ray.deflection ray.regime

theorem first_order_and_static_metric_optics_keep_source_angles_distinct :
    NonvacuousGravitationalFrequencyAndRayDeflectionAt
        firstOrderOpticalHandoff /\
      NonvacuousGravitationalFrequencyAndRayDeflectionAt
          staticMetricOpticalHandoff /\
        firstOrderOpticalHandoff.reportedSolarDeflectionHundredths = 83 /\
          staticMetricOpticalHandoff.reportedSolarDeflectionHundredths = 170 /\
            firstOrderOpticalHandoff.reportedSolarDeflectionHundredths <
              staticMetricOpticalHandoff.reportedSolarDeflectionHundredths := by
  norm_num [NonvacuousGravitationalFrequencyAndRayDeflectionAt,
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt,
    SelectedGravitationalFrequencyRayHandoffAt,
    SelectedGravitationalFrequencyRayAlignmentAt,
    GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt,
    firstOrderOpticalHandoff, staticMetricOpticalHandoff,
    completedFrequencyShift, firstOrderSolarRay, staticMetricSolarRay]

/-- Exact selected stationary-clock context for the inhabited 1911 audit. -/
def completedFrequencyShiftContext :
    GravitationalFrequencyShiftContext Unit Unit Bool Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedEmitter := false
  selectedReceiver := true
  selectedSignal := ()
  selectedPhenomenon := ()
  validity := { validAt := fun _ _ => True }
  staticGravitationalComparison := fun _ _ _ => True
  sameKindLocalClocks := fun _ _ _ => True
  signalTransferred := fun _ _ _ _ => True
  frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => True
  localClockRatesDiffer := fun _ _ _ => True
  spectralShiftPredicted := fun _ _ _ _ _ => True

/-- Exact selected 0.83-arcsecond solar-ray context for the same audit. -/
def firstOrderSolarRayContext :
    GravitationalRayDeflectionContext Unit Unit Unit Nat where
  selectedDescription := ()
  selectedRegime := ()
  selectedPropagationSetup := ()
  selectedDeflection := 83
  validity := { validAt := fun _ _ => True }
  gravitationalLightPropagationAt := fun _ _ => True
  deflectionCalculatedAt := fun _ _ _ _ => True
  deflectionMagnitudeNonzero := fun value => value ≠ 0

def availableOpticalChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingOpticalHandoffDerivation where
  | absent

def missingOpticalHandoffDerivationObtains :
    MissingOpticalHandoffDerivation -> Prop :=
  fun _ => False

/--
The actual 0.83-arcsecond composed prediction and both independently sourced
child explanations do not manufacture the paper-local optical comparison.
-/
theorem
    completed_optical_composition_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (firstOrderOpticalHandoff
      |>.NonvacuousGravitationalFrequencyAndRayDeflectionAt) ∧
      firstOrderOpticalHandoff.reportedSolarDeflectionHundredths = 83 ∧
        (completedFrequencyShiftContext
          |>.DirectSourceStructuralGravitationalFrequencyShiftExplanationAt
            completedFrequencyShift ()
              availableOpticalChildDerivationObtains) ∧
          (firstOrderSolarRayContext
            |>.DirectSourceStructuralGravitationalRayDeflectionExplanationAt
              firstOrderSolarRay ()
                availableOpticalChildDerivationObtains) ∧
            ¬(firstOrderOpticalHandoff
              |>.SourceSensitiveGravitationalFrequencyAndRayDeflectionAt
                completedFrequencyShiftContext firstOrderSolarRayContext
                  () availableOpticalChildDerivationObtains
                    () availableOpticalChildDerivationObtains
                      .absent missingOpticalHandoffDerivationObtains) := by
  have composed :=
    first_order_and_static_metric_optics_keep_source_angles_distinct.1
  have frequencyRoute :
      completedFrequencyShiftContext.FrequencyShiftRouteApplicableAt
        () false true () () () := by
    refine ⟨rfl, ⟨trivial, by decide, trivial, trivial, trivial⟩,
      ?_, ?_, ?_⟩
    · intro _
      exact trivial
    · intro _ _
      exact trivial
    · intro _ _
      exact trivial
  have frequencyExplanation :=
    completedFrequencyShiftContext
      |>.source_derivation_and_applicable_route_realize_source_structural_explanation
        completedFrequencyShift () availableOpticalChildDerivationObtains
          rfl trivial frequencyRoute
  have rayRoute :
      firstOrderSolarRayContext.GravitationalRayDeflectionRouteApplicableAt
        firstOrderSolarRay := by
    refine ⟨⟨rfl, trivial, trivial⟩, ?_, ?_⟩
    · intro _
      exact trivial
    · intro _
      norm_num [firstOrderSolarRay]
  have rayExplanation :=
    firstOrderSolarRayContext
      |>.source_derivation_and_applicable_route_realize_source_structural_gravitational_ray_deflection_explanation
        firstOrderSolarRay () availableOpticalChildDerivationObtains
          trivial rayRoute
  refine ⟨composed, rfl, frequencyExplanation, rayExplanation, ?_⟩
  intro sourceSensitive
  exact
    firstOrderOpticalHandoff
      |>.source_sensitive_optical_handoff_exposes_handoff_derivation
        sourceSensitive.2

def completedPredictionsWithoutOpticalHandoff :
    GravitationalFrequencyRayHandoff Unit Unit Bool Unit Unit Unit Nat :=
  { firstOrderOpticalHandoff with
    paperLocalOpticalDerivationAt := fun _ _ _ => False }

theorem frequency_and_deflection_outputs_do_not_supply_source_handoff :
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
        completedPredictionsWithoutOpticalHandoff.frequencyModel /\
      GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt
          completedPredictionsWithoutOpticalHandoff.rayModel /\
        Not (SelectedGravitationalFrequencyRayHandoffAt
          completedPredictionsWithoutOpticalHandoff) := by
  have firstOrder :=
    first_order_and_static_metric_optics_keep_source_angles_distinct.1
  exact ⟨firstOrder.1, firstOrder.2.2, fun handoff => handoff.2⟩

def frequencyShiftWithoutDeflectionCalculation :
    GravitationalFrequencyRayHandoff Unit Unit Bool Unit Unit Unit Nat :=
  { firstOrderOpticalHandoff with
    rayModel :=
      { firstOrderSolarRay with
        deflectionCalculatedAt := fun _ _ _ _ => False } }

theorem gravitational_frequency_shift_does_not_supply_ray_calculation :
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
        frequencyShiftWithoutDeflectionCalculation.frequencyModel /\
      Not (GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt
        frequencyShiftWithoutDeflectionCalculation.rayModel) := by
  have firstOrder :=
    first_order_and_static_metric_optics_keep_source_angles_distinct.1
  refine ⟨firstOrder.1, ?_⟩
  intro deflection
  exact deflection.2.2.1

def deflectionWithoutFrequencyShift :
    GravitationalFrequencyRayHandoff Unit Unit Bool Unit Unit Unit Nat :=
  { firstOrderOpticalHandoff with
    frequencyModel :=
      { completedFrequencyShift with
        frequencyShiftRelativeToLocalClocks := fun _ _ _ _ => False } }

theorem ray_deflection_does_not_supply_local_clock_frequency_shift :
    GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt
        deflectionWithoutFrequencyShift.rayModel /\
      Not (GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
        deflectionWithoutFrequencyShift.frequencyModel) := by
  have firstOrder :=
    first_order_and_static_metric_optics_keep_source_angles_distinct.1
  refine ⟨firstOrder.2.2, ?_⟩
  intro frequency
  exact frequency.2.2.2.2.2.1

theorem incorrectly_reported_angle_fails_exact_optical_calibration :
    let changed :=
      { firstOrderOpticalHandoff with
        reportedSolarDeflectionHundredths := 170 }
    GravitationalFrequencyShiftModel.NonvacuousGravitationalFrequencyShiftAt
        changed.frequencyModel /\
      GravitationalRayDeflectionModel.NonvacuousGravitationalRayDeflectionAt
          changed.rayModel /\
        Not changed.SelectedGravitationalFrequencyRayAlignmentAt := by
  intro changed
  have firstOrder :=
    first_order_and_static_metric_optics_keep_source_angles_distinct.1
  refine ⟨firstOrder.1, firstOrder.2.2, ?_⟩
  intro alignment
  have mismatch := alignment.2.2.2.1
  norm_num [changed, firstOrderOpticalHandoff, firstOrderSolarRay] at mismatch

theorem first_order_source_cannot_be_reclassified_as_static_metric :
    let changed :=
      { firstOrderOpticalHandoff with
        derivationMode := .staticMetricNullRay }
    Not changed.SelectedGravitationalFrequencyRayHandoffAt := by
  intro changed handoff
  exact GravitationalOpticalDerivationMode.noConfusion handoff.2.1

end Countermodels

end GravitationalFrequencyRayHandoff

end PhysicsLogic.Framework
