import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Regulated Scale Flow

Wegner-Houghton 1973 and Wetterich 1993 independently use the same two
narrow inferences.

First, a scale-dependent family of descriptions and regulators is defined.
A paper-local exact scale-step calculation then establishes one exact
functional flow equation for that family.

Second, a paper selects a sector of the full description and performs a
paper-local exact projection calculation. That calculation establishes an
exact projected flow equation in the selected sector.

An explicit composition theorem classifies the retained full-flow equation
as an infinitesimal renormalization-group generator only through a
paper-local semantic bridge. It does not supply an integrated finite-scale
flow: Wegner-Houghton explicitly withhold that conclusion, whereas Wetterich
earns it through additional endpoint and solution hypotheses.

The proof-free shared model retains all six selected physical indices and
all four proposition-valued relation families used by these routes. This
prevents a model with the same labels but different setup, flow, projection,
or projected-flow semantics from entering the checked inference.

Exact selected semantics and an actual selected scale-dependent setup are
required by model use and world representation. Theory/model/world grounding
therefore excludes the exact full-flow equation, projection setup, and exact
projected equation while still grounding a physically realized regulated
family rather than a bare record. Grounding alone cannot reconstruct either
technical route.

The common route does not identify sharp shell elimination with a modified
Legendre transform or conclude endpoint interpolation, perturbative
coefficients, large-component closure, finite-step integration, or quantitative
approximation control. Separate source-valued audit readouts preserve the
actual sharp-shell generator, epsilon coefficients, regulated Legendre flow,
mode-resolved projection, endpoint conditions, truncation limits, and
zero-momentum regulator qualifications outside that neutral shared inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uScale uRegulator uEquation uSector uProjectedEquation
  uTheory uWorld uDerivation

/--
Proof-free data selecting one regulated functional-flow calculation.

The model retains the six selected indices and all four relation families
used by the exact-flow and exact-projection routes. It stores no proof that
the scale-dependent setup is defined, that either equation is exact, or that
the selected sector admits the stated projection.
-/
structure ExactRegulatedScaleFlowModel
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  descriptionAt : Scale → Description
  regulatorAt : Scale → Regulator
  selectedScale : Scale
  exactEquation : Equation
  selectedSector : Sector
  exactProjectedEquation : ProjectedEquation
  scaleDependentSetup :
    (Scale → Description) → (Scale → Regulator) → Scale → Prop
  exactFlowEquationFor :
    (Scale → Description) →
      (Scale → Regulator) → Scale → Equation → Prop
  projectionSetupFor :
    (Scale → Description) →
      (Scale → Regulator) → Scale → Equation → Sector → Prop
  exactProjectedFlowEquationFor :
    (Scale → Description) →
      (Scale → Regulator) →
        Scale → Equation → Sector → ProjectedEquation → Prop

/--
Proof-free constraint for one exact full-flow route. It retains only the
description family, regulator family, selected scale, and full equation used
by that first-stage inference, not a sector, projected equation, or proof.
-/
structure ExactRegulatedFlowConstraint
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation) where
  descriptionAt : Scale → Description
  regulatorAt : Scale → Regulator
  selectedScale : Scale
  exactEquation : Equation

/--
The first-stage constraint plus one typed paper-local exact-flow derivation.
The proposition-valued source relation keeps sharp-shell elimination distinct
from a modified Legendre-transform flow.
-/
structure ExactRegulatedFlowDerivationConstraint
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Derivation : Type uDerivation) where
  flowConstraint :
    ExactRegulatedFlowConstraint Description Scale Regulator Equation
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected exact full-flow phenomenon. It stores the four physical indices
of the first-stage result but no setup, calculation, or exactness proof.
-/
structure ExactRegulatedFlowPhenomenon
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation) where
  descriptionAt : Scale → Description
  regulatorAt : Scale → Regulator
  selectedScale : Scale
  exactEquation : Equation

/--
Proof-free constraint for the second-stage exact projected-flow route. It
retains all six selected physical indices but no full-flow, projection, or
projected-equation proof.
-/
structure ExactProjectedScaleFlowConstraint
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  descriptionAt : Scale → Description
  regulatorAt : Scale → Regulator
  selectedScale : Scale
  exactEquation : Equation
  selectedSector : Sector
  exactProjectedEquation : ProjectedEquation

/--
The projected-flow constraint plus one typed paper-local derivation. The
source relation remains separate from the neutral projected-flow output.
-/
structure ExactProjectedScaleFlowDerivationConstraint
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation)
    (Derivation : Type uDerivation) where
  projectionConstraint :
    ExactProjectedScaleFlowConstraint
      Description Scale Regulator Equation Sector ProjectedEquation
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected exact projected-flow phenomenon. It retains all six physical
indices without storing either implication-valued calculation contract.
-/
structure ExactProjectedScaleFlowPhenomenon
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  descriptionAt : Scale → Description
  regulatorAt : Scale → Regulator
  selectedScale : Scale
  exactEquation : Equation
  selectedSector : Sector
  exactProjectedEquation : ProjectedEquation

structure ExactRegulatedScaleFlowTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  theory : Theory
  model :
    ExactRegulatedScaleFlowModel
      Description Scale Regulator Equation Sector ProjectedEquation

structure ExactRegulatedScaleFlowWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  world : World
  model :
    ExactRegulatedScaleFlowModel
      Description Scale Regulator Equation Sector ProjectedEquation

inductive ExactRegulatedScaleFlowClaim where
  | selectedExactRegulatedScaleFlowSemantics
  | selectedScaleDependentSetup
  | scaleDependentSetup
  | exactFlowCalculation
  | exactFlowRouteApplicable
  | exactFlowEquation
  | nonvacuousExactFlow
  | establishedExactFlow
  | projectionSetup
  | exactProjectionCalculation
  | exactProjectionRouteApplicable
  | exactProjectedFlowEquation
  | nonvacuousExactProjectedScaleFlow
  | establishedExactProjectedFlow
deriving DecidableEq, Repr

/--
Paper-local interpretation of a regulated-flow model in a containing theory
and represented physical system.
-/
structure ExactRegulatedScaleFlowInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  theoryUsesFlowModel :
    Theory →
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation →
      Prop
  flowModelRepresentsWorld :
    ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation →
      World → Prop
  theoryClaim :
    Theory →
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation →
      ExactRegulatedScaleFlowClaim → Prop
  physicalClaim :
    World →
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation →
      ExactRegulatedScaleFlowClaim → Prop

/--
Neutral semantics shared by a sharp-cutoff Hamiltonian flow and a smoothly
regulated effective-action flow.

Every relation is proposition-valued. In particular, the exact equation and
its projected equation are conclusions of paper-local calculations, not proof
fields stored in the model.
-/
structure ExactRegulatedScaleFlowContext
    (Description : Type uDescription)
    (Scale : Type uScale)
    (Regulator : Type uRegulator)
    (Equation : Type uEquation)
    (Sector : Type uSector)
    (ProjectedEquation : Type uProjectedEquation) where
  selectedDescriptionAt : Scale → Description
  selectedRegulatorAt : Scale → Regulator
  selectedScale : Scale
  selectedExactEquation : Equation
  selectedSector : Sector
  selectedExactProjectedEquation : ProjectedEquation
  scaleDependentSetup :
    (Scale → Description) → (Scale → Regulator) → Scale → Prop
  exactFlowEquationFor :
    (Scale → Description) →
      (Scale → Regulator) → Scale → Equation → Prop
  projectionSetupFor :
    (Scale → Description) →
      (Scale → Regulator) → Scale → Equation → Sector → Prop
  exactProjectedFlowEquationFor :
    (Scale → Description) →
      (Scale → Regulator) →
        Scale → Equation → Sector → ProjectedEquation → Prop

namespace ExactRegulatedScaleFlowModel

variable
  {Description : Type uDescription}
  {Scale : Type uScale}
  {Regulator : Type uRegulator}
  {Equation : Type uEquation}
  {Sector : Type uSector}
  {ProjectedEquation : Type uProjectedEquation}

def ScaleDependentSetup
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.scaleDependentSetup model.descriptionAt model.regulatorAt
    model.selectedScale

def ExactFlowCalculation
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ScaleDependentSetup →
    model.exactFlowEquationFor
      model.descriptionAt model.regulatorAt model.selectedScale
        model.exactEquation

def ExactFlowTechnicalRouteApplicable
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ScaleDependentSetup ∧
    model.ExactFlowCalculation

/--
Direct first-stage exact-flow content after the implication-valued
calculation has been consumed.
-/
def NonvacuousExactRegulatedScaleFlowAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ScaleDependentSetup ∧
    model.exactFlowEquationFor
      model.descriptionAt model.regulatorAt model.selectedScale
        model.exactEquation

def ProjectionSetup
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.projectionSetupFor
    model.descriptionAt model.regulatorAt model.selectedScale
      model.exactEquation model.selectedSector

/--
The direct stopping point of the shared two-stage route. The scale-dependent
setup, exact full-flow equation, selected-sector projection setup, and exact
projected equation all hold at one model rather than only behind
implication-valued calculation contracts.
-/
def NonvacuousExactProjectedScaleFlowAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ScaleDependentSetup ∧
    model.exactFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation ∧
      model.ProjectionSetup ∧
        model.exactProjectedFlowEquationFor
          model.descriptionAt model.regulatorAt model.selectedScale
            model.exactEquation model.selectedSector
              model.exactProjectedEquation

/-- The proof-free full-flow constraint selected by one model. -/
def selectedExactRegulatedFlowConstraint
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactRegulatedFlowConstraint Description Scale Regulator Equation where
  descriptionAt := model.descriptionAt
  regulatorAt := model.regulatorAt
  selectedScale := model.selectedScale
  exactEquation := model.exactEquation

/-- The selected full-flow constraint with one paper-local derivation. -/
def selectedExactRegulatedFlowDerivationConstraint
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ExactRegulatedFlowDerivationConstraint
      Description Scale Regulator Equation Derivation where
  flowConstraint := model.selectedExactRegulatedFlowConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free first-stage exact-flow phenomenon selected by one model. -/
def selectedExactRegulatedFlowPhenomenon
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactRegulatedFlowPhenomenon Description Scale Regulator Equation where
  descriptionAt := model.descriptionAt
  regulatorAt := model.regulatorAt
  selectedScale := model.selectedScale
  exactEquation := model.exactEquation

/-- The proof-free projected-flow constraint selected by one model. -/
def selectedExactProjectedScaleFlowConstraint
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactProjectedScaleFlowConstraint
      Description Scale Regulator Equation Sector ProjectedEquation where
  descriptionAt := model.descriptionAt
  regulatorAt := model.regulatorAt
  selectedScale := model.selectedScale
  exactEquation := model.exactEquation
  selectedSector := model.selectedSector
  exactProjectedEquation := model.exactProjectedEquation

/-- The selected projected-flow constraint with one paper-local derivation. -/
def selectedExactProjectedScaleFlowDerivationConstraint
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ExactProjectedScaleFlowDerivationConstraint
      Description Scale Regulator Equation Sector ProjectedEquation
        Derivation where
  projectionConstraint := model.selectedExactProjectedScaleFlowConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free projected-flow phenomenon selected by one model. -/
def selectedExactProjectedScaleFlowPhenomenon
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactProjectedScaleFlowPhenomenon
      Description Scale Regulator Equation Sector ProjectedEquation where
  descriptionAt := model.descriptionAt
  regulatorAt := model.regulatorAt
  selectedScale := model.selectedScale
  exactEquation := model.exactEquation
  selectedSector := model.selectedSector
  exactProjectedEquation := model.exactProjectedEquation

/--
Compose one realized exact-flow equation with explicit paper-local
renormalization-group generator semantics. The technical relation does not
define what counts as an infinitesimal generator and supplies no integrated
finite-scale solution.
-/
theorem exact_flow_output_with_scale_generator_semantics_realizes_exact_infinitesimal_generator
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    (scaleFlow :
      PhysicsLogic.Paradigm.RenormalizationGroup.ScaleFlowIntegrationContext
        (Scale → Description) Equation)
    (exactFlow :
      model.exactFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation)
    (generatorBridge :
      model.exactFlowEquationFor
          model.descriptionAt model.regulatorAt model.selectedScale
            model.exactEquation →
        scaleFlow.ExactInfinitesimalGeneratorAt
          model.exactEquation model.descriptionAt) :
    scaleFlow.ExactInfinitesimalGeneratorAt
      model.exactEquation model.descriptionAt :=
  generatorBridge exactFlow

end ExactRegulatedScaleFlowModel

namespace ExactRegulatedScaleFlowContext

variable
  {Description : Type uDescription}
  {Scale : Type uScale}
  {Regulator : Type uRegulator}
  {Equation : Type uEquation}
  {Sector : Type uSector}
  {ProjectedEquation : Type uProjectedEquation}
  (context :
    ExactRegulatedScaleFlowContext
      Description Scale Regulator Equation Sector ProjectedEquation)

def modelAt
    (descriptionAt : Scale → Description)
    (regulatorAt : Scale → Regulator)
    (scale : Scale)
    (equation : Equation)
    (sector : Sector)
    (projectedEquation : ProjectedEquation) :
    ExactRegulatedScaleFlowModel
      Description Scale Regulator Equation Sector ProjectedEquation :=
  {
    descriptionAt := descriptionAt
    regulatorAt := regulatorAt
    selectedScale := scale
    exactEquation := equation
    selectedSector := sector
    exactProjectedEquation := projectedEquation
    scaleDependentSetup := context.scaleDependentSetup
    exactFlowEquationFor := context.exactFlowEquationFor
    projectionSetupFor := context.projectionSetupFor
    exactProjectedFlowEquationFor :=
      context.exactProjectedFlowEquationFor
  }

/-- The unique six-index model selected by this context. -/
def selectedModel :
    ExactRegulatedScaleFlowModel
      Description Scale Regulator Equation Sector ProjectedEquation :=
  context.modelAt context.selectedDescriptionAt context.selectedRegulatorAt
    context.selectedScale context.selectedExactEquation context.selectedSector
      context.selectedExactProjectedEquation

/--
The selected model is exactly the six-index model induced by this context,
including all four proposition-valued relation families.
-/
def SelectedExactRegulatedScaleFlowSemanticsAt
    (model :
    ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model = context.selectedModel

def ScaleDependentSetupAt
    (_context :
      ExactRegulatedScaleFlowContext
        Description Scale Regulator Equation Sector ProjectedEquation)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ScaleDependentSetup

/--
Exact selected semantics together with the realized scale-dependent regulated
family. This setup contains no exact flow equation, sector projection, or
projected-flow output.
-/
def SelectedScaleDependentSetupAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
    context.ScaleDependentSetupAt model

def ExactFlowCalculationAt
    (_context :
      ExactRegulatedScaleFlowContext
        Description Scale Regulator Equation Sector ProjectedEquation)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ExactFlowCalculation

def ExactFlowRouteApplicableAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
    model.ExactFlowTechnicalRouteApplicable

def EstablishedExactRegulatedScaleFlowAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
    context.ScaleDependentSetupAt model ∧
      model.exactFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation

def ProjectionSetupAt
    (_context :
      ExactRegulatedScaleFlowContext
        Description Scale Regulator Equation Sector ProjectedEquation)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  model.ProjectionSetup

def ExactProjectionCalculationAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.EstablishedExactRegulatedScaleFlowAt model →
    context.ProjectionSetupAt model →
      model.exactProjectedFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation model.selectedSector
            model.exactProjectedEquation

def ExactProjectionRouteApplicableAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.EstablishedExactRegulatedScaleFlowAt model ∧
    context.ProjectionSetupAt model ∧
      context.ExactProjectionCalculationAt model

def EstablishedExactProjectedScaleFlowAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
    model.NonvacuousExactProjectedScaleFlowAt

/-!
The explanation layer follows the technical two-stage boundary. The exact
full-flow context explains only the selected regulated-family equation; the
projected context explains the selected sector equation only after the full
flow, projection setup, and projected calculation are all available. Source-
sensitive variants retain one independently realized typed paper derivation
without replacing either raw route by an established endpoint.
-/
def toStructuralExactRegulatedFlowExplanationContext
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    StructuralExplanationContext
      (ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactRegulatedFlowConstraint Description Scale Regulator Equation)
      (ExactRegulatedFlowPhenomenon Description Scale Regulator Equation)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedExactRegulatedFlowConstraint ∧
        scope = () ∧
          context.ExactFlowRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedExactRegulatedFlowPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousExactRegulatedScaleFlowAt

/-- Ordinary structural explanation of the selected exact full flow. -/
def DirectStructuralExactRegulatedFlowExplanationAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  (context.toStructuralExactRegulatedFlowExplanationContext model)
    |>.StructurallyExplains model
      model.selectedExactRegulatedFlowPhenomenon ()

def toSourceStructuralExactRegulatedFlowExplanationContext
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactRegulatedFlowDerivationConstraint
        Description Scale Regulator Equation Derivation)
      (ExactRegulatedFlowPhenomenon Description Scale Regulator Equation)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedExactRegulatedFlowDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            ((context.toStructuralExactRegulatedFlowExplanationContext model)
              |>.satisfies candidate
                model.selectedExactRegulatedFlowConstraint scope)
  phenomenonObtains :=
    (context.toStructuralExactRegulatedFlowExplanationContext model)
      |>.phenomenonObtains

/-- Source-sensitive structural explanation of the selected exact full flow. -/
def DirectSourceStructuralExactRegulatedFlowExplanationAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    Prop :=
  (context.toSourceStructuralExactRegulatedFlowExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedExactRegulatedFlowPhenomenon ()

def toStructuralExactProjectedScaleFlowExplanationContext
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    StructuralExplanationContext
      (ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactProjectedScaleFlowConstraint
        Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactProjectedScaleFlowPhenomenon
        Description Scale Regulator Equation Sector ProjectedEquation)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedExactProjectedScaleFlowConstraint ∧
        scope = () ∧
          context.ExactProjectionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedExactProjectedScaleFlowPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousExactProjectedScaleFlowAt

/-- Ordinary structural explanation of the selected exact projected flow. -/
def DirectStructuralExactProjectedScaleFlowExplanationAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    Prop :=
  (context.toStructuralExactProjectedScaleFlowExplanationContext model)
    |>.StructurallyExplains model
      model.selectedExactProjectedScaleFlowPhenomenon ()

def toSourceStructuralExactProjectedScaleFlowExplanationContext
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactProjectedScaleFlowDerivationConstraint
        Description Scale Regulator Equation Sector ProjectedEquation
          Derivation)
      (ExactProjectedScaleFlowPhenomenon
        Description Scale Regulator Equation Sector ProjectedEquation)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedExactProjectedScaleFlowDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            ((context.toStructuralExactProjectedScaleFlowExplanationContext
                model)
              |>.satisfies candidate
                model.selectedExactProjectedScaleFlowConstraint scope)
  phenomenonObtains :=
    (context.toStructuralExactProjectedScaleFlowExplanationContext model)
      |>.phenomenonObtains

/--
Source-sensitive structural explanation of the selected exact projected flow.
-/
def DirectSourceStructuralExactProjectedScaleFlowExplanationAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    Prop :=
  (context.toSourceStructuralExactProjectedScaleFlowExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedExactProjectedScaleFlowPhenomenon ()

theorem established_exact_flow_iff_selected_setup_and_equation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation} :
    context.EstablishedExactRegulatedScaleFlowAt model ↔
      context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
        context.ScaleDependentSetupAt model ∧
          model.exactFlowEquationFor
            model.descriptionAt model.regulatorAt model.selectedScale
              model.exactEquation :=
  Iff.rfl

theorem established_exact_regulated_flow_with_scale_generator_semantics_realizes_exact_infinitesimal_generator
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (scaleFlow :
      PhysicsLogic.Paradigm.RenormalizationGroup.ScaleFlowIntegrationContext
        (Scale → Description) Equation)
    (established : context.EstablishedExactRegulatedScaleFlowAt model)
    (generatorBridge :
      model.exactFlowEquationFor
          model.descriptionAt model.regulatorAt model.selectedScale
            model.exactEquation →
        scaleFlow.ExactInfinitesimalGeneratorAt
          model.exactEquation model.descriptionAt) :
    scaleFlow.ExactInfinitesimalGeneratorAt
      model.exactEquation model.descriptionAt :=
  model
    |>.exact_flow_output_with_scale_generator_semantics_realizes_exact_infinitesimal_generator
      scaleFlow established.2.2 generatorBridge

theorem established_exact_projection_iff_selected_and_nonvacuous
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation} :
    context.EstablishedExactProjectedScaleFlowAt model ↔
      context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
        model.NonvacuousExactProjectedScaleFlowAt :=
  Iff.rfl

def ExactFlowClaimHoldsAt
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactRegulatedScaleFlowClaim → Prop
  | .selectedExactRegulatedScaleFlowSemantics =>
      context.SelectedExactRegulatedScaleFlowSemanticsAt model
  | .selectedScaleDependentSetup =>
      context.SelectedScaleDependentSetupAt model
  | .scaleDependentSetup =>
      context.ScaleDependentSetupAt model
  | .exactFlowCalculation =>
      context.ExactFlowCalculationAt model
  | .exactFlowRouteApplicable =>
      context.ExactFlowRouteApplicableAt model
  | .exactFlowEquation =>
      model.exactFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation
  | .nonvacuousExactFlow =>
      model.NonvacuousExactRegulatedScaleFlowAt
  | .establishedExactFlow =>
      context.EstablishedExactRegulatedScaleFlowAt model
  | .projectionSetup =>
      context.ProjectionSetupAt model
  | .exactProjectionCalculation =>
      context.ExactProjectionCalculationAt model
  | .exactProjectionRouteApplicable =>
      context.ExactProjectionRouteApplicableAt model
  | .exactProjectedFlowEquation =>
      model.exactProjectedFlowEquationFor
        model.descriptionAt model.regulatorAt model.selectedScale
          model.exactEquation model.selectedSector
            model.exactProjectedEquation
  | .nonvacuousExactProjectedScaleFlow =>
      model.NonvacuousExactProjectedScaleFlowAt
  | .establishedExactProjectedFlow =>
      context.EstablishedExactProjectedScaleFlowAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation) :
    TheoryModelContext
      (ExactRegulatedScaleFlowWorld
        World Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactRegulatedScaleFlowTheory
        Theory Description Scale Regulator Equation Sector ProjectedEquation)
      (ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
      ExactRegulatedScaleFlowClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedScaleDependentSetupAt model ∧
        interpretation.theoryUsesFlowModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedScaleDependentSetupAt model ∧
        interpretation.flowModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedExactRegulatedScaleFlowSemanticsAt model ∧
      context.ExactFlowClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesFlowModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.flowModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def flowTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactRegulatedScaleFlowTheory
      Theory Description Scale Regulator Equation Sector ProjectedEquation :=
  ⟨theory, model⟩

def flowWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) :
    ExactRegulatedScaleFlowWorld
      World Description Scale Regulator Equation Sector ProjectedEquation :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    (theory : Theory)
    (world : World)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (flowTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (flowWorldAt world model) ()

def TheoryModelGroundedExactProjectedScaleFlowAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    (theory : Theory)
    (world : World)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation) : Prop :=
  context.EstablishedExactProjectedScaleFlowAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_exact_flow_route_applicable
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (selected :
      context.SelectedExactRegulatedScaleFlowSemanticsAt model)
    (setup : context.ScaleDependentSetupAt model)
    (calculation : context.ExactFlowCalculationAt model) :
    context.ExactFlowRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_exact_regulated_scale_flow
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (route : context.ExactFlowRouteApplicableAt model) :
    context.EstablishedExactRegulatedScaleFlowAt model :=
  ⟨route.1, route.2.1, route.2.2 route.2.1⟩

theorem exact_flow_projection_inputs_make_route_applicable
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (flow : context.EstablishedExactRegulatedScaleFlowAt model)
    (setup : context.ProjectionSetupAt model)
    (calculation : context.ExactProjectionCalculationAt model) :
    context.ExactProjectionRouteApplicableAt model :=
  ⟨flow, setup, calculation⟩

theorem applicable_projection_establishes_exact_projected_scale_flow
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (route : context.ExactProjectionRouteApplicableAt model) :
    context.EstablishedExactProjectedScaleFlowAt model :=
  ⟨route.1.1,
    route.1.2.1,
    route.1.2.2,
    route.2.1,
    route.2.2 route.1 route.2.1⟩

/-- An established exact full flow reconstructs its raw selected route. -/
theorem established_exact_flow_exposes_complete_route
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactRegulatedScaleFlowAt model) :
    context.ExactFlowRouteApplicableAt model :=
  ⟨established.1, established.2.1, fun _setup => established.2.2⟩

/-- Established full flow exposes its direct nonvacuous first-stage output. -/
theorem
    established_exact_flow_exhibits_nonvacuous_exact_regulated_scale_flow
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactRegulatedScaleFlowAt model) :
    model.NonvacuousExactRegulatedScaleFlowAt :=
  ⟨established.2.1, established.2.2⟩

/--
The raw exact full-flow route structurally explains its selected equation
without consuming an established full-flow or projected-flow endpoint.
-/
theorem
    applicable_exact_flow_route_realizes_structural_exact_regulated_flow_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (route : context.ExactFlowRouteApplicableAt model) :
    context.DirectStructuralExactRegulatedFlowExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExactRegulatedFlowExplanationContext model)
    model model.selectedExactRegulatedFlowConstraint
      model.selectedExactRegulatedFlowPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, candidateRoute⟩
    have nonvacuous :
        candidate.NonvacuousExactRegulatedScaleFlowAt :=
      ⟨candidateRoute.2.1,
        candidateRoute.2.2 candidateRoute.2.1⟩
    exact ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized typed paper derivation and the raw full-flow route yield a
source-sensitive explanation without consuming an established endpoint.
-/
theorem
    source_derivation_and_applicable_exact_flow_route_realize_source_structural_exact_regulated_flow_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ExactFlowRouteApplicableAt model) :
    context.DirectSourceStructuralExactRegulatedFlowExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExactRegulatedFlowExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedExactRegulatedFlowDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedExactRegulatedFlowPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope,
          candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.2.1,
        candidateRoute.2.2 candidateRoute.2.1⟩

/-- Source-sensitive full-flow explanation exposes its paper derivation. -/
theorem
    source_structural_exact_regulated_flow_explanation_exposes_derivation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactRegulatedFlowExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting full-flow source provenance retains the ordinary explanation. -/
theorem
    source_structural_exact_regulated_flow_explanation_entails_ordinary_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactRegulatedFlowExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralExactRegulatedFlowExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_exact_flow_route_realizes_structural_exact_regulated_flow_explanation
        ordinarySatisfies.2.2.2

/-- Structural full-flow explanation entails direct nonvacuous flow output. -/
theorem
    structural_exact_regulated_flow_explanation_entails_nonvacuous_exact_flow
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (explanation :
      context.DirectStructuralExactRegulatedFlowExplanationAt model) :
    model.NonvacuousExactRegulatedScaleFlowAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExactRegulatedFlowExplanationContext model)
      model model.selectedExactRegulatedFlowPhenomenon () explanation
  exact obtains.2.2.2

/--
The raw complete two-stage route structurally explains the selected projected
equation without consuming an established projected-flow endpoint.
-/
theorem
    applicable_projection_route_realizes_structural_exact_projected_scale_flow_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (route : context.ExactProjectionRouteApplicableAt model) :
    context.DirectStructuralExactProjectedScaleFlowExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExactProjectedScaleFlowExplanationContext model)
    model model.selectedExactProjectedScaleFlowConstraint
      model.selectedExactProjectedScaleFlowPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, candidateRoute⟩
    have nonvacuous :
        candidate.NonvacuousExactProjectedScaleFlowAt :=
      ⟨candidateRoute.1.2.1, candidateRoute.1.2.2,
        candidateRoute.2.1,
        candidateRoute.2.2 candidateRoute.1 candidateRoute.2.1⟩
    exact ⟨rfl, rfl, rfl, nonvacuous⟩

/--
A realized typed paper derivation and raw two-stage route yield a
source-sensitive projected-flow explanation without endpoint laundering.
-/
theorem
    source_derivation_and_applicable_projection_route_realize_source_structural_exact_projected_scale_flow_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ExactProjectionRouteApplicableAt model) :
    context.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExactProjectedScaleFlowExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedExactProjectedScaleFlowDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedExactProjectedScaleFlowPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope,
          candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.1.2.1, candidateRoute.1.2.2,
        candidateRoute.2.1,
        candidateRoute.2.2 candidateRoute.1 candidateRoute.2.1⟩

/-- Source-sensitive projected-flow explanation exposes its derivation. -/
theorem
    source_structural_exact_projected_scale_flow_explanation_exposes_derivation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting projected-flow provenance retains the ordinary explanation. -/
theorem
    source_structural_exact_projected_scale_flow_explanation_entails_ordinary_explanation
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralExactProjectedScaleFlowExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_projection_route_realizes_structural_exact_projected_scale_flow_explanation
        ordinarySatisfies.2.2.2

/-- Structural projected-flow explanation entails the direct two-stage output. -/
theorem
    structural_exact_projected_scale_flow_explanation_entails_nonvacuous_projection
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (explanation :
      context.DirectStructuralExactProjectedScaleFlowExplanationAt model) :
    model.NonvacuousExactProjectedScaleFlowAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExactProjectedScaleFlowExplanationContext model)
      model model.selectedExactProjectedScaleFlowPhenomenon () explanation
  exact obtains.2.2.2

/--
An established projected flow exposes the actual full-flow and projected-flow
outputs directly. Neither implication-valued calculation can satisfy this
endpoint merely because its setup premise is absent.
-/
theorem established_projection_exhibits_nonvacuous_exact_projected_scale_flow
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactProjectedScaleFlowAt model) :
    model.NonvacuousExactProjectedScaleFlowAt :=
  established.2

theorem established_projection_exposes_selected_semantics
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactProjectedScaleFlowAt model) :
    context.SelectedExactRegulatedScaleFlowSemanticsAt model :=
  established.1

theorem established_projection_exposes_selected_scale_dependent_setup
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactProjectedScaleFlowAt model) :
    context.SelectedScaleDependentSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_projection_realizes_every_shared_claim
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactProjectedScaleFlowAt model) :
    ∀ claim, context.ExactFlowClaimHoldsAt model claim := by
  intro claim
  rcases established with
    ⟨selected, flowSetup, flowEquation, projectionSetup,
      projectedEquation⟩
  have flowCalculation : context.ExactFlowCalculationAt model :=
    fun _setup => flowEquation
  have establishedFlow :
      context.EstablishedExactRegulatedScaleFlowAt model :=
    ⟨selected, flowSetup, flowEquation⟩
  have projectionCalculation :
      context.ExactProjectionCalculationAt model :=
    fun _flow _setup => projectedEquation
  have projectionRoute :
      context.ExactProjectionRouteApplicableAt model :=
    ⟨establishedFlow, projectionSetup, projectionCalculation⟩
  cases claim with
  | selectedExactRegulatedScaleFlowSemantics => exact selected
  | selectedScaleDependentSetup => exact ⟨selected, flowSetup⟩
  | scaleDependentSetup => exact flowSetup
  | exactFlowCalculation => exact flowCalculation
  | exactFlowRouteApplicable =>
      exact ⟨selected, flowSetup, flowCalculation⟩
  | exactFlowEquation => exact flowEquation
  | nonvacuousExactFlow => exact ⟨flowSetup, flowEquation⟩
  | establishedExactFlow => exact establishedFlow
  | projectionSetup => exact projectionSetup
  | exactProjectionCalculation => exact projectionCalculation
  | exactProjectionRouteApplicable => exact projectionRoute
  | exactProjectedFlowEquation => exact projectedEquation
  | nonvacuousExactProjectedScaleFlow =>
      exact ⟨flowSetup, flowEquation, projectionSetup, projectedEquation⟩
  | establishedExactProjectedFlow =>
      exact
        ⟨selected, flowSetup, flowEquation, projectionSetup,
          projectedEquation⟩

/--
Ground one exactly selected regulated-flow model with its realized
scale-dependent setup through explicit theory and world bridges. Conditional
transfer assumes no exact full-flow equation, projection setup, or projected
equation.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (selectedSetup : context.SelectedScaleDependentSetupAt model)
    (theoryUse : interpretation.theoryUsesFlowModel theory model)
    (worldRepresentation :
      interpretation.flowModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ExactFlowClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ExactFlowClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (flowTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (flowWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_scale_dependent_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedScaleDependentSetupAt model :=
  grounding.1.1.2.1

theorem established_projection_exposes_complete_route
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (established :
      context.EstablishedExactProjectedScaleFlowAt model) :
    context.ExactProjectionRouteApplicableAt model := by
  rcases established with
    ⟨selected, flowSetup, flowEquation, projectionSetup,
      projectedEquation⟩
  exact
    ⟨⟨selected, flowSetup, flowEquation⟩,
      projectionSetup,
      fun _flow _setup => projectedEquation⟩

theorem established_projection_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    (theory : Theory)
    (world : World)
    (model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation)
    (established :
      context.EstablishedExactProjectedScaleFlowAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedExactProjectedScaleFlowAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_projection_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation}
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (grounded :
      context.TheoryModelGroundedExactProjectedScaleFlowAt
        interpretation theory world model) :
    context.ExactProjectionRouteApplicableAt model :=
  context.established_projection_exposes_complete_route grounded.1

theorem grounded_projection_exposes_selected_scale_dependent_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation}
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (grounded :
      context.TheoryModelGroundedExactProjectedScaleFlowAt
        interpretation theory world model) :
    context.SelectedScaleDependentSetupAt model :=
  context.theory_model_grounding_exposes_selected_scale_dependent_setup
    interpretation grounded.2

theorem grounded_projection_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation}
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (grounded :
      context.TheoryModelGroundedExactProjectedScaleFlowAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_projection_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ExactRegulatedScaleFlowInterpretation
        Theory World Description Scale Regulator Equation
          Sector ProjectedEquation)
    {theory : Theory}
    {world : World}
    {model :
      ExactRegulatedScaleFlowModel
        Description Scale Regulator Equation Sector ProjectedEquation}
    (grounded :
      context.TheoryModelGroundedExactProjectedScaleFlowAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (flowTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (flowWorldAt world model) claim () := by
  intro claim
  have modelClaims :=
    context.established_projection_realizes_every_shared_claim
      grounded.1
  have selected :=
    context.established_projection_exposes_selected_semantics grounded.1
  exact
    ⟨grounded.2.1.2 claim ⟨selected, modelClaims claim⟩,
      grounded.2.2.2 claim ⟨selected, modelClaims claim⟩⟩

namespace Countermodels

inductive PhysicalFlowDescription where
  | ultraviolet
  | infrared
  | control
deriving DecidableEq

inductive PhysicalFlowScale where
  | initial
  | selected
  | control
deriving DecidableEq

inductive PhysicalFlowRegulator where
  | highCutoff
  | lowCutoff
  | control
deriving DecidableEq

inductive PhysicalFlowEquation where
  | exact
  | control
deriving DecidableEq

inductive PhysicalFlowSector where
  | target
  | control
deriving DecidableEq

inductive PhysicalProjectedEquation where
  | projected
  | control
deriving DecidableEq

def physicalDescriptionFamily :
    PhysicalFlowScale → PhysicalFlowDescription
  | .initial => .ultraviolet
  | .selected => .infrared
  | .control => .control

def physicalRegulatorFamily :
    PhysicalFlowScale → PhysicalFlowRegulator
  | .initial => .highCutoff
  | .selected => .lowCutoff
  | .control => .control

def physicalFlowFamilyAt
    (description : PhysicalFlowScale → PhysicalFlowDescription)
    (regulator : PhysicalFlowScale → PhysicalFlowRegulator) :
    PhysicalFlowScale → Prop
  | .selected =>
      description .initial = .ultraviolet ∧
        description .selected = .infrared ∧
          regulator .initial = .highCutoff ∧
            regulator .selected = .lowCutoff
  | .control =>
      description .control = .control ∧ regulator .control = .control
  | .initial => False

def emptySetupContext :
    ExactRegulatedScaleFlowContext
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation
    where
  selectedDescriptionAt := physicalDescriptionFamily
  selectedRegulatorAt := physicalRegulatorFamily
  selectedScale := .selected
  selectedExactEquation := .exact
  selectedSector := .target
  selectedExactProjectedEquation := .projected
  scaleDependentSetup description regulator scale :=
    scale = .control ∧ physicalFlowFamilyAt description regulator scale
  exactFlowEquationFor description regulator scale equation :=
    match equation, scale with
    | .exact, .selected => physicalFlowFamilyAt description regulator scale
    | .control, .control => physicalFlowFamilyAt description regulator scale
    | _, _ => False
  projectionSetupFor description regulator scale equation sector :=
    match equation, sector, scale with
    | .control, .control, .control =>
        physicalFlowFamilyAt description regulator scale
    | _, _, _ => False
  exactProjectedFlowEquationFor description regulator scale equation sector
      projectedEquation :=
    match equation, sector, projectedEquation, scale with
    | .exact, .target, .projected, .selected =>
        physicalFlowFamilyAt description regulator scale
    | .control, .control, .control, .control =>
        physicalFlowFamilyAt description regulator scale
    | _, _, _, _ => False

def emptySetupModel :
    ExactRegulatedScaleFlowModel
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation :=
  emptySetupContext.selectedModel

theorem implication_valued_flow_calculation_does_not_make_route_applicable :
    emptySetupContext.ExactFlowCalculationAt emptySetupModel ∧
      ¬emptySetupContext.ExactFlowRouteApplicableAt emptySetupModel := by
  constructor
  · intro impossible
    simp [ExactRegulatedScaleFlowModel.ScaleDependentSetup,
      emptySetupModel, emptySetupContext, selectedModel, modelAt]
      at impossible
  · intro route
    simpa [ExactRegulatedScaleFlowModel.ScaleDependentSetup,
      emptySetupModel, emptySetupContext, selectedModel, modelAt]
      using route.2.1

theorem
    implication_valued_flow_calculation_without_setup_is_not_directly_nonvacuous :
    emptySetupContext.ExactFlowCalculationAt emptySetupModel ∧
      ¬emptySetupModel.NonvacuousExactProjectedScaleFlowAt := by
  constructor
  · exact implication_valued_flow_calculation_does_not_make_route_applicable.1
  · intro direct
    simpa [
      ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
      ExactRegulatedScaleFlowModel.ScaleDependentSetup,
      emptySetupModel, emptySetupContext, selectedModel, modelAt]
      using direct.1

def flowWithoutProjectionContext :
    ExactRegulatedScaleFlowContext
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation :=
  { emptySetupContext with
    scaleDependentSetup := physicalFlowFamilyAt }

def flowWithoutProjectionModel :
    ExactRegulatedScaleFlowModel
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation :=
  flowWithoutProjectionContext.selectedModel

theorem exact_flow_does_not_supply_a_projection_setup :
    flowWithoutProjectionContext.EstablishedExactRegulatedScaleFlowAt
        flowWithoutProjectionModel ∧
      ¬flowWithoutProjectionContext.ExactProjectionRouteApplicableAt
        flowWithoutProjectionModel := by
  constructor
  · simp [
      EstablishedExactRegulatedScaleFlowAt,
      ScaleDependentSetupAt,
      ExactRegulatedScaleFlowModel.ScaleDependentSetup,
      SelectedExactRegulatedScaleFlowSemanticsAt,
      flowWithoutProjectionModel, flowWithoutProjectionContext,
      emptySetupContext, physicalFlowFamilyAt,
      physicalDescriptionFamily, physicalRegulatorFamily,
      selectedModel, modelAt]
  · intro route
    simpa [ProjectionSetupAt, ExactRegulatedScaleFlowModel.ProjectionSetup,
      flowWithoutProjectionModel, flowWithoutProjectionContext,
      emptySetupContext, selectedModel, modelAt]
      using route.2.1

theorem
    implication_valued_projection_calculation_without_setup_is_not_directly_nonvacuous :
    flowWithoutProjectionContext.ExactProjectionCalculationAt
        flowWithoutProjectionModel ∧
      ¬flowWithoutProjectionModel.NonvacuousExactProjectedScaleFlowAt := by
  constructor
  · intro _flow setup
    simp [
      ProjectionSetupAt, ExactRegulatedScaleFlowModel.ProjectionSetup,
      flowWithoutProjectionModel, flowWithoutProjectionContext,
      emptySetupContext, selectedModel, modelAt] at setup
  · intro direct
    simpa [
      ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
      ExactRegulatedScaleFlowModel.ProjectionSetup,
      flowWithoutProjectionModel, flowWithoutProjectionContext,
      emptySetupContext, selectedModel, modelAt]
      using direct.2.2.1

def completedPhysicalFlowContext :
    ExactRegulatedScaleFlowContext
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation :=
  { flowWithoutProjectionContext with
    projectionSetupFor := fun description regulator scale equation sector =>
      match equation, sector, scale with
      | .exact, .target, .selected =>
          physicalFlowFamilyAt description regulator scale
      | .control, .control, .control =>
          physicalFlowFamilyAt description regulator scale
      | _, _, _ => False }

def completedPhysicalFlowModel :
    ExactRegulatedScaleFlowModel
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation :=
  completedPhysicalFlowContext.selectedModel

theorem regulated_flow_roles_distinguish_scales_families_equations_sectors_and_control_routes :
    emptySetupModel.descriptionAt .initial = .ultraviolet ∧
      emptySetupModel.descriptionAt .selected = .infrared ∧
        emptySetupModel.regulatorAt .initial = .highCutoff ∧
          emptySetupModel.regulatorAt .selected = .lowCutoff ∧
            ¬emptySetupModel.ScaleDependentSetup ∧
              emptySetupContext.scaleDependentSetup
                  physicalDescriptionFamily physicalRegulatorFamily .control ∧
                flowWithoutProjectionContext.EstablishedExactRegulatedScaleFlowAt
                    flowWithoutProjectionModel ∧
                  ¬flowWithoutProjectionModel.ProjectionSetup ∧
                    completedPhysicalFlowContext.EstablishedExactProjectedScaleFlowAt
                      completedPhysicalFlowModel := by
  simp [emptySetupModel, emptySetupContext, flowWithoutProjectionModel,
    flowWithoutProjectionContext, completedPhysicalFlowModel,
    completedPhysicalFlowContext,
    ExactRegulatedScaleFlowModel.ScaleDependentSetup,
    ExactRegulatedScaleFlowModel.ProjectionSetup,
    ScaleDependentSetupAt,
    EstablishedExactRegulatedScaleFlowAt,
    EstablishedExactProjectedScaleFlowAt,
    ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
    SelectedExactRegulatedScaleFlowSemanticsAt,
    physicalFlowFamilyAt, physicalDescriptionFamily,
    physicalRegulatorFamily, selectedModel, modelAt]

def completedTechnicalFlow :
    ExactRegulatedScaleFlowContext Unit Unit Unit Unit Unit Unit where
  selectedDescriptionAt := fun _ => ()
  selectedRegulatorAt := fun _ => ()
  selectedScale := ()
  selectedExactEquation := ()
  selectedSector := ()
  selectedExactProjectedEquation := ()
  scaleDependentSetup := fun _ _ _ => True
  exactFlowEquationFor := fun _ _ _ _ => True
  projectionSetupFor := fun _ _ _ _ _ => True
  exactProjectedFlowEquationFor := fun _ _ _ _ _ _ => True

def completedTechnicalFlowModel :
    ExactRegulatedScaleFlowModel Unit Unit Unit Unit Unit Unit :=
  completedTechnicalFlow.selectedModel

def completedTechnicalFlowResult :
    completedTechnicalFlow.EstablishedExactProjectedScaleFlowAt
      completedTechnicalFlowModel := by
  simp [
    EstablishedExactProjectedScaleFlowAt,
    ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
    ExactRegulatedScaleFlowModel.ProjectionSetup,
    ExactRegulatedScaleFlowModel.ScaleDependentSetup,
    SelectedExactRegulatedScaleFlowSemanticsAt,
    completedTechnicalFlowModel, completedTechnicalFlow,
    selectedModel, modelAt]

def completedTechnicalExactFlowResult :
    completedTechnicalFlow.EstablishedExactRegulatedScaleFlowAt
      completedTechnicalFlowModel :=
  ⟨completedTechnicalFlowResult.1,
    completedTechnicalFlowResult.2.1,
    completedTechnicalFlowResult.2.2.1⟩

theorem
    completed_exact_flow_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedTechnicalFlow.EstablishedExactRegulatedScaleFlowAt
        completedTechnicalFlowModel ∧
      (completedTechnicalFlow
        |>.DirectStructuralExactRegulatedFlowExplanationAt
          completedTechnicalFlowModel) ∧
        ¬(completedTechnicalFlow
          |>.DirectSourceStructuralExactRegulatedFlowExplanationAt
            completedTechnicalFlowModel () (fun _ : Unit => False)) := by
  have route :=
    completedTechnicalFlow
      |>.established_exact_flow_exposes_complete_route
        completedTechnicalExactFlowResult
  have ordinary :=
    completedTechnicalFlow
      |>.applicable_exact_flow_route_realizes_structural_exact_regulated_flow_explanation
        route
  refine ⟨completedTechnicalExactFlowResult, ordinary, ?_⟩
  intro source
  exact
    completedTechnicalFlow
      |>.source_structural_exact_regulated_flow_explanation_exposes_derivation
        source

theorem
    completed_projected_flow_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedTechnicalFlow.EstablishedExactProjectedScaleFlowAt
        completedTechnicalFlowModel ∧
      (completedTechnicalFlow
        |>.DirectStructuralExactProjectedScaleFlowExplanationAt
          completedTechnicalFlowModel) ∧
        ¬(completedTechnicalFlow
          |>.DirectSourceStructuralExactProjectedScaleFlowExplanationAt
            completedTechnicalFlowModel () (fun _ : Unit => False)) := by
  have route :=
    completedTechnicalFlow
      |>.established_projection_exposes_complete_route
        completedTechnicalFlowResult
  have ordinary :=
    completedTechnicalFlow
      |>.applicable_projection_route_realizes_structural_exact_projected_scale_flow_explanation
        route
  refine ⟨completedTechnicalFlowResult, ordinary, ?_⟩
  intro source
  exact
    completedTechnicalFlow
      |>.source_structural_exact_projected_scale_flow_explanation_exposes_derivation
        source

/--
A complete exact full-and-projected technical flow can coexist with a
renormalization-group context that classifies no equation as an infinitesimal
generator. Exact technical flow therefore does not manufacture RG meaning.
-/
def exactTechnicalFlowWithoutGeneratorSemantics :
    PhysicsLogic.Paradigm.RenormalizationGroup.ScaleFlowIntegrationContext
      (Unit → Unit) Unit where
  exactInfinitesimalGeneratorFor := fun _equation _family => False
  integratedScaleFlowFor := fun _equation _family => False

theorem completed_exact_flow_does_not_supply_infinitesimal_generator_semantics :
    completedTechnicalFlow.EstablishedExactRegulatedScaleFlowAt
        completedTechnicalFlowModel ∧
      ¬exactTechnicalFlowWithoutGeneratorSemantics.ExactInfinitesimalGeneratorAt
        completedTechnicalFlowModel.exactEquation
          completedTechnicalFlowModel.descriptionAt := by
  constructor
  · exact
      ⟨completedTechnicalFlowResult.1,
        completedTechnicalFlowResult.2.1,
        completedTechnicalFlowResult.2.2.1⟩
  · simp [exactTechnicalFlowWithoutGeneratorSemantics,
      PhysicsLogic.Paradigm.RenormalizationGroup.ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt]

def rejectingFlowInterpretation :
    ExactRegulatedScaleFlowInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesFlowModel := fun _ _ => True
  flowModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedExactProjectedFlow
  physicalClaim := fun _ _ _ => True

theorem completed_technical_flow_does_not_supply_grounding :
    completedTechnicalFlow.EstablishedExactProjectedScaleFlowAt
        completedTechnicalFlowModel ∧
      ¬completedTechnicalFlow.TheoryModelGroundingAt
        rejectingFlowInterpretation () () completedTechnicalFlowModel := by
  refine ⟨completedTechnicalFlowResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      ExactRegulatedScaleFlowClaim.establishedExactProjectedFlow
      ⟨completedTechnicalFlow
          |>.established_projection_exposes_selected_semantics
            completedTechnicalFlowResult,
        completedTechnicalFlow
          |>.established_projection_realizes_every_shared_claim
            completedTechnicalFlowResult
            .establishedExactProjectedFlow⟩
  exact transferred.2 rfl

def noExactFlowRoute :
    ExactRegulatedScaleFlowContext Unit Unit Unit Unit Unit Unit where
  selectedDescriptionAt := fun _ => ()
  selectedRegulatorAt := fun _ => ()
  selectedScale := ()
  selectedExactEquation := ()
  selectedSector := ()
  selectedExactProjectedEquation := ()
  scaleDependentSetup := fun _ _ _ => True
  exactFlowEquationFor := fun _ _ _ _ => False
  projectionSetupFor := fun _ _ _ _ _ => True
  exactProjectedFlowEquationFor := fun _ _ _ _ _ _ => True

def noExactFlowRouteModel :
    ExactRegulatedScaleFlowModel Unit Unit Unit Unit Unit Unit :=
  noExactFlowRoute.selectedModel

def allFlowClaimsDeclaredTrue :
    ExactRegulatedScaleFlowInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesFlowModel := fun _ _ => True
  flowModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredFlowClaimsGroundingWithoutTechnicalRoute :
    noExactFlowRoute.TheoryModelGroundingAt
      allFlowClaimsDeclaredTrue () () noExactFlowRouteModel := by
  apply
    noExactFlowRoute.theory_model_inputs_establish_grounding
      allFlowClaimsDeclaredTrue
  · simp [
      SelectedScaleDependentSetupAt,
      SelectedExactRegulatedScaleFlowSemanticsAt,
      ScaleDependentSetupAt,
      ExactRegulatedScaleFlowModel.ScaleDependentSetup,
      noExactFlowRouteModel, noExactFlowRoute, selectedModel, modelAt]
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    noExactFlowRoute.TheoryModelGroundingAt
        allFlowClaimsDeclaredTrue () () noExactFlowRouteModel ∧
      ¬noExactFlowRoute.ExactProjectionRouteApplicableAt
        noExactFlowRouteModel := by
  refine ⟨declaredFlowClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact route.1.2.2

theorem selected_scale_setup_can_ground_without_exact_flow_output :
    noExactFlowRoute.TheoryModelGroundingAt
        allFlowClaimsDeclaredTrue () () noExactFlowRouteModel ∧
      noExactFlowRoute.SelectedScaleDependentSetupAt
        noExactFlowRouteModel ∧
        ¬noExactFlowRoute.EstablishedExactRegulatedScaleFlowAt
          noExactFlowRouteModel := by
  refine
    ⟨declaredFlowClaimsGroundingWithoutTechnicalRoute,
      noExactFlowRoute
        |>.theory_model_grounding_exposes_selected_scale_dependent_setup
          allFlowClaimsDeclaredTrue
          declaredFlowClaimsGroundingWithoutTechnicalRoute,
      ?_⟩
  intro established
  exact established.2.2

theorem theory_and_world_flow_claims_do_not_reconstruct_technical_route :
    let semantics :=
      noExactFlowRoute.toTheoryModelContext allFlowClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (flowTheoryAt () noExactFlowRouteModel) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (flowWorldAt () noExactFlowRouteModel) claim ()) ∧
        ¬noExactFlowRoute.ExactProjectionRouteApplicableAt
          noExactFlowRouteModel := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact route.1.2.2

def selectedSemanticsContext :
    ExactRegulatedScaleFlowContext Bool Bool Bool Bool Bool Bool where
  selectedDescriptionAt := fun _ => false
  selectedRegulatorAt := fun _ => false
  selectedScale := false
  selectedExactEquation := false
  selectedSector := false
  selectedExactProjectedEquation := false
  scaleDependentSetup := fun _ _ _ => False
  exactFlowEquationFor := fun _ _ _ _ => False
  projectionSetupFor := fun _ _ _ _ _ => False
  exactProjectedFlowEquationFor := fun _ _ _ _ _ _ => False

def selectedSemanticsModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionAtModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with descriptionAt := fun _ => true }

def changedRegulatorAtModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regulatorAt := fun _ => true }

def changedSelectedScaleModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedScale := true }

def changedExactEquationModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with exactEquation := true }

def changedSelectedSectorModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedSector := true }

def changedExactProjectedEquationModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with exactProjectedEquation := true }

def changedScaleDependentSetupModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    scaleDependentSetup := fun _ _ _ => True
  }

def changedExactFlowEquationForModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    exactFlowEquationFor := fun _ _ _ _ => True
  }

def changedProjectionSetupForModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    projectionSetupFor := fun _ _ _ _ _ => True
  }

def changedExactProjectedFlowEquationForModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    exactProjectedFlowEquationFor := fun _ _ _ _ _ _ => True
  }

theorem selected_exact_regulated_scale_flow_indices_are_distinct :
    (selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedDescriptionAtModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedRegulatorAtModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedSelectedScaleModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactEquationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedSelectedSectorModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactProjectedEquationModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed :=
      congrArg (fun model => model.descriptionAt false) equal
    simp [
      changedDescriptionAtModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.regulatorAt false) equal
    simp [
      changedRegulatorAtModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.selectedScale) equal
    simp [
      changedSelectedScaleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.exactEquation) equal
    simp [
      changedExactEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.selectedSector) equal
    simp [
      changedSelectedSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.exactProjectedEquation) equal
    simp [
      changedExactProjectedEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_exact_regulated_scale_flow_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedScaleDependentSetupModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactFlowEquationForModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedProjectionSetupForModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactProjectedFlowEquationForModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.scaleDependentSetup
            (fun _ => false) (fun _ => false) false)
        selected
    simp [
      changedScaleDependentSetupModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.exactFlowEquationFor
            (fun _ => false) (fun _ => false) false false)
        selected
    simp [
      changedExactFlowEquationForModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.projectionSetupFor
            (fun _ => false) (fun _ => false) false false false)
        selected
    simp [
      changedProjectionSetupForModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.exactProjectedFlowEquationFor
            (fun _ => false) (fun _ => false) false false false false)
        selected
    simp [
      changedExactProjectedFlowEquationForModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem
    selected_exact_regulated_scale_flow_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedDescriptionAtModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedRegulatorAtModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedSelectedScaleModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactEquationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedSelectedSectorModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactProjectedEquationModel)) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedScaleDependentSetupModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactFlowEquationForModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedProjectionSetupForModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedExactRegulatedScaleFlowSemanticsAt
          changedExactProjectedFlowEquationForModel)) :=
  ⟨selected_exact_regulated_scale_flow_indices_are_distinct,
    selected_exact_regulated_scale_flow_relations_are_not_semantically_inert⟩

def directExactProjectedFlowContext :
    ExactRegulatedScaleFlowContext Bool Bool Bool Bool Bool Bool where
  selectedDescriptionAt := fun _ => false
  selectedRegulatorAt := fun _ => false
  selectedScale := false
  selectedExactEquation := false
  selectedSector := false
  selectedExactProjectedEquation := false
  scaleDependentSetup := fun descriptionAt regulatorAt scale =>
    descriptionAt false = false ∧
      regulatorAt false = false ∧ scale = false
  exactFlowEquationFor := fun descriptionAt regulatorAt scale equation =>
    descriptionAt false = false ∧
      regulatorAt false = false ∧ scale = false ∧ equation = false
  projectionSetupFor :=
    fun descriptionAt regulatorAt scale equation sector =>
      descriptionAt false = false ∧
        regulatorAt false = false ∧
          scale = false ∧ equation = false ∧ sector = false
  exactProjectedFlowEquationFor :=
    fun descriptionAt regulatorAt scale equation sector projectedEquation =>
      descriptionAt false = false ∧
        regulatorAt false = false ∧
          scale = false ∧ equation = false ∧
            sector = false ∧ projectedEquation = false

def directExactProjectedFlowModel :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  directExactProjectedFlowContext.selectedModel

inductive DirectExactProjectedFlowIndex where
  | descriptionAt
  | regulatorAt
  | selectedScale
  | exactEquation
  | selectedSector
  | exactProjectedEquation
deriving DecidableEq, Repr

def modelWithChangedDirectExactProjectedFlowIndex
    (index : DirectExactProjectedFlowIndex) :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  match index with
  | .descriptionAt =>
      { directExactProjectedFlowModel with descriptionAt := fun _ => true }
  | .regulatorAt =>
      { directExactProjectedFlowModel with regulatorAt := fun _ => true }
  | .selectedScale =>
      { directExactProjectedFlowModel with selectedScale := true }
  | .exactEquation =>
      { directExactProjectedFlowModel with exactEquation := true }
  | .selectedSector =>
      { directExactProjectedFlowModel with selectedSector := true }
  | .exactProjectedEquation =>
      { directExactProjectedFlowModel with exactProjectedEquation := true }

inductive DirectExactProjectedFlowRelation where
  | scaleDependentSetup
  | exactFlowEquation
  | projectionSetup
  | exactProjectedFlowEquation
deriving DecidableEq, Repr

def modelWithChangedDirectExactProjectedFlowRelation
    (relation : DirectExactProjectedFlowRelation) :
    ExactRegulatedScaleFlowModel Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .scaleDependentSetup =>
      { directExactProjectedFlowModel with
          scaleDependentSetup := fun _ _ _ => False }
  | .exactFlowEquation =>
      { directExactProjectedFlowModel with
          exactFlowEquationFor := fun _ _ _ _ => False }
  | .projectionSetup =>
      { directExactProjectedFlowModel with
          projectionSetupFor := fun _ _ _ _ _ => False }
  | .exactProjectedFlowEquation =>
      { directExactProjectedFlowModel with
          exactProjectedFlowEquationFor := fun _ _ _ _ _ _ => False }

theorem
    direct_exact_projected_flow_model_exhibits_nonvacuous_projection :
    directExactProjectedFlowModel.NonvacuousExactProjectedScaleFlowAt := by
  simp [
    ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
    ExactRegulatedScaleFlowModel.ScaleDependentSetup,
    ExactRegulatedScaleFlowModel.ProjectionSetup,
    directExactProjectedFlowModel, directExactProjectedFlowContext,
    selectedModel, modelAt]

theorem
    every_selected_exact_flow_index_directly_changes_nonvacuous_projection :
    ∀ index : DirectExactProjectedFlowIndex,
      directExactProjectedFlowModel.NonvacuousExactProjectedScaleFlowAt ∧
        ¬(modelWithChangedDirectExactProjectedFlowIndex index
          |>.NonvacuousExactProjectedScaleFlowAt) := by
  intro index
  constructor
  · exact direct_exact_projected_flow_model_exhibits_nonvacuous_projection
  · cases index <;>
      simp [
        ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
        ExactRegulatedScaleFlowModel.ScaleDependentSetup,
        ExactRegulatedScaleFlowModel.ProjectionSetup,
        modelWithChangedDirectExactProjectedFlowIndex,
        directExactProjectedFlowModel, directExactProjectedFlowContext,
        selectedModel, modelAt]

theorem
    every_exact_flow_relation_directly_changes_nonvacuous_projection :
    ∀ relation : DirectExactProjectedFlowRelation,
      directExactProjectedFlowModel.NonvacuousExactProjectedScaleFlowAt ∧
        ¬(modelWithChangedDirectExactProjectedFlowRelation relation
          |>.NonvacuousExactProjectedScaleFlowAt) := by
  intro relation
  constructor
  · exact direct_exact_projected_flow_model_exhibits_nonvacuous_projection
  · cases relation <;>
      simp [
        ExactRegulatedScaleFlowModel.NonvacuousExactProjectedScaleFlowAt,
        ExactRegulatedScaleFlowModel.ScaleDependentSetup,
        ExactRegulatedScaleFlowModel.ProjectionSetup,
        modelWithChangedDirectExactProjectedFlowRelation,
        directExactProjectedFlowModel, directExactProjectedFlowContext,
        selectedModel, modelAt]

theorem
    all_ten_exact_flow_components_directly_change_nonvacuous_projection :
    directExactProjectedFlowModel.NonvacuousExactProjectedScaleFlowAt ∧
      (∀ index : DirectExactProjectedFlowIndex,
        ¬(modelWithChangedDirectExactProjectedFlowIndex index
          |>.NonvacuousExactProjectedScaleFlowAt)) ∧
        ∀ relation : DirectExactProjectedFlowRelation,
          ¬(modelWithChangedDirectExactProjectedFlowRelation relation
            |>.NonvacuousExactProjectedScaleFlowAt) := by
  constructor
  · exact direct_exact_projected_flow_model_exhibits_nonvacuous_projection
  constructor
  · intro index
    exact
      (every_selected_exact_flow_index_directly_changes_nonvacuous_projection
        index).2
  · intro relation
    exact
      (every_exact_flow_relation_directly_changes_nonvacuous_projection
        relation).2

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalRegulatedFlowSource where
  | wegnerHoughton1973
  | wetterich1993
deriving DecidableEq, Repr

inductive PhysicalRegulatedFlowSourceDerivation where
  | infinitesimalSharpShellWilsonianHamiltonian
  | modifiedLegendreEffectiveAverageAction
deriving DecidableEq, Repr

inductive PhysicalRegulatedFlowSourceBranch where
  | wegnerHoughtonPartitionPreservingSharpShell
  | wegnerHoughtonClosedLoopOpenLineGenerator
  | wegnerHoughtonFiniteOrderEpsilonExpansion
  | wegnerHoughtonSeparateLargeNLimit
  | wegnerHoughtonFiniteStepExpectation
  | wetterichModifiedLegendreTraceFlow
  | wetterichConditionalUltravioletInfraredEndpoints
  | wetterichGoldstoneRadialPotentialProjection
  | wetterichQualifiedDerivativeTruncation
  | wetterichRegulatorZeroModeQualification
deriving DecidableEq, Repr

inductive PhysicalRegulatedFlowScopeClaim where
  | wegnerHoughtonInfinitesimalSharpShellGenerator
  | wegnerHoughtonFourMinusDimensionExpansion
  | wegnerHoughtonIndependentLargeNAgreement
  | wetterichExactModifiedLegendreTraceFlow
  | wetterichConditionedEndpointInterpolation
  | wetterichExactGoldstoneRadialProjection
  | wetterichQualifiedUsefulTruncation
  | sharpShellGeneratorAlreadyIntegratesFiniteRecursion
  | epsilonExpansionIsExactAtFiniteEpsilon
  | epsilonExpansionAloneDerivesLargeNLimit
  | sharpShellAndModifiedLegendreActionsAreIdentical
  | exactTraceEquationEliminatesFullPropagator
  | exactFlowAloneSuppliesEndpointAndInitialConditions
  | finiteUltravioletCutoffEqualsBareActionExactly
  | exactPotentialProjectionEqualsKineticTruncation
  | usefulTruncationSuppliesQuantitativeErrorControl
  | allRegulatorShapesObeyZeroMomentumEndpointConditions
  | selectedRegulatorIsUnique
  | constrainedAverageActionCorrespondenceAlreadyProved
deriving DecidableEq, Repr

/-- Value-bearing sharp-shell and modified-Legendre mechanisms outside the neutral route. -/
structure PhysicalSourceRegulatedFlowReadout where
  source : PhysicalRegulatedFlowSource
  derivation : PhysicalRegulatedFlowSourceDerivation
  branch : PhysicalRegulatedFlowSourceBranch
  model :
    ExactRegulatedScaleFlowModel
      PhysicalFlowDescription PhysicalFlowScale PhysicalFlowRegulator
        PhysicalFlowEquation PhysicalFlowSector PhysicalProjectedEquation
  initialCutoffValue : Real
  shellThicknessValue : Real
  lowerShellBoundaryValue : Real
  upperShellBoundaryValue : Real
  retainedMomentumValue : Real
  eliminatedMomentumValue : Real
  closedLoopContributionValue : Real
  openLineContributionValue : Real
  momentumRenumberingContributionValue : Real
  volumeRescalingContributionValue : Real
  fieldRescalingContributionValue : Real
  measureRescalingContributionValue : Real
  totalSharpShellGeneratorValue : Real
  maximumSurvivingShellDerivativeOrder : Nat
  vectorComponentCountValue : Real
  epsilonValue : Real
  dimensionValue : Real
  selectedMomentumSquaredValue : Real
  quarticFirstOrderValue : Real
  quadraticFirstOrderValue : Real
  anomalousSecondOrderValue : Real
  thermalFirstOrderValue : Real
  largeNOffDiagonalSuppressionValue : Real
  finiteStepRecursionResidualValue : Real
  bareActionValue : Real
  fieldExpectationValue : Real
  regulatorKernelValue : Real
  quadraticRegulatorActionValue : Real
  regulatedActionValue : Real
  unmodifiedLegendreActionValue : Real
  modifiedAverageActionValue : Real
  hessianKernelValue : Real
  fullConnectedPropagatorValue : Real
  logarithmicScaleValue : Real
  logarithmicScaleDerivativeValue : Real
  regulatorScaleDerivativeValue : Real
  exactTraceValue : Real
  averageActionFlowValue : Real
  infraredRegulatorEndpointValue : Real
  infraredEffectiveActionValue : Real
  fullMacroscopicEffectiveActionValue : Real
  ultravioletRegulatorMagnitudeValue : Real
  ultravioletAverageActionValue : Real
  finiteUltravioletBareMismatchValue : Real
  invariantFieldRadiusValue : Real
  fieldMomentumSquaredValue : Real
  wavefunctionFactorValue : Real
  derivativeKineticFactorValue : Real
  potentialFirstDerivativeValue : Real
  potentialSecondDerivativeValue : Real
  goldstoneModeCount : Nat
  radialModeCount : Nat
  goldstoneDenominatorValue : Real
  radialDenominatorValue : Real
  exactPotentialFlowValue : Real
  truncatedPotentialFlowValue : Real
  anomalousDimensionValue : Real
  regulatorShapeBetaValue : Real
  regulatorShapeAValue : Real
  lowMomentumInversePropagatorValue : Real
  zeroMomentumScaleLimitCommutationEstablishedAtShape : Real → Prop
  zeroMomentumScaleLimitNoncommutationEstablishedAtShape : Real → Prop
  zeroMomentumFirstDivergesAtShape : Real → Prop
  partitionFunctionPreserved : Bool
  eliminatedShellModesProjectedOut : Bool
  shellCumulantSuppressionEstablished : Bool
  momentumAndFieldRescalingRetained : Bool
  epsilonResultsExplicitlyTruncated : Bool
  largeNLimitTakenIndependently : Bool
  sphericalModelAgreementRetained : Bool
  finiteStepRecursionDerived : Bool
  fullPropagatorRetained : Bool
  modifiedLegendreSubtractionRetained : Bool
  infraredEndpointConditionSupplied : Bool
  ultravioletEndpointConditionSupplied : Bool
  finiteCutoffInitialConditionOnlyApproximate : Bool
  goldstoneRadialDecompositionRetained : Bool
  constantFieldProjectionExact : Bool
  kineticDerivativeTermsDropped : Bool
  quantitativeTruncationErrorBoundSupplied : Bool
  greaterBetaZeroMomentumInfraredConditionFails : Bool
  lowerBetaZeroMomentumUltravioletConditionFails : Bool
  zeroMomentumScaleLimitsCommute : Bool
  regulatorChoiceUnique : Bool
  constrainedAverageActionEquivalenceEstablished : Bool

def PhysicalWegnerHoughtonSharpShellSetupAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wegnerHoughton1973 ∧
    readout.derivation = .infinitesimalSharpShellWilsonianHamiltonian ∧
      readout.branch = .wegnerHoughtonPartitionPreservingSharpShell ∧
        readout.model = completedPhysicalFlowModel ∧
          0 < readout.initialCutoffValue ∧
            0 < readout.shellThicknessValue ∧
              readout.shellThicknessValue < readout.initialCutoffValue ∧
                readout.lowerShellBoundaryValue =
                    readout.initialCutoffValue - readout.shellThicknessValue ∧
                  readout.upperShellBoundaryValue = readout.initialCutoffValue ∧
                    readout.retainedMomentumValue <
                        readout.lowerShellBoundaryValue ∧
                      readout.lowerShellBoundaryValue <
                          readout.eliminatedMomentumValue ∧
                        readout.eliminatedMomentumValue <
                            readout.upperShellBoundaryValue ∧
                          readout.partitionFunctionPreserved = true ∧
                            readout.eliminatedShellModesProjectedOut = true

def PhysicalWegnerHoughtonSharpShellGeneratorAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wegnerHoughton1973 ∧
    readout.derivation = .infinitesimalSharpShellWilsonianHamiltonian ∧
      readout.branch = .wegnerHoughtonClosedLoopOpenLineGenerator ∧
        readout.model = completedPhysicalFlowModel ∧
          readout.maximumSurvivingShellDerivativeOrder = 2 ∧
            readout.closedLoopContributionValue ≠ 0 ∧
              readout.openLineContributionValue ≠ 0 ∧
                readout.totalSharpShellGeneratorValue =
                    readout.closedLoopContributionValue +
                      readout.openLineContributionValue +
                        readout.momentumRenumberingContributionValue +
                          readout.volumeRescalingContributionValue +
                            readout.fieldRescalingContributionValue +
                              readout.measureRescalingContributionValue ∧
                  readout.shellCumulantSuppressionEstablished = true ∧
                    readout.momentumAndFieldRescalingRetained = true

def PhysicalWegnerHoughtonEpsilonExpansionAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wegnerHoughton1973 ∧
    readout.derivation = .infinitesimalSharpShellWilsonianHamiltonian ∧
      readout.branch = .wegnerHoughtonFiniteOrderEpsilonExpansion ∧
        readout.model = completedPhysicalFlowModel ∧
          0 < readout.vectorComponentCountValue ∧
            0 < readout.epsilonValue ∧
              readout.dimensionValue = 4 - readout.epsilonValue ∧
                readout.quarticFirstOrderValue =
                    readout.epsilonValue /
                      (2 * (1 + 8 / readout.vectorComponentCountValue)) ∧
                  readout.quadraticFirstOrderValue =
                      readout.selectedMomentumSquaredValue -
                        ((readout.vectorComponentCountValue + 2) /
                          (2 * (readout.vectorComponentCountValue + 8))) *
                            readout.epsilonValue ∧
                    readout.anomalousSecondOrderValue =
                        (1 / 2 : Real) * readout.epsilonValue ^ 2 *
                          (readout.vectorComponentCountValue + 2) /
                            (readout.vectorComponentCountValue + 8) ^ 2 ∧
                      readout.thermalFirstOrderValue =
                          2 - (readout.vectorComponentCountValue + 2) /
                            (readout.vectorComponentCountValue + 8) *
                              readout.epsilonValue ∧
                        readout.epsilonResultsExplicitlyTruncated = true

def PhysicalWegnerHoughtonSeparateLargeNAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wegnerHoughton1973 ∧
    readout.derivation = .infinitesimalSharpShellWilsonianHamiltonian ∧
      readout.branch = .wegnerHoughtonSeparateLargeNLimit ∧
        readout.model = completedPhysicalFlowModel ∧
          readout.largeNOffDiagonalSuppressionValue = 0 ∧
            readout.largeNLimitTakenIndependently = true ∧
              readout.sphericalModelAgreementRetained = true

def PhysicalWegnerHoughtonProspectiveFiniteRecursionAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wegnerHoughton1973 ∧
    readout.derivation = .infinitesimalSharpShellWilsonianHamiltonian ∧
      readout.branch = .wegnerHoughtonFiniteStepExpectation ∧
        readout.model = completedPhysicalFlowModel ∧
          0 < readout.finiteStepRecursionResidualValue ∧
            readout.finiteStepRecursionDerived = false

def PhysicalWetterichModifiedLegendreTraceFlowAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wetterich1993 ∧
    readout.derivation = .modifiedLegendreEffectiveAverageAction ∧
      readout.branch = .wetterichModifiedLegendreTraceFlow ∧
        readout.model = completedPhysicalFlowModel ∧
          0 < readout.logarithmicScaleValue ∧
            readout.logarithmicScaleDerivativeValue =
                readout.logarithmicScaleValue ∧
              0 < readout.regulatorKernelValue ∧
                readout.quadraticRegulatorActionValue =
                    (1 / 2 : Real) * readout.regulatorKernelValue *
                      readout.fieldExpectationValue ^ 2 ∧
                  readout.regulatedActionValue =
                      readout.bareActionValue +
                        readout.quadraticRegulatorActionValue ∧
                    readout.modifiedAverageActionValue =
                        readout.unmodifiedLegendreActionValue -
                          readout.quadraticRegulatorActionValue ∧
                      readout.fullConnectedPropagatorValue *
                          (readout.hessianKernelValue +
                            readout.regulatorKernelValue) = 1 ∧
                        readout.exactTraceValue =
                            readout.fullConnectedPropagatorValue *
                              readout.regulatorScaleDerivativeValue ∧
                          readout.averageActionFlowValue =
                              (1 / 2 : Real) * readout.exactTraceValue ∧
                            readout.fullPropagatorRetained = true ∧
                              readout.modifiedLegendreSubtractionRetained = true

def PhysicalWetterichConditionalEndpointInterpolationAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wetterich1993 ∧
    readout.derivation = .modifiedLegendreEffectiveAverageAction ∧
      readout.branch = .wetterichConditionalUltravioletInfraredEndpoints ∧
        readout.model = completedPhysicalFlowModel ∧
          readout.infraredRegulatorEndpointValue = 0 ∧
            readout.infraredEffectiveActionValue =
                readout.fullMacroscopicEffectiveActionValue ∧
              0 < readout.ultravioletRegulatorMagnitudeValue ∧
                readout.ultravioletAverageActionValue = readout.bareActionValue ∧
                  0 < readout.finiteUltravioletBareMismatchValue ∧
                    readout.infraredEndpointConditionSupplied = true ∧
                      readout.ultravioletEndpointConditionSupplied = true ∧
                        readout.finiteCutoffInitialConditionOnlyApproximate = true

def PhysicalWetterichExactGoldstoneRadialProjectionAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wetterich1993 ∧
    readout.derivation = .modifiedLegendreEffectiveAverageAction ∧
      readout.branch = .wetterichGoldstoneRadialPotentialProjection ∧
        readout.model = completedPhysicalFlowModel ∧
          readout.goldstoneModeCount = 2 ∧
            readout.radialModeCount = 1 ∧
              0 < readout.invariantFieldRadiusValue ∧
                0 < readout.fieldMomentumSquaredValue ∧
                  readout.goldstoneDenominatorValue =
                      readout.wavefunctionFactorValue *
                          readout.fieldMomentumSquaredValue +
                        readout.regulatorKernelValue +
                          readout.potentialFirstDerivativeValue ∧
                    readout.radialDenominatorValue =
                        (readout.wavefunctionFactorValue +
                            readout.invariantFieldRadiusValue *
                              readout.derivativeKineticFactorValue) *
                          readout.fieldMomentumSquaredValue +
                            readout.regulatorKernelValue +
                              readout.potentialFirstDerivativeValue +
                                2 * readout.invariantFieldRadiusValue *
                                  readout.potentialSecondDerivativeValue ∧
                      readout.goldstoneDenominatorValue ≠
                          readout.radialDenominatorValue ∧
                        readout.exactPotentialFlowValue =
                            (1 / 2 : Real) *
                              readout.regulatorScaleDerivativeValue *
                                ((readout.goldstoneModeCount : Real) /
                                    readout.goldstoneDenominatorValue +
                                  (readout.radialModeCount : Real) /
                                    readout.radialDenominatorValue) ∧
                          readout.goldstoneRadialDecompositionRetained = true ∧
                            readout.constantFieldProjectionExact = true

def PhysicalWetterichQualifiedKineticTruncationAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wetterich1993 ∧
    readout.derivation = .modifiedLegendreEffectiveAverageAction ∧
      readout.branch = .wetterichQualifiedDerivativeTruncation ∧
        readout.model = completedPhysicalFlowModel ∧
          0 < readout.anomalousDimensionValue ∧
            readout.truncatedPotentialFlowValue ≠
                readout.exactPotentialFlowValue ∧
              readout.constantFieldProjectionExact = true ∧
                readout.kineticDerivativeTermsDropped = true ∧
                  readout.quantitativeTruncationErrorBoundSupplied = false

def PhysicalWetterichZeroMomentumRegulatorQualificationAt
    (readout : PhysicalSourceRegulatedFlowReadout) : Prop :=
  readout.source = .wetterich1993 ∧
    readout.derivation = .modifiedLegendreEffectiveAverageAction ∧
      readout.branch = .wetterichRegulatorZeroModeQualification ∧
        readout.model = completedPhysicalFlowModel ∧
          readout.regulatorShapeBetaValue = 1 ∧
            readout.regulatorShapeAValue = 1 / 2 ∧
              readout.lowMomentumInversePropagatorValue =
                  readout.logarithmicScaleValue ^ 2 +
                    (1 / 2 : Real) * readout.fieldMomentumSquaredValue ∧
                readout.greaterBetaZeroMomentumInfraredConditionFails = true ∧
                  readout.lowerBetaZeroMomentumUltravioletConditionFails = true ∧
                    readout.zeroMomentumScaleLimitsCommute = true ∧
                      readout.zeroMomentumScaleLimitCommutationEstablishedAtShape
                          readout.regulatorShapeBetaValue ∧
                        readout.zeroMomentumScaleLimitNoncommutationEstablishedAtShape
                            2 ∧
                          readout.zeroMomentumFirstDivergesAtShape 2 ∧
                            readout.regulatorChoiceUnique = false ∧
                              readout.constrainedAverageActionEquivalenceEstablished =
                                false

def physicalWegnerHoughtonSharpShellReadout :
    PhysicalSourceRegulatedFlowReadout where
  source := .wegnerHoughton1973
  derivation := .infinitesimalSharpShellWilsonianHamiltonian
  branch := .wegnerHoughtonPartitionPreservingSharpShell
  model := completedPhysicalFlowModel
  initialCutoffValue := 1
  shellThicknessValue := 1 / 10
  lowerShellBoundaryValue := 9 / 10
  upperShellBoundaryValue := 1
  retainedMomentumValue := 1 / 2
  eliminatedMomentumValue := 19 / 20
  closedLoopContributionValue := 2
  openLineContributionValue := -1
  momentumRenumberingContributionValue := 3
  volumeRescalingContributionValue := 4
  fieldRescalingContributionValue := 5
  measureRescalingContributionValue := 6
  totalSharpShellGeneratorValue := 19
  maximumSurvivingShellDerivativeOrder := 2
  vectorComponentCountValue := 1
  epsilonValue := 1 / 10
  dimensionValue := 39 / 10
  selectedMomentumSquaredValue := 1
  quarticFirstOrderValue := 1 / 180
  quadraticFirstOrderValue := 59 / 60
  anomalousSecondOrderValue := 1 / 5400
  thermalFirstOrderValue := 59 / 30
  largeNOffDiagonalSuppressionValue := 0
  finiteStepRecursionResidualValue := 1 / 10
  bareActionValue := 5
  fieldExpectationValue := 2
  regulatorKernelValue := 2
  quadraticRegulatorActionValue := 4
  regulatedActionValue := 9
  unmodifiedLegendreActionValue := 11
  modifiedAverageActionValue := 7
  hessianKernelValue := 2
  fullConnectedPropagatorValue := 1 / 4
  logarithmicScaleValue := 2
  logarithmicScaleDerivativeValue := 2
  regulatorScaleDerivativeValue := 4
  exactTraceValue := 1
  averageActionFlowValue := 1 / 2
  infraredRegulatorEndpointValue := 0
  infraredEffectiveActionValue := 7
  fullMacroscopicEffectiveActionValue := 7
  ultravioletRegulatorMagnitudeValue := 100
  ultravioletAverageActionValue := 5
  finiteUltravioletBareMismatchValue := 1 / 10
  invariantFieldRadiusValue := 1
  fieldMomentumSquaredValue := 2
  wavefunctionFactorValue := 1
  derivativeKineticFactorValue := 1 / 2
  potentialFirstDerivativeValue := 1
  potentialSecondDerivativeValue := 1
  goldstoneModeCount := 2
  radialModeCount := 1
  goldstoneDenominatorValue := 5
  radialDenominatorValue := 8
  exactPotentialFlowValue := 21 / 20
  truncatedPotentialFlowValue := 1
  anomalousDimensionValue := 1 / 10
  regulatorShapeBetaValue := 1
  regulatorShapeAValue := 1 / 2
  lowMomentumInversePropagatorValue := 5
  zeroMomentumScaleLimitCommutationEstablishedAtShape := fun beta => beta = 1
  zeroMomentumScaleLimitNoncommutationEstablishedAtShape := fun beta => 1 < beta
  zeroMomentumFirstDivergesAtShape := fun beta => 1 < beta
  partitionFunctionPreserved := true
  eliminatedShellModesProjectedOut := true
  shellCumulantSuppressionEstablished := true
  momentumAndFieldRescalingRetained := true
  epsilonResultsExplicitlyTruncated := true
  largeNLimitTakenIndependently := true
  sphericalModelAgreementRetained := true
  finiteStepRecursionDerived := false
  fullPropagatorRetained := true
  modifiedLegendreSubtractionRetained := true
  infraredEndpointConditionSupplied := true
  ultravioletEndpointConditionSupplied := true
  finiteCutoffInitialConditionOnlyApproximate := true
  goldstoneRadialDecompositionRetained := true
  constantFieldProjectionExact := true
  kineticDerivativeTermsDropped := true
  quantitativeTruncationErrorBoundSupplied := false
  greaterBetaZeroMomentumInfraredConditionFails := true
  lowerBetaZeroMomentumUltravioletConditionFails := true
  zeroMomentumScaleLimitsCommute := true
  regulatorChoiceUnique := false
  constrainedAverageActionEquivalenceEstablished := false

def physicalWegnerHoughtonGeneratorReadout :=
  { physicalWegnerHoughtonSharpShellReadout with
    branch := .wegnerHoughtonClosedLoopOpenLineGenerator }

def physicalWegnerHoughtonEpsilonReadout :=
  { physicalWegnerHoughtonSharpShellReadout with
    branch := .wegnerHoughtonFiniteOrderEpsilonExpansion }

def physicalWegnerHoughtonLargeNReadout :=
  { physicalWegnerHoughtonSharpShellReadout with
    branch := .wegnerHoughtonSeparateLargeNLimit }

def physicalWegnerHoughtonFiniteStepReadout :=
  { physicalWegnerHoughtonSharpShellReadout with
    branch := .wegnerHoughtonFiniteStepExpectation }

def physicalWetterichTraceFlowReadout :=
  { physicalWegnerHoughtonSharpShellReadout with
    source := .wetterich1993
    derivation := .modifiedLegendreEffectiveAverageAction
    branch := .wetterichModifiedLegendreTraceFlow }

def physicalWetterichEndpointReadout :=
  { physicalWetterichTraceFlowReadout with
    branch := .wetterichConditionalUltravioletInfraredEndpoints }

def physicalWetterichPotentialProjectionReadout :=
  { physicalWetterichTraceFlowReadout with
    branch := .wetterichGoldstoneRadialPotentialProjection }

def physicalWetterichTruncationReadout :=
  { physicalWetterichTraceFlowReadout with
    branch := .wetterichQualifiedDerivativeTruncation }

def physicalWetterichZeroMomentumReadout :=
  { physicalWetterichTraceFlowReadout with
    branch := .wetterichRegulatorZeroModeQualification }

def physicalWegnerHoughtonShellBoundaryErasedControl :=
  { physicalWegnerHoughtonSharpShellReadout with
    lowerShellBoundaryValue := 4 / 5 }

def physicalWegnerHoughtonPartitionInvarianceErasedControl :=
  { physicalWegnerHoughtonSharpShellReadout with
    partitionFunctionPreserved := false }

def physicalWegnerHoughtonOpenLineErasedControl :=
  { physicalWegnerHoughtonGeneratorReadout with
    openLineContributionValue := 0 }

def physicalWegnerHoughtonFieldRescalingErasedControl :=
  { physicalWegnerHoughtonGeneratorReadout with
    momentumAndFieldRescalingRetained := false }

def physicalWegnerHoughtonQuarticCoefficientErasedControl :=
  { physicalWegnerHoughtonEpsilonReadout with
    quarticFirstOrderValue := 1 / 90 }

def physicalWegnerHoughtonAnomalousOrderErasedControl :=
  { physicalWegnerHoughtonEpsilonReadout with
    anomalousSecondOrderValue := 1 / 540 }

def physicalWegnerHoughtonTruncationPromotedExactControl :=
  { physicalWegnerHoughtonEpsilonReadout with
    epsilonResultsExplicitlyTruncated := false }

def physicalWegnerHoughtonLargeNBridgeErasedControl :=
  { physicalWegnerHoughtonLargeNReadout with
    largeNLimitTakenIndependently := false }

def physicalWegnerHoughtonFiniteRecursionClaimedControl :=
  { physicalWegnerHoughtonFiniteStepReadout with
    finiteStepRecursionDerived := true }

def physicalWetterichLogScaleDerivativeErasedControl :=
  { physicalWetterichTraceFlowReadout with
    logarithmicScaleDerivativeValue := 1 }

def physicalWetterichLegendreSubtractionErasedControl :=
  { physicalWetterichTraceFlowReadout with
    modifiedAverageActionValue := 11 }

def physicalWetterichFullPropagatorErasedControl :=
  { physicalWetterichTraceFlowReadout with
    fullConnectedPropagatorValue := 1 / 2 }

def physicalWetterichTraceHalfErasedControl :=
  { physicalWetterichTraceFlowReadout with averageActionFlowValue := 1 }

def physicalWetterichInfraredEndpointErasedControl :=
  { physicalWetterichEndpointReadout with
    infraredEndpointConditionSupplied := false }

def physicalWetterichUltravioletEndpointErasedControl :=
  { physicalWetterichEndpointReadout with
    ultravioletEndpointConditionSupplied := false }

def physicalWetterichFiniteCutoffPromotedExactControl :=
  { physicalWetterichEndpointReadout with
    finiteCutoffInitialConditionOnlyApproximate := false }

def physicalWetterichGoldstoneMultiplicityErasedControl :=
  { physicalWetterichPotentialProjectionReadout with
    goldstoneModeCount := 1 }

def physicalWetterichRadialKineticTermErasedControl :=
  { physicalWetterichPotentialProjectionReadout with
    derivativeKineticFactorValue := 0 }

def physicalWetterichPotentialFlowCoefficientErasedControl :=
  { physicalWetterichPotentialProjectionReadout with
    exactPotentialFlowValue := 1 }

def physicalWetterichTruncationPromotedExactControl :=
  { physicalWetterichTruncationReadout with
    truncatedPotentialFlowValue := 21 / 20 }

def physicalWetterichErrorControlClaimedControl :=
  { physicalWetterichTruncationReadout with
    quantitativeTruncationErrorBoundSupplied := true }

def physicalWetterichZeroModeLimitNoncommutationClaimedControl :=
  { physicalWetterichZeroMomentumReadout with
    zeroMomentumScaleLimitsCommute := false }

def physicalWetterichPreferredShapeCommutationErasedControl :=
  { physicalWetterichZeroMomentumReadout with
    zeroMomentumScaleLimitCommutationEstablishedAtShape := fun _ => False }

def physicalWetterichGreaterShapeNoncommutationErasedControl :=
  { physicalWetterichZeroMomentumReadout with
    zeroMomentumScaleLimitNoncommutationEstablishedAtShape := fun _ => False }

def physicalWetterichGreaterShapeDivergenceErasedControl :=
  { physicalWetterichZeroMomentumReadout with
    zeroMomentumFirstDivergesAtShape := fun _ => False }

def physicalWetterichGreaterBetaFailureErasedControl :=
  { physicalWetterichZeroMomentumReadout with
    greaterBetaZeroMomentumInfraredConditionFails := false }

def physicalWetterichLowerBetaFailureErasedControl :=
  { physicalWetterichZeroMomentumReadout with
    lowerBetaZeroMomentumUltravioletConditionFails := false }

def physicalWetterichRegulatorUniquenessClaimedControl :=
  { physicalWetterichZeroMomentumReadout with regulatorChoiceUnique := true }

def physicalWetterichConstrainedActionEquivalenceClaimedControl :=
  { physicalWetterichZeroMomentumReadout with
    constrainedAverageActionEquivalenceEstablished := true }

def physicalRegulatedFlowPossibility :
    PossibilityStatusContext
      PhysicalRegulatedFlowScopeClaim PhysicalRegulatedFlowSource where
  consideredPossibleAt
    | .sharpShellGeneratorAlreadyIntegratesFiniteRecursion,
        .wegnerHoughton1973 => True
    | .constrainedAverageActionCorrespondenceAlreadyProved,
        .wetterich1993 => True
    | _, _ => False

def physicalRegulatedFlowEstablishment :
    EstablishmentStatusContext
      PhysicalRegulatedFlowScopeClaim PhysicalRegulatedFlowSource where
  establishedAt
    | .wegnerHoughtonInfinitesimalSharpShellGenerator,
        .wegnerHoughton1973 => True
    | .wegnerHoughtonFourMinusDimensionExpansion,
        .wegnerHoughton1973 => True
    | .wegnerHoughtonIndependentLargeNAgreement,
        .wegnerHoughton1973 => True
    | .wetterichExactModifiedLegendreTraceFlow, .wetterich1993 => True
    | .wetterichConditionedEndpointInterpolation, .wetterich1993 => True
    | .wetterichExactGoldstoneRadialProjection, .wetterich1993 => True
    | .wetterichQualifiedUsefulTruncation, .wetterich1993 => True
    | _, _ => False

theorem physical_wegner_houghton_sharp_shell_preserves_partition_and_removes_selected_modes :
    PhysicalWegnerHoughtonSharpShellSetupAt
        physicalWegnerHoughtonSharpShellReadout ∧
      physicalWegnerHoughtonSharpShellReadout.lowerShellBoundaryValue =
        9 / 10 := by
  norm_num [PhysicalWegnerHoughtonSharpShellSetupAt,
    physicalWegnerHoughtonSharpShellReadout]

theorem physical_wegner_houghton_generator_retains_closed_loops_open_lines_and_rescaling :
    PhysicalWegnerHoughtonSharpShellGeneratorAt
        physicalWegnerHoughtonGeneratorReadout ∧
      physicalWegnerHoughtonGeneratorReadout.totalSharpShellGeneratorValue =
        19 := by
  norm_num [PhysicalWegnerHoughtonSharpShellGeneratorAt,
    physicalWegnerHoughtonGeneratorReadout,
    physicalWegnerHoughtonSharpShellReadout]
  change (19 : Real) = 1 + 3 + 4 + 5 + 6
  norm_num

theorem physical_wegner_houghton_epsilon_expansion_retains_all_four_printed_coefficients :
    PhysicalWegnerHoughtonEpsilonExpansionAt
        physicalWegnerHoughtonEpsilonReadout ∧
      physicalWegnerHoughtonEpsilonReadout.anomalousSecondOrderValue =
          1 / 5400 ∧
        physicalWegnerHoughtonEpsilonReadout.thermalFirstOrderValue =
          59 / 30 := by
  norm_num [PhysicalWegnerHoughtonEpsilonExpansionAt,
    physicalWegnerHoughtonEpsilonReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem physical_wegner_houghton_large_n_is_independent_of_prospective_finite_recursion :
    PhysicalWegnerHoughtonSeparateLargeNAt physicalWegnerHoughtonLargeNReadout ∧
      PhysicalWegnerHoughtonProspectiveFiniteRecursionAt
          physicalWegnerHoughtonFiniteStepReadout ∧
        physicalWegnerHoughtonFiniteStepReadout.finiteStepRecursionDerived =
          false := by
  norm_num [PhysicalWegnerHoughtonSeparateLargeNAt,
    PhysicalWegnerHoughtonProspectiveFiniteRecursionAt,
    physicalWegnerHoughtonLargeNReadout,
    physicalWegnerHoughtonFiniteStepReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem physical_wetterich_modified_legendre_flow_requires_full_inverse_propagator :
    PhysicalWetterichModifiedLegendreTraceFlowAt
        physicalWetterichTraceFlowReadout ∧
      physicalWetterichTraceFlowReadout.averageActionFlowValue =
        1 / 2 := by
  norm_num [PhysicalWetterichModifiedLegendreTraceFlowAt,
    physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]
  rfl

theorem physical_wetterich_endpoints_require_independent_conditions_and_approximate_uv_initial_data :
    PhysicalWetterichConditionalEndpointInterpolationAt
        physicalWetterichEndpointReadout ∧
      0 < physicalWetterichEndpointReadout.finiteUltravioletBareMismatchValue := by
  norm_num [PhysicalWetterichConditionalEndpointInterpolationAt,
    physicalWetterichEndpointReadout, physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem physical_wetterich_exact_potential_projection_distinguishes_goldstone_and_radial_modes :
    PhysicalWetterichExactGoldstoneRadialProjectionAt
        physicalWetterichPotentialProjectionReadout ∧
      physicalWetterichPotentialProjectionReadout.goldstoneDenominatorValue =
          5 ∧
        physicalWetterichPotentialProjectionReadout.radialDenominatorValue =
            8 ∧
          physicalWetterichPotentialProjectionReadout.exactPotentialFlowValue =
            21 / 20 := by
  norm_num [PhysicalWetterichExactGoldstoneRadialProjectionAt,
    physicalWetterichPotentialProjectionReadout,
    physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]
  change (21 : Real) / 20 = 2 * ((21 : Real) / 40)
  norm_num

theorem physical_wetterich_kinetic_truncation_is_not_exact_or_error_controlled :
    PhysicalWetterichQualifiedKineticTruncationAt
        physicalWetterichTruncationReadout ∧
      physicalWetterichTruncationReadout.truncatedPotentialFlowValue <
        physicalWetterichTruncationReadout.exactPotentialFlowValue := by
  norm_num [PhysicalWetterichQualifiedKineticTruncationAt,
    physicalWetterichTruncationReadout, physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem physical_wetterich_zero_momentum_regulator_limits_and_correspondence_are_qualified :
    PhysicalWetterichZeroMomentumRegulatorQualificationAt
        physicalWetterichZeroMomentumReadout ∧
      physicalWetterichZeroMomentumReadout.regulatorShapeBetaValue = 1 ∧
        physicalWetterichZeroMomentumReadout.regulatorShapeAValue = 1 / 2 := by
  norm_num [PhysicalWetterichZeroMomentumRegulatorQualificationAt,
    physicalWetterichZeroMomentumReadout, physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem wetterich_preferred_and_greater_regulator_shapes_have_distinct_limit_orders :
    PhysicalWetterichZeroMomentumRegulatorQualificationAt
        physicalWetterichZeroMomentumReadout ∧
      physicalWetterichZeroMomentumReadout.zeroMomentumScaleLimitsCommute =
          true ∧
        physicalWetterichZeroMomentumReadout.zeroMomentumScaleLimitCommutationEstablishedAtShape 1 ∧
          (∀ beta : Real, 1 < beta →
            physicalWetterichZeroMomentumReadout.zeroMomentumScaleLimitNoncommutationEstablishedAtShape beta ∧
              physicalWetterichZeroMomentumReadout.zeroMomentumFirstDivergesAtShape beta) ∧
            ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                physicalWetterichPreferredShapeCommutationErasedControl ∧
              ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                  physicalWetterichGreaterShapeNoncommutationErasedControl ∧
                ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                  physicalWetterichGreaterShapeDivergenceErasedControl := by
  norm_num [PhysicalWetterichZeroMomentumRegulatorQualificationAt,
    physicalWetterichPreferredShapeCommutationErasedControl,
    physicalWetterichGreaterShapeNoncommutationErasedControl,
    physicalWetterichGreaterShapeDivergenceErasedControl,
    physicalWetterichZeroMomentumReadout, physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem wegner_houghton_sharp_shell_boundary_partition_and_generator_contributions_are_independent :
    PhysicalWegnerHoughtonSharpShellSetupAt
        physicalWegnerHoughtonSharpShellReadout ∧
      ¬PhysicalWegnerHoughtonSharpShellSetupAt
          physicalWegnerHoughtonShellBoundaryErasedControl ∧
        ¬PhysicalWegnerHoughtonSharpShellSetupAt
            physicalWegnerHoughtonPartitionInvarianceErasedControl ∧
          PhysicalWegnerHoughtonSharpShellGeneratorAt
              physicalWegnerHoughtonGeneratorReadout ∧
            ¬PhysicalWegnerHoughtonSharpShellGeneratorAt
                physicalWegnerHoughtonOpenLineErasedControl ∧
              ¬PhysicalWegnerHoughtonSharpShellGeneratorAt
                physicalWegnerHoughtonFieldRescalingErasedControl := by
  norm_num [PhysicalWegnerHoughtonSharpShellSetupAt,
    PhysicalWegnerHoughtonSharpShellGeneratorAt,
    physicalWegnerHoughtonShellBoundaryErasedControl,
    physicalWegnerHoughtonPartitionInvarianceErasedControl,
    physicalWegnerHoughtonOpenLineErasedControl,
    physicalWegnerHoughtonFieldRescalingErasedControl,
    physicalWegnerHoughtonGeneratorReadout,
    physicalWegnerHoughtonSharpShellReadout]
  change (19 : Real) = 1 + 3 + 4 + 5 + 6
  norm_num

theorem wegner_houghton_epsilon_coefficients_truncation_large_n_and_finite_step_scope_are_independent :
    PhysicalWegnerHoughtonEpsilonExpansionAt
        physicalWegnerHoughtonEpsilonReadout ∧
      ¬PhysicalWegnerHoughtonEpsilonExpansionAt
          physicalWegnerHoughtonQuarticCoefficientErasedControl ∧
        ¬PhysicalWegnerHoughtonEpsilonExpansionAt
            physicalWegnerHoughtonAnomalousOrderErasedControl ∧
          ¬PhysicalWegnerHoughtonEpsilonExpansionAt
              physicalWegnerHoughtonTruncationPromotedExactControl ∧
            ¬PhysicalWegnerHoughtonSeparateLargeNAt
                physicalWegnerHoughtonLargeNBridgeErasedControl ∧
              ¬PhysicalWegnerHoughtonProspectiveFiniteRecursionAt
                physicalWegnerHoughtonFiniteRecursionClaimedControl := by
  norm_num [PhysicalWegnerHoughtonEpsilonExpansionAt,
    PhysicalWegnerHoughtonSeparateLargeNAt,
    PhysicalWegnerHoughtonProspectiveFiniteRecursionAt,
    physicalWegnerHoughtonQuarticCoefficientErasedControl,
    physicalWegnerHoughtonAnomalousOrderErasedControl,
    physicalWegnerHoughtonTruncationPromotedExactControl,
    physicalWegnerHoughtonLargeNBridgeErasedControl,
    physicalWegnerHoughtonFiniteRecursionClaimedControl,
    physicalWegnerHoughtonEpsilonReadout,
    physicalWegnerHoughtonLargeNReadout,
    physicalWegnerHoughtonFiniteStepReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem wetterich_logarithmic_scale_legendre_subtraction_full_inverse_and_trace_half_are_independent :
    PhysicalWetterichModifiedLegendreTraceFlowAt
        physicalWetterichTraceFlowReadout ∧
      ¬PhysicalWetterichModifiedLegendreTraceFlowAt
          physicalWetterichLogScaleDerivativeErasedControl ∧
        ¬PhysicalWetterichModifiedLegendreTraceFlowAt
            physicalWetterichLegendreSubtractionErasedControl ∧
          ¬PhysicalWetterichModifiedLegendreTraceFlowAt
              physicalWetterichFullPropagatorErasedControl ∧
            ¬PhysicalWetterichModifiedLegendreTraceFlowAt
              physicalWetterichTraceHalfErasedControl := by
  norm_num [PhysicalWetterichModifiedLegendreTraceFlowAt,
    physicalWetterichLogScaleDerivativeErasedControl,
    physicalWetterichLegendreSubtractionErasedControl,
    physicalWetterichFullPropagatorErasedControl,
    physicalWetterichTraceHalfErasedControl,
    physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]
  refine ⟨rfl, (by norm_num : (11 : Real) ≠ 7), ?_⟩
  intro _ _
  exact (by norm_num : (1 : Real) ≠ 2)

theorem wetterich_endpoint_conditions_finite_cutoff_and_exact_radial_projection_are_independent :
    PhysicalWetterichConditionalEndpointInterpolationAt
        physicalWetterichEndpointReadout ∧
      ¬PhysicalWetterichConditionalEndpointInterpolationAt
          physicalWetterichInfraredEndpointErasedControl ∧
        ¬PhysicalWetterichConditionalEndpointInterpolationAt
            physicalWetterichUltravioletEndpointErasedControl ∧
          ¬PhysicalWetterichConditionalEndpointInterpolationAt
              physicalWetterichFiniteCutoffPromotedExactControl ∧
            PhysicalWetterichExactGoldstoneRadialProjectionAt
                physicalWetterichPotentialProjectionReadout ∧
              ¬PhysicalWetterichExactGoldstoneRadialProjectionAt
                  physicalWetterichGoldstoneMultiplicityErasedControl ∧
                ¬PhysicalWetterichExactGoldstoneRadialProjectionAt
                    physicalWetterichRadialKineticTermErasedControl ∧
                  ¬PhysicalWetterichExactGoldstoneRadialProjectionAt
                    physicalWetterichPotentialFlowCoefficientErasedControl := by
  norm_num [PhysicalWetterichConditionalEndpointInterpolationAt,
    PhysicalWetterichExactGoldstoneRadialProjectionAt,
    physicalWetterichInfraredEndpointErasedControl,
    physicalWetterichUltravioletEndpointErasedControl,
    physicalWetterichFiniteCutoffPromotedExactControl,
    physicalWetterichGoldstoneMultiplicityErasedControl,
    physicalWetterichRadialKineticTermErasedControl,
    physicalWetterichPotentialFlowCoefficientErasedControl,
    physicalWetterichEndpointReadout,
    physicalWetterichPotentialProjectionReadout,
    physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]
  constructor
  · change (21 : Real) / 20 = 2 * ((21 : Real) / 40)
    norm_num
  · intro equality
    have different : (1 : Real) ≠ 21 / 20 := by norm_num
    apply different
    calc
      (1 : Real) = 2 * (21 / 40 : Real) := equality
      _ = 21 / 20 := by ring

theorem wetterich_truncation_error_zero_mode_limits_regulator_choice_and_equivalence_are_independent :
    PhysicalWetterichQualifiedKineticTruncationAt
        physicalWetterichTruncationReadout ∧
      ¬PhysicalWetterichQualifiedKineticTruncationAt
          physicalWetterichTruncationPromotedExactControl ∧
        ¬PhysicalWetterichQualifiedKineticTruncationAt
            physicalWetterichErrorControlClaimedControl ∧
          PhysicalWetterichZeroMomentumRegulatorQualificationAt
              physicalWetterichZeroMomentumReadout ∧
            ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                physicalWetterichZeroModeLimitNoncommutationClaimedControl ∧
              ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                  physicalWetterichGreaterBetaFailureErasedControl ∧
                ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                    physicalWetterichLowerBetaFailureErasedControl ∧
                  ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                      physicalWetterichRegulatorUniquenessClaimedControl ∧
                    ¬PhysicalWetterichZeroMomentumRegulatorQualificationAt
                      physicalWetterichConstrainedActionEquivalenceClaimedControl := by
  norm_num [PhysicalWetterichQualifiedKineticTruncationAt,
    PhysicalWetterichZeroMomentumRegulatorQualificationAt,
    physicalWetterichTruncationPromotedExactControl,
    physicalWetterichErrorControlClaimedControl,
    physicalWetterichZeroModeLimitNoncommutationClaimedControl,
    physicalWetterichGreaterBetaFailureErasedControl,
    physicalWetterichLowerBetaFailureErasedControl,
    physicalWetterichRegulatorUniquenessClaimedControl,
    physicalWetterichConstrainedActionEquivalenceClaimedControl,
    physicalWetterichTruncationReadout,
    physicalWetterichZeroMomentumReadout,
    physicalWetterichTraceFlowReadout,
    physicalWegnerHoughtonSharpShellReadout]

theorem regulated_flow_source_overclaims_remain_epistemically_unestablished :
    ¬physicalRegulatedFlowEstablishment.establishedAt
        .sharpShellGeneratorAlreadyIntegratesFiniteRecursion
          .wegnerHoughton1973 ∧
      ¬physicalRegulatedFlowEstablishment.establishedAt
          .epsilonExpansionIsExactAtFiniteEpsilon .wegnerHoughton1973 ∧
        ¬physicalRegulatedFlowEstablishment.establishedAt
            .epsilonExpansionAloneDerivesLargeNLimit .wegnerHoughton1973 ∧
          ¬physicalRegulatedFlowEstablishment.establishedAt
              .sharpShellAndModifiedLegendreActionsAreIdentical
                .wegnerHoughton1973 ∧
            ¬physicalRegulatedFlowEstablishment.establishedAt
                .exactTraceEquationEliminatesFullPropagator
                  .wetterich1993 ∧
              ¬physicalRegulatedFlowEstablishment.establishedAt
                  .exactFlowAloneSuppliesEndpointAndInitialConditions
                    .wetterich1993 ∧
                ¬physicalRegulatedFlowEstablishment.establishedAt
                    .finiteUltravioletCutoffEqualsBareActionExactly
                      .wetterich1993 ∧
                  ¬physicalRegulatedFlowEstablishment.establishedAt
                      .exactPotentialProjectionEqualsKineticTruncation
                        .wetterich1993 ∧
                    ¬physicalRegulatedFlowEstablishment.establishedAt
                        .usefulTruncationSuppliesQuantitativeErrorControl
                          .wetterich1993 ∧
                      ¬physicalRegulatedFlowEstablishment.establishedAt
                          .allRegulatorShapesObeyZeroMomentumEndpointConditions
                            .wetterich1993 ∧
                        ¬physicalRegulatedFlowEstablishment.establishedAt
                            .selectedRegulatorIsUnique .wetterich1993 ∧
                          ¬physicalRegulatedFlowEstablishment.establishedAt
                              .constrainedAverageActionCorrespondenceAlreadyProved
                                .wetterich1993 ∧
                            physicalRegulatedFlowPossibility.TentativeAt
                                physicalRegulatedFlowEstablishment
                                  .sharpShellGeneratorAlreadyIntegratesFiniteRecursion
                                    .wegnerHoughton1973 ∧
                              physicalRegulatedFlowPossibility.TentativeAt
                                physicalRegulatedFlowEstablishment
                                  .constrainedAverageActionCorrespondenceAlreadyProved
                                    .wetterich1993 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalRegulatedFlowPossibility, physicalRegulatedFlowEstablishment]

theorem
    regulated_flow_sources_distinguish_sharp_shell_legendre_trace_endpoints_projections_and_scope :
    PhysicalWegnerHoughtonSharpShellSetupAt
        physicalWegnerHoughtonSharpShellReadout ∧
      PhysicalWegnerHoughtonSharpShellGeneratorAt
          physicalWegnerHoughtonGeneratorReadout ∧
        PhysicalWegnerHoughtonEpsilonExpansionAt
            physicalWegnerHoughtonEpsilonReadout ∧
          PhysicalWegnerHoughtonSeparateLargeNAt
              physicalWegnerHoughtonLargeNReadout ∧
            PhysicalWegnerHoughtonProspectiveFiniteRecursionAt
                physicalWegnerHoughtonFiniteStepReadout ∧
              PhysicalWetterichModifiedLegendreTraceFlowAt
                  physicalWetterichTraceFlowReadout ∧
                PhysicalWetterichConditionalEndpointInterpolationAt
                    physicalWetterichEndpointReadout ∧
                  PhysicalWetterichExactGoldstoneRadialProjectionAt
                      physicalWetterichPotentialProjectionReadout ∧
                    PhysicalWetterichQualifiedKineticTruncationAt
                        physicalWetterichTruncationReadout ∧
                      PhysicalWetterichZeroMomentumRegulatorQualificationAt
                          physicalWetterichZeroMomentumReadout ∧
                        ¬physicalRegulatedFlowEstablishment.establishedAt
                          .usefulTruncationSuppliesQuantitativeErrorControl
                            .wetterich1993 := by
  exact
    ⟨physical_wegner_houghton_sharp_shell_preserves_partition_and_removes_selected_modes.1,
      physical_wegner_houghton_generator_retains_closed_loops_open_lines_and_rescaling.1,
      physical_wegner_houghton_epsilon_expansion_retains_all_four_printed_coefficients.1,
      physical_wegner_houghton_large_n_is_independent_of_prospective_finite_recursion.1,
      physical_wegner_houghton_large_n_is_independent_of_prospective_finite_recursion.2.1,
      physical_wetterich_modified_legendre_flow_requires_full_inverse_propagator.1,
      physical_wetterich_endpoints_require_independent_conditions_and_approximate_uv_initial_data.1,
      physical_wetterich_exact_potential_projection_distinguishes_goldstone_and_radial_modes.1,
      physical_wetterich_kinetic_truncation_is_not_exact_or_error_controlled.1,
      physical_wetterich_zero_momentum_regulator_limits_and_correspondence_are_qualified.1,
      regulated_flow_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.2.2.1⟩

end

end Countermodels

end ExactRegulatedScaleFlowContext

end PhysicsLogic.Framework
