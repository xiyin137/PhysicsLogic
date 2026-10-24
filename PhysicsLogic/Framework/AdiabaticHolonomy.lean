import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.SymmetryAndGauge
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Adiabatic Holonomy

Berry 1984 and Hannay 1985 independently use the same narrow logical pattern.
A parameter-dependent family admits local continuation data along a slow
closed cycle. The local connection-like representation depends on a convention,
while its curvature does not. Paper-local calculations identify one cycle
invariant from both representations, show that it is independent of traversal
duration, and supply a domain-specific bridge to physical significance.

This module does not identify Berry phase with Hannay angle and does not define
quantum eigenstates, spectra, classical actions, angle variables, integrability,
Liouville measure, differential forms, or any particular observable. Those
remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.SymmetryAndGauge
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uFamily uParameterSpace uCycle uSector
  uInvariant uCurvature uSignificance uRepresentative uCurvatureValue
  uTheory uWorld uDerivation

/--
The proof-free selected calculation retains every physical index, relation,
and representation map used by the shared route. It contains no proof of
adiabaticity, either calculation route, curvature invariance, or significance.
-/
structure AdiabaticHolonomyCalculationModel
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  family : Family
  parameterSpace : ParameterSpace
  cycle : Cycle
  sector : Sector
  invariant : Invariant
  curvature : Curvature
  significance : Significance
  representative : Representative
  curvatureRepresentation :
    RepresentationContext Representative Sector Curvature CurvatureValue
  familyDependsOnParameters : Family -> ParameterSpace -> Prop
  cycleLiesInParameterSpace : Cycle -> ParameterSpace -> Prop
  cycleIsClosed : Cycle -> Prop
  cycleIsSlowEnough : Family -> Cycle -> Prop
  localContinuationDefined : Family -> Sector -> Cycle -> Prop
  localConnectionConventionDependent : Family -> Sector -> Prop
  cycleInvariantObtainedFromConnection :
    Family -> Sector -> Cycle -> Invariant -> Prop
  curvatureObtainedFromLocalConnection :
    Family -> Sector -> Curvature -> Prop
  cycleInvariantObtainedFromCurvature :
    Family -> Sector -> Cycle -> Curvature -> Invariant -> Prop
  cycleInvariantIndependentOfTraversalDuration :
    Invariant -> Cycle -> Prop
  invariantHasPaperSpecificSignificance :
    Family -> Sector -> Cycle -> Invariant -> Significance -> Prop

namespace AdiabaticHolonomyCalculationModel

variable
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Invariant : Type uInvariant}
  {Curvature : Type uCurvature}
  {Significance : Type uSignificance}
  {Representative : Type uRepresentative}
  {CurvatureValue : Type uCurvatureValue}

def Setup
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model.familyDependsOnParameters model.family model.parameterSpace /\
    model.cycleLiesInParameterSpace model.cycle model.parameterSpace /\
      model.cycleIsClosed model.cycle /\
        model.cycleIsSlowEnough model.family model.cycle /\
          model.localContinuationDefined
              model.family model.sector model.cycle /\
            model.curvatureRepresentation.represents
              model.representative model.sector

def HolonomyCalculation
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model.localConnectionConventionDependent model.family model.sector /\
    model.cycleInvariantObtainedFromConnection
        model.family model.sector model.cycle model.invariant /\
      model.curvatureObtainedFromLocalConnection
          model.family model.sector model.curvature /\
        model.curvatureRepresentation.InvariantQuantity model.curvature /\
          model.curvatureRepresentation.RepresentativesShareRedundancyOrbitAt
              model.sector /\
            model.cycleInvariantObtainedFromCurvature
                model.family model.sector model.cycle model.curvature
                  model.invariant /\
              model.cycleInvariantIndependentOfTraversalDuration
                model.invariant model.cycle

def SignificanceBridge
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model.cycleInvariantObtainedFromConnection
      model.family model.sector model.cycle model.invariant ->
    model.invariantHasPaperSpecificSignificance
      model.family model.sector model.cycle model.invariant model.significance

def TechnicalRouteApplicable
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model.Setup /\ model.HolonomyCalculation /\ model.SignificanceBridge

/--
The complete inhabited adiabatic-holonomy route, stated directly on one
calculation model. Unlike the implication-valued significance bridge, every
slow-cycle setup condition, both calculation routes, representative
independence premise, duration-independence conclusion, paper-specific
significance, and physical curvature value hold at the same selected data.
-/
def NonvacuousAdiabaticHolonomyAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model.familyDependsOnParameters model.family model.parameterSpace /\
    model.cycleLiesInParameterSpace model.cycle model.parameterSpace /\
      model.cycleIsClosed model.cycle /\
        model.cycleIsSlowEnough model.family model.cycle /\
          model.localContinuationDefined
              model.family model.sector model.cycle /\
            model.curvatureRepresentation.represents
                model.representative model.sector /\
              model.localConnectionConventionDependent
                  model.family model.sector /\
                model.cycleInvariantObtainedFromConnection
                    model.family model.sector model.cycle model.invariant /\
                  model.curvatureObtainedFromLocalConnection
                      model.family model.sector model.curvature /\
                    model.curvatureRepresentation.InvariantQuantity
                        model.curvature /\
                      model.curvatureRepresentation.RepresentativesShareRedundancyOrbitAt
                          model.sector /\
                        model.cycleInvariantObtainedFromCurvature
                            model.family model.sector model.cycle
                              model.curvature model.invariant /\
                          model.cycleInvariantIndependentOfTraversalDuration
                              model.invariant model.cycle /\
                            model.invariantHasPaperSpecificSignificance
                                model.family model.sector model.cycle
                                  model.invariant model.significance /\
                              model.curvatureRepresentation.ValueIsPhysicalAt
                                model.curvature model.sector

end AdiabaticHolonomyCalculationModel

/--
Proof-free ordinary constraint for the shared adiabatic-holonomy explanation.
It retains the exact shared model but no proof that the route or any holonomy
output obtains. Paper-local provenance is excluded from this ordinary
physical constraint.
-/
structure AdiabaticHolonomyConstraint
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  model :
    AdiabaticHolonomyCalculationModel
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue

/--
Source-sensitive refinement of the ordinary holonomy constraint. It wraps the
same selected physical model with one typed paper-local derivation and a
proposition-valued realization relation.
-/
structure AdiabaticHolonomySourceConstraint
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue)
    (Derivation : Type uDerivation) where
  holonomyConstraint :
    AdiabaticHolonomyConstraint
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The shared closed-cycle phenomenon explained by the selected route. It retains
the physical family, cycle, sector, invariant, curvature, and paper-specific
significance, but not the setup or derivation that produces them.
-/
structure AdiabaticHolonomyPhenomenon
    (Family : Type uFamily)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance) where
  family : Family
  cycle : Cycle
  sector : Sector
  invariant : Invariant
  curvature : Curvature
  significance : Significance

namespace AdiabaticHolonomyCalculationModel

variable
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Invariant : Type uInvariant}
  {Curvature : Type uCurvature}
  {Significance : Type uSignificance}
  {Representative : Type uRepresentative}
  {CurvatureValue : Type uCurvatureValue}

/-- The ordinary exact-model constraint selected by one calculation. -/
def selectedAdiabaticHolonomyConstraint
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    AdiabaticHolonomyConstraint
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue where
  model := model

/-- The source-sensitive constraint selected by one calculation. -/
def selectedAdiabaticHolonomySourceConstraint
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    AdiabaticHolonomySourceConstraint
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue Derivation where
  holonomyConstraint := model.selectedAdiabaticHolonomyConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact closed-cycle holonomy phenomenon selected by this model. -/
def selectedAdiabaticHolonomyPhenomenon
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    AdiabaticHolonomyPhenomenon
      Family Cycle Sector Invariant Curvature Significance where
  family := model.family
  cycle := model.cycle
  sector := model.sector
  invariant := model.invariant
  curvature := model.curvature
  significance := model.significance

end AdiabaticHolonomyCalculationModel

/-- The containing theory remains distinct from the selected calculation. -/
structure AdiabaticHolonomyTheory
    (Theory : Type uTheory)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  theory : Theory
  model : AdiabaticHolonomyCalculationModel
    Family ParameterSpace Cycle Sector Invariant Curvature Significance
      Representative CurvatureValue

/-- The represented physical system remains distinct from model and theory. -/
structure AdiabaticHolonomyWorld
    (World : Type uWorld)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  world : World
  model : AdiabaticHolonomyCalculationModel
    Family ParameterSpace Cycle Sector Invariant Curvature Significance
      Representative CurvatureValue

/-- The exact shared claims supplied by the Berry and Hannay routes. -/
inductive AdiabaticHolonomyClaim where
  | selectedAdiabaticHolonomySemantics
  | selectedAdiabaticCycleSetup
  | holonomyCalculation
  | significanceBridge
  | routeApplicable
  | paperSpecificSignificance
  | representationIndependentCurvature
  | nonvacuousAdiabaticHolonomy
  | establishedAdiabaticHolonomy
deriving DecidableEq, Repr

/-- Paper-local meanings for the selected calculation, theory, and world. -/
structure AdiabaticHolonomyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  theoryUsesHolonomyModel :
    Theory ->
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue ->
      Prop
  holonomyModelRepresentsWorld :
    AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue ->
      World -> Prop
  theoryClaim :
    Theory ->
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue ->
      AdiabaticHolonomyClaim -> Prop
  physicalClaim :
    World ->
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue ->
      AdiabaticHolonomyClaim -> Prop

def adiabaticHolonomyTheoryAt
    {Theory : Type uTheory}
    {Family : Type uFamily}
    {ParameterSpace : Type uParameterSpace}
    {Cycle : Type uCycle}
    {Sector : Type uSector}
    {Invariant : Type uInvariant}
    {Curvature : Type uCurvature}
    {Significance : Type uSignificance}
    {Representative : Type uRepresentative}
    {CurvatureValue : Type uCurvatureValue}
    (theory : Theory)
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    AdiabaticHolonomyTheory
      Theory Family ParameterSpace Cycle Sector Invariant Curvature
        Significance Representative CurvatureValue :=
  ⟨theory, model⟩

def adiabaticHolonomyWorldAt
    {World : Type uWorld}
    {Family : Type uFamily}
    {ParameterSpace : Type uParameterSpace}
    {Cycle : Type uCycle}
    {Sector : Type uSector}
    {Invariant : Type uInvariant}
    {Curvature : Type uCurvature}
    {Significance : Type uSignificance}
    {Representative : Type uRepresentative}
    {CurvatureValue : Type uCurvatureValue}
    (world : World)
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    AdiabaticHolonomyWorld
      World Family ParameterSpace Cycle Sector Invariant Curvature
        Significance Representative CurvatureValue :=
  ⟨world, model⟩

/-- Shared semantics for the exact repeated adiabatic-holonomy route. -/
structure AdiabaticHolonomyContext
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Invariant : Type uInvariant)
    (Curvature : Type uCurvature)
    (Significance : Type uSignificance)
    (Representative : Type uRepresentative)
    (CurvatureValue : Type uCurvatureValue) where
  selectedFamily : Family
  selectedParameterSpace : ParameterSpace
  selectedCycle : Cycle
  selectedSector : Sector
  selectedInvariant : Invariant
  selectedCurvature : Curvature
  selectedSignificance : Significance
  selectedRepresentative : Representative
  curvatureRepresentation :
    RepresentationContext Representative Sector Curvature CurvatureValue
  familyDependsOnParameters : Family -> ParameterSpace -> Prop
  cycleLiesInParameterSpace : Cycle -> ParameterSpace -> Prop
  cycleIsClosed : Cycle -> Prop
  cycleIsSlowEnough : Family -> Cycle -> Prop
  localContinuationDefined : Family -> Sector -> Cycle -> Prop
  localConnectionConventionDependent : Family -> Sector -> Prop
  cycleInvariantObtainedFromConnection :
    Family -> Sector -> Cycle -> Invariant -> Prop
  curvatureObtainedFromLocalConnection :
    Family -> Sector -> Curvature -> Prop
  cycleInvariantObtainedFromCurvature :
    Family -> Sector -> Cycle -> Curvature -> Invariant -> Prop
  cycleInvariantIndependentOfTraversalDuration :
    Invariant -> Cycle -> Prop
  invariantHasPaperSpecificSignificance :
    Family -> Sector -> Cycle -> Invariant -> Significance -> Prop

namespace AdiabaticHolonomyContext

variable
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Invariant : Type uInvariant}
  {Curvature : Type uCurvature}
  {Significance : Type uSignificance}
  {Representative : Type uRepresentative}
  {CurvatureValue : Type uCurvatureValue}
  (context :
    AdiabaticHolonomyContext
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue)

def modelAt
    (family : Family)
    (parameterSpace : ParameterSpace)
    (cycle : Cycle)
    (sector : Sector)
    (invariant : Invariant)
    (curvature : Curvature)
    (significance : Significance)
    (representative : Representative) :
    AdiabaticHolonomyCalculationModel
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue where
  family := family
  parameterSpace := parameterSpace
  cycle := cycle
  sector := sector
  invariant := invariant
  curvature := curvature
  significance := significance
  representative := representative
  curvatureRepresentation := context.curvatureRepresentation
  familyDependsOnParameters := context.familyDependsOnParameters
  cycleLiesInParameterSpace := context.cycleLiesInParameterSpace
  cycleIsClosed := context.cycleIsClosed
  cycleIsSlowEnough := context.cycleIsSlowEnough
  localContinuationDefined := context.localContinuationDefined
  localConnectionConventionDependent :=
    context.localConnectionConventionDependent
  cycleInvariantObtainedFromConnection :=
    context.cycleInvariantObtainedFromConnection
  curvatureObtainedFromLocalConnection :=
    context.curvatureObtainedFromLocalConnection
  cycleInvariantObtainedFromCurvature :=
    context.cycleInvariantObtainedFromCurvature
  cycleInvariantIndependentOfTraversalDuration :=
    context.cycleInvariantIndependentOfTraversalDuration
  invariantHasPaperSpecificSignificance :=
    context.invariantHasPaperSpecificSignificance

/--
The unique holonomy model fixed by the context's eight selected physical
indices and fourteen retained representation and route components.
-/
def selectedModel :
    AdiabaticHolonomyCalculationModel
      Family ParameterSpace Cycle Sector Invariant Curvature Significance
        Representative CurvatureValue :=
  context.modelAt context.selectedFamily context.selectedParameterSpace
    context.selectedCycle context.selectedSector context.selectedInvariant
      context.selectedCurvature context.selectedSignificance
        context.selectedRepresentative

def SelectedAdiabaticHolonomySemanticsAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  model = context.selectedModel

/--
The inhabited pre-output content of an exactly selected holonomy model.
Connection, curvature, invariant, duration-independence, significance, and
physical-curvature outputs are not included.
-/
def SelectedAdiabaticHolonomySetupAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  context.SelectedAdiabaticHolonomySemanticsAt model /\
    model.Setup

def RouteApplicableAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  context.SelectedAdiabaticHolonomySemanticsAt model /\
    model.TechnicalRouteApplicable

def EstablishedAdiabaticHolonomyAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  context.SelectedAdiabaticHolonomySemanticsAt model /\
    model.NonvacuousAdiabaticHolonomyAt

/-!
The ordinary structural projection stops at the closed-cycle holonomy
phenomenon. It retains the repeated physical dependency but not Berry's
instantaneous-eigenstate and spectral-curvature derivation or Hannay's
action-angle averaging and curvature derivation. Those remain paper-local
source-sensitive refinements below.
-/
def toStructuralExplanationContext
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    StructuralExplanationContext
      (AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
      (AdiabaticHolonomyConstraint
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
      (AdiabaticHolonomyPhenomenon
        Family Cycle Sector Invariant Curvature Significance)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedAdiabaticHolonomyConstraint /\
        regime = () /\
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedAdiabaticHolonomyPhenomenon /\
        regime = () /\
          candidate.cycleInvariantObtainedFromConnection
              phenomenon.family phenomenon.sector phenomenon.cycle
                phenomenon.invariant /\
            candidate.curvatureObtainedFromLocalConnection
                phenomenon.family phenomenon.sector phenomenon.curvature /\
              candidate.cycleInvariantObtainedFromCurvature
                  phenomenon.family phenomenon.sector phenomenon.cycle
                    phenomenon.curvature phenomenon.invariant /\
                candidate.cycleInvariantIndependentOfTraversalDuration
                    phenomenon.invariant phenomenon.cycle /\
                  candidate.invariantHasPaperSpecificSignificance
                      phenomenon.family phenomenon.sector phenomenon.cycle
                        phenomenon.invariant phenomenon.significance /\
                    candidate.curvatureRepresentation.ValueIsPhysicalAt
                      phenomenon.curvature phenomenon.sector

/-- Ordinary structural explanation of the selected holonomy phenomenon. -/
def DirectStructuralAdiabaticHolonomyExplanationAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedAdiabaticHolonomyPhenomenon ()

/--
Source-sensitive structural semantics for one typed paper-local holonomy
derivation. The source constraint wraps the ordinary constraint and requires
its route plus a realized derivation token.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
      (AdiabaticHolonomySourceConstraint
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue Derivation)
      (AdiabaticHolonomyPhenomenon
        Family Cycle Sector Invariant Curvature Significance)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedAdiabaticHolonomySourceConstraint
            sourceDerivation derivationObtains /\
        regime = () /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedAdiabaticHolonomyConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def DirectSourceStructuralAdiabaticHolonomyExplanationAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedAdiabaticHolonomyPhenomenon ()

theorem established_holonomy_iff_selected_nonvacuous_semantics
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    context.EstablishedAdiabaticHolonomyAt model <->
      context.SelectedAdiabaticHolonomySemanticsAt model /\
        model.NonvacuousAdiabaticHolonomyAt :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) :
    AdiabaticHolonomyClaim -> Prop
  | .selectedAdiabaticHolonomySemantics =>
      context.SelectedAdiabaticHolonomySemanticsAt model
  | .selectedAdiabaticCycleSetup => model.Setup
  | .holonomyCalculation => model.HolonomyCalculation
  | .significanceBridge => model.SignificanceBridge
  | .routeApplicable => context.RouteApplicableAt model
  | .paperSpecificSignificance =>
      model.invariantHasPaperSpecificSignificance
        model.family model.sector model.cycle model.invariant
          model.significance
  | .representationIndependentCurvature =>
      model.curvatureRepresentation.ValueIsPhysicalAt
        model.curvature model.sector
  | .nonvacuousAdiabaticHolonomy =>
      model.NonvacuousAdiabaticHolonomyAt
  | .establishedAdiabaticHolonomy =>
      context.EstablishedAdiabaticHolonomyAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue) :
    TheoryModelContext
      (AdiabaticHolonomyWorld
        World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
      (AdiabaticHolonomyTheory
        Theory Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
      (AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
      AdiabaticHolonomyClaim
      Unit where
  modelOf model theory :=
    theory.model = model /\
      context.SelectedAdiabaticHolonomySetupAt model /\
        interpretation.theoryUsesHolonomyModel theory.theory model
  represents model world _ :=
    world.model = model /\
      context.SelectedAdiabaticHolonomySetupAt model /\
        interpretation.holonomyModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesHolonomyModel theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.holonomyModelRepresentsWorld world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  ((context.toTheoryModelContext interpretation)
    |>.ModelConclusionsTransferToTheory
      model (adiabaticHolonomyTheoryAt theory model) ()) /\
    ((context.toTheoryModelContext interpretation)
      |>.ModelConclusionsAreWorldSound
        model (adiabaticHolonomyWorldAt world model) ())

def TheoryModelGroundedAdiabaticHolonomyAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue) : Prop :=
  context.EstablishedAdiabaticHolonomyAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridge_make_holonomy_route_applicable
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (selected : context.SelectedAdiabaticHolonomySemanticsAt model)
    (setup : model.Setup)
    (calculation : model.HolonomyCalculation)
    (bridge : model.SignificanceBridge) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, calculation, bridge⟩

theorem applicable_route_establishes_adiabatic_holonomy
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedAdiabaticHolonomyAt model := by
  rcases applicable with ⟨selected, setup, calculation, bridge⟩
  have significance := bridge calculation.2.1
  have physicalCurvature :=
    invariant_quantity_is_representation_independent_at
      model.curvatureRepresentation model.curvature model.sector
      ⟨model.representative, setup.2.2.2.2.2⟩
      calculation.2.2.2.1 calculation.2.2.2.2.1
  rcases setup with
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      localContinuation, represented⟩
  rcases calculation with
    ⟨connectionConvention, connectionInvariant, curvatureConstruction,
      curvatureInvariant, oneOrbit, curvatureInvariantRoute,
      durationIndependence⟩
  exact
    ⟨selected, parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      localContinuation, represented, connectionConvention,
      connectionInvariant, curvatureConstruction, curvatureInvariant,
      oneOrbit, curvatureInvariantRoute, durationIndependence,
      significance, physicalCurvature⟩

/--
The raw applicable route ordinarily explains the selected holonomy phenomenon
without consuming an established or nonvacuous endpoint.
-/
theorem
    applicable_route_realizes_structural_adiabatic_holonomy_explanation
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (route : context.RouteApplicableAt model) :
    context.DirectStructuralAdiabaticHolonomyExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedAdiabaticHolonomyConstraint
    model.selectedAdiabaticHolonomyPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _selected, setup, calculation, bridge⟩
    have significance := bridge calculation.2.1
    have physicalCurvature :=
      invariant_quantity_is_representation_independent_at
        candidate.curvatureRepresentation candidate.curvature
          candidate.sector
        ⟨candidate.representative, setup.2.2.2.2.2⟩
        calculation.2.2.2.1 calculation.2.2.2.2.1
    exact
      ⟨rfl, rfl, rfl, calculation.2.1, calculation.2.2.1,
        calculation.2.2.2.2.2.1, calculation.2.2.2.2.2.2,
        significance, physicalCurvature⟩

/--
An independently realized paper derivation and the raw applicable route yield
source-sensitive explanation without consuming either endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_adiabatic_holonomy_explanation
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.RouteApplicableAt model) :
    context.DirectSourceStructuralAdiabaticHolonomyExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedAdiabaticHolonomySourceConstraint
      sourceDerivation derivationObtains)
    model.selectedAdiabaticHolonomyPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _regime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          _selected, setup, calculation, bridge⟩
    have significance := bridge calculation.2.1
    have physicalCurvature :=
      invariant_quantity_is_representation_independent_at
        candidate.curvatureRepresentation candidate.curvature
          candidate.sector
        ⟨candidate.representative, setup.2.2.2.2.2⟩
        calculation.2.2.2.1 calculation.2.2.2.2.1
    exact
      ⟨rfl, rfl, rfl, calculation.2.1, calculation.2.2.1,
        calculation.2.2.2.2.2.1, calculation.2.2.2.2.2.2,
        significance, physicalCurvature⟩

/-- Source-sensitive holonomy explanation exposes its paper derivation. -/
theorem source_structural_adiabatic_holonomy_explanation_exposes_derivation
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAdiabaticHolonomyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_adiabatic_holonomy_explanation_entails_ordinary_explanation
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAdiabaticHolonomyExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralAdiabaticHolonomyExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext model).satisfies
        model model.selectedAdiabaticHolonomyConstraint () :=
    satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_adiabatic_holonomy_explanation
        ordinarySatisfies.2.2.2

/-- Ordinary structural explanation entails every field of the phenomenon. -/
theorem structural_adiabatic_holonomy_explanation_entails_phenomenon
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (explanation :
      context.DirectStructuralAdiabaticHolonomyExplanationAt
        model) :
    model.cycleInvariantObtainedFromConnection
        model.family model.sector model.cycle model.invariant /\
      model.curvatureObtainedFromLocalConnection
          model.family model.sector model.curvature /\
        model.cycleInvariantObtainedFromCurvature
            model.family model.sector model.cycle model.curvature
              model.invariant /\
          model.cycleInvariantIndependentOfTraversalDuration
              model.invariant model.cycle /\
            model.invariantHasPaperSpecificSignificance
                model.family model.sector model.cycle model.invariant
                  model.significance /\
              model.curvatureRepresentation.ValueIsPhysicalAt
                model.curvature model.sector := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedAdiabaticHolonomyPhenomenon () explanation
  exact obtains.2.2.2

/--
An established route exposes one actual slow closed-cycle calculation rather
than merely an implication-valued significance bridge.
-/
theorem established_holonomy_exhibits_nonvacuous_adiabatic_holonomy
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.NonvacuousAdiabaticHolonomyAt :=
  established.2

theorem established_holonomy_exposes_complete_setup
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.Setup := by
  rcases established.2 with
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      localContinuation, represented, _connectionConvention,
      _connectionInvariant, _curvatureConstruction, _curvatureInvariant,
      _oneOrbit, _curvatureInvariantRoute, _durationIndependence,
      _significance, _physicalCurvature⟩
  exact
    ⟨parameterDependence, cycleDomain, cycleClosure, adiabaticity,
      localContinuation, represented⟩

theorem established_holonomy_exposes_complete_calculation
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.HolonomyCalculation := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _localContinuation, _represented, connectionConvention,
      connectionInvariant, curvatureConstruction, curvatureInvariant,
      oneOrbit, curvatureInvariantRoute, durationIndependence,
      _significance, _physicalCurvature⟩
  exact
    ⟨connectionConvention, connectionInvariant, curvatureConstruction,
      curvatureInvariant, oneOrbit, curvatureInvariantRoute,
      durationIndependence⟩

theorem established_holonomy_exposes_direct_outputs
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.invariantHasPaperSpecificSignificance
        model.family model.sector model.cycle model.invariant
          model.significance /\
      model.curvatureRepresentation.ValueIsPhysicalAt
        model.curvature model.sector := by
  rcases established.2 with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _localContinuation, _represented, _connectionConvention,
      _connectionInvariant, _curvatureConstruction, _curvatureInvariant,
      _oneOrbit, _curvatureInvariantRoute, _durationIndependence,
      significance, physicalCurvature⟩
  exact ⟨significance, physicalCurvature⟩

theorem established_holonomy_exposes_significance_bridge
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.SignificanceBridge := by
  intro _connectionInvariant
  exact
    (context.established_holonomy_exposes_direct_outputs established).1

theorem established_holonomy_exposes_complete_route
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    context.RouteApplicableAt model :=
  ⟨established.1,
    context.established_holonomy_exposes_complete_setup established,
    context.established_holonomy_exposes_complete_calculation established,
    context.established_holonomy_exposes_significance_bridge established⟩

theorem established_holonomy_realizes_every_shared_claim
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  have route := context.established_holonomy_exposes_complete_route established
  have outputs := context.established_holonomy_exposes_direct_outputs established
  intro claim
  cases claim with
  | selectedAdiabaticHolonomySemantics => exact established.1
  | selectedAdiabaticCycleSetup => exact route.2.1
  | holonomyCalculation => exact route.2.2.1
  | significanceBridge => exact route.2.2.2
  | routeApplicable => exact route
  | paperSpecificSignificance => exact outputs.1
  | representationIndependentCurvature => exact outputs.2
  | nonvacuousAdiabaticHolonomy => exact established.2
  | establishedAdiabaticHolonomy => exact established

/--
An exactly selected holonomy model with an inhabited slow closed-cycle setup
can be connected to a containing theory and represented physical system
before any connection or curvature calculation, significance bridge, or
established holonomy is supplied.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
    (theory : Theory)
    (world : World)
    (model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue)
    (selectedSetup : context.SelectedAdiabaticHolonomySetupAt model)
    (theoryUses :
      interpretation.theoryUsesHolonomyModel theory model)
    (represents :
      interpretation.holonomyModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (adiabaticHolonomyTheoryAt theory model) () /\
      semantics.ModelConclusionsAreWorldSound
        model (adiabaticHolonomyWorldAt world model) ()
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
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedAdiabaticHolonomySetupAt model :=
  grounding.1.1.2.1

theorem established_holonomy_and_grounding_establish_grounded_holonomy
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue)
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedAdiabaticHolonomyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_holonomy_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (grounded :
      context.TheoryModelGroundedAdiabaticHolonomyAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_holonomy_exposes_complete_route grounded.1

theorem grounded_holonomy_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (grounded :
      context.TheoryModelGroundedAdiabaticHolonomyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_holonomy_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AdiabaticHolonomyInterpretation
        Theory World Family ParameterSpace Cycle Sector Invariant Curvature
          Significance Representative CurvatureValue}
    {theory : Theory}
    {world : World}
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (grounded :
      context.TheoryModelGroundedAdiabaticHolonomyAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (adiabaticHolonomyTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (adiabaticHolonomyWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_holonomy_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (adiabaticHolonomyTheoryAt theory model) claim ()
          modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (adiabaticHolonomyWorldAt world model) claim ()
          modelClaim grounded.2.2⟩

theorem established_holonomy_exposes_selected_semantics
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    context.SelectedAdiabaticHolonomySemanticsAt model :=
  established.1

theorem established_holonomy_exposes_representation_distinction
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.localConnectionConventionDependent model.family model.sector /\
      model.curvatureRepresentation.InvariantQuantity model.curvature :=
  let calculation :=
    context.established_holonomy_exposes_complete_calculation established
  ⟨calculation.1, calculation.2.2.2.1⟩

theorem established_holonomy_exposes_two_calculation_routes
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.cycleInvariantObtainedFromConnection
        model.family model.sector model.cycle model.invariant /\
      model.cycleInvariantObtainedFromCurvature
        model.family model.sector model.cycle model.curvature
          model.invariant :=
  let calculation :=
    context.established_holonomy_exposes_complete_calculation established
  ⟨calculation.2.1, calculation.2.2.2.2.2.1⟩

theorem established_holonomy_exposes_duration_independence_and_significance
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.cycleInvariantIndependentOfTraversalDuration
        model.invariant model.cycle /\
      model.invariantHasPaperSpecificSignificance
        model.family model.sector model.cycle model.invariant
          model.significance :=
  let calculation :=
    context.established_holonomy_exposes_complete_calculation established
  ⟨calculation.2.2.2.2.2.2,
    (context.established_holonomy_exposes_direct_outputs established).1⟩

theorem established_holonomy_exposes_representation_independent_curvature
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.curvatureRepresentation.ValueIsPhysicalAt
      model.curvature model.sector :=
  (context.established_holonomy_exposes_direct_outputs established).2

theorem established_holonomy_exposes_single_redundancy_orbit
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.curvatureRepresentation.RepresentativesShareRedundancyOrbitAt
      model.sector :=
  (context.established_holonomy_exposes_complete_calculation established)
    |>.2.2.2.2.1

theorem established_holonomy_exposes_selected_representative
    {model :
      AdiabaticHolonomyCalculationModel
        Family ParameterSpace Cycle Sector Invariant Curvature Significance
          Representative CurvatureValue}
    (established : context.EstablishedAdiabaticHolonomyAt model) :
    model.curvatureRepresentation.represents
      model.representative model.sector :=
  (context.established_holonomy_exposes_complete_setup established)
    |>.2.2.2.2.2

namespace Countermodels

def trivialCurvatureRepresentation :
    RepresentationContext Unit Unit Unit Unit where
  represents := fun _ _ => True
  relatedByRedundancy := fun _ _ => True
  valueAt := fun _ _ => ()

def openCycle :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := ()
  curvatureRepresentation := trivialCurvatureRepresentation
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => False
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => True
  curvatureObtainedFromLocalConnection := fun _ _ _ => True
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => True
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => True

def openCycleModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  openCycle.selectedModel

theorem slow_local_continuation_does_not_supply_closed_cycle :
    openCycleModel.cycleIsSlowEnough () () /\
      openCycleModel.localContinuationDefined () () () /\
      Not openCycleModel.Setup := by
  simp [AdiabaticHolonomyCalculationModel.Setup, openCycleModel,
    selectedModel, modelAt, openCycle, trivialCurvatureRepresentation]

def connectionWithoutCurvature :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Bool Bool where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := false
  curvatureRepresentation :=
    { represents := fun _ _ => True
      relatedByRedundancy := fun _ _ => True
      valueAt := fun _ representative => representative }
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => True
  curvatureObtainedFromLocalConnection := fun _ _ _ => False
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => False
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => True
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => True

def connectionWithoutCurvatureModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Bool Bool :=
  connectionWithoutCurvature.selectedModel

theorem connection_invariant_does_not_supply_curvature_route :
    connectionWithoutCurvatureModel.Setup /\
      connectionWithoutCurvatureModel.cycleInvariantObtainedFromConnection
        () () () () /\
      Not connectionWithoutCurvatureModel.HolonomyCalculation := by
  simp [AdiabaticHolonomyCalculationModel.Setup,
    AdiabaticHolonomyCalculationModel.HolonomyCalculation,
    connectionWithoutCurvatureModel, selectedModel, modelAt,
    connectionWithoutCurvature,
    RepresentationContext.InvariantQuantity,
    RepresentationContext.RepresentativesShareRedundancyOrbitAt]

def calculationWithoutSignificance :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := ()
  curvatureRepresentation := trivialCurvatureRepresentation
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => True
  curvatureObtainedFromLocalConnection := fun _ _ _ => True
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => True
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => False

def calculationWithoutSignificanceModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  calculationWithoutSignificance.selectedModel

theorem holonomy_calculation_does_not_supply_physical_significance :
    calculationWithoutSignificanceModel.Setup /\
      calculationWithoutSignificanceModel.HolonomyCalculation /\
      Not calculationWithoutSignificanceModel.SignificanceBridge := by
  simp [AdiabaticHolonomyCalculationModel.Setup,
    AdiabaticHolonomyCalculationModel.HolonomyCalculation,
    AdiabaticHolonomyCalculationModel.SignificanceBridge,
    calculationWithoutSignificanceModel, selectedModel, modelAt,
    calculationWithoutSignificance, trivialCurvatureRepresentation,
    RepresentationContext.InvariantQuantity,
    RepresentationContext.RepresentativesShareRedundancyOrbitAt]

def curvatureWithoutDurationIndependence :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := ()
  curvatureRepresentation := trivialCurvatureRepresentation
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => True
  curvatureObtainedFromLocalConnection := fun _ _ _ => True
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => False
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => True

def curvatureWithoutDurationIndependenceModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  curvatureWithoutDurationIndependence.selectedModel

theorem curvature_invariant_does_not_supply_duration_independence :
    (curvatureWithoutDurationIndependenceModel.curvatureRepresentation
        |>.InvariantQuantity ()) /\
      (curvatureWithoutDurationIndependenceModel
        |>.cycleInvariantObtainedFromCurvature () () () () ()) /\
      Not curvatureWithoutDurationIndependenceModel.HolonomyCalculation := by
  simp [AdiabaticHolonomyCalculationModel.HolonomyCalculation,
    curvatureWithoutDurationIndependenceModel, selectedModel, modelAt,
    curvatureWithoutDurationIndependence, trivialCurvatureRepresentation,
    RepresentationContext.InvariantQuantity,
    RepresentationContext.RepresentativesShareRedundancyOrbitAt]

def invariantAcrossSeparateOrbits :
    RepresentationContext Bool Unit Unit Bool where
  represents := fun _ _ => True
  relatedByRedundancy := fun first second => first = second
  valueAt := fun _ representative => representative

theorem curvature_invariance_without_one_orbit_is_not_physical_value :
    invariantAcrossSeparateOrbits.InvariantQuantity () /\
      (¬ (invariantAcrossSeparateOrbits
        |>.RepresentativesShareRedundancyOrbitAt ())) /\
      ¬invariantAcrossSeparateOrbits.ValueIsPhysicalAt () () := by
  constructor
  · intro first second related
    exact congrArg id related
  constructor
  · intro oneOrbit
    have related := oneOrbit false true trivial trivial
    cases related
  · intro physical
    have equal := physical.2 false true trivial trivial
    cases equal

def emptyCurvatureRepresentation :
    RepresentationContext Unit Unit Unit Unit where
  represents := fun _ _ => False
  relatedByRedundancy := fun _ _ => True
  valueAt := fun _ _ => ()

theorem invariance_and_orbit_can_be_vacuous_without_a_representative :
    emptyCurvatureRepresentation.InvariantQuantity () /\
      emptyCurvatureRepresentation.RepresentativesShareRedundancyOrbitAt () /\
      emptyCurvatureRepresentation.RepresentativeValueAgreementAt () () /\
      ¬emptyCurvatureRepresentation.ValueIsPhysicalAt () () := by
  simp [RepresentationContext.InvariantQuantity,
    RepresentationContext.RepresentativesShareRedundancyOrbitAt,
    RepresentationContext.RepresentativeValueAgreementAt,
    RepresentationContext.ValueIsPhysicalAt,
    RepresentationContext.HasRepresentativeAt, emptyCurvatureRepresentation]

def vacuousSignificanceBridgeWithoutSetup :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := ()
  curvatureRepresentation := trivialCurvatureRepresentation
  familyDependsOnParameters := fun _ _ => False
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => False
  curvatureObtainedFromLocalConnection := fun _ _ _ => True
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => True
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => False

def vacuousSignificanceBridgeWithoutSetupModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  vacuousSignificanceBridgeWithoutSetup.selectedModel

theorem implication_valued_significance_bridge_without_setup_is_not_applicable :
    vacuousSignificanceBridgeWithoutSetupModel.SignificanceBridge /\
      (¬vacuousSignificanceBridgeWithoutSetupModel.Setup) /\
      (¬vacuousSignificanceBridgeWithoutSetup.RouteApplicableAt
        vacuousSignificanceBridgeWithoutSetupModel) /\
      ¬vacuousSignificanceBridgeWithoutSetup.EstablishedAdiabaticHolonomyAt
        vacuousSignificanceBridgeWithoutSetupModel := by
  simp [AdiabaticHolonomyCalculationModel.SignificanceBridge,
    AdiabaticHolonomyCalculationModel.Setup,
    AdiabaticHolonomyCalculationModel.TechnicalRouteApplicable,
    AdiabaticHolonomyCalculationModel.NonvacuousAdiabaticHolonomyAt,
    RouteApplicableAt,
    SelectedAdiabaticHolonomySemanticsAt, EstablishedAdiabaticHolonomyAt,
    vacuousSignificanceBridgeWithoutSetupModel, selectedModel, modelAt,
    vacuousSignificanceBridgeWithoutSetup]

theorem implication_valued_significance_bridge_without_setup_is_not_directly_nonvacuous :
    vacuousSignificanceBridgeWithoutSetupModel.SignificanceBridge /\
      ¬vacuousSignificanceBridgeWithoutSetupModel.NonvacuousAdiabaticHolonomyAt := by
  constructor
  · exact
      implication_valued_significance_bridge_without_setup_is_not_applicable.1
  · intro direct
    simpa [vacuousSignificanceBridgeWithoutSetupModel, selectedModel,
      modelAt, vacuousSignificanceBridgeWithoutSetup] using direct.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedTechnicalContext :
    AdiabaticHolonomyContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedInvariant := ()
  selectedCurvature := ()
  selectedSignificance := ()
  selectedRepresentative := ()
  curvatureRepresentation := trivialCurvatureRepresentation
  familyDependsOnParameters := fun _ _ => True
  cycleLiesInParameterSpace := fun _ _ => True
  cycleIsClosed := fun _ => True
  cycleIsSlowEnough := fun _ _ => True
  localContinuationDefined := fun _ _ _ => True
  localConnectionConventionDependent := fun _ _ => True
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => True
  curvatureObtainedFromLocalConnection := fun _ _ _ => True
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => True
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => True

def completedTechnicalModel :
    AdiabaticHolonomyCalculationModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  completedTechnicalContext.selectedModel

theorem completedTechnicalResult :
    completedTechnicalContext.EstablishedAdiabaticHolonomyAt
      completedTechnicalModel := by
  apply completedTechnicalContext.applicable_route_establishes_adiabatic_holonomy
  apply
    completedTechnicalContext
      |>.setup_calculation_and_bridge_make_holonomy_route_applicable
  · rfl
  · simp [AdiabaticHolonomyCalculationModel.Setup,
      completedTechnicalModel, selectedModel, modelAt,
      completedTechnicalContext,
      trivialCurvatureRepresentation]
  · simp [AdiabaticHolonomyCalculationModel.HolonomyCalculation,
      completedTechnicalModel, selectedModel, modelAt,
      completedTechnicalContext,
      trivialCurvatureRepresentation,
      RepresentationContext.InvariantQuantity,
      RepresentationContext.RepresentativesShareRedundancyOrbitAt]
  · simp [AdiabaticHolonomyCalculationModel.SignificanceBridge,
      completedTechnicalModel, selectedModel, modelAt,
      completedTechnicalContext]

/--
A completed holonomy and its ordinary structural explanation do not reconstruct
which paper-local derivation produced them.
-/
theorem
    completed_holonomy_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedTechnicalContext.EstablishedAdiabaticHolonomyAt
        completedTechnicalModel /\
      completedTechnicalContext.DirectStructuralAdiabaticHolonomyExplanationAt
        completedTechnicalModel /\
        ¬(completedTechnicalContext
          |>.DirectSourceStructuralAdiabaticHolonomyExplanationAt
            completedTechnicalModel () (fun _ : Unit => False)) := by
  have established := completedTechnicalResult
  have route :=
    completedTechnicalContext
      |>.established_holonomy_exposes_complete_route established
  have ordinary :
      completedTechnicalContext.DirectStructuralAdiabaticHolonomyExplanationAt
        completedTechnicalModel :=
    completedTechnicalContext
      |>.applicable_route_realizes_structural_adiabatic_holonomy_explanation
        route
  have noSourceExplanation :
      ¬(completedTechnicalContext
        |>.DirectSourceStructuralAdiabaticHolonomyExplanationAt
          completedTechnicalModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      completedTechnicalContext
        |>.source_structural_adiabatic_holonomy_explanation_exposes_derivation
          explanation
  exact ⟨established, ordinary, noSourceExplanation⟩

def theoryRejectsEstablishedHolonomy :
    AdiabaticHolonomyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesHolonomyModel := fun _ _ => True
  holonomyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedAdiabaticHolonomy => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_holonomy_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedAdiabaticHolonomyAt
        completedTechnicalModel /\
      ¬completedTechnicalContext.TheoryModelGroundingAt
        theoryRejectsEstablishedHolonomy .selected .selected
          completedTechnicalModel := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have modelConclusion :
      (completedTechnicalContext.toTheoryModelContext
        theoryRejectsEstablishedHolonomy).modelEntails
          completedTechnicalModel .establishedAdiabaticHolonomy () :=
    completedTechnicalResult
  have transferred :=
    grounding.1.2
      AdiabaticHolonomyClaim.establishedAdiabaticHolonomy
      modelConclusion
  exact transferred.2

def allHolonomyClaimsDeclaredTrue :
    AdiabaticHolonomyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesHolonomyModel := fun _ _ => True
  holonomyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_without_adiabatic_holonomy_setup_cannot_ground_model :
    openCycle.SelectedAdiabaticHolonomySemanticsAt openCycleModel /\
      ¬openCycle.TheoryModelGroundingAt
        allHolonomyClaimsDeclaredTrue .selected .selected openCycleModel := by
  constructor
  · rfl
  · intro grounding
    exact
      slow_local_continuation_does_not_supply_closed_cycle.2.2
        (openCycle.theory_model_grounding_exposes_selected_setup grounding).2

def allHolonomyClaimsDeclaredTrueForIncompleteCurvature :
    AdiabaticHolonomyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Bool Bool where
  theoryUsesHolonomyModel := fun _ _ => True
  holonomyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutHolonomyRoute :
    connectionWithoutCurvature.TheoryModelGroundingAt
      allHolonomyClaimsDeclaredTrueForIncompleteCurvature
        .selected .selected connectionWithoutCurvatureModel := by
  apply
    connectionWithoutCurvature.theory_model_inputs_establish_grounding
      allHolonomyClaimsDeclaredTrueForIncompleteCurvature
        .selected .selected connectionWithoutCurvatureModel
  · exact ⟨rfl, connection_invariant_does_not_supply_curvature_route.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_holonomy_route :
    connectionWithoutCurvature.TheoryModelGroundingAt
        allHolonomyClaimsDeclaredTrueForIncompleteCurvature
          .selected .selected connectionWithoutCurvatureModel /\
      ¬connectionWithoutCurvature.RouteApplicableAt
        connectionWithoutCurvatureModel :=
  ⟨declaredClaimsGroundingWithoutHolonomyRoute,
    fun route =>
      connection_invariant_does_not_supply_curvature_route.2.2
        route.2.2.1⟩

theorem inhabited_adiabatic_holonomy_setup_can_be_grounded_without_outputs :
    connectionWithoutCurvature.SelectedAdiabaticHolonomySetupAt
        connectionWithoutCurvatureModel /\
      connectionWithoutCurvature.TheoryModelGroundingAt
          allHolonomyClaimsDeclaredTrueForIncompleteCurvature
            .selected .selected connectionWithoutCurvatureModel /\
        ¬connectionWithoutCurvature.RouteApplicableAt
            connectionWithoutCurvatureModel /\
          ¬connectionWithoutCurvatureModel.NonvacuousAdiabaticHolonomyAt := by
  refine
    ⟨⟨rfl, connection_invariant_does_not_supply_curvature_route.1⟩,
      declaredClaimsGroundingWithoutHolonomyRoute,
      theory_model_grounding_does_not_supply_holonomy_route.2, ?_⟩
  intro direct
  rcases direct with
    ⟨_parameterDependence, _cycleDomain, _cycleClosure, _adiabaticity,
      _localContinuation, _represented, _connectionConvention,
      _connectionInvariant, curvatureConstruction, _curvatureInvariant,
      _oneOrbit, _curvatureInvariantRoute, _durationIndependence,
      _significance, _physicalCurvature⟩
  exact curvatureConstruction

theorem theory_and_world_holonomy_claims_do_not_reconstruct_technical_route :
    let semantic :=
      openCycle.toTheoryModelContext allHolonomyClaimsDeclaredTrue
    let theory :=
      adiabaticHolonomyTheoryAt TestTheory.selected openCycleModel
    let world :=
      adiabaticHolonomyWorldAt TestWorld.selected openCycleModel
    (forall claim,
      semantic.theoryEntails theory claim () /\
        semantic.trueIn world claim ()) /\
      ¬openCycle.EstablishedAdiabaticHolonomyAt openCycleModel := by
  dsimp
  constructor
  · intro claim
    cases claim <;> exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact established.2.2.2.1

end Countermodels

namespace ModelSensitivity

def retainedRepresentation :
    RepresentationContext Bool Bool Bool Bool where
  represents := fun _ _ => False
  relatedByRedundancy := fun _ _ => False
  valueAt := fun _ _ => false

def retainedContext :
    AdiabaticHolonomyContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedFamily := false
  selectedParameterSpace := false
  selectedCycle := false
  selectedSector := false
  selectedInvariant := false
  selectedCurvature := false
  selectedSignificance := false
  selectedRepresentative := false
  curvatureRepresentation := retainedRepresentation
  familyDependsOnParameters := fun _ _ => False
  cycleLiesInParameterSpace := fun _ _ => False
  cycleIsClosed := fun _ => False
  cycleIsSlowEnough := fun _ _ => False
  localContinuationDefined := fun _ _ _ => False
  localConnectionConventionDependent := fun _ _ => False
  cycleInvariantObtainedFromConnection := fun _ _ _ _ => False
  curvatureObtainedFromLocalConnection := fun _ _ _ => False
  cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => False
  cycleInvariantIndependentOfTraversalDuration := fun _ _ => False
  invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => False

def retainedModel :
    AdiabaticHolonomyCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  retainedContext.selectedModel

def changedFamily := { retainedModel with family := true }
def changedParameterSpace := { retainedModel with parameterSpace := true }
def changedCycle := { retainedModel with cycle := true }
def changedSector := { retainedModel with sector := true }
def changedInvariant := { retainedModel with invariant := true }
def changedCurvature := { retainedModel with curvature := true }
def changedSignificance := { retainedModel with significance := true }
def changedRepresentative := { retainedModel with representative := true }

def changedRepresentationMap :=
  { retainedModel with
      curvatureRepresentation :=
        { retainedRepresentation with represents := fun _ _ => True } }

def changedRedundancyRelation :=
  { retainedModel with
      curvatureRepresentation :=
        { retainedRepresentation with
            relatedByRedundancy := fun _ _ => True } }

def changedCurvatureValueMap :=
  { retainedModel with
      curvatureRepresentation :=
        { retainedRepresentation with valueAt := fun _ _ => true } }

def changedParameterDependence :=
  { retainedModel with familyDependsOnParameters := fun _ _ => True }

def changedCycleDomain :=
  { retainedModel with cycleLiesInParameterSpace := fun _ _ => True }

def changedCycleClosure :=
  { retainedModel with cycleIsClosed := fun _ => True }

def changedAdiabaticity :=
  { retainedModel with cycleIsSlowEnough := fun _ _ => True }

def changedLocalContinuation :=
  { retainedModel with localContinuationDefined := fun _ _ _ => True }

def changedConnectionConventionDependence :=
  { retainedModel with
      localConnectionConventionDependent := fun _ _ => True }

def changedConnectionInvariantRoute :=
  { retainedModel with
      cycleInvariantObtainedFromConnection := fun _ _ _ _ => True }

def changedCurvatureConstruction :=
  { retainedModel with
      curvatureObtainedFromLocalConnection := fun _ _ _ => True }

def changedCurvatureInvariantRoute :=
  { retainedModel with
      cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => True }

def changedDurationIndependence :=
  { retainedModel with
      cycleInvariantIndependentOfTraversalDuration := fun _ _ => True }

def changedPaperSignificance :=
  { retainedModel with
      invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => True }

theorem all_eight_selected_holonomy_indices_are_observable :
    retainedContext.SelectedAdiabaticHolonomySemanticsAt retainedModel /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedFamily) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedParameterSpace) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt changedCycle) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt changedSector) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedInvariant) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedCurvature) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedSignificance) /\
      ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedRepresentative := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed := congrArg AdiabaticHolonomyCalculationModel.family selected
    simp [changedFamily, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed :=
      congrArg AdiabaticHolonomyCalculationModel.parameterSpace selected
    simp [changedParameterSpace, retainedModel, retainedContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed := congrArg AdiabaticHolonomyCalculationModel.cycle selected
    simp [changedCycle, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed := congrArg AdiabaticHolonomyCalculationModel.sector selected
    simp [changedSector, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed :=
      congrArg AdiabaticHolonomyCalculationModel.invariant selected
    simp [changedInvariant, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed :=
      congrArg AdiabaticHolonomyCalculationModel.curvature selected
    simp [changedCurvature, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed :=
      congrArg AdiabaticHolonomyCalculationModel.significance selected
    simp [changedSignificance, retainedModel, retainedContext, selectedModel,
      modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticHolonomySemanticsAt at selected
    have changed :=
      congrArg AdiabaticHolonomyCalculationModel.representative selected
    simp [changedRepresentative, retainedModel, retainedContext,
      selectedModel, modelAt] at changed

theorem representation_map_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedRepresentationMap := by
  intro selected
  have representationEquality :=
    congrArg AdiabaticHolonomyCalculationModel.curvatureRepresentation
      selected
  have functionEquality :=
    congrArg RepresentationContext.represents representationEquality
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem redundancy_relation_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedRedundancyRelation := by
  intro selected
  have representationEquality :=
    congrArg AdiabaticHolonomyCalculationModel.curvatureRepresentation
      selected
  have functionEquality :=
    congrArg RepresentationContext.relatedByRedundancy
      representationEquality
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem curvature_value_map_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedCurvatureValueMap := by
  intro selected
  have representationEquality :=
    congrArg AdiabaticHolonomyCalculationModel.curvatureRepresentation
      selected
  have functionEquality :=
    congrArg RepresentationContext.valueAt representationEquality
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  cases pointEquality

theorem representation_components_are_retained :
    (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedRepresentationMap) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedRedundancyRelation) /\
      ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedCurvatureValueMap :=
  ⟨representation_map_is_retained,
    redundancy_relation_is_retained,
    curvature_value_map_is_retained⟩

theorem parameter_dependence_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedParameterDependence := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticHolonomyCalculationModel.familyDependsOnParameters
      selected
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem cycle_domain_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedCycleDomain := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticHolonomyCalculationModel.cycleLiesInParameterSpace
      selected
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem cycle_closure_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedCycleClosure := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticHolonomyCalculationModel.cycleIsClosed selected
  have pointEquality := congrFun functionEquality false
  exact Eq.mp pointEquality trivial

theorem adiabaticity_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedAdiabaticity := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticHolonomyCalculationModel.cycleIsSlowEnough selected
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem local_continuation_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedLocalContinuation := by
  intro selected
  have functionEquality :=
    congrArg AdiabaticHolonomyCalculationModel.localContinuationDefined
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mp pointEquality trivial

theorem connection_convention_dependence_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedConnectionConventionDependence := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.localConnectionConventionDependent
      selected
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem connection_invariant_route_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedConnectionInvariantRoute := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.cycleInvariantObtainedFromConnection
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun functionEquality false)
      false) false) false
  exact Eq.mp pointEquality trivial

theorem curvature_construction_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedCurvatureConstruction := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.curvatureObtainedFromLocalConnection
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mp pointEquality trivial

theorem curvature_invariant_route_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedCurvatureInvariantRoute := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.cycleInvariantObtainedFromCurvature
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun (congrFun functionEquality
      false) false) false) false) false
  exact Eq.mp pointEquality trivial

theorem duration_independence_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedDurationIndependence := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.cycleInvariantIndependentOfTraversalDuration
      selected
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mp pointEquality trivial

theorem paper_significance_is_retained :
    ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
      changedPaperSignificance := by
  intro selected
  have functionEquality :=
    congrArg
      AdiabaticHolonomyCalculationModel.invariantHasPaperSpecificSignificance
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun (congrFun functionEquality
      false) false) false) false) false
  exact Eq.mp pointEquality trivial

theorem route_relation_components_are_retained :
    (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedParameterDependence) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedCycleDomain) /\
        (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedCycleClosure) /\
          (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
            changedAdiabaticity) /\
            (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
              changedLocalContinuation) /\
              (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                changedConnectionConventionDependence) /\
                (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                  changedConnectionInvariantRoute) /\
                  (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                    changedCurvatureConstruction) /\
                    (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                      changedCurvatureInvariantRoute) /\
                      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                        changedDurationIndependence) /\
                        ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                          changedPaperSignificance :=
  ⟨parameter_dependence_is_retained,
    cycle_domain_is_retained,
    cycle_closure_is_retained,
    adiabaticity_is_retained,
    local_continuation_is_retained,
    connection_convention_dependence_is_retained,
    connection_invariant_route_is_retained,
    curvature_construction_is_retained,
    curvature_invariant_route_is_retained,
    duration_independence_is_retained,
    paper_significance_is_retained⟩

theorem all_twenty_two_model_components_are_observable :
    (retainedContext.SelectedAdiabaticHolonomySemanticsAt retainedModel /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedFamily) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedParameterSpace) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt changedCycle) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt changedSector) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedInvariant) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedCurvature) /\
      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedSignificance) /\
      ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
        changedRepresentative) /\
      ((¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedRepresentationMap) /\
        (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedRedundancyRelation) /\
        ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedCurvatureValueMap) /\
      ((¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedParameterDependence) /\
        (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
          changedCycleDomain) /\
          (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
            changedCycleClosure) /\
            (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
              changedAdiabaticity) /\
              (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                changedLocalContinuation) /\
                (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                  changedConnectionConventionDependence) /\
                  (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                    changedConnectionInvariantRoute) /\
                    (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                      changedCurvatureConstruction) /\
                      (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                        changedCurvatureInvariantRoute) /\
                        (¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                          changedDurationIndependence) /\
                          ¬retainedContext.SelectedAdiabaticHolonomySemanticsAt
                            changedPaperSignificance) :=
  ⟨all_eight_selected_holonomy_indices_are_observable,
    representation_components_are_retained,
    route_relation_components_are_retained⟩

/--
The direct witness uses two genuine representatives of the selected sector and
a third nonrepresentative value. This makes both representative independence
and the selected-representative field semantically testable.
-/
inductive DirectRepresentative where
  | selected
  | alternate
  | changed
deriving DecidableEq, Repr

def directRepresentation :
    RepresentationContext DirectRepresentative Bool Bool Bool where
  represents := fun representative sector =>
    sector = false /\
      (representative = .selected \/
        representative = .alternate)
  relatedByRedundancy := fun first second =>
    (first = .selected \/ first = .alternate) /\
      (second = .selected \/ second = .alternate)
  valueAt := fun curvature representative =>
    match curvature, representative with
    | false, .selected => false
    | false, .alternate => false
    | false, .changed => true
    | true, _ => true

def directContext :
    AdiabaticHolonomyContext
      Bool Bool Bool Bool Bool Bool Bool DirectRepresentative Bool where
  selectedFamily := false
  selectedParameterSpace := false
  selectedCycle := false
  selectedSector := false
  selectedInvariant := false
  selectedCurvature := false
  selectedSignificance := false
  selectedRepresentative := .selected
  curvatureRepresentation := directRepresentation
  familyDependsOnParameters := fun family parameterSpace =>
    family = false /\ parameterSpace = false
  cycleLiesInParameterSpace := fun cycle parameterSpace =>
    cycle = false /\ parameterSpace = false
  cycleIsClosed := fun cycle => cycle = false
  cycleIsSlowEnough := fun family cycle =>
    family = false /\ cycle = false
  localContinuationDefined := fun family sector cycle =>
    family = false /\ sector = false /\ cycle = false
  localConnectionConventionDependent := fun family sector =>
    family = false /\ sector = false
  cycleInvariantObtainedFromConnection :=
    fun family sector cycle invariant =>
      family = false /\ sector = false /\ cycle = false /\
        invariant = false
  curvatureObtainedFromLocalConnection := fun family sector curvature =>
    family = false /\ sector = false /\ curvature = false
  cycleInvariantObtainedFromCurvature :=
    fun family sector cycle curvature invariant =>
      family = false /\ sector = false /\ cycle = false /\
        curvature = false /\ invariant = false
  cycleInvariantIndependentOfTraversalDuration := fun invariant cycle =>
    invariant = false /\ cycle = false
  invariantHasPaperSpecificSignificance :=
    fun family sector cycle invariant significance =>
      family = false /\ sector = false /\ cycle = false /\
        invariant = false /\ significance = false

def directModel :
    AdiabaticHolonomyCalculationModel
      Bool Bool Bool Bool Bool Bool Bool DirectRepresentative Bool :=
  directContext.selectedModel

theorem direct_representation_has_selected_representative :
    directRepresentation.represents .selected false := by
  simp [directRepresentation]

theorem direct_representation_has_invariant_curvature :
    directRepresentation.InvariantQuantity false := by
  intro first second related
  rcases related with ⟨firstAllowed, secondAllowed⟩
  rcases firstAllowed with rfl | rfl <;>
    rcases secondAllowed with rfl | rfl <;>
      rfl

theorem direct_representatives_share_one_orbit :
    directRepresentation.RepresentativesShareRedundancyOrbitAt false := by
  intro first second firstRepresents secondRepresents
  exact ⟨firstRepresents.2, secondRepresents.2⟩

theorem direct_curvature_value_is_physical :
    directRepresentation.ValueIsPhysicalAt false false :=
  invariant_quantity_is_representation_independent_at
    directRepresentation false false
    ⟨.selected, direct_representation_has_selected_representative⟩
    direct_representation_has_invariant_curvature
    direct_representatives_share_one_orbit

theorem direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy :
    directModel.NonvacuousAdiabaticHolonomyAt := by
  exact
    ⟨by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by
        simpa [directModel, directContext, selectedModel, modelAt]
          using direct_representation_has_selected_representative,
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by
        simpa [directModel, directContext, selectedModel, modelAt]
          using direct_representation_has_invariant_curvature,
      by
        simpa [directModel, directContext, selectedModel, modelAt]
          using direct_representatives_share_one_orbit,
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by simp [directModel, directContext, selectedModel, modelAt],
      by
        simpa [directModel, directContext, selectedModel, modelAt]
          using direct_curvature_value_is_physical⟩

inductive DirectAdiabaticHolonomyIndex where
  | family
  | parameterSpace
  | cycle
  | sector
  | invariant
  | curvature
  | significance
  | representative
deriving DecidableEq, Repr

def modelWithChangedDirectHolonomyIndex
    (index : DirectAdiabaticHolonomyIndex) :
    AdiabaticHolonomyCalculationModel
      Bool Bool Bool Bool Bool Bool Bool DirectRepresentative Bool :=
  match index with
  | .family => { directModel with family := true }
  | .parameterSpace => { directModel with parameterSpace := true }
  | .cycle => { directModel with cycle := true }
  | .sector => { directModel with sector := true }
  | .invariant => { directModel with invariant := true }
  | .curvature => { directModel with curvature := true }
  | .significance => { directModel with significance := true }
  | .representative => { directModel with representative := .changed }

inductive DirectAdiabaticHolonomyComponent where
  | representationMap
  | redundancyRelation
  | curvatureValueMap
  | parameterDependence
  | cycleDomain
  | cycleClosure
  | adiabaticity
  | localContinuation
  | connectionConventionDependence
  | connectionInvariantRoute
  | curvatureConstruction
  | curvatureInvariantRoute
  | durationIndependence
  | paperSignificance
deriving DecidableEq, Repr

def changedDirectValueAt
    (curvature : Bool) (representative : DirectRepresentative) : Bool :=
  match curvature, representative with
  | false, .selected => false
  | false, .alternate => true
  | false, .changed => true
  | true, _ => true

def modelWithChangedDirectHolonomyComponent
    (component : DirectAdiabaticHolonomyComponent) :
    AdiabaticHolonomyCalculationModel
      Bool Bool Bool Bool Bool Bool Bool DirectRepresentative Bool :=
  match component with
  | .representationMap =>
      { directModel with
          curvatureRepresentation :=
            { directRepresentation with represents := fun _ _ => False } }
  | .redundancyRelation =>
      { directModel with
          curvatureRepresentation :=
            { directRepresentation with
                relatedByRedundancy := fun _ _ => False } }
  | .curvatureValueMap =>
      { directModel with
          curvatureRepresentation :=
            { directRepresentation with valueAt := changedDirectValueAt } }
  | .parameterDependence =>
      { directModel with familyDependsOnParameters := fun _ _ => False }
  | .cycleDomain =>
      { directModel with cycleLiesInParameterSpace := fun _ _ => False }
  | .cycleClosure =>
      { directModel with cycleIsClosed := fun _ => False }
  | .adiabaticity =>
      { directModel with cycleIsSlowEnough := fun _ _ => False }
  | .localContinuation =>
      { directModel with localContinuationDefined := fun _ _ _ => False }
  | .connectionConventionDependence =>
      { directModel with
          localConnectionConventionDependent := fun _ _ => False }
  | .connectionInvariantRoute =>
      { directModel with
          cycleInvariantObtainedFromConnection := fun _ _ _ _ => False }
  | .curvatureConstruction =>
      { directModel with
          curvatureObtainedFromLocalConnection := fun _ _ _ => False }
  | .curvatureInvariantRoute =>
      { directModel with
          cycleInvariantObtainedFromCurvature := fun _ _ _ _ _ => False }
  | .durationIndependence =>
      { directModel with
          cycleInvariantIndependentOfTraversalDuration := fun _ _ => False }
  | .paperSignificance =>
      { directModel with
          invariantHasPaperSpecificSignificance := fun _ _ _ _ _ => False }

theorem every_selected_holonomy_index_directly_changes_nonvacuous_holonomy :
    ∀ index : DirectAdiabaticHolonomyIndex,
      directModel.NonvacuousAdiabaticHolonomyAt /\
        ¬(modelWithChangedDirectHolonomyIndex index
          |>.NonvacuousAdiabaticHolonomyAt) := by
  intro index
  constructor
  · exact direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy
  · cases index <;>
      simp [
        AdiabaticHolonomyCalculationModel.NonvacuousAdiabaticHolonomyAt,
        modelWithChangedDirectHolonomyIndex, directModel, directContext,
        selectedModel, modelAt, directRepresentation]

theorem every_retained_holonomy_component_directly_changes_nonvacuous_holonomy :
    ∀ component : DirectAdiabaticHolonomyComponent,
      directModel.NonvacuousAdiabaticHolonomyAt /\
        ¬(modelWithChangedDirectHolonomyComponent component
          |>.NonvacuousAdiabaticHolonomyAt) := by
  intro component
  constructor
  · exact direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy
  · cases component <;>
      simp [
        AdiabaticHolonomyCalculationModel.NonvacuousAdiabaticHolonomyAt,
        modelWithChangedDirectHolonomyComponent, directModel, directContext,
        selectedModel, modelAt, directRepresentation, changedDirectValueAt,
        RepresentationContext.InvariantQuantity,
        RepresentationContext.RepresentativesShareRedundancyOrbitAt,
        RepresentationContext.ValueIsPhysicalAt,
        RepresentationContext.HasRepresentativeAt,
        RepresentationContext.RepresentativeValueAgreementAt]
    exact ⟨.alternate, fun _ => rfl⟩

theorem all_twenty_two_holonomy_model_components_directly_change_nonvacuous_holonomy :
    directModel.NonvacuousAdiabaticHolonomyAt /\
      (∀ index : DirectAdiabaticHolonomyIndex,
        ¬(modelWithChangedDirectHolonomyIndex index
          |>.NonvacuousAdiabaticHolonomyAt)) /\
        ∀ component : DirectAdiabaticHolonomyComponent,
          ¬(modelWithChangedDirectHolonomyComponent component
            |>.NonvacuousAdiabaticHolonomyAt) := by
  constructor
  · exact direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy
  constructor
  · intro index
    exact
      (every_selected_holonomy_index_directly_changes_nonvacuous_holonomy
        index).2
  · intro component
    exact
      (every_retained_holonomy_component_directly_changes_nonvacuous_holonomy
        component).2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalHolonomySource where
  | berry1984QuantumAdiabaticPhase
  | hannay1985ClassicalActionAngleHolonomy
deriving DecidableEq, Repr

inductive PhysicalHolonomySystem where
  | isolatedTwoLevelQuantumDegeneracy
  | magneticSpinEigenstate
  | integrableClassicalActionAngleSystem
  | quadraticPhasePlaneOscillator
  | slowlyRotatedPlanarHoop
  | drivenSymmetricTop
deriving DecidableEq, Repr

inductive PhysicalHolonomyInvariant where
  | quantumGeometricPhaseFactor
  | classicalExcessAngle
deriving DecidableEq, Repr

inductive PhysicalHolonomyBranch where
  | upperTwoLevelEigenstate
  | lowerTwoLevelEigenstate
  | halfIntegerSpinEigenstate
  | integerSpinEigenstate
  | averagedClassicalActionAngle
  | quadraticOscillatorEllipse
  | circularRotatingHoop
  | symmetricTopSolidAngle
deriving DecidableEq, Repr

inductive PhysicalHolonomySourceBridge where
  | berryAdiabaticTransportSeparatesDynamicalAndGeometricPhases
  | berryLocalEigenstateConnectionIsGaugeDependent
  | berryCurvatureAndClosedPhaseFactorAreGaugeIndependent
  | berryIsolatedHermitianDegeneracyHasCodimensionThree
  | berryRealHamiltonianDegeneracyHasCodimensionTwo
  | berryUpperAndLowerMonopoleChargesHaveOppositeSigns
  | berryRealEncirclingCircuitHasNegativePhaseFactor
  | berryHalfIntegerAndIntegerSpinsHaveDifferentSigns
  | hannayIntegrabilityProvidesActionAngleCoordinates
  | hannayLiouvilleAveragingPreservesTheSelectedAction
  | hannayAngleShiftContainsDynamicalAndGeometricalTerms
  | hannayQuadraticEllipseRetainsAxisRatioAndReciprocal
  | hannayCircularHoopLosesOneRelativeRevolution
  | hannayDrivenTopAngleEqualsItsEnclosedSolidAngle
  | hannaySemiclassicalBerryRelationIsOnlySuggestedInSource
deriving DecidableEq, Repr

inductive PhysicalHolonomyInterpretiveClaim where
  | selectedSourceHolonomyIsEstablished
  | gaugeDependentLocalConnectionIsItselfObservable
  | closedGeometricPhaseChangesWithTraversalDuration
  | globallySmoothEigenstateExistsAroundEnclosedDegeneracy
  | isolatedComplexHermitianDegeneracyHasCodimensionTwo
  | upperAndLowerTwoLevelBranchesHaveEqualMonopoleCharge
  | halfIntegerAndIntegerSpinCircuitsHaveIdenticalPhaseFactors
  | hannayActionAngleHolonomyAppliesToGenericChaoticMotion
  | classicalExcessAngleEqualsTheUnmodifiedBerryPhase
  | hannayPaperDerivesSemiclassicalBerryDerivativeRelation
  | closedParameterLoopWithoutCurvatureCalculationProvesHolonomy
deriving DecidableEq, Repr

structure PhysicalHolonomyReadout where
  source : PhysicalHolonomySource
  system : PhysicalHolonomySystem
  invariant : PhysicalHolonomyInvariant
  branch : PhysicalHolonomyBranch
  parameterDimension : Nat
  degeneracyCodimension : Nat
  realHamiltonianDegeneracyCodimension : Nat
  degreesOfFreedom : Nat
  cycleDuration : ℚ
  alternativeCycleDuration : ℚ
  adiabaticEnergyGap : ℚ
  hamiltonianX : ℚ
  hamiltonianY : ℚ
  hamiltonianZ : ℚ
  degeneracyRadius : ℚ
  upperEigenenergy : ℚ
  lowerEigenenergy : ℚ
  upperCurvatureVectorCoefficient : ℚ
  lowerCurvatureVectorCoefficient : ℚ
  selectedCurvatureCoefficient : ℚ
  representativeConnection : ℚ
  gaugeRelatedConnection : ℚ
  gaugeDerivative : ℚ
  gaugeChangeAroundClosedCycle : ℚ
  solidAngleOverPi : ℚ
  alternativeSurfaceSolidAngleOverPi : ℚ
  geometricInvariantOverPi : ℚ
  alternativeDurationGeometricInvariantOverPi : ℚ
  alternativeSurfaceGeometricInvariantOverPi : ℚ
  dynamicalInvariantOverPi : ℚ
  alternativeDurationDynamicalInvariantOverPi : ℚ
  totalInvariantOverPi : ℚ
  alternativeDurationTotalInvariantOverPi : ℚ
  encirclingPhaseFactor : ℚ
  nonencirclingPhaseFactor : ℚ
  spinProjection : ℚ
  magneticFieldMagnitude : ℚ
  gyromagneticCoefficient : ℚ
  reducedPlanckConstant : ℚ
  spinEnergy : ℚ
  actionValue : ℚ
  initialActionValue : ℚ
  finalActionValue : ℚ
  phasePlaneAreaOverPi : ℚ
  angularFrequency : ℚ
  twicePiTimesTraversalFrequency : ℚ
  classicalConnectionCurl : ℚ
  ellipseAxisRatio : ℚ
  inverseEllipseAxisRatio : ℚ
  normalizedHoopAreaFactor : ℚ
  extraAngleOverPi : ℚ
  classicalTopSolidAngleOverPi : ℚ
  parameterCycleClosed : Bool
  adiabaticApproximationValid : Bool
  localContinuationAvailable : Bool
  localConnectionDependsOnConvention : Bool
  curvatureGaugeInvariant : Bool
  connectionAndCurvatureRoutesAgree : Bool
  geometricInvariantIndependentOfDuration : Bool
  observableSignificanceBridgeEstablished : Bool
  degeneracyExcludedFromSelectedCycle : Bool
  globallySmoothEigenstateOnEnclosingDomain : Bool
  closedPhaseFactorGaugeInvariant : Bool
  geometricAngleOnlyDefinedModuloTwoPi : Bool
  hermitianTwoLevelReductionEstablished : Bool
  realHamiltonianCircuitEnclosesDegeneracy : Bool
  spinMonopoleCalculationEstablished : Bool
  halfIntegerSpinSelected : Bool
  fermionicSignChangeEstablished : Bool
  integrableBoundClassicalMotion : Bool
  actionAngleCoordinatesExist : Bool
  liouvilleAngleAverageConservesAction : Bool
  separatrixCrossingAvoided : Bool
  initialClassicalAngleIndependenceEstablished : Bool
  separateClassicalCurvatureCalculationEstablished : Bool
  quadraticOscillatorHasEllipticContours : Bool
  rotatingHoopCompletesOneRevolution : Bool
  circularHoopGeometrySelected : Bool
  drivenTopAxisClosesSolidAngleCircuit : Bool
  drivenTopAxialAngularVelocityExactlyInvariant : Bool
  genericChaoticSystemCovered : Bool
  semiclassicalDerivativeRelationSuggested : Bool
  semiclassicalDerivativeRelationProvedInPaper : Bool
  classicalAngleIdentifiedWithUndifferentiatedQuantumPhase : Bool

def physicalBerry1984UpperTwoLevelReadout : PhysicalHolonomyReadout where
  source := .berry1984QuantumAdiabaticPhase
  system := .isolatedTwoLevelQuantumDegeneracy
  invariant := .quantumGeometricPhaseFactor
  branch := .upperTwoLevelEigenstate
  parameterDimension := 3
  degeneracyCodimension := 3
  realHamiltonianDegeneracyCodimension := 2
  degreesOfFreedom := 0
  cycleDuration := 5
  alternativeCycleDuration := 10
  adiabaticEnergyGap := 2
  hamiltonianX := 0
  hamiltonianY := 0
  hamiltonianZ := 2
  degeneracyRadius := 2
  upperEigenenergy := 1
  lowerEigenenergy := -1
  upperCurvatureVectorCoefficient := 1 / 16
  lowerCurvatureVectorCoefficient := -1 / 16
  selectedCurvatureCoefficient := 1 / 16
  representativeConnection := 3
  gaugeRelatedConnection := 5
  gaugeDerivative := 2
  gaugeChangeAroundClosedCycle := 0
  solidAngleOverPi := 2
  alternativeSurfaceSolidAngleOverPi := 6
  geometricInvariantOverPi := -1
  alternativeDurationGeometricInvariantOverPi := -1
  alternativeSurfaceGeometricInvariantOverPi := -3
  dynamicalInvariantOverPi := -5
  alternativeDurationDynamicalInvariantOverPi := -10
  totalInvariantOverPi := -6
  alternativeDurationTotalInvariantOverPi := -11
  encirclingPhaseFactor := -1
  nonencirclingPhaseFactor := 1
  spinProjection := 1 / 2
  magneticFieldMagnitude := 2
  gyromagneticCoefficient := 1
  reducedPlanckConstant := 1
  spinEnergy := 1
  actionValue := 0
  initialActionValue := 0
  finalActionValue := 0
  phasePlaneAreaOverPi := 0
  angularFrequency := 0
  twicePiTimesTraversalFrequency := 0
  classicalConnectionCurl := 0
  ellipseAxisRatio := 0
  inverseEllipseAxisRatio := 0
  normalizedHoopAreaFactor := 0
  extraAngleOverPi := 0
  classicalTopSolidAngleOverPi := 0
  parameterCycleClosed := true
  adiabaticApproximationValid := true
  localContinuationAvailable := true
  localConnectionDependsOnConvention := true
  curvatureGaugeInvariant := true
  connectionAndCurvatureRoutesAgree := true
  geometricInvariantIndependentOfDuration := true
  observableSignificanceBridgeEstablished := true
  degeneracyExcludedFromSelectedCycle := true
  globallySmoothEigenstateOnEnclosingDomain := false
  closedPhaseFactorGaugeInvariant := true
  geometricAngleOnlyDefinedModuloTwoPi := true
  hermitianTwoLevelReductionEstablished := true
  realHamiltonianCircuitEnclosesDegeneracy := true
  spinMonopoleCalculationEstablished := false
  halfIntegerSpinSelected := true
  fermionicSignChangeEstablished := true
  integrableBoundClassicalMotion := false
  actionAngleCoordinatesExist := false
  liouvilleAngleAverageConservesAction := false
  separatrixCrossingAvoided := false
  initialClassicalAngleIndependenceEstablished := false
  separateClassicalCurvatureCalculationEstablished := false
  quadraticOscillatorHasEllipticContours := false
  rotatingHoopCompletesOneRevolution := false
  circularHoopGeometrySelected := false
  drivenTopAxisClosesSolidAngleCircuit := false
  drivenTopAxialAngularVelocityExactlyInvariant := false
  genericChaoticSystemCovered := false
  semiclassicalDerivativeRelationSuggested := false
  semiclassicalDerivativeRelationProvedInPaper := false
  classicalAngleIdentifiedWithUndifferentiatedQuantumPhase := false

def physicalBerry1984LowerTwoLevelReadout :=
  { physicalBerry1984UpperTwoLevelReadout with
      branch := .lowerTwoLevelEigenstate
      selectedCurvatureCoefficient := -1 / 16
      geometricInvariantOverPi := 1
      alternativeDurationGeometricInvariantOverPi := 1
      alternativeSurfaceGeometricInvariantOverPi := 3
      dynamicalInvariantOverPi := 5
      alternativeDurationDynamicalInvariantOverPi := 10
      totalInvariantOverPi := 6
      alternativeDurationTotalInvariantOverPi := 11 }

def physicalBerry1984HalfIntegerSpinReadout :=
  { physicalBerry1984UpperTwoLevelReadout with
      system := .magneticSpinEigenstate
      branch := .halfIntegerSpinEigenstate
      spinMonopoleCalculationEstablished := true }

def physicalBerry1984IntegerSpinReadout :=
  { physicalBerry1984HalfIntegerSpinReadout with
      branch := .integerSpinEigenstate
      spinProjection := 1
      spinEnergy := 2
      selectedCurvatureCoefficient := 1 / 8
      geometricInvariantOverPi := -2
      alternativeDurationGeometricInvariantOverPi := -2
      alternativeSurfaceGeometricInvariantOverPi := -6
      dynamicalInvariantOverPi := -10
      alternativeDurationDynamicalInvariantOverPi := -20
      totalInvariantOverPi := -12
      alternativeDurationTotalInvariantOverPi := -22
      encirclingPhaseFactor := 1
      halfIntegerSpinSelected := false
      fermionicSignChangeEstablished := false }

def physicalHannay1985ActionAngleReadout : PhysicalHolonomyReadout where
  source := .hannay1985ClassicalActionAngleHolonomy
  system := .integrableClassicalActionAngleSystem
  invariant := .classicalExcessAngle
  branch := .averagedClassicalActionAngle
  parameterDimension := 2
  degeneracyCodimension := 0
  realHamiltonianDegeneracyCodimension := 0
  degreesOfFreedom := 1
  cycleDuration := 5
  alternativeCycleDuration := 10
  adiabaticEnergyGap := 0
  hamiltonianX := 0
  hamiltonianY := 0
  hamiltonianZ := 0
  degeneracyRadius := 0
  upperEigenenergy := 0
  lowerEigenenergy := 0
  upperCurvatureVectorCoefficient := 0
  lowerCurvatureVectorCoefficient := 0
  selectedCurvatureCoefficient := 1 / 4
  representativeConnection := 3
  gaugeRelatedConnection := 5
  gaugeDerivative := 2
  gaugeChangeAroundClosedCycle := 0
  solidAngleOverPi := 0
  alternativeSurfaceSolidAngleOverPi := 0
  geometricInvariantOverPi := 5 / 2
  alternativeDurationGeometricInvariantOverPi := 5 / 2
  alternativeSurfaceGeometricInvariantOverPi := 5 / 2
  dynamicalInvariantOverPi := 15
  alternativeDurationDynamicalInvariantOverPi := 30
  totalInvariantOverPi := 35 / 2
  alternativeDurationTotalInvariantOverPi := 65 / 2
  encirclingPhaseFactor := 0
  nonencirclingPhaseFactor := 0
  spinProjection := 0
  magneticFieldMagnitude := 0
  gyromagneticCoefficient := 0
  reducedPlanckConstant := 1
  spinEnergy := 0
  actionValue := 2
  initialActionValue := 2
  finalActionValue := 2
  phasePlaneAreaOverPi := 4
  angularFrequency := 3
  twicePiTimesTraversalFrequency := 3
  classicalConnectionCurl := 1 / 4
  ellipseAxisRatio := 2
  inverseEllipseAxisRatio := 1 / 2
  normalizedHoopAreaFactor := 0
  extraAngleOverPi := 5 / 2
  classicalTopSolidAngleOverPi := 0
  parameterCycleClosed := true
  adiabaticApproximationValid := true
  localContinuationAvailable := true
  localConnectionDependsOnConvention := true
  curvatureGaugeInvariant := true
  connectionAndCurvatureRoutesAgree := true
  geometricInvariantIndependentOfDuration := true
  observableSignificanceBridgeEstablished := true
  degeneracyExcludedFromSelectedCycle := false
  globallySmoothEigenstateOnEnclosingDomain := false
  closedPhaseFactorGaugeInvariant := false
  geometricAngleOnlyDefinedModuloTwoPi := true
  hermitianTwoLevelReductionEstablished := false
  realHamiltonianCircuitEnclosesDegeneracy := false
  spinMonopoleCalculationEstablished := false
  halfIntegerSpinSelected := false
  fermionicSignChangeEstablished := false
  integrableBoundClassicalMotion := true
  actionAngleCoordinatesExist := true
  liouvilleAngleAverageConservesAction := true
  separatrixCrossingAvoided := true
  initialClassicalAngleIndependenceEstablished := true
  separateClassicalCurvatureCalculationEstablished := true
  quadraticOscillatorHasEllipticContours := false
  rotatingHoopCompletesOneRevolution := false
  circularHoopGeometrySelected := false
  drivenTopAxisClosesSolidAngleCircuit := false
  drivenTopAxialAngularVelocityExactlyInvariant := false
  genericChaoticSystemCovered := false
  semiclassicalDerivativeRelationSuggested := true
  semiclassicalDerivativeRelationProvedInPaper := false
  classicalAngleIdentifiedWithUndifferentiatedQuantumPhase := false

def physicalHannay1985QuadraticOscillatorReadout :=
  { physicalHannay1985ActionAngleReadout with
      system := .quadraticPhasePlaneOscillator
      branch := .quadraticOscillatorEllipse
      quadraticOscillatorHasEllipticContours := true }

def physicalHannay1985CircularHoopReadout :=
  { physicalHannay1985ActionAngleReadout with
      system := .slowlyRotatedPlanarHoop
      branch := .circularRotatingHoop
      geometricInvariantOverPi := -2
      alternativeDurationGeometricInvariantOverPi := -2
      alternativeSurfaceGeometricInvariantOverPi := -2
      totalInvariantOverPi := 13
      alternativeDurationTotalInvariantOverPi := 28
      normalizedHoopAreaFactor := 1
      extraAngleOverPi := -2
      rotatingHoopCompletesOneRevolution := true
      circularHoopGeometrySelected := true }

def physicalHannay1985DrivenTopReadout :=
  { physicalHannay1985ActionAngleReadout with
      system := .drivenSymmetricTop
      branch := .symmetricTopSolidAngle
      geometricInvariantOverPi := 3 / 2
      alternativeDurationGeometricInvariantOverPi := 3 / 2
      alternativeSurfaceGeometricInvariantOverPi := 3 / 2
      totalInvariantOverPi := 33 / 2
      alternativeDurationTotalInvariantOverPi := 63 / 2
      extraAngleOverPi := 3 / 2
      classicalTopSolidAngleOverPi := 3 / 2
      drivenTopAxisClosesSolidAngleCircuit := true
      drivenTopAxialAngularVelocityExactlyInvariant := true }

def PhysicalCommonHolonomyAt (readout : PhysicalHolonomyReadout) : Prop :=
  directModel.NonvacuousAdiabaticHolonomyAt ∧
    0 < readout.cycleDuration ∧
      readout.cycleDuration < readout.alternativeCycleDuration ∧
        readout.parameterCycleClosed = true ∧
          readout.adiabaticApproximationValid = true ∧
            readout.localContinuationAvailable = true ∧
              readout.localConnectionDependsOnConvention = true ∧
                readout.gaugeRelatedConnection =
                    readout.representativeConnection + readout.gaugeDerivative ∧
                  readout.gaugeChangeAroundClosedCycle = 0 ∧
                    readout.curvatureGaugeInvariant = true ∧
                      readout.connectionAndCurvatureRoutesAgree = true ∧
                        readout.geometricInvariantIndependentOfDuration = true ∧
                          readout.alternativeDurationGeometricInvariantOverPi =
                              readout.geometricInvariantOverPi ∧
                            readout.totalInvariantOverPi =
                                readout.dynamicalInvariantOverPi +
                                  readout.geometricInvariantOverPi ∧
                              readout.alternativeDurationTotalInvariantOverPi =
                                  readout.alternativeDurationDynamicalInvariantOverPi +
                                    readout.geometricInvariantOverPi ∧
                                readout.alternativeDurationDynamicalInvariantOverPi *
                                      readout.cycleDuration =
                                    readout.dynamicalInvariantOverPi *
                                      readout.alternativeCycleDuration ∧
                                  readout.observableSignificanceBridgeEstablished =
                                    true

def PhysicalBerryQuantumHolonomyAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  readout.source = .berry1984QuantumAdiabaticPhase ∧
    readout.invariant = .quantumGeometricPhaseFactor ∧
      PhysicalCommonHolonomyAt readout ∧
        readout.parameterDimension = 3 ∧
          readout.degeneracyCodimension = 3 ∧
            readout.realHamiltonianDegeneracyCodimension = 2 ∧
              0 < readout.adiabaticEnergyGap ∧
                readout.degeneracyExcludedFromSelectedCycle = true ∧
                  readout.globallySmoothEigenstateOnEnclosingDomain = false ∧
                    readout.closedPhaseFactorGaugeInvariant = true ∧
                      readout.geometricAngleOnlyDefinedModuloTwoPi = true ∧
                        readout.alternativeSurfaceSolidAngleOverPi =
                            readout.solidAngleOverPi + 4

def PhysicalBerryTwoLevelAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  PhysicalBerryQuantumHolonomyAt readout ∧
    readout.system = .isolatedTwoLevelQuantumDegeneracy ∧
      readout.hermitianTwoLevelReductionEstablished = true ∧
        0 < readout.degeneracyRadius ∧
          readout.degeneracyRadius ^ 2 =
              readout.hamiltonianX ^ 2 +
                readout.hamiltonianY ^ 2 + readout.hamiltonianZ ^ 2 ∧
            readout.upperEigenenergy = readout.degeneracyRadius / 2 ∧
              readout.lowerEigenenergy = -(readout.degeneracyRadius / 2) ∧
                readout.adiabaticEnergyGap =
                    readout.upperEigenenergy - readout.lowerEigenenergy ∧
                  readout.upperCurvatureVectorCoefficient =
                      1 / (2 * readout.degeneracyRadius ^ 3) ∧
                    readout.lowerCurvatureVectorCoefficient =
                        -readout.upperCurvatureVectorCoefficient ∧
                      readout.realHamiltonianCircuitEnclosesDegeneracy = true ∧
                        readout.encirclingPhaseFactor = -1 ∧
                          readout.nonencirclingPhaseFactor = 1 ∧
                            ((readout.branch = .upperTwoLevelEigenstate ∧
                                  readout.selectedCurvatureCoefficient =
                                    readout.upperCurvatureVectorCoefficient ∧
                                  readout.geometricInvariantOverPi =
                                    -readout.solidAngleOverPi / 2 ∧
                                  readout.alternativeSurfaceGeometricInvariantOverPi =
                                    -readout.alternativeSurfaceSolidAngleOverPi / 2) ∨
                              (readout.branch = .lowerTwoLevelEigenstate ∧
                                  readout.selectedCurvatureCoefficient =
                                    readout.lowerCurvatureVectorCoefficient ∧
                                  readout.geometricInvariantOverPi =
                                    readout.solidAngleOverPi / 2 ∧
                                  readout.alternativeSurfaceGeometricInvariantOverPi =
                                    readout.alternativeSurfaceSolidAngleOverPi / 2))

def PhysicalBerrySpinAt (readout : PhysicalHolonomyReadout) : Prop :=
  PhysicalBerryQuantumHolonomyAt readout ∧
    readout.system = .magneticSpinEigenstate ∧
      0 < readout.magneticFieldMagnitude ∧
        0 < readout.reducedPlanckConstant ∧
          readout.spinMonopoleCalculationEstablished = true ∧
            readout.spinEnergy =
                readout.gyromagneticCoefficient *
                  readout.reducedPlanckConstant *
                    readout.magneticFieldMagnitude * readout.spinProjection ∧
              readout.selectedCurvatureCoefficient =
                  readout.spinProjection /
                    readout.magneticFieldMagnitude ^ 3 ∧
                readout.geometricInvariantOverPi =
                    -readout.spinProjection * readout.solidAngleOverPi ∧
                  readout.alternativeSurfaceGeometricInvariantOverPi =
                      -readout.spinProjection *
                        readout.alternativeSurfaceSolidAngleOverPi ∧
                    ((readout.branch = .halfIntegerSpinEigenstate ∧
                          readout.spinProjection = 1 / 2 ∧
                          readout.halfIntegerSpinSelected = true ∧
                          readout.fermionicSignChangeEstablished = true ∧
                          readout.encirclingPhaseFactor = -1) ∨
                      (readout.branch = .integerSpinEigenstate ∧
                          readout.spinProjection = 1 ∧
                          readout.halfIntegerSpinSelected = false ∧
                          readout.fermionicSignChangeEstablished = false ∧
                          readout.encirclingPhaseFactor = 1))

def PhysicalHannayClassicalAngleAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  readout.source = .hannay1985ClassicalActionAngleHolonomy ∧
    readout.invariant = .classicalExcessAngle ∧
      PhysicalCommonHolonomyAt readout ∧
        0 < readout.degreesOfFreedom ∧
          2 ≤ readout.parameterDimension ∧
            0 < readout.actionValue ∧
              readout.initialActionValue = readout.actionValue ∧
                readout.finalActionValue = readout.initialActionValue ∧
                  readout.phasePlaneAreaOverPi = 2 * readout.actionValue ∧
                    readout.angularFrequency =
                        readout.twicePiTimesTraversalFrequency ∧
                      readout.dynamicalInvariantOverPi =
                          readout.angularFrequency * readout.cycleDuration ∧
                        readout.alternativeDurationDynamicalInvariantOverPi =
                            readout.angularFrequency *
                              readout.alternativeCycleDuration ∧
                          readout.geometricInvariantOverPi =
                              readout.extraAngleOverPi ∧
                            readout.selectedCurvatureCoefficient =
                                readout.classicalConnectionCurl ∧
                              readout.integrableBoundClassicalMotion = true ∧
                                readout.actionAngleCoordinatesExist = true ∧
                                  readout.liouvilleAngleAverageConservesAction =
                                      true ∧
                                    readout.separatrixCrossingAvoided = true ∧
                                      readout.initialClassicalAngleIndependenceEstablished =
                                          true ∧
                                        readout.separateClassicalCurvatureCalculationEstablished =
                                            true ∧
                                          readout.genericChaoticSystemCovered =
                                              false ∧
                                            readout.semiclassicalDerivativeRelationSuggested =
                                                true ∧
                                              readout.semiclassicalDerivativeRelationProvedInPaper =
                                                  false ∧
                                                readout.classicalAngleIdentifiedWithUndifferentiatedQuantumPhase =
                                                  false

def PhysicalHannayQuadraticOscillatorAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  PhysicalHannayClassicalAngleAt readout ∧
    readout.system = .quadraticPhasePlaneOscillator ∧
      readout.branch = .quadraticOscillatorEllipse ∧
        readout.quadraticOscillatorHasEllipticContours = true ∧
          0 < readout.ellipseAxisRatio ∧
            readout.ellipseAxisRatio * readout.inverseEllipseAxisRatio = 1 ∧
              readout.extraAngleOverPi =
                readout.ellipseAxisRatio + readout.inverseEllipseAxisRatio

def PhysicalHannayRotatingHoopAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  PhysicalHannayClassicalAngleAt readout ∧
    readout.system = .slowlyRotatedPlanarHoop ∧
      readout.branch = .circularRotatingHoop ∧
        readout.rotatingHoopCompletesOneRevolution = true ∧
          readout.circularHoopGeometrySelected = true ∧
            readout.normalizedHoopAreaFactor = 1 ∧
              readout.extraAngleOverPi =
                -2 * readout.normalizedHoopAreaFactor

def PhysicalHannayDrivenTopAt
    (readout : PhysicalHolonomyReadout) : Prop :=
  PhysicalHannayClassicalAngleAt readout ∧
    readout.system = .drivenSymmetricTop ∧
      readout.branch = .symmetricTopSolidAngle ∧
        readout.drivenTopAxisClosesSolidAngleCircuit = true ∧
          readout.drivenTopAxialAngularVelocityExactlyInvariant = true ∧
            readout.extraAngleOverPi = readout.classicalTopSolidAngleOverPi

def PhysicalSourceHolonomyAt
    (source : PhysicalHolonomySource)
    (readout : PhysicalHolonomyReadout) : Prop :=
  readout.source = source ∧
    ((source = .berry1984QuantumAdiabaticPhase ∧
        PhysicalBerryQuantumHolonomyAt readout) ∨
      (source = .hannay1985ClassicalActionAngleHolonomy ∧
        PhysicalHannayClassicalAngleAt readout))

def physicalHolonomyInterpretationPossibility :
    PossibilityStatusContext
      PhysicalHolonomyInterpretiveClaim PhysicalHolonomySource where
  consideredPossibleAt
    | .gaugeDependentLocalConnectionIsItselfObservable,
        .berry1984QuantumAdiabaticPhase => True
    | .closedGeometricPhaseChangesWithTraversalDuration,
        .berry1984QuantumAdiabaticPhase => True
    | .globallySmoothEigenstateExistsAroundEnclosedDegeneracy,
        .berry1984QuantumAdiabaticPhase => True
    | .isolatedComplexHermitianDegeneracyHasCodimensionTwo,
        .berry1984QuantumAdiabaticPhase => True
    | .upperAndLowerTwoLevelBranchesHaveEqualMonopoleCharge,
        .berry1984QuantumAdiabaticPhase => True
    | .halfIntegerAndIntegerSpinCircuitsHaveIdenticalPhaseFactors,
        .berry1984QuantumAdiabaticPhase => True
    | .hannayActionAngleHolonomyAppliesToGenericChaoticMotion,
        .hannay1985ClassicalActionAngleHolonomy => True
    | .classicalExcessAngleEqualsTheUnmodifiedBerryPhase,
        .hannay1985ClassicalActionAngleHolonomy => True
    | .hannayPaperDerivesSemiclassicalBerryDerivativeRelation,
        .hannay1985ClassicalActionAngleHolonomy => True
    | .closedParameterLoopWithoutCurvatureCalculationProvesHolonomy,
        .hannay1985ClassicalActionAngleHolonomy => True
    | _, _ => False

def physicalHolonomyInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalHolonomyInterpretiveClaim PhysicalHolonomySource where
  establishedAt claim _ := claim = .selectedSourceHolonomyIsEstablished

def physicalBerryOpenCycleControl :=
  { physicalBerry1984UpperTwoLevelReadout with parameterCycleClosed := false }

def physicalBerryMissingAdiabaticApproximationControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      adiabaticApproximationValid := false }

def physicalBerryMissingEnergyGapControl :=
  { physicalBerry1984UpperTwoLevelReadout with adiabaticEnergyGap := 0 }

def physicalBerryGaugeInvariantConnectionControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      localConnectionDependsOnConvention := false }

def physicalBerryWrongGaugeDerivativeControl :=
  { physicalBerry1984UpperTwoLevelReadout with gaugeRelatedConnection := 4 }

def physicalBerryNonzeroClosedGaugeChangeControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      gaugeChangeAroundClosedCycle := 1 }

def physicalBerryDurationDependentGeometryControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      alternativeDurationGeometricInvariantOverPi := -2 }

def physicalBerryGloballySmoothEigenstateControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      globallySmoothEigenstateOnEnclosingDomain := true }

def physicalBerryWrongHermitianCodimensionControl :=
  { physicalBerry1984UpperTwoLevelReadout with degeneracyCodimension := 2 }

def physicalBerryWrongRealCodimensionControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      realHamiltonianDegeneracyCodimension := 3 }

def physicalBerryMissingTwoLevelReductionControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      hermitianTwoLevelReductionEstablished := false }

def physicalBerryWrongRadiusControl :=
  { physicalBerry1984UpperTwoLevelReadout with degeneracyRadius := 1 }

def physicalBerryWrongUpperEnergyControl :=
  { physicalBerry1984UpperTwoLevelReadout with upperEigenenergy := 2 }

def physicalBerryEqualMonopoleChargeControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      lowerCurvatureVectorCoefficient := 1 / 16 }

def physicalBerryWrongUpperMonopoleStrengthControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      upperCurvatureVectorCoefficient := 1 / 8 }

def physicalBerryWrongHalfSolidAngleControl :=
  { physicalBerry1984UpperTwoLevelReadout with geometricInvariantOverPi := -2 }

def physicalBerryMissingEncirclingSignControl :=
  { physicalBerry1984UpperTwoLevelReadout with encirclingPhaseFactor := 1 }

def physicalBerryWrongSurfacePeriodicityControl :=
  { physicalBerry1984UpperTwoLevelReadout with
      alternativeSurfaceSolidAngleOverPi := 4 }

def physicalBerryMissingSpinCalculationControl :=
  { physicalBerry1984HalfIntegerSpinReadout with
      spinMonopoleCalculationEstablished := false }

def physicalBerryWrongSpinEnergyControl :=
  { physicalBerry1984HalfIntegerSpinReadout with spinEnergy := 2 }

def physicalBerryWrongSpinCurvatureControl :=
  { physicalBerry1984HalfIntegerSpinReadout with
      selectedCurvatureCoefficient := 1 / 8 }

def physicalBerryHalfIntegerWithoutFermionicSignControl :=
  { physicalBerry1984HalfIntegerSpinReadout with
      fermionicSignChangeEstablished := false }

def physicalBerryIntegerWithFermionicSignControl :=
  { physicalBerry1984IntegerSpinReadout with encirclingPhaseFactor := -1 }

def physicalHannayNonintegrableSystemControl :=
  { physicalHannay1985ActionAngleReadout with
      integrableBoundClassicalMotion := false }

def physicalHannayMissingActionAngleCoordinatesControl :=
  { physicalHannay1985ActionAngleReadout with
      actionAngleCoordinatesExist := false }

def physicalHannayChangingActionControl :=
  { physicalHannay1985ActionAngleReadout with finalActionValue := 3 }

def physicalHannayWrongPhasePlaneAreaControl :=
  { physicalHannay1985ActionAngleReadout with phasePlaneAreaOverPi := 2 }

def physicalHannayWrongAngularFrequencyControl :=
  { physicalHannay1985ActionAngleReadout with
      twicePiTimesTraversalFrequency := 2 }

def physicalHannayWrongDynamicalAngleControl :=
  { physicalHannay1985ActionAngleReadout with dynamicalInvariantOverPi := 14 }

def physicalHannayDurationDependentExtraAngleControl :=
  { physicalHannay1985ActionAngleReadout with
      alternativeDurationGeometricInvariantOverPi := 3 }

def physicalHannayMissingLiouvilleAveragingControl :=
  { physicalHannay1985ActionAngleReadout with
      liouvilleAngleAverageConservesAction := false }

def physicalHannaySeparatrixCrossingControl :=
  { physicalHannay1985ActionAngleReadout with
      separatrixCrossingAvoided := false }

def physicalHannayMissingCurvatureCalculationControl :=
  { physicalHannay1985ActionAngleReadout with
      separateClassicalCurvatureCalculationEstablished := false }

def physicalHannayGenericChaoticCoverageControl :=
  { physicalHannay1985ActionAngleReadout with genericChaoticSystemCovered := true }

def physicalHannayClaimedSemiclassicalProofControl :=
  { physicalHannay1985ActionAngleReadout with
      semiclassicalDerivativeRelationProvedInPaper := true }

def physicalHannayQuantumPhaseIdentificationControl :=
  { physicalHannay1985ActionAngleReadout with
      classicalAngleIdentifiedWithUndifferentiatedQuantumPhase := true }

def physicalHannayNonellipticOscillatorControl :=
  { physicalHannay1985QuadraticOscillatorReadout with
      quadraticOscillatorHasEllipticContours := false }

def physicalHannayWrongEllipseReciprocalControl :=
  { physicalHannay1985QuadraticOscillatorReadout with
      inverseEllipseAxisRatio := 1 }

def physicalHannayWrongEllipseAngleControl :=
  { physicalHannay1985QuadraticOscillatorReadout with extraAngleOverPi := 2 }

def physicalHannayMissingHoopRevolutionControl :=
  { physicalHannay1985CircularHoopReadout with
      rotatingHoopCompletesOneRevolution := false }

def physicalHannayWrongCircularHoopAngleControl :=
  { physicalHannay1985CircularHoopReadout with extraAngleOverPi := 2 }

def physicalHannayMissingDrivenTopCircuitControl :=
  { physicalHannay1985DrivenTopReadout with
      drivenTopAxisClosesSolidAngleCircuit := false }

def physicalHannayWrongDrivenTopSolidAngleControl :=
  { physicalHannay1985DrivenTopReadout with extraAngleOverPi := -3 / 2 }

theorem physical_berry_upper_two_level_holonomy_is_nonvacuous :
    PhysicalSourceHolonomyAt .berry1984QuantumAdiabaticPhase
        physicalBerry1984UpperTwoLevelReadout ∧
      PhysicalBerryTwoLevelAt physicalBerry1984UpperTwoLevelReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalBerry1984UpperTwoLevelReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalBerry1984UpperTwoLevelReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have quantum : PhysicalBerryQuantumHolonomyAt
      physicalBerry1984UpperTwoLevelReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalBerry1984UpperTwoLevelReadout]
  have upper : PhysicalBerryTwoLevelAt
      physicalBerry1984UpperTwoLevelReadout := by
    refine ⟨quantum, rfl, ?_⟩
    norm_num [physicalBerry1984UpperTwoLevelReadout]
  exact ⟨⟨rfl, Or.inl ⟨rfl, quantum⟩⟩, upper⟩

theorem physical_berry_lower_two_level_holonomy_is_nonvacuous :
    PhysicalBerryTwoLevelAt physicalBerry1984LowerTwoLevelReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalBerry1984LowerTwoLevelReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalBerry1984LowerTwoLevelReadout,
      physicalBerry1984UpperTwoLevelReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have quantum : PhysicalBerryQuantumHolonomyAt
      physicalBerry1984LowerTwoLevelReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalBerry1984LowerTwoLevelReadout,
      physicalBerry1984UpperTwoLevelReadout]
  refine ⟨quantum, rfl, ?_⟩
  norm_num [physicalBerry1984LowerTwoLevelReadout,
    physicalBerry1984UpperTwoLevelReadout]

theorem physical_berry_half_integer_spin_holonomy_is_nonvacuous :
    PhysicalBerrySpinAt physicalBerry1984HalfIntegerSpinReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalBerry1984HalfIntegerSpinReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have quantum : PhysicalBerryQuantumHolonomyAt
      physicalBerry1984HalfIntegerSpinReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout]
  refine ⟨quantum, rfl, ?_⟩
  norm_num [physicalBerry1984HalfIntegerSpinReadout,
    physicalBerry1984UpperTwoLevelReadout]

theorem physical_berry_integer_spin_holonomy_is_nonvacuous :
    PhysicalBerrySpinAt physicalBerry1984IntegerSpinReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalBerry1984IntegerSpinReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalBerry1984IntegerSpinReadout,
      physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have quantum : PhysicalBerryQuantumHolonomyAt
      physicalBerry1984IntegerSpinReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalBerry1984IntegerSpinReadout,
      physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout]
  refine ⟨quantum, rfl, ?_⟩
  norm_num [physicalBerry1984IntegerSpinReadout,
    physicalBerry1984HalfIntegerSpinReadout,
    physicalBerry1984UpperTwoLevelReadout]

theorem physical_hannay_integrable_action_angle_holonomy_is_nonvacuous :
    PhysicalSourceHolonomyAt .hannay1985ClassicalActionAngleHolonomy
        physicalHannay1985ActionAngleReadout ∧
      PhysicalHannayClassicalAngleAt physicalHannay1985ActionAngleReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalHannay1985ActionAngleReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalHannay1985ActionAngleReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have classical : PhysicalHannayClassicalAngleAt
      physicalHannay1985ActionAngleReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHannay1985ActionAngleReadout]
  exact ⟨⟨rfl, Or.inr ⟨rfl, classical⟩⟩, classical⟩

theorem physical_hannay_quadratic_oscillator_holonomy_is_nonvacuous :
    PhysicalHannayQuadraticOscillatorAt
      physicalHannay1985QuadraticOscillatorReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalHannay1985QuadraticOscillatorReadout := by
    norm_num [PhysicalCommonHolonomyAt,
      physicalHannay1985QuadraticOscillatorReadout,
      physicalHannay1985ActionAngleReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have classical : PhysicalHannayClassicalAngleAt
      physicalHannay1985QuadraticOscillatorReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHannay1985QuadraticOscillatorReadout,
      physicalHannay1985ActionAngleReadout]
  refine ⟨classical, rfl, rfl, ?_⟩
  norm_num [physicalHannay1985QuadraticOscillatorReadout,
    physicalHannay1985ActionAngleReadout]

theorem physical_hannay_circular_hoop_holonomy_is_nonvacuous :
    PhysicalHannayRotatingHoopAt physicalHannay1985CircularHoopReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalHannay1985CircularHoopReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalHannay1985CircularHoopReadout,
      physicalHannay1985ActionAngleReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have classical : PhysicalHannayClassicalAngleAt
      physicalHannay1985CircularHoopReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHannay1985CircularHoopReadout,
      physicalHannay1985ActionAngleReadout]
  refine ⟨classical, rfl, rfl, ?_⟩
  norm_num [physicalHannay1985CircularHoopReadout,
    physicalHannay1985ActionAngleReadout]

theorem physical_hannay_driven_top_holonomy_is_nonvacuous :
    PhysicalHannayDrivenTopAt physicalHannay1985DrivenTopReadout := by
  have common : PhysicalCommonHolonomyAt
      physicalHannay1985DrivenTopReadout := by
    norm_num [PhysicalCommonHolonomyAt, physicalHannay1985DrivenTopReadout,
      physicalHannay1985ActionAngleReadout,
      direct_holonomy_model_exhibits_nonvacuous_adiabatic_holonomy]
  have classical : PhysicalHannayClassicalAngleAt
      physicalHannay1985DrivenTopReadout := by
    refine ⟨rfl, rfl, common, ?_⟩
    norm_num [physicalHannay1985DrivenTopReadout,
      physicalHannay1985ActionAngleReadout]
  refine ⟨classical, rfl, rfl, ?_⟩
  norm_num [physicalHannay1985DrivenTopReadout,
    physicalHannay1985ActionAngleReadout]

theorem
    berry_gauge_connections_change_while_closed_curvature_phases_and_duration_do_not :
    PhysicalBerryTwoLevelAt physicalBerry1984UpperTwoLevelReadout ∧
      physicalBerry1984UpperTwoLevelReadout.representativeConnection = 3 ∧
        physicalBerry1984UpperTwoLevelReadout.gaugeRelatedConnection = 5 ∧
          physicalBerry1984UpperTwoLevelReadout.gaugeDerivative = 2 ∧
            physicalBerry1984UpperTwoLevelReadout.geometricInvariantOverPi =
                -1 ∧
              physicalBerry1984UpperTwoLevelReadout.alternativeDurationGeometricInvariantOverPi =
                  -1 ∧
                physicalBerry1984UpperTwoLevelReadout.dynamicalInvariantOverPi =
                    -5 ∧
                  physicalBerry1984UpperTwoLevelReadout.alternativeDurationDynamicalInvariantOverPi =
                      -10 ∧
                    ¬PhysicalBerryQuantumHolonomyAt physicalBerryOpenCycleControl ∧
                      ¬PhysicalBerryQuantumHolonomyAt
                          physicalBerryMissingAdiabaticApproximationControl ∧
                        ¬PhysicalBerryQuantumHolonomyAt
                            physicalBerryMissingEnergyGapControl ∧
                          ¬PhysicalBerryQuantumHolonomyAt
                              physicalBerryGaugeInvariantConnectionControl ∧
                            ¬PhysicalBerryQuantumHolonomyAt
                                physicalBerryWrongGaugeDerivativeControl ∧
                              ¬PhysicalBerryQuantumHolonomyAt
                                  physicalBerryNonzeroClosedGaugeChangeControl ∧
                                ¬PhysicalBerryQuantumHolonomyAt
                                    physicalBerryDurationDependentGeometryControl ∧
                                  ¬PhysicalBerryQuantumHolonomyAt
                                      physicalBerryGloballySmoothEigenstateControl ∧
                                    ¬PhysicalBerryQuantumHolonomyAt
                                        physicalBerryWrongHermitianCodimensionControl ∧
                                      ¬PhysicalBerryQuantumHolonomyAt
                                        physicalBerryWrongRealCodimensionControl := by
  obtain ⟨_, upper⟩ := physical_berry_upper_two_level_holonomy_is_nonvacuous
  refine ⟨upper, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBerryQuantumHolonomyAt, PhysicalCommonHolonomyAt,
      physicalBerryOpenCycleControl,
      physicalBerryMissingAdiabaticApproximationControl,
      physicalBerryMissingEnergyGapControl,
      physicalBerryGaugeInvariantConnectionControl,
      physicalBerryWrongGaugeDerivativeControl,
      physicalBerryNonzeroClosedGaugeChangeControl,
      physicalBerryDurationDependentGeometryControl,
      physicalBerryGloballySmoothEigenstateControl,
      physicalBerryWrongHermitianCodimensionControl,
      physicalBerryWrongRealCodimensionControl,
      physicalBerry1984UpperTwoLevelReadout]

theorem berry_two_level_monopoles_have_opposite_half_solid_angle_branches :
    PhysicalBerryTwoLevelAt physicalBerry1984UpperTwoLevelReadout ∧
      PhysicalBerryTwoLevelAt physicalBerry1984LowerTwoLevelReadout ∧
        physicalBerry1984UpperTwoLevelReadout.upperEigenenergy = 1 ∧
          physicalBerry1984UpperTwoLevelReadout.lowerEigenenergy = -1 ∧
            physicalBerry1984UpperTwoLevelReadout.upperCurvatureVectorCoefficient =
                1 / 16 ∧
              physicalBerry1984UpperTwoLevelReadout.lowerCurvatureVectorCoefficient =
                  -1 / 16 ∧
                physicalBerry1984UpperTwoLevelReadout.geometricInvariantOverPi =
                    -1 ∧
                  physicalBerry1984LowerTwoLevelReadout.geometricInvariantOverPi =
                      1 ∧
                    physicalBerry1984UpperTwoLevelReadout.encirclingPhaseFactor =
                        -1 ∧
                      physicalBerry1984UpperTwoLevelReadout.nonencirclingPhaseFactor =
                          1 ∧
                        ¬PhysicalBerryTwoLevelAt
                            physicalBerryMissingTwoLevelReductionControl ∧
                          ¬PhysicalBerryTwoLevelAt physicalBerryWrongRadiusControl ∧
                            ¬PhysicalBerryTwoLevelAt
                                physicalBerryWrongUpperEnergyControl ∧
                              ¬PhysicalBerryTwoLevelAt
                                  physicalBerryEqualMonopoleChargeControl ∧
                                ¬PhysicalBerryTwoLevelAt
                                    physicalBerryWrongUpperMonopoleStrengthControl ∧
                                  ¬PhysicalBerryTwoLevelAt
                                      physicalBerryWrongHalfSolidAngleControl ∧
                                    ¬PhysicalBerryTwoLevelAt
                                        physicalBerryMissingEncirclingSignControl ∧
                                      ¬PhysicalBerryTwoLevelAt
                                        physicalBerryWrongSurfacePeriodicityControl := by
  obtain ⟨_, upper⟩ := physical_berry_upper_two_level_holonomy_is_nonvacuous
  refine ⟨upper, physical_berry_lower_two_level_holonomy_is_nonvacuous, rfl,
    rfl, by norm_num [physicalBerry1984UpperTwoLevelReadout], by
    norm_num [physicalBerry1984UpperTwoLevelReadout], rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBerryTwoLevelAt, PhysicalBerryQuantumHolonomyAt,
      PhysicalCommonHolonomyAt, physicalBerryMissingTwoLevelReductionControl,
      physicalBerryWrongRadiusControl, physicalBerryWrongUpperEnergyControl,
      physicalBerryEqualMonopoleChargeControl,
      physicalBerryWrongUpperMonopoleStrengthControl,
      physicalBerryWrongHalfSolidAngleControl,
      physicalBerryMissingEncirclingSignControl,
      physicalBerryWrongSurfacePeriodicityControl,
      physicalBerry1984UpperTwoLevelReadout]

theorem berry_spin_monopoles_distinguish_fermionic_and_bosonic_circuit_signs :
    PhysicalBerrySpinAt physicalBerry1984HalfIntegerSpinReadout ∧
      PhysicalBerrySpinAt physicalBerry1984IntegerSpinReadout ∧
        physicalBerry1984HalfIntegerSpinReadout.spinProjection = 1 / 2 ∧
          physicalBerry1984HalfIntegerSpinReadout.spinEnergy = 1 ∧
            physicalBerry1984HalfIntegerSpinReadout.encirclingPhaseFactor =
                -1 ∧
              physicalBerry1984IntegerSpinReadout.spinProjection = 1 ∧
                physicalBerry1984IntegerSpinReadout.spinEnergy = 2 ∧
                  physicalBerry1984IntegerSpinReadout.encirclingPhaseFactor =
                      1 ∧
                    ¬PhysicalBerrySpinAt physicalBerryMissingSpinCalculationControl ∧
                      ¬PhysicalBerrySpinAt physicalBerryWrongSpinEnergyControl ∧
                        ¬PhysicalBerrySpinAt
                            physicalBerryWrongSpinCurvatureControl ∧
                          ¬PhysicalBerrySpinAt
                              physicalBerryHalfIntegerWithoutFermionicSignControl ∧
                            ¬PhysicalBerrySpinAt
                              physicalBerryIntegerWithFermionicSignControl := by
  refine ⟨physical_berry_half_integer_spin_holonomy_is_nonvacuous,
    physical_berry_integer_spin_holonomy_is_nonvacuous, by
    norm_num [physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout], rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBerrySpinAt, physicalBerryMissingSpinCalculationControl,
      physicalBerryWrongSpinEnergyControl, physicalBerryWrongSpinCurvatureControl,
      physicalBerryHalfIntegerWithoutFermionicSignControl,
      physicalBerryIntegerWithFermionicSignControl,
      physicalBerry1984IntegerSpinReadout,
      physicalBerry1984HalfIntegerSpinReadout,
      physicalBerry1984UpperTwoLevelReadout]

theorem
    hannay_action_invariance_and_duration_independence_require_integrability_and_liouville :
    PhysicalHannayClassicalAngleAt physicalHannay1985ActionAngleReadout ∧
      physicalHannay1985ActionAngleReadout.initialActionValue = 2 ∧
        physicalHannay1985ActionAngleReadout.finalActionValue = 2 ∧
          physicalHannay1985ActionAngleReadout.phasePlaneAreaOverPi = 4 ∧
            physicalHannay1985ActionAngleReadout.dynamicalInvariantOverPi =
                15 ∧
              physicalHannay1985ActionAngleReadout.alternativeDurationDynamicalInvariantOverPi =
                  30 ∧
                physicalHannay1985ActionAngleReadout.geometricInvariantOverPi =
                    5 / 2 ∧
                  physicalHannay1985ActionAngleReadout.alternativeDurationGeometricInvariantOverPi =
                      5 / 2 ∧
                    ¬PhysicalHannayClassicalAngleAt
                        physicalHannayNonintegrableSystemControl ∧
                      ¬PhysicalHannayClassicalAngleAt
                          physicalHannayMissingActionAngleCoordinatesControl ∧
                        ¬PhysicalHannayClassicalAngleAt
                            physicalHannayChangingActionControl ∧
                          ¬PhysicalHannayClassicalAngleAt
                              physicalHannayWrongPhasePlaneAreaControl ∧
                            ¬PhysicalHannayClassicalAngleAt
                                physicalHannayWrongAngularFrequencyControl ∧
                              ¬PhysicalHannayClassicalAngleAt
                                  physicalHannayWrongDynamicalAngleControl ∧
                                ¬PhysicalHannayClassicalAngleAt
                                    physicalHannayDurationDependentExtraAngleControl ∧
                                  ¬PhysicalHannayClassicalAngleAt
                                      physicalHannayMissingLiouvilleAveragingControl ∧
                                    ¬PhysicalHannayClassicalAngleAt
                                        physicalHannaySeparatrixCrossingControl ∧
                                      ¬PhysicalHannayClassicalAngleAt
                                          physicalHannayMissingCurvatureCalculationControl ∧
                                        ¬PhysicalHannayClassicalAngleAt
                                          physicalHannayGenericChaoticCoverageControl := by
  obtain ⟨_, classical⟩ :=
    physical_hannay_integrable_action_angle_holonomy_is_nonvacuous
  refine ⟨classical, rfl, rfl, rfl, rfl, rfl, by
    norm_num [physicalHannay1985ActionAngleReadout], by
    norm_num [physicalHannay1985ActionAngleReadout], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHannayClassicalAngleAt, PhysicalCommonHolonomyAt,
      physicalHannayNonintegrableSystemControl,
      physicalHannayMissingActionAngleCoordinatesControl,
      physicalHannayChangingActionControl,
      physicalHannayWrongPhasePlaneAreaControl,
      physicalHannayWrongAngularFrequencyControl,
      physicalHannayWrongDynamicalAngleControl,
      physicalHannayDurationDependentExtraAngleControl,
      physicalHannayMissingLiouvilleAveragingControl,
      physicalHannaySeparatrixCrossingControl,
      physicalHannayMissingCurvatureCalculationControl,
      physicalHannayGenericChaoticCoverageControl,
      physicalHannay1985ActionAngleReadout]

theorem
    hannay_oscillator_hoop_and_top_have_distinct_source_specific_geometric_angles :
    PhysicalHannayQuadraticOscillatorAt
        physicalHannay1985QuadraticOscillatorReadout ∧
      PhysicalHannayRotatingHoopAt physicalHannay1985CircularHoopReadout ∧
        PhysicalHannayDrivenTopAt physicalHannay1985DrivenTopReadout ∧
          physicalHannay1985QuadraticOscillatorReadout.extraAngleOverPi =
              5 / 2 ∧
            physicalHannay1985CircularHoopReadout.extraAngleOverPi = -2 ∧
              physicalHannay1985DrivenTopReadout.extraAngleOverPi = 3 / 2 ∧
                ¬PhysicalHannayQuadraticOscillatorAt
                    physicalHannayNonellipticOscillatorControl ∧
                  ¬PhysicalHannayQuadraticOscillatorAt
                      physicalHannayWrongEllipseReciprocalControl ∧
                    ¬PhysicalHannayQuadraticOscillatorAt
                        physicalHannayWrongEllipseAngleControl ∧
                      ¬PhysicalHannayRotatingHoopAt
                          physicalHannayMissingHoopRevolutionControl ∧
                        ¬PhysicalHannayRotatingHoopAt
                            physicalHannayWrongCircularHoopAngleControl ∧
                          ¬PhysicalHannayDrivenTopAt
                              physicalHannayMissingDrivenTopCircuitControl ∧
                            ¬PhysicalHannayDrivenTopAt
                              physicalHannayWrongDrivenTopSolidAngleControl := by
  refine ⟨physical_hannay_quadratic_oscillator_holonomy_is_nonvacuous,
    physical_hannay_circular_hoop_holonomy_is_nonvacuous,
    physical_hannay_driven_top_holonomy_is_nonvacuous, by
    norm_num [physicalHannay1985QuadraticOscillatorReadout,
      physicalHannay1985ActionAngleReadout], rfl, by
    norm_num [physicalHannay1985DrivenTopReadout,
      physicalHannay1985ActionAngleReadout], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalHannayQuadraticOscillatorAt,
      PhysicalHannayRotatingHoopAt, PhysicalHannayDrivenTopAt,
      PhysicalHannayClassicalAngleAt, PhysicalCommonHolonomyAt,
      physicalHannayNonellipticOscillatorControl,
      physicalHannayWrongEllipseReciprocalControl,
      physicalHannayWrongEllipseAngleControl,
      physicalHannayMissingHoopRevolutionControl,
      physicalHannayWrongCircularHoopAngleControl,
      physicalHannayMissingDrivenTopCircuitControl,
      physicalHannayWrongDrivenTopSolidAngleControl,
      physicalHannay1985QuadraticOscillatorReadout,
      physicalHannay1985CircularHoopReadout,
      physicalHannay1985DrivenTopReadout,
      physicalHannay1985ActionAngleReadout]

theorem hannay_semiclassical_berry_relation_remains_suggested_not_source_proved :
    PhysicalHannayClassicalAngleAt physicalHannay1985ActionAngleReadout ∧
      physicalHannay1985ActionAngleReadout.semiclassicalDerivativeRelationSuggested =
          true ∧
        physicalHannay1985ActionAngleReadout.semiclassicalDerivativeRelationProvedInPaper =
            false ∧
          physicalHannay1985ActionAngleReadout.classicalAngleIdentifiedWithUndifferentiatedQuantumPhase =
              false ∧
            ¬PhysicalHannayClassicalAngleAt
                physicalHannayClaimedSemiclassicalProofControl ∧
              ¬PhysicalHannayClassicalAngleAt
                physicalHannayQuantumPhaseIdentificationControl := by
  obtain ⟨_, classical⟩ :=
    physical_hannay_integrable_action_angle_holonomy_is_nonvacuous
  refine ⟨classical, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalHannayClassicalAngleAt,
      physicalHannayClaimedSemiclassicalProofControl,
      physicalHannayQuantumPhaseIdentificationControl,
      physicalHannay1985ActionAngleReadout]

theorem holonomy_source_overclaims_remain_epistemically_open :
    physicalHolonomyInterpretationPossibility.TentativeAt
        physicalHolonomyInterpretationEstablishment
          .gaugeDependentLocalConnectionIsItselfObservable
            .berry1984QuantumAdiabaticPhase ∧
      physicalHolonomyInterpretationPossibility.TentativeAt
          physicalHolonomyInterpretationEstablishment
            .closedGeometricPhaseChangesWithTraversalDuration
              .berry1984QuantumAdiabaticPhase ∧
        physicalHolonomyInterpretationPossibility.TentativeAt
            physicalHolonomyInterpretationEstablishment
              .globallySmoothEigenstateExistsAroundEnclosedDegeneracy
                .berry1984QuantumAdiabaticPhase ∧
          physicalHolonomyInterpretationPossibility.TentativeAt
              physicalHolonomyInterpretationEstablishment
                .isolatedComplexHermitianDegeneracyHasCodimensionTwo
                  .berry1984QuantumAdiabaticPhase ∧
            physicalHolonomyInterpretationPossibility.TentativeAt
                physicalHolonomyInterpretationEstablishment
                  .upperAndLowerTwoLevelBranchesHaveEqualMonopoleCharge
                    .berry1984QuantumAdiabaticPhase ∧
              physicalHolonomyInterpretationPossibility.TentativeAt
                  physicalHolonomyInterpretationEstablishment
                    .hannayActionAngleHolonomyAppliesToGenericChaoticMotion
                      .hannay1985ClassicalActionAngleHolonomy ∧
                physicalHolonomyInterpretationPossibility.TentativeAt
                    physicalHolonomyInterpretationEstablishment
                      .classicalExcessAngleEqualsTheUnmodifiedBerryPhase
                        .hannay1985ClassicalActionAngleHolonomy ∧
                  physicalHolonomyInterpretationPossibility.TentativeAt
                      physicalHolonomyInterpretationEstablishment
                        .hannayPaperDerivesSemiclassicalBerryDerivativeRelation
                          .hannay1985ClassicalActionAngleHolonomy := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalHolonomyInterpretationPossibility,
    physicalHolonomyInterpretationEstablishment]

theorem
    adiabatic_holonomies_distinguish_quantum_monopoles_spin_signs_classical_angles_and_semiclassical_scope :
    PhysicalSourceHolonomyAt .berry1984QuantumAdiabaticPhase
        physicalBerry1984UpperTwoLevelReadout ∧
      PhysicalBerryTwoLevelAt physicalBerry1984LowerTwoLevelReadout ∧
        PhysicalBerrySpinAt physicalBerry1984HalfIntegerSpinReadout ∧
          PhysicalBerrySpinAt physicalBerry1984IntegerSpinReadout ∧
            PhysicalSourceHolonomyAt .hannay1985ClassicalActionAngleHolonomy
                physicalHannay1985ActionAngleReadout ∧
              PhysicalHannayQuadraticOscillatorAt
                  physicalHannay1985QuadraticOscillatorReadout ∧
                PhysicalHannayRotatingHoopAt
                    physicalHannay1985CircularHoopReadout ∧
                  PhysicalHannayDrivenTopAt
                      physicalHannay1985DrivenTopReadout ∧
                    physicalBerry1984HalfIntegerSpinReadout.encirclingPhaseFactor =
                        -1 ∧
                      physicalBerry1984IntegerSpinReadout.encirclingPhaseFactor =
                          1 ∧
                        physicalHannay1985CircularHoopReadout.extraAngleOverPi =
                            -2 ∧
                          physicalHannay1985ActionAngleReadout.semiclassicalDerivativeRelationProvedInPaper =
                            false := by
  obtain ⟨berry, _⟩ := physical_berry_upper_two_level_holonomy_is_nonvacuous
  obtain ⟨hannay, _⟩ :=
    physical_hannay_integrable_action_angle_holonomy_is_nonvacuous
  exact ⟨berry, physical_berry_lower_two_level_holonomy_is_nonvacuous,
    physical_berry_half_integer_spin_holonomy_is_nonvacuous,
    physical_berry_integer_spin_holonomy_is_nonvacuous, hannay,
    physical_hannay_quadratic_oscillator_holonomy_is_nonvacuous,
    physical_hannay_circular_hoop_holonomy_is_nonvacuous,
    physical_hannay_driven_top_holonomy_is_nonvacuous, rfl, rfl, rfl, rfl⟩

end ModelSensitivity

end AdiabaticHolonomyContext

end PhysicsLogic.Framework
