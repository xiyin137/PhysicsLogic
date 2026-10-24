import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# State-Dispersion Uncertainty

Kennard 1927 and Robertson 1929 independently use the same narrow logical
route. A valid quantum description and prepared state are selected together
with two observables. Paper-local calculations identify the two state
dispersions and the lower bound appropriate to that observable pair and
state. A further paper-local inequality calculation establishes that the
product of the represented dispersions is bounded below by the selected
bound.

The component intentionally does not identify this state-dispersion result
with Heisenberg's operational measurement-accuracy and disturbance argument.
It does not define measurement error, intervention, simultaneous
measurement, commutators, Fourier transforms, Gaussian wave packets, or the
normalization of Planck's constant. Those meanings remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uState uObservable uDispersion uBound uRegime
  uTheory uWorld uDerivation

/--
The selected prepared-state data constrained by one state-dispersion route.
This proof-free type contains no claim that either dispersion represents a
state spread, that the bound is appropriate, or that the product inequality
holds.
-/
structure StateDispersionStructuralConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  leftObservable : Observable
  rightObservable : Observable
  leftDispersion : Dispersion
  rightDispersion : Dispersion
  lowerBound : Bound
  regime : Regime

/-!
The source-sensitive constraint retains the ordinary prepared-state
dispersion constraint together with one typed paper-local derivation and an
independent proposition saying whether that derivation obtains. It stores no
proof of a dispersion readout, lower-bound calculation, or product bound.
-/
structure StateDispersionDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  dispersionConstraint :
    StateDispersionStructuralConstraint
      Description System State Observable Dispersion Bound Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The represented state dispersions, selected lower bound, and product
inequality obtained for one prepared state. Keeping this type distinct from
the constraint prevents a named bound from explaining itself.
-/
structure StateDispersionLowerBoundPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  leftObservable : Observable
  rightObservable : Observable
  leftDispersion : Dispersion
  rightDispersion : Dispersion
  lowerBound : Bound
  regime : Regime

/--
Proof-free data selected for one state-dispersion lower-bound calculation.
Besides the nine physical indices, the model retains exactly the six
proposition-valued relation families used by the shared route. Strict
positivity is deliberately not retained: Robertson's state-dependent bound
may vanish.
-/
structure StateDispersionUncertaintyModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  state : State
  leftObservable : Observable
  rightObservable : Observable
  leftDispersion : Dispersion
  rightDispersion : Dispersion
  lowerBound : Bound
  regime : Regime
  validAt :
    Description → Regime → Prop
  statePreparedAt :
    State → Description → System → Regime → Prop
  observableSelectedAt :
    Observable → Description → System → Regime → Prop
  dispersionRepresentsStateSpreadAt :
    Dispersion → Observable → State → Description → System → Regime → Prop
  lowerBoundForPairInStateAt :
    Bound → Observable → Observable → State →
      Description → System → Regime → Prop
  dispersionProductBoundedBelowAt :
    Dispersion → Dispersion → Bound → State →
      Description → System → Regime → Prop

/-- The containing theory is distinct from the selected calculation model. -/
structure StateDispersionUncertaintyTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    StateDispersionUncertaintyModel
      Description System State Observable Dispersion Bound Regime

/-- The represented physical system is distinct from model and theory. -/
structure StateDispersionUncertaintyWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  world : World
  model :
    StateDispersionUncertaintyModel
      Description System State Observable Dispersion Bound Regime

/-- Exact claims retained by the shared state-dispersion route. -/
inductive StateDispersionUncertaintyClaim where
  | selectedStateDispersionUncertaintySemantics
  | validDescription
  | preparedState
  | leftObservableSelected
  | rightObservableSelected
  | selectedStateObservableSetup
  | dispersionReadoutCalculation
  | leftDispersionRepresentsSpread
  | rightDispersionRepresentsSpread
  | lowerBoundCalculation
  | stateDependentLowerBound
  | productBoundCalculation
  | dispersionProductBound
  | routeApplicable
  | establishedStateDispersionUncertainty
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretations of the shared claims. -/
structure StateDispersionUncertaintyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theoryUsesStateDispersionModel :
    Theory →
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime →
      Prop
  stateDispersionModelRepresentsWorld :
    StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime →
      World → Prop
  theoryClaim :
    Theory →
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime →
      StateDispersionUncertaintyClaim → Prop
  physicalClaim :
    World →
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime →
      StateDispersionUncertaintyClaim → Prop

/--
Neutral proposition-valued semantics for a state-dispersion lower bound.
Exact formulas and observable relations are supplied by paper-local clients.
-/
structure StateDispersionUncertaintyContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Observable : Type uObservable)
    (Dispersion : Type uDispersion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedState : State
  selectedLeftObservable : Observable
  selectedRightObservable : Observable
  selectedLeftDispersion : Dispersion
  selectedRightDispersion : Dispersion
  selectedLowerBound : Bound
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  statePreparedAt :
    State → Description → System → Regime → Prop
  observableSelectedAt :
    Observable → Description → System → Regime → Prop
  dispersionRepresentsStateSpreadAt :
    Dispersion → Observable → State → Description → System → Regime → Prop
  lowerBoundForPairInStateAt :
    Bound → Observable → Observable → State →
      Description → System → Regime → Prop
  dispersionProductBoundedBelowAt :
    Dispersion → Dispersion → Bound → State →
      Description → System → Regime → Prop
  strictlyPositiveBoundAt :
    Bound → Regime → Prop

namespace StateDispersionUncertaintyModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Observable : Type uObservable}
  {Dispersion : Type uDispersion}
  {Bound : Type uBound}
  {Regime : Type uRegime}

def selectedStateDispersionStructuralConstraint
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StateDispersionStructuralConstraint
      Description System State Observable Dispersion Bound Regime where
  description := model.description
  system := model.system
  state := model.state
  leftObservable := model.leftObservable
  rightObservable := model.rightObservable
  leftDispersion := model.leftDispersion
  rightDispersion := model.rightDispersion
  lowerBound := model.lowerBound
  regime := model.regime

/-- The selected dispersion constraint with one paper-local derivation. -/
def selectedStateDispersionDerivationConstraint
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StateDispersionDerivationConstraint
      Description System State Observable Dispersion Bound Regime
        Derivation where
  dispersionConstraint := model.selectedStateDispersionStructuralConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedStateDispersionLowerBoundPhenomenon
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StateDispersionLowerBoundPhenomenon
      Description System State Observable Dispersion Bound Regime where
  description := model.description
  system := model.system
  state := model.state
  leftObservable := model.leftObservable
  rightObservable := model.rightObservable
  leftDispersion := model.leftDispersion
  rightDispersion := model.rightDispersion
  lowerBound := model.lowerBound
  regime := model.regime

/--
The physically typed output explained by the route, separate from the setup
and implication-valued calculations that establish it.
-/
def SelectedStateDispersionLowerBoundPhenomenonAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.dispersionRepresentsStateSpreadAt
      model.leftDispersion model.leftObservable model.state
        model.description model.system model.regime ∧
    model.dispersionRepresentsStateSpreadAt
        model.rightDispersion model.rightObservable model.state
          model.description model.system model.regime ∧
      model.lowerBoundForPairInStateAt
          model.lowerBound model.leftObservable model.rightObservable
            model.state model.description model.system model.regime ∧
        model.dispersionProductBoundedBelowAt
          model.leftDispersion model.rightDispersion model.lowerBound
            model.state model.description model.system model.regime

def SelectedStateObservableSetup
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.statePreparedAt
        model.state model.description model.system model.regime ∧
      model.observableSelectedAt
          model.leftObservable model.description model.system model.regime ∧
        model.observableSelectedAt
          model.rightObservable model.description model.system model.regime

/--
The complete inhabited prepared-state dispersion route, stated directly at
one model instead of through implication-valued calculation contracts.

The proposition keeps the valid prepared-state setup, both selected
observables, both represented state dispersions, the state-dependent lower
bound, and the product inequality together at the same physical indices. It
does not identify Kennard's doubled-variance convention with Robertson's rms
deviations or import either paper's mathematical calculation.
-/
def NonvacuousStateDispersionUncertaintyAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.statePreparedAt
      model.state model.description model.system model.regime ∧
      model.observableSelectedAt
        model.leftObservable model.description model.system model.regime ∧
        model.observableSelectedAt
          model.rightObservable model.description model.system model.regime ∧
          model.dispersionRepresentsStateSpreadAt
            model.leftDispersion model.leftObservable model.state
              model.description model.system model.regime ∧
            model.dispersionRepresentsStateSpreadAt
              model.rightDispersion model.rightObservable model.state
                model.description model.system model.regime ∧
              model.lowerBoundForPairInStateAt
                model.lowerBound model.leftObservable model.rightObservable
                  model.state model.description model.system model.regime ∧
                model.dispersionProductBoundedBelowAt
                  model.leftDispersion model.rightDispersion model.lowerBound
                    model.state model.description model.system model.regime

/--
The paper-local calculation identifying the two quantities as state
dispersions for the selected observables.
-/
def DispersionReadoutCalculation
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.SelectedStateObservableSetup →
    model.dispersionRepresentsStateSpreadAt
        model.leftDispersion model.leftObservable model.state
          model.description model.system model.regime ∧
      model.dispersionRepresentsStateSpreadAt
        model.rightDispersion model.rightObservable model.state
          model.description model.system model.regime

/--
The paper-local calculation fixing the lower-bound value. Robertson's value
may depend on the selected state's commutator mean; Kennard's canonical-pair
value uses his own dispersion normalization.
-/
def LowerBoundCalculation
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.SelectedStateObservableSetup →
    model.lowerBoundForPairInStateAt
      model.lowerBound model.leftObservable model.rightObservable model.state
        model.description model.system model.regime

/--
The imported mathematical inequality calculation. Its exact output is the
product lower-bound relation used by downstream checked deductions.
-/
def DispersionProductCalculation
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.SelectedStateObservableSetup →
    model.dispersionRepresentsStateSpreadAt
        model.leftDispersion model.leftObservable model.state
          model.description model.system model.regime →
      model.dispersionRepresentsStateSpreadAt
          model.rightDispersion model.rightObservable model.state
            model.description model.system model.regime →
        model.lowerBoundForPairInStateAt
            model.lowerBound model.leftObservable model.rightObservable
              model.state model.description model.system model.regime →
          model.dispersionProductBoundedBelowAt
            model.leftDispersion model.rightDispersion model.lowerBound
              model.state model.description model.system model.regime

def TechnicalRouteApplicable
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.SelectedStateObservableSetup ∧
    model.DispersionReadoutCalculation ∧
      model.LowerBoundCalculation ∧
        model.DispersionProductCalculation

end StateDispersionUncertaintyModel

namespace StateDispersionUncertaintyContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Observable : Type uObservable}
  {Dispersion : Type uDispersion}
  {Bound : Type uBound}
  {Regime : Type uRegime}
  (context :
    StateDispersionUncertaintyContext
      Description System State Observable Dispersion Bound Regime)

def modelAt
    (description : Description) (system : System) (state : State)
    (left right : Observable)
    (leftDispersion rightDispersion : Dispersion)
    (lowerBound : Bound) (regime : Regime) :
    StateDispersionUncertaintyModel
      Description System State Observable Dispersion Bound Regime :=
  {
    description := description
    system := system
    state := state
    leftObservable := left
    rightObservable := right
    leftDispersion := leftDispersion
    rightDispersion := rightDispersion
    lowerBound := lowerBound
    regime := regime
    validAt := context.validity.validAt
    statePreparedAt := context.statePreparedAt
    observableSelectedAt := context.observableSelectedAt
    dispersionRepresentsStateSpreadAt :=
      context.dispersionRepresentsStateSpreadAt
    lowerBoundForPairInStateAt := context.lowerBoundForPairInStateAt
    dispersionProductBoundedBelowAt :=
      context.dispersionProductBoundedBelowAt
  }

/--
The unique dispersion model fixed by the context's nine selected physical
values and six route-defining relation families.
-/
def selectedModel :
    StateDispersionUncertaintyModel
      Description System State Observable Dispersion Bound Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedState context.selectedLeftObservable
      context.selectedRightObservable context.selectedLeftDispersion
        context.selectedRightDispersion context.selectedLowerBound
          context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own indices.
-/
def SelectedStateDispersionUncertaintySemanticsAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model = context.selectedModel

def SelectedStateObservableSetupAt
    (_context :
      StateDispersionUncertaintyContext
        Description System State Observable Dispersion Bound Regime)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.SelectedStateObservableSetup

/--
The exactly selected state-dispersion model together with its valid prepared
state and two selected observables, before any dispersion readout, bound, or
product calculation is used.
-/
def SelectedStateDispersionUncertaintySetupAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  context.SelectedStateDispersionUncertaintySemanticsAt model ∧
    context.SelectedStateObservableSetupAt model

def DispersionReadoutCalculationAt
    (_context :
      StateDispersionUncertaintyContext
        Description System State Observable Dispersion Bound Regime)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.DispersionReadoutCalculation

def LowerBoundCalculationAt
    (_context :
      StateDispersionUncertaintyContext
        Description System State Observable Dispersion Bound Regime)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.LowerBoundCalculation

def DispersionProductCalculationAt
    (_context :
      StateDispersionUncertaintyContext
        Description System State Observable Dispersion Bound Regime)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  model.DispersionProductCalculation

def StateDispersionUncertaintyRouteApplicableAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  context.SelectedStateDispersionUncertaintySemanticsAt model ∧
    model.TechnicalRouteApplicable

/-!
The structural projection is route-bounded. Satisfaction requires the exact
context-selected model, valid prepared-state setup, both observable
selections, and all three paper-local calculations. The constraint contains
the selected dispersion and bound values but no proposition identifying or
ordering them. The projection concerns state dispersion, not measurement
error, disturbance, or simultaneous measurement.
-/
def toStructuralExplanationContext
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StructuralExplanationContext
      (StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
      (StateDispersionStructuralConstraint
        Description System State Observable Dispersion Bound Regime)
      (StateDispersionLowerBoundPhenomenon
        Description System State Observable Dispersion Bound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedStateDispersionStructuralConstraint ∧
        regime = model.regime ∧
          context.StateDispersionUncertaintyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedStateDispersionLowerBoundPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedStateDispersionLowerBoundPhenomenonAt

/--
The complete prepared-state calculation route structurally explains the
selected state-dispersion lower-bound phenomenon.
-/
def RouteStructuralStateDispersionBoundExplanationAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedStateDispersionLowerBoundPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary
prepared-state constraint, complete technical route, and lower-bound
phenomenon agree with the neutral projection. Constraint satisfaction also
requires one independently realized paper-local derivation, so the shared
endpoint does not identify Kennard's nonnegative-remainder factorization with
Robertson's Schwarz-commutator calculation.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
      (StateDispersionDerivationConstraint
        Description System State Observable Dispersion Bound Regime
          Derivation)
      (StateDispersionLowerBoundPhenomenon
        Description System State Observable Dispersion Bound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedStateDispersionDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.StateDispersionUncertaintyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedStateDispersionLowerBoundPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedStateDispersionLowerBoundPhenomenonAt

/-- A source-sensitive explanation of the selected dispersion bound. -/
def RouteSourceStructuralStateDispersionBoundExplanationAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedStateDispersionLowerBoundPhenomenon model.regime

def EstablishedStateDispersionUncertaintyAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  context.SelectedStateDispersionUncertaintySemanticsAt model ∧
    model.NonvacuousStateDispersionUncertaintyAt

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StateDispersionUncertaintyTheory
      Theory Description System State Observable Dispersion Bound Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StateDispersionUncertaintyWorld
      World Description System State Observable Dispersion Bound Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) :
    StateDispersionUncertaintyClaim → Prop
  | .selectedStateDispersionUncertaintySemantics =>
      context.SelectedStateDispersionUncertaintySemanticsAt model
  | .validDescription =>
      model.validAt model.description model.regime
  | .preparedState =>
      model.statePreparedAt
        model.state model.description model.system model.regime
  | .leftObservableSelected =>
      model.observableSelectedAt
        model.leftObservable model.description model.system model.regime
  | .rightObservableSelected =>
      model.observableSelectedAt
        model.rightObservable model.description model.system model.regime
  | .selectedStateObservableSetup =>
      context.SelectedStateObservableSetupAt model
  | .dispersionReadoutCalculation =>
      context.DispersionReadoutCalculationAt model
  | .leftDispersionRepresentsSpread =>
      model.dispersionRepresentsStateSpreadAt
        model.leftDispersion model.leftObservable model.state
          model.description model.system model.regime
  | .rightDispersionRepresentsSpread =>
      model.dispersionRepresentsStateSpreadAt
        model.rightDispersion model.rightObservable model.state
          model.description model.system model.regime
  | .lowerBoundCalculation =>
      context.LowerBoundCalculationAt model
  | .stateDependentLowerBound =>
      model.lowerBoundForPairInStateAt
        model.lowerBound model.leftObservable model.rightObservable
          model.state model.description model.system model.regime
  | .productBoundCalculation =>
      context.DispersionProductCalculationAt model
  | .dispersionProductBound =>
      model.dispersionProductBoundedBelowAt
        model.leftDispersion model.rightDispersion model.lowerBound
          model.state model.description model.system model.regime
  | .routeApplicable =>
      context.StateDispersionUncertaintyRouteApplicableAt model
  | .establishedStateDispersionUncertainty =>
      context.EstablishedStateDispersionUncertaintyAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime) :
    TheoryModelContext
      (StateDispersionUncertaintyWorld
        World Description System State Observable Dispersion Bound Regime)
      (StateDispersionUncertaintyTheory
        Theory Description System State Observable Dispersion Bound Regime)
      (StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
      StateDispersionUncertaintyClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedStateDispersionUncertaintySetupAt model ∧
        interpretation.theoryUsesStateDispersionModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedStateDispersionUncertaintySetupAt model ∧
        interpretation.stateDispersionModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedStateDispersionUncertaintySemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesStateDispersionModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.stateDispersionModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime)
    (theory : Theory) (world : World)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedStateDispersionUncertaintyAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime)
    (theory : Theory) (world : World)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime) : Prop :=
  context.EstablishedStateDispersionUncertaintyAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_calculations_make_dispersion_route_applicable
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (selected :
      context.SelectedStateDispersionUncertaintySemanticsAt model)
    (setup :
      context.SelectedStateObservableSetupAt model)
    (dispersionCalculation :
      context.DispersionReadoutCalculationAt model)
    (lowerBoundCalculation :
      context.LowerBoundCalculationAt model)
    (productCalculation :
      context.DispersionProductCalculationAt model) :
    context.StateDispersionUncertaintyRouteApplicableAt model :=
  ⟨selected, setup, dispersionCalculation,
    lowerBoundCalculation, productCalculation⟩

/--
The source-ordered route identifies both dispersions and the lower bound, then
applies the product calculation. It does not consume the output-led
established or nonvacuous endpoint.
-/
theorem applicable_route_establishes_selected_state_dispersion_bound_phenomenon
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (applicable :
      context.StateDispersionUncertaintyRouteApplicableAt model) :
    model.SelectedStateDispersionLowerBoundPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, dispersionCalculation,
      lowerBoundCalculation, productCalculation⟩
  rcases dispersionCalculation setup with ⟨leftSpread, rightSpread⟩
  have bound := lowerBoundCalculation setup
  have product := productCalculation setup leftSpread rightSpread bound
  exact ⟨leftSpread, rightSpread, bound, product⟩

/--
The exact prepared-state route is a satisfied structural constraint that
necessitates the selected state-dispersion lower-bound phenomenon.
-/
theorem applicable_route_realizes_structural_state_dispersion_bound_explanation
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (applicable :
      context.StateDispersionUncertaintyRouteApplicableAt model) :
    context.RouteStructuralStateDispersionBoundExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedStateDispersionStructuralConstraint
        model.selectedStateDispersionLowerBoundPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_state_dispersion_bound_phenomenon
            candidateRoute⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established shared uncertainty or the ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_state_dispersion_bound_explanation
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.StateDispersionUncertaintyRouteApplicableAt model) :
    context.RouteSourceStructuralStateDispersionBoundExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedStateDispersionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedStateDispersionLowerBoundPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_state_dispersion_bound_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_state_dispersion_bound_explanation_exposes_derivation
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralStateDispersionBoundExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary prepared-
state dispersion-bound explanation.
-/
theorem
    source_structural_state_dispersion_bound_explanation_entails_ordinary_explanation
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralStateDispersionBoundExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralStateDispersionBoundExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_state_dispersion_bound_explanation
      satisfied.2.2.2.2

/-- Structural explanation entails the exact selected bound phenomenon. -/
theorem structural_state_dispersion_bound_explanation_entails_phenomenon
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (explanation :
      context.RouteStructuralStateDispersionBoundExplanationAt model) :
    model.SelectedStateDispersionLowerBoundPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedStateDispersionLowerBoundPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_state_dispersion_uncertainty
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (applicable :
      context.StateDispersionUncertaintyRouteApplicableAt model) :
    context.EstablishedStateDispersionUncertaintyAt model := by
  rcases applicable with
    ⟨selected, setup, dispersionCalculation,
      lowerBoundCalculation, productCalculation⟩
  rcases dispersionCalculation setup with ⟨leftSpread, rightSpread⟩
  have bound := lowerBoundCalculation setup
  have product :=
    productCalculation setup leftSpread rightSpread bound
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2,
      leftSpread, rightSpread, bound, product⟩

theorem established_uncertainty_iff_selected_nonvacuous
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime} :
    context.EstablishedStateDispersionUncertaintyAt model ↔
      context.SelectedStateDispersionUncertaintySemanticsAt model ∧
        model.NonvacuousStateDispersionUncertaintyAt :=
  Iff.rfl

theorem established_uncertainty_exposes_selected_state_dispersion_semantics
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (established :
      context.EstablishedStateDispersionUncertaintyAt model) :
    context.SelectedStateDispersionUncertaintySemanticsAt model :=
  established.1

theorem established_uncertainty_exposes_complete_route
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (established :
      context.EstablishedStateDispersionUncertaintyAt model) :
    context.StateDispersionUncertaintyRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, prepared, leftSelected, rightSelected,
      leftSpread, rightSpread, bound, product⟩
  have setup : model.SelectedStateObservableSetup :=
    ⟨valid, prepared, leftSelected, rightSelected⟩
  exact
    ⟨selected, setup,
      (fun _ => ⟨leftSpread, rightSpread⟩),
      (fun _ => bound),
      (fun _ _ _ _ => product)⟩

theorem established_uncertainty_exposes_dispersions_bound_and_product
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (established :
      context.EstablishedStateDispersionUncertaintyAt model) :
    model.dispersionRepresentsStateSpreadAt
        model.leftDispersion model.leftObservable model.state
          model.description model.system model.regime ∧
      model.dispersionRepresentsStateSpreadAt
          model.rightDispersion model.rightObservable model.state
            model.description model.system model.regime ∧
        model.lowerBoundForPairInStateAt
            model.lowerBound model.leftObservable model.rightObservable
              model.state model.description model.system model.regime ∧
          model.dispersionProductBoundedBelowAt
            model.leftDispersion model.rightDispersion model.lowerBound
              model.state model.description model.system model.regime :=
  by
    rcases established with
      ⟨_selected, _valid, _prepared, _leftSelected, _rightSelected,
        leftSpread, rightSpread, bound, product⟩
    exact ⟨leftSpread, rightSpread, bound, product⟩

/--
An established shared result exposes one direct inhabited state-dispersion
model. The implication-valued calculation contracts have already been
consumed; every route-used setup relation and every calculated output now
hold together at one selected physical situation.
-/
theorem
    established_uncertainty_exhibits_nonvacuous_state_dispersion_uncertainty
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (established :
      context.EstablishedStateDispersionUncertaintyAt model) :
    model.NonvacuousStateDispersionUncertaintyAt :=
  established.2

theorem established_uncertainty_realizes_every_shared_claim
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
    (established :
      context.EstablishedStateDispersionUncertaintyAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  rcases established with
    ⟨selected, valid, prepared, leftSelected, rightSelected,
      leftSpread, rightSpread, bound, product⟩
  have setup : model.SelectedStateObservableSetup :=
    ⟨valid, prepared, leftSelected, rightSelected⟩
  have route : context.StateDispersionUncertaintyRouteApplicableAt model :=
    ⟨selected, setup,
      (fun _ => ⟨leftSpread, rightSpread⟩),
      (fun _ => bound),
      (fun _ _ _ _ => product)⟩
  cases claim with
  | selectedStateDispersionUncertaintySemantics => exact selected
  | validDescription => exact valid
  | preparedState => exact prepared
  | leftObservableSelected => exact leftSelected
  | rightObservableSelected => exact rightSelected
  | selectedStateObservableSetup => exact setup
  | dispersionReadoutCalculation => exact route.2.2.1
  | leftDispersionRepresentsSpread => exact leftSpread
  | rightDispersionRepresentsSpread => exact rightSpread
  | lowerBoundCalculation => exact route.2.2.2.1
  | stateDependentLowerBound => exact bound
  | productBoundCalculation => exact route.2.2.2.2
  | dispersionProductBound => exact product
  | routeApplicable => exact route
  | establishedStateDispersionUncertainty =>
      exact
        ⟨selected, valid, prepared, leftSelected, rightSelected,
          leftSpread, rightSpread, bound, product⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime)
    (theory : Theory) (world : World)
    (model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime)
    (selectedSetup :
      context.SelectedStateDispersionUncertaintySetupAt model)
    (theoryUses :
      interpretation.theoryUsesStateDispersionModel theory model)
    (represents :
      interpretation.stateDispersionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime}
    {theory : Theory} {world : World}
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedStateDispersionUncertaintySetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime)
    {theory : Theory} {world : World}
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (established :
      context.EstablishedStateDispersionUncertaintyAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedStateDispersionUncertaintyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_uncertainty_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime}
    {theory : Theory} {world : World}
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (grounded :
      context.TheoryModelGroundedStateDispersionUncertaintyAt
        interpretation theory world model) :
    context.StateDispersionUncertaintyRouteApplicableAt model :=
  context.established_uncertainty_exposes_complete_route grounded.1

theorem grounded_uncertainty_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime}
    {theory : Theory} {world : World}
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (grounded :
      context.TheoryModelGroundedStateDispersionUncertaintyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_uncertainty_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      StateDispersionUncertaintyInterpretation
        Theory World Description System State Observable Dispersion Bound
          Regime)
    {theory : Theory} {world : World}
    {model :
      StateDispersionUncertaintyModel
        Description System State Observable Dispersion Bound Regime}
    (grounded :
      context.TheoryModelGroundedStateDispersionUncertaintyAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelClaims :=
    context.established_uncertainty_realizes_every_shared_claim
      model grounded.1
  have selected := grounded.1.1
  exact
    ⟨grounded.2.1.2 claim ⟨selected, modelClaims claim⟩,
      grounded.2.2.2 claim ⟨selected, modelClaims claim⟩⟩

namespace Countermodels

def completeContext :
    StateDispersionUncertaintyContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedState := ()
  selectedLeftObservable := ()
  selectedRightObservable := ()
  selectedLeftDispersion := ()
  selectedRightDispersion := ()
  selectedLowerBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  statePreparedAt := fun _ _ _ _ => True
  observableSelectedAt := fun _ _ _ _ => True
  dispersionRepresentsStateSpreadAt := fun _ _ _ _ _ _ => True
  lowerBoundForPairInStateAt := fun _ _ _ _ _ _ _ => True
  dispersionProductBoundedBelowAt := fun _ _ _ _ _ _ _ => True
  strictlyPositiveBoundAt := fun _ _ => True

def completeModel :
    StateDispersionUncertaintyModel
      Unit Unit Unit Unit Unit Unit Unit :=
  completeContext.selectedModel

def setupWithoutDispersionReadout :
    StateDispersionUncertaintyContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      dispersionRepresentsStateSpreadAt := fun _ _ _ _ _ _ => False }

def setupWithoutDispersionReadoutModel :
    StateDispersionUncertaintyModel
      Unit Unit Unit Unit Unit Unit Unit :=
  setupWithoutDispersionReadout.selectedModel

theorem a_selected_state_and_observables_do_not_supply_dispersion_readouts :
    setupWithoutDispersionReadout.SelectedStateDispersionUncertaintySemanticsAt
        setupWithoutDispersionReadoutModel ∧
      setupWithoutDispersionReadout.SelectedStateObservableSetupAt
          setupWithoutDispersionReadoutModel ∧
        ¬setupWithoutDispersionReadout.DispersionReadoutCalculationAt
          setupWithoutDispersionReadoutModel := by
  refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
  · intro calculation
    exact (calculation ⟨trivial, trivial, trivial, trivial⟩).1

def readoutsWithoutProductCalculation :
    StateDispersionUncertaintyContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      dispersionProductBoundedBelowAt := fun _ _ _ _ _ _ _ => False }

def readoutsWithoutProductCalculationModel :
    StateDispersionUncertaintyModel
      Unit Unit Unit Unit Unit Unit Unit :=
  readoutsWithoutProductCalculation.selectedModel

theorem represented_dispersions_and_bound_do_not_supply_product_inequality :
    readoutsWithoutProductCalculationModel.dispersionRepresentsStateSpreadAt
        () () () () () () ∧
      readoutsWithoutProductCalculationModel.lowerBoundForPairInStateAt
          () () () () () () () ∧
        ¬readoutsWithoutProductCalculation.DispersionProductCalculationAt
          readoutsWithoutProductCalculationModel := by
  refine ⟨trivial, trivial, ?_⟩
  intro calculation
  exact
    calculation ⟨trivial, trivial, trivial, trivial⟩
      trivial trivial trivial

def zeroBoundContext :
    StateDispersionUncertaintyContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      strictlyPositiveBoundAt := fun _ _ => False }

def zeroBoundModel :
    StateDispersionUncertaintyModel
      Unit Unit Unit Unit Unit Unit Unit :=
  zeroBoundContext.selectedModel

theorem a_state_dispersion_bound_need_not_be_strictly_positive :
    zeroBoundContext.EstablishedStateDispersionUncertaintyAt
        zeroBoundModel ∧
      ¬zeroBoundContext.strictlyPositiveBoundAt () () := by
  constructor
  · exact
      zeroBoundContext
        |>.applicable_route_establishes_state_dispersion_uncertainty
          ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
            fun _ => ⟨trivial, trivial⟩,
            fun _ => trivial,
            fun _ _ _ _ => trivial⟩
  · exact id

/--
A complete structural explanation of the selected lower bound does not make
that bound strictly positive. This preserves Robertson's state-dependent
zero-bound cases.
-/
theorem
    structurally_explained_state_dispersion_bound_need_not_be_strictly_positive :
    zeroBoundContext.RouteStructuralStateDispersionBoundExplanationAt
        zeroBoundModel ∧
      ¬zeroBoundContext.strictlyPositiveBoundAt () () := by
  have applicable :
      zeroBoundContext.StateDispersionUncertaintyRouteApplicableAt
        zeroBoundModel :=
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      (fun _setup => ⟨trivial, trivial⟩),
      (fun _setup => trivial),
      (fun _setup _left _right _bound => trivial)⟩
  exact
    ⟨zeroBoundContext
        |>.applicable_route_realizes_structural_state_dispersion_bound_explanation
          applicable,
      id⟩

/-!
The common prepared-state route, established uncertainty endpoint, and
ordinary structural explanation do not determine whether Kennard's or
Robertson's paper-local derivation obtained.
-/
theorem
    completed_state_dispersion_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completeContext.StateDispersionUncertaintyRouteApplicableAt
        completeModel ∧
      completeContext.EstablishedStateDispersionUncertaintyAt
          completeModel ∧
        completeContext.RouteStructuralStateDispersionBoundExplanationAt
            completeModel ∧
          ¬completeContext.RouteSourceStructuralStateDispersionBoundExplanationAt
            completeModel () (fun _ : Unit => False) := by
  have applicable :
      completeContext.StateDispersionUncertaintyRouteApplicableAt
        completeModel :=
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      (fun _setup => ⟨trivial, trivial⟩),
      (fun _setup => trivial),
      (fun _setup _left _right _bound => trivial)⟩
  have established :=
    completeContext
      |>.applicable_route_establishes_state_dispersion_uncertainty
        applicable
  have ordinary :=
    completeContext
      |>.applicable_route_realizes_structural_state_dispersion_bound_explanation
        applicable
  refine ⟨applicable, established, ordinary, ?_⟩
  intro sourced
  exact
    completeContext
      |>.source_structural_state_dispersion_bound_explanation_exposes_derivation
        sourced

def vacuousCalculationsWithoutSetup :
    StateDispersionUncertaintyContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedState := ()
  selectedLeftObservable := ()
  selectedRightObservable := ()
  selectedLeftDispersion := ()
  selectedRightDispersion := ()
  selectedLowerBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  statePreparedAt := fun _ _ _ _ => True
  observableSelectedAt := fun _ _ _ _ => True
  dispersionRepresentsStateSpreadAt := fun _ _ _ _ _ _ => True
  lowerBoundForPairInStateAt := fun _ _ _ _ _ _ _ => True
  dispersionProductBoundedBelowAt := fun _ _ _ _ _ _ _ => True
  strictlyPositiveBoundAt := fun _ _ => True

def vacuousCalculationsWithoutSetupModel :
    StateDispersionUncertaintyModel
      Unit Unit Unit Unit Unit Unit Unit :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.DispersionReadoutCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.LowerBoundCalculationAt
          vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.DispersionProductCalculationAt
          vacuousCalculationsWithoutSetupModel ∧
      ¬(vacuousCalculationsWithoutSetup
        |>.StateDispersionUncertaintyRouteApplicableAt
          vacuousCalculationsWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1

theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_state_dispersion :
    vacuousCalculationsWithoutSetup.DispersionReadoutCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.LowerBoundCalculationAt
          vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.DispersionProductCalculationAt
          vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetupModel.NonvacuousStateDispersionUncertaintyAt := by
  refine
    ⟨implication_valued_calculations_without_setup_are_not_applicable.1,
      implication_valued_calculations_without_setup_are_not_applicable.2.1,
      implication_valued_calculations_without_setup_are_not_applicable.2.2.1,
      ?_⟩
  simp [
    StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
    vacuousCalculationsWithoutSetupModel, vacuousCalculationsWithoutSetup,
    selectedModel, modelAt]

/--
Represented-dispersion, bound, and product predicates can all be declared
when the selected description is invalid. The phenomenon then obtains, but
there is no prepared-state route or structural explanation.
-/
theorem
    state_dispersion_outputs_without_prepared_state_route_do_not_realize_structural_explanation :
      (vacuousCalculationsWithoutSetup.toStructuralExplanationContext
        vacuousCalculationsWithoutSetupModel).phenomenonObtains
          vacuousCalculationsWithoutSetupModel
            (vacuousCalculationsWithoutSetupModel
              |>.selectedStateDispersionLowerBoundPhenomenon)
          vacuousCalculationsWithoutSetupModel.regime ∧
      ¬(vacuousCalculationsWithoutSetup
        |>.StateDispersionUncertaintyRouteApplicableAt
          vacuousCalculationsWithoutSetupModel) ∧
        ¬(vacuousCalculationsWithoutSetup
          |>.RouteStructuralStateDispersionBoundExplanationAt
            vacuousCalculationsWithoutSetupModel) := by
  have phenomenon :
      (vacuousCalculationsWithoutSetup.toStructuralExplanationContext
        vacuousCalculationsWithoutSetupModel).phenomenonObtains
          vacuousCalculationsWithoutSetupModel
            (vacuousCalculationsWithoutSetupModel
              |>.selectedStateDispersionLowerBoundPhenomenon)
          vacuousCalculationsWithoutSetupModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial, trivial⟩
  have noRoute :
      ¬(vacuousCalculationsWithoutSetup
        |>.StateDispersionUncertaintyRouteApplicableAt
          vacuousCalculationsWithoutSetupModel) := by
    intro applicable
    exact applicable.2.1.1
  have noExplanation :
      ¬(vacuousCalculationsWithoutSetup
        |>.RouteStructuralStateDispersionBoundExplanationAt
          vacuousCalculationsWithoutSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def rejectingInterpretation :
    StateDispersionUncertaintyInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesStateDispersionModel := fun _ _ => False
  stateDispersionModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_uncertainty_does_not_supply_theory_model_grounding :
    completeContext.EstablishedStateDispersionUncertaintyAt
        completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectingInterpretation () () completeModel := by
  constructor
  · exact
      completeContext
        |>.applicable_route_establishes_state_dispersion_uncertainty
          ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
            fun _ => ⟨trivial, trivial⟩,
            fun _ => trivial,
            fun _ _ _ _ => trivial⟩
  · intro grounding
    exact grounding.1.1.2.2

def claimsTrueWithoutRoute :
    StateDispersionUncertaintyInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesStateDispersionModel := fun _ _ => True
  stateDispersionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_prepared_state_setup_cannot_be_theory_model_grounded :
    ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
      claimsTrueWithoutRoute () () vacuousCalculationsWithoutSetupModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

def declaredGroundingWithoutDispersionRoute :
    setupWithoutDispersionReadout.TheoryModelGroundingAt
      claimsTrueWithoutRoute () () setupWithoutDispersionReadoutModel := by
  apply
    setupWithoutDispersionReadout.theory_model_inputs_establish_grounding
      claimsTrueWithoutRoute () () setupWithoutDispersionReadoutModel
  · exact
      ⟨rfl,
        a_selected_state_and_observables_do_not_supply_dispersion_readouts.2.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_dispersion_route :
    setupWithoutDispersionReadout.TheoryModelGroundingAt
        claimsTrueWithoutRoute () () setupWithoutDispersionReadoutModel ∧
      ¬(setupWithoutDispersionReadout
        |>.StateDispersionUncertaintyRouteApplicableAt
          setupWithoutDispersionReadoutModel) := by
  refine ⟨declaredGroundingWithoutDispersionRoute, ?_⟩
  intro applicable
  exact
    a_selected_state_and_observables_do_not_supply_dispersion_readouts.2.2
      applicable.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_dispersion_route :
    let model := vacuousCalculationsWithoutSetupModel
    let theory := theoryAt () model
    let world := worldAt () model
    (∀ claim,
      (vacuousCalculationsWithoutSetup.toTheoryModelContext
        claimsTrueWithoutRoute).theoryEntails theory claim ()) ∧
    (∀ claim,
      (vacuousCalculationsWithoutSetup.toTheoryModelContext
        claimsTrueWithoutRoute).trueIn world claim ()) ∧
    ¬(vacuousCalculationsWithoutSetup
      |>.StateDispersionUncertaintyRouteApplicableAt model) := by
  exact
    ⟨(fun _ => ⟨trivial, trivial⟩),
      (fun _ => ⟨trivial, trivial⟩),
      implication_valued_calculations_without_setup_are_not_applicable.2.2.2⟩

/-!
The sensitivity audit uses a nonvacuous prepared-state realization. It keeps
the two observables and their represented dispersions distinct, fixes one
state-dependent lower bound, and makes every setup and inequality relation
true at the selected data. Strict positivity is realized by this witness but
remains outside the retained model and outside the shared route.
-/
def selectedSemanticsContext :
    StateDispersionUncertaintyContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := true
  selectedSystem := true
  selectedState := true
  selectedLeftObservable := false
  selectedRightObservable := true
  selectedLeftDispersion := false
  selectedRightDispersion := true
  selectedLowerBound := true
  selectedRegime := true
  validity :=
    { validAt := fun description regime =>
        description = true ∧ regime = true }
  statePreparedAt := fun state description system regime =>
    state = true ∧ description = true ∧ system = true ∧ regime = true
  observableSelectedAt := fun _observable description system regime =>
    description = true ∧ system = true ∧ regime = true
  dispersionRepresentsStateSpreadAt :=
    fun dispersion observable state description system regime =>
      ((dispersion = false ∧ observable = false) ∨
          (dispersion = true ∧ observable = true)) ∧
        state = true ∧ description = true ∧ system = true ∧ regime = true
  lowerBoundForPairInStateAt :=
    fun bound left right state description system regime =>
      bound = true ∧ left = false ∧ right = true ∧ state = true ∧
        description = true ∧ system = true ∧ regime = true
  dispersionProductBoundedBelowAt :=
    fun left right bound state description system regime =>
      left = false ∧ right = true ∧ bound = true ∧ state = true ∧
        description = true ∧ system = true ∧ regime = true
  strictlyPositiveBoundAt := fun bound regime =>
    bound = true ∧ regime = true

def selectedSemanticsModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := false }

def changedSystemModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := false }

def changedStateModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with state := false }

def changedLeftObservableModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with leftObservable := true }

def changedRightObservableModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with rightObservable := false }

def changedLeftDispersionModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with leftDispersion := true }

def changedRightDispersionModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with rightDispersion := false }

def changedLowerBoundModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with lowerBound := false }

def changedRegimeModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := false }

def changedValidityModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedStatePreparationModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      statePreparedAt := fun _ _ _ _ => False }

def changedObservableSelectionModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      observableSelectedAt := fun _ _ _ _ => False }

def changedDispersionRepresentationModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      dispersionRepresentsStateSpreadAt := fun _ _ _ _ _ _ => False }

def changedLowerBoundRelationModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      lowerBoundForPairInStateAt := fun _ _ _ _ _ _ _ => False }

def changedProductBoundRelationModel :
    StateDispersionUncertaintyModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      dispersionProductBoundedBelowAt := fun _ _ _ _ _ _ _ => False }

inductive SelectedStateDispersionUncertaintyIndex where
  | description
  | system
  | state
  | leftObservable
  | rightObservable
  | leftDispersion
  | rightDispersion
  | lowerBound
  | regime
deriving DecidableEq, Repr

def mutateSelectedStateDispersionUncertaintyIndex :
    SelectedStateDispersionUncertaintyIndex →
      StateDispersionUncertaintyModel
        Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .state => changedStateModel
  | .leftObservable => changedLeftObservableModel
  | .rightObservable => changedRightObservableModel
  | .leftDispersion => changedLeftDispersionModel
  | .rightDispersion => changedRightDispersionModel
  | .lowerBound => changedLowerBoundModel
  | .regime => changedRegimeModel

inductive StateDispersionUncertaintyRetainedFamily where
  | validAt
  | statePreparedAt
  | observableSelectedAt
  | dispersionRepresentsStateSpreadAt
  | lowerBoundForPairInStateAt
  | dispersionProductBoundedBelowAt
deriving DecidableEq, Repr

def mutateStateDispersionUncertaintyRetainedFamily :
    StateDispersionUncertaintyRetainedFamily →
      StateDispersionUncertaintyModel
        Bool Bool Bool Bool Bool Bool Bool
  | .validAt => changedValidityModel
  | .statePreparedAt => changedStatePreparationModel
  | .observableSelectedAt => changedObservableSelectionModel
  | .dispersionRepresentsStateSpreadAt =>
      changedDispersionRepresentationModel
  | .lowerBoundForPairInStateAt => changedLowerBoundRelationModel
  | .dispersionProductBoundedBelowAt => changedProductBoundRelationModel

theorem
    direct_model_realizes_nonvacuous_state_dispersion_uncertainty :
    selectedSemanticsModel.NonvacuousStateDispersionUncertaintyAt := by
  simp [
    StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_nine_state_dispersion_indices_change_direct_semantics :
    ∀ index : SelectedStateDispersionUncertaintyIndex,
      selectedSemanticsModel.NonvacuousStateDispersionUncertaintyAt ∧
        ¬StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt
          (mutateSelectedStateDispersionUncertaintyIndex index) := by
  intro index
  cases index <;>
    simp [
      mutateSelectedStateDispersionUncertaintyIndex,
      StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
      changedDescriptionModel, changedSystemModel, changedStateModel,
      changedLeftObservableModel, changedRightObservableModel,
      changedLeftDispersionModel, changedRightDispersionModel,
      changedLowerBoundModel, changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_six_state_dispersion_relation_families_change_direct_semantics :
    ∀ family : StateDispersionUncertaintyRetainedFamily,
      selectedSemanticsModel.NonvacuousStateDispersionUncertaintyAt ∧
        ¬StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt
          (mutateStateDispersionUncertaintyRetainedFamily family) := by
  intro family
  cases family <;>
    simp [
      mutateStateDispersionUncertaintyRetainedFamily,
      StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
      changedValidityModel, changedStatePreparationModel,
      changedObservableSelectionModel, changedDispersionRepresentationModel,
      changedLowerBoundRelationModel, changedProductBoundRelationModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem selected_semantics_model_has_nonvacuous_state_dispersion_route :
    selectedSemanticsContext.EstablishedStateDispersionUncertaintyAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.leftObservable ≠
        selectedSemanticsModel.rightObservable ∧
      selectedSemanticsModel.leftDispersion ≠
        selectedSemanticsModel.rightDispersion := by
  simp [EstablishedStateDispersionUncertaintyAt,
    StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
    SelectedStateDispersionUncertaintySemanticsAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_nine_selected_state_dispersion_indices_are_semantically_active :
    let selected := selectedSemanticsModel
    selected.validAt selected.description selected.regime ∧
      ¬changedDescriptionModel.validAt
        changedDescriptionModel.description changedDescriptionModel.regime ∧
      selected.statePreparedAt selected.state selected.description
        selected.system selected.regime ∧
      ¬changedSystemModel.statePreparedAt changedSystemModel.state
        changedSystemModel.description changedSystemModel.system
          changedSystemModel.regime ∧
      selected.statePreparedAt selected.state selected.description
        selected.system selected.regime ∧
      ¬changedStateModel.statePreparedAt changedStateModel.state
        changedStateModel.description changedStateModel.system
          changedStateModel.regime ∧
      selected.lowerBoundForPairInStateAt selected.lowerBound
        selected.leftObservable selected.rightObservable selected.state
          selected.description selected.system selected.regime ∧
      ¬changedLeftObservableModel.lowerBoundForPairInStateAt
        changedLeftObservableModel.lowerBound
          changedLeftObservableModel.leftObservable
            changedLeftObservableModel.rightObservable
              changedLeftObservableModel.state
                changedLeftObservableModel.description
                  changedLeftObservableModel.system
                    changedLeftObservableModel.regime ∧
      selected.lowerBoundForPairInStateAt selected.lowerBound
        selected.leftObservable selected.rightObservable selected.state
          selected.description selected.system selected.regime ∧
      ¬changedRightObservableModel.lowerBoundForPairInStateAt
        changedRightObservableModel.lowerBound
          changedRightObservableModel.leftObservable
            changedRightObservableModel.rightObservable
              changedRightObservableModel.state
                changedRightObservableModel.description
                  changedRightObservableModel.system
                    changedRightObservableModel.regime ∧
      selected.dispersionRepresentsStateSpreadAt selected.leftDispersion
        selected.leftObservable selected.state selected.description
          selected.system selected.regime ∧
      ¬changedLeftDispersionModel.dispersionRepresentsStateSpreadAt
        changedLeftDispersionModel.leftDispersion
          changedLeftDispersionModel.leftObservable
            changedLeftDispersionModel.state
              changedLeftDispersionModel.description
                changedLeftDispersionModel.system
                  changedLeftDispersionModel.regime ∧
      selected.dispersionRepresentsStateSpreadAt selected.rightDispersion
        selected.rightObservable selected.state selected.description
          selected.system selected.regime ∧
      ¬changedRightDispersionModel.dispersionRepresentsStateSpreadAt
        changedRightDispersionModel.rightDispersion
          changedRightDispersionModel.rightObservable
            changedRightDispersionModel.state
              changedRightDispersionModel.description
                changedRightDispersionModel.system
                  changedRightDispersionModel.regime ∧
      selected.lowerBoundForPairInStateAt selected.lowerBound
        selected.leftObservable selected.rightObservable selected.state
          selected.description selected.system selected.regime ∧
      ¬changedLowerBoundModel.lowerBoundForPairInStateAt
        changedLowerBoundModel.lowerBound changedLowerBoundModel.leftObservable
          changedLowerBoundModel.rightObservable changedLowerBoundModel.state
            changedLowerBoundModel.description changedLowerBoundModel.system
              changedLowerBoundModel.regime ∧
      selected.validAt selected.description selected.regime ∧
      ¬changedRegimeModel.validAt
        changedRegimeModel.description changedRegimeModel.regime := by
  dsimp
  simp [selectedSemanticsModel, changedDescriptionModel, changedSystemModel,
    changedStateModel, changedLeftObservableModel,
    changedRightObservableModel, changedLeftDispersionModel,
    changedRightDispersionModel, changedLowerBoundModel, changedRegimeModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_state_dispersion_relations_change_selected_route_semantics :
    let selected := selectedSemanticsModel
    selected.validAt true true ∧
      ¬changedValidityModel.validAt true true ∧
      selected.statePreparedAt true true true true ∧
      ¬changedStatePreparationModel.statePreparedAt true true true true ∧
      selected.observableSelectedAt false true true true ∧
      ¬changedObservableSelectionModel.observableSelectedAt
        false true true true ∧
      selected.dispersionRepresentsStateSpreadAt
        false false true true true true ∧
      ¬changedDispersionRepresentationModel.dispersionRepresentsStateSpreadAt
        false false true true true true ∧
      selected.lowerBoundForPairInStateAt
        true false true true true true true ∧
      ¬changedLowerBoundRelationModel.lowerBoundForPairInStateAt
        true false true true true true true ∧
      selected.dispersionProductBoundedBelowAt
        false true true true true true true ∧
      ¬changedProductBoundRelationModel.dispersionProductBoundedBelowAt
        false true true true true true true := by
  dsimp
  simp [selectedSemanticsModel, changedValidityModel,
    changedStatePreparationModel, changedObservableSelectionModel,
    changedDispersionRepresentationModel, changedLowerBoundRelationModel,
    changedProductBoundRelationModel, selectedSemanticsContext, selectedModel,
    modelAt]

theorem all_nine_selected_state_dispersion_indices_are_observable :
    selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedStateModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLeftObservableModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRightObservableModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLeftDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRightDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLowerBoundModel) ∧
      ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.state) selected
    simp [changedStateModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.leftObservable) selected
    simp [changedLeftObservableModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.rightObservable) selected
    simp [changedRightObservableModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.leftDispersion) selected
    simp [changedLeftDispersionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.rightDispersion) selected
    simp [changedRightDispersionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.lowerBound) selected
    simp [changedLowerBoundModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_state_dispersion_relations_are_not_semantically_inert :
    ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
          changedStatePreparationModel ∧
        ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
            changedObservableSelectionModel ∧
          ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
              changedDispersionRepresentationModel ∧
            ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
                changedLowerBoundRelationModel ∧
              ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
                changedProductBoundRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.validAt true true) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.statePreparedAt true true true true)
        selected
    simp [changedStatePreparationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.observableSelectedAt false true true true)
        selected
    simp [changedObservableSelectionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.dispersionRepresentsStateSpreadAt
            false false true true true true)
        selected
    simp [changedDispersionRepresentationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.lowerBoundForPairInStateAt
            true false true true true true true)
        selected
    simp [changedLowerBoundRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.dispersionProductBoundedBelowAt
            false true true true true true true)
        selected
    simp [changedProductBoundRelationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_state_dispersion_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedStateModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLeftObservableModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRightObservableModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLeftDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRightDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedLowerBoundModel) ∧
      ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedRegimeModel) ∧
    (¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
          changedStatePreparationModel ∧
        ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
            changedObservableSelectionModel ∧
          ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
              changedDispersionRepresentationModel ∧
            ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
                changedLowerBoundRelationModel ∧
              ¬selectedSemanticsContext.SelectedStateDispersionUncertaintySemanticsAt
                changedProductBoundRelationModel) :=
  ⟨all_nine_selected_state_dispersion_indices_are_observable,
    selected_state_dispersion_relations_are_not_semantically_inert⟩

inductive PhysicalDispersionDescription where
  | kennardTransformationMechanics
  | robertsonOperatorMechanics
deriving DecidableEq

inductive PhysicalDispersionSystem where
  | canonicalParticle
  | angularMomentumSystem
deriving DecidableEq

inductive PhysicalPreparedDispersionState where
  | gaussianWavePacket
  | zeroCommutatorExpectationState
deriving DecidableEq

inductive PhysicalDispersionObservable where
  | position
  | momentum
  | angularMomentumX
  | angularMomentumY
deriving DecidableEq

inductive PhysicalStateDispersion where
  | kennardCoordinatePrecision
  | kennardMomentumPrecision
  | robertsonAngularXDeviation
  | robertsonAngularYDeviation
deriving DecidableEq

inductive PhysicalDispersionLowerBound where
  | positiveCanonicalBound
  | zeroCommutatorExpectationBound
deriving DecidableEq

inductive PhysicalDispersionRegime where
  | canonicalTransformationPair
  | angularMomentumZeroMeanCommutator
deriving DecidableEq

def physicalKennardDispersionContext :
    StateDispersionUncertaintyContext
      PhysicalDispersionDescription PhysicalDispersionSystem
      PhysicalPreparedDispersionState PhysicalDispersionObservable
      PhysicalStateDispersion PhysicalDispersionLowerBound
      PhysicalDispersionRegime where
  selectedDescription := .kennardTransformationMechanics
  selectedSystem := .canonicalParticle
  selectedState := .gaussianWavePacket
  selectedLeftObservable := .position
  selectedRightObservable := .momentum
  selectedLeftDispersion := .kennardCoordinatePrecision
  selectedRightDispersion := .kennardMomentumPrecision
  selectedLowerBound := .positiveCanonicalBound
  selectedRegime := .canonicalTransformationPair
  validity := {
    validAt := fun description regime =>
      match description, regime with
      | .kennardTransformationMechanics, .canonicalTransformationPair => True
      | .robertsonOperatorMechanics, .angularMomentumZeroMeanCommutator => True
      | _, _ => False
  }
  statePreparedAt := fun state description system regime =>
    match state, description, system, regime with
    | .gaussianWavePacket, .kennardTransformationMechanics,
        .canonicalParticle, .canonicalTransformationPair => True
    | .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
        .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
    | _, _, _, _ => False
  observableSelectedAt := fun observable description system regime =>
    match observable, description, system, regime with
    | .position, .kennardTransformationMechanics,
        .canonicalParticle, .canonicalTransformationPair => True
    | .momentum, .kennardTransformationMechanics,
        .canonicalParticle, .canonicalTransformationPair => True
    | .angularMomentumX, .robertsonOperatorMechanics,
        .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
    | .angularMomentumY, .robertsonOperatorMechanics,
        .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
    | _, _, _, _ => False
  dispersionRepresentsStateSpreadAt :=
    fun dispersion observable state description system regime =>
      match dispersion, observable, state, description, system, regime with
      | .kennardCoordinatePrecision, .position, .gaussianWavePacket,
          .kennardTransformationMechanics, .canonicalParticle,
          .canonicalTransformationPair => True
      | .kennardMomentumPrecision, .momentum, .gaussianWavePacket,
          .kennardTransformationMechanics, .canonicalParticle,
          .canonicalTransformationPair => True
      | .robertsonAngularXDeviation, .angularMomentumX,
          .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
          .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
      | .robertsonAngularYDeviation, .angularMomentumY,
          .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
          .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
      | _, _, _, _, _, _ => False
  lowerBoundForPairInStateAt :=
    fun bound left right state description system regime =>
      match bound, left, right, state, description, system, regime with
      | .positiveCanonicalBound, .position, .momentum, .gaussianWavePacket,
          .kennardTransformationMechanics, .canonicalParticle,
          .canonicalTransformationPair => True
      | .zeroCommutatorExpectationBound, .angularMomentumX, .angularMomentumY,
          .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
          .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
      | _, _, _, _, _, _, _ => False
  dispersionProductBoundedBelowAt :=
    fun left right bound state description system regime =>
      match left, right, bound, state, description, system, regime with
      | .kennardCoordinatePrecision, .kennardMomentumPrecision,
          .positiveCanonicalBound, .gaussianWavePacket,
          .kennardTransformationMechanics, .canonicalParticle,
          .canonicalTransformationPair => True
      | .robertsonAngularXDeviation, .robertsonAngularYDeviation,
          .zeroCommutatorExpectationBound, .zeroCommutatorExpectationState,
          .robertsonOperatorMechanics, .angularMomentumSystem,
          .angularMomentumZeroMeanCommutator => True
      | _, _, _, _, _, _, _ => False
  strictlyPositiveBoundAt := fun bound regime =>
    match bound, regime with
    | .positiveCanonicalBound, .canonicalTransformationPair => True
    | _, _ => False

def physicalKennardDispersionModel :=
  physicalKennardDispersionContext.selectedModel

def physicalPreparedWithoutSpreadContext :=
  { physicalKennardDispersionContext with
    dispersionRepresentsStateSpreadAt :=
      fun dispersion observable state description system regime =>
        match dispersion, observable, state, description, system, regime with
        | .robertsonAngularXDeviation, .angularMomentumX,
            .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
            .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
        | .robertsonAngularYDeviation, .angularMomentumY,
            .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
            .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
        | _, _, _, _, _, _ => False }

def physicalPreparedWithoutSpreadModel :=
  physicalPreparedWithoutSpreadContext.selectedModel

def physicalSpreadWithoutProductContext :=
  { physicalKennardDispersionContext with
    dispersionProductBoundedBelowAt :=
      fun left right bound state description system regime =>
        match left, right, bound, state, description, system, regime with
        | .robertsonAngularXDeviation, .robertsonAngularYDeviation,
            .zeroCommutatorExpectationBound,
            .zeroCommutatorExpectationState, .robertsonOperatorMechanics,
            .angularMomentumSystem, .angularMomentumZeroMeanCommutator => True
        | _, _, _, _, _, _, _ => False }

def physicalSpreadWithoutProductModel :=
  physicalSpreadWithoutProductContext.selectedModel

def robertsonZeroBoundControlContext :
    StateDispersionUncertaintyContext
      PhysicalDispersionDescription PhysicalDispersionSystem
      PhysicalPreparedDispersionState PhysicalDispersionObservable
      PhysicalStateDispersion PhysicalDispersionLowerBound
      PhysicalDispersionRegime :=
  { physicalKennardDispersionContext with
    selectedDescription := .robertsonOperatorMechanics
    selectedSystem := .angularMomentumSystem
    selectedState := .zeroCommutatorExpectationState
    selectedLeftObservable := .angularMomentumX
    selectedRightObservable := .angularMomentumY
    selectedLeftDispersion := .robertsonAngularXDeviation
    selectedRightDispersion := .robertsonAngularYDeviation
    selectedLowerBound := .zeroCommutatorExpectationBound
    selectedRegime := .angularMomentumZeroMeanCommutator }

def robertsonZeroBoundControlModel :=
  robertsonZeroBoundControlContext.selectedModel

theorem
    state_dispersion_distinguishes_preparations_observables_spreads_bounds_and_zero_controls :
    physicalKennardDispersionModel.state ≠
        robertsonZeroBoundControlModel.state ∧
      physicalKennardDispersionModel.leftObservable ≠
          robertsonZeroBoundControlModel.leftObservable ∧
        physicalKennardDispersionModel.rightObservable ≠
            robertsonZeroBoundControlModel.rightObservable ∧
          physicalKennardDispersionModel.leftDispersion ≠
              robertsonZeroBoundControlModel.leftDispersion ∧
            physicalKennardDispersionModel.lowerBound ≠
                robertsonZeroBoundControlModel.lowerBound ∧
              physicalPreparedWithoutSpreadModel.statePreparedAt
                  .gaussianWavePacket .kennardTransformationMechanics
                    .canonicalParticle .canonicalTransformationPair ∧
                ¬physicalPreparedWithoutSpreadModel.dispersionRepresentsStateSpreadAt
                    .kennardCoordinatePrecision .position .gaussianWavePacket
                      .kennardTransformationMechanics .canonicalParticle
                        .canonicalTransformationPair ∧
                  physicalSpreadWithoutProductModel.lowerBoundForPairInStateAt
                      .positiveCanonicalBound .position .momentum
                        .gaussianWavePacket .kennardTransformationMechanics
                          .canonicalParticle .canonicalTransformationPair ∧
                    ¬physicalSpreadWithoutProductModel.dispersionProductBoundedBelowAt
                        .kennardCoordinatePrecision .kennardMomentumPrecision
                          .positiveCanonicalBound .gaussianWavePacket
                            .kennardTransformationMechanics .canonicalParticle
                              .canonicalTransformationPair ∧
                      physicalKennardDispersionContext.EstablishedStateDispersionUncertaintyAt
                          physicalKennardDispersionModel ∧
                        robertsonZeroBoundControlContext.EstablishedStateDispersionUncertaintyAt
                            robertsonZeroBoundControlModel ∧
                          ¬robertsonZeroBoundControlContext.strictlyPositiveBoundAt
                              .zeroCommutatorExpectationBound
                                .angularMomentumZeroMeanCommutator := by
  simp [physicalKennardDispersionModel, robertsonZeroBoundControlModel,
    physicalPreparedWithoutSpreadModel, physicalSpreadWithoutProductModel,
    physicalKennardDispersionContext, physicalPreparedWithoutSpreadContext,
    physicalSpreadWithoutProductContext, robertsonZeroBoundControlContext,
    EstablishedStateDispersionUncertaintyAt,
    SelectedStateDispersionUncertaintySemanticsAt,
    StateDispersionUncertaintyModel.NonvacuousStateDispersionUncertaintyAt,
    selectedModel, modelAt]

/-- The original sources for physically inequivalent prepared-state bounds. -/
inductive PhysicalUncertaintySource where
  | kennard1927
  | robertson1929
deriving DecidableEq, Repr

/-- Each constructor denotes a separately realized source calculation. -/
inductive PhysicalUncertaintyDerivation where
  | fourierAmplitudeAndDoubledVarianceGaussianMinimum
  | arbitraryAmplitudeFactorizationAndNonnegativeRemainder
  | oneParticleLinearOperatorSchwarzCommutator
  | angularMomentumQuantumNumberSpecialization
deriving DecidableEq, Repr

inductive PhysicalUncertaintyBranch where
  | kennardGaussianMinimum
  | kennardGeneralPreparedStateBound
  | kennardAlternativeExactObservations
  | kennardClassicalCenterWithInitialSpread
  | robertsonCanonicalCommutatorSpecialization
  | robertsonAngularZeroCommutator
  | robertsonAngularExtremalSaturation
deriving DecidableEq, Repr

inductive PhysicalUncertaintyScopeClaim where
  | sourceQualifiedPreparedStateDispersionBound
  | kennardGaussianEqualityProvesGeneralInequality
  | kennardAlternativeExactObservationsAreJoint
  | kennardPreparedStateBoundAloneProvesMeasurementDisturbance
  | kennardClassicalPacketCenterEliminatesInitialSpread
  | robertsonEveryStateHasStrictlyPositiveBound
  | robertsonPolynomialMomentumProofAppearsInLetter
  | robertsonPreparedStateBoundIsApparatusErrorDisturbance
  | robertsonAngularMomentumBoundHasNoSaturatingState
deriving DecidableEq, Repr

/--
Source-valued physics, kept outside the deliberately narrower reusable
prepared-state interface. Imported Fourier, operator-domain, and Schwarz
calculations are recorded as physical premises rather than proved here.
-/
structure PhysicalUncertaintySourceReadout where
  source : PhysicalUncertaintySource
  derivation : PhysicalUncertaintyDerivation
  branch : PhysicalUncertaintyBranch
  planckConstantValue : Real
  coordinateAmplitudeSampleValue : Complex
  momentumAmplitudeSampleValue : Complex
  coordinateProbabilityDensityValue : Real
  momentumProbabilityDensityValue : Real
  coordinateVarianceValue : Real
  momentumVarianceValue : Real
  coordinatePrecisionValue : Real
  momentumPrecisionValue : Real
  precisionProductValue : Real
  canonicalPrecisionLowerBoundValue : Real
  canonicalRmsLowerBoundValue : Real
  canonicalRmsProductValue : Real
  gaussianQuadraticImaginaryCoefficientValue : Real
  nonnegativeFactorizationRemainderValue : Real
  selectedAmplitudeCaseCount : Nat
  factorizedAmplitudeCaseCount : Nat
  leftObservableMeanValue : Real
  rightObservableMeanValue : Real
  leftObservableVarianceValue : Real
  rightObservableVarianceValue : Real
  leftRmsDeviationValue : Real
  rightRmsDeviationValue : Real
  commutatorExpectationMagnitudeValue : Real
  operatorLowerBoundValue : Real
  angularLQuantumNumberValue : Nat
  angularMQuantumNumberValue : Nat
  angularPlanckUnitValue : Real
  angularThirdComponentMeanValue : Real
  angularTotalSquareValue : Real
  angularXVarianceValue : Real
  angularYVarianceValue : Real
  amplitudesTransformationRelated : Bool
  bothAmplitudesNormalized : Bool
  squareModulusProbabilityInterpretationRetained : Bool
  kennardDoubledVarianceConventionRetained : Bool
  gaussianMinimumSaturatesBound : Bool
  arbitraryAmplitudeFactorizationRetained : Bool
  factorizationRemainderNonnegative : Bool
  boundEstablishedForAllSelectedAmplitudes : Bool
  gaussianEqualityAloneEstablishesGeneralBound : Bool
  exactCoordinateObservationAvailable : Bool
  exactMomentumObservationAvailable : Bool
  exactObservationsMutuallyExclusive : Bool
  exactObservationsJointlyAvailable : Bool
  limitedJointObservationRequiresSeparateInterpretation : Bool
  stateDispersionAloneEstablishesMeasurementDisturbance : Bool
  packetCenterFollowsClassicalMotion : Bool
  initialCanonicalDispersionUnavoidable : Bool
  classicalCenterEliminatesInitialDispersion : Bool
  stateNormalized : Bool
  observablesHermitian : Bool
  integrationByPartsBoundaryTermVanishes : Bool
  schwarzInequalityApplied : Bool
  proofOperatorsLinearInMomenta : Bool
  polynomialMomentumExtensionClaimed : Bool
  polynomialMomentumExtensionProvedInLetter : Bool
  canonicalConjugateSpecializationRetained : Bool
  angularMomentumCommutatorRetained : Bool
  zeroCommutatorExpectationStateAdmissible : Bool
  everyStateBoundStrictlyPositive : Bool
  stateDispersionIsApparatusErrorDisturbance : Bool
  angularExtremalStateSaturatesBound : Bool

/-- Kennard's actual doubled-variance normalization and amplitude probabilities. -/
def PhysicalKennardTransformationPrecisionAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  readout.source = .kennard1927 ∧
    (readout.derivation =
        .fourierAmplitudeAndDoubledVarianceGaussianMinimum ∨
      readout.derivation =
        .arbitraryAmplitudeFactorizationAndNonnegativeRemainder) ∧
      (readout.branch = .kennardGaussianMinimum ∨
        readout.branch = .kennardGeneralPreparedStateBound ∨
          readout.branch = .kennardAlternativeExactObservations ∨
            readout.branch = .kennardClassicalCenterWithInitialSpread) ∧
        0 < readout.planckConstantValue ∧
          readout.coordinateProbabilityDensityValue =
              Complex.normSq readout.coordinateAmplitudeSampleValue ∧
            readout.momentumProbabilityDensityValue =
                Complex.normSq readout.momentumAmplitudeSampleValue ∧
              0 < readout.coordinateVarianceValue ∧
                0 < readout.momentumVarianceValue ∧
                  0 < readout.coordinatePrecisionValue ∧
                    0 < readout.momentumPrecisionValue ∧
                      readout.coordinatePrecisionValue ^ 2 =
                          2 * readout.coordinateVarianceValue ∧
                        readout.momentumPrecisionValue ^ 2 =
                            2 * readout.momentumVarianceValue ∧
                          readout.precisionProductValue =
                              readout.coordinatePrecisionValue *
                                readout.momentumPrecisionValue ∧
                            readout.canonicalPrecisionLowerBoundValue =
                                readout.planckConstantValue /
                                  (2 * Real.pi) ∧
                              readout.canonicalRmsLowerBoundValue =
                                  readout.planckConstantValue /
                                    (4 * Real.pi) ∧
                                readout.canonicalRmsProductValue =
                                    readout.precisionProductValue / 2 ∧
                                  readout.canonicalPrecisionLowerBoundValue ≤
                                      readout.precisionProductValue ∧
                                    readout.amplitudesTransformationRelated =
                                        true ∧
                                      readout.bothAmplitudesNormalized = true ∧
                                        readout.squareModulusProbabilityInterpretationRetained =
                                            true ∧
                                          readout.kennardDoubledVarianceConventionRetained =
                                            true

/-- Gaussian equality is a special source branch, not the arbitrary-state proof. -/
def PhysicalKennardGaussianMinimumAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalKennardTransformationPrecisionAt readout ∧
    readout.derivation =
        .fourierAmplitudeAndDoubledVarianceGaussianMinimum ∧
      readout.branch = .kennardGaussianMinimum ∧
        readout.gaussianQuadraticImaginaryCoefficientValue = 0 ∧
          readout.precisionProductValue =
              readout.canonicalPrecisionLowerBoundValue ∧
            readout.gaussianMinimumSaturatesBound = true ∧
              readout.gaussianEqualityAloneEstablishesGeneralBound = false

/-- Kennard's genuine general proof requires the factorization and remainder. -/
def PhysicalKennardGeneralFactorizedBoundAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalKennardTransformationPrecisionAt readout ∧
    readout.derivation =
        .arbitraryAmplitudeFactorizationAndNonnegativeRemainder ∧
      (readout.branch = .kennardGeneralPreparedStateBound ∨
        readout.branch = .kennardAlternativeExactObservations ∨
          readout.branch = .kennardClassicalCenterWithInitialSpread) ∧
        0 ≤ readout.nonnegativeFactorizationRemainderValue ∧
          readout.precisionProductValue =
              readout.canonicalPrecisionLowerBoundValue +
                readout.nonnegativeFactorizationRemainderValue ∧
            0 < readout.selectedAmplitudeCaseCount ∧
              readout.selectedAmplitudeCaseCount =
                  readout.factorizedAmplitudeCaseCount ∧
                readout.arbitraryAmplitudeFactorizationRetained = true ∧
                  readout.factorizationRemainderNonnegative = true ∧
                    readout.boundEstablishedForAllSelectedAmplitudes =
                        true ∧
                      readout.gaussianEqualityAloneEstablishesGeneralBound =
                        false

/-- Exact coordinate and momentum observations are alternatives, not one run. -/
def PhysicalKennardAlternativeExactObservationsAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalKennardGeneralFactorizedBoundAt readout ∧
    readout.branch = .kennardAlternativeExactObservations ∧
      readout.exactCoordinateObservationAvailable = true ∧
        readout.exactMomentumObservationAvailable = true ∧
          readout.exactObservationsMutuallyExclusive = true ∧
            readout.exactObservationsJointlyAvailable = false ∧
              readout.limitedJointObservationRequiresSeparateInterpretation =
                  true ∧
                readout.stateDispersionAloneEstablishesMeasurementDisturbance =
                  false

/-- Classical packet-center motion does not erase the initial quantum spread. -/
def PhysicalKennardClassicalCenterAndInitialSpreadAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalKennardGeneralFactorizedBoundAt readout ∧
    readout.branch = .kennardClassicalCenterWithInitialSpread ∧
      0 < readout.coordinateVarianceValue ∧
        0 < readout.momentumVarianceValue ∧
          readout.packetCenterFollowsClassicalMotion = true ∧
            readout.initialCanonicalDispersionUnavoidable = true ∧
              readout.classicalCenterEliminatesInitialDispersion = false

/-- Robertson's printed proof hypotheses and state-dependent rms bound. -/
def PhysicalRobertsonOperatorProofAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  readout.source = .robertson1929 ∧
    (readout.derivation =
        .oneParticleLinearOperatorSchwarzCommutator ∨
      readout.derivation =
        .angularMomentumQuantumNumberSpecialization) ∧
      (readout.branch = .robertsonCanonicalCommutatorSpecialization ∨
        readout.branch = .robertsonAngularZeroCommutator ∨
          readout.branch = .robertsonAngularExtremalSaturation) ∧
        0 < readout.planckConstantValue ∧
          0 ≤ readout.leftObservableVarianceValue ∧
            0 ≤ readout.rightObservableVarianceValue ∧
              0 ≤ readout.leftRmsDeviationValue ∧
                0 ≤ readout.rightRmsDeviationValue ∧
                  readout.leftRmsDeviationValue ^ 2 =
                      readout.leftObservableVarianceValue ∧
                    readout.rightRmsDeviationValue ^ 2 =
                        readout.rightObservableVarianceValue ∧
                      0 ≤ readout.commutatorExpectationMagnitudeValue ∧
                        readout.operatorLowerBoundValue =
                            readout.commutatorExpectationMagnitudeValue / 2 ∧
                          readout.operatorLowerBoundValue ≤
                              readout.leftRmsDeviationValue *
                                readout.rightRmsDeviationValue ∧
                            readout.stateNormalized = true ∧
                              readout.observablesHermitian = true ∧
                                readout.integrationByPartsBoundaryTermVanishes =
                                    true ∧
                                  readout.schwarzInequalityApplied = true ∧
                                    readout.proofOperatorsLinearInMomenta =
                                        true ∧
                                      readout.polynomialMomentumExtensionClaimed =
                                          true ∧
                                        readout.polynomialMomentumExtensionProvedInLetter =
                                            false ∧
                                          readout.everyStateBoundStrictlyPositive =
                                              false ∧
                                            readout.stateDispersionIsApparatusErrorDisturbance =
                                              false

/-- The conjugate specialization has Robertson's h/(4 pi), not Kennard's precision bound. -/
def PhysicalRobertsonCanonicalCommutatorAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalRobertsonOperatorProofAt readout ∧
    readout.derivation =
        .oneParticleLinearOperatorSchwarzCommutator ∧
      readout.branch = .robertsonCanonicalCommutatorSpecialization ∧
        readout.commutatorExpectationMagnitudeValue =
            readout.planckConstantValue / (2 * Real.pi) ∧
          readout.operatorLowerBoundValue =
              readout.planckConstantValue / (4 * Real.pi) ∧
            readout.canonicalConjugateSpecializationRetained = true

/-- Robertson's angular example retains the actual component and quantum numbers. -/
def PhysicalRobertsonAngularMomentumAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalRobertsonOperatorProofAt readout ∧
    readout.derivation = .angularMomentumQuantumNumberSpecialization ∧
      (readout.branch = .robertsonAngularZeroCommutator ∨
        readout.branch = .robertsonAngularExtremalSaturation) ∧
        readout.angularMQuantumNumberValue ≤
            readout.angularLQuantumNumberValue ∧
          readout.angularPlanckUnitValue =
              readout.planckConstantValue / (2 * Real.pi) ∧
            readout.angularThirdComponentMeanValue =
                (readout.angularMQuantumNumberValue : Real) *
                  readout.angularPlanckUnitValue ∧
              readout.angularTotalSquareValue =
                  (readout.angularLQuantumNumberValue : Real) *
                    ((readout.angularLQuantumNumberValue : Real) + 1) *
                      readout.angularPlanckUnitValue ^ 2 ∧
                readout.angularXVarianceValue =
                    (readout.angularTotalSquareValue -
                      readout.angularThirdComponentMeanValue ^ 2) / 2 ∧
                  readout.angularYVarianceValue =
                      readout.angularXVarianceValue ∧
                    readout.leftObservableVarianceValue =
                        readout.angularXVarianceValue ∧
                      readout.rightObservableVarianceValue =
                          readout.angularYVarianceValue ∧
                        readout.commutatorExpectationMagnitudeValue =
                            readout.angularPlanckUnitValue *
                              |readout.angularThirdComponentMeanValue| ∧
                          readout.angularMQuantumNumberValue *
                              (readout.angularMQuantumNumberValue + 1) ≤
                            readout.angularLQuantumNumberValue *
                              (readout.angularLQuantumNumberValue + 1) ∧
                            readout.angularMomentumCommutatorRetained = true

/-- A valid angular state can have zero commutator expectation and zero bound. -/
def PhysicalRobertsonZeroCommutatorBoundAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalRobertsonAngularMomentumAt readout ∧
    readout.branch = .robertsonAngularZeroCommutator ∧
      readout.angularMQuantumNumberValue = 0 ∧
        readout.angularThirdComponentMeanValue = 0 ∧
          readout.commutatorExpectationMagnitudeValue = 0 ∧
            readout.operatorLowerBoundValue = 0 ∧
              0 < readout.leftRmsDeviationValue ∧
                0 < readout.rightRmsDeviationValue ∧
                  readout.zeroCommutatorExpectationStateAdmissible = true ∧
                    readout.everyStateBoundStrictlyPositive = false

/-- The extremal m=l state actually saturates Robertson's angular inequality. -/
def PhysicalRobertsonExtremalAngularSaturationAt
    (readout : PhysicalUncertaintySourceReadout) : Prop :=
  PhysicalRobertsonAngularMomentumAt readout ∧
    readout.branch = .robertsonAngularExtremalSaturation ∧
      0 < readout.angularMQuantumNumberValue ∧
        readout.angularMQuantumNumberValue =
            readout.angularLQuantumNumberValue ∧
          0 < readout.operatorLowerBoundValue ∧
            readout.leftRmsDeviationValue *
                readout.rightRmsDeviationValue =
              readout.operatorLowerBoundValue ∧
              readout.angularExtremalStateSaturatesBound = true

noncomputable def physicalKennard1927GaussianMinimumReadout :
    PhysicalUncertaintySourceReadout where
  source := .kennard1927
  derivation := .fourierAmplitudeAndDoubledVarianceGaussianMinimum
  branch := .kennardGaussianMinimum
  planckConstantValue := 2 * Real.pi
  coordinateAmplitudeSampleValue := 1
  momentumAmplitudeSampleValue := 1
  coordinateProbabilityDensityValue := 1
  momentumProbabilityDensityValue := 1
  coordinateVarianceValue := 1 / 2
  momentumVarianceValue := 1 / 2
  coordinatePrecisionValue := 1
  momentumPrecisionValue := 1
  precisionProductValue := 1
  canonicalPrecisionLowerBoundValue := 1
  canonicalRmsLowerBoundValue := 1 / 2
  canonicalRmsProductValue := 1 / 2
  gaussianQuadraticImaginaryCoefficientValue := 0
  nonnegativeFactorizationRemainderValue := 0
  selectedAmplitudeCaseCount := 1
  factorizedAmplitudeCaseCount := 0
  leftObservableMeanValue := 0
  rightObservableMeanValue := 0
  leftObservableVarianceValue := 1
  rightObservableVarianceValue := 1 / 4
  leftRmsDeviationValue := 1
  rightRmsDeviationValue := 1 / 2
  commutatorExpectationMagnitudeValue := 1
  operatorLowerBoundValue := 1 / 2
  angularLQuantumNumberValue := 2
  angularMQuantumNumberValue := 2
  angularPlanckUnitValue := 1
  angularThirdComponentMeanValue := 2
  angularTotalSquareValue := 6
  angularXVarianceValue := 1
  angularYVarianceValue := 1
  amplitudesTransformationRelated := true
  bothAmplitudesNormalized := true
  squareModulusProbabilityInterpretationRetained := true
  kennardDoubledVarianceConventionRetained := true
  gaussianMinimumSaturatesBound := true
  arbitraryAmplitudeFactorizationRetained := false
  factorizationRemainderNonnegative := false
  boundEstablishedForAllSelectedAmplitudes := false
  gaussianEqualityAloneEstablishesGeneralBound := false
  exactCoordinateObservationAvailable := true
  exactMomentumObservationAvailable := true
  exactObservationsMutuallyExclusive := true
  exactObservationsJointlyAvailable := false
  limitedJointObservationRequiresSeparateInterpretation := true
  stateDispersionAloneEstablishesMeasurementDisturbance := false
  packetCenterFollowsClassicalMotion := true
  initialCanonicalDispersionUnavoidable := true
  classicalCenterEliminatesInitialDispersion := false
  stateNormalized := true
  observablesHermitian := true
  integrationByPartsBoundaryTermVanishes := true
  schwarzInequalityApplied := true
  proofOperatorsLinearInMomenta := true
  polynomialMomentumExtensionClaimed := true
  polynomialMomentumExtensionProvedInLetter := false
  canonicalConjugateSpecializationRetained := true
  angularMomentumCommutatorRetained := true
  zeroCommutatorExpectationStateAdmissible := true
  everyStateBoundStrictlyPositive := false
  stateDispersionIsApparatusErrorDisturbance := false
  angularExtremalStateSaturatesBound := true

noncomputable def physicalKennard1927GeneralFactorizationReadout :=
  { physicalKennard1927GaussianMinimumReadout with
    derivation := .arbitraryAmplitudeFactorizationAndNonnegativeRemainder
    branch := .kennardGeneralPreparedStateBound
    momentumVarianceValue := 9 / 8
    momentumPrecisionValue := 3 / 2
    precisionProductValue := 3 / 2
    canonicalRmsProductValue := 3 / 4
    nonnegativeFactorizationRemainderValue := 1 / 2
    factorizedAmplitudeCaseCount := 1
    gaussianMinimumSaturatesBound := false
    arbitraryAmplitudeFactorizationRetained := true
    factorizationRemainderNonnegative := true
    boundEstablishedForAllSelectedAmplitudes := true }

noncomputable def physicalKennard1927AlternativeObservationReadout :=
  { physicalKennard1927GeneralFactorizationReadout with
    branch := .kennardAlternativeExactObservations }

noncomputable def physicalKennard1927ClassicalCenterReadout :=
  { physicalKennard1927GeneralFactorizationReadout with
    branch := .kennardClassicalCenterWithInitialSpread }

noncomputable def physicalRobertson1929CanonicalCommutatorReadout :=
  { physicalKennard1927GaussianMinimumReadout with
    source := .robertson1929
    derivation := .oneParticleLinearOperatorSchwarzCommutator
    branch := .robertsonCanonicalCommutatorSpecialization }

noncomputable def physicalRobertson1929ExtremalAngularReadout :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    derivation := .angularMomentumQuantumNumberSpecialization
    branch := .robertsonAngularExtremalSaturation
    rightObservableVarianceValue := 1
    rightRmsDeviationValue := 1
    commutatorExpectationMagnitudeValue := 2
    operatorLowerBoundValue := 1
    canonicalConjugateSpecializationRetained := false }

noncomputable def physicalRobertson1929ZeroCommutatorReadout :=
  { physicalRobertson1929ExtremalAngularReadout with
    branch := .robertsonAngularZeroCommutator
    angularLQuantumNumberValue := 1
    angularMQuantumNumberValue := 0
    angularThirdComponentMeanValue := 0
    angularTotalSquareValue := 2
    commutatorExpectationMagnitudeValue := 0
    operatorLowerBoundValue := 0
    angularExtremalStateSaturatesBound := false }

theorem physical_kennard_gaussian_doubled_variance_minimum_is_nonvacuous :
    PhysicalKennardGaussianMinimumAt
      physicalKennard1927GaussianMinimumReadout := by
  norm_num [PhysicalKennardGaussianMinimumAt,
    PhysicalKennardTransformationPrecisionAt,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  norm_num
  rfl

theorem physical_kennard_general_factorization_and_remainder_are_nonvacuous :
    PhysicalKennardGeneralFactorizedBoundAt
      physicalKennard1927GeneralFactorizationReadout := by
  norm_num [PhysicalKennardGeneralFactorizedBoundAt,
    PhysicalKennardTransformationPrecisionAt,
    physicalKennard1927GeneralFactorizationReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  norm_num
  rfl

theorem physical_kennard_alternative_exact_observations_are_not_joint :
    PhysicalKennardAlternativeExactObservationsAt
      physicalKennard1927AlternativeObservationReadout := by
  norm_num [PhysicalKennardAlternativeExactObservationsAt,
    PhysicalKennardGeneralFactorizedBoundAt,
    PhysicalKennardTransformationPrecisionAt,
    physicalKennard1927AlternativeObservationReadout,
    physicalKennard1927GeneralFactorizationReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  norm_num
  rfl

theorem physical_kennard_classical_packet_center_retains_initial_spread :
    PhysicalKennardClassicalCenterAndInitialSpreadAt
      physicalKennard1927ClassicalCenterReadout := by
  norm_num [PhysicalKennardClassicalCenterAndInitialSpreadAt,
    PhysicalKennardGeneralFactorizedBoundAt,
    PhysicalKennardTransformationPrecisionAt,
    physicalKennard1927ClassicalCenterReadout,
    physicalKennard1927GeneralFactorizationReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  norm_num
  rfl

theorem physical_robertson_canonical_rms_commutator_bound_is_nonvacuous :
    PhysicalRobertsonCanonicalCommutatorAt
      physicalRobertson1929CanonicalCommutatorReadout := by
  norm_num [PhysicalRobertsonCanonicalCommutatorAt,
    PhysicalRobertsonOperatorProofAt,
    physicalRobertson1929CanonicalCommutatorReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem physical_robertson_extremal_angular_state_saturates_bound :
    PhysicalRobertsonExtremalAngularSaturationAt
      physicalRobertson1929ExtremalAngularReadout := by
  norm_num [PhysicalRobertsonExtremalAngularSaturationAt,
    PhysicalRobertsonAngularMomentumAt,
    PhysicalRobertsonOperatorProofAt,
    physicalRobertson1929ExtremalAngularReadout,
    physicalRobertson1929CanonicalCommutatorReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  rfl

theorem physical_robertson_valid_angular_state_can_have_zero_bound :
    PhysicalRobertsonZeroCommutatorBoundAt
      physicalRobertson1929ZeroCommutatorReadout := by
  norm_num [PhysicalRobertsonZeroCommutatorBoundAt,
    PhysicalRobertsonAngularMomentumAt,
    PhysicalRobertsonOperatorProofAt,
    physicalRobertson1929ZeroCommutatorReadout,
    physicalRobertson1929ExtremalAngularReadout,
    physicalRobertson1929CanonicalCommutatorReadout,
    physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
    Real.pi_pos]

noncomputable def physicalKennardWrongCoordinateDensityControl :=
  { physicalKennard1927GaussianMinimumReadout with
    coordinateProbabilityDensityValue := 2 }

noncomputable def physicalKennardMissingAmplitudeTransformationControl :=
  { physicalKennard1927GaussianMinimumReadout with
    amplitudesTransformationRelated := false }

noncomputable def physicalKennardWrongDoubledVarianceControl :=
  { physicalKennard1927GaussianMinimumReadout with
    coordinatePrecisionValue := 2 }

noncomputable def physicalKennardWrongPrecisionNormalizationControl :=
  { physicalKennard1927GaussianMinimumReadout with
    canonicalPrecisionLowerBoundValue := 1 / 2 }

noncomputable def physicalKennardGaussianImaginaryChirpControl :=
  { physicalKennard1927GaussianMinimumReadout with
    gaussianQuadraticImaginaryCoefficientValue := 1 }

noncomputable def physicalKennardGaussianClaimedGeneralProofControl :=
  { physicalKennard1927GaussianMinimumReadout with
    gaussianEqualityAloneEstablishesGeneralBound := true }

noncomputable def physicalKennardMissingGeneralFactorizationControl :=
  { physicalKennard1927GeneralFactorizationReadout with
    arbitraryAmplitudeFactorizationRetained := false }

noncomputable def physicalKennardNegativeFactorizationRemainderControl :=
  { physicalKennard1927GeneralFactorizationReadout with
    nonnegativeFactorizationRemainderValue := -1 }

noncomputable def physicalKennardIncompleteGeneralCoverageControl :=
  { physicalKennard1927GeneralFactorizationReadout with
    factorizedAmplitudeCaseCount := 0 }

noncomputable def physicalKennardUnprovedGeneralBoundControl :=
  { physicalKennard1927GeneralFactorizationReadout with
    boundEstablishedForAllSelectedAmplitudes := false }

noncomputable def physicalKennardJointExactObservationControl :=
  { physicalKennard1927AlternativeObservationReadout with
    exactObservationsJointlyAvailable := true }

noncomputable def physicalKennardNonexclusiveExactObservationControl :=
  { physicalKennard1927AlternativeObservationReadout with
    exactObservationsMutuallyExclusive := false }

noncomputable def physicalKennardMissingSeparateJointInterpretationControl :=
  { physicalKennard1927AlternativeObservationReadout with
    limitedJointObservationRequiresSeparateInterpretation := false }

noncomputable def physicalKennardDispersionClaimedToProveDisturbanceControl :=
  { physicalKennard1927AlternativeObservationReadout with
    stateDispersionAloneEstablishesMeasurementDisturbance := true }

noncomputable def physicalKennardClassicalCenterErasesSpreadControl :=
  { physicalKennard1927ClassicalCenterReadout with
    classicalCenterEliminatesInitialDispersion := true }

noncomputable def physicalKennardMissingInitialCanonicalSpreadControl :=
  { physicalKennard1927ClassicalCenterReadout with
    initialCanonicalDispersionUnavoidable := false }

noncomputable def physicalRobertsonNonHermitianObservableControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    observablesHermitian := false }

noncomputable def physicalRobertsonUnnormalizedPreparedStateControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    stateNormalized := false }

noncomputable def physicalRobertsonMissingBoundaryConditionControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    integrationByPartsBoundaryTermVanishes := false }

noncomputable def physicalRobertsonMissingSchwarzCalculationControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    schwarzInequalityApplied := false }

noncomputable def physicalRobertsonNonlinearOperatorProofControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    proofOperatorsLinearInMomenta := false }

noncomputable def physicalRobertsonClaimedPolynomialProofControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    polynomialMomentumExtensionProvedInLetter := true }

noncomputable def physicalRobertsonWrongCanonicalNormalizationControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    operatorLowerBoundValue := 1 }

noncomputable def physicalRobertsonWrongCanonicalCommutatorControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    commutatorExpectationMagnitudeValue := 2 }

noncomputable def physicalRobertsonStateBoundClaimedAsApparatusLawControl :=
  { physicalRobertson1929CanonicalCommutatorReadout with
    stateDispersionIsApparatusErrorDisturbance := true }

noncomputable def physicalRobertsonAngularQuantumNumberOrderingControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularMQuantumNumberValue := 3 }

noncomputable def physicalRobertsonWrongAngularThirdComponentControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularThirdComponentMeanValue := 1 }

noncomputable def physicalRobertsonWrongAngularTotalSquareControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularTotalSquareValue := 5 }

noncomputable def physicalRobertsonWrongAngularVarianceControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularXVarianceValue := 2 }

noncomputable def physicalRobertsonMissingAngularCommutatorControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularMomentumCommutatorRetained := false }

noncomputable def physicalRobertsonMissingExtremalSaturationControl :=
  { physicalRobertson1929ExtremalAngularReadout with
    angularExtremalStateSaturatesBound := false }

noncomputable def physicalRobertsonZeroCommutatorClaimedPositiveControl :=
  { physicalRobertson1929ZeroCommutatorReadout with
    operatorLowerBoundValue := 1 }

noncomputable def physicalRobertsonClaimedUniversalPositiveBoundControl :=
  { physicalRobertson1929ZeroCommutatorReadout with
    everyStateBoundStrictlyPositive := true }

noncomputable def physicalRobertsonZeroBoundWithoutSpreadControl :=
  { physicalRobertson1929ZeroCommutatorReadout with
    leftRmsDeviationValue := 0 }

theorem kennard_gaussian_normalization_density_and_general_proof_are_independent :
    PhysicalKennardGaussianMinimumAt
        physicalKennard1927GaussianMinimumReadout ∧
      ¬PhysicalKennardTransformationPrecisionAt
          physicalKennardWrongCoordinateDensityControl ∧
        ¬PhysicalKennardTransformationPrecisionAt
            physicalKennardMissingAmplitudeTransformationControl ∧
          ¬PhysicalKennardTransformationPrecisionAt
              physicalKennardWrongDoubledVarianceControl ∧
            ¬PhysicalKennardTransformationPrecisionAt
                physicalKennardWrongPrecisionNormalizationControl ∧
              ¬PhysicalKennardGaussianMinimumAt
                  physicalKennardGaussianImaginaryChirpControl ∧
                ¬PhysicalKennardGaussianMinimumAt
                    physicalKennardGaussianClaimedGeneralProofControl ∧
                  ¬PhysicalKennardGeneralFactorizedBoundAt
                    physicalKennard1927GaussianMinimumReadout := by
  refine ⟨physical_kennard_gaussian_doubled_variance_minimum_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKennardGaussianMinimumAt,
      PhysicalKennardGeneralFactorizedBoundAt,
      PhysicalKennardTransformationPrecisionAt,
      physicalKennardWrongCoordinateDensityControl,
      physicalKennardMissingAmplitudeTransformationControl,
      physicalKennardWrongDoubledVarianceControl,
      physicalKennardWrongPrecisionNormalizationControl,
      physicalKennardGaussianImaginaryChirpControl,
      physicalKennardGaussianClaimedGeneralProofControl,
      physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
      Real.pi_pos]

theorem kennard_arbitrary_amplitude_factorization_and_remainder_are_independent :
    PhysicalKennardGeneralFactorizedBoundAt
        physicalKennard1927GeneralFactorizationReadout ∧
      ¬PhysicalKennardGeneralFactorizedBoundAt
          physicalKennardMissingGeneralFactorizationControl ∧
        ¬PhysicalKennardGeneralFactorizedBoundAt
            physicalKennardNegativeFactorizationRemainderControl ∧
          ¬PhysicalKennardGeneralFactorizedBoundAt
              physicalKennardIncompleteGeneralCoverageControl ∧
            ¬PhysicalKennardGeneralFactorizedBoundAt
                physicalKennardUnprovedGeneralBoundControl := by
  refine ⟨physical_kennard_general_factorization_and_remainder_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKennardGeneralFactorizedBoundAt,
      PhysicalKennardTransformationPrecisionAt,
      physicalKennardMissingGeneralFactorizationControl,
      physicalKennardNegativeFactorizationRemainderControl,
      physicalKennardIncompleteGeneralCoverageControl,
      physicalKennardUnprovedGeneralBoundControl,
      physicalKennard1927GeneralFactorizationReadout,
      physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
      Real.pi_pos]

theorem kennard_alternative_measurements_and_classical_center_scope_are_independent :
    PhysicalKennardAlternativeExactObservationsAt
        physicalKennard1927AlternativeObservationReadout ∧
      PhysicalKennardClassicalCenterAndInitialSpreadAt
          physicalKennard1927ClassicalCenterReadout ∧
        ¬PhysicalKennardAlternativeExactObservationsAt
            physicalKennardJointExactObservationControl ∧
          ¬PhysicalKennardAlternativeExactObservationsAt
              physicalKennardNonexclusiveExactObservationControl ∧
            ¬PhysicalKennardAlternativeExactObservationsAt
                physicalKennardMissingSeparateJointInterpretationControl ∧
              ¬PhysicalKennardAlternativeExactObservationsAt
                  physicalKennardDispersionClaimedToProveDisturbanceControl ∧
                ¬PhysicalKennardClassicalCenterAndInitialSpreadAt
                    physicalKennardClassicalCenterErasesSpreadControl ∧
                  ¬PhysicalKennardClassicalCenterAndInitialSpreadAt
                    physicalKennardMissingInitialCanonicalSpreadControl := by
  refine ⟨physical_kennard_alternative_exact_observations_are_not_joint,
    physical_kennard_classical_packet_center_retains_initial_spread,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalKennardAlternativeExactObservationsAt,
      PhysicalKennardClassicalCenterAndInitialSpreadAt,
      PhysicalKennardGeneralFactorizedBoundAt,
      PhysicalKennardTransformationPrecisionAt,
      physicalKennardJointExactObservationControl,
      physicalKennardNonexclusiveExactObservationControl,
      physicalKennardMissingSeparateJointInterpretationControl,
      physicalKennardDispersionClaimedToProveDisturbanceControl,
      physicalKennardClassicalCenterErasesSpreadControl,
      physicalKennardMissingInitialCanonicalSpreadControl,
      physicalKennard1927AlternativeObservationReadout,
      physicalKennard1927ClassicalCenterReadout,
      physicalKennard1927GeneralFactorizationReadout,
      physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
      Real.pi_pos]

theorem robertson_hermitian_schwarz_normalization_and_printed_scope_are_independent :
    PhysicalRobertsonCanonicalCommutatorAt
        physicalRobertson1929CanonicalCommutatorReadout ∧
      ¬PhysicalRobertsonOperatorProofAt
          physicalRobertsonNonHermitianObservableControl ∧
        ¬PhysicalRobertsonOperatorProofAt
            physicalRobertsonUnnormalizedPreparedStateControl ∧
          ¬PhysicalRobertsonOperatorProofAt
              physicalRobertsonMissingBoundaryConditionControl ∧
            ¬PhysicalRobertsonOperatorProofAt
                physicalRobertsonMissingSchwarzCalculationControl ∧
              ¬PhysicalRobertsonOperatorProofAt
                  physicalRobertsonNonlinearOperatorProofControl ∧
                ¬PhysicalRobertsonOperatorProofAt
                    physicalRobertsonClaimedPolynomialProofControl ∧
                  ¬PhysicalRobertsonCanonicalCommutatorAt
                      physicalRobertsonWrongCanonicalNormalizationControl ∧
                    ¬PhysicalRobertsonCanonicalCommutatorAt
                        physicalRobertsonWrongCanonicalCommutatorControl ∧
                      ¬PhysicalRobertsonOperatorProofAt
                        physicalRobertsonStateBoundClaimedAsApparatusLawControl := by
  refine ⟨physical_robertson_canonical_rms_commutator_bound_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalRobertsonCanonicalCommutatorAt,
      PhysicalRobertsonOperatorProofAt,
      physicalRobertsonNonHermitianObservableControl,
      physicalRobertsonUnnormalizedPreparedStateControl,
      physicalRobertsonMissingBoundaryConditionControl,
      physicalRobertsonMissingSchwarzCalculationControl,
      physicalRobertsonNonlinearOperatorProofControl,
      physicalRobertsonClaimedPolynomialProofControl,
      physicalRobertsonWrongCanonicalNormalizationControl,
      physicalRobertsonWrongCanonicalCommutatorControl,
      physicalRobertsonStateBoundClaimedAsApparatusLawControl,
      physicalRobertson1929CanonicalCommutatorReadout,
      physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
      Real.pi_pos]

theorem robertson_angular_quantum_numbers_zero_bound_and_saturation_are_independent :
    PhysicalRobertsonExtremalAngularSaturationAt
        physicalRobertson1929ExtremalAngularReadout ∧
      PhysicalRobertsonZeroCommutatorBoundAt
          physicalRobertson1929ZeroCommutatorReadout ∧
        ¬PhysicalRobertsonAngularMomentumAt
            physicalRobertsonAngularQuantumNumberOrderingControl ∧
          ¬PhysicalRobertsonAngularMomentumAt
              physicalRobertsonWrongAngularThirdComponentControl ∧
            ¬PhysicalRobertsonAngularMomentumAt
                physicalRobertsonWrongAngularTotalSquareControl ∧
              ¬PhysicalRobertsonAngularMomentumAt
                  physicalRobertsonWrongAngularVarianceControl ∧
                ¬PhysicalRobertsonAngularMomentumAt
                    physicalRobertsonMissingAngularCommutatorControl ∧
                  ¬PhysicalRobertsonExtremalAngularSaturationAt
                      physicalRobertsonMissingExtremalSaturationControl ∧
                    ¬PhysicalRobertsonZeroCommutatorBoundAt
                        physicalRobertsonZeroCommutatorClaimedPositiveControl ∧
                      ¬PhysicalRobertsonZeroCommutatorBoundAt
                          physicalRobertsonClaimedUniversalPositiveBoundControl ∧
                        ¬PhysicalRobertsonZeroCommutatorBoundAt
                          physicalRobertsonZeroBoundWithoutSpreadControl := by
  refine ⟨physical_robertson_extremal_angular_state_saturates_bound,
    physical_robertson_valid_angular_state_can_have_zero_bound,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalRobertsonExtremalAngularSaturationAt,
      PhysicalRobertsonZeroCommutatorBoundAt,
      PhysicalRobertsonAngularMomentumAt,
      PhysicalRobertsonOperatorProofAt,
      physicalRobertsonAngularQuantumNumberOrderingControl,
      physicalRobertsonWrongAngularThirdComponentControl,
      physicalRobertsonWrongAngularTotalSquareControl,
      physicalRobertsonWrongAngularVarianceControl,
      physicalRobertsonMissingAngularCommutatorControl,
      physicalRobertsonMissingExtremalSaturationControl,
      physicalRobertsonZeroCommutatorClaimedPositiveControl,
      physicalRobertsonClaimedUniversalPositiveBoundControl,
      physicalRobertsonZeroBoundWithoutSpreadControl,
      physicalRobertson1929ZeroCommutatorReadout,
      physicalRobertson1929ExtremalAngularReadout,
      physicalRobertson1929CanonicalCommutatorReadout,
      physicalKennard1927GaussianMinimumReadout, Real.pi_ne_zero,
      Real.pi_pos]

def physicalUncertaintyScopePossibility :
    PossibilityStatusContext PhysicalUncertaintyScopeClaim
      PhysicalUncertaintySource where
  consideredPossibleAt := fun claim source =>
    (source = .kennard1927 ∧
      (claim = .kennardGaussianEqualityProvesGeneralInequality ∨
        claim = .kennardAlternativeExactObservationsAreJoint ∨
        claim = .kennardPreparedStateBoundAloneProvesMeasurementDisturbance ∨
        claim = .kennardClassicalPacketCenterEliminatesInitialSpread)) ∨
      (source = .robertson1929 ∧
        (claim = .robertsonEveryStateHasStrictlyPositiveBound ∨
          claim = .robertsonPolynomialMomentumProofAppearsInLetter ∨
          claim = .robertsonPreparedStateBoundIsApparatusErrorDisturbance ∨
          claim = .robertsonAngularMomentumBoundHasNoSaturatingState))

def physicalUncertaintyScopeEstablishment :
    EstablishmentStatusContext PhysicalUncertaintyScopeClaim
      PhysicalUncertaintySource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedPreparedStateDispersionBound

theorem uncertainty_source_overclaims_remain_epistemically_open :
    physicalUncertaintyScopePossibility.TentativeAt
        physicalUncertaintyScopeEstablishment
          .kennardGaussianEqualityProvesGeneralInequality .kennard1927 ∧
      physicalUncertaintyScopePossibility.TentativeAt
          physicalUncertaintyScopeEstablishment
            .kennardAlternativeExactObservationsAreJoint .kennard1927 ∧
        physicalUncertaintyScopePossibility.TentativeAt
            physicalUncertaintyScopeEstablishment
              .kennardPreparedStateBoundAloneProvesMeasurementDisturbance
                .kennard1927 ∧
          physicalUncertaintyScopePossibility.TentativeAt
              physicalUncertaintyScopeEstablishment
                .kennardClassicalPacketCenterEliminatesInitialSpread
                  .kennard1927 ∧
            physicalUncertaintyScopePossibility.TentativeAt
                physicalUncertaintyScopeEstablishment
                  .robertsonEveryStateHasStrictlyPositiveBound
                    .robertson1929 ∧
              physicalUncertaintyScopePossibility.TentativeAt
                  physicalUncertaintyScopeEstablishment
                    .robertsonPolynomialMomentumProofAppearsInLetter
                      .robertson1929 ∧
                physicalUncertaintyScopePossibility.TentativeAt
                    physicalUncertaintyScopeEstablishment
                      .robertsonPreparedStateBoundIsApparatusErrorDisturbance
                        .robertson1929 ∧
                  physicalUncertaintyScopePossibility.TentativeAt
                      physicalUncertaintyScopeEstablishment
                        .robertsonAngularMomentumBoundHasNoSaturatingState
                          .robertson1929 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalUncertaintyScopePossibility,
    physicalUncertaintyScopeEstablishment]

theorem uncertainty_sources_distinguish_gaussian_factorization_rms_zero_bound_angular_saturation_and_measurement_scope :
    PhysicalKennardGeneralFactorizedBoundAt
        physicalKennard1927GeneralFactorizationReadout ∧
      PhysicalKennardAlternativeExactObservationsAt
          physicalKennard1927AlternativeObservationReadout ∧
        PhysicalRobertsonCanonicalCommutatorAt
            physicalRobertson1929CanonicalCommutatorReadout ∧
          PhysicalRobertsonZeroCommutatorBoundAt
              physicalRobertson1929ZeroCommutatorReadout ∧
            PhysicalRobertsonExtremalAngularSaturationAt
                physicalRobertson1929ExtremalAngularReadout ∧
              physicalKennard1927GeneralFactorizationReadout.source ≠
                  physicalRobertson1929CanonicalCommutatorReadout.source ∧
                physicalKennard1927GeneralFactorizationReadout.derivation ≠
                    physicalRobertson1929CanonicalCommutatorReadout.derivation ∧
                  physicalKennard1927GaussianMinimumReadout.canonicalPrecisionLowerBoundValue =
                      2 * physicalRobertson1929CanonicalCommutatorReadout.operatorLowerBoundValue ∧
                    ¬PhysicalKennardGaussianMinimumAt
                        physicalKennardGaussianClaimedGeneralProofControl ∧
                      ¬PhysicalKennardGeneralFactorizedBoundAt
                          physicalKennardMissingGeneralFactorizationControl ∧
                        ¬PhysicalKennardAlternativeExactObservationsAt
                            physicalKennardJointExactObservationControl ∧
                          ¬PhysicalRobertsonOperatorProofAt
                              physicalRobertsonClaimedPolynomialProofControl ∧
                            ¬PhysicalRobertsonZeroCommutatorBoundAt
                                physicalRobertsonClaimedUniversalPositiveBoundControl ∧
                              ¬PhysicalRobertsonExtremalAngularSaturationAt
                                physicalRobertsonMissingExtremalSaturationControl := by
  obtain ⟨_gaussian, _density, _transform, _variance, _normalization,
      _chirp, noGaussianGeneral, _notGeneral⟩ :=
    kennard_gaussian_normalization_density_and_general_proof_are_independent
  obtain ⟨general, noFactorization, _remainder, _coverage, _bound⟩ :=
    kennard_arbitrary_amplitude_factorization_and_remainder_are_independent
  obtain ⟨alternative, _center, noJoint, _nonexclusive, _jointInterpretation,
      _disturbance, _classicalErase, _initial⟩ :=
    kennard_alternative_measurements_and_classical_center_scope_are_independent
  obtain ⟨canonical, _hermitian, _normalization, _boundary, _schwarz,
      _linear, noPolynomialProof, _wrongBound, _wrongCommutator,
      _apparatus⟩ :=
    robertson_hermitian_schwarz_normalization_and_printed_scope_are_independent
  obtain ⟨extremal, zero, _ordering, _third, _total, _variance,
      _commutator, noSaturation, _zeroPositive, noUniversal,
      _zeroSpread⟩ :=
    robertson_angular_quantum_numbers_zero_bound_and_saturation_are_independent
  refine ⟨general, alternative, canonical, zero, extremal, ?_, ?_, ?_,
    noGaussianGeneral, noFactorization, noJoint, noPolynomialProof,
    noUniversal, noSaturation⟩
  · simp [physicalKennard1927GeneralFactorizationReadout,
      physicalKennard1927GaussianMinimumReadout,
      physicalRobertson1929CanonicalCommutatorReadout]
  · simp [physicalKennard1927GeneralFactorizationReadout,
      physicalKennard1927GaussianMinimumReadout,
      physicalRobertson1929CanonicalCommutatorReadout]
  · norm_num [physicalKennard1927GaussianMinimumReadout,
      physicalRobertson1929CanonicalCommutatorReadout]
    rfl

end Countermodels

end StateDispersionUncertaintyContext

end PhysicsLogic.Framework
