import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic.NormNum

/-!
# Adiabatic-Cycle Transport Quantization

Laughlin 1981 and Thouless 1983 independently use the same narrow inference.
A selected physical system is varied slowly around a parameter cycle that
returns its dynamical family to a physically equivalent form. A selected
transport sector remains isolated along the cycle. Paper-local calculations
then establish adiabatic following, the integrated transported amount, an
integer cycle index, and a correspondence between that index and transported
units. The transported amount is therefore quantized in the selected unit.

The framework does not define magnetic flux, Hall conductance, Bloch bands,
Berry curvature, Chern classes, edge states, mobility gaps, disorder,
solitons, or electric charge. Laughlin's gauge-return and edge-transfer
argument and Thouless's filled-band topological integral remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uFamily uParameterSpace uCycle uSector uTransport
  uRegime uTheory uWorld uDerivation

/-- Selected closed-cycle constraint used by the repeated explanation. -/
structure AdiabaticCycleTransportConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  description : Description
  system : System
  family : Family
  parameterSpace : ParameterSpace
  cycle : Cycle
  sector : Sector
  transportedAmount : Transport
  transportUnit : Transport
  transportIndex : Int
  regime : Regime

/-- Integer-unit transport of one selected sector around one selected cycle. -/
structure QuantizedAdiabaticCycleTransportPhenomenon
    (System : Type uSystem)
    (Family : Type uFamily)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  system : System
  family : Family
  cycle : Cycle
  sector : Sector
  transportedAmount : Transport
  transportUnit : Transport
  regime : Regime

/--
Proof-free selected data and relation families used by the repeated route.
The integer is only a candidate cycle index until a paper-local calculation
establishes it.
-/
structure AdiabaticCycleTransportModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  description : Description
  system : System
  family : Family
  parameterSpace : ParameterSpace
  cycle : Cycle
  sector : Sector
  transportedAmount : Transport
  transportUnit : Transport
  transportIndex : Int
  regime : Regime
  validAt : Description → Regime → Prop
  familyDescribesSystemAt : Family → System → Regime → Prop
  familyDependsOnParametersAt : Family → ParameterSpace → Regime → Prop
  cycleLiesInParameterSpaceAt : Cycle → ParameterSpace → Regime → Prop
  cycleClosedUpToPhysicalEquivalenceAt : Family → Cycle → Regime → Prop
  sectorSelectedAt : Sector → System → Regime → Prop
  sectorIsolatedAlongCycleAt : Sector → Family → Cycle → Regime → Prop
  cycleSlowEnoughAt : Family → Cycle → Regime → Prop
  sectorAdiabaticallyFollowedAt : Sector → Family → Cycle → Regime → Prop
  integratedTransportCalculatedAt :
    Family → Sector → Cycle → Transport → Regime → Prop
  cycleIndexCalculatedAt : Family → Sector → Cycle → Int → Regime → Prop
  transportEqualsIndexUnitsAt :
    Transport → Transport → Int → Regime → Prop

/--
Proof-free source constraint for one paper-local transport derivation. It
contains neither a proof that the derivation obtains nor a quantization
output.
-/
structure AdiabaticCycleTransportSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace AdiabaticCycleTransportModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Transport : Type uTransport}
  {Regime : Type uRegime}

/-- Exact physical setup shared by the two transport routes. -/
def SelectedSetup
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.familyDescribesSystemAt model.family model.system model.regime ∧
      model.familyDependsOnParametersAt
          model.family model.parameterSpace model.regime ∧
        model.cycleLiesInParameterSpaceAt
            model.cycle model.parameterSpace model.regime ∧
          model.cycleClosedUpToPhysicalEquivalenceAt
              model.family model.cycle model.regime ∧
            model.sectorSelectedAt model.sector model.system model.regime ∧
              model.sectorIsolatedAlongCycleAt
                  model.sector model.family model.cycle model.regime ∧
                model.cycleSlowEnoughAt
                  model.family model.cycle model.regime

/-- Paper-local adiabatic theorem or no-excitation calculation. -/
def AdiabaticFollowingCalculation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.SelectedSetup →
    model.sectorAdiabaticallyFollowedAt
      model.sector model.family model.cycle model.regime

/-- Paper-local current integration or charge-transfer calculation. -/
def IntegratedTransportCalculation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.SelectedSetup →
    model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime →
      model.integratedTransportCalculatedAt
        model.family model.sector model.cycle model.transportedAmount
          model.regime

/-- Paper-local gauge or topological calculation of the selected integer. -/
def IntegerCycleIndexCalculation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.SelectedSetup →
    model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime →
      model.cycleIndexCalculatedAt
        model.family model.sector model.cycle model.transportIndex model.regime

/-- Separate bridge from calculated transport and index to integer units. -/
def IndexTransportCorrespondenceCalculation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.integratedTransportCalculatedAt
      model.family model.sector model.cycle model.transportedAmount
        model.regime →
    model.cycleIndexCalculatedAt
        model.family model.sector model.cycle model.transportIndex model.regime →
      model.transportEqualsIndexUnitsAt
        model.transportedAmount model.transportUnit model.transportIndex
          model.regime

/-- The selected amount is an integer multiple of the selected unit. -/
def QuantizedTransport
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  ∃ index : Int,
    model.transportEqualsIndexUnitsAt
      model.transportedAmount model.transportUnit index model.regime

/--
The model-native stopping point of the shared route. Unlike the four
calculation propositions, this cannot be satisfied merely because a setup
premise is absent: the selected setup and every route output hold together.
-/
def NonvacuousQuantizedAdiabaticCycleTransportAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.SelectedSetup ∧
    model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime ∧
      model.integratedTransportCalculatedAt
          model.family model.sector model.cycle model.transportedAmount
            model.regime ∧
        model.cycleIndexCalculatedAt
            model.family model.sector model.cycle model.transportIndex
              model.regime ∧
          model.transportEqualsIndexUnitsAt
              model.transportedAmount model.transportUnit model.transportIndex
                model.regime ∧
            model.QuantizedTransport

def TechnicalRouteApplicable
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.SelectedSetup ∧
    model.AdiabaticFollowingCalculation ∧
      model.IntegratedTransportCalculation ∧
        model.IntegerCycleIndexCalculation ∧
          model.IndexTransportCorrespondenceCalculation

def selectedAdiabaticCycleTransportConstraint
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    AdiabaticCycleTransportConstraint
      Description System Family ParameterSpace Cycle Sector Transport
        Regime where
  description := model.description
  system := model.system
  family := model.family
  parameterSpace := model.parameterSpace
  cycle := model.cycle
  sector := model.sector
  transportedAmount := model.transportedAmount
  transportUnit := model.transportUnit
  transportIndex := model.transportIndex
  regime := model.regime

def selectedAdiabaticCycleTransportSourceConstraint
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    AdiabaticCycleTransportSourceConstraint
      Description System Family ParameterSpace Cycle Sector Transport Regime
        Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedQuantizedAdiabaticCycleTransportPhenomenon
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    QuantizedAdiabaticCycleTransportPhenomenon
      System Family Cycle Sector Transport Regime where
  system := model.system
  family := model.family
  cycle := model.cycle
  sector := model.sector
  transportedAmount := model.transportedAmount
  transportUnit := model.transportUnit
  regime := model.regime

/-!
The structural projection retains only the repeated physical inference. The
selected closed, isolated, slow cycle is actually followed; transport and an
integer index are calculated; and a separate correspondence identifies the
transport as that many selected units. Magnetic flux, Chern classes, Hall
conductance, Bloch bands, and charge remain paper-local.
-/
def toStructuralExplanationContext
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    StructuralExplanationContext
      (AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      (AdiabaticCycleTransportConstraint
        Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      (QuantizedAdiabaticCycleTransportPhenomenon
        System Family Cycle Sector Transport Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedAdiabaticCycleTransportConstraint ∧
        regime = model.regime ∧
          constraint.description = candidate.description ∧
            constraint.system = candidate.system ∧
              constraint.family = candidate.family ∧
                constraint.parameterSpace = candidate.parameterSpace ∧
                  constraint.cycle = candidate.cycle ∧
                    constraint.sector = candidate.sector ∧
                      constraint.transportedAmount =
                          candidate.transportedAmount ∧
                        constraint.transportUnit = candidate.transportUnit ∧
                          constraint.transportIndex = candidate.transportIndex ∧
                            constraint.regime = regime ∧
                              candidate.SelectedSetup ∧
                                candidate.sectorAdiabaticallyFollowedAt
                                    candidate.sector candidate.family
                                      candidate.cycle regime ∧
                                  candidate.integratedTransportCalculatedAt
                                      candidate.family candidate.sector
                                        candidate.cycle
                                          candidate.transportedAmount regime ∧
                                    candidate.cycleIndexCalculatedAt
                                        candidate.family candidate.sector
                                          candidate.cycle
                                            candidate.transportIndex regime ∧
                                      candidate.transportEqualsIndexUnitsAt
                                        candidate.transportedAmount
                                          candidate.transportUnit
                                            candidate.transportIndex regime
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedQuantizedAdiabaticCycleTransportPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = candidate.system ∧
            phenomenon.family = candidate.family ∧
              phenomenon.cycle = candidate.cycle ∧
                phenomenon.sector = candidate.sector ∧
                  phenomenon.transportedAmount = candidate.transportedAmount ∧
                    phenomenon.transportUnit = candidate.transportUnit ∧
                      phenomenon.regime = regime ∧
                        candidate.QuantizedTransport

/-- Source-sensitive structural semantics for one typed paper derivation. -/
def toSourceStructuralExplanationContext
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      (AdiabaticCycleTransportSourceConstraint
        Description System Family ParameterSpace Cycle Sector Transport
          Regime Derivation)
      (QuantizedAdiabaticCycleTransportPhenomenon
        System Family Cycle Sector Transport Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedAdiabaticCycleTransportSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            model.toStructuralExplanationContext.satisfies candidate
              model.selectedAdiabaticCycleTransportConstraint regime
  phenomenonObtains := model.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralAdiabaticCycleTransportExplanationAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model.toStructuralExplanationContext.StructurallyExplains model
    model.selectedQuantizedAdiabaticCycleTransportPhenomenon model.regime

def DirectSourceStructuralAdiabaticCycleTransportExplanationAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (model.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedQuantizedAdiabaticCycleTransportPhenomenon model.regime

theorem selected_adiabatic_cycle_transport_constraint_necessitates_quantization
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    model.toStructuralExplanationContext.ConstraintNecessitates
      model.selectedAdiabaticCycleTransportConstraint
      model.selectedQuantizedAdiabaticCycleTransportPhenomenon
      model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _constraintEq, _regimeEq, _descriptionEq, _systemEq,
      _familyEq, _parameterSpaceEq, _cycleEq, _sectorEq, _amountEq, _unitEq,
      _indexEq, _constraintRegimeEq, _setup, _followed, _transported,
      _indexed, correspondence⟩
  subst candidate
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨model.transportIndex, correspondence⟩⟩

theorem nonvacuous_quantized_transport_realizes_structural_explanation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    (result : model.NonvacuousQuantizedAdiabaticCycleTransportAt) :
    model.DirectStructuralAdiabaticCycleTransportExplanationAt := by
  rcases result with
    ⟨setup, followed, transported, indexed, correspondence, _quantized⟩
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, setup, followed, transported, indexed, correspondence⟩
  · exact
      model
        |>.selected_adiabatic_cycle_transport_constraint_necessitates_quantization

/--
A realized paper derivation plus the raw technical route explains selected
integer-unit transport without consuming a completed transport bundle.
-/
theorem source_derivation_and_technical_route_realize_structural_adiabatic_cycle_transport
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : model.TechnicalRouteApplicable) :
    model.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
      sourceDerivation derivationObtains := by
  rcases route with
    ⟨setup, followingCalculation, transportCalculation, indexCalculation,
      correspondenceCalculation⟩
  have followed := followingCalculation setup
  have transported := transportCalculation setup followed
  have indexed := indexCalculation setup followed
  have correspondence := correspondenceCalculation transported indexed
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, setup, followed, transported, indexed, correspondence⟩
  · intro candidate satisfied
    exact
      model
        |>.selected_adiabatic_cycle_transport_constraint_necessitates_quantization
          candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_adiabatic_cycle_transport_explanation_exposes_derivation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary quantized-
transport explanation. The selected cycle constraint and integer-unit
transport phenomenon remain fixed; only the independently realized source
derivation is discarded.
-/
theorem
    source_structural_adiabatic_cycle_transport_explanation_entails_ordinary_explanation
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectStructuralAdiabaticCycleTransportExplanationAt := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    ⟨model.selectedAdiabaticCycleTransportConstraint,
      satisfied.2.2.2.2,
      model.selected_adiabatic_cycle_transport_constraint_necessitates_quantization⟩

theorem source_structural_adiabatic_cycle_transport_explanation_entails_quantization
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
        sourceDerivation derivationObtains) :
    model.QuantizedTransport := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (model.toSourceStructuralExplanationContext
        sourceDerivation derivationObtains)
      model model.selectedQuantizedAdiabaticCycleTransportPhenomenon
        model.regime explanation
  rcases obtains with
    ⟨_candidateEq, _phenomenonEq, _regimeEq, _systemEq, _familyEq,
      _cycleEq, _sectorEq, _amountEq, _unitEq, _phenomenonRegimeEq,
      quantized⟩
  exact quantized

end AdiabaticCycleTransportModel

/-- The containing theory remains distinct from the selected model. -/
structure AdiabaticCycleTransportTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  theory : Theory
  model : AdiabaticCycleTransportModel
    Description System Family ParameterSpace Cycle Sector Transport Regime

/-- The represented physical system remains distinct from model and theory. -/
structure AdiabaticCycleTransportWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  world : World
  model : AdiabaticCycleTransportModel
    Description System Family ParameterSpace Cycle Sector Transport Regime

/-- Exact claim vocabulary established by the repeated inference. -/
inductive AdiabaticCycleTransportClaim where
  | selectedAdiabaticCycleTransportSemantics
  | selectedSetup
  | adiabaticFollowingCalculation
  | adiabaticFollowing
  | integratedTransportCalculation
  | integratedTransport
  | integerCycleIndexCalculation
  | integerCycleIndex
  | indexTransportCorrespondenceCalculation
  | integerMultipleTransport
  | routeApplicable
  | quantizedTransport
  | nonvacuousQuantizedAdiabaticCycleTransport
  | establishedQuantizedTransport
deriving DecidableEq, Repr

/-- Paper-local theory and world meanings for an exact selected model. -/
structure AdiabaticCycleTransportInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  theoryUsesAdiabaticCycleTransportModel :
    Theory →
      AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime → Prop
  adiabaticCycleTransportModelRepresentsWorld :
    AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime → World → Prop
  theoryClaim :
    Theory →
      AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime → AdiabaticCycleTransportClaim → Prop
  physicalClaim :
    World →
      AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime → AdiabaticCycleTransportClaim → Prop

/-- Shared relation families before any paper-specific selection. -/
structure AdiabaticCycleTransportContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Family : Type uFamily)
    (ParameterSpace : Type uParameterSpace)
    (Cycle : Type uCycle)
    (Sector : Type uSector)
    (Transport : Type uTransport)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedFamily : Family
  selectedParameterSpace : ParameterSpace
  selectedCycle : Cycle
  selectedSector : Sector
  selectedTransportedAmount : Transport
  selectedTransportUnit : Transport
  selectedTransportIndex : Int
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  familyDescribesSystemAt : Family → System → Regime → Prop
  familyDependsOnParametersAt : Family → ParameterSpace → Regime → Prop
  cycleLiesInParameterSpaceAt : Cycle → ParameterSpace → Regime → Prop
  cycleClosedUpToPhysicalEquivalenceAt : Family → Cycle → Regime → Prop
  sectorSelectedAt : Sector → System → Regime → Prop
  sectorIsolatedAlongCycleAt : Sector → Family → Cycle → Regime → Prop
  cycleSlowEnoughAt : Family → Cycle → Regime → Prop
  sectorAdiabaticallyFollowedAt : Sector → Family → Cycle → Regime → Prop
  integratedTransportCalculatedAt :
    Family → Sector → Cycle → Transport → Regime → Prop
  cycleIndexCalculatedAt : Family → Sector → Cycle → Int → Regime → Prop
  transportEqualsIndexUnitsAt :
    Transport → Transport → Int → Regime → Prop

namespace AdiabaticCycleTransportContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Family : Type uFamily}
  {ParameterSpace : Type uParameterSpace}
  {Cycle : Type uCycle}
  {Sector : Type uSector}
  {Transport : Type uTransport}
  {Regime : Type uRegime}
  (context : AdiabaticCycleTransportContext
    Description System Family ParameterSpace Cycle Sector Transport Regime)

def modelAt
    (description : Description)
    (system : System)
    (family : Family)
    (parameterSpace : ParameterSpace)
    (cycle : Cycle)
    (sector : Sector)
    (transportedAmount transportUnit : Transport)
    (transportIndex : Int)
    (regime : Regime) :
    AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime where
  description := description
  system := system
  family := family
  parameterSpace := parameterSpace
  cycle := cycle
  sector := sector
  transportedAmount := transportedAmount
  transportUnit := transportUnit
  transportIndex := transportIndex
  regime := regime
  validAt := context.validity.validAt
  familyDescribesSystemAt := context.familyDescribesSystemAt
  familyDependsOnParametersAt := context.familyDependsOnParametersAt
  cycleLiesInParameterSpaceAt := context.cycleLiesInParameterSpaceAt
  cycleClosedUpToPhysicalEquivalenceAt :=
    context.cycleClosedUpToPhysicalEquivalenceAt
  sectorSelectedAt := context.sectorSelectedAt
  sectorIsolatedAlongCycleAt := context.sectorIsolatedAlongCycleAt
  cycleSlowEnoughAt := context.cycleSlowEnoughAt
  sectorAdiabaticallyFollowedAt := context.sectorAdiabaticallyFollowedAt
  integratedTransportCalculatedAt := context.integratedTransportCalculatedAt
  cycleIndexCalculatedAt := context.cycleIndexCalculatedAt
  transportEqualsIndexUnitsAt := context.transportEqualsIndexUnitsAt

/--
The unique transport model fixed by the context's ten selected indices and
twelve retained relation families.
-/
def selectedModel :
    AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedFamily context.selectedParameterSpace
      context.selectedCycle context.selectedSector
        context.selectedTransportedAmount context.selectedTransportUnit
          context.selectedTransportIndex context.selectedRegime

/-- Exact equality with the context-owned selected model. -/
def SelectedAdiabaticCycleTransportSemanticsAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  model = context.selectedModel

/-- Exact selected semantics together with the pre-output cycle setup. -/
def SelectedAdiabaticCycleTransportSetupAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  context.SelectedAdiabaticCycleTransportSemanticsAt model ∧
    model.SelectedSetup

def RouteApplicableAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  context.SelectedAdiabaticCycleTransportSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-- Output-led established transport at the exact selected cycle setup. -/
def EstablishedQuantizedAdiabaticCycleTransportAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  context.SelectedAdiabaticCycleTransportSetupAt model ∧
    model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime ∧
      model.integratedTransportCalculatedAt
          model.family model.sector model.cycle model.transportedAmount
            model.regime ∧
        model.cycleIndexCalculatedAt
            model.family model.sector model.cycle model.transportIndex
              model.regime ∧
          model.transportEqualsIndexUnitsAt
              model.transportedAmount model.transportUnit model.transportIndex
                model.regime ∧
            model.QuantizedTransport

theorem established_transport_iff_selected_setup_and_outputs
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime} :
    context.EstablishedQuantizedAdiabaticCycleTransportAt model ↔
      context.SelectedAdiabaticCycleTransportSetupAt model ∧
        model.sectorAdiabaticallyFollowedAt
            model.sector model.family model.cycle model.regime ∧
          model.integratedTransportCalculatedAt
              model.family model.sector model.cycle model.transportedAmount
                model.regime ∧
            model.cycleIndexCalculatedAt
                model.family model.sector model.cycle model.transportIndex
                  model.regime ∧
              model.transportEqualsIndexUnitsAt
                  model.transportedAmount model.transportUnit
                    model.transportIndex model.regime ∧
                model.QuantizedTransport := by
  rfl

def adiabaticCycleTransportTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    AdiabaticCycleTransportTheory
      Theory Description System Family ParameterSpace Cycle Sector Transport
        Regime :=
  ⟨theory, model⟩

def adiabaticCycleTransportWorldAt
    {World : Type uWorld}
    (world : World)
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) :
    AdiabaticCycleTransportWorld
      World Description System Family ParameterSpace Cycle Sector Transport
        Regime :=
  ⟨world, model⟩

def ClaimHoldsAt
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : AdiabaticCycleTransportClaim → Prop
  | .selectedAdiabaticCycleTransportSemantics =>
      context.SelectedAdiabaticCycleTransportSemanticsAt model
  | .selectedSetup => model.SelectedSetup
  | .adiabaticFollowingCalculation => model.AdiabaticFollowingCalculation
  | .adiabaticFollowing =>
      model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime
  | .integratedTransportCalculation => model.IntegratedTransportCalculation
  | .integratedTransport =>
      model.integratedTransportCalculatedAt
        model.family model.sector model.cycle model.transportedAmount
          model.regime
  | .integerCycleIndexCalculation => model.IntegerCycleIndexCalculation
  | .integerCycleIndex =>
      model.cycleIndexCalculatedAt
        model.family model.sector model.cycle model.transportIndex model.regime
  | .indexTransportCorrespondenceCalculation =>
      model.IndexTransportCorrespondenceCalculation
  | .integerMultipleTransport =>
      model.transportEqualsIndexUnitsAt
        model.transportedAmount model.transportUnit model.transportIndex
          model.regime
  | .routeApplicable => context.RouteApplicableAt model
  | .quantizedTransport => model.QuantizedTransport
  | .nonvacuousQuantizedAdiabaticCycleTransport =>
      model.NonvacuousQuantizedAdiabaticCycleTransportAt
  | .establishedQuantizedTransport =>
      context.EstablishedQuantizedAdiabaticCycleTransportAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime) :
    TheoryModelContext
      (AdiabaticCycleTransportWorld
        World Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      (AdiabaticCycleTransportTheory
        Theory Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      (AdiabaticCycleTransportModel
        Description System Family ParameterSpace Cycle Sector Transport
          Regime)
      AdiabaticCycleTransportClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedAdiabaticCycleTransportSetupAt model ∧
        interpretation.theoryUsesAdiabaticCycleTransportModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedAdiabaticCycleTransportSetupAt model ∧
        interpretation.adiabaticCycleTransportModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesAdiabaticCycleTransportModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.adiabaticCycleTransportModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    (theory : Theory) (world : World)
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  let theoryUse := adiabaticCycleTransportTheoryAt theory model
  let representedWorld := adiabaticCycleTransportWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    (theory : Theory) (world : World)
    (model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime) : Prop :=
  context.EstablishedQuantizedAdiabaticCycleTransportAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_route_applicable
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (selected : context.SelectedAdiabaticCycleTransportSemanticsAt model)
    (setup : model.SelectedSetup)
    (following : model.AdiabaticFollowingCalculation)
    (transport : model.IntegratedTransportCalculation)
    (index : model.IntegerCycleIndexCalculation)
    (correspondence : model.IndexTransportCorrespondenceCalculation) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, following, transport, index, correspondence⟩

/--
The selected route produces each exact intermediate output before existential
quantization is formed.
-/
theorem technical_route_establishes_selected_transport_outputs
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (route : model.TechnicalRouteApplicable) :
    model.sectorAdiabaticallyFollowedAt
        model.sector model.family model.cycle model.regime ∧
      model.integratedTransportCalculatedAt
          model.family model.sector model.cycle model.transportedAmount
            model.regime ∧
        model.cycleIndexCalculatedAt
            model.family model.sector model.cycle model.transportIndex
              model.regime ∧
          model.transportEqualsIndexUnitsAt
            model.transportedAmount model.transportUnit model.transportIndex
              model.regime := by
  rcases route with
    ⟨setup, followingCalculation, transportCalculation, indexCalculation,
      correspondence⟩
  have followed := followingCalculation setup
  have transported := transportCalculation setup followed
  have indexed := indexCalculation setup followed
  exact ⟨followed, transported, indexed, correspondence transported indexed⟩

/--
The substantive shared deduction. The integer witness is the exact selected
cycle index, after all four route stages have independently been established.
-/
theorem technical_route_establishes_quantized_transport
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (route : model.TechnicalRouteApplicable) :
    model.QuantizedTransport := by
  have outputs :=
    technical_route_establishes_selected_transport_outputs route
  exact ⟨model.transportIndex, outputs.2.2.2⟩

theorem applicable_route_establishes_quantized_transport
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedQuantizedAdiabaticCycleTransportAt model := by
  have outputs :=
    technical_route_establishes_selected_transport_outputs
      applicable.2
  exact
    ⟨⟨applicable.1, applicable.2.1⟩,
      outputs.1, outputs.2.1, outputs.2.2.1, outputs.2.2.2,
      ⟨model.transportIndex, outputs.2.2.2⟩⟩

theorem established_transport_reconstructs_complete_route
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    context.RouteApplicableAt model :=
  ⟨established.1.1,
    established.1.2,
    (fun _setup => established.2.1),
    (fun _setup _followed => established.2.2.1),
    (fun _setup _followed => established.2.2.2.1),
    (fun _transported _indexed => established.2.2.2.2.1)⟩

theorem established_transport_exhibits_nonvacuous_quantized_adiabatic_cycle_transport
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.NonvacuousQuantizedAdiabaticCycleTransportAt :=
  ⟨established.1.2, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2⟩

theorem established_transport_exposes_selected_semantics
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    context.SelectedAdiabaticCycleTransportSemanticsAt model :=
  established.1.1

theorem established_transport_exposes_complete_route
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    context.RouteApplicableAt model :=
  context.established_transport_reconstructs_complete_route established

theorem established_transport_exposes_selected_setup
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.SelectedSetup :=
  established.1.2

theorem established_transport_exposes_adiabatic_following_calculation
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.AdiabaticFollowingCalculation :=
  fun _setup => established.2.1

theorem established_transport_exposes_adiabatic_following
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.sectorAdiabaticallyFollowedAt
      model.sector model.family model.cycle model.regime :=
  established.2.1

theorem established_transport_exposes_integrated_transport_calculation
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.IntegratedTransportCalculation :=
  fun _setup _followed => established.2.2.1

theorem established_transport_exposes_integrated_transport
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.integratedTransportCalculatedAt
      model.family model.sector model.cycle model.transportedAmount
        model.regime :=
  established.2.2.1

theorem established_transport_exposes_integer_index_calculation
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.IntegerCycleIndexCalculation :=
  fun _setup _followed => established.2.2.2.1

theorem established_transport_exposes_integer_index
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.cycleIndexCalculatedAt
      model.family model.sector model.cycle model.transportIndex model.regime :=
  established.2.2.2.1

theorem established_transport_exposes_index_correspondence_calculation
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.IndexTransportCorrespondenceCalculation :=
  fun _transported _indexed => established.2.2.2.2.1

theorem established_transport_exposes_integer_multiple
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.transportEqualsIndexUnitsAt
      model.transportedAmount model.transportUnit model.transportIndex
        model.regime :=
  established.2.2.2.2.1

theorem established_transport_exposes_quantized_transport
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    model.QuantizedTransport :=
  established.2.2.2.2.2

theorem established_transport_realizes_every_shared_claim
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedAdiabaticCycleTransportSemantics => exact established.1.1
  | selectedSetup => exact established.1.2
  | adiabaticFollowingCalculation =>
      exact fun _setup => established.2.1
  | adiabaticFollowing => exact established.2.1
  | integratedTransportCalculation =>
      exact fun _setup _followed => established.2.2.1
  | integratedTransport => exact established.2.2.1
  | integerCycleIndexCalculation =>
      exact fun _setup _followed => established.2.2.2.1
  | integerCycleIndex => exact established.2.2.2.1
  | indexTransportCorrespondenceCalculation =>
      exact fun _transported _indexed => established.2.2.2.2.1
  | integerMultipleTransport => exact established.2.2.2.2.1
  | routeApplicable =>
      exact context.established_transport_reconstructs_complete_route established
  | quantizedTransport => exact established.2.2.2.2.2
  | nonvacuousQuantizedAdiabaticCycleTransport =>
      exact context
        |>.established_transport_exhibits_nonvacuous_quantized_adiabatic_cycle_transport
          established
  | establishedQuantizedTransport => exact established

/--
Ground the exact selected cycle setup without using adiabatic following,
transport, an integer index, their correspondence, or quantization.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (setup : context.SelectedAdiabaticCycleTransportSetupAt model)
    (theoryUse :
      interpretation.theoryUsesAdiabaticCycleTransportModel theory model)
    (worldRepresentation :
      interpretation.adiabaticCycleTransportModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (adiabaticCycleTransportTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (adiabaticCycleTransportWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_cycle_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedAdiabaticCycleTransportSetupAt model :=
  grounding.1.1.2.1

theorem established_and_grounding_establish_grounded_transport
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (established :
      context.EstablishedQuantizedAdiabaticCycleTransportAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_transport_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (grounded :
      context.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_transport_reconstructs_complete_route grounded.1

theorem grounded_transport_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (grounded :
      context.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_transport_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : AdiabaticCycleTransportInterpretation
      Theory World Description System Family ParameterSpace Cycle Sector
        Transport Regime)
    {theory : Theory} {world : World}
    {model : AdiabaticCycleTransportModel
      Description System Family ParameterSpace Cycle Sector Transport
        Regime}
    (grounded :
      context.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (adiabaticCycleTransportTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (adiabaticCycleTransportWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_transport_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def setupWithoutFollowingContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedTransportedAmount := ()
  selectedTransportUnit := ()
  selectedTransportIndex := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  familyDescribesSystemAt := fun _ _ _ => True
  familyDependsOnParametersAt := fun _ _ _ => True
  cycleLiesInParameterSpaceAt := fun _ _ _ => True
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True
  sectorSelectedAt := fun _ _ _ => True
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => True
  cycleSlowEnoughAt := fun _ _ _ => True
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => False
  integratedTransportCalculatedAt := fun _ _ _ _ _ => False
  cycleIndexCalculatedAt := fun _ _ _ _ _ => False
  transportEqualsIndexUnitsAt := fun _ _ _ _ => False

def setupWithoutFollowingModel :=
  setupWithoutFollowingContext.selectedModel

theorem selected_setup_does_not_supply_adiabatic_following :
    setupWithoutFollowingContext.SelectedAdiabaticCycleTransportSemanticsAt
        setupWithoutFollowingModel ∧
      setupWithoutFollowingModel.SelectedSetup ∧
        ¬setupWithoutFollowingModel.AdiabaticFollowingCalculation ∧
          ¬setupWithoutFollowingContext.RouteApplicableAt
              setupWithoutFollowingModel ∧
            ¬(setupWithoutFollowingContext
              |>.EstablishedQuantizedAdiabaticCycleTransportAt
                setupWithoutFollowingModel) := by
  simp [setupWithoutFollowingModel, setupWithoutFollowingContext,
    selectedModel, modelAt,
    SelectedAdiabaticCycleTransportSemanticsAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    RouteApplicableAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    EstablishedQuantizedAdiabaticCycleTransportAt]

def followingWithoutTransportContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedTransportedAmount := ()
  selectedTransportUnit := ()
  selectedTransportIndex := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  familyDescribesSystemAt := fun _ _ _ => True
  familyDependsOnParametersAt := fun _ _ _ => True
  cycleLiesInParameterSpaceAt := fun _ _ _ => True
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True
  sectorSelectedAt := fun _ _ _ => True
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => True
  cycleSlowEnoughAt := fun _ _ _ => True
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => True
  integratedTransportCalculatedAt := fun _ _ _ _ _ => False
  cycleIndexCalculatedAt := fun _ _ _ _ _ => True
  transportEqualsIndexUnitsAt := fun _ _ _ _ => False

def followingWithoutTransportModel :=
  followingWithoutTransportContext.selectedModel

theorem adiabatic_following_does_not_supply_integrated_transport :
    (followingWithoutTransportContext
        |>.SelectedAdiabaticCycleTransportSemanticsAt
          followingWithoutTransportModel) ∧
      followingWithoutTransportModel.SelectedSetup ∧
        followingWithoutTransportModel.AdiabaticFollowingCalculation ∧
          followingWithoutTransportModel.sectorAdiabaticallyFollowedAt
              followingWithoutTransportModel.sector
              followingWithoutTransportModel.family
              followingWithoutTransportModel.cycle
              followingWithoutTransportModel.regime ∧
            ¬followingWithoutTransportModel.IntegratedTransportCalculation ∧
              ¬followingWithoutTransportContext.RouteApplicableAt
                  followingWithoutTransportModel ∧
                ¬(followingWithoutTransportContext
                  |>.EstablishedQuantizedAdiabaticCycleTransportAt
                    followingWithoutTransportModel) := by
  simp [followingWithoutTransportModel, followingWithoutTransportContext,
    selectedModel, modelAt, SelectedAdiabaticCycleTransportSemanticsAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    AdiabaticCycleTransportModel.IntegratedTransportCalculation,
    RouteApplicableAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    EstablishedQuantizedAdiabaticCycleTransportAt]

def transportWithoutIndexContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedTransportedAmount := ()
  selectedTransportUnit := ()
  selectedTransportIndex := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  familyDescribesSystemAt := fun _ _ _ => True
  familyDependsOnParametersAt := fun _ _ _ => True
  cycleLiesInParameterSpaceAt := fun _ _ _ => True
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True
  sectorSelectedAt := fun _ _ _ => True
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => True
  cycleSlowEnoughAt := fun _ _ _ => True
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => True
  integratedTransportCalculatedAt := fun _ _ _ _ _ => True
  cycleIndexCalculatedAt := fun _ _ _ _ _ => False
  transportEqualsIndexUnitsAt := fun _ _ _ _ => True

def transportWithoutIndexModel :=
  transportWithoutIndexContext.selectedModel

theorem setup_following_and_transport_do_not_supply_an_integer_index :
    transportWithoutIndexContext.SelectedAdiabaticCycleTransportSemanticsAt
        transportWithoutIndexModel ∧
      transportWithoutIndexModel.SelectedSetup ∧
      transportWithoutIndexModel.AdiabaticFollowingCalculation ∧
      transportWithoutIndexModel.sectorAdiabaticallyFollowedAt
          transportWithoutIndexModel.sector transportWithoutIndexModel.family
          transportWithoutIndexModel.cycle transportWithoutIndexModel.regime ∧
        transportWithoutIndexModel.IntegratedTransportCalculation ∧
          transportWithoutIndexModel.integratedTransportCalculatedAt
              transportWithoutIndexModel.family
              transportWithoutIndexModel.sector
              transportWithoutIndexModel.cycle
              transportWithoutIndexModel.transportedAmount
              transportWithoutIndexModel.regime ∧
            ¬transportWithoutIndexModel.IntegerCycleIndexCalculation ∧
              transportWithoutIndexModel.QuantizedTransport ∧
                ¬transportWithoutIndexContext.RouteApplicableAt
                    transportWithoutIndexModel ∧
                  ¬(transportWithoutIndexContext
                    |>.EstablishedQuantizedAdiabaticCycleTransportAt
                      transportWithoutIndexModel) := by
  simp [transportWithoutIndexModel, transportWithoutIndexContext,
    selectedModel, modelAt,
    SelectedAdiabaticCycleTransportSemanticsAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    AdiabaticCycleTransportModel.IntegratedTransportCalculation,
    AdiabaticCycleTransportModel.IntegerCycleIndexCalculation,
    AdiabaticCycleTransportModel.QuantizedTransport, RouteApplicableAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    EstablishedQuantizedAdiabaticCycleTransportAt]

def missingCorrespondenceContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedTransportedAmount := ()
  selectedTransportUnit := ()
  selectedTransportIndex := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  familyDescribesSystemAt := fun _ _ _ => True
  familyDependsOnParametersAt := fun _ _ _ => True
  cycleLiesInParameterSpaceAt := fun _ _ _ => True
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True
  sectorSelectedAt := fun _ _ _ => True
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => True
  cycleSlowEnoughAt := fun _ _ _ => True
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => True
  integratedTransportCalculatedAt := fun _ _ _ _ _ => True
  cycleIndexCalculatedAt := fun _ _ _ _ _ => True
  transportEqualsIndexUnitsAt := fun _ _ _ _ => False

def missingCorrespondenceModel :=
  missingCorrespondenceContext.selectedModel

theorem transport_and_index_calculations_do_not_supply_unit_correspondence :
    missingCorrespondenceModel.SelectedSetup ∧
      missingCorrespondenceModel.AdiabaticFollowingCalculation ∧
      missingCorrespondenceModel.sectorAdiabaticallyFollowedAt
          missingCorrespondenceModel.sector missingCorrespondenceModel.family
          missingCorrespondenceModel.cycle missingCorrespondenceModel.regime ∧
        missingCorrespondenceModel.IntegratedTransportCalculation ∧
          missingCorrespondenceModel.integratedTransportCalculatedAt
              missingCorrespondenceModel.family
              missingCorrespondenceModel.sector
              missingCorrespondenceModel.cycle
              missingCorrespondenceModel.transportedAmount
              missingCorrespondenceModel.regime ∧
            missingCorrespondenceModel.IntegerCycleIndexCalculation ∧
              missingCorrespondenceModel.cycleIndexCalculatedAt
                  missingCorrespondenceModel.family
                  missingCorrespondenceModel.sector
                  missingCorrespondenceModel.cycle
                  missingCorrespondenceModel.transportIndex
                  missingCorrespondenceModel.regime ∧
                ¬(missingCorrespondenceModel
                    |>.IndexTransportCorrespondenceCalculation) ∧
                  ¬missingCorrespondenceModel.QuantizedTransport ∧
                    ¬missingCorrespondenceContext.RouteApplicableAt
                        missingCorrespondenceModel ∧
                      ¬(missingCorrespondenceContext
                        |>.EstablishedQuantizedAdiabaticCycleTransportAt
                          missingCorrespondenceModel) := by
  simp [missingCorrespondenceModel, missingCorrespondenceContext,
    selectedModel, modelAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    AdiabaticCycleTransportModel.IntegratedTransportCalculation,
    AdiabaticCycleTransportModel.IntegerCycleIndexCalculation,
    AdiabaticCycleTransportModel.IndexTransportCorrespondenceCalculation,
    AdiabaticCycleTransportModel.QuantizedTransport, RouteApplicableAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    EstablishedQuantizedAdiabaticCycleTransportAt]

theorem a_closed_adiabatic_cycle_need_not_have_quantized_transport :
    missingCorrespondenceModel.SelectedSetup ∧
      missingCorrespondenceModel.sectorAdiabaticallyFollowedAt
        missingCorrespondenceModel.sector missingCorrespondenceModel.family
          missingCorrespondenceModel.cycle missingCorrespondenceModel.regime ∧
      ¬missingCorrespondenceModel.QuantizedTransport := by
  simp [missingCorrespondenceModel, missingCorrespondenceContext,
    selectedModel, modelAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.QuantizedTransport]

def completedContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFamily := ()
  selectedParameterSpace := ()
  selectedCycle := ()
  selectedSector := ()
  selectedTransportedAmount := ()
  selectedTransportUnit := ()
  selectedTransportIndex := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  familyDescribesSystemAt := fun _ _ _ => True
  familyDependsOnParametersAt := fun _ _ _ => True
  cycleLiesInParameterSpaceAt := fun _ _ _ => True
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True
  sectorSelectedAt := fun _ _ _ => True
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => True
  cycleSlowEnoughAt := fun _ _ _ => True
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => True
  integratedTransportCalculatedAt := fun _ _ _ _ _ => True
  cycleIndexCalculatedAt := fun _ _ _ _ _ => True
  transportEqualsIndexUnitsAt := fun _ _ _ _ => True

def completedModel :=
  completedContext.selectedModel

def completedRoute :
    completedContext.RouteApplicableAt completedModel := by
  refine ⟨rfl, ?_⟩
  simp [completedModel, completedContext, selectedModel, modelAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    AdiabaticCycleTransportModel.IntegratedTransportCalculation,
    AdiabaticCycleTransportModel.IntegerCycleIndexCalculation,
    AdiabaticCycleTransportModel.IndexTransportCorrespondenceCalculation]

def completedQuantizedTransport :
    completedContext.EstablishedQuantizedAdiabaticCycleTransportAt
      completedModel := by
  exact
    completedContext.applicable_route_establishes_quantized_transport
      completedRoute

/--
Completed transport, the exact technical route, and quantization do not
reconstruct which paper-local physical derivation was performed.
-/
theorem
    completed_transport_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedQuantizedAdiabaticCycleTransportAt
        completedModel ∧
      completedContext.RouteApplicableAt completedModel ∧
        ((completedModel.toSourceStructuralExplanationContext
            () (fun _ : Unit => False))
          |>.phenomenonObtains completedModel
            completedModel.selectedQuantizedAdiabaticCycleTransportPhenomenon
              completedModel.regime) ∧
          ¬(completedModel
            |>.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
              () (fun _ : Unit => False)) := by
  have quantized : completedModel.QuantizedTransport :=
    completedQuantizedTransport.2.2.2.2.2
  have phenomenon :
      (completedModel.toSourceStructuralExplanationContext
          () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedQuantizedAdiabaticCycleTransportPhenomenon
            completedModel.regime :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, quantized⟩
  refine ⟨completedQuantizedTransport, completedRoute, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def outputsWithoutSetupContext :
    AdiabaticCycleTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with validity := { validAt := fun _ _ => False } }

def outputsWithoutSetupModel :=
  outputsWithoutSetupContext.selectedModel

theorem completed_transport_outputs_without_setup_do_not_reconstruct_route :
    outputsWithoutSetupContext.SelectedAdiabaticCycleTransportSemanticsAt
        outputsWithoutSetupModel ∧
      ¬outputsWithoutSetupModel.SelectedSetup ∧
        outputsWithoutSetupModel.sectorAdiabaticallyFollowedAt
            outputsWithoutSetupModel.sector outputsWithoutSetupModel.family
            outputsWithoutSetupModel.cycle outputsWithoutSetupModel.regime ∧
          outputsWithoutSetupModel.integratedTransportCalculatedAt
              outputsWithoutSetupModel.family outputsWithoutSetupModel.sector
              outputsWithoutSetupModel.cycle
              outputsWithoutSetupModel.transportedAmount
              outputsWithoutSetupModel.regime ∧
            outputsWithoutSetupModel.cycleIndexCalculatedAt
                outputsWithoutSetupModel.family outputsWithoutSetupModel.sector
                outputsWithoutSetupModel.cycle
                outputsWithoutSetupModel.transportIndex
                outputsWithoutSetupModel.regime ∧
              outputsWithoutSetupModel.transportEqualsIndexUnitsAt
                  outputsWithoutSetupModel.transportedAmount
                  outputsWithoutSetupModel.transportUnit
                  outputsWithoutSetupModel.transportIndex
                  outputsWithoutSetupModel.regime ∧
                outputsWithoutSetupModel.QuantizedTransport ∧
                  ¬outputsWithoutSetupContext.RouteApplicableAt
                      outputsWithoutSetupModel ∧
                    ¬(outputsWithoutSetupContext
                      |>.EstablishedQuantizedAdiabaticCycleTransportAt
                        outputsWithoutSetupModel) := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    completedContext, selectedModel, modelAt,
    SelectedAdiabaticCycleTransportSemanticsAt,
    SelectedAdiabaticCycleTransportSetupAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.QuantizedTransport, RouteApplicableAt,
    AdiabaticCycleTransportModel.TechnicalRouteApplicable,
    EstablishedQuantizedAdiabaticCycleTransportAt]

theorem implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    outputsWithoutSetupModel.AdiabaticFollowingCalculation ∧
      outputsWithoutSetupModel.IntegratedTransportCalculation ∧
        outputsWithoutSetupModel.IntegerCycleIndexCalculation ∧
          outputsWithoutSetupModel.IndexTransportCorrespondenceCalculation ∧
            ¬(outputsWithoutSetupModel
              |>.NonvacuousQuantizedAdiabaticCycleTransportAt) := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    completedContext, selectedModel, modelAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.AdiabaticFollowingCalculation,
    AdiabaticCycleTransportModel.IntegratedTransportCalculation,
    AdiabaticCycleTransportModel.IntegerCycleIndexCalculation,
    AdiabaticCycleTransportModel.IndexTransportCorrespondenceCalculation,
    AdiabaticCycleTransportModel.QuantizedTransport,
    AdiabaticCycleTransportModel.NonvacuousQuantizedAdiabaticCycleTransportAt]

def allTransportClaimsDeclaredTrue :
    AdiabaticCycleTransportInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesAdiabaticCycleTransportModel := fun _ _ => True
  adiabaticCycleTransportModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedGroundingWithoutTransportRoute :
    transportWithoutIndexContext.TheoryModelGroundingAt
      allTransportClaimsDeclaredTrue () () transportWithoutIndexModel := by
  apply
    transportWithoutIndexContext
      |>.theory_model_inputs_establish_grounding
        allTransportClaimsDeclaredTrue
  · simp [SelectedAdiabaticCycleTransportSetupAt,
      SelectedAdiabaticCycleTransportSemanticsAt,
      transportWithoutIndexModel, transportWithoutIndexContext,
      selectedModel, modelAt, AdiabaticCycleTransportModel.SelectedSetup]
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_transport_route :
    transportWithoutIndexContext.TheoryModelGroundingAt
        allTransportClaimsDeclaredTrue () () transportWithoutIndexModel ∧
      ¬transportWithoutIndexContext.RouteApplicableAt
        transportWithoutIndexModel := by
  exact
    ⟨selectedGroundingWithoutTransportRoute,
      fun route =>
        (setup_following_and_transport_do_not_supply_an_integer_index).2.2.2.2.2.2.1
          route.2.2.2.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_transport_route :
    let semantics :=
      transportWithoutIndexContext.toTheoryModelContext
        allTransportClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (adiabaticCycleTransportTheoryAt () transportWithoutIndexModel)
          claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (adiabaticCycleTransportWorldAt () transportWithoutIndexModel)
            claim ()) ∧
        ¬transportWithoutIndexContext.RouteApplicableAt
          transportWithoutIndexModel := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact
        (setup_following_and_transport_do_not_supply_an_integer_index).2.2.2.2.2.2.1
          route.2.2.2.2.1

theorem transport_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSetupModel.sectorAdiabaticallyFollowedAt
        outputsWithoutSetupModel.sector outputsWithoutSetupModel.family
          outputsWithoutSetupModel.cycle outputsWithoutSetupModel.regime ∧
      outputsWithoutSetupModel.integratedTransportCalculatedAt
          outputsWithoutSetupModel.family outputsWithoutSetupModel.sector
            outputsWithoutSetupModel.cycle
              outputsWithoutSetupModel.transportedAmount
                outputsWithoutSetupModel.regime ∧
        outputsWithoutSetupModel.cycleIndexCalculatedAt
            outputsWithoutSetupModel.family outputsWithoutSetupModel.sector
              outputsWithoutSetupModel.cycle outputsWithoutSetupModel.transportIndex
                outputsWithoutSetupModel.regime ∧
          outputsWithoutSetupModel.transportEqualsIndexUnitsAt
              outputsWithoutSetupModel.transportedAmount
                outputsWithoutSetupModel.transportUnit
                  outputsWithoutSetupModel.transportIndex
                    outputsWithoutSetupModel.regime ∧
            ¬outputsWithoutSetupContext.TheoryModelGroundingAt
              allTransportClaimsDeclaredTrue () () outputsWithoutSetupModel := by
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro grounding
  exact
    (outputsWithoutSetupContext
      |>.theory_model_grounding_exposes_selected_cycle_setup
        allTransportClaimsDeclaredTrue grounding).2.1

def rejectedTransportInterpretation :
    AdiabaticCycleTransportInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesAdiabaticCycleTransportModel := fun _ _ => True
  adiabaticCycleTransportModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => True

theorem completed_transport_does_not_supply_theory_model_grounding :
    completedContext.EstablishedQuantizedAdiabaticCycleTransportAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectedTransportInterpretation () () completedModel := by
  refine ⟨completedQuantizedTransport, ?_⟩
  intro grounding
  exact
    (grounding.1.2 .selectedAdiabaticCycleTransportSemantics
      completedQuantizedTransport.1.1).2

def sensitivityContext :
    AdiabaticCycleTransportContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedFamily := false
  selectedParameterSpace := false
  selectedCycle := false
  selectedSector := false
  selectedTransportedAmount := false
  selectedTransportUnit := false
  selectedTransportIndex := 0
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  familyDescribesSystemAt := fun _ _ _ => False
  familyDependsOnParametersAt := fun _ _ _ => False
  cycleLiesInParameterSpaceAt := fun _ _ _ => False
  cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => False
  sectorSelectedAt := fun _ _ _ => False
  sectorIsolatedAlongCycleAt := fun _ _ _ _ => False
  cycleSlowEnoughAt := fun _ _ _ => False
  sectorAdiabaticallyFollowedAt := fun _ _ _ _ => False
  integratedTransportCalculatedAt := fun _ _ _ _ _ => False
  cycleIndexCalculatedAt := fun _ _ _ _ _ => False
  transportEqualsIndexUnitsAt := fun _ _ _ _ => False

def sensitivityModel :
    AdiabaticCycleTransportModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  sensitivityContext.selectedModel

def changedDescriptionModel :=
  { sensitivityModel with description := true }

def changedSystemModel :=
  { sensitivityModel with system := true }

def changedFamilyModel :=
  { sensitivityModel with family := true }

def changedParameterSpaceModel :=
  { sensitivityModel with parameterSpace := true }

def changedCycleModel :=
  { sensitivityModel with cycle := true }

def changedSectorModel :=
  { sensitivityModel with sector := true }

def changedTransportedAmountModel :=
  { sensitivityModel with transportedAmount := true }

def changedTransportUnitModel :=
  { sensitivityModel with transportUnit := true }

def changedTransportIndexModel :=
  { sensitivityModel with transportIndex := 1 }

def changedRegimeModel :=
  { sensitivityModel with regime := true }

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => True }

def changedFamilyDescribesSystemModel :=
  { sensitivityModel with familyDescribesSystemAt := fun _ _ _ => True }

def changedFamilyDependsOnParametersModel :=
  { sensitivityModel with
      familyDependsOnParametersAt := fun _ _ _ => True }

def changedCycleLiesInParameterSpaceModel :=
  { sensitivityModel with
      cycleLiesInParameterSpaceAt := fun _ _ _ => True }

def changedCycleClosedModel :=
  { sensitivityModel with
      cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => True }

def changedSectorSelectedModel :=
  { sensitivityModel with sectorSelectedAt := fun _ _ _ => True }

def changedSectorIsolatedModel :=
  { sensitivityModel with sectorIsolatedAlongCycleAt := fun _ _ _ _ => True }

def changedCycleSlowEnoughModel :=
  { sensitivityModel with cycleSlowEnoughAt := fun _ _ _ => True }

def changedSectorAdiabaticallyFollowedModel :=
  { sensitivityModel with
      sectorAdiabaticallyFollowedAt := fun _ _ _ _ => True }

def changedIntegratedTransportModel :=
  { sensitivityModel with
      integratedTransportCalculatedAt := fun _ _ _ _ _ => True }

def changedCycleIndexModel :=
  { sensitivityModel with
      cycleIndexCalculatedAt := fun _ _ _ _ _ => True }

def changedTransportEqualsIndexUnitsModel :=
  { sensitivityModel with
      transportEqualsIndexUnitsAt := fun _ _ _ _ => True }

theorem all_ten_selected_transport_indices_are_observable :
    sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedParameterSpaceModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportedAmountModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportUnitModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportIndexModel) ∧
      ¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.family) selected
    simp [changedFamilyModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.parameterSpace) selected
    simp [changedParameterSpaceModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.cycle) selected
    simp [changedCycleModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.sector) selected
    simp [changedSectorModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.transportedAmount) selected
    simp [changedTransportedAmountModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.transportUnit) selected
    simp [changedTransportUnitModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.transportIndex) selected
    simp [changedTransportIndexModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

theorem selected_adiabatic_cycle_transport_relations_are_not_semantically_inert :
    (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyDescribesSystemModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyDependsOnParametersModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleLiesInParameterSpaceModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleClosedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorSelectedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorIsolatedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleSlowEnoughModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorAdiabaticallyFollowedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedIntegratedTransportModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleIndexModel) ∧
      ¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportEqualsIndexUnitsModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.familyDescribesSystemAt false false false)
        selected
    simp [changedFamilyDescribesSystemModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.familyDependsOnParametersAt false false false)
        selected
    simp [changedFamilyDependsOnParametersModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.cycleLiesInParameterSpaceAt false false false)
        selected
    simp [changedCycleLiesInParameterSpaceModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.cycleClosedUpToPhysicalEquivalenceAt false false false)
        selected
    simp [changedCycleClosedModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.sectorSelectedAt false false false)
        selected
    simp [changedSectorSelectedModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.sectorIsolatedAlongCycleAt false false false false)
        selected
    simp [changedSectorIsolatedModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.cycleSlowEnoughAt false false false)
        selected
    simp [changedCycleSlowEnoughModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.sectorAdiabaticallyFollowedAt false false false false)
        selected
    simp [changedSectorAdiabaticallyFollowedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.integratedTransportCalculatedAt
            false false false false false)
        selected
    simp [changedIntegratedTransportModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.cycleIndexCalculatedAt false false false 0 false)
        selected
    simp [changedCycleIndexModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedAdiabaticCycleTransportSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.transportEqualsIndexUnitsAt false false 0 false)
        selected
    simp [changedTransportEqualsIndexUnitsModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed

theorem all_twenty_two_transport_model_components_are_observable :
    (sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedParameterSpaceModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportedAmountModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportUnitModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportIndexModel) ∧
      ¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedRegimeModel) ∧
    ((¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyDescribesSystemModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedFamilyDependsOnParametersModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleLiesInParameterSpaceModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleClosedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorSelectedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorIsolatedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleSlowEnoughModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedSectorAdiabaticallyFollowedModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedIntegratedTransportModel) ∧
      (¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedCycleIndexModel) ∧
      ¬sensitivityContext.SelectedAdiabaticCycleTransportSemanticsAt
        changedTransportEqualsIndexUnitsModel) :=
  ⟨all_ten_selected_transport_indices_are_observable,
    selected_adiabatic_cycle_transport_relations_are_not_semantically_inert⟩

namespace DirectSensitivity

/--
A finite completed transport route whose relations are true only on the
selected values. It audits truth sensitivity of the completed physical
proposition, not merely equality with a stored selected record.
-/
def directContext :
    AdiabaticCycleTransportContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedFamily := false
  selectedParameterSpace := false
  selectedCycle := false
  selectedSector := false
  selectedTransportedAmount := false
  selectedTransportUnit := false
  selectedTransportIndex := 0
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  familyDescribesSystemAt := fun family system regime =>
    family = false ∧ system = false ∧ regime = false
  familyDependsOnParametersAt := fun family parameterSpace regime =>
    family = false ∧ parameterSpace = false ∧ regime = false
  cycleLiesInParameterSpaceAt := fun cycle parameterSpace regime =>
    cycle = false ∧ parameterSpace = false ∧ regime = false
  cycleClosedUpToPhysicalEquivalenceAt := fun family cycle regime =>
    family = false ∧ cycle = false ∧ regime = false
  sectorSelectedAt := fun sector system regime =>
    sector = false ∧ system = false ∧ regime = false
  sectorIsolatedAlongCycleAt := fun sector family cycle regime =>
    sector = false ∧ family = false ∧ cycle = false ∧ regime = false
  cycleSlowEnoughAt := fun family cycle regime =>
    family = false ∧ cycle = false ∧ regime = false
  sectorAdiabaticallyFollowedAt := fun sector family cycle regime =>
    sector = false ∧ family = false ∧ cycle = false ∧ regime = false
  integratedTransportCalculatedAt :=
    fun family sector cycle amount regime =>
      family = false ∧ sector = false ∧ cycle = false ∧ amount = false ∧
        regime = false
  cycleIndexCalculatedAt := fun family sector cycle index regime =>
    family = false ∧ sector = false ∧ cycle = false ∧ index = 0 ∧
      regime = false
  transportEqualsIndexUnitsAt := fun amount unit index regime =>
    amount = false ∧ unit = false ∧ index = 0 ∧ regime = false

def directModel :
    AdiabaticCycleTransportModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  directContext.selectedModel

inductive IndexMutation where
  | description
  | system
  | family
  | parameterSpace
  | cycle
  | sector
  | transportedAmount
  | transportUnit
  | transportIndex
  | regime
deriving DecidableEq, Repr

def mutateIndex : IndexMutation ->
    AdiabaticCycleTransportModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => { directModel with description := true }
  | .system => { directModel with system := true }
  | .family => { directModel with family := true }
  | .parameterSpace => { directModel with parameterSpace := true }
  | .cycle => { directModel with cycle := true }
  | .sector => { directModel with sector := true }
  | .transportedAmount => { directModel with transportedAmount := true }
  | .transportUnit => { directModel with transportUnit := true }
  | .transportIndex => { directModel with transportIndex := 1 }
  | .regime => { directModel with regime := true }

inductive RelationMutation where
  | validAt
  | familyDescribesSystemAt
  | familyDependsOnParametersAt
  | cycleLiesInParameterSpaceAt
  | cycleClosedUpToPhysicalEquivalenceAt
  | sectorSelectedAt
  | sectorIsolatedAlongCycleAt
  | cycleSlowEnoughAt
  | sectorAdiabaticallyFollowedAt
  | integratedTransportCalculatedAt
  | cycleIndexCalculatedAt
  | transportEqualsIndexUnitsAt
deriving DecidableEq, Repr

def mutateRelation : RelationMutation ->
    AdiabaticCycleTransportModel
      Bool Bool Bool Bool Bool Bool Bool Bool
  | .validAt => { directModel with validAt := fun _ _ => False }
  | .familyDescribesSystemAt =>
      { directModel with familyDescribesSystemAt := fun _ _ _ => False }
  | .familyDependsOnParametersAt =>
      { directModel with familyDependsOnParametersAt := fun _ _ _ => False }
  | .cycleLiesInParameterSpaceAt =>
      { directModel with cycleLiesInParameterSpaceAt := fun _ _ _ => False }
  | .cycleClosedUpToPhysicalEquivalenceAt =>
      { directModel with
          cycleClosedUpToPhysicalEquivalenceAt := fun _ _ _ => False }
  | .sectorSelectedAt =>
      { directModel with sectorSelectedAt := fun _ _ _ => False }
  | .sectorIsolatedAlongCycleAt =>
      { directModel with sectorIsolatedAlongCycleAt := fun _ _ _ _ => False }
  | .cycleSlowEnoughAt =>
      { directModel with cycleSlowEnoughAt := fun _ _ _ => False }
  | .sectorAdiabaticallyFollowedAt =>
      { directModel with
          sectorAdiabaticallyFollowedAt := fun _ _ _ _ => False }
  | .integratedTransportCalculatedAt =>
      { directModel with
          integratedTransportCalculatedAt := fun _ _ _ _ _ => False }
  | .cycleIndexCalculatedAt =>
      { directModel with cycleIndexCalculatedAt := fun _ _ _ _ _ => False }
  | .transportEqualsIndexUnitsAt =>
      { directModel with
          transportEqualsIndexUnitsAt := fun _ _ _ _ => False }

theorem direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport :
    directModel.NonvacuousQuantizedAdiabaticCycleTransportAt := by
  simp [
    AdiabaticCycleTransportModel.NonvacuousQuantizedAdiabaticCycleTransportAt,
    AdiabaticCycleTransportModel.SelectedSetup,
    AdiabaticCycleTransportModel.QuantizedTransport,
    directModel, directContext, selectedModel, modelAt]

theorem
    every_selected_transport_index_directly_changes_nonvacuous_quantized_transport :
    ∀ mutation,
      ¬((mutateIndex mutation)
        |>.NonvacuousQuantizedAdiabaticCycleTransportAt) := by
  intro mutation
  cases mutation <;>
    simp [
      AdiabaticCycleTransportModel.NonvacuousQuantizedAdiabaticCycleTransportAt,
      AdiabaticCycleTransportModel.SelectedSetup,
      AdiabaticCycleTransportModel.QuantizedTransport,
      mutateIndex, directModel, directContext, selectedModel, modelAt]

theorem
    every_transport_relation_directly_changes_nonvacuous_quantized_transport :
    ∀ mutation,
      ¬((mutateRelation mutation)
        |>.NonvacuousQuantizedAdiabaticCycleTransportAt) := by
  intro mutation
  cases mutation <;>
    simp [
      AdiabaticCycleTransportModel.NonvacuousQuantizedAdiabaticCycleTransportAt,
      AdiabaticCycleTransportModel.SelectedSetup,
      AdiabaticCycleTransportModel.QuantizedTransport,
      mutateRelation, directModel, directContext, selectedModel, modelAt]

theorem
    all_twenty_two_transport_model_components_directly_change_nonvacuous_quantized_transport :
    directModel.NonvacuousQuantizedAdiabaticCycleTransportAt ∧
      (∀ mutation,
        ¬((mutateIndex mutation)
          |>.NonvacuousQuantizedAdiabaticCycleTransportAt)) ∧
        (∀ mutation,
          ¬((mutateRelation mutation)
            |>.NonvacuousQuantizedAdiabaticCycleTransportAt)) :=
  ⟨direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport,
    every_selected_transport_index_directly_changes_nonvacuous_quantized_transport,
    every_transport_relation_directly_changes_nonvacuous_quantized_transport⟩

end DirectSensitivity

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalAdiabaticTransportSource where
  | laughlin1981HallFluxInsertion
  | thouless1983PeriodicParticleTransport
deriving DecidableEq, Repr

inductive PhysicalAdiabaticTransportApplication where
  | laughlinIdealHallLoop
  | laughlinDirtyInteractingHallLoop
  | laughlinThermalizedHallEdge
  | thoulessFiniteTorus
  | thoulessInfiniteFilledBand
  | thoulessCompetingPeriodicPhases
  | thoulessGapClosedHalfCycle
  | thoulessTypeAAlternatingSoliton
  | thoulessTypeBSuccessiveSoliton
deriving DecidableEq, Repr

inductive PhysicalAdiabaticTransportGeometry where
  | hallRibbonLoop
  | finitePeriodicTorus
  | infinitePeriodicChain
deriving DecidableEq, Repr

inductive PhysicalAdiabaticTransportCycle where
  | electromagneticFluxQuantum
  | timePeriodicPotential
  | competingPotentialPhase
  | wholeSystemTranslation
  | relativeSolitonDisplacement
deriving DecidableEq, Repr

inductive PhysicalAdiabaticTransportInterpretiveClaim where
  | selectedSourceQuantizedTransportIsEstablished
  | everyClosedFiniteTorusCycleHasIntegerTransport
  | gaugeReturnAloneEstablishesIntegerChargeTransfer
  | mobilityGapRequiresAnEmptyTotalDensityOfStates
  | dirtyHallIntegerMustEqualItsIdealValue
  | dirtyHallIntegerMustBeNonzero
  | thermalizedEdgesDestroyBulkHallQuantization
  | hallFluxQuantumIsIndependentOfChargeAndPlanckConstant
  | finiteAdiabaticFollowingAloneDeterminesAChernNumber
  | phaseDependentGapClosurePreservesTheSameTransportIndex
  | alternatingTypeASolitonsMustCarryIntegerCharge
  | successiveTypeBSolitonsCanBeFractionalWithZeroChainCharge
  | adiabaticHallArgumentSettlesTunnelingCorrections
  | thermalActivationErrorClaimIsFullyProved
  | competingPeriodResultAutomaticallyProvesIncommensurateExtension
deriving DecidableEq, Repr

structure PhysicalAdiabaticTransportReadout where
  source : PhysicalAdiabaticTransportSource
  application : PhysicalAdiabaticTransportApplication
  geometry : PhysicalAdiabaticTransportGeometry
  cycle : PhysicalAdiabaticTransportCycle
  planckConstant : ℚ
  speedOfLight : ℚ
  electronCharge : ℚ
  fluxQuantum : ℚ
  insertedFlux : ℚ
  transportUnit : ℚ
  transportIndex : Int
  transportedAmount : ℚ
  hallVoltage : ℚ
  hallCurrent : ℚ
  hallConductance : ℚ
  idealLandauIndex : Int
  dirtyHallIndex : Int
  mobilityGap : ℚ
  totalDensityOfStatesGap : ℚ
  edgeGap : ℚ
  fermiGap : ℚ
  spatialPeriod : ℚ
  temporalPeriod : ℚ
  firstChernIndex : Int
  nodeFluxIndex : Int
  finiteTorusTransferredParticles : ℚ
  phasePeriodOne : Nat
  phasePeriodTwo : Nat
  commonPeriod : Nat
  firstPhaseTranslationCount : Int
  secondPhaseTranslationCount : Int
  firstPhaseTransportIndex : Int
  secondPhaseTransportIndex : Int
  commonCellParticleCount : Int
  phaseDependentFirstIndex : Int
  phaseDependentSecondIndex : Int
  gapClosedHalfCycleTransport : ℚ
  typeASolitonCharge : ℚ
  typeBSolitonCharge : ℚ
  chainChargePerCell : ℚ
  extraSolitonCharge : ℚ
  solitonExtent : ℚ
  unitCellLength : ℚ
  cycleClosedUpToGauge : Bool
  fluxGaugeReturnEstablished : Bool
  mobilityGapIsolatesExtendedStates : Bool
  disorderAndInteractionsIncluded : Bool
  adiabaticNoBulkExcitation : Bool
  integerEdgeChargeTransferCalculated : Bool
  edgeThermalizationOccurs : Bool
  isothermalBulkDerivativeMatchesAdiabaticDerivative : Bool
  filledBandsSelected : Bool
  infinitePeriodicSystemSelected : Bool
  finiteTorusSelected : Bool
  twoParameterTorusAvailable : Bool
  firstChernCalculationAvailable : Bool
  nodeFluxCalculationAvailable : Bool
  competingPeriodsCommensurate : Bool
  gapOpenForEveryRelativePhase : Bool
  phaseDependentGapClosure : Bool
  typeASolitonsMustAlternate : Bool
  typeBSolitonsCanOccurSuccessively : Bool
  wholeTranslationIsIntegerTransport : Bool
  relativeSolitonDisplacementIsIntegerTransport : Bool
  incommensurateExtensionProved : Bool
  tunnelingCorrectionsResolved : Bool
  thermalActivationErrorProved : Bool

def physicalLaughlin1981IdealHallReadout :
    PhysicalAdiabaticTransportReadout where
  source := .laughlin1981HallFluxInsertion
  application := .laughlinIdealHallLoop
  geometry := .hallRibbonLoop
  cycle := .electromagneticFluxQuantum
  planckConstant := 4
  speedOfLight := 3
  electronCharge := 2
  fluxQuantum := 6
  insertedFlux := 6
  transportUnit := 2
  transportIndex := 2
  transportedAmount := 4
  hallVoltage := 3
  hallCurrent := 6
  hallConductance := 2
  idealLandauIndex := 2
  dirtyHallIndex := 0
  mobilityGap := 1
  totalDensityOfStatesGap := 1
  edgeGap := 0
  fermiGap := 0
  spatialPeriod := 0
  temporalPeriod := 0
  firstChernIndex := 0
  nodeFluxIndex := 0
  finiteTorusTransferredParticles := 0
  phasePeriodOne := 0
  phasePeriodTwo := 0
  commonPeriod := 0
  firstPhaseTranslationCount := 0
  secondPhaseTranslationCount := 0
  firstPhaseTransportIndex := 0
  secondPhaseTransportIndex := 0
  commonCellParticleCount := 0
  phaseDependentFirstIndex := 0
  phaseDependentSecondIndex := 0
  gapClosedHalfCycleTransport := 0
  typeASolitonCharge := 0
  typeBSolitonCharge := 0
  chainChargePerCell := 0
  extraSolitonCharge := 0
  solitonExtent := 0
  unitCellLength := 0
  cycleClosedUpToGauge := true
  fluxGaugeReturnEstablished := true
  mobilityGapIsolatesExtendedStates := true
  disorderAndInteractionsIncluded := false
  adiabaticNoBulkExcitation := true
  integerEdgeChargeTransferCalculated := true
  edgeThermalizationOccurs := false
  isothermalBulkDerivativeMatchesAdiabaticDerivative := false
  filledBandsSelected := false
  infinitePeriodicSystemSelected := false
  finiteTorusSelected := false
  twoParameterTorusAvailable := false
  firstChernCalculationAvailable := false
  nodeFluxCalculationAvailable := false
  competingPeriodsCommensurate := false
  gapOpenForEveryRelativePhase := false
  phaseDependentGapClosure := false
  typeASolitonsMustAlternate := false
  typeBSolitonsCanOccurSuccessively := false
  wholeTranslationIsIntegerTransport := false
  relativeSolitonDisplacementIsIntegerTransport := false
  incommensurateExtensionProved := false
  tunnelingCorrectionsResolved := false
  thermalActivationErrorProved := false

def physicalLaughlin1981DirtyInteractingHallReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalLaughlin1981IdealHallReadout with
    application := .laughlinDirtyInteractingHallLoop
    transportIndex := 1
    transportedAmount := 2
    hallCurrent := 3
    hallConductance := 1
    dirtyHallIndex := 1
    totalDensityOfStatesGap := 0
    disorderAndInteractionsIncluded := true }

def physicalLaughlin1981DirtyZeroHallReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
    transportIndex := 0
    transportedAmount := 0
    hallCurrent := 0
    hallConductance := 0
    dirtyHallIndex := 0 }

def physicalLaughlin1981ThermalizedEdgeReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
    application := .laughlinThermalizedHallEdge
    edgeGap := 0
    edgeThermalizationOccurs := true
    isothermalBulkDerivativeMatchesAdiabaticDerivative := true }

def physicalThouless1983InfiniteFilledBandReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalLaughlin1981IdealHallReadout with
    source := .thouless1983PeriodicParticleTransport
    application := .thoulessInfiniteFilledBand
    geometry := .infinitePeriodicChain
    cycle := .timePeriodicPotential
    planckConstant := 1
    speedOfLight := 0
    electronCharge := 0
    fluxQuantum := 0
    insertedFlux := 0
    transportUnit := 1
    transportIndex := 2
    transportedAmount := 2
    hallVoltage := 0
    hallCurrent := 0
    hallConductance := 0
    idealLandauIndex := 0
    mobilityGap := 0
    totalDensityOfStatesGap := 0
    fermiGap := 1
    spatialPeriod := 2
    temporalPeriod := 3
    firstChernIndex := 2
    nodeFluxIndex := 2
    cycleClosedUpToGauge := false
    fluxGaugeReturnEstablished := false
    mobilityGapIsolatesExtendedStates := false
    integerEdgeChargeTransferCalculated := false
    filledBandsSelected := true
    infinitePeriodicSystemSelected := true
    twoParameterTorusAvailable := true
    firstChernCalculationAvailable := true
    nodeFluxCalculationAvailable := true }

def physicalThouless1983FiniteTorusReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalThouless1983InfiniteFilledBandReadout with
    application := .thoulessFiniteTorus
    geometry := .finitePeriodicTorus
    transportIndex := 0
    transportedAmount := 1 / 2
    firstChernIndex := 0
    nodeFluxIndex := 0
    finiteTorusTransferredParticles := 1 / 2
    filledBandsSelected := false
    infinitePeriodicSystemSelected := false
    finiteTorusSelected := true
    twoParameterTorusAvailable := false
    firstChernCalculationAvailable := false
    nodeFluxCalculationAvailable := false }

def physicalThouless1983CompetingPeriodsReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalThouless1983InfiniteFilledBandReadout with
    application := .thoulessCompetingPeriodicPhases
    cycle := .competingPotentialPhase
    phasePeriodOne := 2
    phasePeriodTwo := 3
    commonPeriod := 6
    firstPhaseTranslationCount := 3
    secondPhaseTranslationCount := 2
    firstPhaseTransportIndex := 1
    secondPhaseTransportIndex := 2
    commonCellParticleCount := 7
    competingPeriodsCommensurate := true
    gapOpenForEveryRelativePhase := true }

def physicalThouless1983GapClosedHalfCycleReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalThouless1983CompetingPeriodsReadout with
    application := .thoulessGapClosedHalfCycle
    transportIndex := 0
    transportedAmount := 1 / 2
    gapOpenForEveryRelativePhase := false
    phaseDependentGapClosure := true
    phaseDependentFirstIndex := 1
    phaseDependentSecondIndex := 2
    gapClosedHalfCycleTransport := 1 / 2 }

def physicalThouless1983TypeAAlternatingSolitonReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalThouless1983InfiniteFilledBandReadout with
    application := .thoulessTypeAAlternatingSoliton
    cycle := .relativeSolitonDisplacement
    typeASolitonCharge := 1 / 2
    typeASolitonsMustAlternate := true
    firstChernCalculationAvailable := false
    nodeFluxCalculationAvailable := false }

def physicalThouless1983TypeBSuccessiveSolitonReadout :
    PhysicalAdiabaticTransportReadout :=
  { physicalThouless1983InfiniteFilledBandReadout with
    application := .thoulessTypeBSuccessiveSoliton
    cycle := .relativeSolitonDisplacement
    typeBSolitonCharge := 3 / 2
    chainChargePerCell := 1
    extraSolitonCharge := 2
    solitonExtent := 1
    unitCellLength := 2
    typeBSolitonsCanOccurSuccessively := true
    wholeTranslationIsIntegerTransport := true
    relativeSolitonDisplacementIsIntegerTransport := true }

def PhysicalQuantizedAdiabaticTransportAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  0 < readout.transportUnit ∧
    readout.transportedAmount =
        (readout.transportIndex : ℚ) * readout.transportUnit ∧
      readout.adiabaticNoBulkExcitation = true ∧
        readout.tunnelingCorrectionsResolved = false ∧
          readout.thermalActivationErrorProved = false ∧
            DirectSensitivity.directModel.NonvacuousQuantizedAdiabaticCycleTransportAt

def PhysicalLaughlinHallFluxTransportAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .laughlin1981HallFluxInsertion ∧
    readout.geometry = .hallRibbonLoop ∧
      readout.cycle = .electromagneticFluxQuantum ∧
        PhysicalQuantizedAdiabaticTransportAt readout ∧
          0 < readout.planckConstant ∧
            0 < readout.speedOfLight ∧
              0 < readout.electronCharge ∧
                readout.fluxQuantum =
                    readout.planckConstant * readout.speedOfLight /
                      readout.electronCharge ∧
                  readout.insertedFlux = readout.fluxQuantum ∧
                    readout.cycleClosedUpToGauge = true ∧
                      readout.fluxGaugeReturnEstablished = true ∧
                        0 < readout.mobilityGap ∧
                          readout.mobilityGapIsolatesExtendedStates = true ∧
                            readout.integerEdgeChargeTransferCalculated = true ∧
                              readout.transportUnit = readout.electronCharge ∧
                                readout.hallConductance =
                                    (readout.transportIndex : ℚ) *
                                      readout.electronCharge ^ 2 /
                                        readout.planckConstant ∧
                                  readout.hallCurrent =
                                      readout.hallConductance *
                                        readout.hallVoltage ∧
                                    ((readout.application = .laughlinIdealHallLoop ∧
                                        readout.idealLandauIndex =
                                            readout.transportIndex ∧
                                          readout.disorderAndInteractionsIncluded =
                                            false) ∨
                                      (readout.application =
                                          .laughlinDirtyInteractingHallLoop ∧
                                        readout.dirtyHallIndex =
                                            readout.transportIndex ∧
                                          readout.disorderAndInteractionsIncluded =
                                              true ∧
                                            readout.totalDensityOfStatesGap =
                                              0) ∨
                                      (readout.application =
                                          .laughlinThermalizedHallEdge ∧
                                        readout.dirtyHallIndex =
                                            readout.transportIndex ∧
                                          readout.disorderAndInteractionsIncluded =
                                              true ∧
                                            readout.totalDensityOfStatesGap =
                                                0 ∧
                                              readout.edgeGap = 0 ∧
                                                readout.edgeThermalizationOccurs =
                                                    true ∧
                                                  readout.isothermalBulkDerivativeMatchesAdiabaticDerivative =
                                                    true))

def PhysicalThoulessInfiniteFilledBandAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .thouless1983PeriodicParticleTransport ∧
    readout.geometry = .infinitePeriodicChain ∧
      (readout.application = .thoulessInfiniteFilledBand ∨
        readout.application = .thoulessCompetingPeriodicPhases) ∧
        PhysicalQuantizedAdiabaticTransportAt readout ∧
          readout.infinitePeriodicSystemSelected = true ∧
            readout.finiteTorusSelected = false ∧
              readout.filledBandsSelected = true ∧
                0 < readout.fermiGap ∧
                  0 < readout.spatialPeriod ∧
                    0 < readout.temporalPeriod ∧
                      readout.twoParameterTorusAvailable = true ∧
                        readout.firstChernCalculationAvailable = true ∧
                          readout.nodeFluxCalculationAvailable = true ∧
                            readout.firstChernIndex = readout.transportIndex ∧
                              readout.nodeFluxIndex = readout.transportIndex ∧
                                readout.incommensurateExtensionProved = false

def PhysicalThoulessFiniteTorusAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .thouless1983PeriodicParticleTransport ∧
    readout.application = .thoulessFiniteTorus ∧
      readout.geometry = .finitePeriodicTorus ∧
        readout.finiteTorusSelected = true ∧
          readout.infinitePeriodicSystemSelected = false ∧
            readout.filledBandsSelected = false ∧
              0 < readout.finiteTorusTransferredParticles ∧
                readout.finiteTorusTransferredParticles =
                    readout.transportedAmount ∧
                  readout.transportedAmount ≠
                      (readout.transportIndex : ℚ) * readout.transportUnit ∧
                    readout.firstChernCalculationAvailable = false

def PhysicalThoulessCompetingPeriodsAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  PhysicalThoulessInfiniteFilledBandAt readout ∧
    readout.application = .thoulessCompetingPeriodicPhases ∧
      readout.cycle = .competingPotentialPhase ∧
        0 < readout.phasePeriodOne ∧
          0 < readout.phasePeriodTwo ∧
            readout.commonPeriod =
                readout.phasePeriodOne * readout.phasePeriodTwo ∧
              readout.competingPeriodsCommensurate = true ∧
                readout.gapOpenForEveryRelativePhase = true ∧
                  readout.firstPhaseTranslationCount *
                        readout.firstPhaseTransportIndex +
                      readout.secondPhaseTranslationCount *
                        readout.secondPhaseTransportIndex =
                    readout.commonCellParticleCount

def PhysicalThoulessGapClosedHalfTransportAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .thouless1983PeriodicParticleTransport ∧
    readout.application = .thoulessGapClosedHalfCycle ∧
      readout.phaseDependentGapClosure = true ∧
        readout.gapOpenForEveryRelativePhase = false ∧
          readout.phaseDependentFirstIndex ≠
              readout.phaseDependentSecondIndex ∧
            readout.gapClosedHalfCycleTransport = 1 / 2 ∧
              readout.transportedAmount = readout.gapClosedHalfCycleTransport

def PhysicalThoulessTypeASolitonAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .thouless1983PeriodicParticleTransport ∧
    readout.application = .thoulessTypeAAlternatingSoliton ∧
      readout.typeASolitonsMustAlternate = true ∧
        readout.typeASolitonCharge = 1 / 2 ∧
          readout.typeBSolitonsCanOccurSuccessively = false

def PhysicalThoulessTypeBSolitonAt
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = .thouless1983PeriodicParticleTransport ∧
    readout.application = .thoulessTypeBSuccessiveSoliton ∧
      readout.typeBSolitonsCanOccurSuccessively = true ∧
        readout.wholeTranslationIsIntegerTransport = true ∧
          readout.relativeSolitonDisplacementIsIntegerTransport = true ∧
            0 < readout.unitCellLength ∧
              readout.chainChargePerCell ≠ 0 ∧
                readout.typeBSolitonCharge =
                    readout.extraSolitonCharge -
                      readout.chainChargePerCell * readout.solitonExtent /
                        readout.unitCellLength

def PhysicalSourceQuantizedAdiabaticTransportAt
    (source : PhysicalAdiabaticTransportSource)
    (readout : PhysicalAdiabaticTransportReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .laughlin1981HallFluxInsertion =>
        PhysicalLaughlinHallFluxTransportAt readout
    | .thouless1983PeriodicParticleTransport =>
        PhysicalThoulessInfiniteFilledBandAt readout

def physicalAdiabaticTransportInterpretationPossibility :
    PossibilityStatusContext
      PhysicalAdiabaticTransportInterpretiveClaim PhysicalAdiabaticTransportSource where
  consideredPossibleAt := fun _ _ => True

def physicalAdiabaticTransportInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalAdiabaticTransportInterpretiveClaim PhysicalAdiabaticTransportSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceQuantizedTransportIsEstablished

def physicalLaughlinWrongFluxQuantumControl :=
  { physicalLaughlin1981IdealHallReadout with fluxQuantum := 4 }

def physicalLaughlinMissingGaugeReturnControl :=
  { physicalLaughlin1981IdealHallReadout with fluxGaugeReturnEstablished := false }

def physicalLaughlinMissingMobilityGapControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with mobilityGap := 0 }

def physicalLaughlinNoExtendedStateIsolationControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
      mobilityGapIsolatesExtendedStates := false }

def physicalLaughlinMissingIntegerTransferControl :=
  { physicalLaughlin1981IdealHallReadout with
      integerEdgeChargeTransferCalculated := false }

def physicalLaughlinWrongTransportUnitControl :=
  { physicalLaughlin1981IdealHallReadout with transportUnit := 1 }

def physicalLaughlinWrongConductanceControl :=
  { physicalLaughlin1981IdealHallReadout with hallConductance := 1 }

def physicalLaughlinDirtyIntegerForcedIdealControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with dirtyHallIndex := 2 }

def physicalLaughlinDirtyDensityGapRequiredControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
      totalDensityOfStatesGap := 1 }

def physicalLaughlinMissingEdgeEquilibrationControl :=
  { physicalLaughlin1981ThermalizedEdgeReadout with
      isothermalBulkDerivativeMatchesAdiabaticDerivative := false }

def physicalLaughlinEdgeGapFalselyOpenControl :=
  { physicalLaughlin1981ThermalizedEdgeReadout with edgeGap := 1 }

def physicalLaughlinTunnelingClaimedResolvedControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
      tunnelingCorrectionsResolved := true }

def physicalLaughlinThermalActivationClaimedProvedControl :=
  { physicalLaughlin1981DirtyInteractingHallReadout with
      thermalActivationErrorProved := true }

def physicalThoulessFiniteTorusClaimedQuantizedControl :=
  { physicalThouless1983FiniteTorusReadout with transportedAmount := 0 }

def physicalThoulessFiniteTorusClaimedInfiniteControl :=
  { physicalThouless1983FiniteTorusReadout with
      infinitePeriodicSystemSelected := true }

def physicalThoulessMissingFilledBandsControl :=
  { physicalThouless1983InfiniteFilledBandReadout with filledBandsSelected := false }

def physicalThoulessMissingFermiGapControl :=
  { physicalThouless1983InfiniteFilledBandReadout with fermiGap := 0 }

def physicalThoulessMissingTwoParameterTorusControl :=
  { physicalThouless1983InfiniteFilledBandReadout with
      twoParameterTorusAvailable := false }

def physicalThoulessMissingChernCalculationControl :=
  { physicalThouless1983InfiniteFilledBandReadout with
      firstChernCalculationAvailable := false }

def physicalThoulessWrongChernIndexControl :=
  { physicalThouless1983InfiniteFilledBandReadout with firstChernIndex := 1 }

def physicalThoulessWrongNodeFluxIndexControl :=
  { physicalThouless1983InfiniteFilledBandReadout with nodeFluxIndex := 1 }

def physicalThoulessWrongCommonPeriodControl :=
  { physicalThouless1983CompetingPeriodsReadout with commonPeriod := 5 }

def physicalThoulessWrongPhaseParticleCountControl :=
  { physicalThouless1983CompetingPeriodsReadout with commonCellParticleCount := 6 }

def physicalThoulessPhaseGapClosureControl :=
  { physicalThouless1983CompetingPeriodsReadout with
      gapOpenForEveryRelativePhase := false }

def physicalThoulessGapClosedIndexClaimedInvariantControl :=
  { physicalThouless1983GapClosedHalfCycleReadout with
      phaseDependentSecondIndex := 1 }

def physicalThoulessGapClosedHalfChargeErasedControl :=
  { physicalThouless1983GapClosedHalfCycleReadout with
      gapClosedHalfCycleTransport := 1 }

def physicalThoulessTypeAFractionalChargeErasedControl :=
  { physicalThouless1983TypeAAlternatingSolitonReadout with
      typeASolitonCharge := 1 }

def physicalThoulessTypeAAlternationErasedControl :=
  { physicalThouless1983TypeAAlternatingSolitonReadout with
      typeASolitonsMustAlternate := false }

def physicalThoulessTypeBZeroChainChargeControl :=
  { physicalThouless1983TypeBSuccessiveSolitonReadout with
      chainChargePerCell := 0 }

def physicalThoulessTypeBWrongSolitonChargeControl :=
  { physicalThouless1983TypeBSuccessiveSolitonReadout with
      typeBSolitonCharge := 1 }

def physicalThoulessTypeBMissingRelativeTranslationControl :=
  { physicalThouless1983TypeBSuccessiveSolitonReadout with
      relativeSolitonDisplacementIsIntegerTransport := false }

def physicalThoulessIncommensurateExtensionClaimedProvedControl :=
  { physicalThouless1983CompetingPeriodsReadout with
      incommensurateExtensionProved := true }

theorem physical_laughlin_ideal_flux_insertion_is_nonvacuous :
    PhysicalLaughlinHallFluxTransportAt physicalLaughlin1981IdealHallReadout := by
  norm_num [PhysicalLaughlinHallFluxTransportAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_laughlin_dirty_interacting_flux_insertion_is_nonvacuous :
    PhysicalLaughlinHallFluxTransportAt
      physicalLaughlin1981DirtyInteractingHallReadout := by
  norm_num [PhysicalLaughlinHallFluxTransportAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalLaughlin1981DirtyInteractingHallReadout,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_laughlin_dirty_zero_integer_flux_insertion_is_nonvacuous :
    PhysicalLaughlinHallFluxTransportAt
      physicalLaughlin1981DirtyZeroHallReadout := by
  norm_num [PhysicalLaughlinHallFluxTransportAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalLaughlin1981DirtyZeroHallReadout,
    physicalLaughlin1981DirtyInteractingHallReadout,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_laughlin_thermalized_edge_transport_is_nonvacuous :
    PhysicalLaughlinHallFluxTransportAt
      physicalLaughlin1981ThermalizedEdgeReadout := by
  norm_num [PhysicalLaughlinHallFluxTransportAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalLaughlin1981ThermalizedEdgeReadout,
    physicalLaughlin1981DirtyInteractingHallReadout,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_thouless_infinite_filled_band_transport_is_nonvacuous :
    PhysicalThoulessInfiniteFilledBandAt
      physicalThouless1983InfiniteFilledBandReadout := by
  norm_num [PhysicalThoulessInfiniteFilledBandAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_thouless_finite_torus_noninteger_transport_is_nonvacuous :
    PhysicalThoulessFiniteTorusAt physicalThouless1983FiniteTorusReadout := by
  norm_num [PhysicalThoulessFiniteTorusAt,
    physicalThouless1983FiniteTorusReadout,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout]

theorem physical_thouless_commensurate_phase_transport_is_nonvacuous :
    PhysicalThoulessCompetingPeriodsAt
      physicalThouless1983CompetingPeriodsReadout := by
  norm_num [PhysicalThoulessCompetingPeriodsAt,
    PhysicalThoulessInfiniteFilledBandAt,
    PhysicalQuantizedAdiabaticTransportAt,
    physicalThouless1983CompetingPeriodsReadout,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout,
    DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]

theorem physical_thouless_gap_closed_half_cycle_is_nonvacuous :
    PhysicalThoulessGapClosedHalfTransportAt
      physicalThouless1983GapClosedHalfCycleReadout := by
  norm_num [PhysicalThoulessGapClosedHalfTransportAt,
    physicalThouless1983GapClosedHalfCycleReadout,
    physicalThouless1983CompetingPeriodsReadout,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout]

theorem physical_thouless_type_a_fractional_soliton_is_nonvacuous :
    PhysicalThoulessTypeASolitonAt
      physicalThouless1983TypeAAlternatingSolitonReadout := by
  norm_num [PhysicalThoulessTypeASolitonAt,
    physicalThouless1983TypeAAlternatingSolitonReadout,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout]

theorem physical_thouless_type_b_chain_charge_soliton_is_nonvacuous :
    PhysicalThoulessTypeBSolitonAt
      physicalThouless1983TypeBSuccessiveSolitonReadout := by
  norm_num [PhysicalThoulessTypeBSolitonAt,
    physicalThouless1983TypeBSuccessiveSolitonReadout,
    physicalThouless1983InfiniteFilledBandReadout,
    physicalLaughlin1981IdealHallReadout]

theorem laughlin_flux_quantum_gauge_return_and_integer_transfer_are_independent :
    PhysicalLaughlinHallFluxTransportAt physicalLaughlin1981IdealHallReadout ∧
      physicalLaughlin1981IdealHallReadout.planckConstant = 4 ∧
        physicalLaughlin1981IdealHallReadout.speedOfLight = 3 ∧
          physicalLaughlin1981IdealHallReadout.electronCharge = 2 ∧
            physicalLaughlin1981IdealHallReadout.fluxQuantum = 6 ∧
              physicalLaughlin1981IdealHallReadout.transportedAmount = 4 ∧
                ¬PhysicalLaughlinHallFluxTransportAt
                    physicalLaughlinWrongFluxQuantumControl ∧
                  ¬PhysicalLaughlinHallFluxTransportAt
                      physicalLaughlinMissingGaugeReturnControl ∧
                    ¬PhysicalLaughlinHallFluxTransportAt
                      physicalLaughlinMissingIntegerTransferControl := by
  refine ⟨physical_laughlin_ideal_flux_insertion_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinHallFluxTransportAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalLaughlinWrongFluxQuantumControl,
      physicalLaughlinMissingGaugeReturnControl,
      physicalLaughlinMissingIntegerTransferControl,
      physicalLaughlin1981IdealHallReadout]

theorem laughlin_hall_conductance_requires_charge_squared_and_the_transport_unit :
    PhysicalLaughlinHallFluxTransportAt physicalLaughlin1981IdealHallReadout ∧
      physicalLaughlin1981IdealHallReadout.transportIndex = 2 ∧
        physicalLaughlin1981IdealHallReadout.transportUnit = 2 ∧
          physicalLaughlin1981IdealHallReadout.hallConductance = 2 ∧
            physicalLaughlin1981IdealHallReadout.hallCurrent = 6 ∧
              ¬PhysicalLaughlinHallFluxTransportAt
                  physicalLaughlinWrongTransportUnitControl ∧
                ¬PhysicalLaughlinHallFluxTransportAt
                  physicalLaughlinWrongConductanceControl := by
  refine ⟨physical_laughlin_ideal_flux_insertion_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinHallFluxTransportAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalLaughlinWrongTransportUnitControl,
      physicalLaughlinWrongConductanceControl,
      physicalLaughlin1981IdealHallReadout]

theorem dirty_hall_mobility_gap_allows_changed_or_zero_integer_without_density_gap :
    PhysicalLaughlinHallFluxTransportAt
        physicalLaughlin1981DirtyInteractingHallReadout ∧
      PhysicalLaughlinHallFluxTransportAt
          physicalLaughlin1981DirtyZeroHallReadout ∧
        physicalLaughlin1981IdealHallReadout.idealLandauIndex = 2 ∧
          physicalLaughlin1981DirtyInteractingHallReadout.dirtyHallIndex = 1 ∧
            physicalLaughlin1981DirtyZeroHallReadout.dirtyHallIndex = 0 ∧
              physicalLaughlin1981DirtyInteractingHallReadout.mobilityGap = 1 ∧
                physicalLaughlin1981DirtyInteractingHallReadout.totalDensityOfStatesGap =
                    0 ∧
                  ¬PhysicalLaughlinHallFluxTransportAt
                      physicalLaughlinMissingMobilityGapControl ∧
                    ¬PhysicalLaughlinHallFluxTransportAt
                        physicalLaughlinNoExtendedStateIsolationControl ∧
                      ¬PhysicalLaughlinHallFluxTransportAt
                          physicalLaughlinDirtyIntegerForcedIdealControl ∧
                        ¬PhysicalLaughlinHallFluxTransportAt
                          physicalLaughlinDirtyDensityGapRequiredControl := by
  refine
    ⟨physical_laughlin_dirty_interacting_flux_insertion_is_nonvacuous,
      physical_laughlin_dirty_zero_integer_flux_insertion_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinHallFluxTransportAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalLaughlinMissingMobilityGapControl,
      physicalLaughlinNoExtendedStateIsolationControl,
      physicalLaughlinDirtyIntegerForcedIdealControl,
      physicalLaughlinDirtyDensityGapRequiredControl,
      physicalLaughlin1981DirtyInteractingHallReadout,
      physicalLaughlin1981IdealHallReadout]

theorem thermalized_gapless_hall_edges_preserve_bulk_quantization_conditionally :
    PhysicalLaughlinHallFluxTransportAt
        physicalLaughlin1981ThermalizedEdgeReadout ∧
      physicalLaughlin1981ThermalizedEdgeReadout.edgeGap = 0 ∧
        physicalLaughlin1981ThermalizedEdgeReadout.edgeThermalizationOccurs =
            true ∧
          physicalLaughlin1981ThermalizedEdgeReadout.isothermalBulkDerivativeMatchesAdiabaticDerivative =
              true ∧
            ¬PhysicalLaughlinHallFluxTransportAt
                physicalLaughlinMissingEdgeEquilibrationControl ∧
              ¬PhysicalLaughlinHallFluxTransportAt
                physicalLaughlinEdgeGapFalselyOpenControl := by
  refine ⟨physical_laughlin_thermalized_edge_transport_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinHallFluxTransportAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalLaughlinMissingEdgeEquilibrationControl,
      physicalLaughlinEdgeGapFalselyOpenControl,
      physicalLaughlin1981ThermalizedEdgeReadout,
      physicalLaughlin1981DirtyInteractingHallReadout,
      physicalLaughlin1981IdealHallReadout,
      DirectSensitivity.direct_model_exhibits_nonvacuous_quantized_adiabatic_cycle_transport]
  all_goals decide

theorem finite_torus_adiabatic_following_does_not_imply_integer_particle_transport :
    PhysicalThoulessFiniteTorusAt physicalThouless1983FiniteTorusReadout ∧
      physicalThouless1983FiniteTorusReadout.finiteTorusTransferredParticles =
          1 / 2 ∧
        physicalThouless1983FiniteTorusReadout.infinitePeriodicSystemSelected =
            false ∧
          physicalThouless1983FiniteTorusReadout.firstChernCalculationAvailable =
              false ∧
            ¬PhysicalThoulessFiniteTorusAt
                physicalThoulessFiniteTorusClaimedQuantizedControl ∧
              ¬PhysicalThoulessFiniteTorusAt
                physicalThoulessFiniteTorusClaimedInfiniteControl := by
  refine ⟨physical_thouless_finite_torus_noninteger_transport_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessFiniteTorusAt,
      physicalThoulessFiniteTorusClaimedQuantizedControl,
      physicalThoulessFiniteTorusClaimedInfiniteControl,
      physicalThouless1983FiniteTorusReadout,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem infinite_filled_band_transport_requires_gap_chern_class_and_node_flux :
    PhysicalThoulessInfiniteFilledBandAt
        physicalThouless1983InfiniteFilledBandReadout ∧
      physicalThouless1983InfiniteFilledBandReadout.transportIndex = 2 ∧
        physicalThouless1983InfiniteFilledBandReadout.firstChernIndex = 2 ∧
          physicalThouless1983InfiniteFilledBandReadout.nodeFluxIndex = 2 ∧
            physicalThouless1983InfiniteFilledBandReadout.transportedAmount =
                2 ∧
              ¬PhysicalThoulessInfiniteFilledBandAt
                  physicalThoulessMissingFilledBandsControl ∧
                ¬PhysicalThoulessInfiniteFilledBandAt
                    physicalThoulessMissingFermiGapControl ∧
                  ¬PhysicalThoulessInfiniteFilledBandAt
                      physicalThoulessMissingTwoParameterTorusControl ∧
                    ¬PhysicalThoulessInfiniteFilledBandAt
                        physicalThoulessMissingChernCalculationControl ∧
                      ¬PhysicalThoulessInfiniteFilledBandAt
                          physicalThoulessWrongChernIndexControl ∧
                        ¬PhysicalThoulessInfiniteFilledBandAt
                          physicalThoulessWrongNodeFluxIndexControl := by
  refine ⟨physical_thouless_infinite_filled_band_transport_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessInfiniteFilledBandAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalThoulessMissingFilledBandsControl,
      physicalThoulessMissingFermiGapControl,
      physicalThoulessMissingTwoParameterTorusControl,
      physicalThoulessMissingChernCalculationControl,
      physicalThoulessWrongChernIndexControl,
      physicalThoulessWrongNodeFluxIndexControl,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem competing_period_gap_labels_require_commensurability_and_an_open_all_phase_gap :
    PhysicalThoulessCompetingPeriodsAt
        physicalThouless1983CompetingPeriodsReadout ∧
      physicalThouless1983CompetingPeriodsReadout.phasePeriodOne = 2 ∧
        physicalThouless1983CompetingPeriodsReadout.phasePeriodTwo = 3 ∧
          physicalThouless1983CompetingPeriodsReadout.commonPeriod = 6 ∧
            physicalThouless1983CompetingPeriodsReadout.commonCellParticleCount =
                7 ∧
              ¬PhysicalThoulessCompetingPeriodsAt
                  physicalThoulessWrongCommonPeriodControl ∧
                ¬PhysicalThoulessCompetingPeriodsAt
                    physicalThoulessWrongPhaseParticleCountControl ∧
                  ¬PhysicalThoulessCompetingPeriodsAt
                      physicalThoulessPhaseGapClosureControl ∧
                    ¬PhysicalThoulessCompetingPeriodsAt
                      physicalThoulessIncommensurateExtensionClaimedProvedControl := by
  refine ⟨physical_thouless_commensurate_phase_transport_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessCompetingPeriodsAt,
      PhysicalThoulessInfiniteFilledBandAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalThoulessWrongCommonPeriodControl,
      physicalThoulessWrongPhaseParticleCountControl,
      physicalThoulessPhaseGapClosureControl,
      physicalThoulessIncommensurateExtensionClaimedProvedControl,
      physicalThouless1983CompetingPeriodsReadout,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem phase_dependent_gap_closure_permits_half_integer_cycle_transport :
    PhysicalThoulessGapClosedHalfTransportAt
        physicalThouless1983GapClosedHalfCycleReadout ∧
      physicalThouless1983GapClosedHalfCycleReadout.phaseDependentFirstIndex =
          1 ∧
        physicalThouless1983GapClosedHalfCycleReadout.phaseDependentSecondIndex =
            2 ∧
          physicalThouless1983GapClosedHalfCycleReadout.gapClosedHalfCycleTransport =
              1 / 2 ∧
            ¬PhysicalThoulessGapClosedHalfTransportAt
                physicalThoulessGapClosedIndexClaimedInvariantControl ∧
              ¬PhysicalThoulessGapClosedHalfTransportAt
                physicalThoulessGapClosedHalfChargeErasedControl := by
  refine ⟨physical_thouless_gap_closed_half_cycle_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessGapClosedHalfTransportAt,
      physicalThoulessGapClosedIndexClaimedInvariantControl,
      physicalThoulessGapClosedHalfChargeErasedControl,
      physicalThouless1983GapClosedHalfCycleReadout,
      physicalThouless1983CompetingPeriodsReadout,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem alternating_type_a_solitons_need_not_have_integer_charge :
    PhysicalThoulessTypeASolitonAt
        physicalThouless1983TypeAAlternatingSolitonReadout ∧
      physicalThouless1983TypeAAlternatingSolitonReadout.typeASolitonsMustAlternate =
          true ∧
        physicalThouless1983TypeAAlternatingSolitonReadout.typeASolitonCharge =
            1 / 2 ∧
          ¬PhysicalThoulessTypeASolitonAt
              physicalThoulessTypeAFractionalChargeErasedControl ∧
            ¬PhysicalThoulessTypeASolitonAt
              physicalThoulessTypeAAlternationErasedControl := by
  refine ⟨physical_thouless_type_a_fractional_soliton_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessTypeASolitonAt,
      physicalThoulessTypeAFractionalChargeErasedControl,
      physicalThoulessTypeAAlternationErasedControl,
      physicalThouless1983TypeAAlternatingSolitonReadout,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem successive_type_b_fractional_solitons_require_nonzero_chain_charge :
    PhysicalThoulessTypeBSolitonAt
        physicalThouless1983TypeBSuccessiveSolitonReadout ∧
      physicalThouless1983TypeBSuccessiveSolitonReadout.chainChargePerCell =
          1 ∧
        physicalThouless1983TypeBSuccessiveSolitonReadout.extraSolitonCharge =
            2 ∧
          physicalThouless1983TypeBSuccessiveSolitonReadout.typeBSolitonCharge =
              3 / 2 ∧
            ¬PhysicalThoulessTypeBSolitonAt
                physicalThoulessTypeBZeroChainChargeControl ∧
              ¬PhysicalThoulessTypeBSolitonAt
                  physicalThoulessTypeBWrongSolitonChargeControl ∧
                ¬PhysicalThoulessTypeBSolitonAt
                  physicalThoulessTypeBMissingRelativeTranslationControl := by
  refine ⟨physical_thouless_type_b_chain_charge_soliton_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalThoulessTypeBSolitonAt,
      physicalThoulessTypeBZeroChainChargeControl,
      physicalThoulessTypeBWrongSolitonChargeControl,
      physicalThoulessTypeBMissingRelativeTranslationControl,
      physicalThouless1983TypeBSuccessiveSolitonReadout,
      physicalThouless1983InfiniteFilledBandReadout,
      physicalLaughlin1981IdealHallReadout]

theorem source_quantized_transport_does_not_settle_tunneling_or_thermal_activation :
    PhysicalLaughlinHallFluxTransportAt
        physicalLaughlin1981DirtyInteractingHallReadout ∧
      physicalLaughlin1981DirtyInteractingHallReadout.tunnelingCorrectionsResolved =
          false ∧
        physicalLaughlin1981DirtyInteractingHallReadout.thermalActivationErrorProved =
            false ∧
          ¬PhysicalLaughlinHallFluxTransportAt
              physicalLaughlinTunnelingClaimedResolvedControl ∧
            ¬PhysicalLaughlinHallFluxTransportAt
              physicalLaughlinThermalActivationClaimedProvedControl := by
  refine ⟨physical_laughlin_dirty_interacting_flux_insertion_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalLaughlinHallFluxTransportAt,
      PhysicalQuantizedAdiabaticTransportAt,
      physicalLaughlinTunnelingClaimedResolvedControl,
      physicalLaughlinThermalActivationClaimedProvedControl,
      physicalLaughlin1981DirtyInteractingHallReadout,
      physicalLaughlin1981IdealHallReadout]

theorem adiabatic_transport_source_overclaims_remain_epistemically_open :
    physicalAdiabaticTransportInterpretationPossibility.TentativeAt
        physicalAdiabaticTransportInterpretationEstablishment
          .gaugeReturnAloneEstablishesIntegerChargeTransfer
            .laughlin1981HallFluxInsertion ∧
      physicalAdiabaticTransportInterpretationPossibility.TentativeAt
          physicalAdiabaticTransportInterpretationEstablishment
            .mobilityGapRequiresAnEmptyTotalDensityOfStates
              .laughlin1981HallFluxInsertion ∧
        physicalAdiabaticTransportInterpretationPossibility.TentativeAt
            physicalAdiabaticTransportInterpretationEstablishment
              .dirtyHallIntegerMustEqualItsIdealValue
                .laughlin1981HallFluxInsertion ∧
          physicalAdiabaticTransportInterpretationPossibility.TentativeAt
              physicalAdiabaticTransportInterpretationEstablishment
                .dirtyHallIntegerMustBeNonzero
                  .laughlin1981HallFluxInsertion ∧
            physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                physicalAdiabaticTransportInterpretationEstablishment
                  .everyClosedFiniteTorusCycleHasIntegerTransport
                    .thouless1983PeriodicParticleTransport ∧
              physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                  physicalAdiabaticTransportInterpretationEstablishment
                    .phaseDependentGapClosurePreservesTheSameTransportIndex
                      .thouless1983PeriodicParticleTransport ∧
                physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                    physicalAdiabaticTransportInterpretationEstablishment
                      .alternatingTypeASolitonsMustCarryIntegerCharge
                        .thouless1983PeriodicParticleTransport ∧
                  physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                      physicalAdiabaticTransportInterpretationEstablishment
                        .successiveTypeBSolitonsCanBeFractionalWithZeroChainCharge
                          .thouless1983PeriodicParticleTransport ∧
                    physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                        physicalAdiabaticTransportInterpretationEstablishment
                          .adiabaticHallArgumentSettlesTunnelingCorrections
                            .laughlin1981HallFluxInsertion ∧
                      physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                          physicalAdiabaticTransportInterpretationEstablishment
                            .thermalActivationErrorClaimIsFullyProved
                              .laughlin1981HallFluxInsertion ∧
                        physicalAdiabaticTransportInterpretationPossibility.TentativeAt
                            physicalAdiabaticTransportInterpretationEstablishment
                              .competingPeriodResultAutomaticallyProvesIncommensurateExtension
                                .thouless1983PeriodicParticleTransport := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalAdiabaticTransportInterpretationPossibility,
    physicalAdiabaticTransportInterpretationEstablishment]

theorem
    adiabatic_transport_distinguishes_hall_flux_mobility_edges_filled_bands_finite_tori_and_solitons :
    PhysicalSourceQuantizedAdiabaticTransportAt
        .laughlin1981HallFluxInsertion physicalLaughlin1981IdealHallReadout ∧
      PhysicalSourceQuantizedAdiabaticTransportAt
          .laughlin1981HallFluxInsertion
            physicalLaughlin1981DirtyInteractingHallReadout ∧
        PhysicalSourceQuantizedAdiabaticTransportAt
            .laughlin1981HallFluxInsertion
              physicalLaughlin1981DirtyZeroHallReadout ∧
          PhysicalSourceQuantizedAdiabaticTransportAt
              .laughlin1981HallFluxInsertion
                physicalLaughlin1981ThermalizedEdgeReadout ∧
            PhysicalSourceQuantizedAdiabaticTransportAt
                .thouless1983PeriodicParticleTransport
                  physicalThouless1983InfiniteFilledBandReadout ∧
              PhysicalThoulessFiniteTorusAt
                  physicalThouless1983FiniteTorusReadout ∧
                PhysicalThoulessCompetingPeriodsAt
                    physicalThouless1983CompetingPeriodsReadout ∧
                  PhysicalThoulessGapClosedHalfTransportAt
                      physicalThouless1983GapClosedHalfCycleReadout ∧
                    PhysicalThoulessTypeASolitonAt
                        physicalThouless1983TypeAAlternatingSolitonReadout ∧
                      PhysicalThoulessTypeBSolitonAt
                          physicalThouless1983TypeBSuccessiveSolitonReadout ∧
                        physicalLaughlin1981DirtyZeroHallReadout.dirtyHallIndex =
                            0 ∧
                          physicalThouless1983FiniteTorusReadout.finiteTorusTransferredParticles =
                              1 / 2 ∧
                            physicalThouless1983TypeBSuccessiveSolitonReadout.typeBSolitonCharge =
                              3 / 2 := by
  exact
    ⟨⟨rfl, physical_laughlin_ideal_flux_insertion_is_nonvacuous⟩,
      ⟨rfl, physical_laughlin_dirty_interacting_flux_insertion_is_nonvacuous⟩,
      ⟨rfl, physical_laughlin_dirty_zero_integer_flux_insertion_is_nonvacuous⟩,
      ⟨rfl, physical_laughlin_thermalized_edge_transport_is_nonvacuous⟩,
      ⟨rfl, physical_thouless_infinite_filled_band_transport_is_nonvacuous⟩,
      physical_thouless_finite_torus_noninteger_transport_is_nonvacuous,
      physical_thouless_commensurate_phase_transport_is_nonvacuous,
      physical_thouless_gap_closed_half_cycle_is_nonvacuous,
      physical_thouless_type_a_fractional_soliton_is_nonvacuous,
      physical_thouless_type_b_chain_charge_soliton_is_nonvacuous,
      rfl, rfl, rfl⟩

end Countermodels

end AdiabaticCycleTransportContext

end PhysicsLogic.Framework
