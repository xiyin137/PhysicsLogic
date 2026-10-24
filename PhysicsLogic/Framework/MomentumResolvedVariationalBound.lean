import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Momentum-Resolved Variational Excitation Bounds

Feynman 1954 and Girvin-MacDonald-Platzman 1986 independently use the same
narrow inference. A selected ground state and nonzero momentum define a
sector. A density mode acting on the ground state supplies a nonzero,
orthogonal, momentum-carrying trial state. A paper-local calculation
identifies a nonzero norm weight and an energy numerator, obtains the trial
energy expectation as their quotient, and invokes the variational principle
to make that value an upper bound on the lowest excitation energy in the
selected sector.

The generic route does not presume helium, a fractional quantum Hall liquid,
phonons, rotons, magneto-rotons, a particular structure factor, an oscillator
strength, a Landau level, or a backflow integral. Independently inhabited
source readouts below retain the physically essential distinctions between
Feynman's helium density mode, Feynman-Cohen current-conserving backflow,
and Girvin-MacDonald-Platzman lowest-Landau-level projection. None promotes
the variational upper bound into an exact eigenvalue, proves single-mode
saturation, or establishes a spectral gap from its first moment alone.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSystem uState uMomentum uMode uNormWeight uEnergyNumerator
  uEnergy uRegime uTheory uWorld uDerivation

/--
Typed data retained by one momentum-sector variational constraint. The
constraint includes the selected trial data and quotient operands;
it is not just a generic invocation of the variational principle.
-/
structure MomentumSectorVariationalConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  description : Description
  system : System
  groundState : State
  momentum : Momentum
  densityMode : Mode
  trialState : State
  normWeight : NormWeight
  energyNumerator : EnergyNumerator
  trialEnergy : Energy
  lowestSectorEnergy : Energy
  regime : Regime

/-!
The source-sensitive constraint retains the ordinary momentum-sector
variational constraint together with one typed paper-local derivation and an
independent proposition saying whether that derivation obtains. It stores no
trial-state, quotient, or variational-comparison proof.
-/
structure MomentumResolvedVariationalDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  variationalConstraint :
    MomentumSectorVariationalConstraint
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The selected momentum-sector energy upper bound as a physical result. -/
structure MomentumSectorEnergyUpperBoundPhenomenon
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  system : System
  momentum : Momentum
  trialEnergy : Energy
  lowestSectorEnergy : Energy
  regime : Regime

/--
Proof-free data selected from one momentum-resolved variational route. Besides
the eleven selected indices, the model retains all seventeen
proposition-valued relation families used by the shared route. It does not
store proofs of trial-state construction, quotient calculation, or the
variational comparison.
-/
structure MomentumResolvedVariationalModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  description : Description
  system : System
  groundState : State
  momentum : Momentum
  densityMode : Mode
  trialState : State
  normWeight : NormWeight
  energyNumerator : EnergyNumerator
  trialEnergy : Energy
  lowestSectorEnergy : Energy
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  descriptionModelsSystemAt :
    Description → System → Regime → Prop
  groundStateSelectedAt :
    State → System → Regime → Prop
  nonzeroMomentumSelectedAt :
    Momentum → System → Regime → Prop
  densityModeSelectedAt :
    Mode → Momentum → System → Regime → Prop
  trialStateConstructedByDensityModeAt :
    State → Mode → State → Momentum → System → Regime → Prop
  trialStateNonzeroAt :
    State → System → Regime → Prop
  trialStateNormalizedAt :
    State → System → Regime → Prop
  trialStateOrthogonalToGroundStateAt :
    State → State → System → Regime → Prop
  trialStateCarriesMomentumAt :
    State → Momentum → System → Regime → Prop
  trialStateAdmissibleInMomentumSectorAt :
    State → Momentum → System → Regime → Prop
  trialNormWeightCalculatedAt :
    NormWeight → State → System → Regime → Prop
  trialNormWeightNonzeroAt :
    NormWeight → State → System → Regime → Prop
  energyNumeratorCalculatedAt :
    EnergyNumerator → State → State → System → Regime → Prop
  trialEnergyExpectationIsNumeratorOverNormAt :
    Energy → EnergyNumerator → NormWeight →
      State → State → System → Regime → Prop
  lowestExcitationEnergySelectedAt :
    Energy → Momentum → System → Regime → Prop
  trialEnergyUpperBoundsLowestExcitationAt :
    Energy → Energy → Momentum → System → Regime → Prop

namespace MomentumResolvedVariationalModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Momentum : Type uMomentum}
  {Mode : Type uMode}
  {NormWeight : Type uNormWeight}
  {EnergyNumerator : Type uEnergyNumerator}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  (model :
    MomentumResolvedVariationalModel
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime)

/--
The inhabited selected route stated directly on every retained physical
relation. Unlike implication-valued calculation contracts, this proposition
cannot hold merely because the physical setup is absent.
-/
def NonvacuousMomentumResolvedVariationalBoundAt : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.descriptionModelsSystemAt
        model.description model.system model.regime ∧
      model.groundStateSelectedAt
          model.groundState model.system model.regime ∧
        model.nonzeroMomentumSelectedAt
            model.momentum model.system model.regime ∧
          model.densityModeSelectedAt
              model.densityMode model.momentum model.system model.regime ∧
            model.trialStateConstructedByDensityModeAt
                model.trialState model.densityMode model.groundState
                  model.momentum model.system model.regime ∧
              model.trialStateNonzeroAt
                  model.trialState model.system model.regime ∧
                model.trialStateNormalizedAt
                    model.trialState model.system model.regime ∧
                  model.trialStateOrthogonalToGroundStateAt
                      model.trialState model.groundState model.system
                        model.regime ∧
                    model.trialStateCarriesMomentumAt
                        model.trialState model.momentum model.system
                          model.regime ∧
                      model.trialStateAdmissibleInMomentumSectorAt
                          model.trialState model.momentum model.system
                            model.regime ∧
                        model.trialNormWeightCalculatedAt
                            model.normWeight model.trialState model.system
                              model.regime ∧
                          model.trialNormWeightNonzeroAt
                              model.normWeight model.trialState model.system
                                model.regime ∧
                            model.energyNumeratorCalculatedAt
                                model.energyNumerator model.trialState
                                  model.groundState model.system model.regime ∧
                              model.trialEnergyExpectationIsNumeratorOverNormAt
                                  model.trialEnergy model.energyNumerator
                                    model.normWeight model.trialState
                                      model.groundState model.system
                                        model.regime ∧
                                model.lowestExcitationEnergySelectedAt
                                    model.lowestSectorEnergy model.momentum
                                      model.system model.regime ∧
                                  model.trialEnergyUpperBoundsLowestExcitationAt
                                    model.trialEnergy model.lowestSectorEnergy
                                      model.momentum model.system model.regime

def selectedMomentumSectorVariationalConstraint :
    MomentumSectorVariationalConstraint
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime where
  description := model.description
  system := model.system
  groundState := model.groundState
  momentum := model.momentum
  densityMode := model.densityMode
  trialState := model.trialState
  normWeight := model.normWeight
  energyNumerator := model.energyNumerator
  trialEnergy := model.trialEnergy
  lowestSectorEnergy := model.lowestSectorEnergy
  regime := model.regime

/-- The selected variational constraint equipped with one source route. -/
def selectedMomentumResolvedVariationalDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MomentumResolvedVariationalDerivationConstraint
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime Derivation where
  variationalConstraint :=
    model.selectedMomentumSectorVariationalConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedMomentumSectorEnergyUpperBoundPhenomenon :
    MomentumSectorEnergyUpperBoundPhenomenon
      System Momentum Energy Regime where
  system := model.system
  momentum := model.momentum
  trialEnergy := model.trialEnergy
  lowestSectorEnergy := model.lowestSectorEnergy
  regime := model.regime

end MomentumResolvedVariationalModel

/-- A theory using the selected momentum-resolved variational model. -/
structure MomentumResolvedVariationalTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    MomentumResolvedVariationalModel
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime

/-- A represented physical system kept distinct from model and theory. -/
structure MomentumResolvedVariationalWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  world : World
  model :
    MomentumResolvedVariationalModel
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime

/-- Exact claims retained by the repeated cross-paper inference. -/
inductive MomentumResolvedVariationalClaim where
  | selectedMomentumResolvedVariationalSemantics
  | selectedGroundStateAndMomentum
  | densityModeTrialCalculation
  | nonzeroOrthogonalMomentumTrial
  | admissibleMomentumSectorTrial
  | trialNormWeightCalculation
  | nonzeroTrialNormWeight
  | energyNumeratorCalculation
  | trialEnergyQuotientCalculation
  | selectedLowestSectorEnergy
  | variationalComparison
  | trialEnergyUpperBound
  | routeApplicable
  | establishedVariationalBound
deriving DecidableEq, Repr

/--
Paper-local meanings of the neutral model and retained claims. Theory use and
world representation remain explicit proposition-valued bridges.
-/
structure MomentumResolvedVariationalInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  theoryUsesMomentumResolvedVariationalModel :
    Theory →
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime →
      Prop
  momentumResolvedVariationalModelRepresentsWorld :
    MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime →
      World → Prop
  theoryClaim :
    Theory →
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime →
      MomentumResolvedVariationalClaim → Prop
  physicalClaim :
    World →
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime →
      MomentumResolvedVariationalClaim → Prop

/--
Neutral semantics for the repeated density-mode variational inference.
Construction, normalization, momentum-sector admissibility, norm weight,
energy numerator, quotient identification, and comparison with the sector
minimum are all supplied by a paper-local adapter.
-/
structure MomentumResolvedVariationalBoundContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Momentum : Type uMomentum)
    (Mode : Type uMode)
    (NormWeight : Type uNormWeight)
    (EnergyNumerator : Type uEnergyNumerator)
    (Energy : Type uEnergy)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedGroundState : State
  selectedMomentum : Momentum
  selectedDensityMode : Mode
  selectedTrialState : State
  selectedNormWeight : NormWeight
  selectedEnergyNumerator : EnergyNumerator
  selectedTrialEnergy : Energy
  selectedLowestSectorEnergy : Energy
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  descriptionModelsSystemAt :
    Description → System → Regime → Prop
  groundStateSelectedAt :
    State → System → Regime → Prop
  nonzeroMomentumSelectedAt :
    Momentum → System → Regime → Prop
  densityModeSelectedAt :
    Mode → Momentum → System → Regime → Prop
  trialStateConstructedByDensityModeAt :
    State → Mode → State → Momentum → System → Regime → Prop
  trialStateNonzeroAt :
    State → System → Regime → Prop
  trialStateNormalizedAt :
    State → System → Regime → Prop
  trialStateOrthogonalToGroundStateAt :
    State → State → System → Regime → Prop
  trialStateCarriesMomentumAt :
    State → Momentum → System → Regime → Prop
  trialStateAdmissibleInMomentumSectorAt :
    State → Momentum → System → Regime → Prop
  trialNormWeightCalculatedAt :
    NormWeight → State → System → Regime → Prop
  trialNormWeightNonzeroAt :
    NormWeight → State → System → Regime → Prop
  energyNumeratorCalculatedAt :
    EnergyNumerator → State → State → System → Regime → Prop
  trialEnergyExpectationIsNumeratorOverNormAt :
    Energy → EnergyNumerator → NormWeight →
      State → State → System → Regime → Prop
  lowestExcitationEnergySelectedAt :
    Energy → Momentum → System → Regime → Prop
  trialEnergyUpperBoundsLowestExcitationAt :
    Energy → Energy → Momentum → System → Regime → Prop
  trialEnergyEqualsLowestExcitationAt :
    Energy → Energy → Momentum → System → Regime → Prop
  singleModeSaturatesSelectedResponseAt :
    Mode → Momentum → System → Regime → Prop

namespace MomentumResolvedVariationalBoundContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Momentum : Type uMomentum}
  {Mode : Type uMode}
  {NormWeight : Type uNormWeight}
  {EnergyNumerator : Type uEnergyNumerator}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  (context :
    MomentumResolvedVariationalBoundContext
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime)

def modelAt
    (description : Description)
    (system : System)
    (groundState : State)
    (momentum : Momentum)
    (densityMode : Mode)
    (trialState : State)
    (normWeight : NormWeight)
    (energyNumerator : EnergyNumerator)
    (trialEnergy : Energy)
    (lowestSectorEnergy : Energy)
    (regime : Regime) :
    MomentumResolvedVariationalModel
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime :=
  {
    description := description
    system := system
    groundState := groundState
    momentum := momentum
    densityMode := densityMode
    trialState := trialState
    normWeight := normWeight
    energyNumerator := energyNumerator
    trialEnergy := trialEnergy
    lowestSectorEnergy := lowestSectorEnergy
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    descriptionModelsSystemAt := context.descriptionModelsSystemAt
    groundStateSelectedAt := context.groundStateSelectedAt
    nonzeroMomentumSelectedAt := context.nonzeroMomentumSelectedAt
    densityModeSelectedAt := context.densityModeSelectedAt
    trialStateConstructedByDensityModeAt :=
      context.trialStateConstructedByDensityModeAt
    trialStateNonzeroAt := context.trialStateNonzeroAt
    trialStateNormalizedAt := context.trialStateNormalizedAt
    trialStateOrthogonalToGroundStateAt :=
      context.trialStateOrthogonalToGroundStateAt
    trialStateCarriesMomentumAt := context.trialStateCarriesMomentumAt
    trialStateAdmissibleInMomentumSectorAt :=
      context.trialStateAdmissibleInMomentumSectorAt
    trialNormWeightCalculatedAt := context.trialNormWeightCalculatedAt
    trialNormWeightNonzeroAt := context.trialNormWeightNonzeroAt
    energyNumeratorCalculatedAt := context.energyNumeratorCalculatedAt
    trialEnergyExpectationIsNumeratorOverNormAt :=
      context.trialEnergyExpectationIsNumeratorOverNormAt
    lowestExcitationEnergySelectedAt :=
      context.lowestExcitationEnergySelectedAt
    trialEnergyUpperBoundsLowestExcitationAt :=
      context.trialEnergyUpperBoundsLowestExcitationAt
  }

/--
The unique variational model fixed by the context's eleven selected physical
values and seventeen route-defining relation families.
-/
def selectedModel :
    MomentumResolvedVariationalModel
      Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedGroundState context.selectedMomentum
      context.selectedDensityMode context.selectedTrialState
        context.selectedNormWeight context.selectedEnergyNumerator
          context.selectedTrialEnergy context.selectedLowestSectorEnergy
            context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own physical indices.
-/
def SelectedMomentumResolvedVariationalSemanticsAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  model = context.selectedModel

def GroundStateMomentumSetupAt
    (context :
      MomentumResolvedVariationalBoundContext
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
    model.descriptionValidAt model.description model.regime ∧
      model.descriptionModelsSystemAt
          model.description model.system model.regime ∧
        model.groundStateSelectedAt
            model.groundState model.system model.regime ∧
          model.nonzeroMomentumSelectedAt
              model.momentum model.system model.regime ∧
            model.densityModeSelectedAt
              model.densityMode model.momentum model.system model.regime

/--
The trial-state properties are a paper-local construction calculation, not a
consequence of merely naming a ground state and density mode.
-/
def DensityModeTrialCalculationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model →
    model.trialStateConstructedByDensityModeAt
        model.trialState model.densityMode model.groundState
          model.momentum model.system model.regime ∧
      model.trialStateNonzeroAt
          model.trialState model.system model.regime ∧
        model.trialStateNormalizedAt
            model.trialState model.system model.regime ∧
          model.trialStateOrthogonalToGroundStateAt
              model.trialState model.groundState model.system model.regime ∧
            model.trialStateCarriesMomentumAt
                model.trialState model.momentum model.system model.regime ∧
              model.trialStateAdmissibleInMomentumSectorAt
                model.trialState model.momentum model.system model.regime

/--
The paper-local norm calculation must identify the selected denominator and
establish that it supports the quotient. Merely constructing a nonzero trial
state does not supply either proposition.
-/
def TrialNormWeightCalculationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model →
    model.trialStateConstructedByDensityModeAt
        model.trialState model.densityMode model.groundState
          model.momentum model.system model.regime →
      model.trialNormWeightCalculatedAt
          model.normWeight model.trialState model.system model.regime ∧
        model.trialNormWeightNonzeroAt
          model.normWeight model.trialState model.system model.regime

/--
The numerator is a separate paper-local calculation. In Feynman it is the
kinetic numerator; in GMP it is the projected oscillator strength; in the
Feynman-Cohen refinement it contains the correlation-corrected integrals.
-/
def EnergyNumeratorCalculationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model →
    model.trialStateAdmissibleInMomentumSectorAt
        model.trialState model.momentum model.system model.regime →
      model.energyNumeratorCalculatedAt
        model.energyNumerator model.trialState model.groundState
          model.system model.regime

/--
The quotient bridge identifies the calculated ratio with the trial-state
energy expectation. This proposition does not follow merely from naming a
numerator and denominator.
-/
def TrialEnergyQuotientCalculationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model →
    model.trialStateAdmissibleInMomentumSectorAt
        model.trialState model.momentum model.system model.regime →
      model.trialNormWeightCalculatedAt
          model.normWeight model.trialState model.system model.regime →
        model.trialNormWeightNonzeroAt
            model.normWeight model.trialState model.system model.regime →
          model.energyNumeratorCalculatedAt
              model.energyNumerator model.trialState model.groundState
                model.system model.regime →
            model.trialEnergyExpectationIsNumeratorOverNormAt
              model.trialEnergy model.energyNumerator model.normWeight
                model.trialState model.groundState model.system model.regime

/--
The variational comparison consumes admissibility and the calculated energy.
It yields an upper bound, not equality with an exact eigenvalue.
-/
def VariationalComparisonAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model →
    model.trialStateAdmissibleInMomentumSectorAt
        model.trialState model.momentum model.system model.regime →
      model.trialEnergyExpectationIsNumeratorOverNormAt
          model.trialEnergy model.energyNumerator model.normWeight
            model.trialState model.groundState model.system model.regime →
        model.lowestExcitationEnergySelectedAt
            model.lowestSectorEnergy model.momentum model.system model.regime →
          model.trialEnergyUpperBoundsLowestExcitationAt
            model.trialEnergy model.lowestSectorEnergy model.momentum
              model.system model.regime

def TechnicalRouteApplicableAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.GroundStateMomentumSetupAt model ∧
    context.DensityModeTrialCalculationAt model ∧
      context.TrialNormWeightCalculationAt model ∧
        context.EnergyNumeratorCalculationAt model ∧
          context.TrialEnergyQuotientCalculationAt model ∧
            model.lowestExcitationEnergySelectedAt
                model.lowestSectorEnergy model.momentum model.system
                  model.regime ∧
              context.VariationalComparisonAt model

def MomentumResolvedVariationalRouteApplicableAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

/--
The output-led shared conclusion retains exact selected semantics and every
direct physical output of the inhabited variational route. Calculation
contracts can be reconstructed from these outputs, but are not stored in the
established result.
-/
def EstablishedMomentumResolvedVariationalBoundAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
    model.NonvacuousMomentumResolvedVariationalBoundAt

/-!
The structural projection is deliberately route-bounded. A candidate
satisfies the selected variational constraint only when the exact selected
ground-state, trial-state, quotient, and comparison route is applicable. A
declared upper-bound relation alone is not an explanation.
-/
def toStructuralExplanationContext
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) :
    StructuralExplanationContext
      (MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
      (MomentumSectorVariationalConstraint
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
      (MomentumSectorEnergyUpperBoundPhenomenon
        System Momentum Energy Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedMomentumSectorVariationalConstraint ∧
        regime = model.regime ∧
          context.MomentumResolvedVariationalRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedMomentumSectorEnergyUpperBoundPhenomenon ∧
        regime = model.regime ∧
          candidate.lowestExcitationEnergySelectedAt
              phenomenon.lowestSectorEnergy phenomenon.momentum
                phenomenon.system regime ∧
            candidate.trialEnergyUpperBoundsLowestExcitationAt
              phenomenon.trialEnergy phenomenon.lowestSectorEnergy
                phenomenon.momentum phenomenon.system regime

/--
The complete selected variational route structurally explains the selected
sector-energy upper bound, without asserting exactness or accuracy.
-/
def DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedMomentumSectorEnergyUpperBoundPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary
variational constraint, complete route, and upper-bound phenomenon agree with
the neutral projection. Satisfaction additionally requires one independently
realized paper-local derivation. Thus an unprojected helium density mode, a
lowest-Landau-level projected density mode, and a dependent backflow
refinement are not identified merely because all realize the same abstract
sectorwise variational upper bound.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
      (MomentumResolvedVariationalDerivationConstraint
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime Derivation)
      (MomentumSectorEnergyUpperBoundPhenomenon
        System Momentum Energy Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedMomentumResolvedVariationalDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.MomentumResolvedVariationalRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedMomentumSectorEnergyUpperBoundPhenomenon ∧
        regime = model.regime ∧
          candidate.lowestExcitationEnergySelectedAt
              phenomenon.lowestSectorEnergy phenomenon.momentum
                phenomenon.system regime ∧
            candidate.trialEnergyUpperBoundsLowestExcitationAt
              phenomenon.trialEnergy phenomenon.lowestSectorEnergy
                phenomenon.momentum phenomenon.system regime

/-- A source-sensitive explanation of the selected sectorwise upper bound. -/
def DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedMomentumSectorEnergyUpperBoundPhenomenon model.regime

theorem
    established_momentum_resolved_variational_bound_iff_selected_and_nonvacuous
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime} :
    context.EstablishedMomentumResolvedVariationalBoundAt model ↔
      context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
        model.NonvacuousMomentumResolvedVariationalBoundAt := by
  rfl

def claimHoldsAt
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) :
    MomentumResolvedVariationalClaim → Prop
  | .selectedMomentumResolvedVariationalSemantics =>
      context.SelectedMomentumResolvedVariationalSemanticsAt model
  | .selectedGroundStateAndMomentum =>
      context.GroundStateMomentumSetupAt model
  | .densityModeTrialCalculation =>
      context.DensityModeTrialCalculationAt model
  | .nonzeroOrthogonalMomentumTrial =>
      model.trialStateNonzeroAt
          model.trialState model.system model.regime ∧
        model.trialStateNormalizedAt
            model.trialState model.system model.regime ∧
          model.trialStateOrthogonalToGroundStateAt
              model.trialState model.groundState model.system model.regime ∧
            model.trialStateCarriesMomentumAt
              model.trialState model.momentum model.system model.regime
  | .admissibleMomentumSectorTrial =>
      model.trialStateAdmissibleInMomentumSectorAt
        model.trialState model.momentum model.system model.regime
  | .trialNormWeightCalculation =>
      context.TrialNormWeightCalculationAt model
  | .nonzeroTrialNormWeight =>
      model.trialNormWeightNonzeroAt
        model.normWeight model.trialState model.system model.regime
  | .energyNumeratorCalculation =>
      context.EnergyNumeratorCalculationAt model
  | .trialEnergyQuotientCalculation =>
      context.TrialEnergyQuotientCalculationAt model
  | .selectedLowestSectorEnergy =>
      model.lowestExcitationEnergySelectedAt
        model.lowestSectorEnergy model.momentum model.system model.regime
  | .variationalComparison =>
      context.VariationalComparisonAt model
  | .trialEnergyUpperBound =>
      model.trialEnergyUpperBoundsLowestExcitationAt
        model.trialEnergy model.lowestSectorEnergy model.momentum
          model.system model.regime
  | .routeApplicable =>
      context.MomentumResolvedVariationalRouteApplicableAt model
  | .establishedVariationalBound =>
      context.EstablishedMomentumResolvedVariationalBoundAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) :
    MomentumResolvedVariationalTheory
      Theory Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) :
    MomentumResolvedVariationalWorld
      World Description System State Momentum Mode NormWeight EnergyNumerator
        Energy Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime) :
    TheoryModelContext
      (MomentumResolvedVariationalWorld
        World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
      (MomentumResolvedVariationalTheory
        Theory Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
      (MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime)
      MomentumResolvedVariationalClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
        context.GroundStateMomentumSetupAt model ∧
          interpretation.theoryUsesMomentumResolvedVariationalModel
            theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
        context.GroundStateMomentumSetupAt model ∧
          interpretation.momentumResolvedVariationalModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedMomentumResolvedVariationalSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesMomentumResolvedVariationalModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.momentumResolvedVariationalModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
    (theory : Theory)
    (world : World)
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedMomentumResolvedVariationalBoundAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
    (theory : Theory)
    (world : World)
    (model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime) : Prop :=
  context.EstablishedMomentumResolvedVariationalBoundAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_variational_route_applicable
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (selected :
      context.SelectedMomentumResolvedVariationalSemanticsAt model)
    (setup : context.GroundStateMomentumSetupAt model)
    (construction : context.DensityModeTrialCalculationAt model)
    (normCalculation : context.TrialNormWeightCalculationAt model)
    (numeratorCalculation : context.EnergyNumeratorCalculationAt model)
    (quotientCalculation : context.TrialEnergyQuotientCalculationAt model)
    (lowestSelection :
      model.lowestExcitationEnergySelectedAt
        model.lowestSectorEnergy model.momentum model.system model.regime)
    (comparison : context.VariationalComparisonAt model) :
    context.MomentumResolvedVariationalRouteApplicableAt model :=
  ⟨selected, setup, construction, normCalculation, numeratorCalculation,
    quotientCalculation, lowestSelection, comparison⟩

theorem applicable_route_establishes_momentum_resolved_variational_bound
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (applicable :
      context.MomentumResolvedVariationalRouteApplicableAt model) :
    context.EstablishedMomentumResolvedVariationalBoundAt model := by
  rcases applicable with
    ⟨selected, setup, construction, normCalculation, numeratorCalculation,
      quotientCalculation, lowestSelected, comparison⟩
  rcases setup with
    ⟨_setupSelected, valid, models, groundSelected, momentumSelected,
      modeSelected⟩
  have setup : context.GroundStateMomentumSetupAt model :=
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected⟩
  rcases construction setup with
    ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
      admissible⟩
  rcases normCalculation setup constructed with
    ⟨normCalculated, normNonzero⟩
  have numeratorCalculated := numeratorCalculation setup admissible
  have quotientCalculated :=
    quotientCalculation setup admissible normCalculated normNonzero
      numeratorCalculated
  have upperBound :=
    comparison setup admissible quotientCalculated lowestSelected
  exact
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected,
      constructed, nonzero, normalized, orthogonal, carriesMomentum,
      admissible, normCalculated, normNonzero, numeratorCalculated,
      quotientCalculated, lowestSelected, upperBound⟩

/--
The complete density-mode variational route is a satisfied structural
constraint necessitating the selected momentum-sector upper bound.
-/
theorem applicable_route_realizes_structural_momentum_sector_energy_upper_bound
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (applicable :
      context.MomentumResolvedVariationalRouteApplicableAt model) :
    context.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedMomentumSectorVariationalConstraint
        model.selectedMomentumSectorEnergyUpperBoundPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    have established :=
      context
        |>.applicable_route_establishes_momentum_resolved_variational_bound
          candidateRoute
    rcases established with
      ⟨_selected, _valid, _models, _groundSelected, _momentumSelected,
        _modeSelected, _constructed, _nonzero, _normalized, _orthogonal,
        _carriesMomentum, _admissible, _normCalculated, _normNonzero,
        _numeratorCalculated, _quotientCalculated, lowestSelected,
        upperBound⟩
    exact ⟨rfl, rfl, rfl, lowestSelected, upperBound⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established shared endpoint or the ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_momentum_sector_energy_upper_bound_explanation
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.MomentumResolvedVariationalRouteApplicableAt model) :
    context.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedMomentumResolvedVariationalDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedMomentumSectorEnergyUpperBoundPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    have established :=
      context
        |>.applicable_route_establishes_momentum_resolved_variational_bound
          candidateRoute
    rcases established with
      ⟨_selected, _valid, _models, _groundSelected, _momentumSelected,
        _modeSelected, _constructed, _nonzero, _normalized, _orthogonal,
        _carriesMomentum, _admissible, _normCalculated, _normNonzero,
        _numeratorCalculated, _quotientCalculated, lowestSelected,
        upperBound⟩
    exact ⟨rfl, rfl, rfl, lowestSelected, upperBound⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_momentum_sector_energy_upper_bound_explanation_exposes_derivation
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
momentum-sector variational explanation. The selected variational route and
upper-bound phenomenon remain fixed; only the independently realized source
derivation is discarded.
-/
theorem
    source_structural_momentum_sector_energy_upper_bound_explanation_entails_ordinary_explanation
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
        satisfied.2.2.2.2

theorem established_bound_exhibits_nonvacuous_momentum_resolved_route
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    model.NonvacuousMomentumResolvedVariationalBoundAt :=
  established.2

theorem established_bound_exposes_selected_semantics
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    context.SelectedMomentumResolvedVariationalSemanticsAt model :=
  established.1

theorem established_bound_exposes_complete_route
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    context.MomentumResolvedVariationalRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected,
      constructed, nonzero, normalized, orthogonal, carriesMomentum,
      admissible, normCalculated, normNonzero, numeratorCalculated,
      quotientCalculated, lowestSelected, upperBound⟩
  have setup : context.GroundStateMomentumSetupAt model :=
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected⟩
  have construction : context.DensityModeTrialCalculationAt model :=
    fun _setup =>
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  have normCalculation : context.TrialNormWeightCalculationAt model :=
    fun _setup _constructed => ⟨normCalculated, normNonzero⟩
  have numeratorCalculation : context.EnergyNumeratorCalculationAt model :=
    fun _setup _admissible => numeratorCalculated
  have quotientCalculation :
      context.TrialEnergyQuotientCalculationAt model :=
    fun _setup _admissible _normCalculated _normNonzero
        _numeratorCalculated => quotientCalculated
  have comparison : context.VariationalComparisonAt model :=
    fun _setup _admissible _quotientCalculated _lowestSelected => upperBound
  exact
    ⟨selected, setup, construction, normCalculation, numeratorCalculation,
      quotientCalculation, lowestSelected, comparison⟩

/-- The output-led endpoint reconstructs the same structural explanation. -/
theorem established_bound_realizes_structural_momentum_sector_energy_upper_bound
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    context.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
      model :=
  context
    |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
      (context.established_bound_exposes_complete_route established)

theorem established_bound_exposes_ground_state_momentum_setup
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    context.GroundStateMomentumSetupAt model := by
  rcases established with
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected,
      _⟩
  exact
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected⟩

theorem established_bound_exposes_trial_state_properties
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    model.trialStateNonzeroAt
        model.trialState model.system model.regime ∧
      model.trialStateNormalizedAt
          model.trialState model.system model.regime ∧
        model.trialStateOrthogonalToGroundStateAt
            model.trialState model.groundState model.system model.regime ∧
          model.trialStateCarriesMomentumAt
              model.trialState model.momentum model.system model.regime ∧
            model.trialStateAdmissibleInMomentumSectorAt
              model.trialState model.momentum model.system model.regime := by
  rcases established with
    ⟨_, _, _, _, _, _, _, nonzero, normalized, orthogonal,
      carriesMomentum, admissible, _⟩
  exact ⟨nonzero, normalized, orthogonal, carriesMomentum, admissible⟩

theorem established_bound_exposes_norm_quotient_and_comparison
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    model.trialNormWeightCalculatedAt
        model.normWeight model.trialState model.system model.regime ∧
      model.trialNormWeightNonzeroAt
          model.normWeight model.trialState model.system model.regime ∧
        model.energyNumeratorCalculatedAt
            model.energyNumerator model.trialState model.groundState
              model.system model.regime ∧
          model.trialEnergyExpectationIsNumeratorOverNormAt
              model.trialEnergy model.energyNumerator model.normWeight
                model.trialState model.groundState model.system model.regime ∧
            model.lowestExcitationEnergySelectedAt
                model.lowestSectorEnergy model.momentum model.system
                  model.regime ∧
              model.trialEnergyUpperBoundsLowestExcitationAt
                model.trialEnergy model.lowestSectorEnergy model.momentum
                  model.system model.regime := by
  rcases established with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, normCalculated, normNonzero,
      numeratorCalculated, quotientCalculated, lowestSelected, upperBound⟩
  exact
    ⟨normCalculated, normNonzero, numeratorCalculated, quotientCalculated,
      lowestSelected, upperBound⟩

theorem established_bound_realizes_every_shared_claim
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have establishedResult := established
  rcases established with
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected,
      constructed, nonzero, normalized, orthogonal, carriesMomentum,
      admissible, normCalculated, normNonzero, numeratorCalculated,
      quotientCalculated, lowestSelected, upperBound⟩
  have setup : context.GroundStateMomentumSetupAt model :=
    ⟨selected, valid, models, groundSelected, momentumSelected, modeSelected⟩
  have construction : context.DensityModeTrialCalculationAt model :=
    fun _setup =>
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  have normCalculation : context.TrialNormWeightCalculationAt model :=
    fun _setup _constructed => ⟨normCalculated, normNonzero⟩
  have numeratorCalculation : context.EnergyNumeratorCalculationAt model :=
    fun _setup _admissible => numeratorCalculated
  have quotientCalculation :
      context.TrialEnergyQuotientCalculationAt model :=
    fun _setup _admissible _normCalculated _normNonzero
        _numeratorCalculated => quotientCalculated
  have comparison : context.VariationalComparisonAt model :=
    fun _setup _admissible _quotientCalculated _lowestSelected => upperBound
  have route : context.MomentumResolvedVariationalRouteApplicableAt model :=
    ⟨selected, setup, construction, normCalculation, numeratorCalculation,
      quotientCalculation, lowestSelected, comparison⟩
  intro claim
  cases claim with
  | selectedMomentumResolvedVariationalSemantics => exact selected
  | selectedGroundStateAndMomentum => exact setup
  | densityModeTrialCalculation => exact construction
  | nonzeroOrthogonalMomentumTrial =>
      exact ⟨nonzero, normalized, orthogonal, carriesMomentum⟩
  | admissibleMomentumSectorTrial => exact admissible
  | trialNormWeightCalculation => exact normCalculation
  | nonzeroTrialNormWeight => exact normNonzero
  | energyNumeratorCalculation => exact numeratorCalculation
  | trialEnergyQuotientCalculation => exact quotientCalculation
  | selectedLowestSectorEnergy => exact lowestSelected
  | variationalComparison => exact comparison
  | trialEnergyUpperBound => exact upperBound
  | routeApplicable => exact route
  | establishedVariationalBound => exact establishedResult

/--
Ground an exactly selected variational model through an inhabited physical
setup and explicit paper-local theory and world bridges. Trial-state
construction, norm, numerator, quotient, sector-minimum, and variational
comparison remain independent of grounding.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
    {theory : Theory}
    {world : World}
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (selected :
      context.SelectedMomentumResolvedVariationalSemanticsAt model)
    (setup : context.GroundStateMomentumSetupAt model)
    (theoryUse :
      interpretation.theoryUsesMomentumResolvedVariationalModel theory model)
    (worldRepresentation :
      interpretation.momentumResolvedVariationalModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem established_bound_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime)
    {theory : Theory}
    {world : World}
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (established :
      context.EstablishedMomentumResolvedVariationalBoundAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedMomentumResolvedVariationalBoundAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_bound_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime}
    {theory : Theory}
    {world : World}
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (grounded :
      context.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        interpretation theory world model) :
    context.MomentumResolvedVariationalRouteApplicableAt model :=
  context.established_bound_exposes_complete_route grounded.1

theorem grounded_bound_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime}
    {theory : Theory}
    {world : World}
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (grounded :
      context.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_bound_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MomentumResolvedVariationalInterpretation
        Theory World Description System State Momentum Mode NormWeight
          EnergyNumerator Energy Regime}
    {theory : Theory}
    {world : World}
    {model :
      MomentumResolvedVariationalModel
        Description System State Momentum Mode NormWeight EnergyNumerator
          Energy Regime}
    (grounded :
      context.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_bound_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelConclusion
          grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelConclusion
          grounded.2.2⟩

namespace Countermodels

def setupWithoutTrial :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  groundStateSelectedAt := fun _ _ _ => True
  nonzeroMomentumSelectedAt := fun _ _ _ => True
  densityModeSelectedAt := fun _ _ _ _ => True
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => False
  trialStateNonzeroAt := fun _ _ _ => False
  trialStateNormalizedAt := fun _ _ _ => False
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => False
  trialStateCarriesMomentumAt := fun _ _ _ _ => False
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => False
  trialNormWeightCalculatedAt := fun _ _ _ _ => False
  trialNormWeightNonzeroAt := fun _ _ _ _ => False
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => False
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => False
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => False
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

def unitModel
    (context :
      MomentumResolvedVariationalBoundContext
        Unit Unit Unit Unit Unit Unit Unit Unit Unit) :
    MomentumResolvedVariationalModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  context.selectedModel

theorem a_selected_ground_state_and_mode_do_not_supply_a_trial_state :
    setupWithoutTrial.GroundStateMomentumSetupAt
        (unitModel setupWithoutTrial) ∧
      ¬setupWithoutTrial.DensityModeTrialCalculationAt
        (unitModel setupWithoutTrial) := by
  constructor
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact
      (calculation ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩).1

def trialWithoutNorm :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  groundStateSelectedAt := fun _ _ _ => True
  nonzeroMomentumSelectedAt := fun _ _ _ => True
  densityModeSelectedAt := fun _ _ _ _ => True
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => True
  trialStateNonzeroAt := fun _ _ _ => True
  trialStateNormalizedAt := fun _ _ _ => True
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => True
  trialStateCarriesMomentumAt := fun _ _ _ _ => True
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => True
  trialNormWeightCalculatedAt := fun _ _ _ _ => False
  trialNormWeightNonzeroAt := fun _ _ _ _ => False
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => False
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => False
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => True
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

theorem an_admissible_trial_state_does_not_supply_a_norm_calculation :
    trialWithoutNorm.DensityModeTrialCalculationAt
        (unitModel trialWithoutNorm) ∧
      ¬trialWithoutNorm.TrialNormWeightCalculationAt
        (unitModel trialWithoutNorm) := by
  constructor
  · intro _
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact
      (calculation
        ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ trivial).1

def normWithoutNumerator :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  groundStateSelectedAt := fun _ _ _ => True
  nonzeroMomentumSelectedAt := fun _ _ _ => True
  densityModeSelectedAt := fun _ _ _ _ => True
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => True
  trialStateNonzeroAt := fun _ _ _ => True
  trialStateNormalizedAt := fun _ _ _ => True
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => True
  trialStateCarriesMomentumAt := fun _ _ _ _ => True
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => True
  trialNormWeightCalculatedAt := fun _ _ _ _ => True
  trialNormWeightNonzeroAt := fun _ _ _ _ => True
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => False
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => False
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => True
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

theorem a_norm_calculation_does_not_supply_an_energy_numerator :
    normWithoutNumerator.TrialNormWeightCalculationAt
        (unitModel normWithoutNumerator) ∧
      ¬normWithoutNumerator.EnergyNumeratorCalculationAt
        (unitModel normWithoutNumerator) := by
  constructor
  · intro _ _
    exact ⟨trivial, trivial⟩
  · intro calculation
    exact
      calculation
        ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ trivial

def ingredientsWithoutQuotient :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  groundStateSelectedAt := fun _ _ _ => True
  nonzeroMomentumSelectedAt := fun _ _ _ => True
  densityModeSelectedAt := fun _ _ _ _ => True
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => True
  trialStateNonzeroAt := fun _ _ _ => True
  trialStateNormalizedAt := fun _ _ _ => True
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => True
  trialStateCarriesMomentumAt := fun _ _ _ _ => True
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => True
  trialNormWeightCalculatedAt := fun _ _ _ _ => True
  trialNormWeightNonzeroAt := fun _ _ _ _ => True
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => True
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => False
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => True
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

theorem calculated_norm_and_numerator_do_not_identify_the_energy_quotient :
    ingredientsWithoutQuotient.TrialNormWeightCalculationAt
        (unitModel ingredientsWithoutQuotient) ∧
      ingredientsWithoutQuotient.EnergyNumeratorCalculationAt
          (unitModel ingredientsWithoutQuotient) ∧
        ¬ingredientsWithoutQuotient.TrialEnergyQuotientCalculationAt
          (unitModel ingredientsWithoutQuotient) := by
  constructor
  · intro _ _
    exact ⟨trivial, trivial⟩
  constructor
  · intro _ _
    trivial
  · intro calculation
    exact
      calculation
        ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ trivial trivial
          trivial trivial

/--
The final inequality can be declared while the quotient calculation remains
absent. Such a label makes the selected phenomenon obtain in the projected
vocabulary, but it does not satisfy the route-bounded structural constraint.
-/
def declaredUpperBoundWithoutQuotient :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { ingredientsWithoutQuotient with
      trialEnergyUpperBoundsLowestExcitationAt :=
        fun _ _ _ _ _ => True }

def declaredUpperBoundWithoutQuotientModel :
    MomentumResolvedVariationalModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  declaredUpperBoundWithoutQuotient.selectedModel

theorem
    declared_upper_bound_without_quotient_does_not_structurally_explain_the_sector_bound :
    ((declaredUpperBoundWithoutQuotient.toStructuralExplanationContext
        declaredUpperBoundWithoutQuotientModel)
      |>.phenomenonObtains declaredUpperBoundWithoutQuotientModel
        (declaredUpperBoundWithoutQuotientModel
          |>.selectedMomentumSectorEnergyUpperBoundPhenomenon)
        declaredUpperBoundWithoutQuotientModel.regime) ∧
      ¬(declaredUpperBoundWithoutQuotient
          |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
            declaredUpperBoundWithoutQuotientModel) := by
  constructor
  · exact ⟨rfl, rfl, rfl, trivial, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    have quotientCalculation := route.2.2.2.2.2.1
    exact
      quotientCalculation route.2.1 trivial trivial trivial trivial

def upperBoundWithoutExactness :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  groundStateSelectedAt := fun _ _ _ => True
  nonzeroMomentumSelectedAt := fun _ _ _ => True
  densityModeSelectedAt := fun _ _ _ _ => True
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => True
  trialStateNonzeroAt := fun _ _ _ => True
  trialStateNormalizedAt := fun _ _ _ => True
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => True
  trialStateCarriesMomentumAt := fun _ _ _ _ => True
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => True
  trialNormWeightCalculatedAt := fun _ _ _ _ => True
  trialNormWeightNonzeroAt := fun _ _ _ _ => True
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => True
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => True
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => True
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => True
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

theorem a_variational_upper_bound_does_not_establish_an_exact_spectrum :
    upperBoundWithoutExactness.EstablishedMomentumResolvedVariationalBoundAt
        (unitModel upperBoundWithoutExactness) ∧
      ¬upperBoundWithoutExactness.trialEnergyEqualsLowestExcitationAt
          () () () () () ∧
        ¬upperBoundWithoutExactness.singleModeSaturatesSelectedResponseAt
          () () () () := by
  have setup :
      upperBoundWithoutExactness.GroundStateMomentumSetupAt
          (unitModel upperBoundWithoutExactness) :=
    ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  have applicable :
      upperBoundWithoutExactness
        |>.MomentumResolvedVariationalRouteApplicableAt
          (unitModel upperBoundWithoutExactness) :=
    ⟨rfl, setup,
      (fun _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩),
      (fun _ _ => ⟨trivial, trivial⟩),
      (fun _ _ => trivial),
      (fun _ _ _ _ _ => trivial),
      trivial,
      (fun _ _ _ _ => trivial)⟩
  exact
    ⟨upperBoundWithoutExactness
        |>.applicable_route_establishes_momentum_resolved_variational_bound
          applicable,
      id, id⟩

theorem completed_variational_route_realizes_structural_sector_bound_explanation :
    upperBoundWithoutExactness
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        (unitModel upperBoundWithoutExactness) :=
  upperBoundWithoutExactness
    |>.established_bound_realizes_structural_momentum_sector_energy_upper_bound
      a_variational_upper_bound_does_not_establish_an_exact_spectrum.1

/-!
The complete shared route, established upper bound, and ordinary structural
explanation do not identify whether the source was Feynman's unprojected
helium state, GMP's projected density state, or Feynman-Cohen's dependent
backflow refinement.
-/
theorem
    completed_variational_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    upperBoundWithoutExactness.MomentumResolvedVariationalRouteApplicableAt
        (unitModel upperBoundWithoutExactness) ∧
      upperBoundWithoutExactness.EstablishedMomentumResolvedVariationalBoundAt
          (unitModel upperBoundWithoutExactness) ∧
        (upperBoundWithoutExactness
          |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
            (unitModel upperBoundWithoutExactness)) ∧
          ¬(upperBoundWithoutExactness
            |>.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
              (unitModel upperBoundWithoutExactness) ()
                (fun _ : Unit => False)) := by
  have established :=
    a_variational_upper_bound_does_not_establish_an_exact_spectrum.1
  have applicable :=
    upperBoundWithoutExactness
      |>.established_bound_exposes_complete_route established
  have ordinary :=
    upperBoundWithoutExactness
      |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
        applicable
  refine ⟨applicable, established, ordinary, ?_⟩
  intro sourced
  exact
    upperBoundWithoutExactness
      |>.source_structural_momentum_sector_energy_upper_bound_explanation_exposes_derivation
        sourced

def falseInterpretation :
    MomentumResolvedVariationalInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMomentumResolvedVariationalModel := fun _ _ => False
  momentumResolvedVariationalModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding
    (_established :
      upperBoundWithoutExactness
        |>.EstablishedMomentumResolvedVariationalBoundAt
          (unitModel upperBoundWithoutExactness)) :
    ¬upperBoundWithoutExactness.TheoryModelGroundingAt
      falseInterpretation () () (unitModel upperBoundWithoutExactness) := by
  intro grounding
  exact grounding.1.1.2.2.2

def noTechnicalRoute :
    MomentumResolvedVariationalBoundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedGroundState := ()
  selectedMomentum := ()
  selectedDensityMode := ()
  selectedTrialState := ()
  selectedNormWeight := ()
  selectedEnergyNumerator := ()
  selectedTrialEnergy := ()
  selectedLowestSectorEnergy := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  descriptionModelsSystemAt := fun _ _ _ => False
  groundStateSelectedAt := fun _ _ _ => False
  nonzeroMomentumSelectedAt := fun _ _ _ => False
  densityModeSelectedAt := fun _ _ _ _ => False
  trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => False
  trialStateNonzeroAt := fun _ _ _ => False
  trialStateNormalizedAt := fun _ _ _ => False
  trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => False
  trialStateCarriesMomentumAt := fun _ _ _ _ => False
  trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => False
  trialNormWeightCalculatedAt := fun _ _ _ _ => False
  trialNormWeightNonzeroAt := fun _ _ _ _ => False
  energyNumeratorCalculatedAt := fun _ _ _ _ _ => False
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun _ _ _ _ _ _ _ => False
  lowestExcitationEnergySelectedAt := fun _ _ _ _ => False
  trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

def allClaimsDeclaredTrue :
    MomentumResolvedVariationalInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMomentumResolvedVariationalModel := fun _ _ => True
  momentumResolvedVariationalModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutVariationalRoute :
    setupWithoutTrial.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () (unitModel setupWithoutTrial) := by
  apply
    setupWithoutTrial.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue
  · rfl
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_variational_route :
    setupWithoutTrial.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (unitModel setupWithoutTrial) ∧
      ¬setupWithoutTrial.MomentumResolvedVariationalRouteApplicableAt
        (unitModel setupWithoutTrial) := by
  refine ⟨selectedModelGroundingWithoutVariationalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem setup_bounded_grounding_does_not_supply_variational_outputs :
    setupWithoutTrial.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (unitModel setupWithoutTrial) ∧
      ¬(unitModel setupWithoutTrial).NonvacuousMomentumResolvedVariationalBoundAt ∧
        ¬setupWithoutTrial.EstablishedMomentumResolvedVariationalBoundAt
          (unitModel setupWithoutTrial) := by
  refine ⟨selectedModelGroundingWithoutVariationalRoute, ?_, ?_⟩
  · intro nonvacuous
    exact nonvacuous.2.2.2.2.2.1
  · intro established
    exact established.2.2.2.2.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      (setupWithoutTrial.toTheoryModelContext allClaimsDeclaredTrue)
          |>.theoryEntails
            (MomentumResolvedVariationalBoundContext.theoryAt
              () (unitModel setupWithoutTrial))
            claim ()) ∧
      (∀ claim,
        (setupWithoutTrial.toTheoryModelContext allClaimsDeclaredTrue)
          |>.trueIn
            (MomentumResolvedVariationalBoundContext.worldAt
              () (unitModel setupWithoutTrial))
            claim ()) ∧
        ¬setupWithoutTrial.MomentumResolvedVariationalRouteApplicableAt
          (unitModel setupWithoutTrial) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · intro route
    exact (route.2.2.1 route.2.1).1

theorem vacuous_calculation_contracts_without_setup_do_not_establish_bound :
    ¬noTechnicalRoute.GroundStateMomentumSetupAt
        (unitModel noTechnicalRoute) ∧
      noTechnicalRoute.DensityModeTrialCalculationAt
          (unitModel noTechnicalRoute) ∧
        noTechnicalRoute.TrialNormWeightCalculationAt
            (unitModel noTechnicalRoute) ∧
          noTechnicalRoute.EnergyNumeratorCalculationAt
              (unitModel noTechnicalRoute) ∧
            noTechnicalRoute.TrialEnergyQuotientCalculationAt
                (unitModel noTechnicalRoute) ∧
              noTechnicalRoute.VariationalComparisonAt
                  (unitModel noTechnicalRoute) ∧
                ¬MomentumResolvedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt
                    (unitModel noTechnicalRoute) ∧
                  ¬noTechnicalRoute.EstablishedMomentumResolvedVariationalBoundAt
                    (unitModel noTechnicalRoute) := by
  simp [GroundStateMomentumSetupAt, DensityModeTrialCalculationAt,
    TrialNormWeightCalculationAt, EnergyNumeratorCalculationAt,
    TrialEnergyQuotientCalculationAt, VariationalComparisonAt,
    EstablishedMomentumResolvedVariationalBoundAt,
    MomentumResolvedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt,
    SelectedMomentumResolvedVariationalSemanticsAt, noTechnicalRoute,
    unitModel, selectedModel, modelAt]

def selectedVariationalContext :
    MomentumResolvedVariationalBoundContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedGroundState := false
  selectedMomentum := false
  selectedDensityMode := false
  selectedTrialState := true
  selectedNormWeight := true
  selectedEnergyNumerator := true
  selectedTrialEnergy := true
  selectedLowestSectorEnergy := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  descriptionModelsSystemAt := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  groundStateSelectedAt := fun state system regime =>
    state = false ∧ system = false ∧ regime = false
  nonzeroMomentumSelectedAt := fun momentum system regime =>
    momentum = false ∧ system = false ∧ regime = false
  densityModeSelectedAt := fun mode momentum system regime =>
    mode = false ∧ momentum = false ∧ system = false ∧ regime = false
  trialStateConstructedByDensityModeAt :=
    fun trial mode ground momentum system regime =>
      trial = true ∧ mode = false ∧ ground = false ∧ momentum = false ∧
        system = false ∧ regime = false
  trialStateNonzeroAt := fun trial system regime =>
    trial = true ∧ system = false ∧ regime = false
  trialStateNormalizedAt := fun trial system regime =>
    trial = true ∧ system = false ∧ regime = false
  trialStateOrthogonalToGroundStateAt := fun trial ground system regime =>
    trial = true ∧ ground = false ∧ system = false ∧ regime = false
  trialStateCarriesMomentumAt := fun trial momentum system regime =>
    trial = true ∧ momentum = false ∧ system = false ∧ regime = false
  trialStateAdmissibleInMomentumSectorAt :=
    fun trial momentum system regime =>
      trial = true ∧ momentum = false ∧ system = false ∧ regime = false
  trialNormWeightCalculatedAt := fun weight trial system regime =>
    weight = true ∧ trial = true ∧ system = false ∧ regime = false
  trialNormWeightNonzeroAt := fun weight trial system regime =>
    weight = true ∧ trial = true ∧ system = false ∧ regime = false
  energyNumeratorCalculatedAt := fun numerator trial ground system regime =>
    numerator = true ∧ trial = true ∧ ground = false ∧ system = false ∧
      regime = false
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun energy numerator weight trial ground system regime =>
      energy = true ∧ numerator = true ∧ weight = true ∧ trial = true ∧
        ground = false ∧ system = false ∧ regime = false
  lowestExcitationEnergySelectedAt := fun energy momentum system regime =>
    energy = false ∧ momentum = false ∧ system = false ∧ regime = false
  trialEnergyUpperBoundsLowestExcitationAt :=
    fun trialEnergy lowestEnergy momentum system regime =>
      trialEnergy = true ∧ lowestEnergy = false ∧ momentum = false ∧
        system = false ∧ regime = false
  trialEnergyEqualsLowestExcitationAt := fun _ _ _ _ _ => False
  singleModeSaturatesSelectedResponseAt := fun _ _ _ _ => False

def selectedVariationalModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedVariationalContext.selectedModel

def changedDescriptionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with description := true }

def changedSystemModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with system := true }

def changedGroundStateModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with groundState := true }

def changedMomentumModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with momentum := true }

def changedDensityModeModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with densityMode := true }

def changedTrialStateModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with trialState := false }

def changedNormWeightModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with normWeight := false }

def changedEnergyNumeratorModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with energyNumerator := false }

def changedTrialEnergyModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with trialEnergy := false }

def changedLowestSectorEnergyModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with lowestSectorEnergy := true }

def changedRegimeModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with regime := true }

def changedDescriptionValidityModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedVariationalModel with descriptionValidAt := fun _ _ => False }

def changedSystemDescriptionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    descriptionModelsSystemAt := fun _ _ _ => False
  }

def changedGroundStateSelectionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    groundStateSelectedAt := fun _ _ _ => False
  }

def changedMomentumSelectionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    nonzeroMomentumSelectedAt := fun _ _ _ => False
  }

def changedDensityModeSelectionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    densityModeSelectedAt := fun _ _ _ _ => False
  }

def changedTrialConstructionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateConstructedByDensityModeAt := fun _ _ _ _ _ _ => False
  }

def changedTrialNonzeroModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateNonzeroAt := fun _ _ _ => False
  }

def changedTrialNormalizationModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateNormalizedAt := fun _ _ _ => False
  }

def changedTrialOrthogonalityModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateOrthogonalToGroundStateAt := fun _ _ _ _ => False
  }

def changedTrialMomentumModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateCarriesMomentumAt := fun _ _ _ _ => False
  }

def changedTrialAdmissibilityModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialStateAdmissibleInMomentumSectorAt := fun _ _ _ _ => False
  }

def changedNormCalculationModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialNormWeightCalculatedAt := fun _ _ _ _ => False
  }

def changedNormNonzeroModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialNormWeightNonzeroAt := fun _ _ _ _ => False
  }

def changedNumeratorCalculationModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    energyNumeratorCalculatedAt := fun _ _ _ _ _ => False
  }

def changedQuotientCalculationModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialEnergyExpectationIsNumeratorOverNormAt :=
      fun _ _ _ _ _ _ _ => False
  }

def changedLowestEnergySelectionModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    lowestExcitationEnergySelectedAt := fun _ _ _ _ => False
  }

def changedUpperBoundModel :
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedVariationalModel with
    trialEnergyUpperBoundsLowestExcitationAt := fun _ _ _ _ _ => False
  }

inductive SelectedVariationalDataComponent where
  | description
  | system
  | groundState
  | momentum
  | densityMode
  | trialState
  | normWeight
  | energyNumerator
  | trialEnergy
  | lowestSectorEnergy
  | regime
deriving DecidableEq, Repr

def mutateSelectedVariationalData : SelectedVariationalDataComponent →
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .groundState => changedGroundStateModel
  | .momentum => changedMomentumModel
  | .densityMode => changedDensityModeModel
  | .trialState => changedTrialStateModel
  | .normWeight => changedNormWeightModel
  | .energyNumerator => changedEnergyNumeratorModel
  | .trialEnergy => changedTrialEnergyModel
  | .lowestSectorEnergy => changedLowestSectorEnergyModel
  | .regime => changedRegimeModel

inductive VariationalRelationFamily where
  | descriptionValidity
  | systemDescription
  | groundStateSelection
  | momentumSelection
  | densityModeSelection
  | trialConstruction
  | trialNonzero
  | trialNormalization
  | trialOrthogonality
  | trialMomentum
  | trialAdmissibility
  | normCalculation
  | normNonzero
  | numeratorCalculation
  | quotientCalculation
  | lowestEnergySelection
  | upperBound
deriving DecidableEq, Repr

def mutateVariationalRelation : VariationalRelationFamily →
    MomentumResolvedVariationalModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .descriptionValidity => changedDescriptionValidityModel
  | .systemDescription => changedSystemDescriptionModel
  | .groundStateSelection => changedGroundStateSelectionModel
  | .momentumSelection => changedMomentumSelectionModel
  | .densityModeSelection => changedDensityModeSelectionModel
  | .trialConstruction => changedTrialConstructionModel
  | .trialNonzero => changedTrialNonzeroModel
  | .trialNormalization => changedTrialNormalizationModel
  | .trialOrthogonality => changedTrialOrthogonalityModel
  | .trialMomentum => changedTrialMomentumModel
  | .trialAdmissibility => changedTrialAdmissibilityModel
  | .normCalculation => changedNormCalculationModel
  | .normNonzero => changedNormNonzeroModel
  | .numeratorCalculation => changedNumeratorCalculationModel
  | .quotientCalculation => changedQuotientCalculationModel
  | .lowestEnergySelection => changedLowestEnergySelectionModel
  | .upperBound => changedUpperBoundModel

theorem all_eleven_selected_variational_indices_are_observable :
    selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        selectedVariationalModel ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedSystemModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedGroundStateModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedMomentumModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedDensityModeModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedTrialStateModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedNormWeightModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedEnergyNumeratorModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedTrialEnergyModel) ∧
      (¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedLowestSectorEnergyModel) ∧
      ¬selectedVariationalContext.SelectedMomentumResolvedVariationalSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.groundState) equal
    simp [changedGroundStateModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.momentum) equal
    simp [changedMomentumModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.densityMode) equal
    simp [changedDensityModeModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.trialState) equal
    simp [changedTrialStateModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.normWeight) equal
    simp [changedNormWeightModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.energyNumerator) equal
    simp [changedEnergyNumeratorModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.trialEnergy) equal
    simp [changedTrialEnergyModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.lowestSectorEnergy) equal
    simp [changedLowestSectorEnergyModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at changed

theorem all_seventeen_variational_relation_families_are_observable :
    (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedSystemDescriptionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedGroundStateSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedMomentumSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDensityModeSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialConstructionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialNonzeroModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialNormalizationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialOrthogonalityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialMomentumModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialAdmissibilityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNormCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNormNonzeroModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNumeratorCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedQuotientCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedLowestEnergySelectionModel)) ∧
      ¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedUpperBoundModel) := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.descriptionModelsSystemAt false false false)
        selected
    simp [changedSystemDescriptionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.groundStateSelectedAt false false false)
        selected
    simp [changedGroundStateSelectionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.nonzeroMomentumSelectedAt false false false)
        selected
    simp [changedMomentumSelectionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.densityModeSelectedAt false false false false)
        selected
    simp [changedDensityModeSelectionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.trialStateConstructedByDensityModeAt
            true false false false false false)
        selected
    simp [changedTrialConstructionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trialStateNonzeroAt true false false)
        selected
    simp [changedTrialNonzeroModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trialStateNormalizedAt true false false)
        selected
    simp [changedTrialNormalizationModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.trialStateOrthogonalToGroundStateAt
            true false false false)
        selected
    simp [changedTrialOrthogonalityModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trialStateCarriesMomentumAt
          true false false false)
        selected
    simp [changedTrialMomentumModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.trialStateAdmissibleInMomentumSectorAt
            true false false false)
        selected
    simp [changedTrialAdmissibilityModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trialNormWeightCalculatedAt
          true true false false)
        selected
    simp [changedNormCalculationModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trialNormWeightNonzeroAt
          true true false false)
        selected
    simp [changedNormNonzeroModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.energyNumeratorCalculatedAt
          true true false false false)
        selected
    simp [changedNumeratorCalculationModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.trialEnergyExpectationIsNumeratorOverNormAt
            true true true true false false false)
        selected
    simp [changedQuotientCalculationModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.lowestExcitationEnergySelectedAt false false false false)
        selected
    simp [changedLowestEnergySelectionModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.trialEnergyUpperBoundsLowestExcitationAt
            true false false false false)
        selected
    simp [changedUpperBoundModel, selectedVariationalModel,
      selectedVariationalContext, selectedModel, modelAt] at atFalse

theorem all_twenty_eight_variational_model_components_are_observable :
    ((selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          selectedVariationalModel) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDescriptionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedSystemModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedGroundStateModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedMomentumModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDensityModeModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialStateModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNormWeightModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedEnergyNumeratorModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialEnergyModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedLowestSectorEnergyModel)) ∧
      ¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedRegimeModel)) ∧
    ((¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedSystemDescriptionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedGroundStateSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedMomentumSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedDensityModeSelectionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialConstructionModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialNonzeroModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialNormalizationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialOrthogonalityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialMomentumModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedTrialAdmissibilityModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNormCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNormNonzeroModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedNumeratorCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedQuotientCalculationModel)) ∧
      (¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedLowestEnergySelectionModel)) ∧
      ¬(selectedVariationalContext
        |>.SelectedMomentumResolvedVariationalSemanticsAt
          changedUpperBoundModel)) :=
  ⟨all_eleven_selected_variational_indices_are_observable,
    all_seventeen_variational_relation_families_are_observable⟩

theorem selected_variational_model_realizes_nonvacuous_momentum_bound :
    selectedVariationalContext.EstablishedMomentumResolvedVariationalBoundAt
        selectedVariationalModel ∧
      selectedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt ∧
        selectedVariationalModel.groundState ≠
            selectedVariationalModel.trialState ∧
          selectedVariationalModel.trialEnergy ≠
            selectedVariationalModel.lowestSectorEnergy := by
  have established :
      selectedVariationalContext.EstablishedMomentumResolvedVariationalBoundAt
        selectedVariationalModel := by
    simp [EstablishedMomentumResolvedVariationalBoundAt,
      MomentumResolvedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt,
      SelectedMomentumResolvedVariationalSemanticsAt,
      selectedVariationalModel, selectedVariationalContext, selectedModel,
      modelAt]
  exact
    ⟨established,
      selectedVariationalContext
        |>.established_bound_exhibits_nonvacuous_momentum_resolved_route
          established,
      by simp [selectedVariationalModel, selectedVariationalContext,
        selectedModel, modelAt],
      by simp [selectedVariationalModel, selectedVariationalContext,
        selectedModel, modelAt]⟩

theorem all_eleven_selected_variational_data_change_route_used_semantics
    (component : SelectedVariationalDataComponent) :
    selectedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt ∧
      ¬(mutateSelectedVariationalData component
        |>.NonvacuousMomentumResolvedVariationalBoundAt) := by
  refine
    ⟨selected_variational_model_realizes_nonvacuous_momentum_bound.2.1, ?_⟩
  cases component <;>
    simp [MomentumResolvedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt,
      mutateSelectedVariationalData, changedDescriptionModel,
      changedSystemModel, changedGroundStateModel, changedMomentumModel,
      changedDensityModeModel, changedTrialStateModel, changedNormWeightModel,
      changedEnergyNumeratorModel, changedTrialEnergyModel,
      changedLowestSectorEnergyModel, changedRegimeModel,
      selectedVariationalModel, selectedVariationalContext, selectedModel,
      modelAt]

theorem all_seventeen_variational_relations_change_route_used_semantics
    (relation : VariationalRelationFamily) :
    selectedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt ∧
      ¬(mutateVariationalRelation relation
        |>.NonvacuousMomentumResolvedVariationalBoundAt) := by
  refine
    ⟨selected_variational_model_realizes_nonvacuous_momentum_bound.2.1, ?_⟩
  cases relation <;>
    simp [MomentumResolvedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt,
      mutateVariationalRelation, changedDescriptionValidityModel,
      changedSystemDescriptionModel, changedGroundStateSelectionModel,
      changedMomentumSelectionModel, changedDensityModeSelectionModel,
      changedTrialConstructionModel, changedTrialNonzeroModel,
      changedTrialNormalizationModel, changedTrialOrthogonalityModel,
      changedTrialMomentumModel, changedTrialAdmissibilityModel,
      changedNormCalculationModel, changedNormNonzeroModel,
      changedNumeratorCalculationModel, changedQuotientCalculationModel,
      changedLowestEnergySelectionModel, changedUpperBoundModel,
      selectedVariationalModel, selectedVariationalContext, selectedModel,
      modelAt]

inductive PhysicalMomentumVariationalSource where
  | feynman1954HeliumDensityMode
  | feynmanCohen1956CurrentConservingBackflow
  | girvinMacDonaldPlatzman1986ProjectedHallMode
deriving DecidableEq, Repr

inductive PhysicalMomentumVariationalSystem where
  | bulkHeliumFour
  | fractionalHallLowestLandauLevel
deriving DecidableEq, Repr

inductive PhysicalMomentumVariationalTrial where
  | unprojectedHeliumDensityMode
  | symmetrizedHeliumBackflowMode
  | lowestLandauProjectedDensityMode
  | unprojectedCyclotronContaminatedMode
deriving DecidableEq, Repr

inductive PhysicalMomentumVariationalSourceBridge where
  | heliumDensityModeTrial
  | heliumFeynmanBijlStructureFactorQuotient
  | heliumVariationalUpperBoundIsNotExact
  | heliumStructureFactorPeakProducesRotonMinimum
  | heliumSimpleRotonGapIsTooHigh
  | heliumLocalizedCurrentRequiresReturnFlow
  | heliumTransitionAndCriticalVelocityAreOutsideScope
  | backflowSymmetrizedCurrentConservingTrial
  | backflowCorrectedNumeratorAndNormQuotient
  | backflowStrengthAgreesApproximatelyWithContinuity
  | backflowImprovesButDoesNotEqualThermodynamicGap
  | backflowLeavesLongWavelengthPhononUnchanged
  | backflowLinearizedLargeMomentumControlFails
  | backflowUsesApproximateThreeAndFourBodyCorrelations
  | backflowVortexRingPictureIsInterpretive
  | hallUnprojectedDensityTargetsCyclotronSector
  | hallProjectedTrialStaysInLowestLandauLevel
  | hallProjectedDensityOperatorsDoNotCommute
  | hallOscillatorStrengthIsProjectedDoubleCommutator
  | hallProjectedStructureSubtractsCyclotronContribution
  | hallProjectedStrengthAndStructureStartQuartically
  | hallQuarticStructureIsNecessaryButNotSufficientForGap
  | hallNinetyEightPercentOverlapDoesNotProveSaturation
  | hallFiniteThicknessIncludedButDisorderMechanismOpen
  | hallLargeMomentumFirstMomentDoesNotFixExactLowestMode
deriving DecidableEq, Repr

inductive PhysicalMomentumVariationalInterpretiveClaim where
  | selectedVariationalUpperBoundIsEstablished
  | simpleHeliumTrialEnergyIsExact
  | returnFlowProvesClassicalVortexOntology
  | improvedBackflowGapEqualsThermodynamicGap
  | truncatedBackflowRemainsControlledAtArbitraryMomentum
  | unprojectedDensityTrialAlreadyIsIntraLandauLevel
  | projectedDensityAlgebraIsCommutative
  | quarticProjectedStructureFactorProvesExactGap
  | ninetyEightPercentNumericalOverlapProvesSaturation
  | finiteThicknessCalculationDeterminesDisorderMechanism
deriving DecidableEq, Repr

structure PhysicalMomentumVariationalReadout where
  source : PhysicalMomentumVariationalSource
  system : PhysicalMomentumVariationalSystem
  trial : PhysicalMomentumVariationalTrial
  selectedMomentum : Real
  reducedPlanckConstant : Real
  particleMass : Real
  ordinaryStructureFactor : Real
  nearbyStructureFactor : Real
  trialNorm : Real
  trialNumerator : Real
  trialEnergy : Real
  lowestSectorEnergy : Real
  simpleDensityEnergy : Real
  rotonMomentum : Real
  reportedSimpleGap : Real
  thermodynamicGap : Real
  reportedImprovedGap : Real
  reportedGapUncertainty : Real
  currentDivergenceBefore : Real
  currentDivergenceAfter : Real
  backflowApplied : Bool
  backflowStrength : Real
  classicalBackflowStrength : Real
  backflowQuotientNumerator : Real
  backflowQuotientDenominator : Real
  smallMomentumSimpleEnergy : Real
  smallMomentumImprovedEnergy : Real
  largeMomentumLinearizationControlled : Bool
  threeBodyCorrelationsApproximated : Bool
  fourBodyCorrelationsApproximated : Bool
  projectionRequired : Bool
  projectionPerformed : Bool
  projectedDensityCommutatorCoefficient : Real
  unprojectedStructureFactor : Real
  cyclotronStructureContribution : Real
  projectedStructureFactor : Real
  cyclotronLeadingStrength : Real
  projectedQuadraticStrength : Real
  projectedQuarticStrength : Real
  projectedQuadraticStructure : Real
  projectedQuarticStructure : Real
  projectedOscillatorStrength : Real
  oscillatorStrengthFraction : Real
  singleModeSaturationEstablished : Bool
  exactSectorEnergyEstablished : Bool
  exactGapEstablished : Bool
  finiteThicknessIncluded : Bool
  disorderMechanismEstablished : Bool
  transitionCriticalityCovered : Bool
  criticalVelocityCovered : Bool
  vortexOntologyEstablished : Bool

noncomputable def physicalFeynman1954VariationalReadout :
    PhysicalMomentumVariationalReadout where
  source := .feynman1954HeliumDensityMode
  system := .bulkHeliumFour
  trial := .unprojectedHeliumDensityMode
  selectedMomentum := 2
  reducedPlanckConstant := 1
  particleMass := 1
  ordinaryStructureFactor := 2
  nearbyStructureFactor := 1
  trialNorm := 2
  trialNumerator := 2
  trialEnergy := 1
  lowestSectorEnergy := 1 / 2
  simpleDensityEnergy := 1
  rotonMomentum := 2
  reportedSimpleGap := 191 / 10
  thermodynamicGap := 96 / 10
  reportedImprovedGap := 0
  reportedGapUncertainty := 0
  currentDivergenceBefore := 1
  currentDivergenceAfter := 1
  backflowApplied := false
  backflowStrength := 0
  classicalBackflowStrength := 0
  backflowQuotientNumerator := 0
  backflowQuotientDenominator := 0
  smallMomentumSimpleEnergy := 1
  smallMomentumImprovedEnergy := 0
  largeMomentumLinearizationControlled := false
  threeBodyCorrelationsApproximated := false
  fourBodyCorrelationsApproximated := false
  projectionRequired := false
  projectionPerformed := false
  projectedDensityCommutatorCoefficient := 0
  unprojectedStructureFactor := 0
  cyclotronStructureContribution := 0
  projectedStructureFactor := 0
  cyclotronLeadingStrength := 0
  projectedQuadraticStrength := 0
  projectedQuarticStrength := 0
  projectedQuadraticStructure := 0
  projectedQuarticStructure := 0
  projectedOscillatorStrength := 0
  oscillatorStrengthFraction := 0
  singleModeSaturationEstablished := false
  exactSectorEnergyEstablished := false
  exactGapEstablished := false
  finiteThicknessIncluded := false
  disorderMechanismEstablished := false
  transitionCriticalityCovered := false
  criticalVelocityCovered := false
  vortexOntologyEstablished := false

noncomputable def physicalFeynmanCohen1956BackflowReadout :
    PhysicalMomentumVariationalReadout where
  source := .feynmanCohen1956CurrentConservingBackflow
  system := .bulkHeliumFour
  trial := .symmetrizedHeliumBackflowMode
  selectedMomentum := 2
  reducedPlanckConstant := 1
  particleMass := 1
  ordinaryStructureFactor := 2
  nearbyStructureFactor := 1
  trialNorm := 2
  trialNumerator := 6 / 5
  trialEnergy := 3 / 5
  lowestSectorEnergy := 1 / 2
  simpleDensityEnergy := 1
  rotonMomentum := 185 / 100
  reportedSimpleGap := 191 / 10
  thermodynamicGap := 96 / 10
  reportedImprovedGap := 115 / 10
  reportedGapUncertainty := 6 / 10
  currentDivergenceBefore := 1
  currentDivergenceAfter := 0
  backflowApplied := true
  backflowStrength := -7 / 2
  classicalBackflowStrength := -18 / 5
  backflowQuotientNumerator := 3
  backflowQuotientDenominator := 5
  smallMomentumSimpleEnergy := 1
  smallMomentumImprovedEnergy := 1
  largeMomentumLinearizationControlled := false
  threeBodyCorrelationsApproximated := true
  fourBodyCorrelationsApproximated := true
  projectionRequired := false
  projectionPerformed := false
  projectedDensityCommutatorCoefficient := 0
  unprojectedStructureFactor := 0
  cyclotronStructureContribution := 0
  projectedStructureFactor := 0
  cyclotronLeadingStrength := 0
  projectedQuadraticStrength := 0
  projectedQuarticStrength := 0
  projectedQuadraticStructure := 0
  projectedQuarticStructure := 0
  projectedOscillatorStrength := 0
  oscillatorStrengthFraction := 0
  singleModeSaturationEstablished := false
  exactSectorEnergyEstablished := false
  exactGapEstablished := false
  finiteThicknessIncluded := false
  disorderMechanismEstablished := false
  transitionCriticalityCovered := false
  criticalVelocityCovered := false
  vortexOntologyEstablished := false

noncomputable def physicalGMP1986ProjectedHallReadout :
    PhysicalMomentumVariationalReadout where
  source := .girvinMacDonaldPlatzman1986ProjectedHallMode
  system := .fractionalHallLowestLandauLevel
  trial := .lowestLandauProjectedDensityMode
  selectedMomentum := 1
  reducedPlanckConstant := 1
  particleMass := 1
  ordinaryStructureFactor := 3 / 4
  nearbyStructureFactor := 0
  trialNorm := 1 / 4
  trialNumerator := 1 / 2
  trialEnergy := 2
  lowestSectorEnergy := 1
  simpleDensityEnergy := 0
  rotonMomentum := 1
  reportedSimpleGap := 0
  thermodynamicGap := 0
  reportedImprovedGap := 0
  reportedGapUncertainty := 0
  currentDivergenceBefore := 0
  currentDivergenceAfter := 0
  backflowApplied := false
  backflowStrength := 0
  classicalBackflowStrength := 0
  backflowQuotientNumerator := 0
  backflowQuotientDenominator := 0
  smallMomentumSimpleEnergy := 0
  smallMomentumImprovedEnergy := 0
  largeMomentumLinearizationControlled := false
  threeBodyCorrelationsApproximated := false
  fourBodyCorrelationsApproximated := false
  projectionRequired := true
  projectionPerformed := true
  projectedDensityCommutatorCoefficient := 1
  unprojectedStructureFactor := 3 / 4
  cyclotronStructureContribution := 1 / 2
  projectedStructureFactor := 1 / 4
  cyclotronLeadingStrength := 1
  projectedQuadraticStrength := 0
  projectedQuarticStrength := 2
  projectedQuadraticStructure := 0
  projectedQuarticStructure := 1
  projectedOscillatorStrength := 1 / 2
  oscillatorStrengthFraction := 98 / 100
  singleModeSaturationEstablished := false
  exactSectorEnergyEstablished := false
  exactGapEstablished := false
  finiteThicknessIncluded := true
  disorderMechanismEstablished := false
  transitionCriticalityCovered := false
  criticalVelocityCovered := false
  vortexOntologyEstablished := false

def PhysicalMomentumVariationalRouteAt
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  0 < readout.selectedMomentum ∧
    0 < readout.trialNorm ∧
      0 < readout.trialNumerator ∧
        readout.trialEnergy = readout.trialNumerator / readout.trialNorm ∧
          0 < readout.lowestSectorEnergy ∧
            readout.lowestSectorEnergy < readout.trialEnergy ∧
              selectedVariationalModel.NonvacuousMomentumResolvedVariationalBoundAt

def PhysicalFeynman1954DensityModeAt
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  readout.source = .feynman1954HeliumDensityMode ∧
    readout.system = .bulkHeliumFour ∧
      readout.trial = .unprojectedHeliumDensityMode ∧
        PhysicalMomentumVariationalRouteAt readout ∧
          0 < readout.reducedPlanckConstant ∧
            0 < readout.particleMass ∧
              0 < readout.ordinaryStructureFactor ∧
                readout.simpleDensityEnergy =
                    readout.reducedPlanckConstant ^ 2 *
                      readout.selectedMomentum ^ 2 /
                        (2 * readout.particleMass *
                          readout.ordinaryStructureFactor) ∧
                  readout.trialEnergy = readout.simpleDensityEnergy ∧
                    readout.nearbyStructureFactor <
                      readout.ordinaryStructureFactor ∧
                      readout.reportedSimpleGap = 191 / 10 ∧
                        readout.thermodynamicGap = 96 / 10 ∧
                          readout.thermodynamicGap <
                            readout.reportedSimpleGap ∧
                            readout.currentDivergenceBefore ≠ 0 ∧
                              readout.backflowApplied = false ∧
                                readout.projectionRequired = false ∧
                                  readout.exactSectorEnergyEstablished = false ∧
                                    readout.transitionCriticalityCovered = false ∧
                                      readout.criticalVelocityCovered = false

def PhysicalFeynmanCohen1956BackflowAt
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  readout.source = .feynmanCohen1956CurrentConservingBackflow ∧
    readout.system = .bulkHeliumFour ∧
      readout.trial = .symmetrizedHeliumBackflowMode ∧
        PhysicalMomentumVariationalRouteAt readout ∧
          0 < readout.ordinaryStructureFactor ∧
            readout.simpleDensityEnergy =
                readout.reducedPlanckConstant ^ 2 *
                  readout.selectedMomentum ^ 2 /
                    (2 * readout.particleMass *
                      readout.ordinaryStructureFactor) ∧
              readout.trialEnergy < readout.simpleDensityEnergy ∧
                readout.backflowApplied = true ∧
                  readout.currentDivergenceBefore ≠ 0 ∧
                    readout.currentDivergenceAfter = 0 ∧
                      readout.backflowStrength < 0 ∧
                        |readout.backflowStrength -
                            readout.classicalBackflowStrength| < 1 / 5 ∧
                          0 < readout.backflowQuotientNumerator ∧
                            0 < readout.backflowQuotientDenominator ∧
                              readout.trialEnergy /
                                  readout.simpleDensityEnergy =
                                readout.backflowQuotientNumerator /
                                  readout.backflowQuotientDenominator ∧
                                readout.rotonMomentum = 185 / 100 ∧
                                  readout.reportedSimpleGap = 191 / 10 ∧
                                    readout.thermodynamicGap = 96 / 10 ∧
                                      readout.reportedImprovedGap = 115 / 10 ∧
                                        readout.thermodynamicGap <
                                            readout.reportedImprovedGap ∧
                                          readout.reportedImprovedGap <
                                              readout.reportedSimpleGap ∧
                                            readout.reportedGapUncertainty =
                                                6 / 10 ∧
                                              readout.smallMomentumImprovedEnergy =
                                                  readout.smallMomentumSimpleEnergy ∧
                                                readout.largeMomentumLinearizationControlled =
                                                    false ∧
                                                  readout.threeBodyCorrelationsApproximated =
                                                      true ∧
                                                    readout.fourBodyCorrelationsApproximated =
                                                        true ∧
                                                      readout.vortexOntologyEstablished =
                                                          false ∧
                                                        readout.exactSectorEnergyEstablished =
                                                          false

def PhysicalGMP1986ProjectedHallModeAt
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  readout.source = .girvinMacDonaldPlatzman1986ProjectedHallMode ∧
    readout.system = .fractionalHallLowestLandauLevel ∧
      readout.trial = .lowestLandauProjectedDensityMode ∧
        PhysicalMomentumVariationalRouteAt readout ∧
          readout.projectionRequired = true ∧
            readout.projectionPerformed = true ∧
              readout.projectedDensityCommutatorCoefficient ≠ 0 ∧
                0 < readout.cyclotronLeadingStrength ∧
                  readout.projectedStructureFactor =
                      readout.unprojectedStructureFactor -
                        readout.cyclotronStructureContribution ∧
                    0 < readout.projectedStructureFactor ∧
                      readout.trialNorm = readout.projectedStructureFactor ∧
                        readout.trialNumerator =
                          readout.projectedOscillatorStrength ∧
                          readout.trialEnergy =
                              readout.projectedOscillatorStrength /
                                readout.projectedStructureFactor ∧
                            readout.projectedQuadraticStrength = 0 ∧
                              0 < readout.projectedQuarticStrength ∧
                                readout.projectedQuadraticStructure = 0 ∧
                                  0 < readout.projectedQuarticStructure ∧
                                    98 / 100 ≤ readout.oscillatorStrengthFraction ∧
                                      readout.oscillatorStrengthFraction < 1 ∧
                                        readout.singleModeSaturationEstablished = false ∧
                                          readout.exactGapEstablished = false ∧
                                            readout.exactSectorEnergyEstablished =
                                                false ∧
                                              readout.finiteThicknessIncluded = true ∧
                                                readout.disorderMechanismEstablished =
                                                  false

def PhysicalMomentumVariationalSourceScopeAt
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  match readout.source with
  | .feynman1954HeliumDensityMode =>
      readout.transitionCriticalityCovered = false ∧
        readout.criticalVelocityCovered = false ∧
          readout.exactSectorEnergyEstablished = false
  | .feynmanCohen1956CurrentConservingBackflow =>
      readout.largeMomentumLinearizationControlled = false ∧
        readout.vortexOntologyEstablished = false ∧
          readout.thermodynamicGap < readout.reportedImprovedGap
  | .girvinMacDonaldPlatzman1986ProjectedHallMode =>
      readout.singleModeSaturationEstablished = false ∧
        readout.exactGapEstablished = false ∧
          readout.finiteThicknessIncluded = true ∧
            readout.disorderMechanismEstablished = false

def PhysicalSourceMomentumVariationalAt
    (source : PhysicalMomentumVariationalSource)
    (readout : PhysicalMomentumVariationalReadout) : Prop :=
  readout.source = source ∧
    PhysicalMomentumVariationalRouteAt readout ∧
      PhysicalMomentumVariationalSourceScopeAt readout ∧
        ((source = .feynman1954HeliumDensityMode ∧
            PhysicalFeynman1954DensityModeAt readout) ∨
          (source = .feynmanCohen1956CurrentConservingBackflow ∧
            PhysicalFeynmanCohen1956BackflowAt readout) ∨
          (source = .girvinMacDonaldPlatzman1986ProjectedHallMode ∧
            PhysicalGMP1986ProjectedHallModeAt readout))

def physicalMomentumVariationalSourceBridges :
    PhysicalMomentumVariationalSource →
      List PhysicalMomentumVariationalSourceBridge
  | .feynman1954HeliumDensityMode =>
      [.heliumDensityModeTrial,
        .heliumFeynmanBijlStructureFactorQuotient,
        .heliumVariationalUpperBoundIsNotExact,
        .heliumStructureFactorPeakProducesRotonMinimum,
        .heliumSimpleRotonGapIsTooHigh,
        .heliumLocalizedCurrentRequiresReturnFlow,
        .heliumTransitionAndCriticalVelocityAreOutsideScope]
  | .feynmanCohen1956CurrentConservingBackflow =>
      [.backflowSymmetrizedCurrentConservingTrial,
        .backflowCorrectedNumeratorAndNormQuotient,
        .backflowStrengthAgreesApproximatelyWithContinuity,
        .backflowImprovesButDoesNotEqualThermodynamicGap,
        .backflowLeavesLongWavelengthPhononUnchanged,
        .backflowLinearizedLargeMomentumControlFails,
        .backflowUsesApproximateThreeAndFourBodyCorrelations,
        .backflowVortexRingPictureIsInterpretive]
  | .girvinMacDonaldPlatzman1986ProjectedHallMode =>
      [.hallUnprojectedDensityTargetsCyclotronSector,
        .hallProjectedTrialStaysInLowestLandauLevel,
        .hallProjectedDensityOperatorsDoNotCommute,
        .hallOscillatorStrengthIsProjectedDoubleCommutator,
        .hallProjectedStructureSubtractsCyclotronContribution,
        .hallProjectedStrengthAndStructureStartQuartically,
        .hallQuarticStructureIsNecessaryButNotSufficientForGap,
        .hallNinetyEightPercentOverlapDoesNotProveSaturation,
        .hallFiniteThicknessIncludedButDisorderMechanismOpen,
        .hallLargeMomentumFirstMomentDoesNotFixExactLowestMode]

def physicalMomentumVariationalSourceBridgeAt
    (source : PhysicalMomentumVariationalSource)
    (bridge : PhysicalMomentumVariationalSourceBridge) : Prop :=
  bridge ∈ physicalMomentumVariationalSourceBridges source

def physicalMomentumVariationalInterpretationPossibility :
    PossibilityStatusContext
      PhysicalMomentumVariationalInterpretiveClaim
        PhysicalMomentumVariationalSource where
  consideredPossibleAt
    | .simpleHeliumTrialEnergyIsExact,
        .feynman1954HeliumDensityMode => True
    | .returnFlowProvesClassicalVortexOntology,
        .feynmanCohen1956CurrentConservingBackflow => True
    | .improvedBackflowGapEqualsThermodynamicGap,
        .feynmanCohen1956CurrentConservingBackflow => True
    | .truncatedBackflowRemainsControlledAtArbitraryMomentum,
        .feynmanCohen1956CurrentConservingBackflow => True
    | .unprojectedDensityTrialAlreadyIsIntraLandauLevel,
        .girvinMacDonaldPlatzman1986ProjectedHallMode => True
    | .projectedDensityAlgebraIsCommutative,
        .girvinMacDonaldPlatzman1986ProjectedHallMode => True
    | .quarticProjectedStructureFactorProvesExactGap,
        .girvinMacDonaldPlatzman1986ProjectedHallMode => True
    | .ninetyEightPercentNumericalOverlapProvesSaturation,
        .girvinMacDonaldPlatzman1986ProjectedHallMode => True
    | .finiteThicknessCalculationDeterminesDisorderMechanism,
        .girvinMacDonaldPlatzman1986ProjectedHallMode => True
    | _, _ => False

def physicalMomentumVariationalInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalMomentumVariationalInterpretiveClaim
        PhysicalMomentumVariationalSource where
  establishedAt claim _ :=
    claim = .selectedVariationalUpperBoundIsEstablished

noncomputable def physicalFeynmanZeroStructureFactorControl :=
  { physicalFeynman1954VariationalReadout with
    ordinaryStructureFactor := 0 }

noncomputable def physicalFeynmanClaimedExactEnergyControl :=
  { physicalFeynman1954VariationalReadout with
    exactSectorEnergyEstablished := true }

noncomputable def physicalFeynmanCohenMissingReturnFlowControl :=
  { physicalFeynmanCohen1956BackflowReadout with
    currentDivergenceAfter := 1 }

noncomputable def physicalFeynmanCohenWrongBackflowQuotientControl :=
  { physicalFeynmanCohen1956BackflowReadout with
    backflowQuotientDenominator := 4 }

noncomputable def physicalFeynmanCohenClaimedHighMomentumControl :=
  { physicalFeynmanCohen1956BackflowReadout with
    largeMomentumLinearizationControlled := true }

noncomputable def physicalGMPUnprojectedCyclotronControl :=
  { physicalGMP1986ProjectedHallReadout with
    trial := .unprojectedCyclotronContaminatedMode
    projectionPerformed := false }

noncomputable def physicalGMPCommutingProjectedDensityControl :=
  { physicalGMP1986ProjectedHallReadout with
    projectedDensityCommutatorCoefficient := 0 }

noncomputable def physicalGMPQuadraticProjectedStructureControl :=
  { physicalGMP1986ProjectedHallReadout with
    projectedQuadraticStructure := 1 }

noncomputable def physicalGMPSaturatedNumericalModeControl :=
  { physicalGMP1986ProjectedHallReadout with
    oscillatorStrengthFraction := 1
    singleModeSaturationEstablished := true }

noncomputable def physicalGMPClaimedExactGapControl :=
  { physicalGMP1986ProjectedHallReadout with exactGapEstablished := true }

theorem physical_feynman_1954_density_structure_factor_bound_is_nonvacuous :
    PhysicalSourceMomentumVariationalAt
        .feynman1954HeliumDensityMode
          physicalFeynman1954VariationalReadout ∧
      PhysicalFeynman1954DensityModeAt
        physicalFeynman1954VariationalReadout := by
  have route :
      PhysicalMomentumVariationalRouteAt
        physicalFeynman1954VariationalReadout := by
    norm_num [PhysicalMomentumVariationalRouteAt,
      physicalFeynman1954VariationalReadout]
    exact selected_variational_model_realizes_nonvacuous_momentum_bound.2.1
  have helium :
      PhysicalFeynman1954DensityModeAt
        physicalFeynman1954VariationalReadout := by
    norm_num [PhysicalFeynman1954DensityModeAt,
      physicalFeynman1954VariationalReadout]
    exact route
  refine ⟨⟨rfl, route, ?_, Or.inl ⟨rfl, helium⟩⟩, helium⟩
  norm_num [PhysicalMomentumVariationalSourceScopeAt,
    physicalFeynman1954VariationalReadout]

theorem physical_feynman_cohen_1956_current_conserving_backflow_is_nonvacuous :
    PhysicalSourceMomentumVariationalAt
        .feynmanCohen1956CurrentConservingBackflow
          physicalFeynmanCohen1956BackflowReadout ∧
      PhysicalFeynmanCohen1956BackflowAt
        physicalFeynmanCohen1956BackflowReadout := by
  have route :
      PhysicalMomentumVariationalRouteAt
        physicalFeynmanCohen1956BackflowReadout := by
    norm_num [PhysicalMomentumVariationalRouteAt,
      physicalFeynmanCohen1956BackflowReadout]
    exact selected_variational_model_realizes_nonvacuous_momentum_bound.2.1
  have backflow :
      PhysicalFeynmanCohen1956BackflowAt
        physicalFeynmanCohen1956BackflowReadout := by
    norm_num [PhysicalFeynmanCohen1956BackflowAt,
      physicalFeynmanCohen1956BackflowReadout]
    exact route
  refine ⟨⟨rfl, route, ?_, Or.inr (Or.inl ⟨rfl, backflow⟩)⟩,
    backflow⟩
  norm_num [PhysicalMomentumVariationalSourceScopeAt,
    physicalFeynmanCohen1956BackflowReadout]

theorem physical_gmp_1986_projected_hall_density_mode_is_nonvacuous :
    PhysicalSourceMomentumVariationalAt
        .girvinMacDonaldPlatzman1986ProjectedHallMode
          physicalGMP1986ProjectedHallReadout ∧
      PhysicalGMP1986ProjectedHallModeAt
        physicalGMP1986ProjectedHallReadout := by
  have route :
      PhysicalMomentumVariationalRouteAt
        physicalGMP1986ProjectedHallReadout := by
    norm_num [PhysicalMomentumVariationalRouteAt,
      physicalGMP1986ProjectedHallReadout]
    exact ⟨rfl,
      selected_variational_model_realizes_nonvacuous_momentum_bound.2.1⟩
  have hall :
      PhysicalGMP1986ProjectedHallModeAt
        physicalGMP1986ProjectedHallReadout := by
    norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMP1986ProjectedHallReadout]
    exact ⟨route, rfl⟩
  refine ⟨⟨rfl, route, ?_, Or.inr (Or.inr ⟨rfl, hall⟩)⟩, hall⟩
  norm_num [PhysicalMomentumVariationalSourceScopeAt,
    physicalGMP1986ProjectedHallReadout]

theorem helium_density_structure_factor_bound_is_not_exact_sector_energy :
    PhysicalFeynman1954DensityModeAt
        physicalFeynman1954VariationalReadout ∧
      physicalFeynman1954VariationalReadout.lowestSectorEnergy <
          physicalFeynman1954VariationalReadout.trialEnergy ∧
        ¬PhysicalFeynman1954DensityModeAt
            physicalFeynmanZeroStructureFactorControl ∧
          ¬PhysicalFeynman1954DensityModeAt
            physicalFeynmanClaimedExactEnergyControl := by
  obtain ⟨_, helium⟩ :=
    physical_feynman_1954_density_structure_factor_bound_is_nonvacuous
  refine ⟨helium, ?_, ?_, ?_⟩
  · norm_num [physicalFeynman1954VariationalReadout]
  · norm_num [PhysicalFeynman1954DensityModeAt,
      physicalFeynmanZeroStructureFactorControl,
      physicalFeynman1954VariationalReadout]
  · norm_num [PhysicalFeynman1954DensityModeAt,
      physicalFeynmanClaimedExactEnergyControl,
      physicalFeynman1954VariationalReadout]

theorem backflow_conserves_current_and_lowers_but_does_not_exactly_fix_gap :
    PhysicalFeynmanCohen1956BackflowAt
        physicalFeynmanCohen1956BackflowReadout ∧
      physicalFeynmanCohen1956BackflowReadout.currentDivergenceAfter = 0 ∧
        physicalFeynmanCohen1956BackflowReadout.reportedImprovedGap <
            physicalFeynmanCohen1956BackflowReadout.reportedSimpleGap ∧
          physicalFeynmanCohen1956BackflowReadout.thermodynamicGap <
              physicalFeynmanCohen1956BackflowReadout.reportedImprovedGap ∧
            ¬PhysicalFeynmanCohen1956BackflowAt
                physicalFeynmanCohenMissingReturnFlowControl ∧
              ¬PhysicalFeynmanCohen1956BackflowAt
                physicalFeynmanCohenWrongBackflowQuotientControl := by
  obtain ⟨_, backflow⟩ :=
    physical_feynman_cohen_1956_current_conserving_backflow_is_nonvacuous
  refine ⟨backflow, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalFeynmanCohen1956BackflowReadout]
  · norm_num [physicalFeynmanCohen1956BackflowReadout]
  · norm_num [physicalFeynmanCohen1956BackflowReadout]
  · norm_num [PhysicalFeynmanCohen1956BackflowAt,
      physicalFeynmanCohenMissingReturnFlowControl,
      physicalFeynmanCohen1956BackflowReadout]
  · norm_num [PhysicalFeynmanCohen1956BackflowAt,
      physicalFeynmanCohenWrongBackflowQuotientControl,
      physicalFeynmanCohen1956BackflowReadout]

theorem phonon_backflow_limit_does_not_control_arbitrary_large_momentum :
    PhysicalFeynmanCohen1956BackflowAt
        physicalFeynmanCohen1956BackflowReadout ∧
      physicalFeynmanCohen1956BackflowReadout.smallMomentumImprovedEnergy =
          physicalFeynmanCohen1956BackflowReadout.smallMomentumSimpleEnergy ∧
        ¬PhysicalMomentumVariationalSourceScopeAt
          physicalFeynmanCohenClaimedHighMomentumControl := by
  obtain ⟨_, backflow⟩ :=
    physical_feynman_cohen_1956_current_conserving_backflow_is_nonvacuous
  refine ⟨backflow, ?_, ?_⟩
  · norm_num [physicalFeynmanCohen1956BackflowReadout]
  · norm_num [PhysicalMomentumVariationalSourceScopeAt,
      physicalFeynmanCohenClaimedHighMomentumControl,
      physicalFeynmanCohen1956BackflowReadout]

theorem hall_intra_landau_trial_requires_projection_and_noncommuting_density :
    PhysicalGMP1986ProjectedHallModeAt
        physicalGMP1986ProjectedHallReadout ∧
      physicalGMP1986ProjectedHallReadout.projectedDensityCommutatorCoefficient ≠
          0 ∧
        ¬PhysicalGMP1986ProjectedHallModeAt
            physicalGMPUnprojectedCyclotronControl ∧
          ¬PhysicalGMP1986ProjectedHallModeAt
            physicalGMPCommutingProjectedDensityControl := by
  obtain ⟨_, hall⟩ :=
    physical_gmp_1986_projected_hall_density_mode_is_nonvacuous
  refine ⟨hall, ?_, ?_, ?_⟩
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMPUnprojectedCyclotronControl,
      physicalGMP1986ProjectedHallReadout]
  · norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMPCommutingProjectedDensityControl,
      physicalGMP1986ProjectedHallReadout]

theorem quartic_projected_structure_and_first_moment_do_not_prove_exact_gap :
    PhysicalGMP1986ProjectedHallModeAt
        physicalGMP1986ProjectedHallReadout ∧
      physicalGMP1986ProjectedHallReadout.projectedQuadraticStructure = 0 ∧
        0 < physicalGMP1986ProjectedHallReadout.projectedQuarticStructure ∧
          physicalGMP1986ProjectedHallReadout.exactGapEstablished = false ∧
            ¬PhysicalGMP1986ProjectedHallModeAt
                physicalGMPQuadraticProjectedStructureControl ∧
              ¬PhysicalGMP1986ProjectedHallModeAt
                physicalGMPClaimedExactGapControl := by
  obtain ⟨_, hall⟩ :=
    physical_gmp_1986_projected_hall_density_mode_is_nonvacuous
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · rfl
  · norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMPQuadraticProjectedStructureControl,
      physicalGMP1986ProjectedHallReadout]
  · norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMPClaimedExactGapControl,
      physicalGMP1986ProjectedHallReadout]

theorem ninety_eight_percent_overlap_is_not_single_mode_saturation :
    PhysicalGMP1986ProjectedHallModeAt
        physicalGMP1986ProjectedHallReadout ∧
      physicalGMP1986ProjectedHallReadout.oscillatorStrengthFraction =
          98 / 100 ∧
        physicalGMP1986ProjectedHallReadout.singleModeSaturationEstablished =
            false ∧
          ¬PhysicalGMP1986ProjectedHallModeAt
            physicalGMPSaturatedNumericalModeControl := by
  obtain ⟨_, hall⟩ :=
    physical_gmp_1986_projected_hall_density_mode_is_nonvacuous
  refine ⟨hall, ?_, rfl, ?_⟩
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · norm_num [PhysicalGMP1986ProjectedHallModeAt,
      physicalGMPSaturatedNumericalModeControl,
      physicalGMP1986ProjectedHallReadout]

theorem momentum_variational_source_overclaims_remain_epistemically_open :
    physicalMomentumVariationalInterpretationPossibility.TentativeAt
        physicalMomentumVariationalInterpretationEstablishment
          .simpleHeliumTrialEnergyIsExact
            .feynman1954HeliumDensityMode ∧
      physicalMomentumVariationalInterpretationPossibility.TentativeAt
          physicalMomentumVariationalInterpretationEstablishment
            .returnFlowProvesClassicalVortexOntology
              .feynmanCohen1956CurrentConservingBackflow ∧
        physicalMomentumVariationalInterpretationPossibility.TentativeAt
            physicalMomentumVariationalInterpretationEstablishment
              .improvedBackflowGapEqualsThermodynamicGap
                .feynmanCohen1956CurrentConservingBackflow ∧
          physicalMomentumVariationalInterpretationPossibility.TentativeAt
              physicalMomentumVariationalInterpretationEstablishment
                .quarticProjectedStructureFactorProvesExactGap
                  .girvinMacDonaldPlatzman1986ProjectedHallMode ∧
            physicalMomentumVariationalInterpretationPossibility.TentativeAt
                physicalMomentumVariationalInterpretationEstablishment
                  .ninetyEightPercentNumericalOverlapProvesSaturation
                    .girvinMacDonaldPlatzman1986ProjectedHallMode := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalMomentumVariationalInterpretationPossibility,
    physicalMomentumVariationalInterpretationEstablishment]

theorem
    momentum_variational_bounds_distinguish_helium_density_backflow_projected_hall_algebra_quartic_scaling_and_gap_scope :
    PhysicalSourceMomentumVariationalAt .feynman1954HeliumDensityMode
        physicalFeynman1954VariationalReadout ∧
      PhysicalSourceMomentumVariationalAt
          .feynmanCohen1956CurrentConservingBackflow
            physicalFeynmanCohen1956BackflowReadout ∧
        PhysicalSourceMomentumVariationalAt
            .girvinMacDonaldPlatzman1986ProjectedHallMode
              physicalGMP1986ProjectedHallReadout ∧
          physicalFeynman1954VariationalReadout.lowestSectorEnergy <
              physicalFeynman1954VariationalReadout.trialEnergy ∧
            physicalFeynmanCohen1956BackflowReadout.currentDivergenceAfter =
                0 ∧
              physicalFeynmanCohen1956BackflowReadout.reportedImprovedGap <
                  physicalFeynmanCohen1956BackflowReadout.reportedSimpleGap ∧
                physicalGMP1986ProjectedHallReadout.projectedDensityCommutatorCoefficient ≠
                    0 ∧
                  physicalGMP1986ProjectedHallReadout.projectedQuadraticStructure =
                      0 ∧
                    0 < physicalGMP1986ProjectedHallReadout.projectedQuarticStructure ∧
                      physicalGMP1986ProjectedHallReadout.oscillatorStrengthFraction =
                          98 / 100 ∧
                        physicalGMP1986ProjectedHallReadout.exactGapEstablished =
                          false := by
  obtain ⟨helium, _⟩ :=
    physical_feynman_1954_density_structure_factor_bound_is_nonvacuous
  obtain ⟨backflow, _⟩ :=
    physical_feynman_cohen_1956_current_conserving_backflow_is_nonvacuous
  obtain ⟨hall, _⟩ :=
    physical_gmp_1986_projected_hall_density_mode_is_nonvacuous
  refine ⟨helium, backflow, hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · norm_num [physicalFeynman1954VariationalReadout]
  · rfl
  · norm_num [physicalFeynmanCohen1956BackflowReadout]
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · rfl
  · norm_num [physicalGMP1986ProjectedHallReadout]
  · norm_num [physicalGMP1986ProjectedHallReadout]

end Countermodels

end MomentumResolvedVariationalBoundContext

end PhysicsLogic.Framework
