import PhysicsLogic.Philosophy.Representation

/-!
# Continuum and Hydrodynamic Limit Adapters

A regulated calculation does not become a continuum result merely because
the regulator can formally be removed. Hydrodynamics likewise requires a
joint long-wavelength, long-time regime, an explicit coarse-graining
relation, and a nonempty family of retained conserved slow modes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits

open PhysicsLogic.Philosophy.Representation

universe
  uRegulator uDescription uRegime uObservable uValue uSymmetry
  uMicro uMacro uMode

structure ContinuumLimitContext
    (Regulator : Type uRegulator) (Description : Type uDescription)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Symmetry : Type uSymmetry) where
  family : Regulator → Description
  continuumDescription : Description
  predictions : PredictionContext Description Regime Observable Value
  regulatorPresent : Description → Prop
  calculationValidAt : Description → Regime → Prop
  symmetryRealized : Description → Symmetry → Prop

variable
  {Regulator : Type uRegulator} {Description : Type uDescription}
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue} {Symmetry : Type uSymmetry}

def ContinuumLimitContext.RegulatedCalculationAt
    (context :
      ContinuumLimitContext
        Regulator Description Regime Observable Value Symmetry)
    (regulator : Regulator) (regime : Regime)
    (observable : Observable) (value : Value) : Prop :=
  context.regulatorPresent (context.family regulator) ∧
    context.calculationValidAt (context.family regulator) regime ∧
      context.predictions.observableIn observable regime ∧
        context.predictions.predicts
          (context.family regulator) observable value

/--
This bridge is stronger than the existence of a formal continuum family. It
states that a result obtained in the regulated calculation regime survives
in the target continuum regime for the selected observables.
-/
def ContinuumLimitContext.RegulatedToContinuumBridge
    (context :
      ContinuumLimitContext
        Regulator Description Regime Observable Value Symmetry)
    (calculationRegime continuumRegime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ regulator observable value,
    context.RegulatedCalculationAt
        regulator calculationRegime observable value →
      sector observable →
        context.predictions.observableIn observable continuumRegime →
          context.predictions.predicts
            context.continuumDescription observable value

theorem regulated_prediction_reaches_continuum_through_explicit_bridge
    (context :
      ContinuumLimitContext
        Regulator Description Regime Observable Value Symmetry)
    (regulator : Regulator)
    (calculationRegime continuumRegime : Regime)
    (sector : ObservableSector Observable)
    (observable : Observable) (value : Value)
    (calculation :
      context.RegulatedCalculationAt
        regulator calculationRegime observable value)
    (selected : sector observable)
    (observableIn :
      context.predictions.observableIn observable continuumRegime)
    (bridge :
      context.RegulatedToContinuumBridge
        calculationRegime continuumRegime sector) :
    context.predictions.predicts
      context.continuumDescription observable value :=
  bridge regulator observable value calculation selected observableIn

/-!
## Conserved slow modes

This smaller context isolates the part of hydrodynamic reduction that is
shared even when two papers make different claims about prediction matching.
The reduced description must retain a nonempty family of modes that are both
conserved and slow in a joint long-wavelength, long-time regime.
-/

structure HydrodynamicModeContext
    (Microdescription : Type uMicro) (Macrodescription : Type uMacro)
    (Regime : Type uRegime) (Mode : Type uMode) where
  longWavelength : Regime → Prop
  longTime : Regime → Prop
  conservedAt : Mode → Regime → Prop
  slowAt : Mode → Regime → Prop
  retainedByAt : Macrodescription → Mode → Regime → Prop
  coarseGrainsTo :
    Microdescription → Macrodescription → Regime → Prop

variable
  {Microdescription : Type uMicro} {Macrodescription : Type uMacro}
  {Mode : Type uMode}

def HydrodynamicModeContext.JointHydrodynamicRegimeAt
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (regime : Regime) : Prop :=
  context.longWavelength regime ∧ context.longTime regime

def HydrodynamicModeContext.SlowModeClosureAt
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (macroDescription : Macrodescription) (regime : Regime) : Prop :=
  ∀ mode,
    context.conservedAt mode regime →
      context.slowAt mode regime →
        context.retainedByAt macroDescription mode regime

def HydrodynamicModeContext.HasConservedSlowModeAt
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (regime : Regime) : Prop :=
  ∃ mode,
    context.conservedAt mode regime ∧ context.slowAt mode regime

def HydrodynamicModeContext.NonvacuousSlowModeClosureAt
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (macroDescription : Macrodescription) (regime : Regime) : Prop :=
  context.SlowModeClosureAt macroDescription regime ∧
    context.HasConservedSlowModeAt regime

def HydrodynamicModeContext.HydrodynamicReductionAt
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (microDescription : Microdescription)
    (macroDescription : Macrodescription) (regime : Regime) : Prop :=
  context.coarseGrainsTo microDescription macroDescription regime ∧
    context.JointHydrodynamicRegimeAt regime ∧
      context.NonvacuousSlowModeClosureAt macroDescription regime

theorem nonvacuous_closure_retains_a_conserved_slow_mode
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (macroDescription : Macrodescription) (regime : Regime)
    (closure :
      context.NonvacuousSlowModeClosureAt macroDescription regime) :
    ∃ mode,
      context.conservedAt mode regime ∧
        context.slowAt mode regime ∧
          context.retainedByAt macroDescription mode regime := by
  rcases closure.2 with ⟨mode, conserved, slow⟩
  exact ⟨mode, conserved, slow, closure.1 mode conserved slow⟩

theorem hydrodynamic_reduction_retains_a_conserved_slow_mode
    (context :
      HydrodynamicModeContext
        Microdescription Macrodescription Regime Mode)
    (microDescription : Microdescription)
    (macroDescription : Macrodescription) (regime : Regime)
    (reduction :
      context.HydrodynamicReductionAt
        microDescription macroDescription regime) :
    ∃ mode,
      context.conservedAt mode regime ∧
        context.slowAt mode regime ∧
          context.retainedByAt macroDescription mode regime :=
  nonvacuous_closure_retains_a_conserved_slow_mode
    context macroDescription regime reduction.2.2

namespace Countermodels

inductive ContinuumDescription where
  | regulated
  | continuum
  | control
deriving DecidableEq

inductive TestRegulator where
  | selected
  | control
deriving DecidableEq

inductive ContinuumRegime where
  | calculation
  | continuum
  | control
deriving DecidableEq

inductive ContinuumObservable where
  | selected
  | control
deriving DecidableEq

inductive ContinuumValue where
  | regulated
  | continuum
  | control
deriving DecidableEq

inductive ContinuumSymmetry where
  | selected
  | control
deriving DecidableEq

def separatedRegulatedAndContinuum :
    ContinuumLimitContext
      TestRegulator ContinuumDescription ContinuumRegime
        ContinuumObservable ContinuumValue ContinuumSymmetry where
  family
    | .selected => .regulated
    | .control => .control
  continuumDescription := .continuum
  predictions :=
    { observableIn
        | .selected, .calculation => True
        | .selected, .continuum => True
        | .control, .control => True
        | _, _ => False
      predicts
        | .regulated, .selected, .regulated => True
        | .continuum, .selected, .continuum => True
        | .control, .control, .control => True
        | _, _, _ => False }
  regulatorPresent
    | .regulated => True
    | .control => True
    | .continuum => False
  calculationValidAt
    | .regulated, .calculation => True
    | .continuum, .continuum => True
    | .control, .control => True
    | _, _ => False
  symmetryRealized
    | .control, .control => True
    | _, _ => False

theorem regulated_calculation_is_available :
    separatedRegulatedAndContinuum.RegulatedCalculationAt
      .selected .calculation .selected .regulated :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem regulated_strong_result_does_not_supply_continuum_result_or_symmetry :
    separatedRegulatedAndContinuum.RegulatedCalculationAt
        .selected .calculation .selected .regulated ∧
      ¬separatedRegulatedAndContinuum.predictions.predicts
        separatedRegulatedAndContinuum.continuumDescription
          .selected .regulated ∧
      ¬separatedRegulatedAndContinuum.symmetryRealized
        separatedRegulatedAndContinuum.continuumDescription .selected := by
  exact
    ⟨regulated_calculation_is_available,
      id, id⟩

theorem continuum_roles_distinguish_regulators_regimes_observables_and_symmetry :
    separatedRegulatedAndContinuum.family .selected = .regulated ∧
      separatedRegulatedAndContinuum.family .control = .control ∧
      separatedRegulatedAndContinuum.predictions.observableIn
        .selected .calculation ∧
      separatedRegulatedAndContinuum.predictions.observableIn
        .selected .continuum ∧
      ¬separatedRegulatedAndContinuum.predictions.observableIn
        .control .continuum ∧
      separatedRegulatedAndContinuum.predictions.predicts
        .regulated .selected .regulated ∧
      separatedRegulatedAndContinuum.predictions.predicts
        .continuum .selected .continuum ∧
      ¬separatedRegulatedAndContinuum.predictions.predicts
        .continuum .selected .regulated ∧
      separatedRegulatedAndContinuum.RegulatedCalculationAt
        .control .control .control .control ∧
      separatedRegulatedAndContinuum.symmetryRealized .control .control := by
  simp [separatedRegulatedAndContinuum,
    ContinuumLimitContext.RegulatedCalculationAt]

inductive TestMicrodescription where
  | selected
  | control
deriving DecidableEq

inductive TestMacrodescription where
  | missingClosure
  | retained
  | control
deriving DecidableEq

inductive HydrodynamicRegime where
  | selected
  | microscopic
  | control
deriving DecidableEq

inductive HydrodynamicMode where
  | density
  | momentum
  | control
deriving DecidableEq

def noHydrodynamicModes :
    HydrodynamicModeContext
      TestMicrodescription TestMacrodescription HydrodynamicRegime
        HydrodynamicMode where
  longWavelength
    | .selected => True
    | .control => True
    | .microscopic => False
  longTime
    | .selected => True
    | .control => True
    | .microscopic => False
  conservedAt
    | .control, .control => True
    | _, _ => False
  slowAt
    | .control, .control => True
    | _, _ => False
  retainedByAt
    | .control, .control, .control => True
    | _, _, _ => False
  coarseGrainsTo
    | .selected, .missingClosure, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem empty_mode_closure_is_vacuous_but_not_nonvacuous :
    noHydrodynamicModes.SlowModeClosureAt .missingClosure .selected ∧
      ¬noHydrodynamicModes.NonvacuousSlowModeClosureAt
        .missingClosure .selected := by
  constructor
  · intro mode conserved
    cases mode <;> exact False.elim conserved
  · intro closure
    rcases closure.2 with ⟨mode, conserved, _slow⟩
    cases mode <;> exact conserved

theorem selected_empty_mode_scope_retains_nonvacuous_control_reduction :
    ¬noHydrodynamicModes.HasConservedSlowModeAt .selected ∧
      noHydrodynamicModes.HydrodynamicReductionAt
        .control .control .control ∧
      ¬noHydrodynamicModes.JointHydrodynamicRegimeAt .microscopic := by
  refine ⟨?_, ?_, ?_⟩
  · intro inhabited
    obtain ⟨mode, conserved, _slow⟩ := inhabited
    cases mode <;> exact conserved
  · refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
    refine ⟨?_, ⟨.control, trivial, trivial⟩⟩
    intro mode conserved slow
    cases mode <;> exact conserved
  · intro joint
    exact joint.1

def retainedModeWithoutCoarseGraining :
    HydrodynamicModeContext
      TestMicrodescription TestMacrodescription HydrodynamicRegime
        HydrodynamicMode where
  longWavelength
    | .selected => True
    | .control => True
    | .microscopic => False
  longTime
    | .selected => True
    | .control => True
    | .microscopic => False
  conservedAt
    | .density, .selected => True
    | .control, .control => True
    | _, _ => False
  slowAt
    | .density, .selected => True
    | .control, .control => True
    | _, _ => False
  retainedByAt
    | .retained, .density, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  coarseGrainsTo
    | .control, .control, .control => True
    | _, _, _ => False

theorem joint_regime_and_retained_mode_do_not_supply_reduction :
    retainedModeWithoutCoarseGraining.JointHydrodynamicRegimeAt .selected ∧
      retainedModeWithoutCoarseGraining.NonvacuousSlowModeClosureAt
        .retained .selected ∧
        ¬retainedModeWithoutCoarseGraining.HydrodynamicReductionAt
          .selected .retained .selected := by
  refine ⟨⟨trivial, trivial⟩, ?_, ?_⟩
  · refine ⟨?_, ⟨.density, trivial, trivial⟩⟩
    intro mode conserved slow
    cases mode <;> exact conserved
  · intro reduction
    exact reduction.1

theorem retained_mode_without_selected_coarse_graining_retains_control_reduction :
    retainedModeWithoutCoarseGraining.conservedAt .density .selected ∧
      retainedModeWithoutCoarseGraining.slowAt .density .selected ∧
      retainedModeWithoutCoarseGraining.retainedByAt
        .retained .density .selected ∧
      ¬retainedModeWithoutCoarseGraining.coarseGrainsTo
        .selected .retained .selected ∧
      retainedModeWithoutCoarseGraining.HydrodynamicReductionAt
        .control .control .control := by
  refine ⟨trivial, trivial, trivial, id, trivial, ⟨trivial, trivial⟩, ?_⟩
  refine ⟨?_, ⟨.control, trivial, trivial⟩⟩
  intro mode conserved slow
  cases mode <;> exact conserved

end Countermodels

end PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
