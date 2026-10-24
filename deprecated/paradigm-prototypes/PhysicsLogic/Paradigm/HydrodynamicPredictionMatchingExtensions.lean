import PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits

/-!
# Deprecated Hydrodynamic Prediction-Matching Extensions

This prototype coupled conserved slow-mode reduction to constitutive
prediction matching and sector-scoped universality. It had no independent
paper or framework client. The source-backed active core is the smaller
`HydrodynamicModeContext`, independently realized by Forster-Nelson-Stephen
1977 and Mori 1965.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits

open PhysicsLogic.Philosophy.Representation

universe uRegime uObservable uValue uMicro uMacro uMode

structure HydrodynamicContext
    (Microdescription : Type uMicro) (Macrodescription : Type uMacro)
    (Regime : Type uRegime) (Mode : Type uMode)
    (Observable : Type uObservable) (Value : Type uValue) where
  microscopicPredicts :
    Microdescription → Observable → Value → Regime → Prop
  hydrodynamicPredicts :
    Macrodescription → Observable → Value → Regime → Prop
  observableIn : Observable → Regime → Prop
  longWavelength : Regime → Prop
  longTime : Regime → Prop
  conserved : Mode → Prop
  slowAt : Mode → Regime → Prop
  retainedBy : Macrodescription → Mode → Prop
  coarseGrainsTo :
    Microdescription → Macrodescription → Regime → Prop

variable
  {Microdescription : Type uMicro} {Macrodescription : Type uMacro}
  {Regime : Type uRegime} {Mode : Type uMode}
  {Observable : Type uObservable} {Value : Type uValue}

def HydrodynamicContext.toHydrodynamicModeContext
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value) :
    HydrodynamicModeContext
      Microdescription Macrodescription Regime Mode where
  longWavelength := context.longWavelength
  longTime := context.longTime
  conservedAt := fun mode _regime => context.conserved mode
  slowAt := context.slowAt
  retainedByAt := fun macroDescription mode _regime =>
    context.retainedBy macroDescription mode
  coarseGrainsTo := context.coarseGrainsTo

def HydrodynamicContext.HydrodynamicRegime
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (regime : Regime) : Prop :=
  context.toHydrodynamicModeContext.JointHydrodynamicRegimeAt regime

def HydrodynamicContext.SlowModeClosure
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (macroDescription : Macrodescription) (regime : Regime) : Prop :=
  context.toHydrodynamicModeContext.SlowModeClosureAt
    macroDescription regime

def HydrodynamicContext.NonvacuousSlowModeClosure
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (macroDescription : Macrodescription) (regime : Regime) : Prop :=
  context.toHydrodynamicModeContext.NonvacuousSlowModeClosureAt
    macroDescription regime

def HydrodynamicContext.PredictionMatching
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (microDescription : Microdescription)
    (macroDescription : Macrodescription) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.microscopicPredicts
              microDescription observable value regime ↔
            context.hydrodynamicPredicts
              macroDescription observable value regime

def HydrodynamicContext.MicroscopicAgreementInSector
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (left right : Microdescription) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.microscopicPredicts left observable value regime ↔
            context.microscopicPredicts right observable value regime

def HydrodynamicContext.MatchingBridge
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value) :
    Prop :=
  ∀ microDescription macroDescription regime sector,
    context.coarseGrainsTo microDescription macroDescription regime →
      context.HydrodynamicRegime regime →
        context.NonvacuousSlowModeClosure macroDescription regime →
          context.PredictionMatching
            microDescription macroDescription regime sector

theorem hydrodynamic_matching_requires_joint_regime_and_slow_mode_bridge
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (microDescription : Microdescription)
    (macroDescription : Macrodescription) (regime : Regime)
    (sector : ObservableSector Observable)
    (coarseGraining :
      context.coarseGrainsTo microDescription macroDescription regime)
    (hydrodynamicRegime : context.HydrodynamicRegime regime)
    (closure : context.NonvacuousSlowModeClosure macroDescription regime)
    (bridge : context.MatchingBridge) :
    context.PredictionMatching
      microDescription macroDescription regime sector :=
  bridge microDescription macroDescription regime sector
    coarseGraining hydrodynamicRegime closure

theorem shared_hydrodynamic_matching_yields_sector_universality
    (context :
      HydrodynamicContext
        Microdescription Macrodescription Regime Mode Observable Value)
    (left right : Microdescription)
    (macroDescription : Macrodescription) (regime : Regime)
    (sector : ObservableSector Observable)
    (leftMatching :
      context.PredictionMatching left macroDescription regime sector)
    (rightMatching :
      context.PredictionMatching right macroDescription regime sector) :
    context.MicroscopicAgreementInSector left right regime sector := by
  intro observable selected observableIn value
  exact
    (leftMatching observable selected observableIn value).trans
      (rightMatching observable selected observableIn value).symm

namespace Countermodels

inductive TestMicrodescription where
  | first
  | second
deriving DecidableEq

inductive FluidRegime where
  | longDistanceOnly
  | hydrodynamic
deriving DecidableEq

def scopedHydrodynamics :
    HydrodynamicContext
      TestMicrodescription Unit FluidRegime Unit Bool Bool where
  microscopicPredicts
    | .first, _, value, _ => value = true
    | .second, observable, value, _ =>
        if observable then value = true else value = false
  hydrodynamicPredicts := fun _ _ value _ => value = true
  observableIn := fun _ _ => True
  longWavelength := fun _ => True
  longTime := fun regime => regime = .hydrodynamic
  conserved := fun _ => True
  slowAt := fun _ regime => regime = .hydrodynamic
  retainedBy := fun _ _ => True
  coarseGrainsTo := fun _ _ _ => True

theorem long_wavelength_alone_does_not_establish_hydrodynamic_regime :
    scopedHydrodynamics.longWavelength .longDistanceOnly ∧
      ¬scopedHydrodynamics.HydrodynamicRegime .longDistanceOnly := by
  simp [HydrodynamicContext.HydrodynamicRegime,
    HydrodynamicContext.toHydrodynamicModeContext,
    HydrodynamicModeContext.JointHydrodynamicRegimeAt,
    scopedHydrodynamics]

theorem both_descriptions_match_selected_hydrodynamic_sector :
    scopedHydrodynamics.PredictionMatching
        .first () .hydrodynamic (fun observable => observable) ∧
      scopedHydrodynamics.PredictionMatching
        .second () .hydrodynamic (fun observable => observable) := by
  constructor <;>
    intro observable selected observableIn value <;>
      cases observable <;>
        simp_all [scopedHydrodynamics]

theorem selected_hydrodynamic_universality_does_not_imply_total_agreement :
    scopedHydrodynamics.MicroscopicAgreementInSector
        .first .second .hydrodynamic (fun observable => observable) ∧
      ¬scopedHydrodynamics.MicroscopicAgreementInSector
        .first .second .hydrodynamic (fun _ => True) := by
  constructor
  · exact
      shared_hydrodynamic_matching_yields_sector_universality
        scopedHydrodynamics .first .second () .hydrodynamic
          (fun observable => observable)
          both_descriptions_match_selected_hydrodynamic_sector.1
          both_descriptions_match_selected_hydrodynamic_sector.2
  · intro total
    have disagreement := total false trivial trivial true
    simp [scopedHydrodynamics] at disagreement

theorem slow_mode_closure_does_not_fix_constitutive_predictions :
    scopedHydrodynamics.HydrodynamicRegime .hydrodynamic ∧
      scopedHydrodynamics.NonvacuousSlowModeClosure () .hydrodynamic ∧
      scopedHydrodynamics.coarseGrainsTo
        .second () .hydrodynamic ∧
      ¬scopedHydrodynamics.PredictionMatching
        .second () .hydrodynamic (fun _ => True) := by
  refine ⟨by simp [HydrodynamicContext.HydrodynamicRegime,
      HydrodynamicContext.toHydrodynamicModeContext,
      HydrodynamicModeContext.JointHydrodynamicRegimeAt,
      scopedHydrodynamics], ?_, trivial, ?_⟩
  · exact
      ⟨fun mode conserved slow => trivial,
        ⟨(), trivial, rfl⟩⟩
  · intro matching
    have disagreement := matching false trivial trivial true
    simp [scopedHydrodynamics] at disagreement

end Countermodels

end PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
