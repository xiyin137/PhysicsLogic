import PhysicsLogic.Paradigm.Causality

/-!
# Deprecated Support-Screening Extensions

Bell 1964 and CHSH 1969 use the active witnessed common-cause support-screening
predicate at fixed settings and hidden state. No paper consumes the universal
screening law or the unconditioned rectangular-support comparison below. They
are preserved here until primary-paper use earns that stronger layer.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Causality

universe uCommon uLeft uRight uBackground

def SupportScreeningContext.EveryCommonCauseSupportScreensOffAt
    {CommonCause : Type uCommon} {LeftOutcome : Type uLeft}
    {RightOutcome : Type uRight} {Background : Type uBackground}
    (context :
      SupportScreeningContext CommonCause LeftOutcome RightOutcome Background)
    (background : Background) : Prop :=
  forall common, context.SupportScreensOffAt common background

def SupportScreeningContext.unconditionedJoint
    {CommonCause : Type uCommon} {LeftOutcome : Type uLeft}
    {RightOutcome : Type uRight} {Background : Type uBackground}
    (context :
      SupportScreeningContext CommonCause LeftOutcome RightOutcome Background)
    (left : LeftOutcome) (right : RightOutcome)
    (background : Background) : Prop :=
  exists common, context.conditionedJoint common left right background

def SupportScreeningContext.UnconditionedSupportRectangularAt
    {CommonCause : Type uCommon} {LeftOutcome : Type uLeft}
    {RightOutcome : Type uRight} {Background : Type uBackground}
    (context :
      SupportScreeningContext CommonCause LeftOutcome RightOutcome Background)
    (background : Background) : Prop :=
  forall firstLeft firstRight secondLeft secondRight,
    context.unconditionedJoint firstLeft firstRight background ->
      context.unconditionedJoint secondLeft secondRight background ->
        context.unconditionedJoint firstLeft secondRight background ∧
          context.unconditionedJoint secondLeft firstRight background

namespace Countermodels

theorem every_common_cause_screens_off :
    perfectlySupportScreenedMixture
      |>.EveryCommonCauseSupportScreensOffAt () := by
  intro common left right
  rfl

theorem mixture_support_is_not_rectangular :
    ¬(perfectlySupportScreenedMixture
      |>.UnconditionedSupportRectangularAt ()) := by
  intro rectangular
  have crossed :=
    rectangular false false true true
      ⟨false, rfl, rfl⟩
      ⟨true, rfl, rfl⟩
  obtain ⟨common, falseIsCommon, trueIsCommon⟩ := crossed.1
  have impossible : false = true :=
    falseIsCommon.trans trueIsCommon.symm
  cases impossible

theorem common_cause_support_screening_does_not_imply_unconditioned_independence :
    (perfectlySupportScreenedMixture
        |>.HasSupportScreenedCommonCauseAt ()) ∧
      ¬(perfectlySupportScreenedMixture
        |>.UnconditionedSupportRectangularAt ()) :=
  ⟨a_support_screened_common_cause_exists,
    mixture_support_is_not_rectangular⟩

end Countermodels

end PhysicsLogic.Paradigm.Causality
