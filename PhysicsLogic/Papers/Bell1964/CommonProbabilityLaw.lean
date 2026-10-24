import PhysicsLogic.Papers.Bell1964
import PhysicsLogic.Papers.Bell1964.ScalarCommonLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bell's Common Probability Law

Equations (1), (2), and (12)-(15), pp. 196-198 of the original paper.
One measure, with no setting argument, averages two local dichotomic responses.
Normalization and measurability are explicit hypotheses, not stored proofs.
The EPR inference of such predetermined local responses is a separate route.

Opposition is almost everywhere for each fixed setting. No common null set for
all settings is assumed. The integral facts below apply only to the measurable,
bounded response products used in the argument, not to all hidden-state functions.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.Bell1964

open MeasureTheory
open BellFramework

universe u v w y

/-- One measure, with no setting argument; totalized integrals are not assumed globally linear. -/
def HiddenAverage.probabilityIntegral {HiddenState : Type v} [MeasurableSpace HiddenState]
    (distribution : Measure HiddenState) : HiddenAverage HiddenState Real where
  value integrand := ∫ state, integrand state ∂distribution

/-- The old all-function subtraction requirement fails whenever the probability space
admits a nonintegrable function. Totalization assigns zero to both divergent integrals. -/
theorem probability_integral_is_not_globally_subtractive
    {HiddenState : Type v} [MeasurableSpace HiddenState]
    (distribution : Measure HiddenState) (normalized : distribution Set.univ = 1)
    (integrand : HiddenState → Real) (nonintegrable : ¬Integrable integrand distribution) :
    ¬(HiddenAverage.probabilityIntegral distribution).PreservesSubtraction (· - ·) := by
  letI : IsProbabilityMeasure distribution := ⟨normalized⟩
  have shiftedNonintegrable : ¬Integrable (fun state => integrand state - 1) distribution := by
    intro shifted
    apply nonintegrable
    convert shifted.add (integrable_const (1 : Real)) using 1
    ext state
    change integrand state = (integrand state - 1) + 1
    ring
  intro subtraction
  have impossible := subtraction integrand (fun state => integrand state - 1)
  change (∫ state, integrand state - (integrand state - 1) ∂distribution) =
    (∫ state, integrand state ∂distribution) -
      (∫ state, integrand state - 1 ∂distribution) at impossible
  have difference : (fun state => integrand state - (integrand state - 1)) =
      (fun _ => (1 : Real)) := by
    ext state
    ring
  have averageOne : (∫ _state, (1 : Real) ∂distribution) = 1 := by simp
  rw [difference, averageOne, integral_undef nonintegrable,
    integral_undef shiftedNonintegrable] at impossible
  change (1 : Real) = 0 - 0 at impossible
  norm_num at impossible
  exact (one_ne_zero : (1 : Real) ≠ 0) impossible

structure CommonProbabilityLaw (Setting : Type u) (HiddenState : Type v)
    [MeasurableSpace HiddenState] where
  distribution : Measure HiddenState
  responses : LocalResponses Setting HiddenState

namespace CommonProbabilityLaw

variable {Setting : Type u} {HiddenState : Type v} [MeasurableSpace HiddenState]

def Normalized (data : CommonProbabilityLaw Setting HiddenState) : Prop :=
  data.distribution Set.univ = 1

def MeasurableResponses (data : CommonProbabilityLaw Setting HiddenState) : Prop :=
  ∀ setting,
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.left setting state))
      data.distribution ∧
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.right setting state))
      data.distribution

def correlation (data : CommonProbabilityLaw Setting HiddenState) (a b : Setting) : Real :=
  ∫ state, singleSpinOutcomeValue (data.responses.left a state) *
    singleSpinOutcomeValue (data.responses.right b state) ∂data.distribution

def OppositeAlmostEverywhereAt (data : CommonProbabilityLaw Setting HiddenState)
    (setting : Setting) : Prop :=
  ∀ᵐ state ∂data.distribution,
    singleSpinOutcomeValue (data.responses.left setting state) =
      -singleSpinOutcomeValue (data.responses.right setting state)

def PerfectAnticorrelation (data : CommonProbabilityLaw Setting HiddenState) : Prop :=
  ∀ setting, data.correlation setting setting = -1

abbrev UnitSetting := {direction : SpinDirection // direction.IsUnit}

def ReproducesSinglet (data : CommonProbabilityLaw UnitSetting HiddenState) : Prop :=
  ∀ a b, data.correlation a b = singletCorrelation a.val b.val

private theorem spin_outcome_is_dichotomic (outcome : Outcome) :
    singleSpinOutcomeValue outcome = 1 ∨ singleSpinOutcomeValue outcome = -1 := by
  cases outcome <;> simp [singleSpinOutcomeValue]

/-- The abstract averaging laws follow on the measurable, bounded response domain. -/
theorem integral_average_laws
    (distribution : Measure HiddenState) (normalized : distribution Set.univ = 1)
    (responses : LocalResponses Setting HiddenState)
    (measurableLeft : ∀ setting,
      AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.left setting state))
        distribution) :
    BellResponseAverageLaws realCorrelationOrder
      (HiddenAverage.probabilityIntegral distribution) responses := by
  letI : IsProbabilityMeasure distribution := ⟨normalized⟩
  have productIntegrable (a b : Setting) :
      Integrable (responseProduct realCorrelationOrder responses a b) distribution := by
    simpa only [responseProduct, realCorrelationOrder,
      ← singleSpinOutcomeValue_preserves_generic_encoding] using
      ScalarCommonLaw.integrable_product distribution normalized
        (fun state => singleSpinOutcomeValue (responses.left a state))
        (fun state => singleSpinOutcomeValue (responses.left b state))
        (measurableLeft a) (measurableLeft b)
        (fun state => spin_outcome_is_dichotomic (responses.left a state))
        (fun state => spin_outcome_is_dichotomic (responses.left b state))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    exact integral_sub (productIntegrable a c) (productIntegrable a b)
  · change (∫ _state, (1 : Real) ∂distribution) = 1
    simp
  · intro a b c
    exact abs_integral_le_integral_abs
  · intro b c
    exact integral_sub (integrable_const (1 : Real)) (productIntegrable b c)

/-- Equation (14) and its response-domain laws use the same actual probability integral. -/
theorem single_response_average_representation
    (data : CommonProbabilityLaw Setting HiddenState)
    (normalized : data.Normalized)
    (measurableLeft : ∀ setting,
      AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.left setting state))
        data.distribution)
    (singleResponse : ∀ a b, data.correlation a b = -(∫ state,
      singleSpinOutcomeValue (data.responses.left a state) *
        singleSpinOutcomeValue (data.responses.left b state) ∂data.distribution)) :
    BellResponseAverageLaws realCorrelationOrder
        (HiddenAverage.probabilityIntegral data.distribution) data.responses ∧
      IsSingleResponseAverage realCorrelationOrder
        (HiddenAverage.probabilityIntegral data.distribution) data.responses data.correlation := by
  refine ⟨integral_average_laws data.distribution normalized data.responses measurableLeft, ?_⟩
  simpa only [IsSingleResponseAverage, HiddenAverage.probabilityIntegral,
    responseProduct, realCorrelationOrder, ← singleSpinOutcomeValue_preserves_generic_encoding] using
    singleResponse

omit [MeasurableSpace HiddenState] in
/-- Binary labels contain exactly the same readout information as the scalar range restriction. -/
theorem scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic (readout : HiddenState → Real) :
    (∃! outcomes : HiddenState → Outcome,
      (fun state => singleSpinOutcomeValue (outcomes state)) = readout) ↔
      ∀ state, readout state = 1 ∨ readout state = -1 := by
  constructor
  · rintro ⟨outcomes, identity, _⟩ state
    rw [← identity]
    exact spin_outcome_is_dichotomic (outcomes state)
  · intro dichotomic
    have available (state : HiddenState) : ∃ outcome, singleSpinOutcomeValue outcome = readout state := by
      rcases dichotomic state with positive | negative
      · exact ⟨.plus, positive.symm⟩
      · exact ⟨.minus, negative.symm⟩
    let outcomes := fun state => Classical.choose (available state)
    have identity : (fun state => singleSpinOutcomeValue (outcomes state)) = readout :=
      funext (fun state => Classical.choose_spec (available state))
    refine ⟨outcomes, identity, ?_⟩
    intro other otherIdentity
    funext state
    have same := congrFun (otherIdentity.trans identity.symm) state
    cases ho : other state <;> cases he : outcomes state
    all_goals norm_num [singleSpinOutcomeValue, ho, he] at same
    all_goals rfl

/-- Equation (13) requires measurability only at this one setting. -/
theorem equal_setting_correlation_iff_opposite_ae_at
    (data : CommonProbabilityLaw Setting HiddenState)
    (normalized : data.Normalized) (setting : Setting)
    (measurableLeft : AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (data.responses.left setting state)) data.distribution)
    (measurableRight : AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (data.responses.right setting state)) data.distribution) :
    data.correlation setting setting = -1 ↔ data.OppositeAlmostEverywhereAt setting := by
  exact ScalarCommonLaw.anticorrelation_iff_opposition data.distribution normalized
    (fun state => singleSpinOutcomeValue (data.responses.left setting state))
    (fun state => singleSpinOutcomeValue (data.responses.right setting state))
    measurableLeft measurableRight
    (fun state => spin_outcome_is_dichotomic (data.responses.left setting state))
    (fun state => spin_outcome_is_dichotomic (data.responses.right setting state))

/-- The all-setting API follows from the selected-setting statement. -/
theorem equal_setting_correlation_iff_opposite_ae
    (data : CommonProbabilityLaw Setting HiddenState)
    (normalized : data.Normalized) (measurable : data.MeasurableResponses) (setting : Setting) :
    data.correlation setting setting = -1 ↔ data.OppositeAlmostEverywhereAt setting :=
  data.equal_setting_correlation_iff_opposite_ae_at normalized setting
    (measurable setting).1 (measurable setting).2

/-- Equation (14) needs opposition only at the selected right setting. -/
theorem correlation_eq_single_response_integral
    (data : CommonProbabilityLaw Setting HiddenState) (a b : Setting)
    (opposite : data.OppositeAlmostEverywhereAt b) :
    data.correlation a b = -(∫ state,
      singleSpinOutcomeValue (data.responses.left a state) *
      singleSpinOutcomeValue (data.responses.left b state) ∂data.distribution) := by
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [opposite] with state h
  rw [h]
  ring

/-- Equation (15) uses left responses at three settings and opposition at only `b,c`. -/
theorem bell_inequality_at
    (data : CommonProbabilityLaw Setting HiddenState)
    (normalized : data.Normalized) (a b c : Setting)
    (measurableA : AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (data.responses.left a state)) data.distribution)
    (measurableB : AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (data.responses.left b state)) data.distribution)
    (measurableC : AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (data.responses.left c state)) data.distribution)
    (oppositeB : data.OppositeAlmostEverywhereAt b)
    (oppositeC : data.OppositeAlmostEverywhereAt c) :
    |data.correlation a b - data.correlation a c| ≤ 1 + data.correlation b c := by
  exact ScalarCommonLaw.three_setting_bound data.distribution normalized
    (fun state => singleSpinOutcomeValue (data.responses.left a state))
    (fun state => singleSpinOutcomeValue (data.responses.left b state))
    (fun state => singleSpinOutcomeValue (data.responses.left c state))
    (fun state => singleSpinOutcomeValue (data.responses.right b state))
    (fun state => singleSpinOutcomeValue (data.responses.right c state))
    ⟨measurableA, measurableB, measurableC⟩
    (fun state => ⟨spin_outcome_is_dichotomic (data.responses.left a state),
      spin_outcome_is_dichotomic (data.responses.left b state),
      spin_outcome_is_dichotomic (data.responses.left c state)⟩) oppositeB oppositeC

/-- The universal inequality is derived, not a prerequisite of the finite contradiction. -/
theorem common_probability_law_satisfies_bell_inequality
    (data : CommonProbabilityLaw Setting HiddenState)
    (normalized : data.Normalized) (measurable : data.MeasurableResponses)
    (anticorrelated : data.PerfectAnticorrelation) :
    ∀ a b c, |data.correlation a b - data.correlation a c| ≤ 1 + data.correlation b c := by
  intro a b c
  exact data.bell_inequality_at normalized a b c (measurable a).1 (measurable b).1 (measurable c).1
    ((data.equal_setting_correlation_iff_opposite_ae normalized measurable b).mp (anticorrelated b))
    ((data.equal_setting_correlation_iff_opposite_ae normalized measurable c).mp (anticorrelated c))

/--
The complete exact contradiction needs five correlations at Bell's three directions.
Neither the right response at `a` nor any response at another direction needs
measurability. Opposition is derived separately at `b,c`, with their own null sets.
The directions are Bell's p. 199 geometry, used to violate equation (15).
-/
theorem five_source_correlations_iff_scalar_readouts
    (data : CommonProbabilityLaw UnitSetting HiddenState) :
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    (data.correlation b b = -1 ∧ data.correlation c c = -1 ∧
      data.correlation a b = singletCorrelation a.val b.val ∧
      data.correlation a c = singletCorrelation a.val c.val ∧
      data.correlation b c = singletCorrelation b.val c.val) ↔
    ((∫ state, singleSpinOutcomeValue (data.responses.left b state) *
        singleSpinOutcomeValue (data.responses.right b state) ∂data.distribution) = -1 ∧
      (∫ state, singleSpinOutcomeValue (data.responses.left c state) *
        singleSpinOutcomeValue (data.responses.right c state) ∂data.distribution) = -1 ∧
      (∫ state, singleSpinOutcomeValue (data.responses.left a state) *
        singleSpinOutcomeValue (data.responses.right b state) ∂data.distribution) = -(Real.sqrt 2 / 2) ∧
      (∫ state, singleSpinOutcomeValue (data.responses.left a state) *
        singleSpinOutcomeValue (data.responses.right c state) ∂data.distribution) = 0 ∧
      (∫ state, singleSpinOutcomeValue (data.responses.left b state) *
        singleSpinOutcomeValue (data.responses.right c state) ∂data.distribution) = -(Real.sqrt 2 / 2)) := by
  dsimp only
  have ab : singletCorrelation bellDirectionA bellDirectionB = -(Real.sqrt 2 / 2) :=
    congrArg (fun value : Real => -value) bell_directions_have_paper_dot_products.2.1
  have ac : singletCorrelation bellDirectionA bellDirectionC = 0 := by
    simp only [singletCorrelation, bell_directions_have_paper_dot_products.1, neg_zero]
  have bc : singletCorrelation bellDirectionB bellDirectionC = -(Real.sqrt 2 / 2) :=
    congrArg (fun value : Real => -value) bell_directions_have_paper_dot_products.2.2
  simp only [correlation, ab, ac, bc]

-- The same complete exact contradiction, now obtained from the primitive scalar specification.
theorem no_common_probability_law_matches_five_singlet_correlations
    (data : CommonProbabilityLaw UnitSetting HiddenState) :
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    data.Normalized →
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.left a state))
      data.distribution →
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.left b state))
      data.distribution →
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.left c state))
      data.distribution →
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.right b state))
      data.distribution →
    AEStronglyMeasurable (fun state => singleSpinOutcomeValue (data.responses.right c state))
      data.distribution →
    ¬(data.correlation b b = -1 ∧ data.correlation c c = -1 ∧
      data.correlation a b = singletCorrelation a.val b.val ∧
      data.correlation a c = singletCorrelation a.val c.val ∧
      data.correlation b c = singletCorrelation b.val c.val) := by
  dsimp only
  intro normalized measurableA measurableB measurableC measurableRightB measurableRightC agreement
  let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
  let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
  let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
  apply ScalarCommonLaw.no_common_dichotomic_law_matches_five_correlations data.distribution
    (fun state => singleSpinOutcomeValue (data.responses.left a state))
    (fun state => singleSpinOutcomeValue (data.responses.left b state))
    (fun state => singleSpinOutcomeValue (data.responses.left c state))
    (fun state => singleSpinOutcomeValue (data.responses.right b state))
    (fun state => singleSpinOutcomeValue (data.responses.right c state))
    normalized ⟨measurableA, measurableB, measurableC, measurableRightB, measurableRightC⟩
    (fun state => ⟨spin_outcome_is_dichotomic (data.responses.left a state),
      spin_outcome_is_dichotomic (data.responses.left b state),
      spin_outcome_is_dichotomic (data.responses.left c state),
      spin_outcome_is_dichotomic (data.responses.right b state),
      spin_outcome_is_dichotomic (data.responses.right c state)⟩)
  exact data.five_source_correlations_iff_scalar_readouts.mp agreement

/-- The exact argument's physical reading (p. 196 and section VI): with one
setting-independent law, the five singlet correlations force a deterministic
response to depend on the distant setting. Only five actually used readouts
need measurability. The conclusion is fixed-hidden-state dependence, not an
operational signal, an influence speed, or Lorentz noninvariance. -/
theorem five_singlet_correlations_require_distant_setting_dependence
    (distribution : Measure HiddenState) (responses : BipartiteResponses UnitSetting HiddenState) :
    let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
    let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
    let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
    distribution Set.univ = 1 →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left a b h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left b b h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.left c c h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right b b h)) distribution →
    AEStronglyMeasurable (fun h => singleSpinOutcomeValue (responses.right c c h)) distribution →
    ((∫ h, singleSpinOutcomeValue (responses.left b b h) *
        singleSpinOutcomeValue (responses.right b b h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left c c h) *
        singleSpinOutcomeValue (responses.right c c h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left a b h) *
        singleSpinOutcomeValue (responses.right a b h) ∂distribution) = -(a.val.dot b.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left a c h) *
        singleSpinOutcomeValue (responses.right a c h) ∂distribution) = -(a.val.dot c.val) ∧
      (∫ h, singleSpinOutcomeValue (responses.left b c h) *
        singleSpinOutcomeValue (responses.right b c h) ∂distribution) = -(b.val.dot c.val)) →
    (∃ own firstRemote secondRemote h,
      responses.left own firstRemote h ≠ responses.left own secondRemote h) ∨
    (∃ firstRemote secondRemote own h,
      responses.right firstRemote own h ≠ responses.right secondRemote own h) := by
  dsimp only
  intro normalized measurableA measurableB measurableC measurableRightB measurableRightC agreement
  let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
  let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
  let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
  have scalarAgreement :
      (∫ h, singleSpinOutcomeValue (responses.left b b h) *
        singleSpinOutcomeValue (responses.right b b h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left c c h) *
        singleSpinOutcomeValue (responses.right c c h) ∂distribution) = -1 ∧
      (∫ h, singleSpinOutcomeValue (responses.left a b h) *
        singleSpinOutcomeValue (responses.right a b h) ∂distribution) = -(Real.sqrt 2 / 2) ∧
      (∫ h, singleSpinOutcomeValue (responses.left a c h) *
        singleSpinOutcomeValue (responses.right a c h) ∂distribution) = 0 ∧
      (∫ h, singleSpinOutcomeValue (responses.left b c h) *
        singleSpinOutcomeValue (responses.right b c h) ∂distribution) = -(Real.sqrt 2 / 2) := by
    refine ⟨agreement.1, agreement.2.1, ?_, ?_, ?_⟩
    · exact agreement.2.2.1.trans
        (congrArg (fun value : Real => -value) bell_directions_have_paper_dot_products.2.1)
    · simpa only [bell_directions_have_paper_dot_products.1, neg_zero] using agreement.2.2.2.1
    · exact agreement.2.2.2.2.trans
        (congrArg (fun value : Real => -value) bell_directions_have_paper_dot_products.2.2)
  have dependence := ScalarCommonLaw.five_correlations_require_distant_setting_dependence distribution
    (fun own remote h => singleSpinOutcomeValue (responses.left own remote h))
    (fun remote own h => singleSpinOutcomeValue (responses.right remote own h)) a b c
    normalized ⟨measurableA, measurableB, measurableC, measurableRightB, measurableRightC⟩
    (fun own remote h => ⟨spin_outcome_is_dichotomic (responses.left own remote h),
      spin_outcome_is_dichotomic (responses.right own remote h)⟩) scalarAgreement
  rcases dependence with ⟨own, first, second, h, changes⟩ | ⟨first, second, own, h, changes⟩
  · exact Or.inl ⟨own, first, second, h, fun same => changes (congrArg singleSpinOutcomeValue same)⟩
  · exact Or.inr ⟨first, second, own, h, fun same => changes (congrArg singleSpinOutcomeValue same)⟩

-- Full unit-direction agreement supplies the five forbidden correlations; nonunit vectors are excluded.
theorem no_common_probability_law_reproduces_singlet
    (data : CommonProbabilityLaw UnitSetting HiddenState)
    (normalized : data.Normalized) (measurable : data.MeasurableResponses) :
    ¬data.ReproducesSinglet := by
  intro agreement
  let a : UnitSetting := ⟨bellDirectionA, bell_directions_are_unit.1⟩
  let b : UnitSetting := ⟨bellDirectionB, bell_directions_are_unit.2.1⟩
  let c : UnitSetting := ⟨bellDirectionC, bell_directions_are_unit.2.2⟩
  apply data.no_common_probability_law_matches_five_singlet_correlations normalized
    (measurable a).1 (measurable b).1 (measurable c).1 (measurable b).2 (measurable c).2
  have equalSetting (setting : UnitSetting) : data.correlation setting setting = -1 := by
    rw [agreement]
    change -(setting.val.normSquared) = -1
    rw [setting.property]
  exact ⟨equalSetting b, equalSetting c, agreement a b, agreement a c, agreement b c⟩

theorem no_common_probability_law_reproduces_actual_singlet_density_matrix
    (data : CommonProbabilityLaw UnitSetting HiddenState)
    (normalized : data.Normalized) (measurable : data.MeasurableResponses) :
    ¬(∀ a b, data.correlation a b =
      FiniteSpinPair.correlation PhysicsLogic.Framework.FiniteQuantumState.singlet a.val b.val) := by
  intro agreement
  apply data.no_common_probability_law_reproduces_singlet normalized measurable
  intro a b
  rw [agreement a b, FiniteSpinPair.actual_singlet_correlation_is_equation_three]

/- The two representations are related by constructing their actual readouts,
not by invoking their eventual impossibility. The right side has no project predicates. -/
theorem common_law_exists_iff_explicit_local_spin_readouts :
    (∃ data : CommonProbabilityLaw UnitSetting HiddenState,
      data.Normalized ∧ data.MeasurableResponses ∧ data.ReproducesSinglet) ↔
    ∃ distribution : Measure HiddenState,
      ∃ left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} →
          HiddenState → Real,
        distribution Set.univ = 1 ∧
        (∀ setting, AEStronglyMeasurable (left setting) distribution ∧
          AEStronglyMeasurable (right setting) distribution) ∧
        (∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
          (right setting state = 1 ∨ right setting state = -1)) ∧
        ∀ a b, (∫ state, left a state * right b state ∂distribution) =
          -(∑ i, a.val i * b.val i) := by
  classical
  let fromCoordinates :
      {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} → UnitSetting :=
    fun setting => ⟨⟨setting.val 0, setting.val 1, setting.val 2⟩, by
      simpa [SpinDirection.IsUnit, SpinDirection.normSquared, SpinDirection.dot,
        Fin.sum_univ_three] using setting.property⟩
  let toCoordinates : UnitSetting →
      {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} :=
    fun setting => ⟨![setting.val.x, setting.val.y, setting.val.z], by
      simpa [SpinDirection.IsUnit, SpinDirection.normSquared, SpinDirection.dot,
        Fin.sum_univ_three] using setting.property⟩
  constructor
  · rintro ⟨data, normalized, measurable, agreement⟩
    refine ⟨data.distribution,
      (fun setting state => singleSpinOutcomeValue (data.responses.left (fromCoordinates setting) state)),
      (fun setting state => singleSpinOutcomeValue (data.responses.right (fromCoordinates setting) state)),
      normalized, ?_, ?_, ?_⟩
    · exact fun setting => measurable (fromCoordinates setting)
    · exact fun setting state =>
        ⟨spin_outcome_is_dichotomic (data.responses.left (fromCoordinates setting) state),
          spin_outcome_is_dichotomic (data.responses.right (fromCoordinates setting) state)⟩
    · intro a b
      simpa [correlation, singletCorrelation, SpinDirection.dot, fromCoordinates,
        Fin.sum_univ_three] using agreement (fromCoordinates a) (fromCoordinates b)
  · rintro ⟨distribution, left, right, normalized, measurable, binary, agreement⟩
    have leftExists (setting : UnitSetting) : ∃ outcomes : HiddenState → Outcome,
        (fun state => singleSpinOutcomeValue (outcomes state)) = left (toCoordinates setting) :=
      ((scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic
        (left (toCoordinates setting))).mpr
          (fun state => (binary (toCoordinates setting) state).1)).exists
    have rightExists (setting : UnitSetting) : ∃ outcomes : HiddenState → Outcome,
        (fun state => singleSpinOutcomeValue (outcomes state)) = right (toCoordinates setting) :=
      ((scalar_readout_is_uniquely_outcome_encoded_iff_dichotomic
        (right (toCoordinates setting))).mpr
          (fun state => (binary (toCoordinates setting) state).2)).exists
    let leftOutcomes := fun setting => Classical.choose (leftExists setting)
    let rightOutcomes := fun setting => Classical.choose (rightExists setting)
    have leftValues (setting : UnitSetting) :
        (fun state => singleSpinOutcomeValue (leftOutcomes setting state)) =
          left (toCoordinates setting) := Classical.choose_spec (leftExists setting)
    have rightValues (setting : UnitSetting) :
        (fun state => singleSpinOutcomeValue (rightOutcomes setting state)) =
          right (toCoordinates setting) := Classical.choose_spec (rightExists setting)
    let data : CommonProbabilityLaw UnitSetting HiddenState :=
      ⟨distribution, ⟨leftOutcomes, rightOutcomes⟩⟩
    refine ⟨data, normalized, ?_, ?_⟩
    · intro setting
      change AEStronglyMeasurable (fun state => singleSpinOutcomeValue (leftOutcomes setting state))
        distribution ∧ AEStronglyMeasurable
          (fun state => singleSpinOutcomeValue (rightOutcomes setting state)) distribution
      rw [leftValues setting, rightValues setting]
      exact measurable (toCoordinates setting)
    · intro a b
      change (∫ state, singleSpinOutcomeValue (leftOutcomes a state) *
        singleSpinOutcomeValue (rightOutcomes b state) ∂distribution) = singletCorrelation a.val b.val
      have products : (fun state => singleSpinOutcomeValue (leftOutcomes a state) *
          singleSpinOutcomeValue (rightOutcomes b state)) =
          (fun state => left (toCoordinates a) state * right (toCoordinates b) state) := by
        funext state
        rw [congrFun (leftValues a) state, congrFun (rightValues b) state]
      rw [products]
      simpa [toCoordinates, singletCorrelation, SpinDirection.dot, Fin.sum_univ_three] using
        agreement (toCoordinates a) (toCoordinates b)

/-- Bell's complete exact exclusion with its physical conditions exposed using
standard mathematical objects: unit magnet directions, two local binary spin
readouts, and one normalized law independent of the settings. It excludes the
singlet correlations, not a claim about signalling, influence speed or frames. -/
theorem no_normalized_local_binary_spin_integral_model
    (distribution : Measure HiddenState)
    (left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} →
      HiddenState → Real)
    (normalized : distribution Set.univ = 1)
    (measurable : ∀ setting, AEStronglyMeasurable (left setting) distribution ∧
      AEStronglyMeasurable (right setting) distribution)
    (binary : ∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
      (right setting state = 1 ∨ right setting state = -1)) :
    ¬∀ a b, (∫ state, left a state * right b state ∂distribution) =
      -(∑ i, a.val i * b.val i) := by
  intro agreement
  obtain ⟨data, normalizedData, measurableData, reproduces⟩ :=
    common_law_exists_iff_explicit_local_spin_readouts.mpr
      ⟨distribution, left, right, normalized, measurable, binary, agreement⟩
  exact data.no_common_probability_law_reproduces_singlet normalizedData measurableData reproduces

/-- Full singlet joint statistics imply the forbidden correlation; the converse
requires the two zero marginal means exposed in the scalar characterization. -/
theorem no_normalized_local_binary_spin_joint_model
    (distribution : Measure HiddenState)
    (left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} →
      HiddenState → Real)
    (normalized : distribution Set.univ = 1)
    (measurable : ∀ setting, AEStronglyMeasurable (left setting) distribution ∧
      AEStronglyMeasurable (right setting) distribution)
    (binary : ∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
      (right setting state = 1 ∨ right setting state = -1)) :
    ¬∀ a b, ∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      distribution.real {state | left a state = r ∧ right b state = s} =
        (1 - r * s * (∑ i, a.val i * b.val i)) / 4 := by
  intro joint
  apply no_normalized_local_binary_spin_integral_model distribution left right
    normalized measurable binary
  intro a b
  have moments :=
    (ScalarCommonLaw.unbiased_binary_joint_law_iff_marginals_and_correlation
      distribution normalized (left a) (right b) (measurable a).1 (measurable b).2
      (fun state => (binary a state).1) (fun state => (binary b state).2)
      (-(∑ i, a.val i * b.val i))).mp
        (by simpa only [mul_neg, sub_eq_add_neg] using joint a b)
  exact moments.2.2

end CommonProbabilityLaw

namespace BellFramework

variable {HiddenState : Type v} [MeasurableSpace HiddenState]
  {Model : Type w} {Error : Type y}

/--
Interpret the exact common-law argument by actual real spin readouts and one
measure without a setting argument. The template's response data are retained.
Its approximation, single-particle, experiment and spacetime semantics are
unchanged, not claimed to be instantiated by this exact-argument adapter.
Measurability belongs to the domains of the represented averages, not to all
hidden-state functions. No normalization proof is stored in the data.
-/
def withCommonProbabilityLaw
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error :=
  { template with
    order := realCorrelationOrder
    modelCorrelation := fun model a b => ∫ state,
      singleSpinOutcomeValue ((template.bipartiteResponses model).left a b state) *
        singleSpinOutcomeValue ((template.bipartiteResponses model).right a b state) ∂distribution
    quantumCorrelation := fun a b => singletCorrelation a.val b.val
    settingDotProduct := fun a b => a.val.dot b.val
    correlationIsPerfectlyAnticorrelatedAtEqualSettings := fun correlation =>
      ∀ setting, correlation setting setting = -1
    hiddenStateDistributionIsNormalized := fun _ => distribution Set.univ = 1
    correlationIsAverageOfResponses := fun responses correlation =>
      (∀ setting,
        AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.left setting state))
            distribution ∧
          AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.right setting state))
            distribution) ∧
        ∀ a b, correlation a b = ∫ state,
          singleSpinOutcomeValue (responses.left a state) *
            singleSpinOutcomeValue (responses.right b state) ∂distribution
    correlationIsAverageOfBipartiteResponses := fun responses correlation =>
      (∀ a b,
        AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.left a b state))
            distribution ∧
          AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.right a b state))
            distribution) ∧
        ∀ a b, correlation a b = ∫ state,
          singleSpinOutcomeValue (responses.left a b state) *
            singleSpinOutcomeValue (responses.right a b state) ∂distribution
    responsesAreOppositeAlmostEverywhere := fun responses =>
      ∀ setting, ∀ᵐ state ∂distribution,
        singleSpinOutcomeValue (responses.left setting state) =
          -singleSpinOutcomeValue (responses.right setting state)
    correlationHasSingleResponseForm := fun responses correlation =>
      (∀ setting,
        AEStronglyMeasurable (fun state => singleSpinOutcomeValue (responses.left setting state))
          distribution) ∧
        ∀ a b, correlation a b = -(∫ state,
          singleSpinOutcomeValue (responses.left a state) *
            singleSpinOutcomeValue (responses.left b state) ∂distribution) }

/-- Unit directions and equation (3) give the same-setting minimum. -/
theorem common_law_singlet_formula_gives_perfect_anticorrelation
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    (template.withCommonProbabilityLaw distribution).SingletFormulaGivesPerfectAnticorrelation := by
  intro _formula setting
  change -(setting.val.normSquared) = -1
  rw [setting.property]

/-- Equation (13) is derived from positivity, normalization and the two bounded readouts. -/
theorem common_law_perfect_anticorrelation_forces_opposition
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    (template.withCommonProbabilityLaw distribution).PerfectAnticorrelationForcesOppositeResponses := by
  intro model responses normalized _factorizes average perfect setting
  let data : CommonProbabilityLaw CommonProbabilityLaw.UnitSetting HiddenState :=
    ⟨distribution, responses⟩
  apply (data.equal_setting_correlation_iff_opposite_ae_at normalized setting
    (average.1 setting).1 (average.1 setting).2).mp
  exact (average.2 setting setting).symm.trans (perfect setting)

/-- Equation (14) follows on each setting's own almost-everywhere opposition set. -/
theorem common_law_opposition_gives_single_response_form
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    (template.withCommonProbabilityLaw distribution).OppositeResponsesGiveSingleResponseForm := by
  intro model responses average opposite
  refine ⟨fun setting => (average.1 setting).1, ?_⟩
  intro a b
  let data : CommonProbabilityLaw CommonProbabilityLaw.UnitSetting HiddenState :=
    ⟨distribution, responses⟩
  exact (average.2 a b).trans (data.correlation_eq_single_response_integral a b (opposite b))

/-- The actual integral supplies the required restricted-domain average, not an opaque bridge. -/
theorem common_law_single_response_form_has_average_representation
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) (normalized : distribution Set.univ = 1) :
    (template.withCommonProbabilityLaw distribution).SingleResponseFormHasAverageRepresentation := by
  intro responses correlation singleForm
  refine ⟨HiddenAverage.probabilityIntegral distribution,
    CommonProbabilityLaw.integral_average_laws distribution normalized responses singleForm.1, ?_⟩
  simpa only [IsSingleResponseAverage, HiddenAverage.probabilityIntegral,
    responseProduct, realCorrelationOrder, ← singleSpinOutcomeValue_preserves_generic_encoding] using
    singleForm.2

/-- Bell's three actual unit directions violate equation (15). -/
theorem common_law_singlet_violation_calculation
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    (template.withCommonProbabilityLaw distribution).QuantumSingletViolationCalculation := by
  intro _formula
  exact ⟨⟨bellDirectionA, bell_directions_are_unit.1⟩,
    ⟨bellDirectionB, bell_directions_are_unit.2.1⟩,
    ⟨bellDirectionC, bell_directions_are_unit.2.2⟩,
    singlet_correlation_violates_at_bell_directions⟩

/-- Local factorization converts the very same bipartite integral into equation (2). -/
theorem common_law_factorization_converts_bipartite_average
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) :
    (template.withCommonProbabilityLaw distribution).FactorizedBipartiteAverageGivesLocalCorrelation := by
  rintro model ⟨responses, factorizes⟩ average
  refine ⟨responses, factorizes, ?_, ?_⟩
  · intro setting
    have measurable := average.1 setting setting
    simpa only [fun state => (factorizes setting setting state).1,
      fun state => (factorizes setting setting state).2] using measurable
  · intro a b
    simpa only [fun state => (factorizes a b state).1,
      fun state => (factorizes a b state).2] using average.2 a b

/-- Measurability is the only extra domain input for the canonical bipartite integral. -/
theorem common_law_bipartite_correlation_definition
    (template : BellFramework CommonProbabilityLaw.UnitSetting HiddenState Model Real Error)
    (distribution : Measure HiddenState) (model : Model)
    (measurable : ∀ a b,
      AEStronglyMeasurable (fun state =>
        singleSpinOutcomeValue ((template.bipartiteResponses model).left a b state)) distribution ∧
      AEStronglyMeasurable (fun state =>
        singleSpinOutcomeValue ((template.bipartiteResponses model).right a b state)) distribution) :
    (template.withCommonProbabilityLaw distribution).BipartiteCorrelationDefinitionPrinciple model := by
  intro _dichotomic _normalized
  exact ⟨measurable, fun a b => rfl⟩

end BellFramework

namespace FiniteSpinPair

open Matrix PhysicsLogic.Framework.FiniteQuantumState
open scoped Kronecker

set_option backward.isDefEq.respectTransparency false

/-- The actual singlet has zero single-wing spin means in every direction. -/
theorem actual_singlet_single_spin_means_are_zero (direction : SpinDirection) :
    expectation singlet (observable direction ⊗ₖ (1 : Operator QubitBasis)) = 0 ∧
      expectation singlet ((1 : Operator QubitBasis) ⊗ₖ observable direction) = 0 := by
  constructor <;>
    norm_num [expectation, observable, spinObservable, pauliX, pauliY, pauliZ,
      singlet, outer, singletVector, tensorKet, ketZero, ketOne, Matrix.trace,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.real_smul, Complex.mul_re, Complex.mul_im]

/-- The target four probabilities are the Born traces of the explicitly written
unit-direction binary spin operators, not freely assigned correlation labels. -/
theorem actual_singlet_binary_spin_probabilities
    (left right : CommonProbabilityLaw.UnitSetting) (r s : Outcome) :
    expectation singlet
      (((1 / 2 : Real) • ((1 : Operator QubitBasis) +
        singleSpinOutcomeValue r • observable left.val)) ⊗ₖ
       ((1 / 2 : Real) • ((1 : Operator QubitBasis) +
        singleSpinOutcomeValue s • observable right.val))) =
      (1 - singleSpinOutcomeValue r * singleSpinOutcomeValue s * left.val.dot right.val) / 4 := by
  cases r <;> cases s <;>
    norm_num [expectation, observable, spinObservable, pauliX, pauliY, pauliZ,
      singlet, outer, singletVector, tensorKet, ketZero, ketOne, Matrix.trace,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      singleSpinOutcomeValue, SpinDirection.dot] <;> ring

end FiniteSpinPair
end PhysicsLogic.Papers.Bell1964
