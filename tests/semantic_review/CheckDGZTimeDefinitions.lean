import PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open MeasureTheory PhysicsLogic.Papers.DurrGoldsteinZanghi1992
open scoped BigOperators ENNReal
variable {C E T : Type} [MeasurableSpace C] [MeasurableSpace E]

example (d : EmpiricalAgreementData C E) (p : Fin d.testCount) (q : C) :
    d.empiricalMean p q = (∑ j, d.test p (d.sample j q)) / d.sampleCount := rfl
example (d : EmpiricalAgreementData C E) (y : E) (p : Fin d.testCount) :
    d.referenceMean y p = ∫ x, d.test p x ∂d.referenceLaw y := rfl
example (d : EmpiricalAgreementData C E) (y : E) (q : C) :
    d.AgreementAt y q ↔ ∀ p, |d.empiricalMean p q - d.referenceMean y p| ≤ d.tolerance := Iff.rfl
example (d : EmpiricalAgreementData C E) (y : E) :
    d.disagreementSet y = {q | ¬d.AgreementAt y q} := rfl
example (d : EmpiricalAgreementData C E) (y : E) (p : Fin d.testCount) :
    d.probeFailureSet y p = {q | d.tolerance < |d.empiricalMean p q - d.referenceMean y p|} := rfl
example (d : EmpiricalAgreementData C E) (y : E) :
    d.conditionalFailure y = (d.conditionedLaw y (d.disagreementSet y)).toReal := rfl
example (d : EmpiricalAgreementData C E) :
    d.unconditionalFailure = (d.initialLaw {q | ¬d.AgreementAt (d.environmentOf q) q}).toReal := rfl
example (d : EmpiricalAgreementData C E) : d.SamplingDomain ↔
    0 < d.sampleCount ∧ 0 < d.testCount ∧ 0 < d.tolerance ∧
      (∀ j, Measurable (d.sample j)) ∧ (∀ p, Measurable (d.test p)) ∧
        ∀ p, ∃ b : Real, ∀ q, |d.test p q| ≤ b := Iff.rfl
example (d : EmpiricalAgreementData C E) (y : E) : d.ConditionedDomainAt y ↔
    IsProbabilityMeasure (d.conditionedLaw y) ∧ IsProbabilityMeasure (d.referenceLaw y) ∧
      d.conditionedLaw y {q | d.environmentOf q ≠ y} = 0 ∧
        ∀ p, Integrable (d.test p) (d.referenceLaw y) := Iff.rfl
example (d : EmpiricalAgreementData C E) : d.ProbabilityDomain ↔
    IsProbabilityMeasure d.initialLaw ∧ IsProbabilityMeasure d.environmentLaw ∧
      Measurable d.environmentOf ∧ d.environmentLaw = d.initialLaw.map d.environmentOf ∧
        (∀ᵐ y ∂d.environmentLaw, d.admissibleEnvironment y) ∧
          ∀ y, d.admissibleEnvironment y → d.ConditionedDomainAt y := Iff.rfl
example (d : EmpiricalAgreementData C E) : d.BudgetDomain ↔
    0 ≤ d.totalBudget ∧ d.totalBudget < 1 ∧
      ∀ y, d.admissibleEnvironment y →
        (∀ p, 0 ≤ d.failureBudget y p) ∧ (∑ p, d.failureBudget y p) ≤ d.totalBudget := Iff.rfl
example (d : EmpiricalAgreementData C E) : d.JointFailureBounds ↔
    ∀ y, d.admissibleEnvironment y → d.conditionedLaw y (d.disagreementSet y) ≤
      ENNReal.ofReal (∑ p, d.failureBudget y p) := Iff.rfl
example (d : EmpiricalAgreementData C E) : d.AgreementDisintegration ↔
    Integrable d.conditionalFailure d.environmentLaw ∧
      d.unconditionalFailure = ∫ y, d.conditionalFailure y ∂d.environmentLaw := Iff.rfl
example (d : EmpiricalAgreementData C E) : d.NonvacuousConditionedAgreement ↔
    d.SamplingDomain ∧ d.ProbabilityDomain ∧ d.BudgetDomain ∧
      (∃ y, d.admissibleEnvironment y) ∧ d.JointFailureBounds := Iff.rfl

example (d : TimeAgreementData C E T) (i : Fin d.timeCount) : d.disagreementAt i =
    {q | ¬(d.testsAt (d.timeAt i)).AgreementAt ((d.testsAt (d.timeAt i)).environmentOf q) q} := rfl
example (d : TimeAgreementData C E T) : d.CommonInitialLaw ↔
    ∀ i, (d.testsAt (d.timeAt i)).initialLaw = d.initialLaw := Iff.rfl
example (d : TimeAgreementData C E T) : d.Domain ↔
    0 < d.timeCount ∧ IsProbabilityMeasure d.initialLaw ∧ d.CommonInitialLaw ∧
      ∀ i, MeasurableSet (d.disagreementAt i) := Iff.rfl
example (d : TimeAgreementData C E T) : d.PerTimeInputs ↔
    ∀ i, (d.testsAt (d.timeAt i)).NonvacuousConditionedAgreement ∧
      (d.testsAt (d.timeAt i)).AgreementDisintegration := Iff.rfl
example (d : TimeAgreementData C E T) : d.TimewiseFailureBounds ↔
    ∀ i, d.initialLaw (d.disagreementAt i) ≤ ENNReal.ofReal (d.testsAt (d.timeAt i)).totalBudget := Iff.rfl
example (d : TimeAgreementData C E T) : d.summedBudget =
    ∑ i, ENNReal.ofReal (d.testsAt (d.timeAt i)).totalBudget := rfl
example (d : TimeAgreementData C E T) : d.anyDisagreement =
    {q | ∃ i, q ∈ d.disagreementAt i} := rfl
example (d : TimeAgreementData C E T) (q : C) : d.disagreementFraction q =
    (∑ i, (d.disagreementAt i).indicator (fun _ => (1 : ENNReal)) q) / d.timeCount := rfl
example (d : TimeAgreementData C E T) : d.averageBudget = d.summedBudget / d.timeCount := rfl
example (d : TimeAgreementData C E T) : d.JointFailureBound ↔
    d.initialLaw d.anyDisagreement ≤ d.summedBudget := Iff.rfl
example (d : TimeAgreementData C E T) : d.MostTimesFailureBounds ↔
    ∀ r : ENNReal, r ≠ 0 → r ≠ ⊤ →
      d.initialLaw {q | r ≤ d.disagreementFraction q} ≤ d.averageBudget / r := Iff.rfl
example (d : TimeAgreementData C E T) (initial : Measure C) (reference : T → E → Measure C) :
    d.SourceDomainAt initial reference ↔ d.Domain ∧ d.initialLaw = initial ∧
      ∀ i y, (d.testsAt (d.timeAt i)).admissibleEnvironment y →
        (d.testsAt (d.timeAt i)).referenceLaw y = reference (d.timeAt i) y := Iff.rfl
example (d : TimeAgreementData C E T) (initial : Measure C) (reference : T → E → Measure C) :
    d.SourceResultAt initial reference ↔ d.SourceDomainAt initial reference ∧
      d.TimewiseFailureBounds ∧ d.JointFailureBound ∧ d.MostTimesFailureBounds := Iff.rfl
