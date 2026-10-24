import PhysicsLogic.Framework.LinearRelativeStateMeasurement

set_option autoImplicit false
open PhysicsLogic.Framework.CoherentRecordMeasurement
open PhysicsLogic.Philosophy.Measurement

variable {Outcome : Type} [Fintype Outcome] [DecidableEq Outcome]

example (process : Process Outcome) : (Outcome -> Complex) →ₗ[Complex] JointState Outcome :=
  process.measurement
example (process : Process Outcome) : JointState Outcome →ₗ[Complex] ComparedState Outcome :=
  process.communication

example (amplitude : Outcome -> Complex) :
    diagonalState amplitude = fun pair => if pair.1 = pair.2 then amplitude pair.1 else 0 := rfl
example (state : JointState Outcome) :
    communicatedState state = fun triple => if triple.2.1 = triple.2.2 then state (triple.1, triple.2.1) else 0 := rfl
example (state : JointState Outcome) :
    correlationProjector state = fun pair => if pair.1 = pair.2 then state pair else 0 := rfl
example (state : JointState Outcome) (outcome : Outcome) :
    outcomeComponent state outcome = fun pair => if pair.1 = outcome then state pair else 0 := rfl
example (state : JointState Outcome) : HasCertainCorrelation state ↔
    (∃ pair, state pair ≠ 0) ∧ correlationProjector state = state := Iff.rfl
example (state : JointState Outcome) (outcome : Outcome) : HasCertainOutcome state outcome ↔
    (∃ pair, state pair ≠ 0) ∧ ∀ pair, state pair ≠ 0 -> pair.1 = outcome := Iff.rfl
example (amplitude : Outcome -> Complex) : squaredNorm amplitude =
    ∑ outcome, Complex.normSq (amplitude outcome) := rfl

example (process : Process Outcome) : process.measuredState =
    process.measurement process.inputAmplitude := rfl
example (process : Process Outcome) : process.comparedState =
    process.communication (process.measurement process.inputAmplitude) := rfl
example (process : Process Outcome) : process.NormalizedInput ↔
    (∑ outcome, Complex.normSq (process.inputAmplitude outcome)) = 1 := Iff.rfl
example (process : Process Outcome) : process.MeasurementCalibration ↔
    ∀ outcome, process.measurement (Pi.single outcome 1) = Pi.single (outcome, outcome) 1 := Iff.rfl
example (process : Process Outcome) : process.CommunicationCalibration ↔
    ∀ first second, process.communication (Pi.single (first, second) 1) =
      Pi.single (first, second, second) 1 := Iff.rfl
example (process : Process Outcome) : process.MeasurementInputs ↔
    process.NormalizedInput ∧ process.MeasurementCalibration := Iff.rfl
example (process : Process Outcome) : process.ComparisonInputs ↔
    process.NormalizedInput ∧ process.MeasurementCalibration ∧ process.CommunicationCalibration := by
  exact and_assoc

example (process : Process Outcome) : process.toRecordAccessContext =
    (⟨fun configuration => process.comparedState configuration ≠ 0,
      fun observer configuration => if observer then configuration.2.2 else configuration.2.1,
      Prod.fst⟩ : RecordAccessContext (Outcome × Outcome × Outcome) Bool Outcome Outcome) := rfl
example (process : Process Outcome) : process.toCorrelationAccessContext =
    (⟨fun configuration => process.measuredState configuration ≠ 0,
      fun observer configuration => if observer then Sum.inl (decide (configuration.1 = configuration.2))
        else Sum.inr configuration.2,
      Prod.fst⟩ : RecordAccessContext (Outcome × Outcome) Bool (Bool ⊕ Outcome) Outcome) := rfl
example (process : Process Outcome) (outcome : Outcome) : process.HasCertainComparedOutcome outcome ↔
    (∃ configuration, process.comparedState configuration ≠ 0) ∧
      ∀ configuration, process.comparedState configuration ≠ 0 -> configuration.1 = outcome := Iff.rfl
example (process : Process Outcome) : process.NonvacuousRecordComparisonAt ↔
    process.toRecordAccessContext.NonvacuousRecordAgreementAt false true ∧
      ∀ configuration, process.comparedState configuration ≠ 0 ->
        process.toRecordAccessContext.RecordDeterminesValueAt true configuration.2.2 configuration.1 := Iff.rfl
