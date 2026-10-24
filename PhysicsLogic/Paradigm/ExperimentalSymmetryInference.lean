import PhysicsLogic.Paradigm.ExperimentalInference
import PhysicsLogic.Philosophy.Symmetry

/-!
# Controlled Experimental Symmetry Falsification

A controlled experimental detection does not by itself identify a broken
symmetry. The selected physical transformation, its action on admissible
configurations, and the equality predicted by law invariance must all be
supplied explicitly. This neutral inference pattern was extracted only after
independent use by the Wu et al. and Garwin-Lederman-Weinrich 1957 parity
experiments.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ExperimentalSymmetryInference

open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Philosophy.Symmetry

universe
  uExperiment uCalibration uControl uRecord uReadout uControlResult
  uAlternative uPhenomenon uTransformation uLaw uState uObservable uValue
  uRegime

variable
  {Experiment : Type uExperiment} {Calibration : Type uCalibration}
  {Control : Type uControl} {Record : Type uRecord}
  {Readout : Type uReadout} {ControlResult : Type uControlResult}
  {Alternative : Type uAlternative} {Phenomenon : Type uPhenomenon}
  {Transformation : Type uTransformation} {Law : Type uLaw}
  {State : Type uState} {Observable : Type uObservable}
  {Value : Type uValue} {Regime : Type uRegime}

/--
The selected transformation relates two admissible configurations, and law
invariance would force their selected observable values to agree.
-/
def InvariantLawPredictsEqualSelectedValuesAt
    (symmetry :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation)
    (observable : Observable) (initial transformed : State)
    (regime : Regime) : Prop :=
  symmetry.stateTransformsTo transformation initial transformed ∧
    symmetry.physicallyAdmissible initial regime ∧
      symmetry.physicallyAdmissible transformed regime ∧
        (symmetry.lawInvariantUnder law transformation ->
          symmetry.observableValue observable initial =
            symmetry.observableValue observable transformed)

/--
Paper-local interpretation of the complete controlled detection as a
distinction between the two selected observable values.
-/
def ControlledDetectionDistinguishesSelectedValuesAt
    (experimental :
      ExperimentalInferenceContext
        Experiment Calibration Control Record Readout ControlResult
          Alternative Phenomenon Regime)
    (symmetry :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (observable : Observable)
    (initial transformed : State) (regime : Regime) : Prop :=
  experimental.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime ->
    symmetry.observableValue observable initial ≠
      symmetry.observableValue observable transformed

/--
The complete neutral result retains the experiment, invariant prediction,
observed distinction, and explicit-breaking conclusion.
-/
def ControlledSymmetryFalsificationAt
    (experimental :
      ExperimentalInferenceContext
        Experiment Calibration Control Record Readout ControlResult
          Alternative Phenomenon Regime)
    (symmetry :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (law : Law)
    (transformation : Transformation) (observable : Observable)
    (initial transformed : State) (regime : Regime) : Prop :=
  experimental.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime ∧
    InvariantLawPredictsEqualSelectedValuesAt
      symmetry law transformation observable initial transformed regime ∧
    symmetry.observableValue observable initial ≠
      symmetry.observableValue observable transformed ∧
    symmetry.ExplicitlyBroken law transformation

theorem controlled_distinction_refutes_invariant_physical_symmetry
    (experimental :
      ExperimentalInferenceContext
        Experiment Calibration Control Record Readout ControlResult
          Alternative Phenomenon Regime)
    (symmetry :
      PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (law : Law)
    (transformation : Transformation) (observable : Observable)
    (initial transformed : State) (regime : Regime)
    (established : experimental.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime)
    (physical : symmetry.physicalTransformation transformation)
    (prediction : InvariantLawPredictsEqualSelectedValuesAt
      symmetry law transformation observable initial transformed regime)
    (distinction : ControlledDetectionDistinguishesSelectedValuesAt
      experimental symmetry selected experiment calibration record readout
        phenomenon observable initial transformed regime) :
    ControlledSymmetryFalsificationAt
      experimental symmetry selected experiment calibration record readout
        phenomenon law transformation observable initial transformed
          regime := by
  rcases prediction with
    ⟨transforms, initialAdmissible, transformedAdmissible,
      invariantPrediction⟩
  have unequal := distinction established
  have notInvariant :
      ¬symmetry.lawInvariantUnder law transformation := by
    intro invariant
    exact unequal (invariantPrediction invariant)
  exact
    ⟨established,
      ⟨transforms, initialAdmissible, transformedAdmissible,
        invariantPrediction⟩,
      unequal, physical, notInvariant⟩

namespace Countermodels

inductive TestState where
  | initial
  | transformed
  | control
deriving DecidableEq

inductive TestTransformation where
  | physical
  | nonphysical
  | control
deriving DecidableEq

inductive TestLaw where
  | selected
  | control
deriving DecidableEq

inductive TestObservable where
  | selected
  | control
deriving DecidableEq

inductive TestValue where
  | initial
  | transformed
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def distinctionWithoutPrediction :
    SymmetryContext TestTransformation TestLaw TestState TestObservable
      TestValue TestRegime where
  lawInvariantUnder
    | .selected, .physical => True
    | .control, .control => True
    | _, _ => False
  stateTransformsTo
    | .physical, .initial, .transformed => True
    | .control, .control, .control => True
    | _, _, _ => False
  observableValue
    | .selected, .initial => .initial
    | .selected, .transformed => .transformed
    | .selected, .control => .control
    | .control, _ => .control
  physicallyAdmissible
    | .initial, .selected => True
    | .transformed, .selected => True
    | .control, .control => True
    | _, _ => False
  selectedStateForLaw := fun _ _ _ => False
  descriptiveReexpression
    | .nonphysical => True
    | _ => False
  physicalTransformation
    | .physical => True
    | .control => True
    | _ => False
  variationalSymmetry
    | .control, .control => True
    | _, _ => False
  conservationLaw
    | .control, .control => True
    | _, _ => False

theorem an_observable_distinction_without_the_invariant_prediction_does_not_break_the_law :
    distinctionWithoutPrediction.observableValue .selected .initial ≠
        distinctionWithoutPrediction.observableValue
          .selected .transformed ∧
      ¬distinctionWithoutPrediction.ExplicitlyBroken .selected .physical := by
  constructor
  · intro equality
    cases equality
  · intro broken
    exact broken.2 trivial

def nonphysicalLawFailure :
    SymmetryContext TestTransformation TestLaw TestState TestObservable
      TestValue TestRegime where
  lawInvariantUnder
    | .control, .control => True
    | _, _ => False
  stateTransformsTo
    | .nonphysical, .initial, .transformed => True
    | .control, .control, .control => True
    | _, _, _ => False
  observableValue
    | .selected, .initial => .initial
    | .selected, .transformed => .transformed
    | .selected, .control => .control
    | .control, _ => .control
  physicallyAdmissible
    | .initial, .selected => True
    | .transformed, .selected => True
    | .control, .control => True
    | _, _ => False
  selectedStateForLaw := fun _ _ _ => False
  descriptiveReexpression
    | .nonphysical => True
    | _ => False
  physicalTransformation
    | .physical => True
    | .control => True
    | _ => False
  variationalSymmetry
    | .control, .control => True
    | _, _ => False
  conservationLaw
    | .control, .control => True
    | _, _ => False

theorem failure_of_invariance_under_a_nonphysical_map_is_not_explicit_breaking :
    ¬nonphysicalLawFailure.ExplicitlyBroken .selected .nonphysical := by
  intro broken
  exact broken.1

theorem experimental_symmetry_distinguishes_transformations_laws_values_and_controls :
    distinctionWithoutPrediction.physicalTransformation .physical ∧
      distinctionWithoutPrediction.stateTransformsTo
          .physical .initial .transformed ∧
        distinctionWithoutPrediction.observableValue .selected .initial =
            .initial ∧
          distinctionWithoutPrediction.observableValue
              .selected .transformed = .transformed ∧
            nonphysicalLawFailure.descriptiveReexpression .nonphysical ∧
              ¬nonphysicalLawFailure.physicalTransformation .nonphysical ∧
                nonphysicalLawFailure.lawInvariantUnder .control .control ∧
                  nonphysicalLawFailure.physicalTransformation .control ∧
                    nonphysicalLawFailure.physicallyAdmissible
                      .control .control := by
  simp [distinctionWithoutPrediction, nonphysicalLawFailure]

end Countermodels

end PhysicsLogic.Paradigm.ExperimentalSymmetryInference
