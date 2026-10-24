/-!
# Bipartite Locality and No-Signalling

The module treats factorization as a structural constraint on joint response
possibilities.  No-signalling is only invariance of each marginal possibility
under the distant setting.  The two notions are therefore formally distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Locality

universe u v w

structure BipartiteResponse
    (Setting : Type u) (Outcome : Type v) (HiddenState : Type w) where
  possible :
    Setting → Setting → HiddenState → Outcome → Outcome → Prop

def BipartiteResponse.FactorizesAt
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState) : Prop :=
  ∃ leftPossible : Setting → Outcome → Prop,
    ∃ rightPossible : Setting → Outcome → Prop,
    ∀ leftSetting rightSetting leftOutcome rightOutcome,
      response.possible
          leftSetting rightSetting hidden leftOutcome rightOutcome ↔
        leftPossible leftSetting leftOutcome ∧
          rightPossible rightSetting rightOutcome

/-- Every pair of settings admits at least one joint outcome. -/
def BipartiteResponse.TotalJointSupportAt
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState) : Prop :=
  ∀ leftSetting rightSetting,
    ∃ leftOutcome rightOutcome,
      response.possible
        leftSetting rightSetting hidden leftOutcome rightOutcome

/--
At fixed settings and hidden state, a factorized support is a Cartesian
rectangle: two allowed opposite corners force each crossed corner.
-/
def BipartiteResponse.RectangularAt
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState) : Prop :=
  ∀ leftSetting rightSetting
      firstLeft firstRight secondLeft secondRight,
    response.possible
        leftSetting rightSetting hidden firstLeft firstRight →
      response.possible
        leftSetting rightSetting hidden secondLeft secondRight →
        response.possible
          leftSetting rightSetting hidden firstLeft secondRight ∧
        response.possible
          leftSetting rightSetting hidden secondLeft firstRight

theorem factorization_implies_rectangular_support
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState)
    (factorization : response.FactorizesAt hidden) :
    response.RectangularAt hidden := by
  obtain ⟨leftPossible, rightPossible, factors⟩ := factorization
  intro leftSetting rightSetting
    firstLeft firstRight secondLeft secondRight
    firstCorner secondCorner
  have firstFactors :=
    (factors leftSetting rightSetting firstLeft firstRight).1 firstCorner
  have secondFactors :=
    (factors leftSetting rightSetting secondLeft secondRight).1 secondCorner
  exact
    ⟨(factors leftSetting rightSetting firstLeft secondRight).2
        ⟨firstFactors.1, secondFactors.2⟩,
      (factors leftSetting rightSetting secondLeft firstRight).2
        ⟨secondFactors.1, firstFactors.2⟩⟩

/--
Possibility-level no-signalling: whether a local outcome can occur does not
depend on the distant setting.  This is weaker than factorization.
-/
def BipartiteResponse.NoSignallingAt
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState) : Prop :=
  (∀ leftSetting rightSetting₁ rightSetting₂ leftOutcome,
      (∃ rightOutcome,
        response.possible leftSetting rightSetting₁ hidden
          leftOutcome rightOutcome) ↔
      (∃ rightOutcome,
        response.possible leftSetting rightSetting₂ hidden
          leftOutcome rightOutcome)) ∧
    (∀ leftSetting₁ leftSetting₂ rightSetting rightOutcome,
      (∃ leftOutcome,
        response.possible leftSetting₁ rightSetting hidden
          leftOutcome rightOutcome) ↔
      (∃ leftOutcome,
        response.possible leftSetting₂ rightSetting hidden
          leftOutcome rightOutcome))

/--
Factorization yields possibility-level no-signalling only when every setting
pair has some joint outcome. Without total support, a factorized relation may
make an entire local marginal disappear at a distant setting.
-/
theorem factorization_and_total_support_imply_no_signalling
    {Setting : Type u} {Outcome : Type v} {HiddenState : Type w}
    (response : BipartiteResponse Setting Outcome HiddenState)
    (hidden : HiddenState)
    (factorization : response.FactorizesAt hidden)
    (total : response.TotalJointSupportAt hidden) :
    response.NoSignallingAt hidden := by
  obtain ⟨leftPossible, rightPossible, factors⟩ := factorization
  constructor
  · intro leftSetting rightSetting₁ rightSetting₂ leftOutcome
    constructor
    · rintro ⟨rightOutcome₁, firstPossible⟩
      have leftSupport :=
        (factors leftSetting rightSetting₁
          leftOutcome rightOutcome₁).1 firstPossible |>.1
      obtain ⟨otherLeft, rightOutcome₂, secondPossible⟩ :=
        total leftSetting rightSetting₂
      have rightSupport :=
        (factors leftSetting rightSetting₂
          otherLeft rightOutcome₂).1 secondPossible |>.2
      exact
        ⟨rightOutcome₂,
          (factors leftSetting rightSetting₂
            leftOutcome rightOutcome₂).2
              ⟨leftSupport, rightSupport⟩⟩
    · rintro ⟨rightOutcome₂, secondPossible⟩
      have leftSupport :=
        (factors leftSetting rightSetting₂
          leftOutcome rightOutcome₂).1 secondPossible |>.1
      obtain ⟨otherLeft, rightOutcome₁, firstPossible⟩ :=
        total leftSetting rightSetting₁
      have rightSupport :=
        (factors leftSetting rightSetting₁
          otherLeft rightOutcome₁).1 firstPossible |>.2
      exact
        ⟨rightOutcome₁,
          (factors leftSetting rightSetting₁
            leftOutcome rightOutcome₁).2
              ⟨leftSupport, rightSupport⟩⟩
  · intro leftSetting₁ leftSetting₂ rightSetting rightOutcome
    constructor
    · rintro ⟨leftOutcome₁, firstPossible⟩
      have rightSupport :=
        (factors leftSetting₁ rightSetting
          leftOutcome₁ rightOutcome).1 firstPossible |>.2
      obtain ⟨leftOutcome₂, otherRight, secondPossible⟩ :=
        total leftSetting₂ rightSetting
      have leftSupport :=
        (factors leftSetting₂ rightSetting
          leftOutcome₂ otherRight).1 secondPossible |>.1
      exact
        ⟨leftOutcome₂,
          (factors leftSetting₂ rightSetting
            leftOutcome₂ rightOutcome).2
              ⟨leftSupport, rightSupport⟩⟩
    · rintro ⟨leftOutcome₂, secondPossible⟩
      have rightSupport :=
        (factors leftSetting₂ rightSetting
          leftOutcome₂ rightOutcome).1 secondPossible |>.2
      obtain ⟨leftOutcome₁, otherRight, firstPossible⟩ :=
        total leftSetting₁ rightSetting
      have leftSupport :=
        (factors leftSetting₁ rightSetting
          leftOutcome₁ otherRight).1 firstPossible |>.1
      exact
        ⟨leftOutcome₁,
          (factors leftSetting₁ rightSetting
            leftOutcome₁ rightOutcome).2
              ⟨leftSupport, rightSupport⟩⟩

namespace Countermodels

inductive LocalityRegime where
  | selected
  | control
deriving DecidableEq

/--
The Popescu-Rohrlich support relation: the output parity equals the product of
the two Boolean settings.  It is no-signalling but its support is not a
Cartesian rectangle.
-/
def prBox : BipartiteResponse Bool Bool LocalityRegime where
  possible leftSetting rightSetting regime leftOutcome rightOutcome :=
    match regime with
    | .selected =>
        Bool.xor leftOutcome rightOutcome = (leftSetting && rightSetting)
    | .control => leftOutcome = false ∧ rightOutcome = false

theorem pr_box_has_right_completion
    (leftSetting rightSetting leftOutcome : Bool) :
    ∃ rightOutcome,
      prBox.possible
        leftSetting rightSetting .selected leftOutcome rightOutcome := by
  refine ⟨Bool.xor leftOutcome (leftSetting && rightSetting), ?_⟩
  simp [prBox]

theorem pr_box_has_left_completion
    (leftSetting rightSetting rightOutcome : Bool) :
    ∃ leftOutcome,
      prBox.possible
        leftSetting rightSetting .selected leftOutcome rightOutcome := by
  refine ⟨Bool.xor (leftSetting && rightSetting) rightOutcome, ?_⟩
  simp [prBox]

theorem pr_box_is_no_signalling :
    prBox.NoSignallingAt .selected := by
  constructor
  · intro leftSetting rightSetting₁ rightSetting₂ leftOutcome
    exact
      ⟨fun _ =>
          pr_box_has_right_completion
            leftSetting rightSetting₂ leftOutcome,
        fun _ =>
          pr_box_has_right_completion
            leftSetting rightSetting₁ leftOutcome⟩
  · intro leftSetting₁ leftSetting₂ rightSetting rightOutcome
    exact
      ⟨fun _ =>
          pr_box_has_left_completion
            leftSetting₂ rightSetting rightOutcome,
        fun _ =>
          pr_box_has_left_completion
            leftSetting₁ rightSetting rightOutcome⟩

theorem pr_box_support_is_not_rectangular :
    ¬prBox.RectangularAt .selected := by
  intro rectangular
  have crossed :=
    rectangular true true false true true false
      (by rfl) (by rfl)
  simpa [prBox] using crossed.1

theorem no_signalling_does_not_imply_factorization :
    prBox.NoSignallingAt .selected ∧ ¬prBox.FactorizesAt .selected := by
  refine ⟨pr_box_is_no_signalling, ?_⟩
  intro factorization
  exact pr_box_support_is_not_rectangular
    (factorization_implies_rectangular_support
      prBox .selected factorization)

def factorizedWithSettingDependentHole :
    BipartiteResponse Bool Bool LocalityRegime where
  possible _leftSetting rightSetting regime leftOutcome rightOutcome :=
    match regime with
    | .selected =>
        rightSetting = false ∧ leftOutcome = false ∧ rightOutcome = false
    | .control => leftOutcome = false ∧ rightOutcome = false

theorem factorized_support_can_have_a_setting_dependent_hole :
    factorizedWithSettingDependentHole.FactorizesAt .selected := by
  refine
    ⟨fun _setting outcome => outcome = false,
      fun setting outcome => setting = false ∧ outcome = false, ?_⟩
  intro leftSetting rightSetting leftOutcome rightOutcome
  simp [factorizedWithSettingDependentHole, and_left_comm]

theorem factorization_without_total_support_does_not_imply_no_signalling :
    factorizedWithSettingDependentHole.FactorizesAt .selected ∧
      ¬factorizedWithSettingDependentHole.TotalJointSupportAt .selected ∧
      ¬factorizedWithSettingDependentHole.NoSignallingAt .selected := by
  refine
    ⟨factorized_support_can_have_a_setting_dependent_hole, ?_, ?_⟩
  · intro total
    obtain ⟨leftOutcome, rightOutcome, possible⟩ := total false true
    exact Bool.noConfusion possible.1
  · intro noSignalling
    have marginalEquivalence :=
      noSignalling.1 false false true false
    have supportedAtFalse :
        ∃ rightOutcome,
          factorizedWithSettingDependentHole.possible
            false false .selected false rightOutcome :=
      ⟨false, rfl, rfl, rfl⟩
    obtain ⟨rightOutcome, supportedAtTrue⟩ :=
      marginalEquivalence.1 supportedAtFalse
    exact Bool.noConfusion supportedAtTrue.1

def totalButSignalling : BipartiteResponse Bool Bool LocalityRegime where
  possible _leftSetting rightSetting regime leftOutcome rightOutcome :=
    match regime with
    | .selected => leftOutcome = rightSetting ∧ rightOutcome = false
    | .control => leftOutcome = false ∧ rightOutcome = false

theorem total_support_does_not_imply_no_signalling :
    totalButSignalling.TotalJointSupportAt .selected ∧
      ¬totalButSignalling.NoSignallingAt .selected := by
  constructor
  · intro leftSetting rightSetting
    exact ⟨rightSetting, false, rfl, rfl⟩
  · intro noSignalling
    have marginalEquivalence := noSignalling.1 false false true false
    have supportedAtFalse :
        ∃ rightOutcome,
          totalButSignalling.possible
            false false .selected false rightOutcome :=
      ⟨false, rfl, rfl⟩
    obtain ⟨rightOutcome, supportedAtTrue⟩ :=
      marginalEquivalence.1 supportedAtFalse
    exact Bool.false_ne_true supportedAtTrue.1

theorem locality_roles_distinguish_settings_outcomes_hidden_regimes_and_control_factorization :
    prBox.possible true true .selected false true ∧
      ¬prBox.possible true true .selected false false ∧
        prBox.FactorizesAt .control ∧
          factorizedWithSettingDependentHole.TotalJointSupportAt .control ∧
            factorizedWithSettingDependentHole.NoSignallingAt .control ∧
              totalButSignalling.FactorizesAt .control ∧
                totalButSignalling.NoSignallingAt .control := by
  have prFactorized : prBox.FactorizesAt .control := by
    refine ⟨fun _ outcome => outcome = false,
      fun _ outcome => outcome = false, ?_⟩
    intro leftSetting rightSetting leftOutcome rightOutcome
    simp [prBox]
  have holeFactorized :
      factorizedWithSettingDependentHole.FactorizesAt .control := by
    refine ⟨fun _ outcome => outcome = false,
      fun _ outcome => outcome = false, ?_⟩
    intro leftSetting rightSetting leftOutcome rightOutcome
    simp [factorizedWithSettingDependentHole]
  have holeTotal :
      factorizedWithSettingDependentHole.TotalJointSupportAt .control := by
    intro leftSetting rightSetting
    exact ⟨false, false, rfl, rfl⟩
  have signallingFactorized : totalButSignalling.FactorizesAt .control := by
    refine ⟨fun _ outcome => outcome = false,
      fun _ outcome => outcome = false, ?_⟩
    intro leftSetting rightSetting leftOutcome rightOutcome
    simp [totalButSignalling]
  have signallingTotal : totalButSignalling.TotalJointSupportAt .control := by
    intro leftSetting rightSetting
    exact ⟨false, false, rfl, rfl⟩
  exact
    ⟨rfl, by simp [prBox], prFactorized, holeTotal,
      factorization_and_total_support_imply_no_signalling
        factorizedWithSettingDependentHole .control holeFactorized holeTotal,
      signallingFactorized,
      factorization_and_total_support_imply_no_signalling
        totalButSignalling .control signallingFactorized signallingTotal⟩

end Countermodels

end PhysicsLogic.Paradigm.Locality
