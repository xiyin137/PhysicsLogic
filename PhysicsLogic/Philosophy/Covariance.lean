/-!
# Law Covariance and Physical Redescription

Preservation of a law's form under a change of description is distinct from
the claim that the descriptions represent one physical situation. The active
contracts expose those two commitments separately, so a law-only client does
not manufacture physical situations or observable values.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Covariance

universe uDescription uTransformation uLaw uSituation

/-- The shared syntax of an admissible change between two descriptions. -/
structure RedescriptionContext
    (Description : Type uDescription)
    (Transformation : Type uTransformation) where
  admissibleReexpression : Transformation -> Prop
  reexpresses : Transformation -> Description -> Description -> Prop

/-- Exact contract for preservation of a selected law under redescription. -/
structure LawCovarianceContext
    (Description : Type uDescription)
    (Transformation : Type uTransformation)
    (Law : Type uLaw) extends
      RedescriptionContext Description Transformation where
  lawSatisfied : Law -> Description -> Prop

/-- Exact contract for interpreting two descriptions as one physical situation. -/
structure PhysicalRedescriptionContext
    (Description : Type uDescription)
    (Transformation : Type uTransformation)
    (Situation : Type uSituation) extends
      RedescriptionContext Description Transformation where
  represents : Description -> Situation -> Prop

variable
  {Description : Type uDescription}
  {Transformation : Type uTransformation}
  {Law : Type uLaw}
  {Situation : Type uSituation}

def RedescriptionContext.ScopeInhabited
    (context : RedescriptionContext Description Transformation) : Prop :=
  exists transformation first second,
    context.admissibleReexpression transformation /\
      context.reexpresses transformation first second

def LawCovarianceContext.LawCovariant
    (context : LawCovarianceContext Description Transformation Law)
    (law : Law) : Prop :=
  forall transformation first second,
    context.admissibleReexpression transformation ->
      context.reexpresses transformation first second ->
        (context.lawSatisfied law first <->
          context.lawSatisfied law second)

def LawCovarianceContext.ReexpressionScopeInhabited
    (context : LawCovarianceContext Description Transformation Law) : Prop :=
  context.toRedescriptionContext.ScopeInhabited

/-- Law covariance together with an actual admissible redescription. -/
def LawCovarianceContext.NonvacuousLawCovariant
    (context : LawCovarianceContext Description Transformation Law)
    (law : Law) : Prop :=
  context.LawCovariant law /\ context.ReexpressionScopeInhabited

def PhysicalRedescriptionContext.SamePhysicalSituation
    (context :
      PhysicalRedescriptionContext Description Transformation Situation)
    (first second : Description) : Prop :=
  exists situation,
    context.represents first situation /\
      context.represents second situation

def PhysicalRedescriptionContext.InterpretationBridge
    (context :
      PhysicalRedescriptionContext Description Transformation Situation) :
    Prop :=
  forall transformation first second,
    context.admissibleReexpression transformation ->
      context.reexpresses transformation first second ->
        context.SamePhysicalSituation first second

/-- For a total, single-valued interpretation, a common represented situation
is exactly equality after decoding. Totality and uniqueness are explicit inputs;
neither follows from covariance of a law. -/
theorem same_physical_situation_iff_equal_decoded_situations
    (context :
      PhysicalRedescriptionContext Description Transformation Situation)
    (decode : Description -> Situation)
    (representsExactly : forall description situation,
      context.represents description situation <-> decode description = situation)
    (first second : Description) :
    context.SamePhysicalSituation first second <-> decode first = decode second := by
  constructor
  · intro shared
    obtain ⟨situation, firstRepresents, secondRepresents⟩ := shared
    exact ((representsExactly first situation).mp firstRepresents).trans
      ((representsExactly second situation).mp secondRepresents).symm
  · intro equal
    exact ⟨decode first, (representsExactly first (decode first)).mpr rfl,
      (representsExactly second (decode first)).mpr equal.symm⟩

theorem covariant_reexpression_preserves_law_satisfaction
    (context : LawCovarianceContext Description Transformation Law)
    (law : Law) (transformation : Transformation)
    (first second : Description)
    (covariant : context.LawCovariant law)
    (admissible : context.admissibleReexpression transformation)
    (reexpression : context.reexpresses transformation first second)
    (satisfied : context.lawSatisfied law first) :
    context.lawSatisfied law second :=
  (covariant transformation first second admissible reexpression).mp
    satisfied

theorem nonvacuous_law_covariance_has_admissible_reexpression
    (context : LawCovarianceContext Description Transformation Law)
    (law : Law)
    (covariant : context.NonvacuousLawCovariant law) :
    exists transformation first second,
      context.admissibleReexpression transformation /\
        context.reexpresses transformation first second :=
  covariant.2

theorem nonvacuous_covariant_reexpression_preserves_law_satisfaction
    (context : LawCovarianceContext Description Transformation Law)
    (law : Law) (transformation : Transformation)
    (first second : Description)
    (covariant : context.NonvacuousLawCovariant law)
    (admissible : context.admissibleReexpression transformation)
    (reexpression : context.reexpresses transformation first second)
    (satisfied : context.lawSatisfied law first) :
    context.lawSatisfied law second :=
  covariant_reexpression_preserves_law_satisfaction
    context law transformation first second covariant.1 admissible
      reexpression satisfied

theorem interpreted_reexpression_represents_same_physical_situation
    (context :
      PhysicalRedescriptionContext Description Transformation Situation)
    (transformation : Transformation)
    (first second : Description)
    (admissible : context.admissibleReexpression transformation)
    (reexpression : context.reexpresses transformation first second)
    (interpretation : context.InterpretationBridge) :
    context.SamePhysicalSituation first second :=
  interpretation transformation first second admissible reexpression

namespace Countermodels

inductive TestDescription where
  | first
  | second
  | control
deriving DecidableEq

inductive TestTransformation where
  | coordinateChange
  | excludedChange
deriving DecidableEq

inductive TestLaw where
  | invariantLaw
  | variantLaw
deriving DecidableEq

inductive TestSituation where
  | firstOnly
  | secondOnly
  | shared
  | controlSituation
deriving DecidableEq

def selectedRedescription
    (transformation : TestTransformation)
    (initial final : TestDescription) : Prop :=
  (transformation = .coordinateChange /\
    initial = .first /\ final = .second) \/
    (transformation = .excludedChange /\
      initial = .second /\ final = .first)

def selectedLawSatisfaction
    (law : TestLaw) (description : TestDescription) : Prop :=
  (law = .invariantLaw /\
    (description = .first \/ description = .second)) \/
    (law = .variantLaw /\ description = .first)

def covariantLaw :
    LawCovarianceContext TestDescription TestTransformation TestLaw where
  admissibleReexpression := fun transformation =>
    transformation = .coordinateChange
  reexpresses := selectedRedescription
  lawSatisfied := selectedLawSatisfaction

def representedDescriptionsWithoutInterpretation :
    PhysicalRedescriptionContext
      TestDescription TestTransformation TestSituation where
  admissibleReexpression := fun transformation =>
    transformation = .coordinateChange
  reexpresses := selectedRedescription
  represents := fun description situation =>
    (description = .first /\ situation = .firstOnly) \/
      (description = .second /\ situation = .secondOnly) \/
        (description = .control /\ situation = .controlSituation)

theorem covariance_distinguishes_transformations_laws_and_situations :
    covariantLaw.admissibleReexpression .coordinateChange /\
      Not (covariantLaw.admissibleReexpression .excludedChange) /\
      covariantLaw.reexpresses .coordinateChange .first .second /\
      covariantLaw.reexpresses .excludedChange .second .first /\
      covariantLaw.lawSatisfied .invariantLaw .first /\
      covariantLaw.lawSatisfied .invariantLaw .second /\
      covariantLaw.lawSatisfied .variantLaw .first /\
      Not (covariantLaw.lawSatisfied .variantLaw .second) /\
      representedDescriptionsWithoutInterpretation.represents
        .first .firstOnly /\
      representedDescriptionsWithoutInterpretation.represents
        .second .secondOnly /\
      Not (representedDescriptionsWithoutInterpretation.represents
        .first .secondOnly) := by
  simp [covariantLaw, selectedRedescription, selectedLawSatisfaction,
    representedDescriptionsWithoutInterpretation]

theorem covariant_law_is_nonvacuous :
    covariantLaw.NonvacuousLawCovariant .invariantLaw := by
  constructor
  · intro transformation initial final admissible reexpression
    rcases reexpression with forward | reverse
    · rcases forward with ⟨_selected, rfl, rfl⟩
      simp [covariantLaw, selectedLawSatisfaction]
    · exact
        False.elim
          (TestTransformation.noConfusion
            (admissible.symm.trans reverse.1))
  · exact
      ⟨.coordinateChange, .first, .second, rfl,
        Or.inl ⟨rfl, rfl, rfl⟩⟩

theorem law_covariance_does_not_establish_physical_interpretation :
    covariantLaw.NonvacuousLawCovariant .invariantLaw /\
      Not
        representedDescriptionsWithoutInterpretation.InterpretationBridge := by
  refine ⟨covariant_law_is_nonvacuous, ?_⟩
  intro bridge
  have same :=
    bridge .coordinateChange .first .second rfl
      (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨situation, firstRepresents, secondRepresents⟩ := same
  have firstOnly : situation = .firstOnly := by
    simpa [representedDescriptionsWithoutInterpretation] using
      firstRepresents
  have secondOnly : situation = .secondOnly := by
    simpa [representedDescriptionsWithoutInterpretation] using
      secondRepresents
  exact TestSituation.noConfusion (firstOnly.symm.trans secondOnly)

def interpretedPhysicalRedescription :
    PhysicalRedescriptionContext
      TestDescription TestTransformation TestSituation where
  admissibleReexpression := fun transformation =>
    transformation = .coordinateChange
  reexpresses := selectedRedescription
  represents := fun description situation =>
    (description = .first /\ situation = .shared) \/
      (description = .second /\ situation = .shared) \/
        (description = .control /\ situation = .controlSituation)

theorem physical_redescription_distinguishes_shared_and_control_situations :
    interpretedPhysicalRedescription.represents .first .shared /\
      interpretedPhysicalRedescription.represents .second .shared /\
      Not (interpretedPhysicalRedescription.represents
        .first .controlSituation) /\
      interpretedPhysicalRedescription.represents
        .control .controlSituation /\
      interpretedPhysicalRedescription.SamePhysicalSituation
        .first .second /\
      Not (interpretedPhysicalRedescription.SamePhysicalSituation
        .first .control) := by
  simp [PhysicalRedescriptionContext.SamePhysicalSituation,
    interpretedPhysicalRedescription]

def noncovariantLaw :
    LawCovarianceContext TestDescription TestTransformation TestLaw where
  admissibleReexpression := fun transformation =>
    transformation = .coordinateChange
  reexpresses := selectedRedescription
  lawSatisfied := selectedLawSatisfaction

theorem physical_interpretation_does_not_supply_law_covariance :
    interpretedPhysicalRedescription.InterpretationBridge /\
      Not (noncovariantLaw.LawCovariant .variantLaw) := by
  constructor
  · intro transformation descriptionOne descriptionTwo admissible reexpression
    rcases reexpression with forward | reverse
    · rcases forward with ⟨_selected, rfl, rfl⟩
      exact
        ⟨.shared,
          Or.inl ⟨rfl, rfl⟩,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact
        False.elim
          (TestTransformation.noConfusion
            (admissible.symm.trans reverse.1))
  · intro covariant
    have transferred :=
      (covariant .coordinateChange .first .second rfl
        (Or.inl ⟨rfl, rfl, rfl⟩)).mp
          (Or.inr ⟨rfl, rfl⟩)
    simp [noncovariantLaw, selectedLawSatisfaction] at transferred

def emptyReexpressionScope :
    LawCovarianceContext TestDescription TestTransformation TestLaw where
  admissibleReexpression := fun transformation =>
    transformation = .excludedChange
  reexpresses := fun transformation initial final =>
    transformation = .coordinateChange /\
      initial = .first /\ final = .second
  lawSatisfied := selectedLawSatisfaction

theorem empty_shared_scope_retains_actual_transformations_and_laws :
    emptyReexpressionScope.admissibleReexpression .excludedChange /\
      Not (emptyReexpressionScope.admissibleReexpression
        .coordinateChange) /\
      emptyReexpressionScope.reexpresses
        .coordinateChange .first .second /\
      Not (emptyReexpressionScope.reexpresses
        .excludedChange .first .second) /\
      emptyReexpressionScope.lawSatisfied .invariantLaw .first /\
      emptyReexpressionScope.lawSatisfied .invariantLaw .second /\
      Not emptyReexpressionScope.ReexpressionScopeInhabited := by
  simp [LawCovarianceContext.ReexpressionScopeInhabited,
    RedescriptionContext.ScopeInhabited,
    emptyReexpressionScope, selectedLawSatisfaction]

theorem universal_covariance_can_hold_without_any_reexpression :
    emptyReexpressionScope.LawCovariant .invariantLaw /\
      Not (emptyReexpressionScope.NonvacuousLawCovariant
        .invariantLaw) := by
  constructor
  · intro _transformation _initial _final admissible reexpression
    exact
      False.elim
        (TestTransformation.noConfusion
          (admissible.symm.trans reexpression.1))
  · intro nonvacuous
    obtain ⟨transformation, _first, _second, _admissible, _reexpresses⟩ :=
      nonvacuous.2
    exact
      TestTransformation.noConfusion
        (_admissible.symm.trans _reexpresses.1)

end Countermodels

end PhysicsLogic.Philosophy.Covariance
