import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic.NormNum

/-!
# Neutral Defect Configurations

The scalar vortex gas of Kosterlitz-Thouless and the vector dislocation gases
of Halperin-Nelson and Young independently require the same narrow setup:
integer defect charges, an explicitly selected charge rank, zero total
charge, and an actual nonzero charge/opposite-charge pair in the regime where
the gas is used. The phase-field, elastic Hamiltonian, screening and
recursion calculations remain paper-local.

The context below is proof-free. Its selected integer pairs encode rank-one
vorticity as `(q, 0)` and rank-two Burgers components as `(m, n)`; validity,
neutrality, and pair presence are proposition-valued definitions rather than
labels or stored conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.ExplanationModes

universe uDescription uRegime uDefect uDerivation

/--
Proof-free values selected by one neutral-defect route. The rank and actual
integer charge list remain explicit rather than being replaced by a named
neutrality label.
-/
structure NeutralDefectConfigurationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  chargeRank : Nat
  charges : List (Int × Int)

/--
The selected neutral-defect constraint paired with one typed paper-local
derivation. The source relation remains independent of the shared inhabited
neutral-pair endpoint.
-/
structure NeutralDefectConfigurationDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect)
    (Derivation : Type uDerivation) where
  neutralConstraint :
    NeutralDefectConfigurationConstraint Description Regime Defect
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The explained phenomenon: the selected rank and integer charge list contain
an inhabited admissible neutral opposite-charge pair.
-/
structure InhabitedNeutralOppositePairPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  description : Description
  regime : Regime
  defect : Defect
  chargeRank : Nat
  charges : List (Int × Int)

structure NeutralDefectConfigurationContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Defect : Type uDefect) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedDefect : Defect
  chargeRank : Nat
  charges : List (Int × Int)
  validity : ValidityContext Description Regime

namespace NeutralDefectConfigurationContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Defect : Type uDefect}

/-- The exact proof-free neutral-defect constraint selected by this context. -/
def selectedNeutralDefectConfigurationConstraint
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    NeutralDefectConfigurationConstraint Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  chargeRank := context.chargeRank
  charges := context.charges

/-- The selected neutral-defect constraint together with one source derivation. -/
def selectedNeutralDefectConfigurationDerivationConstraint
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    NeutralDefectConfigurationDerivationConstraint
      Description Regime Defect Derivation where
  neutralConstraint := context.selectedNeutralDefectConfigurationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected inhabited neutral opposite-pair phenomenon. -/
def selectedInhabitedNeutralOppositePairPhenomenon
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    InhabitedNeutralOppositePairPhenomenon Description Regime Defect where
  description := context.selectedDescription
  regime := context.selectedRegime
  defect := context.selectedDefect
  chargeRank := context.chargeRank
  charges := context.charges

def RankAdmissibleAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.chargeRank = 1 ∨ context.chargeRank = 2

def ComponentsRespectRankAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.chargeRank = 1 ->
    ∀ charge, charge ∈ context.charges -> charge.2 = 0

def ChargeNeutralAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  (context.charges.map Prod.fst).sum = 0 ∧
    (context.charges.map Prod.snd).sum = 0

def OppositePairPresentAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  ∃ charge, charge ∈ context.charges ∧
    (charge.1 ≠ 0 ∨ charge.2 ≠ 0) ∧
      (-charge.1, -charge.2) ∈ context.charges

def AdmissibleNeutralDefectPairAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.RankAdmissibleAt ∧ context.ComponentsRespectRankAt ∧
    context.ChargeNeutralAt ∧ context.OppositePairPresentAt

def ScopedNeutralDefectConfigurationAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.validity.validAt
      context.selectedDescription context.selectedRegime ∧
    context.AdmissibleNeutralDefectPairAt

def NonvacuousNeutralDefectConfigurationAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.ScopedNeutralDefectConfigurationAt ∧ context.charges ≠ []

/--
Direct content of a completed nonvacuous neutral-defect route, without its
validity provenance.
-/
def NonvacuousAdmissibleNeutralOppositePairAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.RankAdmissibleAt ∧ context.ComponentsRespectRankAt ∧
    context.ChargeNeutralAt ∧ context.OppositePairPresentAt ∧
      context.charges ≠ []

/--
Ordinary structural explanation requires the complete scoped nonvacuous
neutral-defect route for the exact selected rank and charge list.
-/
def toStructuralExplanationContext
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    StructuralExplanationContext
      (NeutralDefectConfigurationContext Description Regime Defect)
      (NeutralDefectConfigurationConstraint Description Regime Defect)
      (InhabitedNeutralOppositePairPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedNeutralDefectConfigurationConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousNeutralDefectConfigurationAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedInhabitedNeutralOppositePairPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousAdmissibleNeutralOppositePairAt

/--
Source-sensitive explanation adds one independently realized paper-local
derivation to the same complete neutral-defect route.
-/
def toSourceStructuralExplanationContext
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (NeutralDefectConfigurationContext Description Regime Defect)
      (NeutralDefectConfigurationDerivationConstraint
        Description Regime Defect Derivation)
      (InhabitedNeutralOppositePairPhenomenon Description Regime Defect)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedNeutralDefectConfigurationDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedNeutralDefectConfigurationConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

/-- Structural explanation of the selected inhabited neutral opposite pair. -/
def DirectStructuralNeutralDefectConfigurationExplanationAt
    (context : NeutralDefectConfigurationContext Description Regime Defect) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedInhabitedNeutralOppositePairPhenomenon
      context.selectedRegime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralNeutralDefectConfigurationExplanationAt
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedInhabitedNeutralOppositePairPhenomenon
        context.selectedRegime

theorem scope_and_neutral_pair_establish_scoped_configuration
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (scope :
      context.validity.validAt
        context.selectedDescription context.selectedRegime)
    (pair : context.AdmissibleNeutralDefectPairAt) :
    context.ScopedNeutralDefectConfigurationAt :=
  ⟨scope, pair⟩

theorem scoped_configuration_exhibits_nonzero_opposite_pair
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (established : context.ScopedNeutralDefectConfigurationAt) :
    context.OppositePairPresentAt :=
  established.2.2.2.2

theorem scoped_configuration_retains_vector_charge_neutrality
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (established : context.ScopedNeutralDefectConfigurationAt) :
    context.ChargeNeutralAt :=
  established.2.2.2.1

theorem scoped_neutral_pair_exhibits_nonvacuous_configuration
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (established : context.ScopedNeutralDefectConfigurationAt) :
    context.NonvacuousNeutralDefectConfigurationAt := by
  refine ⟨established, ?_⟩
  rcases context.scoped_configuration_exhibits_nonzero_opposite_pair established
    with ⟨charge, member, _nonzero, _opposite⟩
  intro empty
  simp [empty] at member

theorem nonvacuous_neutral_configuration_exposes_charge_and_opposite_pair
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (nonvacuous : context.NonvacuousNeutralDefectConfigurationAt) :
    context.ChargeNeutralAt ∧ context.OppositePairPresentAt :=
  ⟨context.scoped_configuration_retains_vector_charge_neutrality nonvacuous.1,
    context.scoped_configuration_exhibits_nonzero_opposite_pair nonvacuous.1⟩

/--
The complete scoped neutral-defect route establishes the direct inhabited
admissible neutral opposite-pair phenomenon.
-/
theorem
    nonvacuous_neutral_configuration_establishes_admissible_opposite_pair
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (nonvacuous : context.NonvacuousNeutralDefectConfigurationAt) :
    context.NonvacuousAdmissibleNeutralOppositePairAt :=
  ⟨nonvacuous.1.2.1, nonvacuous.1.2.2.1, nonvacuous.1.2.2.2.1,
    nonvacuous.1.2.2.2.2, nonvacuous.2⟩

/--
A complete scoped neutral-defect route structurally explains the selected
inhabited neutral opposite pair.
-/
theorem
    nonvacuous_neutral_configuration_realizes_structural_neutral_defect_configuration_explanation
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (nonvacuous : context.NonvacuousNeutralDefectConfigurationAt) :
    context.DirectStructuralNeutralDefectConfigurationExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext
    context context.selectedNeutralDefectConfigurationConstraint
      context.selectedInhabitedNeutralOppositePairPhenomenon
        context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_neutral_configuration_establishes_admissible_opposite_pair
          candidate candidateNonvacuous⟩

/--
A realized paper-local derivation and raw scoped neutral route give the
source-sensitive explanation without consuming an ordinary explanation.
-/
theorem
    source_derivation_and_nonvacuous_neutral_configuration_realize_source_structural_neutral_defect_configuration_explanation
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousNeutralDefectConfigurationAt) :
    context.SourceStructuralNeutralDefectConfigurationExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedNeutralDefectConfigurationDerivationConstraint
      sourceDerivation derivationObtains)
    context.selectedInhabitedNeutralOppositePairPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateNonvacuous⟩
    exact
      ⟨rfl, rfl, rfl,
        nonvacuous_neutral_configuration_establishes_admissible_opposite_pair
          candidate candidateNonvacuous⟩

/-- A source-sensitive neutral explanation exposes its derivation. -/
theorem source_structural_neutral_configuration_explanation_exposes_derivation
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralNeutralDefectConfigurationExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper-local provenance retains the ordinary explanation. -/
theorem
    source_structural_neutral_configuration_explanation_entails_ordinary_explanation
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralNeutralDefectConfigurationExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralNeutralDefectConfigurationExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameContext, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        nonvacuous⟩
  exact
    context
      |>.nonvacuous_neutral_configuration_realizes_structural_neutral_defect_configuration_explanation
        nonvacuous

/-- Ordinary structural explanation entails the direct neutral-pair result. -/
theorem
    structural_neutral_configuration_explanation_entails_admissible_opposite_pair
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (explanation :
      context.DirectStructuralNeutralDefectConfigurationExplanationAt) :
    context.NonvacuousAdmissibleNeutralOppositePairAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      context.toStructuralExplanationContext
      context context.selectedInhabitedNeutralOppositePairPhenomenon
        context.selectedRegime explanation
  exact obtains.2.2.2

theorem scoped_neutral_defect_data_are_retained
    (context : NeutralDefectConfigurationContext Description Regime Defect)
    (established : context.ScopedNeutralDefectConfigurationAt) :
    context.validity.validAt
        context.selectedDescription context.selectedRegime ∧
      context.RankAdmissibleAt ∧ context.ComponentsRespectRankAt ∧
        context.ChargeNeutralAt ∧ context.OppositePairPresentAt :=
  established

def scalarChargeLift (charges : List Int) : List (Int × Int) :=
  charges.map fun charge => (charge, 0)

theorem scalar_charge_lift_retains_net_charge
    (charges : List Int) :
    ((scalarChargeLift charges).map Prod.fst).sum = charges.sum ∧
      ((scalarChargeLift charges).map Prod.snd).sum = 0 := by
  constructor
  · simp [scalarChargeLift, Function.comp_def]
  · induction charges with
    | nil => simp [scalarChargeLift]
    | cons charge rest inductionHypothesis =>
        simpa [scalarChargeLift, Function.comp_def] using inductionHypothesis

theorem scalar_charge_lift_respects_rank_one
    (charges : List Int) :
    ∀ charge, charge ∈ scalarChargeLift charges -> charge.2 = 0 := by
  intro charge member
  rcases List.mem_map.mp member with ⟨original, _member, equality⟩
  rw [← equality]

namespace Countermodels

private def testValidity : ValidityContext Unit Unit where
  validAt := fun _ _ => True

def singleScalarCharge :
    NeutralDefectConfigurationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  chargeRank := 1
  charges := [(1, 0)]
  validity := testValidity

theorem a_nonzero_scalar_defect_does_not_supply_charge_neutrality :
    singleScalarCharge.RankAdmissibleAt ∧
      singleScalarCharge.ComponentsRespectRankAt ∧
        ¬singleScalarCharge.ChargeNeutralAt := by
  norm_num [RankAdmissibleAt, ComponentsRespectRankAt, ChargeNeutralAt,
    singleScalarCharge]

def emptyNeutralGas :
    NeutralDefectConfigurationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  chargeRank := 2
  charges := []
  validity := testValidity

theorem charge_neutrality_does_not_supply_an_actual_defect_pair :
    emptyNeutralGas.RankAdmissibleAt ∧ emptyNeutralGas.ChargeNeutralAt ∧
      ¬emptyNeutralGas.OppositePairPresentAt := by
  norm_num [RankAdmissibleAt, ChargeNeutralAt, OppositePairPresentAt,
    emptyNeutralGas]

theorem empty_charge_neutral_gas_is_not_a_nonvacuous_configuration :
    emptyNeutralGas.ChargeNeutralAt ∧
      ¬emptyNeutralGas.NonvacuousNeutralDefectConfigurationAt := by
  refine ⟨charge_neutrality_does_not_supply_an_actual_defect_pair.2.1, ?_⟩
  intro nonvacuous
  exact nonvacuous.2 rfl

def transverseChargeAtRankOne :
    NeutralDefectConfigurationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  chargeRank := 1
  charges := [(0, 1), (0, -1)]
  validity := testValidity

theorem a_neutral_opposite_pair_does_not_fix_the_selected_charge_rank :
    transverseChargeAtRankOne.ChargeNeutralAt ∧
      transverseChargeAtRankOne.OppositePairPresentAt ∧
        ¬transverseChargeAtRankOne.ComponentsRespectRankAt := by
  norm_num [ChargeNeutralAt, OppositePairPresentAt,
    ComponentsRespectRankAt, transverseChargeAtRankOne]

def scalarPair : NeutralDefectConfigurationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  chargeRank := 1
  charges := scalarChargeLift [1, -1]
  validity := testValidity

def vectorPair : NeutralDefectConfigurationContext Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedDefect := ()
  chargeRank := 2
  charges := [(1, -1), (-1, 1)]
  validity := testValidity

theorem scalar_and_vector_pairs_exhibit_nonvacuous_neutral_configurations :
    scalarPair.ScopedNeutralDefectConfigurationAt ∧
      vectorPair.ScopedNeutralDefectConfigurationAt := by
  norm_num [ScopedNeutralDefectConfigurationAt,
    AdmissibleNeutralDefectPairAt, RankAdmissibleAt,
    ComponentsRespectRankAt, ChargeNeutralAt, OppositePairPresentAt,
    scalarChargeLift, scalarPair, vectorPair, testValidity]

theorem scalar_and_vector_pairs_realize_nonvacuous_configuration_contracts :
    scalarPair.NonvacuousNeutralDefectConfigurationAt ∧
      vectorPair.NonvacuousNeutralDefectConfigurationAt :=
  ⟨scalarPair.scoped_neutral_pair_exhibits_nonvacuous_configuration
      scalar_and_vector_pairs_exhibit_nonvacuous_neutral_configurations.1,
    vectorPair.scoped_neutral_pair_exhibits_nonvacuous_configuration
      scalar_and_vector_pairs_exhibit_nonvacuous_neutral_configurations.2⟩

/-- A deliberately unrealized source token for the provenance countermodel. -/
inductive MissingNeutralDefectDerivation where
  | absent
deriving DecidableEq, Repr

def missingNeutralDefectDerivationObtains :
    MissingNeutralDefectDerivation -> Prop :=
  fun _sourceDerivation => False

/--
A complete neutral-pair route and ordinary explanation do not manufacture a
paper-local derivation.
-/
theorem
    completed_neutral_configuration_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    scalarPair.NonvacuousNeutralDefectConfigurationAt /\
      scalarPair.DirectStructuralNeutralDefectConfigurationExplanationAt /\
        ¬scalarPair.SourceStructuralNeutralDefectConfigurationExplanationAt
          .absent missingNeutralDefectDerivationObtains := by
  have nonvacuous :
      scalarPair.NonvacuousNeutralDefectConfigurationAt :=
    scalar_and_vector_pairs_realize_nonvacuous_configuration_contracts.1
  refine ⟨nonvacuous, ?_, ?_⟩
  · exact
      scalarPair
        |>.nonvacuous_neutral_configuration_realizes_structural_neutral_defect_configuration_explanation
          nonvacuous
  · intro sourceExplanation
    have missing :=
      scalarPair
        |>.source_structural_neutral_configuration_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

inductive PhysicalNeutralDescription where
  | kosterlitzThoulessCompactPlanarSpinGas
  | halperinNelsonTriangularElasticCrystal
  | youngTriangularVectorCoulombGas
  | squareLatticeExtrapolation
  | screenedChargedFilm
deriving DecidableEq, Repr

inductive PhysicalNeutralRegime where
  | kosterlitzThoulessColdBoundVortices
  | halperinNelsonColdTriangularSolid
  | youngColdTriangularSolid
  | hotUnboundDefectPhase
  | uncontrolledSquareLatticeRegime
deriving DecidableEq, Repr

inductive PhysicalNeutralDefect where
  | kosterlitzThoulessIntegerScalarVortex
  | halperinNelsonPrimitiveVectorDislocation
  | halperinNelsonSixfoldDisclination
  | youngPrimitiveTriangularBurgersDislocation
  | chargedScreenedFluxLine
deriving DecidableEq, Repr

inductive PhysicalNeutralSource where
  | kosterlitzThouless1973CompactScalarWinding
  | halperinNelson1978TriangularElasticBurgersGas
  | young1979TriangularVectorCoulombGas
deriving DecidableEq, Repr

inductive PhysicalNeutralSourceBridge where
  | kosterlitzThoulessSingleCompactPlanarAngle
  | kosterlitzThoulessPositiveAndNegativeUnitVorticity
  | kosterlitzThoulessScalarNeutralityForFiniteEnergy
  | kosterlitzThoulessLowTemperatureBoundVortexDipoles
  | halperinNelsonTriangularBravaisElasticCrystal
  | halperinNelsonTwoComponentIntegerBurgersCharges
  | halperinNelsonComponentwiseVectorNeutrality
  | halperinNelsonBoundOppositeDislocations
  | halperinNelsonDisclinationsBelongToSeparateTransition
  | youngTriangularDualHexagonalDislocationPositions
  | youngSixPrimitiveTriangularBurgersDirections
  | youngTwoPrimitiveVectorsFuseToThirdPrimitive
  | youngComponentwiseVectorCoulombGasNeutrality
  | youngPhysicalRadialAndAngularForcesBothRetained
  | youngSquareLatticeCalculationNotCompleted
deriving DecidableEq, Repr

def physicalNeutralSourceBridges :
    PhysicalNeutralSource → List PhysicalNeutralSourceBridge
  | .kosterlitzThouless1973CompactScalarWinding =>
      [.kosterlitzThoulessSingleCompactPlanarAngle,
        .kosterlitzThoulessPositiveAndNegativeUnitVorticity,
        .kosterlitzThoulessScalarNeutralityForFiniteEnergy,
        .kosterlitzThoulessLowTemperatureBoundVortexDipoles]
  | .halperinNelson1978TriangularElasticBurgersGas =>
      [.halperinNelsonTriangularBravaisElasticCrystal,
        .halperinNelsonTwoComponentIntegerBurgersCharges,
        .halperinNelsonComponentwiseVectorNeutrality,
        .halperinNelsonBoundOppositeDislocations,
        .halperinNelsonDisclinationsBelongToSeparateTransition]
  | .young1979TriangularVectorCoulombGas =>
      [.youngTriangularDualHexagonalDislocationPositions,
        .youngSixPrimitiveTriangularBurgersDirections,
        .youngTwoPrimitiveVectorsFuseToThirdPrimitive,
        .youngComponentwiseVectorCoulombGasNeutrality,
        .youngPhysicalRadialAndAngularForcesBothRetained,
        .youngSquareLatticeCalculationNotCompleted]

def physicalNeutralSourceBridgeAt
    (source : PhysicalNeutralSource) (bridge : PhysicalNeutralSourceBridge) :
    Prop :=
  bridge ∈ physicalNeutralSourceBridges source

def physicalNeutralSourceRankAt : PhysicalNeutralSource → Nat
  | .kosterlitzThouless1973CompactScalarWinding => 1
  | .halperinNelson1978TriangularElasticBurgersGas => 2
  | .young1979TriangularVectorCoulombGas => 2

def physicalNeutralSourceChargesAt :
    PhysicalNeutralSource → List (Int × Int)
  | .kosterlitzThouless1973CompactScalarWinding =>
      [(1, 0), (-1, 0)]
  | .halperinNelson1978TriangularElasticBurgersGas =>
      [(1, 0), (-1, 0), (0, 1), (0, -1)]
  | .young1979TriangularVectorCoulombGas =>
      [(1, 0), (-1, 0), (-1, 1), (1, -1), (0, 1), (0, -1)]

def physicalNeutralSourcePrimaryDefectAt :
    PhysicalNeutralSource → PhysicalNeutralDefect
  | .kosterlitzThouless1973CompactScalarWinding =>
      .kosterlitzThoulessIntegerScalarVortex
  | .halperinNelson1978TriangularElasticBurgersGas =>
      .halperinNelsonPrimitiveVectorDislocation
  | .young1979TriangularVectorCoulombGas =>
      .youngPrimitiveTriangularBurgersDislocation

def physicalNeutralSourceDescriptionAt
    (source : PhysicalNeutralSource)
    (description : PhysicalNeutralDescription) : Prop :=
  (source = .kosterlitzThouless1973CompactScalarWinding ∧
      description = .kosterlitzThoulessCompactPlanarSpinGas) ∨
    (source = .halperinNelson1978TriangularElasticBurgersGas ∧
      description = .halperinNelsonTriangularElasticCrystal) ∨
      (source = .young1979TriangularVectorCoulombGas ∧
        description = .youngTriangularVectorCoulombGas)

def physicalNeutralSourceRegimeAt
    (source : PhysicalNeutralSource) (regime : PhysicalNeutralRegime) : Prop :=
  (source = .kosterlitzThouless1973CompactScalarWinding ∧
      regime = .kosterlitzThoulessColdBoundVortices) ∨
    (source = .halperinNelson1978TriangularElasticBurgersGas ∧
      regime = .halperinNelsonColdTriangularSolid) ∨
      (source = .young1979TriangularVectorCoulombGas ∧
        regime = .youngColdTriangularSolid)

def physicalNeutralValidity :
    ValidityContext PhysicalNeutralDescription PhysicalNeutralRegime where
  validAt := fun description regime =>
    (description = .kosterlitzThoulessCompactPlanarSpinGas ∧
        regime = .kosterlitzThoulessColdBoundVortices) ∨
      (description = .halperinNelsonTriangularElasticCrystal ∧
        regime = .halperinNelsonColdTriangularSolid) ∨
        (description = .youngTriangularVectorCoulombGas ∧
          regime = .youngColdTriangularSolid)

def physicalKTScalarVortexConfiguration :
    NeutralDefectConfigurationContext
      PhysicalNeutralDescription PhysicalNeutralRegime PhysicalNeutralDefect
    where
  selectedDescription := .kosterlitzThoulessCompactPlanarSpinGas
  selectedRegime := .kosterlitzThoulessColdBoundVortices
  selectedDefect := .kosterlitzThoulessIntegerScalarVortex
  chargeRank := 1
  charges := [(1, 0), (-1, 0)]
  validity := physicalNeutralValidity

def physicalHNTriangularDislocationConfiguration :
    NeutralDefectConfigurationContext
      PhysicalNeutralDescription PhysicalNeutralRegime PhysicalNeutralDefect
    where
  selectedDescription := .halperinNelsonTriangularElasticCrystal
  selectedRegime := .halperinNelsonColdTriangularSolid
  selectedDefect := .halperinNelsonPrimitiveVectorDislocation
  chargeRank := 2
  charges := [(1, 0), (-1, 0), (0, 1), (0, -1)]
  validity := physicalNeutralValidity

def physicalYoungTriangularFusionConfiguration :
    NeutralDefectConfigurationContext
      PhysicalNeutralDescription PhysicalNeutralRegime PhysicalNeutralDefect
    where
  selectedDescription := .youngTriangularVectorCoulombGas
  selectedRegime := .youngColdTriangularSolid
  selectedDefect := .youngPrimitiveTriangularBurgersDislocation
  chargeRank := 2
  charges := [(1, 0), (-1, 0), (-1, 1), (1, -1), (0, 1), (0, -1)]
  validity := physicalNeutralValidity

def PhysicalSourceNeutralConfigurationAt
    (source : PhysicalNeutralSource)
    (context : NeutralDefectConfigurationContext
      PhysicalNeutralDescription PhysicalNeutralRegime PhysicalNeutralDefect) :
    Prop :=
  context.NonvacuousNeutralDefectConfigurationAt ∧
    physicalNeutralSourceDescriptionAt source context.selectedDescription ∧
      physicalNeutralSourceRegimeAt source context.selectedRegime ∧
        context.selectedDefect = physicalNeutralSourcePrimaryDefectAt source ∧
          context.chargeRank = physicalNeutralSourceRankAt source ∧
            context.charges = physicalNeutralSourceChargesAt source

def physicalKTIsolatedNonneutralVortex :=
  { physicalKTScalarVortexConfiguration with charges := [(1, 0)] }

def physicalKTTransverseRankOneSubstitution :=
  { physicalKTScalarVortexConfiguration with charges := [(0, 1), (0, -1)] }

def physicalKTVectorDislocationSubstitution :=
  { physicalKTScalarVortexConfiguration with
      selectedDefect :=
        PhysicalNeutralDefect.halperinNelsonPrimitiveVectorDislocation }

def physicalHNScalarRankSubstitution :=
  { physicalHNTriangularDislocationConfiguration with chargeRank := 1 }

def physicalHNNonneutralBurgersConfiguration :=
  { physicalHNTriangularDislocationConfiguration with
      charges := [(1, 0), (0, 1)] }

def physicalHNDisclinationSubstitution :=
  { physicalHNTriangularDislocationConfiguration with
      selectedDefect := PhysicalNeutralDefect.halperinNelsonSixfoldDisclination }

def physicalYoungEmptyVectorGas :=
  { physicalYoungTriangularFusionConfiguration with charges := [] }

def physicalYoungMissingTriangularFusionDirections :=
  { physicalYoungTriangularFusionConfiguration with
      charges := [(1, 0), (-1, 0), (0, 1), (0, -1)] }

def physicalYoungNonneutralFusionConfiguration :=
  { physicalYoungTriangularFusionConfiguration with
      charges := [(1, 0), (-1, 1), (0, 1)] }

def physicalYoungSquareLatticeExtrapolation :=
  { physicalYoungTriangularFusionConfiguration with
      selectedDescription := PhysicalNeutralDescription.squareLatticeExtrapolation }

def physicalYoungHotUnboundRegime :=
  { physicalYoungTriangularFusionConfiguration with
      selectedRegime := PhysicalNeutralRegime.hotUnboundDefectPhase }

theorem physical_scalar_vortex_configuration_realizes_rank_one_neutrality :
    PhysicalSourceNeutralConfigurationAt
      .kosterlitzThouless1973CompactScalarWinding
        physicalKTScalarVortexConfiguration := by
  norm_num [PhysicalSourceNeutralConfigurationAt,
    NonvacuousNeutralDefectConfigurationAt,
    ScopedNeutralDefectConfigurationAt,
    AdmissibleNeutralDefectPairAt, RankAdmissibleAt,
    ComponentsRespectRankAt, ChargeNeutralAt, OppositePairPresentAt,
    physicalKTScalarVortexConfiguration, physicalNeutralValidity,
    physicalNeutralSourceDescriptionAt, physicalNeutralSourceRegimeAt,
    physicalNeutralSourcePrimaryDefectAt, physicalNeutralSourceRankAt,
    physicalNeutralSourceChargesAt]
  simp

theorem physical_elastic_dislocation_configuration_realizes_vector_neutrality :
    PhysicalSourceNeutralConfigurationAt
      .halperinNelson1978TriangularElasticBurgersGas
        physicalHNTriangularDislocationConfiguration := by
  norm_num [PhysicalSourceNeutralConfigurationAt,
    NonvacuousNeutralDefectConfigurationAt,
    ScopedNeutralDefectConfigurationAt,
    AdmissibleNeutralDefectPairAt, RankAdmissibleAt,
    ComponentsRespectRankAt, ChargeNeutralAt, OppositePairPresentAt,
    physicalHNTriangularDislocationConfiguration, physicalNeutralValidity,
    physicalNeutralSourceDescriptionAt, physicalNeutralSourceRegimeAt,
    physicalNeutralSourcePrimaryDefectAt, physicalNeutralSourceRankAt,
    physicalNeutralSourceChargesAt]
  simp

theorem physical_triangular_vector_gas_retains_all_six_primitive_directions :
    PhysicalSourceNeutralConfigurationAt
      .young1979TriangularVectorCoulombGas
        physicalYoungTriangularFusionConfiguration ∧
      (physicalYoungTriangularFusionConfiguration.charges).length = 6 ∧
        (1, 0) ∈ physicalYoungTriangularFusionConfiguration.charges ∧
          (-1, 1) ∈ physicalYoungTriangularFusionConfiguration.charges ∧
            (0, 1) ∈ physicalYoungTriangularFusionConfiguration.charges ∧
              (1 : Int) + -1 = 0 ∧
                (0 : Int) + 1 = 1 := by
  norm_num [PhysicalSourceNeutralConfigurationAt,
    NonvacuousNeutralDefectConfigurationAt,
    ScopedNeutralDefectConfigurationAt,
    AdmissibleNeutralDefectPairAt, RankAdmissibleAt,
    ComponentsRespectRankAt, ChargeNeutralAt, OppositePairPresentAt,
    physicalYoungTriangularFusionConfiguration, physicalNeutralValidity,
    physicalNeutralSourceDescriptionAt, physicalNeutralSourceRegimeAt,
    physicalNeutralSourcePrimaryDefectAt, physicalNeutralSourceRankAt,
    physicalNeutralSourceChargesAt]
  simp

theorem neutral_defects_distinguish_scalar_vortices_triangular_burgers_vectors_fusion_and_source_scope :
    physicalKTScalarVortexConfiguration.selectedDescription ≠
        physicalHNTriangularDislocationConfiguration.selectedDescription ∧
      physicalHNTriangularDislocationConfiguration.selectedDescription ≠
          physicalYoungTriangularFusionConfiguration.selectedDescription ∧
        physicalKTScalarVortexConfiguration.selectedDefect ≠
            physicalHNTriangularDislocationConfiguration.selectedDefect ∧
          physicalHNTriangularDislocationConfiguration.selectedDefect ≠
              physicalYoungTriangularFusionConfiguration.selectedDefect ∧
            physicalKTScalarVortexConfiguration.chargeRank = 1 ∧
              physicalHNTriangularDislocationConfiguration.chargeRank = 2 ∧
                physicalYoungTriangularFusionConfiguration.chargeRank = 2 ∧
                  physicalKTScalarVortexConfiguration.charges.length = 2 ∧
                    physicalHNTriangularDislocationConfiguration.charges.length = 4 ∧
                      physicalYoungTriangularFusionConfiguration.charges.length = 6 ∧
                        physicalNeutralSourceBridgeAt
                            .kosterlitzThouless1973CompactScalarWinding
                              .kosterlitzThoulessScalarNeutralityForFiniteEnergy ∧
                          ¬physicalNeutralSourceBridgeAt
                              .kosterlitzThouless1973CompactScalarWinding
                                .halperinNelsonTwoComponentIntegerBurgersCharges ∧
                            physicalNeutralSourceBridgeAt
                                .halperinNelson1978TriangularElasticBurgersGas
                                  .halperinNelsonDisclinationsBelongToSeparateTransition ∧
                              ¬physicalNeutralSourceBridgeAt
                                  .halperinNelson1978TriangularElasticBurgersGas
                                    .youngTwoPrimitiveVectorsFuseToThirdPrimitive ∧
                                physicalNeutralSourceBridgeAt
                                    .young1979TriangularVectorCoulombGas
                                      .youngSixPrimitiveTriangularBurgersDirections ∧
                                  physicalNeutralSourceBridgeAt
                                      .young1979TriangularVectorCoulombGas
                                        .youngTwoPrimitiveVectorsFuseToThirdPrimitive ∧
                                    ¬physicalNeutralSourceBridgeAt
                                        .young1979TriangularVectorCoulombGas
                                          .kosterlitzThoulessSingleCompactPlanarAngle ∧
                                      ¬PhysicalSourceNeutralConfigurationAt
                                          .kosterlitzThouless1973CompactScalarWinding
                                            physicalKTIsolatedNonneutralVortex ∧
                                        ¬PhysicalSourceNeutralConfigurationAt
                                            .kosterlitzThouless1973CompactScalarWinding
                                              physicalKTTransverseRankOneSubstitution ∧
                                          ¬PhysicalSourceNeutralConfigurationAt
                                              .kosterlitzThouless1973CompactScalarWinding
                                                physicalKTVectorDislocationSubstitution ∧
                                            ¬PhysicalSourceNeutralConfigurationAt
                                                .halperinNelson1978TriangularElasticBurgersGas
                                                  physicalHNScalarRankSubstitution ∧
                                              ¬PhysicalSourceNeutralConfigurationAt
                                                  .halperinNelson1978TriangularElasticBurgersGas
                                                    physicalHNNonneutralBurgersConfiguration ∧
                                                ¬PhysicalSourceNeutralConfigurationAt
                                                    .halperinNelson1978TriangularElasticBurgersGas
                                                      physicalHNDisclinationSubstitution ∧
                                                  ¬PhysicalSourceNeutralConfigurationAt
                                                      .young1979TriangularVectorCoulombGas
                                                        physicalYoungEmptyVectorGas ∧
                                                    ¬PhysicalSourceNeutralConfigurationAt
                                                        .young1979TriangularVectorCoulombGas
                                                          physicalYoungMissingTriangularFusionDirections ∧
                                                      ¬PhysicalSourceNeutralConfigurationAt
                                                          .young1979TriangularVectorCoulombGas
                                                            physicalYoungNonneutralFusionConfiguration ∧
                                                        ¬PhysicalSourceNeutralConfigurationAt
                                                            .young1979TriangularVectorCoulombGas
                                                              physicalYoungSquareLatticeExtrapolation ∧
                                                          ¬PhysicalSourceNeutralConfigurationAt
                                                              .young1979TriangularVectorCoulombGas
                                                                physicalYoungHotUnboundRegime ∧
                                                            PhysicalSourceNeutralConfigurationAt
                                                                .kosterlitzThouless1973CompactScalarWinding
                                                                  physicalKTScalarVortexConfiguration ∧
                                                              PhysicalSourceNeutralConfigurationAt
                                                                  .halperinNelson1978TriangularElasticBurgersGas
                                                                    physicalHNTriangularDislocationConfiguration ∧
                                                                PhysicalSourceNeutralConfigurationAt
                                                                    .young1979TriangularVectorCoulombGas
                                                                      physicalYoungTriangularFusionConfiguration := by
  have scalar := physical_scalar_vortex_configuration_realizes_rank_one_neutrality
  have elastic := physical_elastic_dislocation_configuration_realizes_vector_neutrality
  have vector :=
    physical_triangular_vector_gas_retains_all_six_primitive_directions.1
  norm_num [physicalKTScalarVortexConfiguration,
    physicalHNTriangularDislocationConfiguration,
    physicalYoungTriangularFusionConfiguration,
    physicalNeutralSourceBridgeAt, physicalNeutralSourceBridges,
    PhysicalSourceNeutralConfigurationAt,
    NonvacuousNeutralDefectConfigurationAt,
    ScopedNeutralDefectConfigurationAt,
    AdmissibleNeutralDefectPairAt, RankAdmissibleAt,
    ComponentsRespectRankAt, ChargeNeutralAt, OppositePairPresentAt,
    physicalNeutralValidity, physicalNeutralSourceDescriptionAt,
    physicalNeutralSourceRegimeAt, physicalNeutralSourcePrimaryDefectAt,
    physicalNeutralSourceRankAt, physicalNeutralSourceChargesAt,
    physicalKTIsolatedNonneutralVortex,
    physicalKTTransverseRankOneSubstitution,
    physicalKTVectorDislocationSubstitution,
    physicalHNScalarRankSubstitution,
    physicalHNNonneutralBurgersConfiguration,
    physicalHNDisclinationSubstitution,
    physicalYoungEmptyVectorGas,
    physicalYoungMissingTriangularFusionDirections,
    physicalYoungNonneutralFusionConfiguration,
    physicalYoungSquareLatticeExtrapolation,
    physicalYoungHotUnboundRegime]
  simp_all

end Countermodels

end NeutralDefectConfigurationContext

end PhysicsLogic.Framework
