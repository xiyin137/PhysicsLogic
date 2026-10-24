import PhysicsLogic.Framework.ProjectorValuationObstruction
import PhysicsLogic.Paradigm.Contextuality
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Kochen and Specker 1967

The paper does more than state a finite coloring theorem.  It first proposes a
criterion for a successful classical reinterpretation, shows why reproduction
of quantum probabilities alone is vacuous, extracts the partial-algebra
obligation, proves a finite obstruction, realizes that obstruction through a
spin-one measurement, answers a many-valued-observable objection, constructs
a positive two-dimensional classical model, and finally derives a quantum
logic consequence.

The graph construction, operator calculations, perturbation calculation,
Abel-equation solution, and model-theoretic completeness argument remain
explicit paper-local hypotheses.  Lean checks the deductions made from their
exact logical outputs.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.KochenSpecker1967

open scoped BigOperators
open PhysicsLogic.Framework.ProjectorValuationObstruction
open PhysicsLogic.Paradigm.Contextuality

universe
  uState uObservable uHidden uProjector uContext uDirection uFormula

inductive KochenSpeckerProjectorTheory where
  | spinOneQuantumTheory

inductive KochenSpeckerProjectorWorld where
  | selectedOrthoheliumMeasurementSituation

/-- The finite 117-direction contextuality derivation of sections 2-3. -/
inductive KochenSpeckerProjectorContextualityDerivation where
  | finite117DirectionColoringObstruction

/-- The proposed adjustable field and the fixed nickel-crystal comparison. -/
inductive RhombicFieldOrigin where
  | externallyApplied
  | fixedNickelCrystal
deriving DecidableEq, Repr

/--
The three-dimensional spin-one data, selected physical directions, rhombic
Hamiltonian, spectral outcomes, and experimental controls on pp. 71-73.
-/
structure SpinOneSourceReadout
    (Projector : Type uProjector) (ProjectorContext : Type uContext)
    (Direction : Type uDirection) where
  selectedDirections : Finset Direction
  directionCoordinates : Direction -> Fin 3 -> Real
  spinMatrixAt : Direction -> Matrix (Fin 3) (Fin 3) Complex
  squaredSpinMatrixAt : Direction -> Matrix (Fin 3) (Fin 3) Complex
  zeroSpinMatrixAt : Direction -> Matrix (Fin 3) (Fin 3) Complex
  nonzeroSpinMatrixAt : Direction -> Matrix (Fin 3) (Fin 3) Complex
  projectorMatrixAt : Projector -> Matrix (Fin 3) (Fin 3) Complex
  frameDirectionAt : ProjectorContext -> Fin 3 -> Direction
  rhombicCoefficientAt : ProjectorContext -> Fin 3 -> Real
  rhombicHamiltonianAt : ProjectorContext ->
    Matrix (Fin 3) (Fin 3) Complex
  rhombicEigenvalueAt : ProjectorContext -> Fin 3 -> Real
  measuredSquaredSpinAt : ProjectorContext -> Fin 3 -> Fin 3 -> Real
  principalQuantumNumber : Nat
  orbitalAngularMomentum : Nat
  totalSpinQuantumNumber : Nat
  orthoheliumFieldOrigin : RhombicFieldOrigin
  nickelComparisonFieldOrigin : RhombicFieldOrigin
  orthoheliumFieldSwitchable : Bool
  orthoheliumFieldRotatable : Bool
  nickelFieldSwitchable : Bool
  nickelFieldRotatable : Bool

/-- Paper-local semantic vocabulary for the 1967 analysis. -/
structure HiddenVariableAnalysis
    (State : Type uState) (Observable : Type uObservable)
    (HiddenState : Type uHidden) (Projector : Type uProjector)
    (ProjectorContext : Type uContext) (Direction : Type uDirection)
    (Formula : Type uFormula) where
  quantumExpectation : State → Observable → Real
  hiddenAverage : State → (HiddenState → Real) → Real
  hiddenValue : HiddenState → Observable → Real
  functionObservable : (Real → Real) → Observable → Observable
  commeasurable : Observable → Observable → Prop
  sumObservable : Observable → Observable → Observable
  productObservable : Observable → Observable → Observable
  projectorAvailableIn : Projector → ProjectorContext → Prop
  completeProjectorContext : ProjectorContext → Prop
  projectorValue :
    HiddenState → Projector → ProjectorContext → Bool
  referenceContext : Projector → ProjectorContext
  finiteDirectionCount : Nat
  sourceSpinOne : SpinOneSourceReadout Projector ProjectorContext Direction
  zeroSpinProposition : Direction → Projector
  representsZeroSpinAt : Projector → Direction → State → Prop
  orthogonalTriple : Direction → Direction → Direction → Prop
  contextOfTriple :
    Direction → Direction → Direction → ProjectorContext
  selectedGeneralState : State
  selectedSpinOneState : State
  selectedSpinHalfHiddenState : HiddenState
  reproducesIndividualExperimentProbabilitiesAt : State → Prop
  stationaryFreeSpinAt : State → Prop
  probabilitiesRemainConstantBetweenExperimentsAt : State → Prop
  orthoheliumPrepared : State → Prop
  spinOneSector : State → Prop
  rhombicFieldMeasurement : ProjectorContext → Prop
  relatedRhombicExperimentAgreesAt : State → Prop
  directOrthoheliumExperimentPerformedAt : State → Prop
  commutativeEmbeddingExistsAt : State → Prop
  commutativeHomomorphicImageExistsAt : State → Prop
  nontrivialHomomorphicRelationExistsAt : State → Prop
  classicalTautology : Formula → Prop
  meaningfullyQuantumRefutable : Formula → Prop

namespace HiddenVariableAnalysis

variable
  {State : Type uState} {Observable : Type uObservable}
  {HiddenState : Type uHidden} {Projector : Type uProjector}
  {ProjectorContext : Type uContext} {Direction : Type uDirection}
  {Formula : Type uFormula}

def StatisticallyAdequateAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (state : State) : Prop :=
  ∀ observable,
    analysis.hiddenAverage state
        (fun hiddenState =>
          analysis.hiddenValue hiddenState observable) =
      analysis.quantumExpectation state observable

def PreservesObservableFunctionsAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (hiddenState : HiddenState) : Prop :=
  ∀ function observable,
    analysis.hiddenValue hiddenState
        (analysis.functionObservable function observable) =
      function (analysis.hiddenValue hiddenState observable)

def PreservesCompatibleAlgebraAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (hiddenState : HiddenState) : Prop :=
  ∀ left right,
    analysis.commeasurable left right →
      analysis.hiddenValue hiddenState
          (analysis.sumObservable left right) =
          analysis.hiddenValue hiddenState left +
            analysis.hiddenValue hiddenState right ∧
        analysis.hiddenValue hiddenState
            (analysis.productObservable left right) =
          analysis.hiddenValue hiddenState left *
            analysis.hiddenValue hiddenState right

def PreservesUnrestrictedAdditivityAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (hiddenState : HiddenState) : Prop :=
  ∀ left right,
    analysis.hiddenValue hiddenState
        (analysis.sumObservable left right) =
      analysis.hiddenValue hiddenState left +
        analysis.hiddenValue hiddenState right

def SuccessfulClassicalReinterpretationAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (state : State) : Prop :=
  analysis.StatisticallyAdequateAt state ∧
    ∀ hiddenState,
      analysis.PreservesObservableFunctionsAt hiddenState

/--
The trivial product-space construction from section 1 reproduces all
probabilities while treating observables as independent random variables.
-/
def StatisticalOnlyConstructionCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  (∀ state, analysis.StatisticallyAdequateAt state) ∧
    ∃ hiddenState,
      ¬analysis.PreservesObservableFunctionsAt hiddenState

/--
The paper's reduction from preservation of observable functions to an
embedding of the commeasurable partial algebra in a commutative algebra.
-/
def FunctionalPreservationEmbeddingBridge
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ state,
    analysis.SuccessfulClassicalReinterpretationAt state →
      analysis.commutativeEmbeddingExistsAt state

def toProjectorValuationScenario
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    ProjectorValuationScenario Projector ProjectorContext HiddenState where
  availableIn := analysis.projectorAvailableIn
  completeCompatible := analysis.completeProjectorContext
  assignedValue := analysis.projectorValue
  referenceContext := analysis.referenceContext

def projectorValuationModel
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    ProjectorValuationCalculationModel
      Projector ProjectorContext HiddenState :=
  projectorValuationCalculationModelAt
    analysis.toProjectorValuationScenario

theorem projector_valuation_model_retains_paper_semantics
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    SelectedProjectorValuationSemanticsAt
      analysis.toProjectorValuationScenario
        analysis.projectorValuationModel :=
  rfl

/--
Theorem 0 and restriction to proposition idempotents turn a commutative
embedding into a global binary valuation of the selected finite proposition
algebra.
-/
def CommutativeEmbeddingProducesProjectorColoring
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.commutativeEmbeddingExistsAt analysis.selectedSpinOneState →
    ∃ assignment,
      analysis.toProjectorValuationScenario.GlobalColoring assignment

def ProjectorReferenceContextsAvailable
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.toProjectorValuationScenario
    |>.EveryProjectorHasReferenceContext

/-- The selected 117 physical directions are distinct normalized rays in R^3. -/
def SourceFinite117DirectionGeometryAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  let readout := analysis.sourceSpinOne
  readout.selectedDirections.card = 117 /\
    analysis.finiteDirectionCount = readout.selectedDirections.card /\
      (∀ direction ∈ readout.selectedDirections,
        (∑ coordinate : Fin 3,
          readout.directionCoordinates direction coordinate ^ 2) = 1) /\
        (∀ first ∈ readout.selectedDirections,
          ∀ second ∈ readout.selectedDirections,
            ((∀ coordinate,
              readout.directionCoordinates first coordinate =
                readout.directionCoordinates second coordinate) \/
              (∀ coordinate,
                readout.directionCoordinates first coordinate =
                  -readout.directionCoordinates second coordinate)) ->
              first = second) /\
          ∀ first second third,
            analysis.orthogonalTriple first second third ->
              first ∈ readout.selectedDirections /\
                second ∈ readout.selectedDirections /\
                  third ∈ readout.selectedDirections /\
                    (∑ coordinate : Fin 3,
                      readout.directionCoordinates first coordinate *
                        readout.directionCoordinates second coordinate) = 0 /\
                    (∑ coordinate : Fin 3,
                      readout.directionCoordinates second coordinate *
                        readout.directionCoordinates third coordinate) = 0 /\
                    (∑ coordinate : Fin 3,
                      readout.directionCoordinates third coordinate *
                        readout.directionCoordinates first coordinate) = 0

/-- The metastable orthohelium triplet has n=2, l=0, and s=1. -/
def SourceOrthoheliumSpinOneSectorAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.sourceSpinOne.principalQuantumNumber = 2 /\
    analysis.sourceSpinOne.orbitalAngularMomentum = 0 /\
      analysis.sourceSpinOne.totalSpinQuantumNumber = 1

def spinOneOperatorCommutator
    (first second : Matrix (Fin 3) (Fin 3) Complex) :
    Matrix (Fin 3) (Fin 3) Complex :=
  first * second - second * first

/-- The oriented measurement frame carries the actual spin-one Lie algebra. -/
def SourceSpinOneFrameCommutationRelationsAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  let readout := analysis.sourceSpinOne
  let first := readout.spinMatrixAt (readout.frameDirectionAt context 0)
  let second := readout.spinMatrixAt (readout.frameDirectionAt context 1)
  let third := readout.spinMatrixAt (readout.frameDirectionAt context 2)
  spinOneOperatorCommutator first second = Complex.I • third ∧
    spinOneOperatorCommutator second third = Complex.I • first ∧
      spinOneOperatorCommutator third first = Complex.I • second

/-- Zero spin and nonzero squared spin are complementary, not identical. -/
def SourceSpinOneProjectorAlgebraAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  let readout := analysis.sourceSpinOne
  ∀ direction ∈ readout.selectedDirections,
    readout.squaredSpinMatrixAt direction =
        readout.spinMatrixAt direction * readout.spinMatrixAt direction /\
      readout.nonzeroSpinMatrixAt direction =
        readout.squaredSpinMatrixAt direction /\
        readout.zeroSpinMatrixAt direction =
          (1 : Matrix (Fin 3) (Fin 3) Complex) -
            readout.squaredSpinMatrixAt direction /\
          readout.projectorMatrixAt
              (analysis.zeroSpinProposition direction) =
            readout.zeroSpinMatrixAt direction /\
            readout.squaredSpinMatrixAt direction *
                readout.squaredSpinMatrixAt direction =
              readout.squaredSpinMatrixAt direction /\
              readout.zeroSpinMatrixAt direction *
                  readout.zeroSpinMatrixAt direction =
                readout.zeroSpinMatrixAt direction /\
                readout.zeroSpinMatrixAt direction *
                    readout.nonzeroSpinMatrixAt direction = 0

/-- The paper's "not 0" proposition and the shared zero projector are dual. -/
theorem source_nonzero_proposition_and_shared_zero_projector_are_complements
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (algebra : analysis.SourceSpinOneProjectorAlgebraAt)
    (direction : Direction)
    (selected : direction ∈ analysis.sourceSpinOne.selectedDirections) :
    analysis.sourceSpinOne.zeroSpinMatrixAt direction +
        analysis.sourceSpinOne.nonzeroSpinMatrixAt direction =
      (1 : Matrix (Fin 3) (Fin 3) Complex) := by
  have projectors := algebra direction selected
  rw [projectors.2.2.1, projectors.2.1]
  exact sub_add_cancel _ _

/-- Equation (7) and the actual exactly-one-zero spin-one operator identity. -/
def SourceOrthogonalSquaredSpinRelationsAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  let readout := analysis.sourceSpinOne
  ∀ first second third,
    analysis.orthogonalTriple first second third ->
      spinOneOperatorCommutator (readout.squaredSpinMatrixAt first)
          (readout.squaredSpinMatrixAt second) = 0 /\
        spinOneOperatorCommutator (readout.squaredSpinMatrixAt second)
            (readout.squaredSpinMatrixAt third) = 0 /\
          spinOneOperatorCommutator (readout.squaredSpinMatrixAt third)
              (readout.squaredSpinMatrixAt first) = 0 /\
            readout.squaredSpinMatrixAt first +
                readout.squaredSpinMatrixAt second +
                  readout.squaredSpinMatrixAt third =
              (2 : Complex) • (1 : Matrix (Fin 3) (Fin 3) Complex) /\
              readout.zeroSpinMatrixAt first +
                  readout.zeroSpinMatrixAt second +
                    readout.zeroSpinMatrixAt third =
                (1 : Matrix (Fin 3) (Fin 3) Complex)

/-- Distinct rhombic coefficients and the associated orthogonal frame. -/
def SourceRhombicCoefficientDomainAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  let readout := analysis.sourceSpinOne
  analysis.orthogonalTriple
      (readout.frameDirectionAt context 0)
      (readout.frameDirectionAt context 1)
      (readout.frameDirectionAt context 2) /\
    readout.rhombicCoefficientAt context 0 ≠
        readout.rhombicCoefficientAt context 1 /\
      readout.rhombicCoefficientAt context 1 ≠
          readout.rhombicCoefficientAt context 2 /\
        readout.rhombicCoefficientAt context 2 ≠
          readout.rhombicCoefficientAt context 0

/-- Journal p. 72: H_s = a S_x^2 + b S_y^2 + c S_z^2. -/
def SourceRhombicSpinHamiltonianAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  let readout := analysis.sourceSpinOne
  readout.rhombicHamiltonianAt context =
    Complex.ofReal (readout.rhombicCoefficientAt context 0) •
        readout.squaredSpinMatrixAt (readout.frameDirectionAt context 0) +
      Complex.ofReal (readout.rhombicCoefficientAt context 1) •
          readout.squaredSpinMatrixAt (readout.frameDirectionAt context 1) +
        Complex.ofReal (readout.rhombicCoefficientAt context 2) •
          readout.squaredSpinMatrixAt (readout.frameDirectionAt context 2)

/-- The three exact polynomial identities in journal p. 72, equation (8). -/
def SourceRhombicPolynomialReconstructionAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  let readout := analysis.sourceSpinOne
  let first := readout.rhombicCoefficientAt context 0
  let second := readout.rhombicCoefficientAt context 1
  let third := readout.rhombicCoefficientAt context 2
  let hamiltonian := readout.rhombicHamiltonianAt context
  let identity := (1 : Matrix (Fin 3) (Fin 3) Complex)
  readout.squaredSpinMatrixAt (readout.frameDirectionAt context 0) =
      Complex.ofReal ((first - second)⁻¹ * (third - first)⁻¹) •
        ((hamiltonian - Complex.ofReal (second + third) • identity) *
          (hamiltonian - Complex.ofReal (2 * first) • identity)) /\
    readout.squaredSpinMatrixAt (readout.frameDirectionAt context 1) =
      Complex.ofReal ((second - third)⁻¹ * (first - second)⁻¹) •
        ((hamiltonian - Complex.ofReal (third + first) • identity) *
          (hamiltonian - Complex.ofReal (2 * second) • identity)) /\
      readout.squaredSpinMatrixAt (readout.frameDirectionAt context 2) =
        Complex.ofReal ((third - first)⁻¹ * (second - third)⁻¹) •
          ((hamiltonian - Complex.ofReal (first + second) • identity) *
            (hamiltonian - Complex.ofReal (2 * third) • identity))

/-- The three distinct energy lines determine their (0,1,1) spin outcomes. -/
def SourceRhombicSpectroscopyReadoutAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  let readout := analysis.sourceSpinOne
  ∀ zeroComponent : Fin 3,
    readout.rhombicEigenvalueAt context zeroComponent =
        (∑ component : Fin 3,
          readout.rhombicCoefficientAt context component) -
            readout.rhombicCoefficientAt context zeroComponent /\
      ∀ measuredComponent : Fin 3,
        readout.measuredSquaredSpinAt context zeroComponent measuredComponent =
          if measuredComponent = zeroComponent then 0 else 1

/-- The proposed measurement uses an adjustable external rhombic field. -/
def SourceAdjustableRhombicMeasurementAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext) : Prop :=
  analysis.SourceRhombicCoefficientDomainAt context /\
    analysis.SourceSpinOneFrameCommutationRelationsAt context /\
      analysis.SourceRhombicSpinHamiltonianAt context /\
        analysis.SourceRhombicPolynomialReconstructionAt context /\
          analysis.SourceRhombicSpectroscopyReadoutAt context /\
            analysis.sourceSpinOne.orthoheliumFieldOrigin =
                .externallyApplied /\
              analysis.sourceSpinOne.orthoheliumFieldSwitchable = true /\
                analysis.sourceSpinOne.orthoheliumFieldRotatable = true

/-- Nickel-salt evidence concerns a fixed field that cannot be freely rotated. -/
def SourceNickelCrystalComparisonAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.sourceSpinOne.nickelComparisonFieldOrigin = .fixedNickelCrystal /\
    analysis.sourceSpinOne.nickelFieldSwitchable = false /\
      analysis.sourceSpinOne.nickelFieldRotatable = false /\
        analysis.sourceSpinOne.orthoheliumFieldOrigin = .externallyApplied /\
          analysis.sourceSpinOne.orthoheliumFieldSwitchable = true /\
            analysis.sourceSpinOne.orthoheliumFieldRotatable = true

/-- The physically consistent spin-one vector representation avoids basis ambiguity. -/
def canonicalSpinOneX : Matrix (Fin 3) (Fin 3) Complex :=
  !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]

def canonicalSpinOneY : Matrix (Fin 3) (Fin 3) Complex :=
  !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0]

def canonicalSpinOneZ : Matrix (Fin 3) (Fin 3) Complex :=
  !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

theorem canonical_spin_one_matrices_realize_source_commutators_and_casimir :
    spinOneOperatorCommutator canonicalSpinOneX canonicalSpinOneY =
        Complex.I • canonicalSpinOneZ /\
      spinOneOperatorCommutator canonicalSpinOneY canonicalSpinOneZ =
          Complex.I • canonicalSpinOneX /\
        spinOneOperatorCommutator canonicalSpinOneZ canonicalSpinOneX =
            Complex.I • canonicalSpinOneY /\
          canonicalSpinOneX * canonicalSpinOneX +
              canonicalSpinOneY * canonicalSpinOneY +
                canonicalSpinOneZ * canonicalSpinOneZ =
            (2 : Complex) • (1 : Matrix (Fin 3) (Fin 3) Complex) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext first second <;>
    fin_cases first <;> fin_cases second <;>
      simp [spinOneOperatorCommutator, canonicalSpinOneX,
        canonicalSpinOneY, canonicalSpinOneZ, Complex.I_mul_I] <;> norm_num

theorem canonical_squared_spin_components_commute_and_have_one_zero_projector :
    spinOneOperatorCommutator
        (canonicalSpinOneX * canonicalSpinOneX)
          (canonicalSpinOneY * canonicalSpinOneY) = 0 /\
      spinOneOperatorCommutator
          (canonicalSpinOneY * canonicalSpinOneY)
            (canonicalSpinOneZ * canonicalSpinOneZ) = 0 /\
        spinOneOperatorCommutator
            (canonicalSpinOneZ * canonicalSpinOneZ)
              (canonicalSpinOneX * canonicalSpinOneX) = 0 /\
          ((1 : Matrix (Fin 3) (Fin 3) Complex) -
                canonicalSpinOneX * canonicalSpinOneX) +
              ((1 : Matrix (Fin 3) (Fin 3) Complex) -
                canonicalSpinOneY * canonicalSpinOneY) +
              ((1 : Matrix (Fin 3) (Fin 3) Complex) -
                canonicalSpinOneZ * canonicalSpinOneZ) =
            (1 : Matrix (Fin 3) (Fin 3) Complex) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext first second <;>
    fin_cases first <;> fin_cases second <;>
      simp [spinOneOperatorCommutator, canonicalSpinOneX,
        canonicalSpinOneY, canonicalSpinOneZ, Complex.I_mul_I]

/-- The printed J_z prefactor on p. 71 is incompatible with its stated spectrum. -/
def sourcePrintedLongitudinalSpinMatrix : Matrix (Fin 3) (Fin 3) Complex :=
  Complex.ofReal (1 / Real.sqrt (2 : Real)) •
    !![1, 0, 0; 0, 0, 0; 0, 0, -1]

theorem printed_longitudinal_prefactor_is_not_a_unit_spin_one_eigenvalue :
    sourcePrintedLongitudinalSpinMatrix (0 : Fin 3) (0 : Fin 3) ≠ 1 := by
  intro printed
  have realPart := congrArg Complex.re printed
  norm_num [sourcePrintedLongitudinalSpinMatrix] at realPart
  have positive : 0 < Real.sqrt (2 : Real) := Real.sqrt_pos.2 (by norm_num)
  have square : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  field_simp at realPart
  nlinarith

/-- Distinct rhombic coefficients yield three genuinely distinguishable lines. -/
theorem rhombic_spectroscopy_has_three_distinct_energy_outcomes
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext)
    (domain : analysis.SourceRhombicCoefficientDomainAt context)
    (spectrum : analysis.SourceRhombicSpectroscopyReadoutAt context) :
    analysis.sourceSpinOne.rhombicEigenvalueAt context 0 ≠
          analysis.sourceSpinOne.rhombicEigenvalueAt context 1 /\
      analysis.sourceSpinOne.rhombicEigenvalueAt context 1 ≠
          analysis.sourceSpinOne.rhombicEigenvalueAt context 2 /\
        analysis.sourceSpinOne.rhombicEigenvalueAt context 2 ≠
          analysis.sourceSpinOne.rhombicEigenvalueAt context 0 := by
  have first := (spectrum 0).1
  have second := (spectrum 1).1
  have third := (spectrum 2).1
  constructor
  · intro equal
    rw [first, second] at equal
    exact domain.2.1 (by linarith)
  constructor
  · intro equal
    rw [second, third] at equal
    exact domain.2.2.1 (by linarith)
  · intro equal
    rw [third, first] at equal
    exact domain.2.2.2 (by linarith)

/-- Each measured energy line predicts exactly one zero squared component. -/
theorem rhombic_spectroscopy_identifies_exactly_one_zero_spin_component
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (context : ProjectorContext)
    (spectrum : analysis.SourceRhombicSpectroscopyReadoutAt context)
    (zeroComponent : Fin 3) :
    analysis.sourceSpinOne.measuredSquaredSpinAt context zeroComponent
          zeroComponent = 0 /\
      ∀ otherComponent : Fin 3,
        otherComponent ≠ zeroComponent ->
          analysis.sourceSpinOne.measuredSquaredSpinAt context zeroComponent
            otherComponent = 1 := by
  constructor
  · simpa using (spectrum zeroComponent).2 zeroComponent
  · intro other distinct
    simpa [distinct] using (spectrum zeroComponent).2 other

/--
The selected finite projector family before the paper's no-coloring
calculation is invoked.
-/
def Finite117DirectionProjectorSetup
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.finiteDirectionCount = 117 ∧
    (analysis.toProjectorValuationScenario
      |>.HasAvailableProjectorInCompleteContext) ∧
      analysis.SourceFinite117DirectionGeometryAt

def Finite117DirectionObstructionCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
    ProjectorContext Direction Formula) : Prop :=
  analysis.finiteDirectionCount = 117 ∧
    ((analysis.toProjectorValuationScenario
      |>.HasAvailableProjectorInCompleteContext) ∧
        analysis.SourceFinite117DirectionGeometryAt) ∧
      analysis.toProjectorValuationScenario.ProjectorColoringObstruction

/-- The finite no-coloring hypothesis now contains 117 genuine physical rays. -/
theorem finite_coloring_calculation_retains_actual_117_direction_geometry
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.sourceSpinOne.selectedDirections.card = 117 /\
      analysis.SourceFinite117DirectionGeometryAt :=
  ⟨calculation.2.1.2.1, calculation.2.1.2⟩

/--
The source derivation retains the finite 117-direction obstruction and the
reference contexts needed to turn locally consistent context-indexed values
into the shared contextuality conclusion. It contains no established no-go
endpoint or later spin-one experimental interpretation.
-/
def kochenSpeckerProjectorContextualityDerivationObtains
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    KochenSpeckerProjectorContextualityDerivation → Prop
  | .finite117DirectionColoringObstruction =>
      analysis.ProjectorReferenceContextsAvailable ∧
        analysis.Finite117DirectionObstructionCalculation

def FiniteObstructionExcludesCommutativeEmbedding
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ¬analysis.commutativeEmbeddingExistsAt analysis.selectedSpinOneState

def SpinOneOperatorRealizationCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.orthoheliumPrepared analysis.selectedSpinOneState ∧
    analysis.spinOneSector analysis.selectedSpinOneState ∧
      (∀ direction,
        analysis.representsZeroSpinAt
          (analysis.zeroSpinProposition direction) direction
          analysis.selectedSpinOneState) ∧
        (∀ first second third,
          analysis.orthogonalTriple first second third →
            analysis.completeProjectorContext
                (analysis.contextOfTriple first second third) ∧
              analysis.projectorAvailableIn
                  (analysis.zeroSpinProposition first)
                  (analysis.contextOfTriple first second third) ∧
                analysis.projectorAvailableIn
                    (analysis.zeroSpinProposition second)
                    (analysis.contextOfTriple first second third) ∧
                  analysis.projectorAvailableIn
                      (analysis.zeroSpinProposition third)
                      (analysis.contextOfTriple first second third)) ∧
          analysis.SourceOrthoheliumSpinOneSectorAt ∧
            analysis.SourceSpinOneProjectorAlgebraAt ∧
              analysis.SourceOrthogonalSquaredSpinRelationsAt

/--
The perturbative spin-Hamiltonian calculation makes every selected complete
orthogonal context experimentally testable by a rhombic electric field.
-/
def RhombicFieldMeasurementBridge
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ context,
    analysis.completeProjectorContext context →
      analysis.rhombicFieldMeasurement context ∧
        analysis.SourceAdjustableRhombicMeasurementAt context

/-- Source spin realization includes sector, projectors, and equation (7). -/
theorem spin_one_realization_retains_actual_sector_and_projector_algebra
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (realization : analysis.SpinOneOperatorRealizationCalculation) :
    analysis.SourceOrthoheliumSpinOneSectorAt /\
      analysis.SourceSpinOneProjectorAlgebraAt /\
        analysis.SourceOrthogonalSquaredSpinRelationsAt :=
  ⟨realization.2.2.2.2.1,
    realization.2.2.2.2.2.1,
    realization.2.2.2.2.2.2⟩

/-- A source measurement bridge preserves the full Hamiltonian readout. -/
theorem rhombic_measurement_bridge_retains_hamiltonian_polynomials_and_spectrum
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (bridge : analysis.RhombicFieldMeasurementBridge)
    (context : ProjectorContext)
    (complete : analysis.completeProjectorContext context) :
    analysis.rhombicFieldMeasurement context /\
      analysis.SourceRhombicCoefficientDomainAt context /\
        analysis.SourceSpinOneFrameCommutationRelationsAt context /\
          analysis.SourceRhombicSpinHamiltonianAt context /\
            analysis.SourceRhombicPolynomialReconstructionAt context /\
              analysis.SourceRhombicSpectroscopyReadoutAt context := by
  obtain ⟨measurement, source⟩ := bridge context complete
  exact ⟨measurement, source.1, source.2.1, source.2.2.1,
    source.2.2.2.1, source.2.2.2.2.1⟩

/--
Kochen and Specker's paper-local interpretation distinguishes the finite
coloring calculation from the spin-one theory using it and from the proposed
orthohelium measurement situation. The theory bridge retains both the selected
117-direction family and the conversion from a commutative embedding to a
projector coloring. The world bridge separately retains the spin-one
operator realization and rhombic-field measurement construction.

Primary-source anchors: sections 2-3 for the partial-algebra and finite
coloring obstruction, and section 4 for the spin-one and rhombic-field
physical realization.
-/
def toProjectorValuationInterpretation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    ProjectorValuationInterpretation
      KochenSpeckerProjectorTheory KochenSpeckerProjectorWorld
      Projector ProjectorContext HiddenState where
  theoryUsesProjectorScenario := fun theory scenario =>
    theory = .spinOneQuantumTheory ∧
      scenario = analysis.toProjectorValuationScenario ∧
        analysis.finiteDirectionCount = 117 ∧
          analysis.CommutativeEmbeddingProducesProjectorColoring
  projectorScenarioRepresentsWorld := fun scenario world =>
    scenario = analysis.toProjectorValuationScenario ∧
      world = .selectedOrthoheliumMeasurementSituation ∧
        analysis.SpinOneOperatorRealizationCalculation ∧
          analysis.RhombicFieldMeasurementBridge
  theoryEveryProjectorHasReferenceContext := fun _ scenario =>
    scenario.EveryProjectorHasReferenceContext
  theoryNoGlobalExactlyOneColoring := fun _ scenario =>
    scenario.ProjectorColoringObstruction
  theoryNoContextIndependentModel := fun _ scenario =>
    ¬scenario.HasContextIndependentModel
  theoryGenericContextualObstruction := fun _ scenario =>
    scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints
  theoryEveryLocallyConsistentModelHasContextualValue := fun _ scenario =>
    scenario.EveryLocallyConsistentModelHasContextualValue
  theoryNonvacuousObstruction := fun _ scenario =>
    (projectorValuationCalculationModelAt scenario)
      |>.NonvacuousProjectorValuationObstructionAt
  physicalEveryProjectorHasReferenceContext := fun _ scenario =>
    scenario.EveryProjectorHasReferenceContext
  physicalNoGlobalExactlyOneColoring := fun _ scenario =>
    scenario.ProjectorColoringObstruction
  physicalNoContextIndependentModel := fun _ scenario =>
    ¬scenario.HasContextIndependentModel
  physicalGenericContextualObstruction := fun _ scenario =>
    scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints
  physicalEveryLocallyConsistentModelHasContextualValue := fun _ scenario =>
    scenario.EveryLocallyConsistentModelHasContextualValue
  physicalNonvacuousObstruction := fun _ scenario =>
    (projectorValuationCalculationModelAt scenario)
      |>.NonvacuousProjectorValuationObstructionAt

def globalProjectorPrediction
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (hiddenState : HiddenState) : Projector → Bool :=
  fun projector =>
    analysis.projectorValue hiddenState projector
      (analysis.referenceContext projector)

def PredictionContradictedByTestableContext
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (hiddenState : HiddenState) : Prop :=
  ∃ context,
    analysis.completeProjectorContext context ∧
      analysis.rhombicFieldMeasurement context ∧
        analysis.SourceAdjustableRhombicMeasurementAt context ∧
          ¬analysis.toProjectorValuationScenario.ExactlyOneSelectedIn
            context (analysis.globalProjectorPrediction hiddenState)

def ExperimentalQualificationCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.relatedRhombicExperimentAgreesAt
      analysis.selectedSpinOneState ∧
    ¬analysis.directOrthoheliumExperimentPerformedAt
      analysis.selectedSpinOneState ∧
        analysis.SourceNickelCrystalComparisonAt

def HomomorphicRelationReductionCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.nontrivialHomomorphicRelationExistsAt
      analysis.selectedSpinOneState →
    analysis.commutativeHomomorphicImageExistsAt
      analysis.selectedSpinOneState

def CommutativeHomomorphicImageProducesProjectorColoring
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.commutativeHomomorphicImageExistsAt
      analysis.selectedSpinOneState →
    ∃ assignment,
      analysis.toProjectorValuationScenario.GlobalColoring assignment

def FiniteObstructionExcludesCommutativeHomomorphicImage
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ¬analysis.commutativeHomomorphicImageExistsAt
    analysis.selectedSpinOneState

def SpinHalfClassicalModelCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  (∀ state, analysis.StatisticallyAdequateAt state) ∧
    ∀ hiddenState,
      analysis.PreservesObservableFunctionsAt hiddenState ∧
        analysis.PreservesCompatibleAlgebraAt hiddenState

/--
Conditions (I) and (II), once realized by the sphere-and-disk model, recover
the probabilities for each individual free-spin experiment.
-/
def StaticModelProducesIndividualExperimentProbabilities
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ state,
    analysis.SuccessfulClassicalReinterpretationAt state →
      analysis.reproducesIndividualExperimentProbabilitiesAt state

/--
The final qualification in section 6: every state in the free-spin problem is
stationary.
-/
def FreeSpinStationarityCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ state, analysis.stationaryFreeSpinAt state

/--
The physical bridge used by the paper to pass from stationary free-spin states
to unchanged probabilities during the interval between experiments.
-/
def StationarityPreservesProbabilitiesBetweenExperiments
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ state,
    analysis.stationaryFreeSpinAt state →
      analysis.probabilitiesRemainConstantBetweenExperimentsAt state

def SequentialExperimentProbabilityAdequacyAt
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (state : State) : Prop :=
  analysis.reproducesIndividualExperimentProbabilitiesAt state ∧
    analysis.probabilitiesRemainConstantBetweenExperimentsAt state

def VonNeumannNoGoCalculation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∀ hiddenState,
    analysis.PreservesObservableFunctionsAt hiddenState →
      analysis.PreservesUnrestrictedAdditivityAt hiddenState →
        False

def QuantumLogicSeparation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  ∃ formula,
    analysis.classicalTautology formula ∧
      analysis.meaningfullyQuantumRefutable formula

def ColoringObstructionToQuantumLogicBridge
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula) : Prop :=
  analysis.toProjectorValuationScenario.ProjectorColoringObstruction →
    analysis.QuantumLogicSeparation

theorem statistical_reproduction_alone_is_not_a_successful_reinterpretation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.StatisticalOnlyConstructionCalculation) :
    (∀ state, analysis.StatisticallyAdequateAt state) ∧
      ¬analysis.SuccessfulClassicalReinterpretationAt
        analysis.selectedGeneralState := by
  constructor
  · exact calculation.1
  · intro successful
    obtain ⟨hiddenState, failsFunctions⟩ := calculation.2
    exact failsFunctions (successful.2 hiddenState)

theorem successful_reinterpretation_requires_commutative_embedding
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (bridge : analysis.FunctionalPreservationEmbeddingBridge)
    {state : State}
    (successful : analysis.SuccessfulClassicalReinterpretationAt state) :
    analysis.commutativeEmbeddingExistsAt state :=
  bridge state successful

theorem finite_obstruction_excludes_successful_spin_one_reinterpretation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (bridge : analysis.FunctionalPreservationEmbeddingBridge)
    (noEmbedding :
      analysis.FiniteObstructionExcludesCommutativeEmbedding) :
    ¬analysis.SuccessfulClassicalReinterpretationAt
      analysis.selectedSpinOneState := by
  intro successful
  exact noEmbedding (bridge analysis.selectedSpinOneState successful)

theorem finite_coloring_obstruction_excludes_commutative_embedding
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (embeddingProducesColoring :
      analysis.CommutativeEmbeddingProducesProjectorColoring) :
    analysis.FiniteObstructionExcludesCommutativeEmbedding := by
  intro embedding
  obtain ⟨assignment, globalColoring⟩ :=
    embeddingProducesColoring embedding
  exact calculation.2.2 assignment globalColoring

theorem finite_projector_setup_realizes_shared_selected_projector_setup
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (paperSetup : analysis.Finite117DirectionProjectorSetup)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable) :
    analysis.toProjectorValuationScenario
      |>.SelectedProjectorValuationSetupAt
        analysis.projectorValuationModel := by
  refine
    ⟨analysis.projector_valuation_model_retains_paper_semantics, ?_, ?_⟩
  · change
      analysis.toProjectorValuationScenario
        |>.HasAvailableProjectorInCompleteContext
    exact paperSetup.2.1
  · change analysis.ProjectorReferenceContextsAvailable
    exact referenceAvailable

theorem finite_coloring_calculation_makes_shared_projector_route_applicable
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.toProjectorValuationScenario
      |>.ProjectorValuationObstructionRouteApplicableAt
        analysis.projectorValuationModel := by
  have setup :=
    analysis.finite_projector_setup_realizes_shared_selected_projector_setup
      ⟨calculation.1, calculation.2.1.1, calculation.2.1.2⟩
        referenceAvailable
  exact
    analysis.toProjectorValuationScenario
      |>.reference_contexts_and_coloring_obstruction_make_route_applicable
        analysis.projectorValuationModel
          analysis.projector_valuation_model_retains_paper_semantics
            setup.2.1 setup.2.2 calculation.2.2

/--
The sections 2-3 finite calculation ordinarily explains conditional projector
contextuality without consuming the completed shared obstruction, retaining
paper provenance, or using the later spin-one measurement route.
-/
theorem
    finite_coloring_source_inputs_realize_structural_projector_contextuality
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.toProjectorValuationScenario
      |>.DirectStructuralProjectorContextualityExplanationAt
        analysis.projectorValuationModel := by
  exact
    analysis.toProjectorValuationScenario
      |>.applicable_route_realizes_structural_projector_contextuality
        analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_makes_shared_projector_route_applicable
            referenceAvailable calculation)

/--
The typed finite-117-direction derivation retains the paper's finite coloring
calculation and reference contexts while source-sensitively explaining the
same selected conditional contextuality result.
-/
theorem
    finite_coloring_source_inputs_realize_source_structural_projector_contextuality
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.toProjectorValuationScenario
      |>.DirectSourceStructuralProjectorContextualityExplanationAt
        analysis.projectorValuationModel
        .finite117DirectionColoringObstruction
        analysis.kochenSpeckerProjectorContextualityDerivationObtains := by
  exact
    analysis.toProjectorValuationScenario
      |>.source_derivation_and_applicable_route_realize_source_structural_projector_contextuality
        analysis.projectorValuationModel
        KochenSpeckerProjectorContextualityDerivation.finite117DirectionColoringObstruction
        analysis.kochenSpeckerProjectorContextualityDerivationObtains
        ⟨referenceAvailable, calculation⟩
        (analysis
          |>.finite_coloring_calculation_makes_shared_projector_route_applicable
            referenceAvailable calculation)

theorem finite_coloring_calculation_establishes_shared_projector_obstruction
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.toProjectorValuationScenario
      |>.EstablishedProjectorValuationObstructionAt
        analysis.projectorValuationModel :=
  analysis.toProjectorValuationScenario
    |>.applicable_route_establishes_projector_valuation_obstruction
      analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_makes_shared_projector_route_applicable
            referenceAvailable calculation)

theorem finite_coloring_calculation_exhibits_nonvacuous_shared_projector_obstruction
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    analysis.projectorValuationModel
      |>.NonvacuousProjectorValuationObstructionAt :=
  analysis.toProjectorValuationScenario
    |>.established_obstruction_exhibits_nonvacuous_projector_valuation_obstruction
      analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_establishes_shared_projector_obstruction
            referenceAvailable calculation)

theorem finite_coloring_calculation_realizes_every_shared_projector_claim
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    ∀ claim,
      analysis.toProjectorValuationScenario
        |>.ProjectorValuationClaimHoldsAt
          analysis.projectorValuationModel claim :=
  analysis.toProjectorValuationScenario
    |>.established_obstruction_realizes_every_shared_claim
      analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_establishes_shared_projector_obstruction
            referenceAvailable calculation)

theorem kochen_specker_projector_model_inputs_establish_theory_model_grounding
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (paperSetup : analysis.Finite117DirectionProjectorSetup)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (embeddingProducesColoring :
      analysis.CommutativeEmbeddingProducesProjectorColoring)
    (spinRealization : analysis.SpinOneOperatorRealizationCalculation)
    (measurementBridge : analysis.RhombicFieldMeasurementBridge) :
    analysis.toProjectorValuationScenario
      |>.TheoryModelGroundingAt
        analysis.toProjectorValuationInterpretation
        .spinOneQuantumTheory
        .selectedOrthoheliumMeasurementSituation
        analysis.projectorValuationModel := by
  have selectedSetup :=
    analysis.finite_projector_setup_realizes_shared_selected_projector_setup
      paperSetup referenceAvailable
  have theoryUse :
      analysis.toProjectorValuationInterpretation
        |>.theoryUsesProjectorScenario
          .spinOneQuantumTheory
          analysis.toProjectorValuationScenario :=
    ⟨rfl, rfl, paperSetup.1, embeddingProducesColoring⟩
  have represents :
      analysis.toProjectorValuationInterpretation
        |>.projectorScenarioRepresentsWorld
          analysis.toProjectorValuationScenario
          .selectedOrthoheliumMeasurementSituation :=
    ⟨rfl, rfl, spinRealization, measurementBridge⟩
  apply
    analysis.toProjectorValuationScenario
      |>.theory_model_inputs_establish_grounding
        analysis.projectorValuationModel
          analysis.toProjectorValuationInterpretation
            .spinOneQuantumTheory .selectedOrthoheliumMeasurementSituation
  · exact
      ⟨analysis.projector_valuation_model_retains_paper_semantics,
        selectedSetup.2.1, selectedSetup.2.2⟩
  · exact theoryUse
  · exact represents
  · intro claim modelConclusion
    cases claim <;> exact modelConclusion.2
  · intro claim modelConclusion
    cases claim <;> exact modelConclusion.2

theorem finite_coloring_route_establishes_theory_model_grounded_projector_obstruction
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (embeddingProducesColoring :
      analysis.CommutativeEmbeddingProducesProjectorColoring)
    (spinRealization : analysis.SpinOneOperatorRealizationCalculation)
    (measurementBridge : analysis.RhombicFieldMeasurementBridge) :
    analysis.toProjectorValuationScenario
      |>.TheoryModelGroundedProjectorValuationObstructionAt
        analysis.toProjectorValuationInterpretation
        .spinOneQuantumTheory
        .selectedOrthoheliumMeasurementSituation
        analysis.projectorValuationModel := by
  have established :=
    analysis.finite_coloring_calculation_establishes_shared_projector_obstruction
      referenceAvailable calculation
  exact
    analysis.toProjectorValuationScenario
      |>.established_obstruction_and_grounding_establish_theory_model_grounded_obstruction
        analysis.projectorValuationModel
          analysis.toProjectorValuationInterpretation
            established
              (analysis
                |>.kochen_specker_projector_model_inputs_establish_theory_model_grounding
                  ⟨calculation.1, calculation.2.1.1, calculation.2.1.2⟩
                    referenceAvailable
                  embeddingProducesColoring spinRealization measurementBridge)

theorem grounded_finite_coloring_route_transfers_every_shared_projector_claim
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (grounded :
      analysis.toProjectorValuationScenario
        |>.TheoryModelGroundedProjectorValuationObstructionAt
          analysis.toProjectorValuationInterpretation
          .spinOneQuantumTheory
          .selectedOrthoheliumMeasurementSituation
          analysis.projectorValuationModel) :
    ∀ claim,
      (analysis.toProjectorValuationScenario
        |>.toTheoryModelContext analysis.toProjectorValuationInterpretation
        |>.theoryEntails
          (projectorValuationTheoryAt
            KochenSpeckerProjectorTheory.spinOneQuantumTheory
            analysis.toProjectorValuationScenario)
          claim ()) ∧
        (analysis.toProjectorValuationScenario
        |>.toTheoryModelContext analysis.toProjectorValuationInterpretation
        |>.trueIn
          (projectorValuationWorldAt
            KochenSpeckerProjectorWorld.selectedOrthoheliumMeasurementSituation
            analysis.toProjectorValuationScenario)
          claim ()) :=
  analysis.toProjectorValuationScenario
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      analysis.projectorValuationModel grounded

theorem finite_coloring_calculation_excludes_context_independent_values
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation) :
    ¬analysis.toProjectorValuationScenario.HasContextIndependentModel :=
  analysis.toProjectorValuationScenario
    |>.established_route_excludes_context_independent_model
      analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_establishes_shared_projector_obstruction
            referenceAvailable calculation)

/--
Sections 2-3, pp. 67-70: the finite coloring obstruction does not construct a
contextual hidden-variable model. It proves the conditional statement that
any context-indexed values satisfying every complete orthogonal context must
vary for at least one projector between two available contexts.
-/
theorem locally_consistent_projector_values_must_vary_between_contexts
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      analysis.ProjectorReferenceContextsAvailable)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (hiddenState : HiddenState)
    (satisfies :
      analysis.toProjectorValuationScenario
        |>.SatisfiesEveryCompleteContext hiddenState) :
    analysis.toProjectorValuationScenario.toContextualityScenario
      |>.HasContextualValue hiddenState :=
  analysis.toProjectorValuationScenario
    |>.established_route_forces_contextual_value_in_every_locally_consistent_model
      analysis.projectorValuationModel
        (analysis
          |>.finite_coloring_calculation_establishes_shared_projector_obstruction
            referenceAvailable calculation)
        hiddenState satisfies

theorem every_global_prediction_is_contradicted_by_a_testable_context
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (measurementBridge : analysis.RhombicFieldMeasurementBridge)
    (hiddenState : HiddenState) :
    analysis.PredictionContradictedByTestableContext hiddenState := by
  classical
  have noGlobal :=
    calculation.2.2 (analysis.globalProjectorPrediction hiddenState)
  by_contra noWitness
  apply noGlobal
  intro context complete
  by_contra notExactlyOne
  exact
    noWitness
      ⟨context, complete, (measurementBridge context complete).1,
        (measurementBridge context complete).2, notExactlyOne⟩

theorem spin_one_realization_and_finite_obstruction_give_physical_no_go
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (spinRealization : analysis.SpinOneOperatorRealizationCalculation)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (measurementBridge : analysis.RhombicFieldMeasurementBridge) :
    analysis.orthoheliumPrepared analysis.selectedSpinOneState ∧
      analysis.spinOneSector analysis.selectedSpinOneState ∧
        (∀ direction,
          analysis.representsZeroSpinAt
            (analysis.zeroSpinProposition direction) direction
            analysis.selectedSpinOneState) ∧
          ∀ hiddenState,
            analysis.PredictionContradictedByTestableContext hiddenState := by
  exact
    ⟨spinRealization.1, spinRealization.2.1,
      spinRealization.2.2.1,
      fun hiddenState =>
        analysis.every_global_prediction_is_contradicted_by_a_testable_context
          calculation measurementBridge hiddenState⟩

theorem proposed_orthohelium_test_retains_experimental_qualification
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.ExperimentalQualificationCalculation) :
    analysis.relatedRhombicExperimentAgreesAt
        analysis.selectedSpinOneState ∧
      ¬analysis.directOrthoheliumExperimentPerformedAt
        analysis.selectedSpinOneState ∧
          analysis.SourceNickelCrystalComparisonAt :=
  calculation

theorem nickel_evidence_retains_fixed_field_and_unperformed_adjustable_test
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.ExperimentalQualificationCalculation) :
    analysis.relatedRhombicExperimentAgreesAt analysis.selectedSpinOneState /\
      ¬analysis.directOrthoheliumExperimentPerformedAt
          analysis.selectedSpinOneState /\
        analysis.sourceSpinOne.nickelComparisonFieldOrigin =
            .fixedNickelCrystal /\
          analysis.sourceSpinOne.nickelFieldSwitchable = false /\
            analysis.sourceSpinOne.nickelFieldRotatable = false /\
              analysis.sourceSpinOne.orthoheliumFieldOrigin =
                  .externallyApplied /\
                analysis.sourceSpinOne.orthoheliumFieldSwitchable = true /\
                  analysis.sourceSpinOne.orthoheliumFieldRotatable = true :=
  ⟨calculation.1, calculation.2.1, calculation.2.2⟩

theorem finite_coloring_obstruction_excludes_commutative_homomorphic_image
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (imageProducesColoring :
      analysis.CommutativeHomomorphicImageProducesProjectorColoring) :
    analysis.FiniteObstructionExcludesCommutativeHomomorphicImage := by
  intro image
  obtain ⟨assignment, globalColoring⟩ :=
    imageProducesColoring image
  exact calculation.2.2 assignment globalColoring

theorem observable_splitting_does_not_evade_the_obstruction
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (reduction : analysis.HomomorphicRelationReductionCalculation)
    (noImage :
      analysis.FiniteObstructionExcludesCommutativeHomomorphicImage) :
    ¬analysis.nontrivialHomomorphicRelationExistsAt
      analysis.selectedSpinOneState := by
  intro relation
  exact noImage (reduction relation)

theorem spin_half_model_is_a_positive_restricted_classical_case
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.SpinHalfClassicalModelCalculation) :
    ∀ state,
      analysis.SuccessfulClassicalReinterpretationAt state := by
  intro state
  exact
    ⟨calculation.1 state,
      fun hiddenState => (calculation.2 hiddenState).1⟩

theorem spin_half_model_covers_probabilities_at_and_between_experiments
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (modelCalculation : analysis.SpinHalfClassicalModelCalculation)
    (individualExperimentBridge :
      analysis.StaticModelProducesIndividualExperimentProbabilities)
    (stationarity : analysis.FreeSpinStationarityCalculation)
    (propagationBridge :
      analysis.StationarityPreservesProbabilitiesBetweenExperiments) :
    ∀ state,
      analysis.SequentialExperimentProbabilityAdequacyAt state := by
  intro state
  constructor
  · exact
      individualExperimentBridge state
        (analysis.spin_half_model_is_a_positive_restricted_classical_case
          modelCalculation state)
  · exact propagationBridge state (stationarity state)

theorem spin_half_model_identifies_von_neumanns_extra_premise
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (modelCalculation : analysis.SpinHalfClassicalModelCalculation)
    (noGo : analysis.VonNeumannNoGoCalculation) :
    analysis.PreservesCompatibleAlgebraAt
        analysis.selectedSpinHalfHiddenState ∧
      ¬analysis.PreservesUnrestrictedAdditivityAt
        analysis.selectedSpinHalfHiddenState := by
  constructor
  · exact (modelCalculation.2 analysis.selectedSpinHalfHiddenState).2
  · intro unrestricted
    exact
      noGo analysis.selectedSpinHalfHiddenState
        (modelCalculation.2 analysis.selectedSpinHalfHiddenState).1
        unrestricted

theorem finite_obstruction_yields_classical_quantum_logic_separation
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation : analysis.Finite117DirectionObstructionCalculation)
    (bridge : analysis.ColoringObstructionToQuantumLogicBridge) :
    analysis.QuantumLogicSeparation :=
  bridge calculation.2.2

theorem quantum_logic_separation_exhibits_a_classical_tautology_failure
    (analysis :
      HiddenVariableAnalysis State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (separation : analysis.QuantumLogicSeparation) :
    ∃ formula,
      analysis.classicalTautology formula ∧
        analysis.meaningfullyQuantumRefutable formula :=
  separation

end HiddenVariableAnalysis

namespace Countermodels

open HiddenVariableAnalysis

/-- A concrete three-direction spin-one frame, distinct from the 117-ray graph. -/
def sourceSpinMatrix (direction : Fin 3) :
    Matrix (Fin 3) (Fin 3) Complex :=
  if direction = 0 then canonicalSpinOneX
  else if direction = 1 then canonicalSpinOneY
  else canonicalSpinOneZ

/-- Three distinguishable rhombic coefficients in the selected physical frame. -/
def sourceRhombicCoefficient (direction : Fin 3) : Real :=
  if direction = 0 then 1 else if direction = 1 then 2 else 4

def physicalSpinOneReadout : SpinOneSourceReadout (Fin 3) Unit (Fin 3) where
  selectedDirections := Finset.univ
  directionCoordinates := fun direction coordinate =>
    if direction = coordinate then 1 else 0
  spinMatrixAt := sourceSpinMatrix
  squaredSpinMatrixAt := fun direction =>
    sourceSpinMatrix direction * sourceSpinMatrix direction
  zeroSpinMatrixAt := fun direction =>
    1 - sourceSpinMatrix direction * sourceSpinMatrix direction
  nonzeroSpinMatrixAt := fun direction =>
    sourceSpinMatrix direction * sourceSpinMatrix direction
  projectorMatrixAt := fun projector =>
    1 - sourceSpinMatrix projector * sourceSpinMatrix projector
  frameDirectionAt := fun _ direction => direction
  rhombicCoefficientAt := fun _ direction => sourceRhombicCoefficient direction
  rhombicHamiltonianAt := fun _ =>
    Complex.ofReal (sourceRhombicCoefficient 0) •
        (sourceSpinMatrix 0 * sourceSpinMatrix 0) +
      Complex.ofReal (sourceRhombicCoefficient 1) •
          (sourceSpinMatrix 1 * sourceSpinMatrix 1) +
        Complex.ofReal (sourceRhombicCoefficient 2) •
          (sourceSpinMatrix 2 * sourceSpinMatrix 2)
  rhombicEigenvalueAt := fun _ zeroDirection =>
    (∑ direction : Fin 3, sourceRhombicCoefficient direction) -
      sourceRhombicCoefficient zeroDirection
  measuredSquaredSpinAt := fun _ zeroDirection direction =>
    if direction = zeroDirection then 0 else 1
  principalQuantumNumber := 2
  orbitalAngularMomentum := 0
  totalSpinQuantumNumber := 1
  orthoheliumFieldOrigin := .externallyApplied
  nickelComparisonFieldOrigin := .fixedNickelCrystal
  orthoheliumFieldSwitchable := true
  orthoheliumFieldRotatable := true
  nickelFieldSwitchable := false
  nickelFieldRotatable := false

def physicalSpinOneAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit where
  quantumExpectation := fun _ _ => 0
  hiddenAverage := fun _ _ => 0
  hiddenValue := fun _ _ => 0
  functionObservable := fun _ _ => ()
  commeasurable := fun _ _ => True
  sumObservable := fun _ _ => ()
  productObservable := fun _ _ => ()
  projectorAvailableIn := fun _ _ => True
  completeProjectorContext := fun _ => True
  projectorValue := fun _ projector _ => decide (projector = 0)
  referenceContext := fun _ => ()
  finiteDirectionCount := 117
  sourceSpinOne := physicalSpinOneReadout
  zeroSpinProposition := id
  representsZeroSpinAt := fun projector direction _ => projector = direction
  orthogonalTriple := fun first second third =>
    first = 0 ∧ second = 1 ∧ third = 2
  contextOfTriple := fun _ _ _ => ()
  selectedGeneralState := ()
  selectedSpinOneState := ()
  selectedSpinHalfHiddenState := ()
  reproducesIndividualExperimentProbabilitiesAt := fun _ => True
  stationaryFreeSpinAt := fun _ => True
  probabilitiesRemainConstantBetweenExperimentsAt := fun _ => True
  orthoheliumPrepared := fun _ => True
  spinOneSector := fun _ => True
  rhombicFieldMeasurement := fun _ => True
  relatedRhombicExperimentAgreesAt := fun _ => True
  directOrthoheliumExperimentPerformedAt := fun _ => False
  commutativeEmbeddingExistsAt := fun _ => False
  commutativeHomomorphicImageExistsAt := fun _ => False
  nontrivialHomomorphicRelationExistsAt := fun _ => False
  classicalTautology := fun _ => True
  meaningfullyQuantumRefutable := fun _ => False

/- The sector labels, noncommuting operators, and zero-spin polarity coexist. -/
set_option maxHeartbeats 4000000 in
theorem physical_spin_one_source_sector_and_operator_algebra_are_nonvacuous :
    physicalSpinOneAnalysis.SourceOrthoheliumSpinOneSectorAt ∧
      physicalSpinOneAnalysis.SourceSpinOneProjectorAlgebraAt ∧
        physicalSpinOneAnalysis.SourceOrthogonalSquaredSpinRelationsAt := by
  constructor
  · norm_num [SourceOrthoheliumSpinOneSectorAt, physicalSpinOneAnalysis,
      physicalSpinOneReadout]
  constructor
  · intro direction _membership
    fin_cases direction <;>
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
        ext first second <;> fin_cases first <;> fin_cases second <;>
          simp [physicalSpinOneAnalysis, physicalSpinOneReadout,
            sourceSpinMatrix, canonicalSpinOneX, canonicalSpinOneY,
            canonicalSpinOneZ, Complex.I_mul_I, Matrix.mul_apply,
            Fin.sum_univ_succ, Matrix.one_apply, Finset.filter_singleton,
            show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide]
  · intro first second third orthogonal
    change first = 0 ∧ second = 1 ∧ third = 2 at orthogonal
    obtain ⟨rfl, rfl, rfl⟩ := orthogonal
    have commuting :=
      canonical_squared_spin_components_commute_and_have_one_zero_projector
    have casimir :=
      canonical_spin_one_matrices_realize_source_commutators_and_casimir.2.2.2
    simpa [physicalSpinOneAnalysis, physicalSpinOneReadout, sourceSpinMatrix,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
      using ⟨commuting.1, commuting.2.1, commuting.2.2.1,
        casimir, commuting.2.2.2⟩

/-- One physical frame realizes the source coefficients, Hamiltonian, and lines. -/
theorem physical_rhombic_hamiltonian_and_three_line_readout_are_nonvacuous :
    physicalSpinOneAnalysis.SourceRhombicCoefficientDomainAt () ∧
      physicalSpinOneAnalysis.SourceSpinOneFrameCommutationRelationsAt () ∧
        physicalSpinOneAnalysis.SourceRhombicSpinHamiltonianAt () ∧
          physicalSpinOneAnalysis.SourceRhombicSpectroscopyReadoutAt () ∧
            physicalSpinOneAnalysis.SourceNickelCrystalComparisonAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [SourceRhombicCoefficientDomainAt, physicalSpinOneAnalysis,
      physicalSpinOneReadout, sourceRhombicCoefficient,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
  · have commutators :=
      canonical_spin_one_matrices_realize_source_commutators_and_casimir
    simpa [SourceSpinOneFrameCommutationRelationsAt, physicalSpinOneAnalysis,
      physicalSpinOneReadout, sourceSpinMatrix,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
      using ⟨commutators.1, commutators.2.1, commutators.2.2.1⟩
  · rfl
  · intro zeroDirection
    exact ⟨rfl, fun _ => rfl⟩
  · norm_num [SourceNickelCrystalComparisonAt, physicalSpinOneAnalysis,
      physicalSpinOneReadout]

/-- A numeric 117 label cannot replace 117 actual normalized selected rays. -/
theorem reported_117_count_does_not_supply_actual_117_direction_geometry :
    (physicalSpinOneAnalysis.finiteDirectionCount = 117 ∧
      physicalSpinOneAnalysis.sourceSpinOne.selectedDirections.card = 3) ∧
        ¬physicalSpinOneAnalysis.SourceFinite117DirectionGeometryAt := by
  constructor
  · constructor
    · rfl
    · norm_num [physicalSpinOneAnalysis, physicalSpinOneReadout]
  · intro geometry
    have cardinality := geometry.1
    norm_num [physicalSpinOneAnalysis, physicalSpinOneReadout] at cardinality

def incorrectSquaredSpinReadout : SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with squaredSpinMatrixAt := fun _ => 0 }

def incorrectSquaredSpinAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with sourceSpinOne := incorrectSquaredSpinReadout }

/-- The quantum-number labels do not imply the actual squared-spin matrices. -/
theorem spin_one_sector_labels_do_not_supply_squared_spin_operator_algebra :
    incorrectSquaredSpinAnalysis.SourceOrthoheliumSpinOneSectorAt ∧
      ¬incorrectSquaredSpinAnalysis.SourceSpinOneProjectorAlgebraAt := by
  constructor
  · norm_num [SourceOrthoheliumSpinOneSectorAt, incorrectSquaredSpinAnalysis,
      incorrectSquaredSpinReadout, physicalSpinOneReadout]
  · intro algebra
    have member : (0 : Fin 3) ∈
        incorrectSquaredSpinAnalysis.sourceSpinOne.selectedDirections := by
      simp [incorrectSquaredSpinAnalysis, incorrectSquaredSpinReadout,
        physicalSpinOneReadout]
    have squared := (algebra (0 : Fin 3) member).1
    have entry := congrFun (congrFun squared (1 : Fin 3)) (1 : Fin 3)
    norm_num [incorrectSquaredSpinAnalysis, incorrectSquaredSpinReadout,
      physicalSpinOneReadout, sourceSpinMatrix, canonicalSpinOneX,
      Complex.I_mul_I] at entry
    have contradiction : (0 : Complex) ≠ 1 := by norm_num
    exact contradiction entry

def incorrectZeroSpinReadout : SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with
    zeroSpinMatrixAt := fun direction =>
      sourceSpinMatrix direction * sourceSpinMatrix direction }

def incorrectZeroSpinAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with sourceSpinOne := incorrectZeroSpinReadout }

/-- Identifying the zero-spin projector with S^2 reverses its physical meaning. -/
theorem nonzero_squared_spin_does_not_represent_the_zero_spin_projector :
    (incorrectZeroSpinAnalysis.SourceOrthoheliumSpinOneSectorAt ∧
      incorrectZeroSpinAnalysis.sourceSpinOne.zeroSpinMatrixAt 0 =
        incorrectZeroSpinAnalysis.sourceSpinOne.nonzeroSpinMatrixAt 0) ∧
          ¬incorrectZeroSpinAnalysis.SourceSpinOneProjectorAlgebraAt := by
  constructor
  · constructor
    · norm_num [SourceOrthoheliumSpinOneSectorAt, incorrectZeroSpinAnalysis,
        incorrectZeroSpinReadout, physicalSpinOneReadout]
    · rfl
  · intro algebra
    have member : (0 : Fin 3) ∈
        incorrectZeroSpinAnalysis.sourceSpinOne.selectedDirections := by
      simp [incorrectZeroSpinAnalysis, incorrectZeroSpinReadout,
        physicalSpinOneReadout]
    have polarity := (algebra (0 : Fin 3) member).2.2.1
    have entry := congrFun (congrFun polarity (0 : Fin 3)) (0 : Fin 3)
    norm_num [incorrectZeroSpinAnalysis, incorrectZeroSpinReadout,
      physicalSpinOneReadout, sourceSpinMatrix, canonicalSpinOneX,
      Complex.I_mul_I] at entry

def incorrectRhombicHamiltonianReadout :
    SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with rhombicHamiltonianAt := fun _ => 0 }

def incorrectRhombicHamiltonianAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with
    sourceSpinOne := incorrectRhombicHamiltonianReadout }

/-- Distinct coefficients still require the actual quadratic spin Hamiltonian. -/
theorem distinct_coefficients_do_not_supply_rhombic_spin_hamiltonian :
    incorrectRhombicHamiltonianAnalysis.SourceRhombicCoefficientDomainAt () ∧
      ¬incorrectRhombicHamiltonianAnalysis.SourceRhombicSpinHamiltonianAt () := by
  constructor
  · norm_num [SourceRhombicCoefficientDomainAt,
      incorrectRhombicHamiltonianAnalysis, incorrectRhombicHamiltonianReadout,
      physicalSpinOneAnalysis, physicalSpinOneReadout,
      sourceRhombicCoefficient,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
  · intro hamiltonian
    have entry :=
      congrFun (congrFun hamiltonian (0 : Fin 3)) (0 : Fin 3)
    norm_num [incorrectRhombicHamiltonianAnalysis,
      incorrectRhombicHamiltonianReadout, physicalSpinOneReadout,
      sourceRhombicCoefficient, sourceSpinMatrix, canonicalSpinOneX,
      canonicalSpinOneY, canonicalSpinOneZ, Complex.I_mul_I,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at entry
    have contradiction : (0 : Complex) ≠ 2 + 4 * 1 := by norm_num
    exact contradiction entry

def incorrectRhombicSpectroscopyReadout :
    SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with rhombicEigenvalueAt := fun _ _ => 0 }

def incorrectRhombicSpectroscopyAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with
    sourceSpinOne := incorrectRhombicSpectroscopyReadout }

/-- Writing the right Hamiltonian does not independently measure its spectrum. -/
theorem rhombic_hamiltonian_does_not_supply_spectroscopic_outcomes :
    incorrectRhombicSpectroscopyAnalysis.SourceRhombicSpinHamiltonianAt () ∧
      ¬incorrectRhombicSpectroscopyAnalysis.SourceRhombicSpectroscopyReadoutAt
        () := by
  constructor
  · rfl
  · intro spectroscopy
    have firstLine := (spectroscopy (0 : Fin 3)).1
    norm_num [incorrectRhombicSpectroscopyAnalysis,
      incorrectRhombicSpectroscopyReadout, physicalSpinOneReadout,
      sourceRhombicCoefficient, Fin.sum_univ_succ,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at firstLine
    have contradiction : (0 : Real) ≠ 6 := by norm_num
    exact contradiction firstLine

def degenerateRhombicReadout : SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with
    rhombicCoefficientAt := fun _ _ => 1
    rhombicEigenvalueAt := fun _ _ => 2 }

def degenerateRhombicAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with sourceSpinOne := degenerateRhombicReadout }

/-- Three formally listed branches need not be three distinguishable lines. -/
theorem degenerate_rhombic_branches_do_not_supply_distinct_measurements :
    (degenerateRhombicAnalysis.SourceRhombicSpectroscopyReadoutAt () ∧
      degenerateRhombicAnalysis.sourceSpinOne.rhombicEigenvalueAt () 0 =
        degenerateRhombicAnalysis.sourceSpinOne.rhombicEigenvalueAt () 1) ∧
          ¬degenerateRhombicAnalysis.SourceRhombicCoefficientDomainAt () := by
  constructor
  · constructor
    · intro zeroDirection
      constructor
      · norm_num [degenerateRhombicAnalysis, degenerateRhombicReadout,
          Fin.sum_univ_succ]
        rfl
      · intro direction
        rfl
    · rfl
  · intro domain
    exact domain.2.1 rfl

def reversedSpinFrameReadout : SpinOneSourceReadout (Fin 3) Unit (Fin 3) :=
  { physicalSpinOneReadout with
    spinMatrixAt := fun direction =>
      if direction = 0 then -canonicalSpinOneX else sourceSpinMatrix direction }

def reversedSpinFrameAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with sourceSpinOne := reversedSpinFrameReadout }

/-- Correct squared-spin outcomes do not imply the oriented spin Lie algebra. -/
theorem squared_spin_relations_do_not_supply_spin_one_frame_commutators :
    (reversedSpinFrameAnalysis.SourceOrthogonalSquaredSpinRelationsAt ∧
      reversedSpinFrameAnalysis.SourceRhombicCoefficientDomainAt ()) ∧
        ¬reversedSpinFrameAnalysis.SourceSpinOneFrameCommutationRelationsAt () := by
  constructor
  · exact
      ⟨physical_spin_one_source_sector_and_operator_algebra_are_nonvacuous.2.2,
        physical_rhombic_hamiltonian_and_three_line_readout_are_nonvacuous.1⟩
  · intro commutators
    have first := commutators.1
    have entry := congrFun (congrFun first (0 : Fin 3)) (1 : Fin 3)
    norm_num [reversedSpinFrameAnalysis, reversedSpinFrameReadout,
      physicalSpinOneReadout, sourceSpinMatrix, spinOneOperatorCommutator,
      canonicalSpinOneX, canonicalSpinOneY, canonicalSpinOneZ,
      Complex.I_mul_I,
      show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] at entry

def nonmeasuringSpinOneAnalysis :
    HiddenVariableAnalysis Unit Unit Unit (Fin 3) Unit (Fin 3) Unit :=
  { physicalSpinOneAnalysis with rhombicFieldMeasurement := fun _ => False }

/-- Operator and spectral calculations do not independently perform a test. -/
theorem spin_operators_and_spectrum_do_not_supply_measurement_bridge :
    (nonmeasuringSpinOneAnalysis.SourceSpinOneFrameCommutationRelationsAt () ∧
      nonmeasuringSpinOneAnalysis.SourceRhombicSpinHamiltonianAt () ∧
        nonmeasuringSpinOneAnalysis.SourceRhombicSpectroscopyReadoutAt ()) ∧
          ¬nonmeasuringSpinOneAnalysis.RhombicFieldMeasurementBridge := by
  have physical := physical_rhombic_hamiltonian_and_three_line_readout_are_nonvacuous
  constructor
  · exact ⟨physical.2.1, physical.2.2.1, physical.2.2.2.1⟩
  · intro bridge
    exact (bridge () trivial).1

/-- Nickel's crystalline field cannot stand in for the proposed adjustable field. -/
theorem fixed_nickel_field_is_not_an_adjustable_orthohelium_field :
    physicalSpinOneAnalysis.SourceNickelCrystalComparisonAt ∧
      ¬(physicalSpinOneAnalysis.sourceSpinOne.nickelFieldSwitchable = true ∧
        physicalSpinOneAnalysis.sourceSpinOne.nickelFieldRotatable = true) := by
  norm_num [SourceNickelCrystalComparisonAt, physicalSpinOneAnalysis,
    physicalSpinOneReadout]

/-- The actual unit spin-one component separates source physics from a typo. -/
theorem printed_longitudinal_matrix_is_not_the_physical_spin_one_component :
    ((canonicalSpinOneZ * canonicalSpinOneZ) (0 : Fin 3) (0 : Fin 3) = 1) ∧
      ¬(sourcePrintedLongitudinalSpinMatrix (0 : Fin 3) (0 : Fin 3) = 1) := by
  constructor
  · norm_num [canonicalSpinOneZ, Complex.I_mul_I]
    rfl
  · exact printed_longitudinal_prefactor_is_not_a_unit_spin_one_eigenvalue

inductive TestObservable where
  | base
  | squared
deriving DecidableEq

def hiddenValue : TestObservable → Real
  | .base => 2
  | .squared => 3

def functionObservable :
    (Real → Real) → TestObservable → TestObservable :=
  fun _ _ => .squared

def StatisticalAgreement : Prop :=
  hiddenValue .base = 2

def FunctionalPreservation : Prop :=
  hiddenValue (functionObservable (fun value => value * value) .base) =
    hiddenValue .base * hiddenValue .base

theorem statistical_agreement_does_not_preserve_observable_functions :
    StatisticalAgreement ∧ ¬FunctionalPreservation := by
  constructor
  · norm_num [StatisticalAgreement, hiddenValue]
  · norm_num [FunctionalPreservation, functionObservable, hiddenValue]

inductive AdditiveObservable where
  | first
  | second
  | sum
deriving DecidableEq

def additiveValue : AdditiveObservable → Real
  | .first => 0
  | .second => 0
  | .sum => 1

def CompatibleAdditivity : Prop :=
  additiveValue .first + additiveValue .second = 0

def UnrestrictedAdditivity : Prop :=
  additiveValue .sum =
    additiveValue .first + additiveValue .second

theorem compatible_relations_do_not_imply_unrestricted_additivity :
    CompatibleAdditivity ∧ ¬UnrestrictedAdditivity := by
  norm_num [CompatibleAdditivity, UnrestrictedAdditivity, additiveValue]

inductive ExperimentStage where
  | first
  | second
deriving DecidableEq

def modeledProbability : ExperimentStage → Nat
  | .first => 1
  | .second => 0

def targetProbability : ExperimentStage → Nat :=
  modeledProbability

def ReproducesEveryIndividualExperiment : Prop :=
  ∀ stage, modeledProbability stage = targetProbability stage

def ProbabilitiesRemainConstantBetweenExperiments : Prop :=
  modeledProbability .first = modeledProbability .second

theorem individual_experiment_probabilities_do_not_determine_propagation :
    ReproducesEveryIndividualExperiment ∧
      ¬ProbabilitiesRemainConstantBetweenExperiments := by
  constructor
  · intro stage
    rfl
  · norm_num
      [ProbabilitiesRemainConstantBetweenExperiments, modeledProbability]

inductive TestContext where
  | one
deriving DecidableEq

def completeButUntestable : TestContext → Prop
  | .one => True

def testable : TestContext → Prop
  | .one => False

theorem coloring_failure_without_measurement_bridge_is_not_a_test :
    (∃ context, completeButUntestable context) ∧
      ¬∀ context, completeButUntestable context → testable context := by
  constructor
  · exact ⟨.one, trivial⟩
  · intro bridge
    exact bridge .one trivial

end Countermodels

end PhysicsLogic.Papers.KochenSpecker1967
