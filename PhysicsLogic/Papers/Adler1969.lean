import PhysicsLogic.Framework.QuantumCurrentAnomaly
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Logic of Adler's 1969 Axial-Vector Anomaly Paper

This module parses the principal logical routes of Adler's original
*Axial-Vector Vertex in Spinor Electrodynamics*. It distinguishes the formal
field-equation identities from their perturbative failure, the physical
selection of the vector-gauge-invariant triangle prescription, the resulting
renormalization and neutrino-scattering consequences, the massless
gamma-five-invariance/current-conservation mismatch, and the modified PCAC
two-photon-decay argument.

Loop integrations, regulator calculations, asymptotic estimates,
renormalization calculations, and decay-amplitude calculations remain
explicit proposition-valued hypotheses. Lean checks their logical use.

The expected triangle Ward identity (21), actual surface-term equation (22),
principal anomalous divergence equation (30), and vertex identity (32) are
retained below as value-level propositions. Their mass terms, coefficients,
momentum-epsilon contraction, inverse-propagator terms, and normal-ordered
field-strength product remain visible even though the loop integration
establishing those formulas is imported.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Adler1969

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

universe
  uRegime uCurrent uIdentity uDiagram uPrescription uTerm
  uVertex uProcess uModel uDecay uPoint

structure AdlerTypes where
  Regime : Type uRegime
  Current : Type uCurrent
  Identity : Type uIdentity
  Diagram : Type uDiagram
  Prescription : Type uPrescription
  Term : Type uTerm
  Vertex : Type uVertex
  Process : Type uProcess
  Model : Type uModel
  Decay : Type uDecay
  Point : Type uPoint

/--
Original journal pp. 2429-2430, equations (21)-(22) and (32). The readout
keeps the selected triangle momentum contraction, the epsilon-contracted
surface term, and the corresponding vertex identity as values. Equation
(21) is retained separately as the expected Ward identity, not as a premise
that may be conjoined with Adler's actual equation (22).
-/
structure TriangleWardFormulaReadout where
  bareMassValue : Real
  bareFineStructureConstantValue : Real
  firstPhotonMomentumValueAt : Fin 4 → Real
  secondPhotonMomentumValueAt : Fin 4 → Real
  leviCivitaValueAt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Real
  coordinatePairSumValueAt :
    (Fin 4 → Fin 4 → Complex) → Complex
  triangleDivergenceValueAt : Fin 4 → Fin 4 → Complex
  pseudoscalarTriangleValueAt : Fin 4 → Fin 4 → Complex
  triangleAnomalyValueAt : Fin 4 → Fin 4 → Complex
  vertexMomentumContractionValue : Complex
  pseudoscalarVertexValue : Complex
  anomalyVertexValue : Complex
  incomingInversePropagatorTermValue : Complex
  outgoingInversePropagatorTermValue : Complex

namespace TriangleWardFormulaReadout

/--
The selected triangle has at least one nonzero anomalous surface-term
component, so equation (22) can genuinely obstruct the expected equation
(21).
-/
def FormulaDomainAt (readout : TriangleWardFormulaReadout) : Prop :=
  ∃ sigma rho : Fin 4,
    readout.triangleAnomalyValueAt sigma rho ≠ 0

/--
Original p. 2429, equation (21): the axial Ward identity would require the
triangle divergence to equal only the pseudoscalar mass term.
-/
def EquationTwentyOneExpectedWardIdentityAt
    (readout : TriangleWardFormulaReadout) : Prop :=
  ∀ sigma rho : Fin 4,
    readout.triangleDivergenceValueAt sigma rho =
      (2 : Complex) * Complex.ofReal readout.bareMassValue *
        readout.pseudoscalarTriangleValueAt sigma rho

/--
The explicit `8 pi^2 k_1^alpha k_2^beta epsilon_(alpha beta sigma rho)`
component appearing in original p. 2429, equation (22).
-/
def EquationTwentyTwoAnomalyContractionAt
    (readout : TriangleWardFormulaReadout) : Prop :=
  ∀ sigma rho : Fin 4,
    readout.triangleAnomalyValueAt sigma rho =
      Complex.ofReal (8 * Real.pi ^ 2) *
        readout.coordinatePairSumValueAt (fun alpha beta =>
          Complex.ofReal
            (readout.firstPhotonMomentumValueAt alpha *
              readout.secondPhotonMomentumValueAt beta *
                readout.leviCivitaValueAt alpha beta sigma rho))

/--
Original p. 2429, equation (22): the actual vector-gauge-invariant triangle
divergence equals the pseudoscalar mass term plus the anomalous surface term.
-/
def EquationTwentyTwoActualTriangleAt
    (readout : TriangleWardFormulaReadout) : Prop :=
  ∀ sigma rho : Fin 4,
    readout.triangleDivergenceValueAt sigma rho =
      (2 : Complex) * Complex.ofReal readout.bareMassValue *
          readout.pseudoscalarTriangleValueAt sigma rho +
        readout.triangleAnomalyValueAt sigma rho

/--
Original p. 2430, equation (32): the axial-vertex Ward identity contains the
mass term, the `-i (alpha_0 / 4 pi)` anomaly vertex, and both inverse
propagator terms.
-/
def EquationThirtyTwoVertexWardIdentityAt
    (readout : TriangleWardFormulaReadout) : Prop :=
  readout.vertexMomentumContractionValue =
    (2 : Complex) * Complex.ofReal readout.bareMassValue *
        readout.pseudoscalarVertexValue -
      Complex.I *
          Complex.ofReal
            (readout.bareFineStructureConstantValue / (4 * Real.pi)) *
        readout.anomalyVertexValue +
      readout.incomingInversePropagatorTermValue +
        readout.outgoingInversePropagatorTermValue

def SourceFormulaAt (readout : TriangleWardFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwentyTwoAnomalyContractionAt /\
      readout.EquationTwentyTwoActualTriangleAt /\
        readout.EquationThirtyTwoVertexWardIdentityAt

/--
The nonzero surface term in equation (22) blocks the expected equation (21);
the failed Ward identity is therefore a consequence of the retained value
formula, not a free label.
-/
theorem equation_twenty_two_blocks_expected_equation_twenty_one
    (readout : TriangleWardFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    ¬readout.EquationTwentyOneExpectedWardIdentityAt := by
  rcases formulas.1 with ⟨sigma, rho, anomalyNonzero⟩
  intro expected
  have expectedAt := expected sigma rho
  have actualAt := formulas.2.2.1 sigma rho
  have same :
      (2 : Complex) * Complex.ofReal readout.bareMassValue *
          readout.pseudoscalarTriangleValueAt sigma rho =
        (2 : Complex) * Complex.ofReal readout.bareMassValue *
            readout.pseudoscalarTriangleValueAt sigma rho +
          readout.triangleAnomalyValueAt sigma rho := by
    calc
      (2 : Complex) * Complex.ofReal readout.bareMassValue *
            readout.pseudoscalarTriangleValueAt sigma rho =
          readout.triangleDivergenceValueAt sigma rho :=
        expectedAt.symm
      _ = (2 : Complex) * Complex.ofReal readout.bareMassValue *
            readout.pseudoscalarTriangleValueAt sigma rho +
          readout.triangleAnomalyValueAt sigma rho :=
        actualAt
  have same' :
      (2 : Complex) * Complex.ofReal readout.bareMassValue *
            readout.pseudoscalarTriangleValueAt sigma rho +
          readout.triangleAnomalyValueAt sigma rho =
        (2 : Complex) * Complex.ofReal readout.bareMassValue *
            readout.pseudoscalarTriangleValueAt sigma rho +
          0 := by
    simpa using same.symm
  exact anomalyNonzero (add_left_cancel same')

namespace Countermodels

def NamedTriangleLoopCalculationAt
    (readout : TriangleWardFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedTriangleWardFormula : TriangleWardFormulaReadout where
  bareMassValue := 0
  bareFineStructureConstantValue := 1
  firstPhotonMomentumValueAt := fun _ => 0
  secondPhotonMomentumValueAt := fun _ => 0
  leviCivitaValueAt := fun _ _ _ _ => 0
  coordinatePairSumValueAt := fun _ => 0
  triangleDivergenceValueAt := fun _ _ => 0
  pseudoscalarTriangleValueAt := fun _ _ => 0
  triangleAnomalyValueAt := fun _ _ => 1
  vertexMomentumContractionValue := 0
  pseudoscalarVertexValue := 0
  anomalyVertexValue := 0
  incomingInversePropagatorTermValue := 0
  outgoingInversePropagatorTermValue := 0

/--
A named triangle-loop calculation can have a nonzero anomaly label while
failing Adler's equation (22); the name alone does not supply the printed
Ward formulas.
-/
theorem named_triangle_loop_calculation_does_not_supply_equations_twenty_two_and_thirty_two :
    NamedTriangleLoopCalculationAt wrongNamedTriangleWardFormula /\
      wrongNamedTriangleWardFormula.FormulaDomainAt /\
        ¬wrongNamedTriangleWardFormula.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨0, 0, by norm_num [wrongNamedTriangleWardFormula]⟩
  · exact ⟨0, 0, by norm_num [wrongNamedTriangleWardFormula]⟩
  · intro source
    have actual := source.2.2.1 0 0
    norm_num [EquationTwentyTwoActualTriangleAt,
      wrongNamedTriangleWardFormula] at actual

end Countermodels

end TriangleWardFormulaReadout

/--
Paper-local physical vocabulary. The structure stores physical data and
proposition-valued relations, but no proof of any desired conclusion.
-/
structure AxialVertexFramework (T : AdlerTypes) where
  perturbativeRegime : T.Regime
  masslessRegime : T.Regime
  axialCurrent : T.Current
  axialWardIdentity : T.Identity
  externalLineDiagram : T.Diagram
  triangleDiagram : T.Diagram
  gaugeInvariantPrescription : T.Prescription
  anomalousTerm : T.Term
  axialVertex : T.Vertex
  localNeutrinoLeptonProcess : T.Process
  anomalyCancellingLeptonProcess : T.Process
  sigmaModel : T.Model
  neutralPionTwoPhotonDecay : T.Decay

  bareMassValue : Real
  bareFineStructureConstantValue : Real
  axialCurrentDivergenceValueAt : T.Current → T.Point → Complex
  pseudoscalarDensityValueAt : T.Point → Complex
  normalOrderedFieldStrengthProductValueAt :
    T.Point → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Complex
  leviCivitaValueAt : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Real
  coordinateQuadrupleSumValueAt :
    (Fin 4 → Fin 4 → Fin 4 → Fin 4 → Complex) → Complex
  triangleWardFormulaReadout : TriangleWardFormulaReadout
  triangleWardFormulaRepresentsAt :
    TriangleWardFormulaReadout → T.Diagram → T.Prescription → Prop
  sigmaModelPionMassSquaredValueAt : T.Model → Real
  sigmaModelPionDecayConstantValueAt : T.Model → Real
  sigmaModelPionFieldValueAt : T.Model → T.Point → Complex
  sigmaModelFormalAxialCurrentDivergenceValueAt :
    T.Model → T.Point → Complex
  sigmaModelAxialCurrentDivergenceValueAt :
    T.Model → T.Point → Complex
  sigmaModelFieldStrengthProductValueAt :
    T.Model → T.Point → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Complex

  spinorElectrodynamicsAt : T.Regime → Prop
  perturbationTheoryApplicableAt : T.Regime → Prop
  masslessElectrodynamicsAt : T.Regime → Prop

  classicalCurrentConservedAt : T.Current → T.Regime → Prop
  quantumCurrentConservedAt : T.Current → T.Regime → Prop
  currentHasQuantumAnomalyAt : T.Current → T.Regime → Prop
  formalFieldEquationGivesUsualDivergence :
    T.Current → T.Regime → Prop
  formalWardIdentitySatisfiedAt : T.Identity → T.Regime → Prop
  quantumWardIdentitySatisfiedAt : T.Identity → T.Regime → Prop

  axialVertexAttachedToExternalLine : T.Diagram → Prop
  axialVertexAttachedToClosedLoop : T.Diagram → Prop
  photonLegCount : T.Diagram → Nat
  superficiallyLinearlyDivergent : T.Diagram → Prop
  loopMomentumTranslationAdmissible : T.Diagram → Prop
  prescriptionEvaluatesDiagram :
    T.Prescription → T.Diagram → Prop
  vectorGaugeInvariantPrescriptionFor :
    T.Prescription → T.Diagram → Prop
  prescriptionProducesTerm :
    T.Prescription → T.Diagram → T.Term → Prop
  termAppearsInCurrentDivergence :
    T.Term → T.Current → T.Regime → Prop
  termAppearsInWardIdentity :
    T.Term → T.Identity → T.Regime → Prop

  prescriptionSatisfiesRealPhotonSpinConstraint :
    T.Prescription → T.Diagram → Prop
  prescriptionHasHeavyFermionDecoupling :
    T.Prescription → T.Diagram → Prop
  physicallyAdmissiblePrescription :
    T.Prescription → T.Diagram → Prop
  uniquePhysicalPrescriptionFor :
    T.Prescription → T.Diagram → Prop
  prescriptionRemovesAnomalousTerm :
    T.Prescription → T.Diagram → T.Term → Prop

  anomalousTermCorrectionLogarithmicallyDivergent :
    T.Term → T.Vertex → Prop
  divergenceMultiplicativelyRenormalizable :
    T.Current → T.Regime → Prop
  vertexFiniteAfterExternalWavefunctionRenormalization :
    T.Vertex → T.Regime → Prop
  vertexDivergentAtPerturbativeOrder :
    T.Vertex → Nat → T.Regime → Prop

  localCurrentCurrentDescription : T.Process → Prop
  triangleCanCoupleToProcess : T.Diagram → T.Process → Prop
  radiativeCorrectionsFiniteAtOrder : T.Process → Nat → Prop
  anomalyCancelsBetweenLeptonCurrents : T.Process → Prop
  radiativeCorrectionsFiniteToAllOrders : T.Process → Prop

  lagrangianGammaFiveInvariantAt : T.Regime → Prop
  classicalNoetherConnectionApplicableAt : T.Regime → Prop
  conservedGammaFiveGeneratorExistsAt : T.Regime → Prop
  gammaFiveGeneratorGaugeInvariantAt : T.Regime → Prop

  pcacModelAt : T.Model → T.Regime → Prop
  usualPcacEquationPositedAt : T.Model → T.Regime → Prop
  modifiedPcacEquationHoldsAt :
    T.Model → T.Term → T.Regime → Prop
  anomalousTermInvalidatesUsualPcacAt :
    T.Term → T.Model → T.Regime → Prop
  decayPredictionChangedByModifiedPcac :
    T.Model → T.Decay → Prop
  decayPredictionAgreesWithExperiment :
    T.Model → T.Decay → Prop
  anomalyEquationExactToAllElectromagneticOrdersAt :
    T.Current → T.Regime → Prop

namespace AxialVertexFramework

variable {T : AdlerTypes}

def PerturbativeSetup
    (framework : AxialVertexFramework T) : Prop :=
  framework.spinorElectrodynamicsAt framework.perturbativeRegime ∧
    framework.perturbationTheoryApplicableAt framework.perturbativeRegime

/--
The usual divergence equation and axial Ward identity obtained by formal
equation-of-motion manipulation before the singular triangle is examined.
-/
def FormalIdentityCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.axialVertexAttachedToExternalLine
      framework.externalLineDiagram ∧
    ¬framework.axialVertexAttachedToClosedLoop
      framework.externalLineDiagram ∧
      framework.formalFieldEquationGivesUsualDivergence
        framework.axialCurrent framework.perturbativeRegime ∧
        framework.formalWardIdentitySatisfiedAt
          framework.axialWardIdentity framework.perturbativeRegime

/--
Exact output of the triangle-loop analysis: the two-photon loop is linearly
divergent, loop-momentum translation is inadmissible, and the selected
vector-gauge-invariant prescription produces the extra term.
-/
def TriangleLoopCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.axialVertexAttachedToClosedLoop framework.triangleDiagram ∧
    ¬framework.axialVertexAttachedToExternalLine framework.triangleDiagram ∧
      framework.photonLegCount framework.triangleDiagram = 2 ∧
        framework.superficiallyLinearlyDivergent framework.triangleDiagram ∧
          ¬framework.loopMomentumTranslationAdmissible
              framework.triangleDiagram ∧
            framework.prescriptionEvaluatesDiagram
                framework.gaugeInvariantPrescription
                framework.triangleDiagram ∧
              framework.vectorGaugeInvariantPrescriptionFor
                  framework.gaugeInvariantPrescription
                  framework.triangleDiagram ∧
                framework.prescriptionProducesTerm
                  framework.gaugeInvariantPrescription
                  framework.triangleDiagram framework.anomalousTerm

/--
The epsilon-contracted normal-ordered field-strength product in Adler's
equation (30). The four-index sum is imported mathematics; the displayed
contraction pattern is retained here rather than hidden in an anomaly label.
-/
def equationThirtyFieldStrengthContractionValueAt
    (framework : AxialVertexFramework T) (point : T.Point) : Complex :=
  framework.coordinateQuadrupleSumValueAt (fun mu nu sigma tau =>
    Complex.ofReal (framework.leviCivitaValueAt mu nu sigma tau) *
      framework.normalOrderedFieldStrengthProductValueAt
        point mu nu sigma tau)

/--
Value-level form of Adler's principal equation (30):
`∂_μ j⁵_μ = 2 i m₀ j⁵ + (α₀ / 4π) :F F: ε`.
-/
def equationThirtyAnomalousDivergenceValueAt
    (framework : AxialVertexFramework T) : Prop :=
  ∀ point : T.Point,
    framework.axialCurrentDivergenceValueAt framework.axialCurrent point =
      (2 : Complex) * Complex.I *
          Complex.ofReal framework.bareMassValue *
            framework.pseudoscalarDensityValueAt point +
        Complex.ofReal
            (framework.bareFineStructureConstantValue / (4 * Real.pi)) *
          framework.equationThirtyFieldStrengthContractionValueAt point

/--
The selected original equations (21)-(22), (30), and (32) are bound to the
same triangle diagram, vector-gauge-invariant prescription, bare mass, and
bare fine-structure constant used by the paper-local route.
-/
def SelectedTriangleWardFormulaAt
    (framework : AxialVertexFramework T) : Prop :=
  framework.triangleWardFormulaRepresentsAt
      framework.triangleWardFormulaReadout framework.triangleDiagram
        framework.gaugeInvariantPrescription ∧
    framework.triangleWardFormulaReadout.bareMassValue =
      framework.bareMassValue ∧
      framework.triangleWardFormulaReadout.bareFineStructureConstantValue =
        framework.bareFineStructureConstantValue ∧
        framework.triangleWardFormulaReadout.SourceFormulaAt ∧
          framework.equationThirtyAnomalousDivergenceValueAt

/--
Physical interpretation of the regulator calculation as an anomalous
divergence term and a failed axial Ward identity.
-/
def TriangleDivergenceBridge
    (framework : AxialVertexFramework T) : Prop :=
  framework.PerturbativeSetup →
    framework.TriangleLoopCalculation →
      framework.termAppearsInCurrentDivergence
          framework.anomalousTerm framework.axialCurrent
            framework.perturbativeRegime ∧
        framework.termAppearsInWardIdentity
          framework.anomalousTerm framework.axialWardIdentity
            framework.perturbativeRegime ∧
          ¬framework.quantumWardIdentitySatisfiedAt
            framework.axialWardIdentity framework.perturbativeRegime ∧
            framework.SelectedTriangleWardFormulaAt

def EstablishedTriangleAnomaly
    (framework : AxialVertexFramework T) : Prop :=
  framework.FormalIdentityCalculation ∧
    framework.TriangleLoopCalculation ∧
      framework.termAppearsInCurrentDivergence
          framework.anomalousTerm framework.axialCurrent
            framework.perturbativeRegime ∧
        framework.termAppearsInWardIdentity
          framework.anomalousTerm framework.axialWardIdentity
            framework.perturbativeRegime ∧
          ¬framework.quantumWardIdentitySatisfiedAt
            framework.axialWardIdentity framework.perturbativeRegime ∧
            framework.equationThirtyAnomalousDivergenceValueAt ∧
              framework.SelectedTriangleWardFormulaAt

theorem triangle_divergence_bridge_retains_equation_thirty
    (framework : AxialVertexFramework T)
    (setup : framework.PerturbativeSetup)
    (triangle : framework.TriangleLoopCalculation)
    (bridge : framework.TriangleDivergenceBridge) :
    framework.equationThirtyAnomalousDivergenceValueAt :=
  (bridge setup triangle).2.2.2.2.2.2.2

theorem triangle_diagram_modifies_divergence_and_ward_identity
    (framework : AxialVertexFramework T)
    (setup : framework.PerturbativeSetup)
    (formal : framework.FormalIdentityCalculation)
    (triangle : framework.TriangleLoopCalculation)
    (bridge : framework.TriangleDivergenceBridge)
    (equationThirty :
      framework.equationThirtyAnomalousDivergenceValueAt) :
    framework.EstablishedTriangleAnomaly := by
  have interpreted := bridge setup triangle
  exact
    ⟨formal, triangle, interpreted.1, interpreted.2.1,
      interpreted.2.2.1, equationThirty, interpreted.2.2.2⟩

theorem triangle_anomaly_retains_equation_thirty
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly) :
    framework.equationThirtyAnomalousDivergenceValueAt := by
  rcases anomaly with
    ⟨_formal, _triangle, _divergence, _wardTerm, _failedWard, formula,
      _selectedFormula⟩
  exact formula

/--
The established triangle anomaly retains the selected equations (21)-(22),
(30), and (32) formula package instead of only the failed-Ward label.
-/
theorem triangle_anomaly_retains_selected_triangle_ward_formula
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly) :
    framework.SelectedTriangleWardFormulaAt := by
  rcases anomaly with
    ⟨_formal, _triangle, _divergence, _wardTerm, _failedWard,
      _equationThirty, selectedFormula⟩
  exact selectedFormula

/--
Appendix A's two additional physical restrictions. The selected triangle
value is already vector-gauge-invariant in `TriangleLoopCalculation`; Adler
explicitly says that vector gauge invariance alone is not an a priori choice
between the vector and axial Ward identities.
-/
def PrescriptionRequirements
    (framework : AxialVertexFramework T) : Prop :=
  framework.prescriptionSatisfiesRealPhotonSpinConstraint
      framework.gaugeInvariantPrescription framework.triangleDiagram ∧
    framework.prescriptionHasHeavyFermionDecoupling
      framework.gaugeInvariantPrescription framework.triangleDiagram

def PrescriptionUniquenessCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.TriangleLoopCalculation →
    framework.PrescriptionRequirements →
      framework.physicallyAdmissiblePrescription
          framework.gaugeInvariantPrescription framework.triangleDiagram ∧
        framework.uniquePhysicalPrescriptionFor
          framework.gaugeInvariantPrescription framework.triangleDiagram

def AnomalyRemovalTradeoffCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.uniquePhysicalPrescriptionFor
      framework.gaugeInvariantPrescription framework.triangleDiagram →
    ∀ prescription,
      framework.prescriptionRemovesAnomalousTerm
          prescription framework.triangleDiagram framework.anomalousTerm →
        ¬framework.physicallyAdmissiblePrescription
          prescription framework.triangleDiagram

def EstablishedPrescriptionUniqueness
    (framework : AxialVertexFramework T) : Prop :=
  framework.physicallyAdmissiblePrescription
      framework.gaugeInvariantPrescription framework.triangleDiagram ∧
    framework.uniquePhysicalPrescriptionFor
        framework.gaugeInvariantPrescription framework.triangleDiagram ∧
      ∀ prescription,
        framework.prescriptionRemovesAnomalousTerm
            prescription framework.triangleDiagram framework.anomalousTerm →
          ¬framework.physicallyAdmissiblePrescription
            prescription framework.triangleDiagram

theorem physical_requirements_uniquely_select_anomalous_prescription
    (framework : AxialVertexFramework T)
    (triangle : framework.TriangleLoopCalculation)
    (requirements : framework.PrescriptionRequirements)
    (uniqueness : framework.PrescriptionUniquenessCalculation)
    (tradeoff : framework.AnomalyRemovalTradeoffCalculation) :
    framework.EstablishedPrescriptionUniqueness := by
  have selected := uniqueness triangle requirements
  exact ⟨selected.1, selected.2, tradeoff selected.2⟩

def RenormalizationSetup
    (framework : AxialVertexFramework T) : Prop :=
  framework.anomalousTermCorrectionLogarithmicallyDivergent
      framework.anomalousTerm framework.axialVertex

def DivergenceRenormalizationCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.EstablishedTriangleAnomaly →
    framework.RenormalizationSetup →
      ¬framework.divergenceMultiplicativelyRenormalizable
        framework.axialCurrent framework.perturbativeRegime

def VertexRenormalizationCalculation
    (framework : AxialVertexFramework T) : Prop :=
  (¬framework.divergenceMultiplicativelyRenormalizable
      framework.axialCurrent framework.perturbativeRegime) →
    ¬framework.vertexFiniteAfterExternalWavefunctionRenormalization
      framework.axialVertex framework.perturbativeRegime ∧
      framework.vertexDivergentAtPerturbativeOrder
        framework.axialVertex 4 framework.perturbativeRegime

theorem anomalous_divergence_blocks_naive_vertex_renormalization
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.RenormalizationSetup)
    (divergence : framework.DivergenceRenormalizationCalculation)
    (vertex : framework.VertexRenormalizationCalculation) :
    ¬framework.divergenceMultiplicativelyRenormalizable
        framework.axialCurrent framework.perturbativeRegime ∧
      ¬framework.vertexFiniteAfterExternalWavefunctionRenormalization
        framework.axialVertex framework.perturbativeRegime ∧
        framework.vertexDivergentAtPerturbativeOrder
          framework.axialVertex 4 framework.perturbativeRegime := by
  have notMultiplicative := divergence anomaly setup
  exact ⟨notMultiplicative, vertex notMultiplicative⟩

def NeutrinoScatteringSetup
    (framework : AxialVertexFramework T) : Prop :=
  framework.localCurrentCurrentDescription
    framework.localNeutrinoLeptonProcess

def NeutrinoScatteringLoopCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.EstablishedTriangleAnomaly →
    framework.NeutrinoScatteringSetup →
      framework.triangleCanCoupleToProcess
          framework.triangleDiagram framework.localNeutrinoLeptonProcess ∧
        ¬framework.radiativeCorrectionsFiniteAtOrder
          framework.localNeutrinoLeptonProcess 4

def LeptonDifferenceCancellationCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.localCurrentCurrentDescription
      framework.anomalyCancellingLeptonProcess ∧
    framework.anomalyCancelsBetweenLeptonCurrents
        framework.anomalyCancellingLeptonProcess ∧
      (framework.anomalyCancelsBetweenLeptonCurrents
          framework.anomalyCancellingLeptonProcess →
        framework.radiativeCorrectionsFiniteToAllOrders
          framework.anomalyCancellingLeptonProcess)

theorem triangle_graph_makes_local_neutrino_lepton_corrections_diverge
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.NeutrinoScatteringSetup)
    (calculation : framework.NeutrinoScatteringLoopCalculation) :
    framework.triangleCanCoupleToProcess
        framework.triangleDiagram framework.localNeutrinoLeptonProcess ∧
      ¬framework.radiativeCorrectionsFiniteAtOrder
        framework.localNeutrinoLeptonProcess 4 :=
  calculation anomaly setup

theorem anomaly_cancellation_restores_the_modified_process
    (framework : AxialVertexFramework T)
    (calculation : framework.LeptonDifferenceCancellationCalculation) :
    framework.radiativeCorrectionsFiniteToAllOrders
      framework.anomalyCancellingLeptonProcess :=
  calculation.2.2 calculation.2.1

def MasslessSymmetrySetup
    (framework : AxialVertexFramework T) : Prop :=
  framework.spinorElectrodynamicsAt framework.masslessRegime ∧
    framework.masslessElectrodynamicsAt framework.masslessRegime ∧
      framework.lagrangianGammaFiveInvariantAt framework.masslessRegime ∧
        framework.classicalNoetherConnectionApplicableAt
          framework.masslessRegime ∧
          framework.classicalCurrentConservedAt
            framework.axialCurrent framework.masslessRegime

def MasslessReductionCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.EstablishedTriangleAnomaly →
    framework.MasslessSymmetrySetup →
      ¬framework.quantumCurrentConservedAt
        framework.axialCurrent framework.masslessRegime

def MasslessAnomalyCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.MasslessSymmetrySetup ∧
    ¬framework.quantumCurrentConservedAt
      framework.axialCurrent framework.masslessRegime

def CurrentAnomalyIdentification
    (framework : AxialVertexFramework T) : Prop :=
  framework.classicalCurrentConservedAt
        framework.axialCurrent framework.masslessRegime →
    (¬framework.quantumCurrentConservedAt
        framework.axialCurrent framework.masslessRegime) →
      framework.currentHasQuantumAnomalyAt
        framework.axialCurrent framework.masslessRegime

/-- Typed identity of Adler's triangle-to-massless-current derivation. -/
inductive AdlerQuantumCurrentAnomalyDerivation where
  | vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction
deriving DecidableEq, Repr

/-!
Physical Review pp. 2426-2434: the source relation retains the formal identity,
the linearly divergent closed triangle, the vector-gauge-invariant
prescription and divergence bridge, and the separate massless gamma-five
reduction. It stores no shared established anomaly or structural explanation.
-/
def adlerQuantumCurrentAnomalyDerivationObtains
    (framework : AxialVertexFramework T) :
    AdlerQuantumCurrentAnomalyDerivation → Prop
  | .vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction =>
      framework.PerturbativeSetup ∧
        framework.FormalIdentityCalculation ∧
          framework.TriangleLoopCalculation ∧
            framework.TriangleDivergenceBridge ∧
              framework.MasslessSymmetrySetup ∧
                framework.MasslessReductionCalculation ∧
                  framework.CurrentAnomalyIdentification

theorem gamma_five_invariance_does_not_conserve_the_quantum_current
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.MasslessSymmetrySetup)
    (reduction : framework.MasslessReductionCalculation) :
    framework.MasslessAnomalyCalculation :=
  ⟨setup, reduction anomaly setup⟩

/-- Foundation semantics fixed to Adler's massless spinor electrodynamics. -/
def currentAnomalyFoundation
    (framework : AxialVertexFramework T) :
    CurrentAnomalyContext T.Current where
  classicalCurrentConserved := fun current =>
    framework.classicalCurrentConservedAt current framework.masslessRegime
  quantumCurrentConserved := fun current =>
    framework.quantumCurrentConservedAt current framework.masslessRegime
  hasQuantumCurrentAnomaly := fun current =>
    framework.currentHasQuantumAnomalyAt current framework.masslessRegime

/-- Shared technical view of Adler's current-level anomaly inference. -/
def toQuantumCurrentAnomalyContext
    (framework : AxialVertexFramework T) :
    QuantumCurrentAnomalyContext T.Regime T.Current where
  selectedSystem := framework.masslessRegime
  selectedSymmetry := framework.axialCurrent
  foundation := framework.currentAnomalyFoundation
  selectedPhysicalSystem := fun regime =>
    regime = framework.masslessRegime ∧
      framework.spinorElectrodynamicsAt regime
  selectedCurrent := fun _ current => current = framework.axialCurrent
  quantumCurrentCalculation := fun regime current =>
    regime = framework.masslessRegime ∧
      current = framework.axialCurrent ∧
        framework.MasslessAnomalyCalculation

/-- The exact shared current-anomaly model selected by Adler's argument. -/
def masslessQuantumCurrentAnomalyModel
    (framework : AxialVertexFramework T) :
    QuantumCurrentAnomalyCalculationModel T.Regime T.Current :=
  framework.toQuantumCurrentAnomalyContext.selectedModel

theorem massless_quantum_current_anomaly_model_retains_selected_semantics
    (framework : AxialVertexFramework T) :
    framework.toQuantumCurrentAnomalyContext
      |>.SelectedQuantumCurrentSemanticsAt
        framework.masslessQuantumCurrentAnomalyModel :=
  rfl

theorem massless_symmetry_setup_realizes_selected_classical_current_setup
    (framework : AxialVertexFramework T)
    (setup : framework.MasslessSymmetrySetup) :
    framework.toQuantumCurrentAnomalyContext
      |>.SelectedClassicalCurrentSetupAt
        framework.masslessQuantumCurrentAnomalyModel :=
  ⟨framework.massless_quantum_current_anomaly_model_retains_selected_semantics,
    ⟨⟨rfl, setup.1⟩, rfl, setup.2.2.2.2⟩⟩

inductive AxialCurrentAnomalyTheory where
  | masslessSpinorElectrodynamics

/--
Adler's shared current-anomaly route is interpreted in massless spinor
electrodynamics, at the selected massless regime and axial current.
-/
def toQuantumCurrentAnomalyInterpretation
    (framework : AxialVertexFramework T) :
    QuantumCurrentAnomalyInterpretation
      AxialCurrentAnomalyTheory T.Regime T.Regime T.Current where
  theoryUsesQuantumCurrentAnomalyModel := fun theory calculation =>
    theory = .masslessSpinorElectrodynamics ∧
      calculation.system = framework.masslessRegime ∧
        calculation.symmetry = framework.axialCurrent ∧
          framework.spinorElectrodynamicsAt framework.masslessRegime ∧
            framework.masslessElectrodynamicsAt framework.masslessRegime
  quantumCurrentAnomalyModelRepresentsWorld := fun calculation world =>
    calculation.system = framework.masslessRegime ∧
      calculation.symmetry = framework.axialCurrent ∧
        world = framework.masslessRegime ∧
          framework.spinorElectrodynamicsAt world ∧
            framework.masslessElectrodynamicsAt world
  theoryClaim := fun _ calculation claim =>
    framework.toQuantumCurrentAnomalyContext
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toQuantumCurrentAnomalyContext
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim

theorem massless_anomaly_inputs_make_shared_route_applicable
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.toQuantumCurrentAnomalyContext
      |>.CurrentAnomalyRouteApplicableAt
        framework.masslessQuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.setup_calculation_bridge_and_criterion_make_route_applicable
      framework.massless_quantum_current_anomaly_model_retains_selected_semantics
      ⟨⟨rfl, calculation.1.1⟩, rfl, calculation.1.2.2.2.2⟩
      ⟨rfl, rfl, calculation⟩
      (fun supplied => supplied.2.2.2)
      (fun obstruction => criterion obstruction.1 obstruction.2)

theorem
    massless_anomaly_inputs_realize_structural_quantum_current_anomaly_explanation
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.toQuantumCurrentAnomalyContext
      |>.DirectStructuralQuantumCurrentAnomalyExplanationAt
        framework.masslessQuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.applicable_route_realizes_structural_quantum_current_anomaly_explanation
      (framework.massless_anomaly_inputs_make_shared_route_applicable
        calculation criterion)

/-!
Adler's raw triangle and massless-reduction inputs realize the source-sensitive
explanation without consuming a shared anomaly endpoint or ordinary
explanation.
-/
theorem
    vector_gauge_invariant_triangle_inputs_realize_source_structural_quantum_current_anomaly_explanation
    (framework : AxialVertexFramework T)
    (perturbativeSetup : framework.PerturbativeSetup)
    (formalIdentity : framework.FormalIdentityCalculation)
    (triangle : framework.TriangleLoopCalculation)
    (divergenceBridge : framework.TriangleDivergenceBridge)
    (masslessSetup : framework.MasslessSymmetrySetup)
    (masslessReduction : framework.MasslessReductionCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.toQuantumCurrentAnomalyContext
      |>.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt
        framework.masslessQuantumCurrentAnomalyModel
          .vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction
            framework.adlerQuantumCurrentAnomalyDerivationObtains := by
  have triangleAnomaly :=
    framework.triangle_diagram_modifies_divergence_and_ward_identity
      perturbativeSetup formalIdentity triangle divergenceBridge
        (framework.triangle_divergence_bridge_retains_equation_thirty
          perturbativeSetup triangle divergenceBridge)
  have masslessCalculation :=
    framework.gamma_five_invariance_does_not_conserve_the_quantum_current
      triangleAnomaly masslessSetup masslessReduction
  exact
    framework.toQuantumCurrentAnomalyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_quantum_current_anomaly_explanation
        .vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction
          framework.adlerQuantumCurrentAnomalyDerivationObtains
            ⟨perturbativeSetup, formalIdentity, triangle, divergenceBridge,
              masslessSetup, masslessReduction, criterion⟩
            (framework.massless_anomaly_inputs_make_shared_route_applicable
              masslessCalculation criterion)

theorem massless_anomaly_realizes_shared_quantum_current_anomaly
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.toQuantumCurrentAnomalyContext
      |>.EstablishedQuantumCurrentAnomalyAt
        framework.masslessQuantumCurrentAnomalyModel := by
  let context := framework.toQuantumCurrentAnomalyContext
  exact
    context.applicable_route_establishes_quantum_current_anomaly
      (framework.massless_anomaly_inputs_make_shared_route_applicable
        calculation criterion)

/--
Adler 1969, p. 2426: the massless theory is classically gamma-five invariant,
while the triangle calculation makes the axial-vector current nonconserved.
-/
theorem massless_anomaly_exhibits_nonvacuous_quantum_current_anomaly
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.masslessQuantumCurrentAnomalyModel
      |>.NonvacuousQuantumCurrentAnomalyAt :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_exhibits_nonvacuous_quantum_current_anomaly
      (framework.massless_anomaly_realizes_shared_quantum_current_anomaly
        calculation criterion)

theorem massless_anomaly_realizes_every_shared_quantum_current_anomaly_claim
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    ∀ claim,
      framework.toQuantumCurrentAnomalyContext
        |>.QuantumCurrentAnomalyClaimHoldsAt
          framework.masslessQuantumCurrentAnomalyModel
          claim :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_realizes_every_shared_claim
      (framework.massless_anomaly_realizes_shared_quantum_current_anomaly
        calculation criterion)

theorem massless_current_model_inputs_establish_theory_model_grounding
    (framework : AxialVertexFramework T)
    (setup : framework.MasslessSymmetrySetup) :
    framework.toQuantumCurrentAnomalyContext
      |>.TheoryModelGroundingAt
        framework.toQuantumCurrentAnomalyInterpretation
        .masslessSpinorElectrodynamics
        framework.masslessRegime
        framework.masslessQuantumCurrentAnomalyModel := by
  apply
    framework.toQuantumCurrentAnomalyContext
      |>.theory_model_inputs_establish_grounding
        framework.toQuantumCurrentAnomalyInterpretation
        .masslessSpinorElectrodynamics framework.masslessRegime
        framework.masslessQuantumCurrentAnomalyModel
  · exact
      framework
        |>.massless_symmetry_setup_realizes_selected_classical_current_setup
          setup
  · exact
      ⟨rfl, rfl, rfl, setup.1, setup.2.1⟩
  · exact
      ⟨rfl, rfl, rfl, setup.1, setup.2.1⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem massless_anomaly_establishes_grounded_quantum_current_anomaly
    (framework : AxialVertexFramework T)
    (calculation : framework.MasslessAnomalyCalculation)
    (criterion : framework.CurrentAnomalyIdentification) :
    framework.toQuantumCurrentAnomalyContext
      |>.TheoryModelGroundedQuantumCurrentAnomalyAt
        framework.toQuantumCurrentAnomalyInterpretation
        .masslessSpinorElectrodynamics
        framework.masslessRegime
        framework.masslessQuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_and_grounding_establish_grounded_anomaly
      (framework.massless_anomaly_realizes_shared_quantum_current_anomaly
        calculation criterion)
      (framework.massless_current_model_inputs_establish_theory_model_grounding
        calculation.1)

theorem grounded_massless_anomaly_transfers_every_shared_claim
    (framework : AxialVertexFramework T)
    (grounded :
      framework.toQuantumCurrentAnomalyContext
        |>.TheoryModelGroundedQuantumCurrentAnomalyAt
          framework.toQuantumCurrentAnomalyInterpretation
          .masslessSpinorElectrodynamics
          framework.masslessRegime
          framework.masslessQuantumCurrentAnomalyModel) :
    ∀ claim,
      (framework.toQuantumCurrentAnomalyContext
        |>.toTheoryModelContext
          framework.toQuantumCurrentAnomalyInterpretation
        |>.theoryEntails
          (quantumCurrentAnomalyTheoryAt
            AxialCurrentAnomalyTheory.masslessSpinorElectrodynamics
            framework.masslessQuantumCurrentAnomalyModel)
          claim ()) ∧
        (framework.toQuantumCurrentAnomalyContext
          |>.toTheoryModelContext
            framework.toQuantumCurrentAnomalyInterpretation
          |>.trueIn
            (quantumCurrentAnomalyWorldAt
              framework.masslessRegime
              framework.masslessQuantumCurrentAnomalyModel)
            claim ()) :=
  framework.toQuantumCurrentAnomalyContext
    |>.grounded_anomaly_transfers_all_claims grounded

def ModifiedGeneratorCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.MasslessAnomalyCalculation →
    framework.conservedGammaFiveGeneratorExistsAt framework.masslessRegime ∧
      framework.gammaFiveGeneratorGaugeInvariantAt framework.masslessRegime

theorem anomalous_current_can_coexist_with_modified_conserved_generator
    (framework : AxialVertexFramework T)
    (anomaly : framework.MasslessAnomalyCalculation)
    (calculation : framework.ModifiedGeneratorCalculation) :
    ¬framework.quantumCurrentConservedAt
        framework.axialCurrent framework.masslessRegime ∧
      framework.conservedGammaFiveGeneratorExistsAt framework.masslessRegime ∧
      framework.gammaFiveGeneratorGaugeInvariantAt framework.masslessRegime :=
  ⟨anomaly.2, calculation anomaly⟩

/--
Appendix A field-strength contraction for the sigma-model PCAC route. This is
kept separate from equation (30)'s normal-ordered spinor-electrodynamics
readout because the paper uses it inside a different model.
-/
def sigmaModelFieldStrengthContractionValueAt
    (framework : AxialVertexFramework T) (point : T.Point) : Complex :=
  framework.coordinateQuadrupleSumValueAt (fun mu nu sigma tau =>
    Complex.ofReal (framework.leviCivitaValueAt mu nu sigma tau) *
      framework.sigmaModelFieldStrengthProductValueAt
        framework.sigmaModel point mu nu sigma tau)

/--
Original journal p. 2436, equation (A11): the usual operator PCAC equation
obtained by formal use of the equations of motion. This is the conventional
predicted divergence, not the actual anomaly-corrected quantum divergence.
-/
def equationAElevenUsualPCACValueAt
    (framework : AxialVertexFramework T) : Prop :=
  let pionMassSquared :=
    framework.sigmaModelPionMassSquaredValueAt framework.sigmaModel
  let decayConstant :=
    framework.sigmaModelPionDecayConstantValueAt framework.sigmaModel
  0 ≤ pionMassSquared ∧
    0 < decayConstant ∧
      ∀ point : T.Point,
        framework.sigmaModelFormalAxialCurrentDivergenceValueAt
            framework.sigmaModel point =
          Complex.ofReal (pionMassSquared / decayConstant) *
            framework.sigmaModelPionFieldValueAt framework.sigmaModel point

/--
Original journal p. 2437, equation (A22): electromagnetic interactions add
the same anomaly coefficient times the sigma-model field-strength
contraction to the actual quantum divergence, replacing equation (A11).
-/
def equationATwentyTwoModifiedPCACValueAt
    (framework : AxialVertexFramework T) : Prop :=
  let pionMassSquared :=
    framework.sigmaModelPionMassSquaredValueAt framework.sigmaModel
  let decayConstant :=
    framework.sigmaModelPionDecayConstantValueAt framework.sigmaModel
  0 ≤ pionMassSquared ∧
    0 < decayConstant ∧
      ∀ point : T.Point,
        framework.sigmaModelAxialCurrentDivergenceValueAt
            framework.sigmaModel point =
          Complex.ofReal (pionMassSquared / decayConstant) *
              framework.sigmaModelPionFieldValueAt framework.sigmaModel point +
            Complex.ofReal
                (framework.bareFineStructureConstantValue / (4 * Real.pi)) *
              framework.sigmaModelFieldStrengthContractionValueAt point

/-- The anomalous electromagnetic contribution is nonzero for a selected state. -/
def PCACAnomalyContributionNonzero
    (framework : AxialVertexFramework T) : Prop :=
  ∃ point : T.Point,
    Complex.ofReal
        (framework.bareFineStructureConstantValue / (4 * Real.pi)) *
      framework.sigmaModelFieldStrengthContractionValueAt point ≠ 0

/-- The actual quantum divergence differs from its formal PCAC prediction. -/
def FormalAndQuantumPCACDivergencesDiffer
    (framework : AxialVertexFramework T) : Prop :=
  ∃ point : T.Point,
    framework.sigmaModelAxialCurrentDivergenceValueAt
        framework.sigmaModel point ≠
      framework.sigmaModelFormalAxialCurrentDivergenceValueAt
        framework.sigmaModel point

/-- Literal Appendix A PCAC equations retained by the selected route. -/
def EquationsAElevenAndATwentyTwoPCACFormulaAt
    (framework : AxialVertexFramework T) : Prop :=
  framework.equationAElevenUsualPCACValueAt ∧
    framework.equationATwentyTwoModifiedPCACValueAt

/-- Equations (A11) and (A22) disagree whenever the physical anomaly is nonzero. -/
theorem nonzero_pcac_anomaly_separates_formal_and_quantum_divergences
    (framework : AxialVertexFramework T)
    (formulas : framework.EquationsAElevenAndATwentyTwoPCACFormulaAt)
    (nonzero : framework.PCACAnomalyContributionNonzero) :
    framework.FormalAndQuantumPCACDivergencesDiffer := by
  rcases nonzero with ⟨point, contributionNonzero⟩
  refine ⟨point, ?_⟩
  intro equalDivergence
  have usual := formulas.1.2.2 point
  have modified := formulas.2.2.2 point
  let ordinaryTerm : Complex :=
    Complex.ofReal
        (framework.sigmaModelPionMassSquaredValueAt framework.sigmaModel /
          framework.sigmaModelPionDecayConstantValueAt framework.sigmaModel) *
      framework.sigmaModelPionFieldValueAt framework.sigmaModel point
  let anomalyTerm : Complex :=
    Complex.ofReal
        (framework.bareFineStructureConstantValue / (4 * Real.pi)) *
      framework.sigmaModelFieldStrengthContractionValueAt point
  have same : ordinaryTerm + anomalyTerm = ordinaryTerm + 0 := by
    calc
      ordinaryTerm + anomalyTerm =
          framework.sigmaModelAxialCurrentDivergenceValueAt
            framework.sigmaModel point := modified.symm
      _ = framework.sigmaModelFormalAxialCurrentDivergenceValueAt
            framework.sigmaModel point := equalDivergence
      _ = ordinaryTerm := usual
      _ = ordinaryTerm + 0 := (add_zero ordinaryTerm).symm
  exact contributionNonzero (add_left_cancel same)

def PCACSetup
    (framework : AxialVertexFramework T) : Prop :=
  framework.pcacModelAt framework.sigmaModel framework.perturbativeRegime ∧
    framework.usualPcacEquationPositedAt
      framework.sigmaModel framework.perturbativeRegime ∧
      framework.equationAElevenUsualPCACValueAt

/-- The selected conventional PCAC setup retains equation (A11). -/
theorem pcac_setup_retains_equation_a_eleven
    (framework : AxialVertexFramework T)
    (setup : framework.PCACSetup) :
    framework.equationAElevenUsualPCACValueAt :=
  setup.2.2

def ModifiedPCACCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.EstablishedTriangleAnomaly →
    framework.PCACSetup →
      framework.modifiedPcacEquationHoldsAt
          framework.sigmaModel framework.anomalousTerm
            framework.perturbativeRegime ∧
        framework.equationATwentyTwoModifiedPCACValueAt ∧
          framework.PCACAnomalyContributionNonzero ∧
            framework.anomalousTermInvalidatesUsualPcacAt
              framework.anomalousTerm framework.sigmaModel
                framework.perturbativeRegime

/-- The selected modification calculation retains equation (A22). -/
theorem modified_pcac_calculation_retains_equation_a_twenty_two
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.PCACSetup)
    (calculation : framework.ModifiedPCACCalculation) :
    framework.equationATwentyTwoModifiedPCACValueAt :=
  (calculation anomaly setup).2.1

/-- The anomaly-corrected PCAC divergence differs before any decay estimate. -/
theorem modified_pcac_calculation_proves_distinct_quantum_divergence
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.PCACSetup)
    (calculation : framework.ModifiedPCACCalculation) :
    framework.FormalAndQuantumPCACDivergencesDiffer := by
  have modified := calculation anomaly setup
  exact framework.nonzero_pcac_anomaly_separates_formal_and_quantum_divergences
    ⟨setup.2.2, modified.2.1⟩ modified.2.2.1

def TwoPhotonDecayCalculation
    (framework : AxialVertexFramework T) : Prop :=
  framework.modifiedPcacEquationHoldsAt
      framework.sigmaModel framework.anomalousTerm
        framework.perturbativeRegime →
    framework.decayPredictionChangedByModifiedPcac
        framework.sigmaModel framework.neutralPionTwoPhotonDecay ∧
      framework.decayPredictionAgreesWithExperiment
        framework.sigmaModel framework.neutralPionTwoPhotonDecay

theorem modified_pcac_changes_the_two_photon_decay_prediction
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.PCACSetup)
    (modification : framework.ModifiedPCACCalculation)
    (decay : framework.TwoPhotonDecayCalculation) :
    framework.modifiedPcacEquationHoldsAt
        framework.sigmaModel framework.anomalousTerm
          framework.perturbativeRegime ∧
      framework.EquationsAElevenAndATwentyTwoPCACFormulaAt ∧
        framework.PCACAnomalyContributionNonzero ∧
          framework.FormalAndQuantumPCACDivergencesDiffer ∧
            framework.anomalousTermInvalidatesUsualPcacAt
              framework.anomalousTerm framework.sigmaModel
                framework.perturbativeRegime ∧
              framework.decayPredictionChangedByModifiedPcac
                framework.sigmaModel framework.neutralPionTwoPhotonDecay ∧
                framework.decayPredictionAgreesWithExperiment
                  framework.sigmaModel framework.neutralPionTwoPhotonDecay := by
  have modified := modification anomaly setup
  have formulas : framework.EquationsAElevenAndATwentyTwoPCACFormulaAt :=
    ⟨setup.2.2, modified.2.1⟩
  have distinct :=
    framework.nonzero_pcac_anomaly_separates_formal_and_quantum_divergences
      formulas modified.2.2.1
  have decayResult := decay modified.1
  exact
    ⟨modified.1, formulas, modified.2.2.1, distinct,
      modified.2.2.2, decayResult.1, decayResult.2⟩

/-- The final modified-PCAC decay result retains both Appendix A equations. -/
theorem modified_pcac_decay_result_retains_appendix_a_formulas
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.PCACSetup)
    (modification : framework.ModifiedPCACCalculation)
    (decay : framework.TwoPhotonDecayCalculation) :
    framework.EquationsAElevenAndATwentyTwoPCACFormulaAt :=
  (framework.modified_pcac_changes_the_two_photon_decay_prediction
    anomaly setup modification decay).2.1

/-- Appendix A replaces the formal PCAC divergence by a distinct quantum value. -/
theorem modified_pcac_decay_result_retains_distinct_quantum_divergence
    (framework : AxialVertexFramework T)
    (anomaly : framework.EstablishedTriangleAnomaly)
    (setup : framework.PCACSetup)
    (modification : framework.ModifiedPCACCalculation)
    (decay : framework.TwoPhotonDecayCalculation) :
    framework.FormalAndQuantumPCACDivergencesDiffer :=
  (framework.modified_pcac_changes_the_two_photon_decay_prediction
    anomaly setup modification decay).2.2.2.1

namespace Countermodels

structure ReducedAxialDivergenceReadout where
  axialCurrentDivergenceValue : Real
  selectedAnomalousTermValue : Real
  printedAnomalyCoefficientValue : Real

def ReducedAxialDivergenceReadout.HasSelectedAnomalousTerm
    (readout : ReducedAxialDivergenceReadout) : Prop :=
  readout.selectedAnomalousTermValue ≠ 0

def ReducedAxialDivergenceReadout.RealizesPrintedAnomalousDivergence
    (readout : ReducedAxialDivergenceReadout) : Prop :=
  readout.axialCurrentDivergenceValue =
    readout.printedAnomalyCoefficientValue *
      readout.selectedAnomalousTermValue

noncomputable def namedAxialAnomalyWithoutPrintedCoefficient :
    ReducedAxialDivergenceReadout where
  axialCurrentDivergenceValue := 1
  selectedAnomalousTermValue := 1
  printedAnomalyCoefficientValue := 2

theorem anomalous_term_label_does_not_supply_equation_thirty :
    namedAxialAnomalyWithoutPrintedCoefficient.HasSelectedAnomalousTerm ∧
      ¬namedAxialAnomalyWithoutPrintedCoefficient.RealizesPrintedAnomalousDivergence := by
  norm_num [ReducedAxialDivergenceReadout.HasSelectedAnomalousTerm,
    ReducedAxialDivergenceReadout.RealizesPrintedAnomalousDivergence,
    namedAxialAnomalyWithoutPrintedCoefficient]

structure ReducedPCACDivergenceReadout where
  pionFieldValue : Real
  pionMassSquaredValue : Real
  axialCurrentDivergenceValue : Real

def ReducedPCACDivergenceReadout.HasSelectedPionAndMass
    (readout : ReducedPCACDivergenceReadout) : Prop :=
  readout.pionFieldValue ≠ 0 ∧ readout.pionMassSquaredValue ≠ 0

def ReducedPCACDivergenceReadout.RealizesUsualPCACDivergence
    (readout : ReducedPCACDivergenceReadout) : Prop :=
  readout.axialCurrentDivergenceValue =
    readout.pionMassSquaredValue * readout.pionFieldValue

noncomputable def namedPCACWithoutPrintedDivergence :
    ReducedPCACDivergenceReadout where
  pionFieldValue := 1
  pionMassSquaredValue := 1
  axialCurrentDivergenceValue := 0

theorem usual_pcac_label_does_not_supply_equation_a_eleven :
    namedPCACWithoutPrintedDivergence.HasSelectedPionAndMass ∧
      ¬namedPCACWithoutPrintedDivergence.RealizesUsualPCACDivergence := by
  norm_num [ReducedPCACDivergenceReadout.HasSelectedPionAndMass,
    ReducedPCACDivergenceReadout.RealizesUsualPCACDivergence,
    namedPCACWithoutPrintedDivergence]

structure ReducedPCACAnomalyReadout where
  pionFieldValue : Real
  pionMassSquaredValue : Real
  pionDecayConstantValue : Real
  formalDivergenceValue : Real
  quantumDivergenceValue : Real
  anomalyCoefficientValue : Real
  fieldStrengthContractionValue : Real

def ReducedPCACAnomalyReadout.HasPhysicalPCACDomain
    (readout : ReducedPCACAnomalyReadout) : Prop :=
  0 ≤ readout.pionMassSquaredValue ∧ 0 < readout.pionDecayConstantValue

def ReducedPCACAnomalyReadout.HasFormalEquationAEleven
    (readout : ReducedPCACAnomalyReadout) : Prop :=
  readout.formalDivergenceValue =
    readout.pionMassSquaredValue / readout.pionDecayConstantValue *
      readout.pionFieldValue

def ReducedPCACAnomalyReadout.HasQuantumEquationATwentyTwo
    (readout : ReducedPCACAnomalyReadout) : Prop :=
  readout.quantumDivergenceValue =
    readout.pionMassSquaredValue / readout.pionDecayConstantValue *
        readout.pionFieldValue +
      readout.anomalyCoefficientValue *
        readout.fieldStrengthContractionValue

def ReducedPCACAnomalyReadout.HasNonzeroElectromagneticAnomaly
    (readout : ReducedPCACAnomalyReadout) : Prop :=
  readout.anomalyCoefficientValue *
    readout.fieldStrengthContractionValue ≠ 0

def ReducedPCACAnomalyReadout.HasDifferentFormalAndQuantumDivergences
    (readout : ReducedPCACAnomalyReadout) : Prop :=
  readout.formalDivergenceValue ≠ readout.quantumDivergenceValue

noncomputable def sourceValuedFormalAndQuantumPCACReadout :
    ReducedPCACAnomalyReadout where
  pionFieldValue := 2
  pionMassSquaredValue := 3
  pionDecayConstantValue := 1
  formalDivergenceValue := 6
  quantumDivergenceValue := 8
  anomalyCoefficientValue := 2
  fieldStrengthContractionValue := 1

theorem nonzero_pcac_anomaly_with_distinct_formal_and_quantum_values_is_inhabited :
    sourceValuedFormalAndQuantumPCACReadout.HasPhysicalPCACDomain ∧
      sourceValuedFormalAndQuantumPCACReadout.HasFormalEquationAEleven ∧
        sourceValuedFormalAndQuantumPCACReadout.HasQuantumEquationATwentyTwo ∧
          sourceValuedFormalAndQuantumPCACReadout.HasNonzeroElectromagneticAnomaly ∧
            sourceValuedFormalAndQuantumPCACReadout.HasDifferentFormalAndQuantumDivergences := by
  norm_num [
    ReducedPCACAnomalyReadout.HasPhysicalPCACDomain,
    ReducedPCACAnomalyReadout.HasFormalEquationAEleven,
    ReducedPCACAnomalyReadout.HasQuantumEquationATwentyTwo,
    ReducedPCACAnomalyReadout.HasNonzeroElectromagneticAnomaly,
    ReducedPCACAnomalyReadout.HasDifferentFormalAndQuantumDivergences,
    sourceValuedFormalAndQuantumPCACReadout]

noncomputable def conflatedFormalAndQuantumPCACReadout :
    ReducedPCACAnomalyReadout :=
  { sourceValuedFormalAndQuantumPCACReadout with
    quantumDivergenceValue := 6 }

theorem conflating_pcac_divergences_rejects_nonzero_anomaly_equation :
    conflatedFormalAndQuantumPCACReadout.HasPhysicalPCACDomain ∧
      conflatedFormalAndQuantumPCACReadout.HasFormalEquationAEleven ∧
        conflatedFormalAndQuantumPCACReadout.HasNonzeroElectromagneticAnomaly ∧
          ¬conflatedFormalAndQuantumPCACReadout.HasQuantumEquationATwentyTwo := by
  norm_num [
    ReducedPCACAnomalyReadout.HasPhysicalPCACDomain,
    ReducedPCACAnomalyReadout.HasFormalEquationAEleven,
    ReducedPCACAnomalyReadout.HasNonzeroElectromagneticAnomaly,
    ReducedPCACAnomalyReadout.HasQuantumEquationATwentyTwo,
    conflatedFormalAndQuantumPCACReadout,
    sourceValuedFormalAndQuantumPCACReadout]

noncomputable def coincidentPCACValuesWithoutElectromagneticAnomaly :
    ReducedPCACAnomalyReadout :=
  { sourceValuedFormalAndQuantumPCACReadout with
    quantumDivergenceValue := 6
    fieldStrengthContractionValue := 0 }

theorem coincident_pcac_equations_do_not_supply_nonzero_anomaly :
    coincidentPCACValuesWithoutElectromagneticAnomaly.HasFormalEquationAEleven ∧
      coincidentPCACValuesWithoutElectromagneticAnomaly.HasQuantumEquationATwentyTwo ∧
        ¬coincidentPCACValuesWithoutElectromagneticAnomaly.HasNonzeroElectromagneticAnomaly := by
  norm_num [
    ReducedPCACAnomalyReadout.HasFormalEquationAEleven,
    ReducedPCACAnomalyReadout.HasQuantumEquationATwentyTwo,
    ReducedPCACAnomalyReadout.HasNonzeroElectromagneticAnomaly,
    coincidentPCACValuesWithoutElectromagneticAnomaly,
    sourceValuedFormalAndQuantumPCACReadout]

structure ReducedTrianglePrescriptionReadout where
  photonLegCountValue : Nat
  vectorWardResidualValue : Real
  axialWardResidualValue : Real
  anomalySurfaceTermValue : Real
  realPhotonSpinResidualValue : Real
  heavyFermionDecouplingResidualValue : Real

def ReducedTrianglePrescriptionReadout.HasTwoPhotonAnomalousTriangle
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.photonLegCountValue = 2 ∧
    readout.anomalySurfaceTermValue ≠ 0

def ReducedTrianglePrescriptionReadout.HasSurfaceTermAllocation
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.vectorWardResidualValue + readout.axialWardResidualValue =
    readout.anomalySurfaceTermValue

def ReducedTrianglePrescriptionReadout.PreservesVectorWardIdentity
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.vectorWardResidualValue = 0

def ReducedTrianglePrescriptionReadout.PreservesAxialWardIdentity
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.axialWardResidualValue = 0

def ReducedTrianglePrescriptionReadout.SatisfiesRealPhotonSpinConstraint
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.realPhotonSpinResidualValue = 0

def ReducedTrianglePrescriptionReadout.SatisfiesHeavyFermionDecoupling
    (readout : ReducedTrianglePrescriptionReadout) : Prop :=
  readout.heavyFermionDecouplingResidualValue = 0

def sourceVectorGaugeInvariantTrianglePrescription :
    ReducedTrianglePrescriptionReadout where
  photonLegCountValue := 2
  vectorWardResidualValue := 0
  axialWardResidualValue := 1
  anomalySurfaceTermValue := 1
  realPhotonSpinResidualValue := 0
  heavyFermionDecouplingResidualValue := 0

theorem source_vector_gauge_prescription_and_axial_anomaly_are_inhabited :
    sourceVectorGaugeInvariantTrianglePrescription.HasTwoPhotonAnomalousTriangle ∧
      sourceVectorGaugeInvariantTrianglePrescription.HasSurfaceTermAllocation ∧
        sourceVectorGaugeInvariantTrianglePrescription.PreservesVectorWardIdentity ∧
          sourceVectorGaugeInvariantTrianglePrescription.SatisfiesRealPhotonSpinConstraint ∧
            sourceVectorGaugeInvariantTrianglePrescription.SatisfiesHeavyFermionDecoupling ∧
              ¬sourceVectorGaugeInvariantTrianglePrescription.PreservesAxialWardIdentity := by
  norm_num [
    ReducedTrianglePrescriptionReadout.HasTwoPhotonAnomalousTriangle,
    ReducedTrianglePrescriptionReadout.HasSurfaceTermAllocation,
    ReducedTrianglePrescriptionReadout.PreservesVectorWardIdentity,
    ReducedTrianglePrescriptionReadout.SatisfiesRealPhotonSpinConstraint,
    ReducedTrianglePrescriptionReadout.SatisfiesHeavyFermionDecoupling,
    ReducedTrianglePrescriptionReadout.PreservesAxialWardIdentity,
    sourceVectorGaugeInvariantTrianglePrescription]

def vectorGaugePrescriptionWithoutRealPhotonSpinConstraint :
    ReducedTrianglePrescriptionReadout :=
  { sourceVectorGaugeInvariantTrianglePrescription with
    realPhotonSpinResidualValue := 1 }

theorem vector_gauge_invariance_does_not_supply_real_photon_spin_constraint :
    vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.HasTwoPhotonAnomalousTriangle ∧
      vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.PreservesVectorWardIdentity ∧
        ¬vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.SatisfiesRealPhotonSpinConstraint := by
  norm_num [
    ReducedTrianglePrescriptionReadout.HasTwoPhotonAnomalousTriangle,
    ReducedTrianglePrescriptionReadout.PreservesVectorWardIdentity,
    ReducedTrianglePrescriptionReadout.SatisfiesRealPhotonSpinConstraint,
    vectorGaugePrescriptionWithoutRealPhotonSpinConstraint,
    sourceVectorGaugeInvariantTrianglePrescription]

def realPhotonPrescriptionWithoutHeavyFermionDecoupling :
    ReducedTrianglePrescriptionReadout :=
  { sourceVectorGaugeInvariantTrianglePrescription with
    heavyFermionDecouplingResidualValue := 1 }

theorem real_photon_spin_constraint_does_not_supply_heavy_fermion_decoupling :
    realPhotonPrescriptionWithoutHeavyFermionDecoupling.PreservesVectorWardIdentity ∧
      realPhotonPrescriptionWithoutHeavyFermionDecoupling.SatisfiesRealPhotonSpinConstraint ∧
        ¬realPhotonPrescriptionWithoutHeavyFermionDecoupling.SatisfiesHeavyFermionDecoupling := by
  norm_num [
    ReducedTrianglePrescriptionReadout.PreservesVectorWardIdentity,
    ReducedTrianglePrescriptionReadout.SatisfiesRealPhotonSpinConstraint,
    ReducedTrianglePrescriptionReadout.SatisfiesHeavyFermionDecoupling,
    realPhotonPrescriptionWithoutHeavyFermionDecoupling,
    sourceVectorGaugeInvariantTrianglePrescription]

def axialWardPrescriptionWithoutVectorGaugeInvariance :
    ReducedTrianglePrescriptionReadout :=
  { sourceVectorGaugeInvariantTrianglePrescription with
    vectorWardResidualValue := 1
    axialWardResidualValue := 0 }

theorem removing_axial_anomaly_transfers_violation_to_vector_ward_identity :
    axialWardPrescriptionWithoutVectorGaugeInvariance.HasTwoPhotonAnomalousTriangle ∧
      axialWardPrescriptionWithoutVectorGaugeInvariance.HasSurfaceTermAllocation ∧
        axialWardPrescriptionWithoutVectorGaugeInvariance.PreservesAxialWardIdentity ∧
          ¬axialWardPrescriptionWithoutVectorGaugeInvariance.PreservesVectorWardIdentity := by
  norm_num [
    ReducedTrianglePrescriptionReadout.HasTwoPhotonAnomalousTriangle,
    ReducedTrianglePrescriptionReadout.HasSurfaceTermAllocation,
    ReducedTrianglePrescriptionReadout.PreservesAxialWardIdentity,
    ReducedTrianglePrescriptionReadout.PreservesVectorWardIdentity,
    axialWardPrescriptionWithoutVectorGaugeInvariance,
    sourceVectorGaugeInvariantTrianglePrescription]

end Countermodels

end AxialVertexFramework

end PhysicsLogic.Papers.Adler1969
