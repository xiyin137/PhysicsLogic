import PhysicsLogic.Philosophy.SymmetryAndGauge
import PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
import PhysicsLogic.Framework.FiniteRegulatorGaugeInvariance
import PhysicsLogic.Framework.LoopAreaConfinement
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Wilson 1974

This module parses the logic of Kenneth Wilson's *Confinement of Quarks*.
The exact finite-spacing gauge construction, the strong-coupling surface
expansion, the area-law binding inference, and the qualified continuum
discussion are kept distinct.

The combinatorics and field-theory calculations are explicit proposition
hypotheses. Lean checks what follows from their stated outputs without
claiming to reproduce those calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wilson1974

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.SymmetryAndGauge
open PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits

universe u

noncomputable section

structure WilsonTypes where
  Description : Type u
  Regulator : Type u
  Regime : Type u
  GaugeConfiguration : Type u
  PhysicalConfiguration : Type u
  GaugeTransformation : Type u
  Quantity : Type u
  Value : Type u
  Site : Type u
  Link : Type u
  Plaquette : Type u
  Loop : Type u
  Surface : Type u
  QuarkPath : Type u
  TransferMatrix : Type u
  Hamiltonian : Type u
  Coupling : Type u
  HoppingParameter : Type u
  StringTension : Type u
  CorrelationLength : Type u
  MassScale : Type u
  Symmetry : Type u
  Observable : Type u
  PredictionValue : Type u

inductive WilsonConfinementTheory where
  | finiteSpacingStrongCouplingGaugeTheory

inductive WilsonConfinementWorld where
  | selectedBoundQuarkAntiquarkConfiguration

/-- Typed identity of Wilson's strong-coupling spanning-surface route. -/
inductive WilsonLoopAreaConfinementDerivation where
  | strongCouplingSpanningSurfaceExpansionAndBinding
deriving DecidableEq, Repr

/--
Typed identity of Wilson's finite-spacing angular-link gauge-invariance
route.
-/
inductive WilsonFiniteRegulatorGaugeDerivation where
  | angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
deriving DecidableEq, Repr

/-- Wilson's exact compact-link to analytic minimal-surface joining route. -/
inductive WilsonFiniteGaugeLoopAreaHandoffDerivation where
  | angularGaugePlaquetteMinimalSurfaceNormalizedAreaAndQuenchedBinding
deriving DecidableEq, Repr

inductive WilsonFiniteGaugeTheory where
  | finiteSpacingCompactGaugeTheory

inductive WilsonFiniteGaugeWorld where
  | selectedGaugeEquivalentConfigurationPair

/--
Paper-local scalar readout for Wilson's strong-coupling loop formulas on
journal pp. 2454-2455. The lattice integrals and surface sum remain imported
calculations; this readout keeps the printed leading area dependence,
equation (4.7), and equation (4.8)'s explicitly expected correction separate
from a name-only area-law predicate.
-/
structure StrongCouplingFormulaReadout (T : WilsonTypes) where
  description : T.Description
  loop : T.Loop
  surface : T.Surface
  coupling : T.Coupling
  latticeSpacingValue : Real
  couplingValue : Real
  surfacePlaquetteCountValue : Nat
  leadingInverseCouplingPowerValue : Nat
  minimalAreaValue : Real
  loopPerimeterValue : Real
  loopNumeratorValue : Real
  partitionFunctionValue : Real
  normalizedLoopExpectationValue : Real
  leadingTermValue : Real
  numericalFactorValue : Real
  correctionExponentValue : Real
  areaDensityCorrectionValue : Real
  perimeterRemainderValue : Real
  leadingOrderAsymptoticallyEquivalentAt : Real -> Real -> Prop
  remainderIsOrderOfPerimeterAt : Real -> Real -> Prop
  authorExpects : Prop -> Prop

namespace StrongCouplingFormulaReadout

variable {T : WilsonTypes}

/-- Positive spacing, selected positive strong coupling, and the domains of
the area, perimeter, normalization, and numerical prefactor used below. -/
def FormulaDomainAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  0 < readout.latticeSpacingValue /\
    1 < readout.couplingValue /\
      0 <= readout.minimalAreaValue /\
        0 <= readout.loopPerimeterValue /\
          0 < readout.partitionFunctionValue /\
            readout.numericalFactorValue ≠ 0

/--
The real-valued rendering of Wilson's printed
`(g^2)^(-A(P)/a^2) = exp(-A(P) ln(g^2)/a^2)` area factor.
-/
def InverseCouplingAreaValueAt
    (readout : StrongCouplingFormulaReadout T) : Real :=
  Real.exp
    (-(readout.minimalAreaValue / readout.latticeSpacingValue ^ 2) *
      Real.log (readout.couplingValue ^ 2))

/--
Journal p. 2454: the minimal area is a lattice-plaquette count, the lowest
nonzero inverse-coupling power is that count, and the numerator has the
printed inverse-coupling area behavior only up to a numerical factor and a
source asymptotic relation.
-/
def EquationFourLeadingAreaFormulaAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.minimalAreaValue =
      readout.latticeSpacingValue ^ 2 *
        (readout.surfacePlaquetteCountValue : Real) /\
    readout.leadingInverseCouplingPowerValue =
      readout.surfacePlaquetteCountValue /\
      readout.leadingTermValue =
        readout.numericalFactorValue *
          readout.InverseCouplingAreaValueAt /\
        readout.leadingOrderAsymptoticallyEquivalentAt
          readout.loopNumeratorValue readout.leadingTermValue

/--
Journal p. 2455, equation (4.7): normalize the loop numerator by `Z`, then
factor the normalized answer into the inverse-coupling area term and the
explicit correction exponent.
-/
def EquationFourSevenNormalizedLoopFormulaAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.normalizedLoopExpectationValue =
      readout.partitionFunctionValue ^ (-1 : Int) *
        readout.loopNumeratorValue /\
    readout.normalizedLoopExpectationValue =
      readout.InverseCouplingAreaValueAt *
        Real.exp (-readout.correctionExponentValue)

/--
Journal p. 2455, equation (4.8): Wilson says one would expect the correction
to be area times `f(g^-2)` plus an order-perimeter remainder. The expected
proposition is retained without promoting it to an established equality.
-/
def EquationFourEightExpectedCorrectionAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.authorExpects
    (readout.correctionExponentValue =
        readout.minimalAreaValue * readout.areaDensityCorrectionValue +
          readout.perimeterRemainderValue /\
      readout.remainderIsOrderOfPerimeterAt
        readout.perimeterRemainderValue readout.loopPerimeterValue)

def SurfaceSourceFormulaAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourLeadingAreaFormulaAt

def AreaLawSourceFormulaAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourSevenNormalizedLoopFormulaAt /\
      readout.EquationFourEightExpectedCorrectionAt

def SourceFormulaAt
    (readout : StrongCouplingFormulaReadout T) : Prop :=
  readout.SurfaceSourceFormulaAt /\
    readout.AreaLawSourceFormulaAt

theorem selected_area_ratio_equals_plaquette_count
    (readout : StrongCouplingFormulaReadout T)
    (formulas : readout.SurfaceSourceFormulaAt) :
    readout.minimalAreaValue / readout.latticeSpacingValue ^ 2 =
      (readout.surfacePlaquetteCountValue : Real) := by
  rcases formulas with
    ⟨domain, area, _power, _leading, _asymptotic⟩
  rw [area]
  have spacingSquaredNonzero :
      readout.latticeSpacingValue ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt domain.1)
  exact mul_div_cancel_left₀ _ spacingSquaredNonzero

theorem inverse_coupling_area_value_is_positive
    (readout : StrongCouplingFormulaReadout T) :
    0 < readout.InverseCouplingAreaValueAt :=
  Real.exp_pos _

theorem equation_four_seven_makes_normalized_loop_positive
    (readout : StrongCouplingFormulaReadout T)
    (formula : readout.EquationFourSevenNormalizedLoopFormulaAt) :
    0 < readout.normalizedLoopExpectationValue := by
  rw [formula.2]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

end StrongCouplingFormulaReadout

structure LatticeGaugeFramework (T : WilsonTypes) where
  latticeDescription : T.Description
  continuumDescription : T.Description
  latticeSpacing : T.Regulator
  strongRegime : T.Regime
  weakRegime : T.Regime
  continuumRegime : T.Regime
  selectedGaugeConfiguration : T.GaugeConfiguration
  transformedGaugeConfiguration : T.GaugeConfiguration
  selectedPhysicalConfiguration : T.PhysicalConfiguration
  selectedGaugeTransformation : T.GaugeTransformation
  gaugeActionQuantity : T.Quantity
  closedLoopQuantity : T.Quantity
  selectedLink : T.Link
  selectedPlaquetteSecondLink : T.Link
  selectedPlaquetteThirdLink : T.Link
  selectedPlaquetteFourthLink : T.Link
  selectedPlaquette : T.Plaquette
  selectedPlaquetteCorner : T.Site
  selectedFirstShiftedCorner : T.Site
  selectedSecondShiftedCorner : T.Site
  selectedOppositeCorner : T.Site
  selectedLoop : T.Loop
  selectedSurface : T.Surface
  selectedQuarkPath : T.QuarkPath
  selectedTransferMatrix : T.TransferMatrix
  selectedHamiltonian : T.Hamiltonian
  selectedGaugeCoupling : T.Coupling
  strongCoupling : T.Coupling
  weakCoupling : T.Coupling
  selectedHoppingParameter : T.HoppingParameter
  selectedStringTension : T.StringTension
  selectedCorrelationLength : T.CorrelationLength
  cutoffMassScale : T.MassScale
  euclideanSymmetry : T.Symmetry
  lorentzSymmetry : T.Symmetry
  confinementObservable : T.Observable
  confinedValue : T.PredictionValue
  surfaceAreaInPlaquettes : T.Surface → Nat
  leadingInverseCouplingPowerAt :
    T.Description → T.Loop → T.Surface → T.Coupling → Nat
  latticeSpacingValue : T.Regulator → ℝ
  couplingValue : T.Coupling → ℝ
  gaugeParameterValue : T.GaugeTransformation → T.Site → ℝ
  gaugePotentialValue : T.GaugeConfiguration → T.Link → ℝ
  angularLinkValue : T.GaugeConfiguration → T.Link → ℝ
  plaquettePhaseValue : T.GaugeConfiguration → T.Plaquette → ℝ
  strongCouplingFormulaReadout : StrongCouplingFormulaReadout T

  latticeFamily : T.Regulator → T.Description
  represents :
    T.GaugeConfiguration → T.PhysicalConfiguration → Prop
  relatedByGaugeTransformation :
    T.GaugeTransformation →
      T.GaugeConfiguration → T.GaugeConfiguration → Prop
  linkFromTo : T.Link → T.Site → T.Site → Prop
  orientedPlaquetteBoundary :
    T.Plaquette → T.Link → T.Link → T.Link → T.Link → Prop
  couplingForDescription : T.Coupling → T.Description → Prop
  quantityValue :
    T.Quantity → T.GaugeConfiguration → T.Value
  observableIn : T.Observable → T.Regime → Prop
  predicts :
    T.Description → T.Observable → T.PredictionValue → Prop

  finiteLatticeSpacing : T.Description → Prop
  hypercubicEuclideanLattice : T.Description → Prop
  angularLinkVariable : T.Description → T.Link → Prop
  compactLinkIntegration : T.Description → Prop
  diracQuarkCoupledThroughLink : T.Description → T.Link → Prop
  plaquetteGaugeAction :
    T.Description → T.Plaquette → T.Quantity → Prop
  closedOrientedLoop : T.Loop → Prop
  loopOrderedProductObservable :
    T.Description → T.Loop → T.Quantity → Prop
  functionalIntegralNeedsNoGaugeFixing : T.Description → Prop
  classicalContinuumActionRecovered :
    T.Description → T.Description → Prop
  nonAbelianCompactGroupExtensionAvailable : T.Description → Prop

  euclideanVacuumExpectationDefined : T.Description → Prop
  transferMatrixConstructed :
    T.Description → T.TransferMatrix → Prop
  transferMatrixHermitian : T.TransferMatrix → Prop
  transferMatrixSpectrumPositive : T.TransferMatrix → Prop
  HamiltonianDefinedFromLogarithm :
    T.TransferMatrix → T.Hamiltonian → Prop
  imaginaryTimePropagationRecovered :
    T.TransferMatrix → T.Hamiltonian → T.Regulator → Prop
  paperSuppliesPositiveSpectrumProof : T.TransferMatrix → Prop

  stronglyCoupled : T.Coupling → T.Regime → Prop
  weaklyCoupled : T.Coupling → T.Regime → Prop
  strongExpansionControlled :
    T.Description → T.Coupling → T.Regime → Prop
  loopBoundaryOfSurface : T.Loop → T.Surface → Prop
  surfaceHasMinimalLatticeArea : T.Surface → T.Loop → Prop
  lowestNonzeroTermTilesSurface :
    T.Description → T.Loop → T.Surface → T.Coupling → Prop
  fullExpansionSumsSpanningSurfaces :
    T.Description → T.Loop → T.Coupling → Prop
  normalizedLoopExpectationHasAreaLaw :
    T.Description → T.Loop → T.Surface → T.Coupling → Prop
  positiveStringTension : T.StringTension → Prop
  largeSeparatedQuarkLoop : T.QuarkPath → T.Loop → Prop
  largeSeparatedLoopSuppressed :
    T.Description → T.QuarkPath → T.Loop → Prop
  finiteMassQuarkThresholdContribution :
    T.Description → T.QuarkPath → Prop
  smallHoppingParameter :
    T.HoppingParameter → T.Regime → Prop
  quarkVacuumLoopsNegligible :
    T.Description → T.HoppingParameter → T.Regime → Prop
  isolatedQuarkAsymptoticState :
    T.Description → T.QuarkPath → Prop
  quarkAntiquarkPathsRemainBound :
    T.Description → T.QuarkPath → Prop

  hoppingExpansionSumsQuarkLoops :
    T.Description → T.QuarkPath → Prop
  combinedExpansionSumsLoopsAndSurfaces :
    T.Description → T.QuarkPath → T.Surface → Prop
  structurallyResemblesHadronicStringModel :
    T.Description → Prop
  continuumStringEquivalenceEstablished : T.Description → Prop

  gaussianWeakFieldApproximation :
    T.Description → T.Coupling → T.Regime → Prop
  weakCouplingQuestionsLeftOpen :
    T.Description → T.Coupling → Prop
  quarksUnboundInWeakRegime :
    T.Description → T.Coupling → T.Regime → Prop
  phaseTransitionExpectedBetween :
    T.Regime → T.Regime → Prop
  meanFieldSuggestsFirstOrderTransition :
    T.Regime → T.Regime → Prop
  meanFieldConclusionTrustworthy :
    T.Regime → T.Regime → Prop
  transitionOrderEstablished :
    T.Regime → T.Regime → Prop
  longCorrelationLengthComparedWithSpacing :
    T.CorrelationLength → T.Regulator → Prop
  continuumScalingTrajectoryEstablished :
    T.Description → T.Regime → Prop

  regulatorPresent : T.Description → Prop
  calculationValidAt : T.Description → T.Regime → Prop
  symmetryRealized : T.Description → T.Symmetry → Prop
  paperEstablishesContinuumConfinement : T.Description → Prop

namespace LatticeGaugeFramework

variable {T : WilsonTypes}

/-! ## Selected finite-lattice gauge formulas -/

/-- Journal p. 2449, equation (3.4), specialized to the selected oriented
link. The selected transformation changes the link gauge potential by the
endpoint gauge-parameter difference divided by the finite lattice spacing. -/
def EquationThreeFourGaugePotentialTransformationFormulaAt
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.linkFromTo framework.selectedLink
      framework.selectedPlaquetteCorner
        framework.selectedFirstShiftedCorner ∧
    framework.relatedByGaugeTransformation
      framework.selectedGaugeTransformation
        framework.selectedGaugeConfiguration
          framework.transformedGaugeConfiguration ∧
      0 < framework.latticeSpacingValue framework.latticeSpacing ∧
        framework.gaugePotentialValue framework.transformedGaugeConfiguration
            framework.selectedLink =
          framework.gaugePotentialValue framework.selectedGaugeConfiguration
              framework.selectedLink -
            (framework.gaugeParameterValue
                framework.selectedGaugeTransformation
                  framework.selectedFirstShiftedCorner -
              framework.gaugeParameterValue
                framework.selectedGaugeTransformation
                  framework.selectedPlaquetteCorner) /
              framework.latticeSpacingValue framework.latticeSpacing

/-- Journal p. 2449, equation (3.6), specialized to the selected link:
Wilson's compact angular variable is the finite-spacing rescaling
B = a g A. -/
def EquationThreeSixAngularLinkRescalingFormulaAt
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.linkFromTo framework.selectedLink
      framework.selectedPlaquetteCorner
        framework.selectedFirstShiftedCorner ∧
    framework.couplingForDescription framework.selectedGaugeCoupling
        framework.latticeDescription ∧
      0 < framework.latticeSpacingValue framework.latticeSpacing ∧
        0 < framework.couplingValue framework.selectedGaugeCoupling ∧
          framework.angularLinkValue framework.selectedGaugeConfiguration
              framework.selectedLink =
            framework.latticeSpacingValue framework.latticeSpacing *
              framework.couplingValue framework.selectedGaugeCoupling *
                framework.gaugePotentialValue
                  framework.selectedGaugeConfiguration framework.selectedLink

/-- Journal p. 2449, equation (3.8), specialized to the selected oriented
plaquette. The four link angles around its boundary enter with the two
forward and two backward signs in Wilson's lattice curl. -/
def EquationThreeEightPlaquettePhaseFormulaAt
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.orientedPlaquetteBoundary framework.selectedPlaquette
      framework.selectedLink framework.selectedPlaquetteSecondLink
        framework.selectedPlaquetteThirdLink
          framework.selectedPlaquetteFourthLink ∧
    framework.linkFromTo framework.selectedLink
      framework.selectedPlaquetteCorner
        framework.selectedFirstShiftedCorner ∧
      framework.linkFromTo framework.selectedPlaquetteSecondLink
        framework.selectedFirstShiftedCorner
          framework.selectedOppositeCorner ∧
        framework.linkFromTo framework.selectedPlaquetteThirdLink
          framework.selectedSecondShiftedCorner
            framework.selectedOppositeCorner ∧
          framework.linkFromTo framework.selectedPlaquetteFourthLink
            framework.selectedPlaquetteCorner
              framework.selectedSecondShiftedCorner ∧
            framework.plaquettePhaseValue framework.selectedGaugeConfiguration
                framework.selectedPlaquette =
              framework.angularLinkValue framework.selectedGaugeConfiguration
                  framework.selectedLink +
                framework.angularLinkValue framework.selectedGaugeConfiguration
                  framework.selectedPlaquetteSecondLink -
                framework.angularLinkValue framework.selectedGaugeConfiguration
                  framework.selectedPlaquetteThirdLink -
                framework.angularLinkValue framework.selectedGaugeConfiguration
                  framework.selectedPlaquetteFourthLink

/--
Journal p. 2454: if the selected spanning surface is built from
surfaceAreaInPlaquettes unit squares, then the lowest nonzero term appears
at that inverse-g-squared power. The paper's numerical coefficient and full
surface sum remain deferred calculations; this definition exposes the
minimal-area exponent that the former label-only field hid.
-/
def leadingPowerSetByMinimalArea
    (framework : LatticeGaugeFramework T)
    (description : T.Description) (loop : T.Loop)
    (surface : T.Surface) (coupling : T.Coupling) : Prop :=
  framework.leadingInverseCouplingPowerAt
      description loop surface coupling =
    framework.surfaceAreaInPlaquettes surface

/--
The scalar formula readout is attached to the exact lattice description,
loop, minimal surface, strong coupling, spacing, plaquette count, and leading
power selected by this paper-local framework.
-/
def StrongCouplingFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : LatticeGaugeFramework T) : Prop :=
  let readout := framework.strongCouplingFormulaReadout
  readout.description = framework.latticeDescription /\
    readout.loop = framework.selectedLoop /\
      readout.surface = framework.selectedSurface /\
        readout.coupling = framework.strongCoupling /\
          readout.latticeSpacingValue =
            framework.latticeSpacingValue framework.latticeSpacing /\
            readout.couplingValue =
              framework.couplingValue framework.strongCoupling /\
              readout.surfacePlaquetteCountValue =
                framework.surfaceAreaInPlaquettes framework.selectedSurface /\
                readout.leadingInverseCouplingPowerValue =
                  framework.leadingInverseCouplingPowerAt
                    framework.latticeDescription framework.selectedLoop
                      framework.selectedSurface framework.strongCoupling

def SelectedSurfaceFormulaPackageAt
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.StrongCouplingFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.strongCouplingFormulaReadout.SurfaceSourceFormulaAt

def SelectedAreaLawFormulaPackageAt
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.StrongCouplingFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.strongCouplingFormulaReadout.AreaLawSourceFormulaAt

def toLoopAreaConfinementContext
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.LoopAreaConfinementContext
      T.Description T.Regime T.Loop T.Surface T.QuarkPath T.StringTension where
  selectedDescription := framework.latticeDescription
  selectedRegime := framework.strongRegime
  selectedLoop := framework.selectedLoop
  selectedSurface := framework.selectedSurface
  selectedSources := framework.selectedQuarkPath
  selectedTension := framework.selectedStringTension
  validity :=
    { validAt := fun description regime =>
        framework.strongExpansionControlled
          description framework.strongCoupling regime }
  largeStaticSourceLoop := framework.largeSeparatedQuarkLoop
  surfaceSpansLoop := fun surface loop =>
    framework.loopBoundaryOfSurface loop surface
  positiveStringTension := framework.positiveStringTension
  loopExpectationHasAreaLaw := fun description _ loop surface _ =>
    framework.normalizedLoopExpectationHasAreaLaw
      description loop surface framework.strongCoupling
  linearlyRisingStaticPotential := fun description _ sources _ =>
    framework.largeSeparatedLoopSuppressed
        description sources framework.selectedLoop ∧
      ¬framework.finiteMassQuarkThresholdContribution description sources
  staticSourcesConfined := fun description _ sources =>
    ¬framework.isolatedQuarkAsymptoticState description sources ∧
      framework.quarkAntiquarkPathsRemainBound description sources

/-- Wilson's exact proof-free strong-coupling loop-area model. -/
def strongCouplingLoopAreaModel
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.LoopAreaConfinementCalculationModel
      T.Description T.Regime T.Loop T.Surface T.QuarkPath T.StringTension :=
  framework.toLoopAreaConfinementContext.selectedCalculation

theorem strong_coupling_loop_area_model_retains_paper_semantics
    (framework : LatticeGaugeFramework T) :
    framework.toLoopAreaConfinementContext
      |>.SelectedLoopAreaConfinementDataAt
        framework.strongCouplingLoopAreaModel :=
  rfl

/--
Wilson's paper-local interpretation keeps the finite-spacing strong-coupling
gauge theory, the loop calculation, and the represented separated
quark-antiquark configuration distinct.

Primary-source anchors: journal pp. 2445-2448 for the finite-spacing theory
and static-source loop, and pp. 2453-2455 for the closed-loop average,
spanning-surface expansion, minimal-area suppression, and binding
interpretation.
-/
def toLoopAreaConfinementInterpretation
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.LoopAreaConfinementInterpretation
      WilsonConfinementTheory WilsonConfinementWorld
        T.Description T.Regime T.Loop T.Surface
          T.QuarkPath T.StringTension where
  theoryUsesLoopAreaModel :=
    fun theory calculation =>
      theory = .finiteSpacingStrongCouplingGaugeTheory ∧
        calculation = framework.strongCouplingLoopAreaModel
  loopAreaModelRepresentsWorld :=
    fun calculation world =>
      calculation = framework.strongCouplingLoopAreaModel ∧
        world = .selectedBoundQuarkAntiquarkConfiguration
  theoryClaim := fun _ calculation claim =>
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementClaimHoldsAt calculation claim

def toGaugeRepresentationContext
    (framework : LatticeGaugeFramework T) :
    RepresentationContext
      T.GaugeConfiguration T.PhysicalConfiguration T.Quantity T.Value where
  represents := framework.represents
  relatedByRedundancy := fun first second =>
    ∃ transformation,
      framework.relatedByGaugeTransformation
        transformation first second
  valueAt := framework.quantityValue

def toFiniteRegulatorGaugeInvarianceContext
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext
      T.Description T.Regulator T.GaugeConfiguration
        T.PhysicalConfiguration T.Quantity T.Value where
  representation := framework.toGaugeRepresentationContext
  selectedDescription := framework.latticeDescription
  selectedRegulator := framework.latticeSpacing
  selectedAction := framework.gaugeActionQuantity
  selectedObservable := framework.closedLoopQuantity
  descriptionAt := framework.latticeFamily
  finiteRegulatorAt := fun description _ =>
    framework.finiteLatticeSpacing description
  gaugeActionQuantityAt := fun description quantity =>
    framework.plaquetteGaugeAction
      description framework.selectedPlaquette quantity
  closedGaugeObservableAt := fun description quantity =>
    framework.loopOrderedProductObservable
      description framework.selectedLoop quantity
  compactGaugeIntegrationAt := framework.compactLinkIntegration
  gaugeFixingUnnecessaryAt :=
    framework.functionalIntegralNeedsNoGaugeFixing

/--
Wilson's exact proof-free finite-spacing gauge model.

Primary-source anchors: journal pp. 2447-2451, especially Eqs. (3.2)-(3.14),
for the finite spacing, gauge transformations, action, closed-path quantity,
compact integration, and absence of a gauge-fixing term.
-/
def finiteSpacingGaugeModel
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.FiniteRegulatorGaugeCalculationModel
      T.Description T.Regulator T.GaugeConfiguration
        T.PhysicalConfiguration T.Quantity T.Value :=
  framework.toFiniteRegulatorGaugeInvarianceContext.selectedCalculation

theorem finite_spacing_gauge_model_retains_paper_semantics
    (framework : LatticeGaugeFramework T) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.SelectedFiniteRegulatorGaugeDataAt
        framework.finiteSpacingGaugeModel :=
  rfl

/--
Wilson's finite-spacing interpretation distinguishes the compact lattice gauge
theory, its selected action-and-loop calculation, and a represented pair of
gauge-related configurations.

Primary-source anchors: journal pp. 2445-2447 for angular links, compact
integration, plaquette action, closed-loop observables, exact gauge
transformations, and the absence of gauge fixing at finite spacing.
-/
def toFiniteRegulatorGaugeInterpretation
    (framework : LatticeGaugeFramework T) :
    PhysicsLogic.Framework.FiniteRegulatorGaugeInterpretation
      WilsonFiniteGaugeTheory WilsonFiniteGaugeWorld
        T.Description T.Regulator T.GaugeConfiguration
          T.PhysicalConfiguration T.Quantity T.Value where
  theoryUsesFiniteGaugeModel :=
    fun theory calculation =>
      theory = .finiteSpacingCompactGaugeTheory ∧
        calculation = framework.finiteSpacingGaugeModel
  finiteGaugeModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedGaugeEquivalentConfigurationPair ∧
        calculation = framework.finiteSpacingGaugeModel ∧
          framework.relatedByGaugeTransformation
            framework.selectedGaugeTransformation
              framework.selectedGaugeConfiguration
                framework.transformedGaugeConfiguration ∧
            framework.represents
              framework.selectedGaugeConfiguration
                framework.selectedPhysicalConfiguration ∧
              framework.represents
                framework.transformedGaugeConfiguration
                  framework.selectedPhysicalConfiguration
  theoryClaim := fun _ calculation claim =>
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeClaimHoldsAt calculation claim

def toContinuumLimitContext
    (framework : LatticeGaugeFramework T) :
    ContinuumLimitContext
      T.Regulator T.Description T.Regime T.Observable
        T.PredictionValue T.Symmetry where
  family := framework.latticeFamily
  continuumDescription := framework.continuumDescription
  predictions :=
    { observableIn := framework.observableIn
      predicts := framework.predicts }
  regulatorPresent := framework.regulatorPresent
  calculationValidAt := framework.calculationValidAt
  symmetryRealized := framework.symmetryRealized

def LatticeConstructionSetup
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.latticeFamily framework.latticeSpacing =
      framework.latticeDescription ∧
    framework.finiteLatticeSpacing framework.latticeDescription ∧
      framework.hypercubicEuclideanLattice
        framework.latticeDescription ∧
        framework.angularLinkVariable
          framework.latticeDescription framework.selectedLink ∧
          framework.compactLinkIntegration
            framework.latticeDescription ∧
            framework.diracQuarkCoupledThroughLink
              framework.latticeDescription framework.selectedLink ∧
              framework.plaquetteGaugeAction
                framework.latticeDescription framework.selectedPlaquette
                  framework.gaugeActionQuantity ∧
                framework.closedOrientedLoop framework.selectedLoop ∧
                  framework.loopOrderedProductObservable
                    framework.latticeDescription framework.selectedLoop
                      framework.closedLoopQuantity

def GaugeConstructionCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.LatticeConstructionSetup →
    framework.relatedByGaugeTransformation
        framework.selectedGaugeTransformation
          framework.selectedGaugeConfiguration
            framework.transformedGaugeConfiguration ∧
      framework.toGaugeRepresentationContext.InvariantQuantity
          framework.gaugeActionQuantity ∧
        framework.toGaugeRepresentationContext.InvariantQuantity
            framework.closedLoopQuantity ∧
          (framework.toGaugeRepresentationContext.InvariantQuantity
              framework.gaugeActionQuantity →
            framework.toGaugeRepresentationContext.InvariantQuantity
              framework.closedLoopQuantity →
              framework.functionalIntegralNeedsNoGaugeFixing
                framework.latticeDescription) ∧
            framework.classicalContinuumActionRecovered
              framework.latticeDescription
                framework.continuumDescription ∧
              framework.nonAbelianCompactGroupExtensionAvailable
                framework.latticeDescription ∧
                framework.EquationThreeFourGaugePotentialTransformationFormulaAt ∧
                  framework.EquationThreeSixAngularLinkRescalingFormulaAt ∧
                    framework.EquationThreeEightPlaquettePhaseFormulaAt

theorem exact_finite_spacing_gauge_invariance_controls_action_and_loop
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toGaugeRepresentationContext.InvariantQuantity
        framework.gaugeActionQuantity ∧
      framework.toGaugeRepresentationContext.InvariantQuantity
          framework.closedLoopQuantity ∧
        framework.functionalIntegralNeedsNoGaugeFixing
            framework.latticeDescription ∧
          framework.classicalContinuumActionRecovered
              framework.latticeDescription framework.continuumDescription ∧
            framework.nonAbelianCompactGroupExtensionAvailable
              framework.latticeDescription ∧
              framework.EquationThreeFourGaugePotentialTransformationFormulaAt ∧
                framework.EquationThreeSixAngularLinkRescalingFormulaAt ∧
                  framework.EquationThreeEightPlaquettePhaseFormulaAt := by
  have result := calculation setup
  have noGaugeFixing :=
    result.2.2.2.1 result.2.1 result.2.2.1
  exact
    ⟨result.2.1, result.2.2.1, noGaugeFixing,
      result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2⟩

/-- The finite-spacing gauge construction retains Wilson's displayed
selected-link transformation formula rather than only a named relation. -/
theorem gauge_construction_retains_equation_three_four_formula
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.EquationThreeFourGaugePotentialTransformationFormulaAt :=
  (calculation setup).2.2.2.2.2.2.1

/-- The finite-spacing gauge construction retains the angular-link rescaling
formula separately from the generic angular-link predicate. -/
theorem gauge_construction_retains_equation_three_six_formula
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.EquationThreeSixAngularLinkRescalingFormulaAt :=
  (calculation setup).2.2.2.2.2.2.2.1

/-- The finite-spacing gauge construction retains Wilson's oriented
plaquette-phase equation separately from the named plaquette action. -/
theorem gauge_construction_retains_equation_three_eight_formula
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.EquationThreeEightPlaquettePhaseFormulaAt :=
  (calculation setup).2.2.2.2.2.2.2.2

theorem lattice_setup_realizes_shared_finite_regulator_setup
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.SelectedFiniteRegulatorGaugeSetupAt
        framework.finiteSpacingGaugeModel := by
  rcases setup with
    ⟨descriptionAt, finite, _lattice, _angular, compact, _quark,
      action, _closed, observable⟩
  exact
    ⟨framework.finite_spacing_gauge_model_retains_paper_semantics,
      descriptionAt, finite, action, observable, compact⟩

theorem gauge_calculation_realizes_shared_quantity_invariance
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.GaugeInvarianceCalculationAt
        framework.latticeDescription framework.latticeSpacing
          framework.gaugeActionQuantity framework.closedLoopQuantity := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨descriptionAt, finite, action, observable, compact⟩
  rcases setup with
    ⟨_cachedDescriptionAt, _cachedFinite, lattice, angular,
      _cachedCompact, quark, _cachedAction, closed, _cachedObservable⟩
  have localSetup : framework.LatticeConstructionSetup :=
    ⟨descriptionAt, finite, lattice, angular, compact, quark, action,
      closed, observable⟩
  have result := calculation localSetup
  exact ⟨result.2.1, result.2.2.1⟩

theorem compact_integration_realizes_shared_gauge_fixing_bridge
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.GaugeFixingInterpretationBridgeAt
        framework.latticeDescription framework.latticeSpacing
          framework.gaugeActionQuantity framework.closedLoopQuantity := by
  intro sharedSetup actionInvariant observableInvariant
  rcases sharedSetup with
    ⟨descriptionAt, finite, action, observable, compact⟩
  rcases setup with
    ⟨_cachedDescriptionAt, _cachedFinite, lattice, angular,
      _cachedCompact, quark, _cachedAction, closed, _cachedObservable⟩
  have localSetup : framework.LatticeConstructionSetup :=
    ⟨descriptionAt, finite, lattice, angular, compact, quark, action,
      closed, observable⟩
  have result := calculation localSetup
  exact result.2.2.2.1 actionInvariant observableInvariant

theorem finite_spacing_inputs_make_shared_gauge_invariance_route_applicable
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeRouteApplicableAt
        framework.latticeDescription framework.latticeSpacing
          framework.gaugeActionQuantity framework.closedLoopQuantity := by
  let shared := framework.toFiniteRegulatorGaugeInvarianceContext
  exact
    shared.setup_calculation_and_bridge_make_route_applicable
      framework.finite_spacing_gauge_model_retains_paper_semantics
      (framework.lattice_setup_realizes_shared_finite_regulator_setup setup).2
      (framework.gauge_calculation_realizes_shared_quantity_invariance
        setup calculation)
      (framework.compact_integration_realizes_shared_gauge_fixing_bridge
        setup calculation)

theorem finite_spacing_construction_realizes_shared_gauge_invariance
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.EstablishedFiniteRegulatorGaugeInvarianceAt
        framework.latticeDescription framework.latticeSpacing
          framework.gaugeActionQuantity framework.closedLoopQuantity := by
  let shared := framework.toFiniteRegulatorGaugeInvarianceContext
  exact
    shared.applicable_route_establishes_finite_regulator_gauge_invariance
      (framework
        |>.finite_spacing_inputs_make_shared_gauge_invariance_route_applicable
          setup calculation)

/--
Primary-source anchors: journal pp. 2449-2450. The finite-spacing periodic
action is gauge invariant, the closed lattice line integral is an actual
regulated observable, and the compact finite-range integral requires no
gauge-fixing term. This theorem exposes those realized outputs directly,
rather than retaining only implication-valued calculation and bridge fields.
-/
theorem finite_spacing_construction_exhibits_nonvacuous_shared_gauge_invariance
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.finiteSpacingGaugeModel
      |>.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_exhibits_nonvacuous_finite_regulator_route
        (framework
          |>.finite_spacing_construction_realizes_shared_gauge_invariance
            setup calculation)

/--
The raw finite-spacing route structurally explains the selected shared
action-and-loop phenomenon without consuming the established endpoint.
-/
theorem
    finite_spacing_inputs_realize_structural_finite_regulator_gauge_invariance_explanation
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.finiteSpacingGaugeModel := by
  simpa [finiteSpacingGaugeModel,
    PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext.selectedCalculation]
    using
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.applicable_route_realizes_structural_finite_regulator_gauge_invariance_explanation
          (framework
            |>.finite_spacing_inputs_make_shared_gauge_invariance_route_applicable
              setup calculation))

/-!
Wilson's source-sensitive relation preserves the route on journal
pp. 2449-2450: finite hypercubic spacing, angular links, the exact lattice
gauge transformation, gauge-invariant plaquette action and closed-path
quantity, compact periodic integration, and the resulting absence of a
gauge-fixing term. The two named paper-local propositions below retain those
premises and outputs without storing a shared established endpoint.
-/
def wilsonFiniteRegulatorGaugeDerivationObtains
    (framework : LatticeGaugeFramework T) :
    WilsonFiniteRegulatorGaugeDerivation → Prop
  | .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration =>
      framework.LatticeConstructionSetup ∧
        framework.GaugeConstructionCalculation

/--
Wilson's typed source derivation reconstructs the raw shared finite-regulator
route rather than storing an established gauge-invariance endpoint.
-/
theorem
    wilson_finite_regulator_gauge_source_derivation_makes_shared_route_applicable
    (framework : LatticeGaugeFramework T)
    (source :
      framework.wilsonFiniteRegulatorGaugeDerivationObtains
        .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeRouteApplicableAt
        framework.latticeDescription framework.latticeSpacing
          framework.gaugeActionQuantity framework.closedLoopQuantity := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework.finite_spacing_inputs_make_shared_gauge_invariance_route_applicable
      setup calculation

/--
The original angular-link, plaquette-action, closed-path, and compact-integral
route realizes the source-sensitive shared explanation without consuming the
ordinary explanation or established shared endpoint.
-/
theorem
    angular_link_gauge_transformation_plaquette_loop_and_compact_integration_realize_source_structural_finite_regulator_gauge_invariance_explanation
    (framework : LatticeGaugeFramework T)
    (source :
      framework.wilsonFiniteRegulatorGaugeDerivationObtains
        .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.finiteSpacingGaugeModel
        WilsonFiniteRegulatorGaugeDerivation.angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
        framework.wilsonFiniteRegulatorGaugeDerivationObtains := by
  have route :=
    framework
      |>.wilson_finite_regulator_gauge_source_derivation_makes_shared_route_applicable
        source
  simpa [finiteSpacingGaugeModel,
    PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext.selectedCalculation]
    using
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.source_derivation_and_applicable_route_realize_source_structural_finite_regulator_gauge_invariance_explanation
          .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
          framework.wilsonFiniteRegulatorGaugeDerivationObtains source route)

theorem finite_spacing_construction_realizes_every_regulated_gauge_claim
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation) :
    ∀ claim,
      PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext.FiniteRegulatorGaugeRouteEstablishesClaim
          claim →
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.FiniteRegulatorGaugeClaimHoldsAt
            framework.finiteSpacingGaugeModel claim) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_realizes_every_regulated_claim
        (framework
          |>.finite_spacing_construction_realizes_shared_gauge_invariance
            setup calculation)

/--
The exact finite-spacing model and a selected commonly represented
gauge-related pair supply theory/model and model/world grounding independently
of the invariance calculation and gauge-fixing conclusion.
-/
theorem finite_spacing_gauge_model_inputs_establish_theory_model_grounding
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (selectedRelated :
      framework.relatedByGaugeTransformation
        framework.selectedGaugeTransformation
          framework.selectedGaugeConfiguration
            framework.transformedGaugeConfiguration)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundingAt
        framework.toFiniteRegulatorGaugeInterpretation
        .finiteSpacingCompactGaugeTheory
        .selectedGaugeEquivalentConfigurationPair
        framework.latticeDescription framework.latticeSpacing
        framework.gaugeActionQuantity framework.closedLoopQuantity := by
  apply
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.theory_model_inputs_establish_grounding
        framework.toFiniteRegulatorGaugeInterpretation
  · exact framework.lattice_setup_realizes_shared_finite_regulator_setup setup
  · exact ⟨rfl, rfl⟩
  · exact
      ⟨rfl, rfl, selectedRelated, selectedRepresents,
        transformedRepresents⟩
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem finite_spacing_construction_establishes_theory_model_grounded_gauge_invariance
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        framework.toFiniteRegulatorGaugeInterpretation
        .finiteSpacingCompactGaugeTheory
        .selectedGaugeEquivalentConfigurationPair
        framework.latticeDescription framework.latticeSpacing
        framework.gaugeActionQuantity framework.closedLoopQuantity := by
  have established :=
    framework.finite_spacing_construction_realizes_shared_gauge_invariance
      setup calculation
  have selectedRelated := (calculation setup).1
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_and_grounding_establish_theory_model_grounded_invariance
        framework.toFiniteRegulatorGaugeInterpretation
        established
        (framework
          |>.finite_spacing_gauge_model_inputs_establish_theory_model_grounding
            setup selectedRelated selectedRepresents transformedRepresents)

theorem finite_spacing_construction_transfers_every_regulated_gauge_claim
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration) :
    ∀ claim,
      PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext.FiniteRegulatorGaugeRouteEstablishesClaim
          claim →
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.toTheoryModelContext
            framework.toFiniteRegulatorGaugeInterpretation
          |>.theoryEntails
            (PhysicsLogic.Framework.finiteRegulatorGaugeTheoryAt
              WilsonFiniteGaugeTheory.finiteSpacingCompactGaugeTheory
              framework.finiteSpacingGaugeModel)
            claim ()) ∧
          (framework.toFiniteRegulatorGaugeInvarianceContext
            |>.toTheoryModelContext
              framework.toFiniteRegulatorGaugeInterpretation
            |>.trueIn
              (PhysicsLogic.Framework.finiteRegulatorGaugeWorldAt
                WilsonFiniteGaugeWorld.selectedGaugeEquivalentConfigurationPair
                framework.finiteSpacingGaugeModel)
              claim ()) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_invariance_transfers_every_regulated_claim_to_theory_and_world
        (framework
          |>.finite_spacing_construction_establishes_theory_model_grounded_gauge_invariance
            setup calculation selectedRepresents transformedRepresents)

theorem finite_spacing_construction_and_orbit_completeness_establish_physical_gauge_values
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundedPhysicalGaugeValuesAt
        framework.toFiniteRegulatorGaugeInterpretation
        .finiteSpacingCompactGaugeTheory
        .selectedGaugeEquivalentConfigurationPair
        framework.latticeDescription framework.latticeSpacing
        framework.gaugeActionQuantity framework.closedLoopQuantity := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_invariance_and_orbit_completeness_establish_physical_values
        (framework
          |>.finite_spacing_construction_establishes_theory_model_grounded_gauge_invariance
            setup calculation selectedRepresents transformedRepresents)
        ⟨framework.selectedGaugeConfiguration,
          framework.selectedPhysicalConfiguration, selectedRepresents⟩
        oneOrbit

theorem finite_spacing_construction_and_orbit_completeness_realizes_every_shared_gauge_claim
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    ∀ claim,
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.FiniteRegulatorGaugeClaimHoldsAt
          framework.finiteSpacingGaugeModel claim) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.orbit_complete_physical_values_realize_every_shared_claim
        (framework
          |>.finite_spacing_construction_and_orbit_completeness_establish_physical_gauge_values
            setup calculation selectedRepresents transformedRepresents
              oneOrbit).1

theorem finite_spacing_construction_and_orbit_completeness_transfers_every_shared_gauge_claim
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (transformedRepresents :
      framework.represents
        framework.transformedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    ∀ claim,
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.toTheoryModelContext
          framework.toFiniteRegulatorGaugeInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.finiteRegulatorGaugeTheoryAt
            WilsonFiniteGaugeTheory.finiteSpacingCompactGaugeTheory
            framework.finiteSpacingGaugeModel)
          claim ()) ∧
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.toTheoryModelContext
            framework.toFiniteRegulatorGaugeInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.finiteRegulatorGaugeWorldAt
              WilsonFiniteGaugeWorld.selectedGaugeEquivalentConfigurationPair
              framework.finiteSpacingGaugeModel)
            claim ()) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_physical_values_transfer_every_shared_claim_to_theory_and_world
        (framework
          |>.finite_spacing_construction_and_orbit_completeness_establish_physical_gauge_values
            setup calculation selectedRepresents transformedRepresents
              oneOrbit)

theorem gauge_invariant_quantities_are_physical_given_orbit_completeness
    (framework : LatticeGaugeFramework T)
    (setup : framework.LatticeConstructionSetup)
    (calculation : framework.GaugeConstructionCalculation)
    (selectedRepresents :
      framework.represents
        framework.selectedGaugeConfiguration
          framework.selectedPhysicalConfiguration)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    framework.toGaugeRepresentationContext.ValueIsPhysical
        framework.gaugeActionQuantity ∧
      framework.toGaugeRepresentationContext.ValueIsPhysical
        framework.closedLoopQuantity := by
  have invariant :=
    framework.exact_finite_spacing_gauge_invariance_controls_action_and_loop
      setup calculation
  exact
    ⟨invariant_quantity_is_representation_independent
        framework.toGaugeRepresentationContext
          framework.gaugeActionQuantity
          ⟨framework.selectedGaugeConfiguration,
            framework.selectedPhysicalConfiguration, selectedRepresents⟩
          invariant.1 oneOrbit,
      invariant_quantity_is_representation_independent
        framework.toGaugeRepresentationContext
          framework.closedLoopQuantity
          ⟨framework.selectedGaugeConfiguration,
            framework.selectedPhysicalConfiguration, selectedRepresents⟩
          invariant.2.1 oneOrbit⟩

def TransferMatrixSetup
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.euclideanVacuumExpectationDefined
      framework.latticeDescription ∧
    framework.transferMatrixConstructed
      framework.latticeDescription framework.selectedTransferMatrix

def TransferMatrixCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.TransferMatrixSetup →
    framework.transferMatrixHermitian framework.selectedTransferMatrix ∧
      (framework.transferMatrixSpectrumPositive
          framework.selectedTransferMatrix →
        framework.HamiltonianDefinedFromLogarithm
            framework.selectedTransferMatrix framework.selectedHamiltonian ∧
          framework.imaginaryTimePropagationRecovered
            framework.selectedTransferMatrix framework.selectedHamiltonian
              framework.latticeSpacing)

def TransferMatrixScopeAssessment
    (framework : LatticeGaugeFramework T) : Prop :=
  ¬framework.paperSuppliesPositiveSpectrumProof
      framework.selectedTransferMatrix ∧
    ¬framework.symmetryRealized
      framework.latticeDescription framework.euclideanSymmetry ∧
      ¬framework.symmetryRealized
        framework.latticeDescription framework.lorentzSymmetry

theorem transfer_matrix_quantization_is_conditional_and_regulated
    (framework : LatticeGaugeFramework T)
    (setup : framework.TransferMatrixSetup)
    (calculation : framework.TransferMatrixCalculation)
    (scope : framework.TransferMatrixScopeAssessment) :
    framework.transferMatrixHermitian framework.selectedTransferMatrix ∧
      (framework.transferMatrixSpectrumPositive
          framework.selectedTransferMatrix →
        framework.HamiltonianDefinedFromLogarithm
            framework.selectedTransferMatrix framework.selectedHamiltonian ∧
          framework.imaginaryTimePropagationRecovered
            framework.selectedTransferMatrix framework.selectedHamiltonian
              framework.latticeSpacing) ∧
        ¬framework.paperSuppliesPositiveSpectrumProof
          framework.selectedTransferMatrix ∧
          ¬framework.symmetryRealized
            framework.latticeDescription framework.euclideanSymmetry ∧
            ¬framework.symmetryRealized
              framework.latticeDescription framework.lorentzSymmetry := by
  have result := calculation setup
  exact ⟨result.1, result.2, scope.1, scope.2.1, scope.2.2⟩

def StrongCouplingSetup
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.stronglyCoupled
      framework.strongCoupling framework.strongRegime ∧
    framework.strongExpansionControlled
        framework.latticeDescription framework.strongCoupling
          framework.strongRegime ∧
      framework.closedOrientedLoop framework.selectedLoop ∧
        framework.loopBoundaryOfSurface
          framework.selectedLoop framework.selectedSurface ∧
          framework.surfaceHasMinimalLatticeArea
            framework.selectedSurface framework.selectedLoop

def SurfaceExpansionCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.StrongCouplingSetup →
    framework.lowestNonzeroTermTilesSurface
        framework.latticeDescription framework.selectedLoop
          framework.selectedSurface framework.strongCoupling ∧
      framework.leadingPowerSetByMinimalArea
          framework.latticeDescription framework.selectedLoop
            framework.selectedSurface framework.strongCoupling ∧
        framework.fullExpansionSumsSpanningSurfaces
          framework.latticeDescription framework.selectedLoop
            framework.strongCoupling ∧
          framework.SelectedSurfaceFormulaPackageAt

theorem strong_coupling_expansion_is_a_sum_over_spanning_surfaces
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (calculation : framework.SurfaceExpansionCalculation)
    (formulaPackage : framework.SelectedSurfaceFormulaPackageAt) :
    framework.lowestNonzeroTermTilesSurface
        framework.latticeDescription framework.selectedLoop
          framework.selectedSurface framework.strongCoupling ∧
      framework.leadingPowerSetByMinimalArea
          framework.latticeDescription framework.selectedLoop
            framework.selectedSurface framework.strongCoupling ∧
        framework.fullExpansionSumsSpanningSurfaces
          framework.latticeDescription framework.selectedLoop
          framework.strongCoupling ∧
          framework.SelectedSurfaceFormulaPackageAt := by
  rcases calculation setup with ⟨tiles, leading, surfaceSum, _⟩
  exact ⟨tiles, leading, surfaceSum, formulaPackage⟩

theorem surface_calculation_retains_strong_coupling_formula_package
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (calculation : framework.SurfaceExpansionCalculation) :
    framework.SelectedSurfaceFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, formulas⟩
  exact formulas

theorem minimal_surface_sets_leading_inverse_coupling_power
    (framework : LatticeGaugeFramework T)
    (description : T.Description) (loop : T.Loop)
    (surface : T.Surface) (coupling : T.Coupling)
    (leading :
      framework.leadingPowerSetByMinimalArea
        description loop surface coupling) :
    framework.leadingInverseCouplingPowerAt
        description loop surface coupling =
      framework.surfaceAreaInPlaquettes surface :=
  leading

def AreaLawCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.StrongCouplingSetup →
    framework.SurfaceExpansionCalculation →
      framework.normalizedLoopExpectationHasAreaLaw
        framework.latticeDescription framework.selectedLoop
          framework.selectedSurface framework.strongCoupling ∧
        framework.SelectedAreaLawFormulaPackageAt

theorem area_calculation_retains_strong_coupling_formula_package
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation) :
    framework.SelectedAreaLawFormulaPackageAt :=
  (areaCalculation setup surfaceCalculation).2

/--
The scope retained from Wilson's discussion before the binding inference:
quark vacuum loops are neglected, which he later says is reasonable only for
small hopping parameter K. Nearby vacuum loops can otherwise shield a large
loop, so this is not supplied by the area law itself.
-/
def VacuumLoopScopeAssessment
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.smallHoppingParameter
      framework.selectedHoppingParameter framework.strongRegime ∧
    framework.quarkVacuumLoopsNegligible
      framework.latticeDescription framework.selectedHoppingParameter
        framework.strongRegime

theorem vacuum_loop_scope_retains_small_hopping_and_negligible_quark_loops
    (framework : LatticeGaugeFramework T)
    (scope : framework.VacuumLoopScopeAssessment) :
    framework.smallHoppingParameter
        framework.selectedHoppingParameter framework.strongRegime ∧
      framework.quarkVacuumLoopsNegligible
        framework.latticeDescription framework.selectedHoppingParameter
          framework.strongRegime :=
  scope

def BindingInterpretationBridge
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.VacuumLoopScopeAssessment →
    framework.normalizedLoopExpectationHasAreaLaw
        framework.latticeDescription framework.selectedLoop
          framework.selectedSurface framework.strongCoupling →
      framework.largeSeparatedQuarkLoop
          framework.selectedQuarkPath framework.selectedLoop →
        framework.largeSeparatedLoopSuppressed
            framework.latticeDescription framework.selectedQuarkPath
              framework.selectedLoop ∧
          ¬framework.finiteMassQuarkThresholdContribution
              framework.latticeDescription framework.selectedQuarkPath ∧
            ¬framework.isolatedQuarkAsymptoticState
                framework.latticeDescription framework.selectedQuarkPath ∧
              framework.quarkAntiquarkPathsRemainBound
                framework.latticeDescription framework.selectedQuarkPath

theorem area_law_and_binding_bridge_exclude_free_quarks
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (surfaceFormula : framework.SelectedSurfaceFormulaPackageAt)
    (areaFormula : framework.SelectedAreaLawFormulaPackageAt)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (bridge : framework.BindingInterpretationBridge) :
    framework.normalizedLoopExpectationHasAreaLaw
        framework.latticeDescription framework.selectedLoop
          framework.selectedSurface framework.strongCoupling ∧
      framework.largeSeparatedLoopSuppressed
          framework.latticeDescription framework.selectedQuarkPath
            framework.selectedLoop ∧
        ¬framework.finiteMassQuarkThresholdContribution
            framework.latticeDescription framework.selectedQuarkPath ∧
          ¬framework.isolatedQuarkAsymptoticState
              framework.latticeDescription framework.selectedQuarkPath ∧
            framework.quarkAntiquarkPathsRemainBound
              framework.latticeDescription framework.selectedQuarkPath ∧
              framework.SelectedSurfaceFormulaPackageAt ∧
                framework.SelectedAreaLawFormulaPackageAt := by
  have areaOutput := areaCalculation setup surfaceCalculation
  have areaLaw := areaOutput.1
  have binding := bridge vacuumScope areaLaw separated
  exact
    ⟨areaLaw, binding.1, binding.2.1, binding.2.2.1,
      binding.2.2.2, surfaceFormula, areaFormula⟩

theorem strong_coupling_setup_realizes_shared_loop_area_setup
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension) :
    framework.toLoopAreaConfinementContext
      |>.LoopAreaSetupAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension :=
  ⟨setup.2.1, separated, setup.2.2.2.1, positiveTension⟩

theorem strong_coupling_setup_realizes_shared_selected_loop_area_setup
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension) :
    framework.toLoopAreaConfinementContext
      |>.SelectedLoopAreaConfinementSetupAt
        framework.strongCouplingLoopAreaModel :=
  ⟨framework.strong_coupling_loop_area_model_retains_paper_semantics,
    framework.strong_coupling_setup_realizes_shared_loop_area_setup
      setup separated positiveTension⟩

theorem strong_coupling_area_law_realizes_shared_calculation
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation) :
    framework.toLoopAreaConfinementContext
      |>.AreaLawCalculationAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension := by
  intro _
  exact (areaCalculation setup surfaceCalculation).1

theorem binding_bridge_realizes_shared_linear_potential
    (framework : LatticeGaugeFramework T)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.LinearPotentialInterpretationBridgeAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension := by
  intro sharedSetup areaLaw
  have binding := bridge vacuumScope areaLaw sharedSetup.2.1
  exact ⟨binding.1, binding.2.1⟩

theorem binding_bridge_realizes_shared_confinement
    (framework : LatticeGaugeFramework T)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.ConfinementInterpretationBridgeAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension := by
  intro sharedSetup areaLaw _
  have binding := bridge vacuumScope areaLaw sharedSetup.2.1
  exact ⟨binding.2.2.1, binding.2.2.2⟩

/--
Wilson's finite-spacing gauge construction is the regulated description used
by the strong-coupling loop calculation. Strong-coupling control remains an
independent paper-local premise; exact gauge invariance does not supply it.
-/
theorem finite_spacing_gauge_construction_is_admissible_for_strong_loop_regime
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup) :
    framework.toLoopAreaConfinementContext
      |>.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.latticeDescription framework.latticeSpacing
        framework.gaugeActionQuantity framework.closedLoopQuantity
        framework.strongRegime := by
  intro _gaugeSetup _actionInvariant _observableInvariant _gaugeFixingFree
  exact setup.2.1

/--
Raw source premises for Wilson 1974, journal pp. 2453-2455. The exact
finite-spacing gauge construction, strong-coupling spanning-surface
calculation, small-hopping/vacuum-loop scope, separated static sources,
positive tension, and binding interpretation remain distinct. No shared
established confinement endpoint is stored.
-/
def WilsonLoopAreaConfinementDerivationObtains
    (framework : LatticeGaugeFramework T) :
    WilsonLoopAreaConfinementDerivation → Prop
  | .strongCouplingSpanningSurfaceExpansionAndBinding =>
      framework.LatticeConstructionSetup ∧
        framework.GaugeConstructionCalculation ∧
          framework.StrongCouplingSetup ∧
            framework.SurfaceExpansionCalculation ∧
              framework.AreaLawCalculation ∧
                framework.VacuumLoopScopeAssessment ∧
                  framework.largeSeparatedQuarkLoop
                      framework.selectedQuarkPath framework.selectedLoop ∧
                    framework.positiveStringTension
                        framework.selectedStringTension ∧
                      framework.BindingInterpretationBridge

theorem strong_coupling_inputs_make_shared_loop_area_route_applicable
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementRouteApplicableAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension := by
  have establishedGauge :=
    framework.finite_spacing_construction_realizes_shared_gauge_invariance
      latticeSetup gaugeCalculation
  exact
    framework.toLoopAreaConfinementContext
      |>.compatible_finite_gauge_and_loop_calculations_make_route_applicable
      framework.toFiniteRegulatorGaugeInvarianceContext
      framework.strong_coupling_loop_area_model_retains_paper_semantics
      establishedGauge
      (framework
        |>.finite_spacing_gauge_construction_is_admissible_for_strong_loop_regime
          setup)
      separated setup.2.2.2.1 positiveTension
      (framework.strong_coupling_area_law_realizes_shared_calculation
        setup surfaceCalculation areaCalculation)
      (framework.binding_bridge_realizes_shared_linear_potential
        vacuumScope bridge)
      (framework.binding_bridge_realizes_shared_confinement
        vacuumScope bridge)

theorem strong_coupling_route_realizes_shared_loop_area_confinement
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.EstablishedLoopAreaConfinementAt
        framework.latticeDescription framework.strongRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedQuarkPath framework.selectedStringTension := by
  let shared := framework.toLoopAreaConfinementContext
  exact
    shared.applicable_route_establishes_loop_area_confinement
      (framework
        |>.strong_coupling_inputs_make_shared_loop_area_route_applicable
          latticeSetup gaugeCalculation setup surfaceCalculation
            areaCalculation vacuumScope separated positiveTension bridge)

/--
Wilson's strong-coupling route directly realizes the selected finite-regime
loop-area physics: the spanning-surface expansion gives area suppression, and
the separate binding interpretation yields the static-source confinement
claim at that same selected loop datum.

Primary-source anchors: journal pp. 2453-2455, especially the closed-loop
average, spanning surfaces with boundary P, minimal-area suppression, and the
quark-binding interpretation.
-/
theorem strong_coupling_route_exhibits_nonvacuous_shared_loop_area_confinement
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.strongCouplingLoopAreaModel
      |>.NonvacuousLoopAreaConfinementAt := by
  simpa [strongCouplingLoopAreaModel,
    PhysicsLogic.Framework.LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.established_confinement_exhibits_nonvacuous_loop_area_route
          (framework.strong_coupling_route_realizes_shared_loop_area_confinement
            latticeSetup gaugeCalculation setup surfaceCalculation
              areaCalculation vacuumScope separated positiveTension bridge))

/--
Wilson's spanning-surface area calculation and separate binding
interpretation realize the shared structural explanation of the selected
finite-regime static-source confinement phenomenon.
-/
theorem strong_coupling_route_realizes_structural_confinement_explanation
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.DirectStructuralLoopAreaConfinementExplanationAt
        framework.strongCouplingLoopAreaModel := by
  simpa [strongCouplingLoopAreaModel,
    PhysicsLogic.Framework.LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.applicable_route_realizes_structural_loop_area_confinement_explanation
          (framework
            |>.strong_coupling_inputs_make_shared_loop_area_route_applicable
              latticeSetup gaugeCalculation setup surfaceCalculation
                areaCalculation vacuumScope separated positiveTension bridge))

/--
Wilson's analytic strong-coupling surface expansion realizes a
source-sensitive explanation of the selected loop-area confinement result.
It consumes neither a shared established endpoint nor the later weak-coupling,
phase-transition, and string-model discussion.
-/
theorem
    strong_coupling_inputs_realize_source_structural_loop_area_confinement_explanation
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.SourceStructuralLoopAreaConfinementExplanationAt
        framework.strongCouplingLoopAreaModel
        .strongCouplingSpanningSurfaceExpansionAndBinding
        framework.WilsonLoopAreaConfinementDerivationObtains := by
  have sourceRealized :
      framework.WilsonLoopAreaConfinementDerivationObtains
        .strongCouplingSpanningSurfaceExpansionAndBinding :=
    ⟨latticeSetup, gaugeCalculation, setup, surfaceCalculation,
      areaCalculation, vacuumScope, separated, positiveTension, bridge⟩
  simpa [strongCouplingLoopAreaModel,
    PhysicsLogic.Framework.LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.source_derivation_and_applicable_route_realize_source_structural_loop_area_confinement_explanation
          .strongCouplingSpanningSurfaceExpansionAndBinding
          framework.WilsonLoopAreaConfinementDerivationObtains sourceRealized
          (framework
            |>.strong_coupling_inputs_make_shared_loop_area_route_applicable
              latticeSetup gaugeCalculation setup surfaceCalculation
                areaCalculation vacuumScope separated positiveTension bridge))

/--
Wilson's strong-coupling source route retains both source-sensitive stages:
the finite angular-link gauge construction and the later spanning-surface
confinement explanation. The conjunction records that the loop calculation
uses the regulated gauge construction without claiming that gauge invariance
alone produces confinement.
-/
theorem
    strong_coupling_inputs_realize_source_gauge_and_loop_area_explanations
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    (framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.finiteSpacingGaugeModel
        WilsonFiniteRegulatorGaugeDerivation.angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
        framework.wilsonFiniteRegulatorGaugeDerivationObtains) ∧
      (framework.toLoopAreaConfinementContext
        |>.SourceStructuralLoopAreaConfinementExplanationAt
          framework.strongCouplingLoopAreaModel
          .strongCouplingSpanningSurfaceExpansionAndBinding
          framework.WilsonLoopAreaConfinementDerivationObtains) :=
  ⟨framework
      |>.angular_link_gauge_transformation_plaquette_loop_and_compact_integration_realize_source_structural_finite_regulator_gauge_invariance_explanation
        ⟨latticeSetup, gaugeCalculation⟩,
    framework
      |>.strong_coupling_inputs_realize_source_structural_loop_area_confinement_explanation
        latticeSetup gaugeCalculation setup surfaceCalculation
          areaCalculation vacuumScope separated positiveTension bridge⟩

/--
Wilson's source-order route retains the finite-spacing gauge construction as
direct content of the strong-coupling confinement endpoint.
-/
theorem
    strong_coupling_route_exhibits_nonvacuous_finite_gauge_supported_loop_area_confinement
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.latticeDescription framework.latticeSpacing
        framework.gaugeActionQuantity framework.closedLoopQuantity
        framework.strongRegime framework.selectedLoop framework.selectedSurface
        framework.selectedQuarkPath framework.selectedStringTension := by
  have establishedGauge :=
    framework.finite_spacing_construction_realizes_shared_gauge_invariance
      latticeSetup gaugeCalculation
  exact
    framework.toLoopAreaConfinementContext
      |>.compatible_finite_gauge_and_loop_calculations_exhibit_nonvacuous_finite_gauge_supported_confinement
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.strong_coupling_loop_area_model_retains_paper_semantics
        establishedGauge
        (framework
          |>.finite_spacing_gauge_construction_is_admissible_for_strong_loop_regime
            setup)
        separated setup.2.2.2.1 positiveTension
        (framework.strong_coupling_area_law_realizes_shared_calculation
          setup surfaceCalculation areaCalculation)
        (framework.binding_bridge_realizes_shared_linear_potential
          vacuumScope bridge)
        (framework.binding_bridge_realizes_shared_confinement
          vacuumScope bridge)

/--
Wilson's paper-local handoff preserves the printed compact-link gauge
equations, the analytic minimal-surface and normalized-area formulas, the
small-hopping vacuum-loop restriction, and the selected binding inference.
-/
def wilsonFiniteGaugeLoopAreaHandoffDerivationObtains
    (framework : LatticeGaugeFramework T) :
    WilsonFiniteGaugeLoopAreaHandoffDerivation -> Prop
  | .angularGaugePlaquetteMinimalSurfaceNormalizedAreaAndQuenchedBinding =>
      framework.wilsonFiniteRegulatorGaugeDerivationObtains
          .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration ∧
        framework.WilsonLoopAreaConfinementDerivationObtains
            .strongCouplingSpanningSurfaceExpansionAndBinding ∧
          framework.EquationThreeFourGaugePotentialTransformationFormulaAt ∧
            framework.EquationThreeSixAngularLinkRescalingFormulaAt ∧
              framework.EquationThreeEightPlaquettePhaseFormulaAt ∧
                framework.SelectedSurfaceFormulaPackageAt ∧
                  framework.SelectedAreaLawFormulaPackageAt ∧
                    framework.VacuumLoopScopeAssessment ∧
                      framework.lowestNonzeroTermTilesSurface
                          framework.latticeDescription framework.selectedLoop
                            framework.selectedSurface framework.strongCoupling ∧
                        framework.fullExpansionSumsSpanningSurfaces
                            framework.latticeDescription framework.selectedLoop
                              framework.strongCoupling ∧
                          framework.quarkAntiquarkPathsRemainBound
                            framework.latticeDescription framework.selectedQuarkPath

/--
The original exact compact-gauge construction, controlled spanning-surface
expansion, source-qualified normalized loop formulas, and quenched binding
argument realize a genuinely source-sensitive regulated confinement join.
-/
theorem
    compact_gauge_minimal_surface_and_quenched_binding_realize_source_sensitive_loop_confinement
    (framework : LatticeGaugeFramework T)
    (source :
      framework.WilsonLoopAreaConfinementDerivationObtains
        .strongCouplingSpanningSurfaceExpansionAndBinding) :
    framework.toLoopAreaConfinementContext
      |>.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        framework.toFiniteRegulatorGaugeInvarianceContext
          framework.finiteSpacingGaugeModel
          framework.strongCouplingLoopAreaModel
          .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
          framework.wilsonFiniteRegulatorGaugeDerivationObtains
          .strongCouplingSpanningSurfaceExpansionAndBinding
          framework.WilsonLoopAreaConfinementDerivationObtains
          .angularGaugePlaquetteMinimalSurfaceNormalizedAreaAndQuenchedBinding
          framework.wilsonFiniteGaugeLoopAreaHandoffDerivationObtains := by
  rcases source with
    ⟨latticeSetup, gaugeCalculation, setup, surfaceCalculation,
      areaCalculation, vacuumScope, separated, positiveTension, bridge⟩
  have loopSource :
      framework.WilsonLoopAreaConfinementDerivationObtains
        .strongCouplingSpanningSurfaceExpansionAndBinding :=
    ⟨latticeSetup, gaugeCalculation, setup, surfaceCalculation,
      areaCalculation, vacuumScope, separated, positiveTension, bridge⟩
  have sourceExplanations :=
    framework.strong_coupling_inputs_realize_source_gauge_and_loop_area_explanations
      latticeSetup gaugeCalculation setup surfaceCalculation areaCalculation
        vacuumScope separated positiveTension bridge
  have supported :=
    framework
      |>.strong_coupling_route_exhibits_nonvacuous_finite_gauge_supported_loop_area_confinement
        latticeSetup gaugeCalculation setup surfaceCalculation areaCalculation
          vacuumScope separated positiveTension bridge
  have gaugeFormulas :=
    framework.exact_finite_spacing_gauge_invariance_controls_action_and_loop
      latticeSetup gaugeCalculation
  have surfaceFormulas :=
    framework.surface_calculation_retains_strong_coupling_formula_package
      setup surfaceCalculation
  have areaFormulas :=
    framework.area_calculation_retains_strong_coupling_formula_package
      setup surfaceCalculation areaCalculation
  have surface := surfaceCalculation setup
  have binding :=
    bridge vacuumScope (areaCalculation setup surfaceCalculation).1 separated
  have handoff :
      framework.wilsonFiniteGaugeLoopAreaHandoffDerivationObtains
        .angularGaugePlaquetteMinimalSurfaceNormalizedAreaAndQuenchedBinding :=
    ⟨⟨latticeSetup, gaugeCalculation⟩, loopSource,
      gaugeFormulas.2.2.2.2.2.1,
      gaugeFormulas.2.2.2.2.2.2.1,
      gaugeFormulas.2.2.2.2.2.2.2,
      surfaceFormulas, areaFormulas, vacuumScope,
      surface.1, surface.2.2.1, binding.2.2.2⟩
  exact
    framework.toLoopAreaConfinementContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_finite_gauge_loop_confinement
        framework.toFiniteRegulatorGaugeInvarianceContext
          .angularLinkGaugeTransformationPlaquetteLoopAndCompactIntegration
          framework.wilsonFiniteRegulatorGaugeDerivationObtains
          .strongCouplingSpanningSurfaceExpansionAndBinding
          framework.WilsonLoopAreaConfinementDerivationObtains
          .angularGaugePlaquetteMinimalSurfaceNormalizedAreaAndQuenchedBinding
          framework.wilsonFiniteGaugeLoopAreaHandoffDerivationObtains
          framework.finite_spacing_gauge_model_retains_paper_semantics
          framework.strong_coupling_loop_area_model_retains_paper_semantics
          rfl supported sourceExplanations.1 sourceExplanations.2 handoff

theorem strong_coupling_route_realizes_every_shared_loop_area_claim
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    ∀ claim,
      framework.toLoopAreaConfinementContext
        |>.LoopAreaConfinementClaimHoldsAt
          (PhysicsLogic.Framework.loopAreaConfinementCalculationModelAt
            framework.toLoopAreaConfinementContext
              framework.latticeDescription framework.strongRegime
              framework.selectedLoop framework.selectedSurface
                framework.selectedQuarkPath framework.selectedStringTension)
          claim :=
  framework.toLoopAreaConfinementContext
    |>.established_confinement_realizes_every_finite_regime_claim
      (framework.strong_coupling_route_realizes_shared_loop_area_confinement
        latticeSetup gaugeCalculation setup surfaceCalculation
          areaCalculation vacuumScope separated positiveTension bridge)

/--
Wilson's exact strong-coupling model, theory-use bridge, world-representation
bridge, and conditional claim transfers establish grounding independently of
the strong-coupling calculation and binding route.
-/
theorem strong_coupling_loop_area_model_inputs_establish_theory_model_grounding
    (framework : LatticeGaugeFramework T)
    (setup : framework.StrongCouplingSetup)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension) :
    framework.toLoopAreaConfinementContext
      |>.TheoryModelGroundingAt
        framework.toLoopAreaConfinementInterpretation
        .finiteSpacingStrongCouplingGaugeTheory
        .selectedBoundQuarkAntiquarkConfiguration
        framework.latticeDescription framework.strongRegime
        framework.selectedLoop framework.selectedSurface
        framework.selectedQuarkPath framework.selectedStringTension := by
  apply
    framework.toLoopAreaConfinementContext
      |>.theory_model_inputs_establish_grounding
        framework.toLoopAreaConfinementInterpretation
  · exact
      framework
        |>.strong_coupling_setup_realizes_shared_selected_loop_area_setup
          setup separated positiveTension
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

/--
Wilson's complete finite-spacing construction, strong-coupling surface
calculation, and binding interpretation establish a theory/model/world
grounded confinement result, without asserting continuum confinement.
-/
theorem strong_coupling_route_establishes_theory_model_grounded_confinement
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    framework.toLoopAreaConfinementContext
      |>.TheoryModelGroundedLoopAreaConfinementAt
        framework.toLoopAreaConfinementInterpretation
        .finiteSpacingStrongCouplingGaugeTheory
        .selectedBoundQuarkAntiquarkConfiguration
        framework.latticeDescription framework.strongRegime
        framework.selectedLoop framework.selectedSurface
        framework.selectedQuarkPath framework.selectedStringTension := by
  have established :=
    framework.strong_coupling_route_realizes_shared_loop_area_confinement
      latticeSetup gaugeCalculation setup surfaceCalculation areaCalculation
        vacuumScope separated positiveTension bridge
  exact
    framework.toLoopAreaConfinementContext
      |>.established_confinement_and_grounding_establish_theory_model_grounded_confinement
        framework.toLoopAreaConfinementInterpretation
        established
        (framework
          |>.strong_coupling_loop_area_model_inputs_establish_theory_model_grounding
            setup separated positiveTension)

theorem strong_coupling_route_transfers_every_shared_loop_area_claim
    (framework : LatticeGaugeFramework T)
    (latticeSetup : framework.LatticeConstructionSetup)
    (gaugeCalculation : framework.GaugeConstructionCalculation)
    (setup : framework.StrongCouplingSetup)
    (surfaceCalculation : framework.SurfaceExpansionCalculation)
    (areaCalculation : framework.AreaLawCalculation)
    (vacuumScope : framework.VacuumLoopScopeAssessment)
    (separated :
      framework.largeSeparatedQuarkLoop
        framework.selectedQuarkPath framework.selectedLoop)
    (positiveTension :
      framework.positiveStringTension framework.selectedStringTension)
    (bridge : framework.BindingInterpretationBridge) :
    ∀ claim,
      (framework.toLoopAreaConfinementContext
        |>.toTheoryModelContext framework.toLoopAreaConfinementInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.loopAreaConfinementTheoryAt
            WilsonConfinementTheory.finiteSpacingStrongCouplingGaugeTheory
            framework.strongCouplingLoopAreaModel)
          claim ()) ∧
        (framework.toLoopAreaConfinementContext
          |>.toTheoryModelContext
            framework.toLoopAreaConfinementInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.loopAreaConfinementWorldAt
              WilsonConfinementWorld.selectedBoundQuarkAntiquarkConfiguration
              framework.strongCouplingLoopAreaModel)
            claim ()) :=
  framework.toLoopAreaConfinementContext
    |>.grounded_confinement_transfers_all_finite_regime_claims_to_theory_and_world
      (framework
        |>.strong_coupling_route_establishes_theory_model_grounded_confinement
          latticeSetup gaugeCalculation setup surfaceCalculation
            areaCalculation vacuumScope separated positiveTension bridge)

def QuarkLoopExpansionCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.hoppingExpansionSumsQuarkLoops
    framework.latticeDescription framework.selectedQuarkPath

def StringStructureCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.QuarkLoopExpansionCalculation →
    framework.fullExpansionSumsSpanningSurfaces
        framework.latticeDescription framework.selectedLoop
          framework.strongCoupling →
      framework.combinedExpansionSumsLoopsAndSurfaces
          framework.latticeDescription framework.selectedQuarkPath
            framework.selectedSurface ∧
        framework.structurallyResemblesHadronicStringModel
            framework.latticeDescription ∧
          ¬framework.continuumStringEquivalenceEstablished
            framework.latticeDescription

theorem loop_surface_sum_has_string_structure_without_continuum_equivalence
    (framework : LatticeGaugeFramework T)
    (surfaceSum :
      framework.fullExpansionSumsSpanningSurfaces
        framework.latticeDescription framework.selectedLoop
          framework.strongCoupling)
    (quarkCalculation : framework.QuarkLoopExpansionCalculation)
    (stringCalculation : framework.StringStructureCalculation) :
    framework.combinedExpansionSumsLoopsAndSurfaces
        framework.latticeDescription framework.selectedQuarkPath
          framework.selectedSurface ∧
      framework.structurallyResemblesHadronicStringModel
          framework.latticeDescription ∧
        ¬framework.continuumStringEquivalenceEstablished
          framework.latticeDescription :=
  stringCalculation quarkCalculation surfaceSum

def WeakCouplingSetup
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.weaklyCoupled framework.weakCoupling framework.weakRegime

def WeakCouplingAssessment
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.WeakCouplingSetup →
    framework.gaussianWeakFieldApproximation
        framework.latticeDescription framework.weakCoupling
          framework.weakRegime ∧
      framework.weakCouplingQuestionsLeftOpen
          framework.latticeDescription framework.weakCoupling ∧
        framework.quarksUnboundInWeakRegime
          framework.latticeDescription framework.weakCoupling
            framework.weakRegime

def PhaseComparisonBridge
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.quarkAntiquarkPathsRemainBound
      framework.latticeDescription framework.selectedQuarkPath →
    framework.quarksUnboundInWeakRegime
        framework.latticeDescription framework.weakCoupling
          framework.weakRegime →
      framework.phaseTransitionExpectedBetween
        framework.strongRegime framework.weakRegime

def MeanFieldAssessment
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.meanFieldSuggestsFirstOrderTransition
      framework.strongRegime framework.weakRegime ∧
    ¬framework.meanFieldConclusionTrustworthy
        framework.strongRegime framework.weakRegime ∧
      ¬framework.transitionOrderEstablished
        framework.strongRegime framework.weakRegime

theorem strong_weak_comparison_yields_only_a_qualified_phase_claim
    (framework : LatticeGaugeFramework T)
    (weakSetup : framework.WeakCouplingSetup)
    (weakAssessment : framework.WeakCouplingAssessment)
    (bound :
      framework.quarkAntiquarkPathsRemainBound
        framework.latticeDescription framework.selectedQuarkPath)
    (bridge : framework.PhaseComparisonBridge)
    (meanField : framework.MeanFieldAssessment) :
    framework.gaussianWeakFieldApproximation
        framework.latticeDescription framework.weakCoupling
          framework.weakRegime ∧
      framework.weakCouplingQuestionsLeftOpen
          framework.latticeDescription framework.weakCoupling ∧
        framework.phaseTransitionExpectedBetween
            framework.strongRegime framework.weakRegime ∧
          framework.meanFieldSuggestsFirstOrderTransition
              framework.strongRegime framework.weakRegime ∧
            ¬framework.meanFieldConclusionTrustworthy
                framework.strongRegime framework.weakRegime ∧
              ¬framework.transitionOrderEstablished
                framework.strongRegime framework.weakRegime := by
  have weak := weakAssessment weakSetup
  have transition := bridge bound weak.2.2
  exact
    ⟨weak.1, weak.2.1, transition, meanField.1,
      meanField.2.1, meanField.2.2⟩

def RegulatedConfinementCalculation
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.toContinuumLimitContext.RegulatedCalculationAt
    framework.latticeSpacing framework.strongRegime
      framework.confinementObservable framework.confinedValue

def ConfinementSector
    (framework : LatticeGaugeFramework T) : T.Observable → Prop :=
  fun observable => observable = framework.confinementObservable

def PaperSuppliesContinuumTransfer
    (framework : LatticeGaugeFramework T) : Prop :=
  framework.toContinuumLimitContext.RegulatedToContinuumBridge
    framework.strongRegime framework.continuumRegime
      framework.ConfinementSector

def ContinuumScopeAssessment
    (framework : LatticeGaugeFramework T) : Prop :=
  ¬framework.PaperSuppliesContinuumTransfer ∧
    ¬framework.symmetryRealized
        framework.latticeDescription framework.euclideanSymmetry ∧
      ¬framework.symmetryRealized
          framework.latticeDescription framework.lorentzSymmetry ∧
        ¬framework.continuumScalingTrajectoryEstablished
            framework.continuumDescription framework.continuumRegime ∧
          ¬framework.paperEstablishesContinuumConfinement
            framework.continuumDescription

theorem regulated_confinement_does_not_become_a_continuum_result_in_the_paper
    (framework : LatticeGaugeFramework T)
    (regulated : framework.RegulatedConfinementCalculation)
    (scope : framework.ContinuumScopeAssessment) :
    framework.toContinuumLimitContext.RegulatedCalculationAt
        framework.latticeSpacing framework.strongRegime
          framework.confinementObservable framework.confinedValue ∧
      ¬framework.PaperSuppliesContinuumTransfer ∧
        ¬framework.symmetryRealized
            framework.latticeDescription framework.euclideanSymmetry ∧
          ¬framework.symmetryRealized
              framework.latticeDescription framework.lorentzSymmetry ∧
            ¬framework.continuumScalingTrajectoryEstablished
                framework.continuumDescription framework.continuumRegime ∧
              ¬framework.paperEstablishesContinuumConfinement
                framework.continuumDescription :=
  ⟨regulated, scope.1, scope.2.1, scope.2.2.1,
    scope.2.2.2.1, scope.2.2.2.2⟩

namespace Countermodels

def strongCouplingFormulaTestTypes : WilsonTypes where
  Description := Unit
  Regulator := Unit
  Regime := Unit
  GaugeConfiguration := Unit
  PhysicalConfiguration := Unit
  GaugeTransformation := Unit
  Quantity := Unit
  Value := Unit
  Site := Unit
  Link := Unit
  Plaquette := Unit
  Loop := Unit
  Surface := Unit
  QuarkPath := Unit
  TransferMatrix := Unit
  Hamiltonian := Unit
  Coupling := Unit
  HoppingParameter := Unit
  StringTension := Unit
  CorrelationLength := Unit
  MassScale := Unit
  Symmetry := Unit
  Observable := Unit
  PredictionValue := Unit

def wrongNamedStrongCouplingFormulaReadout :
    StrongCouplingFormulaReadout strongCouplingFormulaTestTypes where
  description := ()
  loop := ()
  surface := ()
  coupling := ()
  latticeSpacingValue := 1
  couplingValue := 2
  surfacePlaquetteCountValue := 1
  leadingInverseCouplingPowerValue := 1
  minimalAreaValue := 1
  loopPerimeterValue := 1
  loopNumeratorValue := 0
  partitionFunctionValue := 1
  normalizedLoopExpectationValue := 0
  leadingTermValue := 0
  numericalFactorValue := 1
  correctionExponentValue := 0
  areaDensityCorrectionValue := 0
  perimeterRemainderValue := 0
  leadingOrderAsymptoticallyEquivalentAt := fun _ _ => True
  remainderIsOrderOfPerimeterAt := fun _ _ => True
  authorExpects := fun _ => True

def NamedStrongCouplingAreaOutputAt
    (readout : StrongCouplingFormulaReadout strongCouplingFormulaTestTypes) :
    Prop :=
  0 < readout.minimalAreaValue ∧
    1 < readout.couplingValue ∧
      0 < readout.surfacePlaquetteCountValue

/-- A named strong-coupling area output does not itself retain Wilson's
printed inverse-coupling exponential or normalized-loop formula. -/
theorem named_strong_coupling_area_output_does_not_supply_printed_formulas :
    NamedStrongCouplingAreaOutputAt wrongNamedStrongCouplingFormulaReadout /\
      Not wrongNamedStrongCouplingFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedStrongCouplingAreaOutputAt,
      wrongNamedStrongCouplingFormulaReadout]
  · intro formulas
    have leading := formulas.1.2.2.2.1
    have positive :
        0 < Real.exp (-Real.log 4) :=
      Real.exp_pos _
    norm_num [wrongNamedStrongCouplingFormulaReadout,
      StrongCouplingFormulaReadout.InverseCouplingAreaValueAt] at leading
    rw [← leading] at positive
    norm_num at positive

/-!
The reduced readout keeps the quantities that distinguish Wilson's
finite-spacing, strong-coupling, vacuum-loop, phase, and continuum cautions.
A gauge-related pair, compact angular link, or plaquette action may be
present while its displayed scalar formula is absent; none is represented by
a stage label or truth table.
-/
structure ReducedWilsonGaugeReadout where
  latticeSpacingValue : Real
  gaugeCouplingValue : Real
  gaugeOrbitResidual : Real
  gaugeParameterInitialValue : Real
  gaugeParameterFinalValue : Real
  originalGaugePotentialValue : Real
  transformedGaugePotentialValue : Real
  angularLinkValue : Real
  firstPlaquetteLinkValue : Real
  secondPlaquetteLinkValue : Real
  thirdPlaquetteLinkValue : Real
  fourthPlaquetteLinkValue : Real
  plaquettePhaseValue : Real
  plaquetteActionValue : Real
  minimalAreaValue : Real
  surfacePlaquetteCountValue : Nat
  leadingInverseCouplingPowerValue : Nat
  loopNumeratorValue : Real
  partitionFunctionValue : Real
  normalizedLoopExpectationValue : Real
  loopPerimeterValue : Real
  loopSeparationValue : Real
  shieldedAreaValue : Real
  hoppingParameterValue : Real
  vacuumLoopWeightValue : Real
  finiteMassThresholdWeightValue : Real
  strongStringTensionValue : Real
  weakStringTensionValue : Real
  meanFieldJumpEstimateValue : Real
  meanFieldControlErrorValue : Real
  actualTransitionJumpValue : Real
  criticalInverseCorrelationLengthValue : Real
  continuumScalingResidualValue : Real
  euclideanSymmetryViolationValue : Real
  lorentzSymmetryViolationValue : Real
  continuumStringTensionValue : Real

namespace ReducedWilsonGaugeReadout

def HasSelectedGaugeRelatedPairAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.gaugeOrbitResidual = 0 ∧
    0 < readout.latticeSpacingValue ∧
      readout.transformedGaugePotentialValue ≠
        readout.originalGaugePotentialValue

def HasEquationThreeFourAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.transformedGaugePotentialValue =
    readout.originalGaugePotentialValue -
      (readout.gaugeParameterFinalValue -
        readout.gaugeParameterInitialValue) /
        readout.latticeSpacingValue

def HasCompactAngularLinkAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.latticeSpacingValue ∧
    0 < readout.gaugeCouplingValue ∧
      -Real.pi ≤ readout.angularLinkValue ∧
        readout.angularLinkValue ≤ Real.pi

def HasEquationThreeSixAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.angularLinkValue =
    readout.latticeSpacingValue * readout.gaugeCouplingValue *
      readout.originalGaugePotentialValue

def HasPlaquetteActionAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.gaugeCouplingValue ∧
    readout.plaquetteActionValue = Real.cos readout.plaquettePhaseValue

def HasEquationThreeEightAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.plaquettePhaseValue =
    readout.firstPlaquetteLinkValue + readout.secondPlaquetteLinkValue -
      readout.thirdPlaquetteLinkValue - readout.fourthPlaquetteLinkValue

def HasPositiveTiledAreaAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.latticeSpacingValue ∧
    0 < readout.surfacePlaquetteCountValue ∧
      readout.minimalAreaValue = readout.latticeSpacingValue ^ 2 *
        (readout.surfacePlaquetteCountValue : Real)

def HasLeadingPowerEqualityAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.leadingInverseCouplingPowerValue =
    readout.surfacePlaquetteCountValue

def HasIsolatedLoopAreaLawAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.minimalAreaValue ∧
    0 < readout.partitionFunctionValue ∧
      readout.normalizedLoopExpectationValue =
        readout.loopNumeratorValue / readout.partitionFunctionValue ∧
        0 < readout.normalizedLoopExpectationValue ∧
          readout.normalizedLoopExpectationValue < 1

def HasSeparatedShieldedLoopAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.loopPerimeterValue ∧
    0 < readout.loopSeparationValue ∧
      readout.shieldedAreaValue =
        readout.loopPerimeterValue * readout.loopSeparationValue ∧
        readout.shieldedAreaValue < readout.minimalAreaValue

def HasSmallHoppingVacuumLoopScopeAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 ≤ readout.hoppingParameterValue ∧
    readout.hoppingParameterValue < 1 ∧
      readout.vacuumLoopWeightValue = 0

def HasNoFreeQuarkInferenceAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.HasIsolatedLoopAreaLawAt ∧
    readout.HasSeparatedShieldedLoopAt ∧
      readout.HasSmallHoppingVacuumLoopScopeAt ∧
        readout.finiteMassThresholdWeightValue = 0

def HasExpectedStrongWeakTransitionAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.strongStringTensionValue ∧
    readout.weakStringTensionValue = 0

def HasMeanFieldFirstOrderSuggestionAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.meanFieldJumpEstimateValue

def HasControlledMeanFieldOrderAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  |readout.meanFieldControlErrorValue| < readout.meanFieldJumpEstimateValue

def HasEstablishedTransitionOrderAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.actualTransitionJumpValue ∨
    readout.criticalInverseCorrelationLengthValue = 0

def HasRegulatedConfinementResultAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  0 < readout.latticeSpacingValue ∧
    0 < readout.strongStringTensionValue ∧
      readout.HasIsolatedLoopAreaLawAt

def HasContinuumConfinementTransferAt
    (readout : ReducedWilsonGaugeReadout) : Prop :=
  readout.continuumScalingResidualValue = 0 ∧
    readout.euclideanSymmetryViolationValue = 0 ∧
      readout.lorentzSymmetryViolationValue = 0 ∧
        0 < readout.continuumStringTensionValue

end ReducedWilsonGaugeReadout

open ReducedWilsonGaugeReadout

def boundaryReducedWilsonGaugeReadout : ReducedWilsonGaugeReadout where
  latticeSpacingValue := 1
  gaugeCouplingValue := 2
  gaugeOrbitResidual := 0
  gaugeParameterInitialValue := 0
  gaugeParameterFinalValue := 0
  originalGaugePotentialValue := 1
  transformedGaugePotentialValue := 0
  angularLinkValue := 0
  firstPlaquetteLinkValue := 0
  secondPlaquetteLinkValue := 0
  thirdPlaquetteLinkValue := 0
  fourthPlaquetteLinkValue := 0
  plaquettePhaseValue := 1
  plaquetteActionValue := Real.cos 1
  minimalAreaValue := 4
  surfacePlaquetteCountValue := 4
  leadingInverseCouplingPowerValue := 3
  loopNumeratorValue := 1
  partitionFunctionValue := 2
  normalizedLoopExpectationValue := 1 / 2
  loopPerimeterValue := 1
  loopSeparationValue := 1
  shieldedAreaValue := 1
  hoppingParameterValue := 1
  vacuumLoopWeightValue := 1
  finiteMassThresholdWeightValue := 1
  strongStringTensionValue := 1
  weakStringTensionValue := 0
  meanFieldJumpEstimateValue := 1
  meanFieldControlErrorValue := 2
  actualTransitionJumpValue := 0
  criticalInverseCorrelationLengthValue := 1
  continuumScalingResidualValue := 1
  euclideanSymmetryViolationValue := 1
  lorentzSymmetryViolationValue := 1
  continuumStringTensionValue := 0

/-- A gauge-related pair does not itself retain Wilson's selected-link
equation (3.4). -/
theorem named_gauge_transformation_does_not_supply_equation_three_four :
    boundaryReducedWilsonGaugeReadout.HasSelectedGaugeRelatedPairAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasEquationThreeFourAt := by
  norm_num [HasSelectedGaugeRelatedPairAt, HasEquationThreeFourAt,
    boundaryReducedWilsonGaugeReadout]

/-- A compact angular link does not itself retain Wilson's rescaling equation
(3.6). -/
theorem named_angular_link_does_not_supply_equation_three_six :
    boundaryReducedWilsonGaugeReadout.HasCompactAngularLinkAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasEquationThreeSixAt := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  norm_num [HasCompactAngularLinkAt, HasEquationThreeSixAt,
    boundaryReducedWilsonGaugeReadout, piPositive.le]

/-- A plaquette action does not itself retain Wilson's oriented boundary
equation (3.8). -/
theorem named_plaquette_action_does_not_supply_equation_three_eight :
    boundaryReducedWilsonGaugeReadout.HasPlaquetteActionAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasEquationThreeEightAt := by
  norm_num [HasPlaquetteActionAt, HasEquationThreeEightAt,
    boundaryReducedWilsonGaugeReadout]

/-- Positive tiled area does not calculate the leading inverse-coupling
power. Wilson's link-integration calculation remains a genuine input. -/
theorem tiled_surface_area_does_not_supply_leading_power_equality :
    boundaryReducedWilsonGaugeReadout.HasPositiveTiledAreaAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasLeadingPowerEqualityAt := by
  norm_num [HasPositiveTiledAreaAt, HasLeadingPowerEqualityAt,
    boundaryReducedWilsonGaugeReadout]

theorem area_law_statement_does_not_by_itself_supply_confinement :
    boundaryReducedWilsonGaugeReadout.HasIsolatedLoopAreaLawAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasNoFreeQuarkInferenceAt := by
  norm_num [HasIsolatedLoopAreaLawAt, HasNoFreeQuarkInferenceAt,
    HasSeparatedShieldedLoopAt, HasSmallHoppingVacuumLoopScopeAt,
    boundaryReducedWilsonGaugeReadout]

/-- The nearby-vacuum-loop caveat on p. 2448 blocks the isolated-loop area
law and separated-loop setup from supplying confinement when the small-K,
negligible-vacuum-loop scope is absent. -/
theorem
    area_law_and_separated_loop_do_not_supply_confinement_without_vacuum_loop_scope :
    boundaryReducedWilsonGaugeReadout.HasIsolatedLoopAreaLawAt ∧
      boundaryReducedWilsonGaugeReadout.HasSeparatedShieldedLoopAt ∧
        0 < boundaryReducedWilsonGaugeReadout.vacuumLoopWeightValue ∧
          ¬boundaryReducedWilsonGaugeReadout.HasSmallHoppingVacuumLoopScopeAt ∧
            ¬boundaryReducedWilsonGaugeReadout.HasNoFreeQuarkInferenceAt := by
  norm_num [HasIsolatedLoopAreaLawAt, HasSeparatedShieldedLoopAt,
    HasSmallHoppingVacuumLoopScopeAt, HasNoFreeQuarkInferenceAt,
    boundaryReducedWilsonGaugeReadout]

theorem expected_phase_transition_does_not_establish_its_order :
    boundaryReducedWilsonGaugeReadout.HasExpectedStrongWeakTransitionAt ∧
      boundaryReducedWilsonGaugeReadout.HasMeanFieldFirstOrderSuggestionAt ∧
        ¬boundaryReducedWilsonGaugeReadout.HasControlledMeanFieldOrderAt ∧
          ¬boundaryReducedWilsonGaugeReadout.HasEstablishedTransitionOrderAt := by
  norm_num [HasExpectedStrongWeakTransitionAt,
    HasMeanFieldFirstOrderSuggestionAt, HasControlledMeanFieldOrderAt,
    HasEstablishedTransitionOrderAt, boundaryReducedWilsonGaugeReadout]

theorem regulated_result_does_not_logically_supply_continuum_transfer :
    boundaryReducedWilsonGaugeReadout.HasRegulatedConfinementResultAt ∧
      ¬boundaryReducedWilsonGaugeReadout.HasContinuumConfinementTransferAt := by
  norm_num [HasRegulatedConfinementResultAt, HasIsolatedLoopAreaLawAt,
    HasContinuumConfinementTransferAt, boundaryReducedWilsonGaugeReadout]

end Countermodels

end LatticeGaugeFramework

end

end PhysicsLogic.Papers.Wilson1974
