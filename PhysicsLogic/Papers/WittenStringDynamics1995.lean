import PhysicsLogic.Framework.KaluzaKleinTowerOrigin
import PhysicsLogic.Paradigm.OrderedLimits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Witten's String Theory Dynamics in Various Dimensions

This module parses the principal logical routes in E. Witten's 1995 paper
`String theory dynamics in various dimensions`, arXiv:hep-th/9503124v2.
The Type IIA Ramond-Ramond charge argument, protected tower, sparse-spectrum
diagnosis, Kaluza-Klein interpretation, and coupling-radius calculation are
kept distinct. The latter remains paper-local: matching a protected tower to
Kaluza-Klein modes is evidence for a compactified origin, but does not by
itself prove decompactification. Lower-dimensional Type II limits, the three
stages of the heterotic five-dimensional argument, and the proposal versus
ordered derivation of the seven-dimensional K3 limit are likewise separate.

All group classifications, BPS formulas, reductions, Weyl rescalings, moduli
matches, and spectrum calculations enter as explicit propositions.  The Lean
theorems check their consequences without supplying those calculations. The
completed Kaluza-Klein result retains the calculated mode, charge, mass,
matching, state-identity, and origin outputs; its shared adapter consumes that
terminal result without replaying the calculation or interpretation contracts.
A separate raw-input adapter retains the typed RR-BPS/sparse-spectrum/KK
derivation while excluding the later radius and decompactification route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenStringDynamics1995

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.OrderedLimits

inductive Description where
  | typeIIA
  | typeIIB
  | elevenDimensionalSupergravity
  | heterotic
  | so32Heterotic
  | e8xE8Heterotic
  | typeIIAOnK3
  | typeIIBOnK3
  | elevenDimensionalSupergravityOnK3
  | typeI
deriving DecidableEq, Repr

inductive PhysicalSystem where
  | tenDimensionalTypeIIA
  | toroidallyCompactifiedTypeII
  | fiveDimensionalHeterotic
  | sixDimensionalHeterotic
  | fourDimensionalHeterotic
  | sevenDimensionalHeterotic
  | tenDimensionalSO32Heterotic
deriving DecidableEq, Repr

inductive Compactification where
  | circle
  | torus
  | k3
  | circleTimesK3
deriving DecidableEq, Repr

inductive Regime where
  | weakCoupling
  | strongCoupling
  | elevenDimensionalCircle
  | lowerDimensionalTypeII
  | fiveDimensions
  | sixDimensions
  | fourDimensions
  | sevenDimensions
  | typeIWeakCoupling
deriving DecidableEq, Repr

/-- Author TeX lines 2299-2314 explicitly prescribe this order. -/
inductive HeteroticLimitOperation where
  | circleDecompactification
  | strongCoupling
deriving DecidableEq, Repr

inductive StateKind where
  | ramondRamondBPSParticle
  | partiallySaturatedStringState
  | kaluzaKleinMode
  | heteroticInstanton
  | heteroticMomentum
  | heteroticWinding
  | typeIIMomentum
  | typeIIWinding
  | typeIISoliton
  | enhancedGaugeBoson
deriving DecidableEq, Repr

structure State where
  kind : StateKind
  charge : Int
deriving DecidableEq, Repr

structure MassDatum where
  chargeQuantum : Int
deriving DecidableEq, Repr

structure CouplingDatum where
  label : Nat
deriving DecidableEq, Repr

structure RadiusDatum where
  label : Nat
deriving DecidableEq, Repr

inductive Duality where
  | typeIIBSL2R
  | typeIIBSL2Z
  | toroidalT
  | lowerDimensionalU
  | heteroticS
  | torusT
deriving DecidableEq, Repr

inductive Modulus where
  | complexStructure
  | kahler
  | coupling
deriving DecidableEq, Repr

inductive GaugeGroup where
  | ade
deriving DecidableEq, Repr

inductive BoundaryDirection where
  | weakString
  | elevenDimensional
  | partialDecompactification
  | typeIIBDecompactification
deriving DecidableEq, Repr

inductive Theory where
  | nonperturbativeTypeIIA
  | elevenDimensionalStrongCouplingDescription
deriving DecidableEq, Repr

inductive World where
  | selectedTypeIIASystem
deriving DecidableEq, Repr

/-- The paper-local route by which Witten obtains the compactification tower. -/
inductive WittenCompactificationTowerDerivation where
  | rrBpsSparseSpectrumAndKaluzaKleinIdentification
deriving DecidableEq, Repr

/--
The paper-local route by which Witten further interprets the identified RR/KK
tower as evidence for an eleven-dimensional strong-coupling origin.
-/
inductive WittenKaluzaKleinOriginExplanationDerivation where
  | rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation
deriving DecidableEq, Repr

/--
Real-valued content of Witten's ten-dimensional Type IIA RR/BPS mass argument
on author-TeX lines 320-528. The readout keeps the NS-NS and RR dilaton
prefactors, quantized central charge, BPS lower bound, saturated all-charge
tower, and the two nonperturbative correction scales distinct. The
supergravity normalization, black-hole quantization, and BPS protection remain
paper-local physical inputs below rather than being manufactured by these
scalar equations.
-/
structure RRBPSMassFormulaReadout where
  couplingValue : Real
  dilatonValue : Real
  nsnsKineticPrefactorValue : Real
  rrKineticPrefactorValue : Real
  chargeQuantumValue : Real
  bpsBoundCoefficientValue : Real
  towerMassCoefficientValue : Real
  centralChargeValueAt : Int -> Real
  bpsLowerBoundValueAt : Int -> Real
  saturatedTowerMassValueAt : Int -> Real
  loopCorrectionScaleValueAt : Real -> Real
  conventionalSolitonCorrectionScaleValueAt : Real -> Real

namespace RRBPSMassFormulaReadout

/-- Positivity assumptions required by the printed inverse-coupling formulas. -/
def FormulaDomainAt (readout : RRBPSMassFormulaReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.chargeQuantumValue /\
      0 < readout.bpsBoundCoefficientValue /\
        0 < readout.towerMassCoefficientValue

/--
Author TeX lines 320-331, formulas `bospar` and `ospar`: the
NS-NS terms carry `exp(-2 phi)`, whereas the naturally normalized
RR kinetic terms carry no dilaton prefactor. The string coupling is
`lambda = exp(phi)`.
-/
def DilatonAndKineticPrefactorFormulaAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  readout.couplingValue = Real.exp readout.dilatonValue /\
    readout.nsnsKineticPrefactorValue =
      Real.exp (-2 * readout.dilatonValue) /\
      readout.rrKineticPrefactorValue = 1

/--
Author TeX lines 423-459: the RR charge quantum is independent of the dilaton,
so the charge W of the n-th state is one fixed quantum times the integer n.
-/
def ChargeQuantizationFormulaAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  forall charge,
    readout.centralChargeValueAt charge =
      (charge : Real) * readout.chargeQuantumValue

/--
Author TeX lines 371-383, formula `guho`:
`M >= (c_1 / lambda) |W|`. This readout stores the right-hand side
as a selected lower-bound value; saturation is a separate formula below.
-/
def EquationGuhoBPSBoundAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  forall charge,
    readout.bpsLowerBoundValueAt charge =
      (readout.bpsBoundCoefficientValue / readout.couplingValue) *
        abs (readout.centralChargeValueAt charge)

/--
Author TeX lines 459-467, formula `momss`:
`M = c |n| / lambda` for every integer n. The coefficient relation
records that c absorbs the fixed RR charge quantum in the bound coefficient,
while the second equality retains BPS saturation rather than merely naming a
protected state.
-/
def EquationMomssSaturatedTowerMassAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  readout.towerMassCoefficientValue =
      readout.bpsBoundCoefficientValue * readout.chargeQuantumValue /\
    forall charge,
      readout.saturatedTowerMassValueAt charge =
          readout.towerMassCoefficientValue *
              abs (charge : Real) /
            readout.couplingValue /\
        readout.saturatedTowerMassValueAt charge =
          readout.bpsLowerBoundValueAt charge

/--
Author TeX lines 468-477: particles of mass order `1/lambda` suggest
`exp(-1/lambda)` effects, distinct from the usual soliton
`exp(-1/lambda^2)` scale.
-/
def NonperturbativeCorrectionScalesAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  forall coupling,
    0 < coupling ->
      readout.loopCorrectionScaleValueAt coupling =
          Real.exp (-(1 / coupling)) /\
        readout.conventionalSolitonCorrectionScaleValueAt coupling =
          Real.exp (-(1 / coupling ^ 2))

/--
Author TeX lines 484-528: for nonzero charge the selected tower mass diverges
at weak coupling and tends to zero at strong coupling. These limits record the
formula's physical reading without claiming that the paper proves BPS
protection in Lean.
-/
def WeakAndStrongCouplingMassLimitsAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  forall charge,
    charge != 0 ->
      Filter.Tendsto
          (fun coupling : Real =>
            readout.towerMassCoefficientValue *
                abs (charge : Real) /
              coupling)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop /\
        Filter.Tendsto
          (fun coupling : Real =>
            readout.towerMassCoefficientValue *
                abs (charge : Real) /
              coupling)
          Filter.atTop (nhds 0)

/-- The complete value-level RR/BPS mass spine used by the tower route. -/
def SourceFormulaAt (readout : RRBPSMassFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.DilatonAndKineticPrefactorFormulaAt /\
      readout.ChargeQuantizationFormulaAt /\
        readout.EquationGuhoBPSBoundAt /\
          readout.EquationMomssSaturatedTowerMassAt /\
            readout.NonperturbativeCorrectionScalesAt /\
              readout.WeakAndStrongCouplingMassLimitsAt

theorem source_formula_retains_equation_momss
    (readout : RRBPSMassFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.EquationMomssSaturatedTowerMassAt := by
  rcases formulas with ⟨_, _, _, _, momss, _, _⟩
  exact momss

/--
The fixed positive charge quantum converts Witten's BPS bound
`(c_1/lambda)|W|` into the all-charge
`c|n|/lambda` scale once `W = n q` and
`c = c_1 q` are retained.
-/
theorem charge_quantization_and_saturation_rewrite_guho_as_momss
    (readout : RRBPSMassFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (quantization : readout.ChargeQuantizationFormulaAt)
    (bound : readout.EquationGuhoBPSBoundAt)
    (momss : readout.EquationMomssSaturatedTowerMassAt)
    (charge : Int) :
    readout.bpsLowerBoundValueAt charge =
      readout.towerMassCoefficientValue *
          abs (charge : Real) /
        readout.couplingValue := by
  rw [bound charge, quantization charge, abs_mul,
    abs_of_pos domain.2.1, momss.1]
  ring

namespace Countermodels

/--
A named protected tower can coexist with wrong selected masses. The positive
domain and correct charge labels below still fail `M = c |n| / lambda`
already at n = 1.
-/
def wrongNamedRRBPSMassFormulaReadout : RRBPSMassFormulaReadout where
  couplingValue := 1
  dilatonValue := 0
  nsnsKineticPrefactorValue := 1
  rrKineticPrefactorValue := 1
  chargeQuantumValue := 1
  bpsBoundCoefficientValue := 1
  towerMassCoefficientValue := 1
  centralChargeValueAt := fun charge => (charge : Real)
  bpsLowerBoundValueAt := fun charge => abs (charge : Real)
  saturatedTowerMassValueAt := fun _ => 0
  loopCorrectionScaleValueAt := fun _ => 0
  conventionalSolitonCorrectionScaleValueAt := fun _ => 0

def NamedProtectedRRTowerOutputAt
    (readout : RRBPSMassFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.DilatonAndKineticPrefactorFormulaAt /\
      readout.ChargeQuantizationFormulaAt /\
        readout.EquationGuhoBPSBoundAt /\
          forall charge, 0 <= readout.saturatedTowerMassValueAt charge

theorem named_protected_rr_tower_output_does_not_supply_bps_mass_formulae :
    NamedProtectedRRTowerOutputAt wrongNamedRRBPSMassFormulaReadout /\
      Not wrongNamedRRBPSMassFormulaReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [FormulaDomainAt, wrongNamedRRBPSMassFormulaReadout]
    · norm_num [DilatonAndKineticPrefactorFormulaAt,
        wrongNamedRRBPSMassFormulaReadout]
    · intro charge
      norm_num [ChargeQuantizationFormulaAt,
        wrongNamedRRBPSMassFormulaReadout]
    · intro charge
      norm_num [EquationGuhoBPSBoundAt,
        wrongNamedRRBPSMassFormulaReadout]
    · intro charge
      norm_num [wrongNamedRRBPSMassFormulaReadout]
  intro formulas
  have momss := formulas.2.2.2.2.1
  have chargeOne := momss.2 (1 : Int)
  norm_num [wrongNamedRRBPSMassFormulaReadout] at chargeOne

end Countermodels

end RRBPSMassFormulaReadout

/-- Paper-local data and proposition-valued physical relations. -/
structure PaperFramework where
  selectedTypeIIASystem : PhysicalSystem
  circle : Compactification
  rrStateAt : Int -> State
  kaluzaKleinStateAt : Int -> State
  massAt : Int -> MassDatum
  selectedNonzeroRRCharge : Int
  selectedCoupling : CouplingDatum
  selectedRadius : RadiusDatum
  couplingValueAt : CouplingDatum -> Real
  dilatonValueAt : CouplingDatum -> Real
  circleExponentValueAt : RadiusDatum -> Real
  radiusValueAt : RadiusDatum -> Real
  massScaleValueAt : MassDatum -> Real
  rrBPSMassFormulaReadout : RRBPSMassFormulaReadout
  asymptoticallyScalesAsAt : Real -> Real -> Regime -> Prop
  partiallySaturatedState : State
  heteroticInstanton : State
  heteroticMomentumState : State
  heteroticWindingState : State
  typeIIMomentumState : State
  typeIIWindingState : State
  typeIISolitonState : State
  enhancedGaugeBoson : State

  descriptionValidAt : Description -> Regime -> Prop
  descriptionModelsSystem : Description -> PhysicalSystem -> Regime -> Prop
  compactifiesTo :
    Description -> Compactification -> Description -> Regime -> Prop

  supergravityHasContinuousDuality : Description -> Duality -> Prop
  exactDiscreteDualityConjectured : Description -> Duality -> Prop
  toroidalTDualityPresent : Description -> Nat -> Duality -> Prop
  dualitiesGenerateUDuality : Duality -> Duality -> Nat -> Prop
  dualityRelatesStrongAndWeakCoupling : Duality -> Description -> Prop

  ramondRamondOneFormPresent : Description -> Prop
  ramondRamondChargeIsCentralCharge : Description -> Prop
  centralChargeGivesBPSBound : Description -> Regime -> Prop
  dilatonIndependentRRKineticTerm : Description -> Prop
  chargeQuantizedFor : PhysicalSystem -> Int -> Prop
  nonperturbativeStateIn : State -> PhysicalSystem -> Regime -> Prop
  carriesCharge : State -> Int -> Prop
  protectedBPSMassAt : State -> MassDatum -> Regime -> Prop
  rrMassCalculatedAt : State -> MassDatum -> Regime -> Prop
  smallSupermultiplet : State -> Prop
  extremeBlackHoleQuantizationSupportsState : State -> Prop
  elementarySpectrumCarriesNoRRCharge : PhysicalSystem -> Prop
  largeTorusUDualitySupportsTenDimensionalBPSExistence :
    PhysicalSystem -> Prop
  chargeQuantumIndependentOfDilaton : PhysicalSystem -> Prop
  dilatonIndependentKineticTermEnforcesChargeConservation :
    PhysicalSystem -> Prop
  classicalExtremeBlackHoleAllowsCharge : Int -> Prop
  quantizationExpectedForEveryAllowedCharge : PhysicalSystem -> Prop
  weakCouplingRRStatesDecouple : PhysicalSystem -> Prop
  inverseCouplingMassSuggestsExpCorrections : PhysicalSystem -> Prop
  spinTwoStateInMultiplet : State -> Prop
  oneMinimumSpinMultipletPerCharge : PhysicalSystem -> Prop
  stringlikeExponentialProliferationPresent : PhysicalSystem -> Prop
  localTenDimensionalFieldTheoryDescribesTower : PhysicalSystem -> Prop
  knownTenDimensionalStringDescribesTower : PhysicalSystem -> Prop
  sparseTowerHasKaluzaKleinPattern : PhysicalSystem -> Prop

  kaluzaKleinModeAt :
    State -> Description -> Compactification -> Int -> Regime -> Prop
  kaluzaKleinMassCalculatedAt :
    State -> MassDatum -> Compactification -> Regime -> Prop
  sameChargeAndMassData : State -> State -> Int -> MassDatum -> Prop
  rrAndKaluzaKleinStateIdentified : State -> State -> Prop
  towerSupportsElevenDimensionalOrigin :
    Description -> Description -> Compactification -> PhysicalSystem -> Prop

  elevenDimensionalFieldsReduceToTypeIIA :
    Description -> Compactification -> Description -> Prop
  weylRescalingMatchesTypeIIAAction : Description -> Description -> Prop
  dilatonAndCircleRadiusRelated : CouplingDatum -> RadiusDatum -> Prop
  radiusScalesAsCouplingTwoThirds : CouplingDatum -> RadiusDatum -> Prop
  kaluzaKleinMassScalesAsInverseCoupling :
    State -> CouplingDatum -> Prop
  radiusDivergesAtStrongCoupling : RadiusDatum -> Regime -> Prop
  higherDimensionalTheoryWeakAtCompactificationScale :
    Description -> RadiusDatum -> Prop
  largeCircleRestoresElevenDimensionalLorentzInvariance :
    Description -> Prop

  uDualityActsOnCentralCharges : PhysicalSystem -> Nat -> Prop
  exactBPSMassFormulaAvailable : PhysicalSystem -> Nat -> Prop
  maximalDegenerationsClassified : PhysicalSystem -> Nat -> Prop
  weakStringDegenerationFound : PhysicalSystem -> Nat -> Prop
  elevenDimensionalDegenerationFound : PhysicalSystem -> Nat -> Prop
  partialDecompactificationsFound : PhysicalSystem -> Nat -> Prop
  halfBPSModesSelectEffectiveDescription : PhysicalSystem -> Nat -> Prop
  moduliSpaceHasCosetForm : PhysicalSystem -> Prop
  continuousSymmetryBrokenByChargeLattice : PhysicalSystem -> Prop
  integralUDualityConjectured : PhysicalSystem -> Prop
  centralChargeMapDeterminedByModuli : PhysicalSystem -> Prop
  smallestBPSMassScaleControlsDynamics : PhysicalSystem -> Prop
  genericModuliOnlySupergravityMassless : PhysicalSystem -> Prop
  invariantMetricMakesWeakStringStatesLight : PhysicalSystem -> Prop
  maximallySplitBoundaryReduction : PhysicalSystem -> Prop
  fundamentalDomainHasCompactUnipotentPart : PhysicalSystem -> Prop
  weylChamberRestrictsPositiveDirections : PhysicalSystem -> Prop
  rrBoundaryEquivalentToNSNSBoundary : PhysicalSystem -> Prop
  boundaryLimitsReduceToCouplingAndRadii : PhysicalSystem -> Prop
  sevenDimensionalChargeRepresentationIdentified : PhysicalSystem -> Prop
  sevenDimensionalMassWeightsCalculated : PhysicalSystem -> Prop
  sevenDimensionalExactlyTwoMaximalDegenerations : PhysicalSystem -> Prop
  sevenDimensionalWeakStringSpectrumMatched : PhysicalSystem -> Prop
  sevenDimensionalElevenDimensionalSpectrumMatched : PhysicalSystem -> Prop
  sevenDimensionalPartialLimitsMatched : PhysicalSystem -> Prop
  sevenDimensionalLorentzMixingSupported : PhysicalSystem -> Prop
  fullyBPSChargeVectorIsNull : PhysicalSystem -> Prop
  partiallySaturatedChargeVectorIsNonNull : State -> Prop
  partiallySaturatedStateRemainsLightAtStringBoundary : State -> Prop
  partiallySaturatedStateBecomesHeavyAtElevenDimensionalBoundary :
    State -> Prop
  membraneExcitationEvidenceFound : PhysicalSystem -> Prop
  rankEqualsElevenMinusDimension : PhysicalSystem -> Nat -> Prop
  distinguishedBoundaryDirectionsClassified : PhysicalSystem -> Nat -> Prop
  dynkinNodeDeletionGivesUnbrokenGroup : PhysicalSystem -> Nat -> Prop
  exactlyTwoGeneralMaximalDegenerations : PhysicalSystem -> Nat -> Prop
  remainingGeneralLimitsArePartialDecompactifications :
    PhysicalSystem -> Nat -> Prop
  fourDimensionalE7ChecksGeneralClassification : PhysicalSystem -> Prop

  stateIn : State -> PhysicalSystem -> Regime -> Prop
  heteroticCentralChargeFormulaAvailable : State -> Prop
  instantonQuantizationWouldGiveBPSMultiplet : State -> Prop
  requiredHeteroticBPSMultipletEstablished : State -> Prop
  heteroticStrongCouplingDescriptionKnown : PhysicalSystem -> Prop
  heteroticTwoFormDualizesToVector : PhysicalSystem -> Prop
  anomalyEquationMakesInstantonElectricCurrent : State -> Prop
  instantonPreservesHalfSupersymmetry : State -> Prop
  instantonMassScalesAsInverseCouplingSquared : State -> Prop
  largeCircleArgumentSupportsInstantonBPSMultiplet : State -> Prop
  collectiveCoordinateQuantizationControlled : State -> Prop

  masslessContentsMatch :
    Description -> Description -> PhysicalSystem -> Prop
  lowEnergyActionsRelatedByWeylMap : Description -> Description -> Prop
  dualDilatonsHaveOppositeSign : Description -> Description -> Prop
  stringStringDualityConjectured :
    Description -> Description -> Compactification -> Prop
  stringStringDualityMapsWeakToStrong : Description -> Description -> Prop
  supersymmetryContentsMatch : Description -> Description -> PhysicalSystem -> Prop
  sixDimensionalModuliSpacesMatch : Description -> Description -> Prop
  tensorDualizationRequiredByActionMap : Description -> Description -> Prop
  exactEquivalenceRequiredBeyondLowEnergy : Description -> Description -> Prop

  dualPairCompactifiesOnCircle :
    Description -> Description -> Compactification -> Prop
  tDualityMapsIIAToIIB : Description -> Description -> Compactification -> Prop
  dualCouplingRemainsControlled : Description -> Regime -> Prop
  dualRadiusBecomesLarge : Description -> Compactification -> Prop
  fiveDimensionalModuliSpacesMatch : Description -> Description -> Prop
  fiveDimensionalBPSSpectraMatch : Description -> Description -> Prop
  suppliesEffectiveStrongCouplingDescription :
    Description -> PhysicalSystem -> Prop
  dualRadiusAndCouplingScalingCalculated : Description -> Description -> Prop
  compactificationScaleCouplingControlled : Description -> Regime -> Prop
  fiveDimensionalThreeGaugeFieldsDistinguished : Description -> Prop
  heteroticMomentumWindingInstantonMassesCalculated : Description -> Prop
  typeIIMomentumWindingSolitonMassesCalculated : Description -> Prop
  heteroticInstantonMapsToTypeIIWinding : State -> State -> Prop
  heteroticWindingMapsToTypeIISoliton : State -> State -> Prop
  circleMomentumMapsToCircleMomentum : State -> State -> Prop

  torusTDualityEstablished : Description -> Duality -> Prop
  stringStringDualityExchangesModuli : Modulus -> Modulus -> Prop
  knownTDualityTransfersToSDuality : Description -> Prop
  sDualityConditionallyEstablished : Description -> Prop
  directFourDimensionalTypeIIDescriptionRemainsStrong : Description -> Prop
  directFourDimensionalLimitControlled : Description -> Prop
  stringStringDualityPreservesModulus :
    Description -> Description -> Modulus -> Prop
  orbifoldPreservesTDuality : Description -> Prop
  orbifoldSDualityConditionallyEstablished : Description -> Prop

  heteroticEnhancedGaugeGroupAt : GaugeGroup -> Prop
  correspondingK3HasADESingularity : GaugeGroup -> Prop
  chargeAndRootLatticesMatch : GaugeGroup -> Prop
  masslessChargedStateMechanismEstablished : GaugeGroup -> Prop
  dualityMatchesEnhancedGaugeLocus : GaugeGroup -> Prop
  collapsedTwoSpheresRealizeDynkinIntersection : GaugeGroup -> Prop
  negativeTwoIntegralCyclesCharacterizeSingularity : GaugeGroup -> Prop
  heteroticRootLatticeMatchesCollapsedCycleLattice : GaugeGroup -> Prop
  weakCouplingAndOrbifoldLimitsCommute : Description -> Prop

  heteroticAndK3ModuliSpacesMatch : PhysicalSystem -> Description -> Prop
  elevenDimensionalReductionMatchesSevenDimensionalAction :
    Description -> PhysicalSystem -> Prop
  k3RadiusScalesWithHeteroticCoupling :
    RadiusDatum -> CouplingDatum -> Prop
  k3VolumeScalesAsCouplingFourThirds :
    RadiusDatum -> CouplingDatum -> Prop
  strongCouplingDecompactifiesK3 : CouplingDatum -> Compactification -> Prop
  sixDimensionalDualityDerivesSevenDimensionalLimit :
    PhysicalSystem -> Description -> Prop
  supportsElevenDimensionalK3Description :
    PhysicalSystem -> Description -> Prop
  heteroticCircleDecompactificationTakenFirst : PhysicalSystem -> Prop
  heteroticStrongCouplingTakenSecond : PhysicalSystem -> Prop
  typeIIK3VolumeScalesAsCircleRadiusSquared : Description -> Prop
  tenDimensionalTypeIIACouplingDivergesInCircleLimit : Description -> Prop
  flatSpaceStrongCouplingFormulaApplicableToScaledK3 : Description -> Prop
  elevenDimensionalK3VolumeIndependentOfCircleRadius : Description -> Prop
  emergentCircleRestoresSevenDimensionalLorentzInvariance : Description -> Prop

  heteroticAndTypeIActionsMap : Description -> Description -> Prop
  heteroticAndTypeICouplingsInvert : Description -> Description -> Prop
  heteroticTypeIDualityConjectured : Description -> Description -> Prop
  compactifiedTypeIDualitySolvesDimension : Nat -> Prop
  compactifiedTypeIDualityMapsStrongToStrong : Nat -> Prop
  e8xE8TenDimensionalDualIdentified : Description -> Prop
  typeISpinorStatesAccountedFor : Description -> Prop
  typeITDualityProducesUnusualOrbifold : Description -> Prop
  typeIDualCouplingScalingCalculated : Nat -> Prop
  compactifiedTypeIDualityWeakAtAllScales : Nat -> Prop
  compactifiedTypeIDualityControlledAtCompactificationScale : Nat -> Prop

  fundamentalElevenDimensionalTheoryDefined : Description -> Prop
  allStrongCouplingLimitsControlled : Description -> Prop
  fullQuantumEquivalencesProved : Description -> Description -> Prop
  nonBPSStrongCouplingSpectrumDetermined : PhysicalSystem -> Prop
  threeDimensionalTypeIIDynamicsAnalyzed : PhysicalSystem -> Prop
  rrChargedBPSExistenceProvedWithoutDuality : PhysicalSystem -> Prop

  theoryUsesSelectedTower : Theory -> Prop
  selectedTowerRepresentsWorld : World -> Prop

namespace PaperFramework

variable (framework : PaperFramework)

/--
The RR/BPS formula readout is attached to the selected Type IIA coupling,
dilaton, and all-charge mass data used by Witten's tower route. Thus the
printed formulas do not float beside the physical tower as an unattached
numerical display.
-/
def SelectedRRBPSMassFormulaPackageAt : Prop :=
  framework.rrBPSMassFormulaReadout.SourceFormulaAt /\
    framework.rrBPSMassFormulaReadout.couplingValue =
        framework.couplingValueAt framework.selectedCoupling /\
      framework.rrBPSMassFormulaReadout.dilatonValue =
        framework.dilatonValueAt framework.selectedCoupling /\
        forall charge,
          framework.rrBPSMassFormulaReadout.saturatedTowerMassValueAt charge =
            framework.massScaleValueAt (framework.massAt charge)

/-! ## Type IIB and conditional U-duality -/

def TypeIIBDualitySetup : Prop :=
  framework.descriptionValidAt .typeIIB .weakCoupling ∧
    framework.supergravityHasContinuousDuality .typeIIB .typeIIBSL2R

def TypeIIBDualityConjecture : Prop :=
  framework.exactDiscreteDualityConjectured .typeIIB .typeIIBSL2Z

def TypeIIBDualityCalculation : Prop :=
  framework.TypeIIBDualitySetup -> framework.TypeIIBDualityConjecture ->
    (∀ dimension, 4 ≤ dimension -> dimension < 10 ->
      framework.toroidalTDualityPresent
          .typeIIB dimension .toroidalT ∧
        framework.dualitiesGenerateUDuality
          .typeIIBSL2Z .toroidalT dimension) ∧
      framework.dualityRelatesStrongAndWeakCoupling
        .typeIIBSL2Z .typeIIB

def ConditionalTypeIIBAndUDuality : Prop :=
  framework.TypeIIBDualitySetup ∧
    framework.TypeIIBDualityConjecture ∧
      (∀ dimension, 4 ≤ dimension -> dimension < 10 ->
        framework.toroidalTDualityPresent
            .typeIIB dimension .toroidalT ∧
          framework.dualitiesGenerateUDuality
            .typeIIBSL2Z .toroidalT dimension) ∧
        framework.dualityRelatesStrongAndWeakCoupling
          .typeIIBSL2Z .typeIIB

theorem conjectured_type_iib_sl2z_and_t_duality_generate_conditional_u_duality
    (setup : framework.TypeIIBDualitySetup)
    (conjecture : framework.TypeIIBDualityConjecture)
    (calculation : framework.TypeIIBDualityCalculation) :
    framework.ConditionalTypeIIBAndUDuality := by
  have result := calculation setup conjecture
  exact ⟨setup, conjecture, result.1, result.2⟩

/-! ## Ten-dimensional Type IIA Ramond-Ramond tower -/

def RRTowerSetup : Prop :=
  framework.descriptionValidAt .typeIIA .weakCoupling ∧
    framework.descriptionModelsSystem .typeIIA
      framework.selectedTypeIIASystem .weakCoupling ∧
    framework.ramondRamondOneFormPresent .typeIIA ∧
    framework.ramondRamondChargeIsCentralCharge .typeIIA ∧
    framework.centralChargeGivesBPSBound .typeIIA .weakCoupling ∧
    framework.dilatonIndependentRRKineticTerm .typeIIA ∧
    framework.elementarySpectrumCarriesNoRRCharge
      framework.selectedTypeIIASystem

def RRSeedExistenceAssumption : Prop :=
  framework.selectedNonzeroRRCharge ≠ 0 ∧
    framework.nonperturbativeStateIn
      (framework.rrStateAt framework.selectedNonzeroRRCharge)
        framework.selectedTypeIIASystem .weakCoupling ∧
      framework.extremeBlackHoleQuantizationSupportsState
        (framework.rrStateAt framework.selectedNonzeroRRCharge) ∧
        framework.largeTorusUDualitySupportsTenDimensionalBPSExistence
          framework.selectedTypeIIASystem

def RRChargeQuantizationResult : Prop :=
  framework.chargeQuantumIndependentOfDilaton
      framework.selectedTypeIIASystem ∧
    framework.dilatonIndependentKineticTermEnforcesChargeConservation
        framework.selectedTypeIIASystem ∧
      (∀ charge, framework.classicalExtremeBlackHoleAllowsCharge charge) ∧
        framework.quantizationExpectedForEveryAllowedCharge
          framework.selectedTypeIIASystem

def RRChargeQuantizationCalculation : Prop :=
  framework.RRTowerSetup -> framework.RRSeedExistenceAssumption ->
    framework.RRChargeQuantizationResult

def RRTowerExistenceAssumption : Prop :=
  ∀ charge,
    framework.chargeQuantizedFor framework.selectedTypeIIASystem charge ∧
      framework.nonperturbativeStateIn
        (framework.rrStateAt charge) framework.selectedTypeIIASystem
          .weakCoupling ∧
        framework.carriesCharge (framework.rrStateAt charge) charge ∧
          framework.extremeBlackHoleQuantizationSupportsState
            (framework.rrStateAt charge)

def RRAllChargeTowerExpectation : Prop :=
  framework.RRSeedExistenceAssumption ->
    framework.RRChargeQuantizationResult ->
      framework.RRTowerExistenceAssumption

def EstablishedRRChargeProvenance : Prop :=
  framework.RRTowerSetup ∧
    framework.RRSeedExistenceAssumption ∧
      framework.RRChargeQuantizationResult ∧
        framework.RRTowerExistenceAssumption

theorem dilaton_independence_and_black_hole_expectation_establish_rr_charge_provenance
    (setup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (calculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation) :
    framework.EstablishedRRChargeProvenance := by
  have quantization := calculation setup seed
  exact ⟨setup, seed, quantization, completion seed quantization⟩

def RRTowerResult : Prop :=
  (∀ charge,
    framework.chargeQuantizedFor framework.selectedTypeIIASystem charge ∧
      framework.nonperturbativeStateIn
          (framework.rrStateAt charge) framework.selectedTypeIIASystem
            .strongCoupling ∧
        framework.carriesCharge (framework.rrStateAt charge) charge ∧
          framework.smallSupermultiplet (framework.rrStateAt charge) ∧
            framework.protectedBPSMassAt
              (framework.rrStateAt charge) (framework.massAt charge)
                .strongCoupling ∧
              framework.rrMassCalculatedAt
                (framework.rrStateAt charge) (framework.massAt charge)
                  .strongCoupling) ∧
    framework.SelectedRRBPSMassFormulaPackageAt

def RRTowerCalculation : Prop :=
  framework.EstablishedRRChargeProvenance -> framework.RRTowerResult

def EstablishedRRTower : Prop :=
  framework.EstablishedRRChargeProvenance ∧ framework.RRTowerResult

theorem assumed_rr_bps_states_and_protected_mass_formula_supply_the_tower
    (provenance : framework.EstablishedRRChargeProvenance)
    (calculation : framework.RRTowerCalculation) :
    framework.EstablishedRRTower := by
  exact ⟨provenance, calculation provenance⟩

theorem rr_tower_retains_charge_conservation_and_all_charge_expectation
    (tower : framework.EstablishedRRTower) :
    framework.chargeQuantumIndependentOfDilaton
        framework.selectedTypeIIASystem ∧
      framework.dilatonIndependentKineticTermEnforcesChargeConservation
          framework.selectedTypeIIASystem ∧
        framework.RRTowerExistenceAssumption := by
  have quantization := tower.1.2.2.1
  have existence := tower.1.2.2.2
  exact ⟨quantization.1, quantization.2.1, existence⟩

theorem rr_tower_retains_selected_bps_mass_formulae
    (tower : framework.EstablishedRRTower) :
    framework.SelectedRRBPSMassFormulaPackageAt :=
  tower.2.2

theorem rr_tower_retains_bps_mass_source_formula
    (tower : framework.EstablishedRRTower) :
    framework.rrBPSMassFormulaReadout.SourceFormulaAt :=
  (framework.rr_tower_retains_selected_bps_mass_formulae tower).1

/-! ## Strong-coupling spectrum assessment -/

def StrongCouplingSpectrumSetup : Prop :=
  framework.EstablishedRRTower

def StrongCouplingSpectrumCalculationResult : Prop :=
  framework.weakCouplingRRStatesDecouple framework.selectedTypeIIASystem ∧
    framework.inverseCouplingMassSuggestsExpCorrections
        framework.selectedTypeIIASystem ∧
      (∀ charge,
        framework.spinTwoStateInMultiplet (framework.rrStateAt charge)) ∧
        framework.oneMinimumSpinMultipletPerCharge
            framework.selectedTypeIIASystem ∧
          ¬framework.stringlikeExponentialProliferationPresent
            framework.selectedTypeIIASystem

def StrongCouplingSpectrumCalculation : Prop :=
  framework.StrongCouplingSpectrumSetup ->
    framework.StrongCouplingSpectrumCalculationResult

def StrongCouplingSpectrumInterpretation : Prop :=
  framework.StrongCouplingSpectrumCalculationResult ->
    ¬framework.localTenDimensionalFieldTheoryDescribesTower
        framework.selectedTypeIIASystem ∧
      ¬framework.knownTenDimensionalStringDescribesTower
          framework.selectedTypeIIASystem ∧
        framework.sparseTowerHasKaluzaKleinPattern
          framework.selectedTypeIIASystem

def EstablishedStrongCouplingSpectrumAssessment : Prop :=
  framework.StrongCouplingSpectrumSetup ∧
    framework.StrongCouplingSpectrumCalculationResult ∧
      ¬framework.localTenDimensionalFieldTheoryDescribesTower
          framework.selectedTypeIIASystem ∧
        ¬framework.knownTenDimensionalStringDescribesTower
            framework.selectedTypeIIASystem ∧
          framework.sparseTowerHasKaluzaKleinPattern
            framework.selectedTypeIIASystem

theorem protected_tower_yields_sparse_spin_two_strong_coupling_spectrum
    (setup : framework.StrongCouplingSpectrumSetup)
    (calculation : framework.StrongCouplingSpectrumCalculation)
    (interpretation : framework.StrongCouplingSpectrumInterpretation) :
    framework.EstablishedStrongCouplingSpectrumAssessment := by
  have spectrum := calculation setup
  have assessment := interpretation spectrum
  exact ⟨setup, spectrum, assessment.1, assessment.2.1, assessment.2.2⟩

/-! ## Kaluza-Klein identification, kept distinct from decompactification -/

def KaluzaKleinIdentificationLocalSetup : Prop :=
  framework.descriptionValidAt .typeIIA .strongCoupling ∧
    framework.descriptionValidAt
      .elevenDimensionalSupergravity .elevenDimensionalCircle ∧
      framework.descriptionModelsSystem .typeIIA
        framework.selectedTypeIIASystem .strongCoupling ∧
        framework.descriptionModelsSystem .elevenDimensionalSupergravity
          framework.selectedTypeIIASystem .elevenDimensionalCircle ∧
          framework.compactifiesTo .elevenDimensionalSupergravity
            framework.circle .typeIIA .elevenDimensionalCircle

def KaluzaKleinIdentificationSetup : Prop :=
  framework.EstablishedRRTower ∧
    framework.EstablishedStrongCouplingSpectrumAssessment ∧
      framework.KaluzaKleinIdentificationLocalSetup

def KaluzaKleinTowerMatchingCalculation : Prop :=
  framework.KaluzaKleinIdentificationSetup ->
    ∀ charge,
      framework.kaluzaKleinModeAt
          (framework.kaluzaKleinStateAt charge)
            .elevenDimensionalSupergravity framework.circle charge
              .elevenDimensionalCircle ∧
        framework.carriesCharge
          (framework.kaluzaKleinStateAt charge) charge ∧
          framework.kaluzaKleinMassCalculatedAt
            (framework.kaluzaKleinStateAt charge) (framework.massAt charge)
              framework.circle .elevenDimensionalCircle ∧
            framework.sameChargeAndMassData
              (framework.rrStateAt charge)
                (framework.kaluzaKleinStateAt charge) charge
                  (framework.massAt charge)

def KaluzaKleinStateIdentificationBridge : Prop :=
  (∀ charge,
    framework.sameChargeAndMassData
      (framework.rrStateAt charge) (framework.kaluzaKleinStateAt charge)
        charge (framework.massAt charge)) ->
    ∀ charge,
      framework.rrAndKaluzaKleinStateIdentified
        (framework.rrStateAt charge)
          (framework.kaluzaKleinStateAt charge)

def ElevenDimensionalOriginInterpretationBridge : Prop :=
  (∀ charge,
    framework.rrAndKaluzaKleinStateIdentified
      (framework.rrStateAt charge)
        (framework.kaluzaKleinStateAt charge)) ->
    framework.towerSupportsElevenDimensionalOrigin
      .typeIIA .elevenDimensionalSupergravity framework.circle
        framework.selectedTypeIIASystem

def KaluzaKleinOriginInterpretation : Prop :=
  framework.KaluzaKleinStateIdentificationBridge ∧
    framework.ElevenDimensionalOriginInterpretationBridge

def KaluzaKleinOriginResult : Prop :=
  (∀ charge,
    framework.kaluzaKleinModeAt
        (framework.kaluzaKleinStateAt charge)
          .elevenDimensionalSupergravity framework.circle charge
            .elevenDimensionalCircle ∧
      framework.carriesCharge
          (framework.kaluzaKleinStateAt charge) charge ∧
        framework.kaluzaKleinMassCalculatedAt
          (framework.kaluzaKleinStateAt charge) (framework.massAt charge)
            framework.circle .elevenDimensionalCircle ∧
          framework.sameChargeAndMassData
            (framework.rrStateAt charge)
              (framework.kaluzaKleinStateAt charge) charge
                (framework.massAt charge) ∧
            framework.rrAndKaluzaKleinStateIdentified
              (framework.rrStateAt charge)
                (framework.kaluzaKleinStateAt charge)) ∧
    framework.towerSupportsElevenDimensionalOrigin
      .typeIIA .elevenDimensionalSupergravity framework.circle
        framework.selectedTypeIIASystem

def SupportedElevenDimensionalTowerOrigin : Prop :=
  framework.KaluzaKleinIdentificationSetup ∧
    framework.KaluzaKleinOriginResult

theorem sparse_rr_tower_supports_eleven_dimensional_origin_only_through_identification
    (setup : framework.KaluzaKleinIdentificationSetup)
    (calculation : framework.KaluzaKleinTowerMatchingCalculation)
    (interpretation : framework.KaluzaKleinOriginInterpretation) :
    framework.SupportedElevenDimensionalTowerOrigin := by
  have result := calculation setup
  have matched :
      ∀ charge,
        framework.sameChargeAndMassData
          (framework.rrStateAt charge)
            (framework.kaluzaKleinStateAt charge) charge
              (framework.massAt charge) :=
    fun charge => (result charge).2.2.2
  have identified :
      ∀ charge,
        framework.rrAndKaluzaKleinStateIdentified
          (framework.rrStateAt charge)
            (framework.kaluzaKleinStateAt charge) :=
    interpretation.1 matched
  exact
    ⟨setup,
      fun charge =>
        ⟨(result charge).1, (result charge).2.1,
          (result charge).2.2.1, (result charge).2.2.2,
            identified charge⟩,
      interpretation.2 identified⟩

theorem kaluza_klein_identification_retains_sparse_spectrum_obstruction
    (origin : framework.SupportedElevenDimensionalTowerOrigin) :
    ¬framework.localTenDimensionalFieldTheoryDescribesTower
        framework.selectedTypeIIASystem ∧
      ¬framework.knownTenDimensionalStringDescribesTower
          framework.selectedTypeIIASystem ∧
        framework.sparseTowerHasKaluzaKleinPattern
          framework.selectedTypeIIASystem :=
  ⟨origin.1.2.1.2.2.1, origin.1.2.1.2.2.2.1,
    origin.1.2.1.2.2.2.2⟩

/-! ## Paper-local coupling-radius and decompactification calculation -/

def RadiusCalculationLocalSetup : Prop :=
  framework.elevenDimensionalFieldsReduceToTypeIIA
    .elevenDimensionalSupergravity framework.circle .typeIIA

def RadiusCalculationSetup : Prop :=
  framework.SupportedElevenDimensionalTowerOrigin ∧
    framework.RadiusCalculationLocalSetup

/--
Author TeX pp. 12-13, displayed formulas `normo`, `ormo`, and `kormo`:
the Weyl-rescaled dilaton/circle exponent relation, the positive
`r(lambda) = exp(2 phi / 3) = lambda^(2/3)` radius, and the selected
Kaluza-Klein mass scale `exp(-gamma / 2) / r(lambda) ~ lambda^(-1)`.
The asymptotic comparison remains explicit imported mathematics.
-/
def RadiusAndMassFormulaeAt : Prop :=
  let coupling := framework.couplingValueAt framework.selectedCoupling
  let dilaton := framework.dilatonValueAt framework.selectedCoupling
  let gamma := framework.circleExponentValueAt framework.selectedRadius
  let radius := framework.radiusValueAt framework.selectedRadius
  0 < coupling ∧
    0 < radius ∧
      coupling = Real.exp dilaton ∧
        Real.exp (-2 * dilaton) = Real.exp (-3 * gamma) ∧
          radius = Real.exp gamma ∧
            radius = Real.exp (2 * dilaton / 3) ∧
              radius = Real.rpow coupling (2 / 3 : Real) ∧
                ∀ charge,
                  framework.massScaleValueAt (framework.massAt charge) =
                      Real.exp (-gamma / 2) / radius ∧
                    framework.asymptoticallyScalesAsAt
                      (framework.massScaleValueAt (framework.massAt charge))
                      (1 / coupling) .strongCoupling

def RadiusAndMassCalculation : Prop :=
  framework.RadiusCalculationSetup ->
    framework.weylRescalingMatchesTypeIIAAction
        .elevenDimensionalSupergravity .typeIIA ∧
      framework.dilatonAndCircleRadiusRelated
          framework.selectedCoupling framework.selectedRadius ∧
        framework.radiusScalesAsCouplingTwoThirds
            framework.selectedCoupling framework.selectedRadius ∧
          (∀ charge,
            framework.kaluzaKleinMassScalesAsInverseCoupling
              (framework.kaluzaKleinStateAt charge)
                framework.selectedCoupling) ∧
            framework.RadiusAndMassFormulaeAt

def StrongCouplingDecompactificationInterpretation : Prop :=
  framework.radiusScalesAsCouplingTwoThirds
      framework.selectedCoupling framework.selectedRadius ->
    framework.radiusDivergesAtStrongCoupling
        framework.selectedRadius .strongCoupling ∧
      framework.higherDimensionalTheoryWeakAtCompactificationScale
          .elevenDimensionalSupergravity framework.selectedRadius ∧
        framework.largeCircleRestoresElevenDimensionalLorentzInvariance
          .elevenDimensionalSupergravity

def ConditionalTypeIIAStrongCouplingLimit : Prop :=
  framework.RadiusCalculationSetup ∧
    framework.weylRescalingMatchesTypeIIAAction
        .elevenDimensionalSupergravity .typeIIA ∧
      framework.dilatonAndCircleRadiusRelated
          framework.selectedCoupling framework.selectedRadius ∧
        framework.radiusScalesAsCouplingTwoThirds
            framework.selectedCoupling framework.selectedRadius ∧
          (∀ charge,
            framework.kaluzaKleinMassScalesAsInverseCoupling
              (framework.kaluzaKleinStateAt charge)
                framework.selectedCoupling) ∧
            framework.RadiusAndMassFormulaeAt ∧
              framework.radiusDivergesAtStrongCoupling
                  framework.selectedRadius .strongCoupling ∧
                framework.higherDimensionalTheoryWeakAtCompactificationScale
                    .elevenDimensionalSupergravity framework.selectedRadius ∧
                  framework.largeCircleRestoresElevenDimensionalLorentzInvariance
                    .elevenDimensionalSupergravity

theorem weyl_reduction_and_radius_scaling_conditionally_establish_decompactification
    (setup : framework.RadiusCalculationSetup)
    (calculation : framework.RadiusAndMassCalculation)
    (interpretation : framework.StrongCouplingDecompactificationInterpretation) :
    framework.ConditionalTypeIIAStrongCouplingLimit := by
  rcases calculation setup with
    ⟨weyl, dilatonRadius, radiusScaling, massScaling, formulae⟩
  have limit := interpretation radiusScaling
  exact
    ⟨setup, weyl, dilatonRadius, radiusScaling, massScaling, formulae,
      limit.1, limit.2.1, limit.2.2⟩

theorem type_iia_limit_retains_radius_and_mass_formulae
    (limit : framework.ConditionalTypeIIAStrongCouplingLimit) :
    framework.RadiusAndMassFormulaeAt := by
  rcases limit with
    ⟨_setup, _weyl, _dilatonRadius, _radiusScaling, _massScaling,
      formulae, _radiusLimit, _weakScale, _lorentz⟩
  exact formulae

/-! ## Type II dynamics below ten dimensions -/

def LowerDimensionalUDualityLocalSetup : Prop :=
  framework.descriptionModelsSystem .typeIIA
      .toroidallyCompactifiedTypeII .lowerDimensionalTypeII ∧
    framework.moduliSpaceHasCosetForm .toroidallyCompactifiedTypeII ∧
      framework.continuousSymmetryBrokenByChargeLattice
          .toroidallyCompactifiedTypeII ∧
        framework.integralUDualityConjectured
          .toroidallyCompactifiedTypeII

def LowerDimensionalUDualitySetup : Prop :=
  framework.ConditionalTypeIIBAndUDuality ∧
    framework.ConditionalTypeIIAStrongCouplingLimit ∧
      framework.LowerDimensionalUDualityLocalSetup

def LowerDimensionalDynamicsAssumption : Prop :=
  framework.smallestBPSMassScaleControlsDynamics
    .toroidallyCompactifiedTypeII

def LowerDimensionalUDualityCalculationResult : Prop :=
  framework.centralChargeMapDeterminedByModuli
      .toroidallyCompactifiedTypeII ∧
    (∀ dimension, 4 ≤ dimension -> dimension < 10 ->
      framework.uDualityActsOnCentralCharges
          .toroidallyCompactifiedTypeII dimension ∧
        framework.exactBPSMassFormulaAvailable
          .toroidallyCompactifiedTypeII dimension) ∧
      framework.genericModuliOnlySupergravityMassless
          .toroidallyCompactifiedTypeII ∧
        framework.invariantMetricMakesWeakStringStatesLight
          .toroidallyCompactifiedTypeII

def LowerDimensionalUDualityCalculation : Prop :=
  framework.LowerDimensionalUDualitySetup ->
    framework.LowerDimensionalDynamicsAssumption ->
      framework.LowerDimensionalUDualityCalculationResult

def EstablishedLowerDimensionalUDualityFramework : Prop :=
  framework.LowerDimensionalUDualitySetup ∧
    framework.LowerDimensionalDynamicsAssumption ∧
      framework.LowerDimensionalUDualityCalculationResult

theorem u_duality_and_bps_mass_formula_establish_lower_dimensional_framework
    (setup : framework.LowerDimensionalUDualitySetup)
    (dynamics : framework.LowerDimensionalDynamicsAssumption)
    (calculation : framework.LowerDimensionalUDualityCalculation) :
    framework.EstablishedLowerDimensionalUDualityFramework :=
  ⟨setup, dynamics, calculation setup dynamics⟩

/-! ## Boundary reduction in the moduli space -/

def ModuliInfinityReductionSetup : Prop :=
  framework.EstablishedLowerDimensionalUDualityFramework

def ModuliInfinityCalculationResult : Prop :=
  framework.maximallySplitBoundaryReduction
      .toroidallyCompactifiedTypeII ∧
    framework.fundamentalDomainHasCompactUnipotentPart
        .toroidallyCompactifiedTypeII ∧
      framework.weylChamberRestrictsPositiveDirections
          .toroidallyCompactifiedTypeII ∧
        framework.rrBoundaryEquivalentToNSNSBoundary
            .toroidallyCompactifiedTypeII ∧
          framework.boundaryLimitsReduceToCouplingAndRadii
            .toroidallyCompactifiedTypeII

def ModuliInfinityCalculation : Prop :=
  framework.ModuliInfinityReductionSetup ->
    framework.ModuliInfinityCalculationResult

def EstablishedModuliInfinityReduction : Prop :=
  framework.ModuliInfinityReductionSetup ∧
    framework.ModuliInfinityCalculationResult

theorem maximally_split_reduction_makes_ns_ns_boundaries_exhaustive
    (setup : framework.ModuliInfinityReductionSetup)
    (calculation : framework.ModuliInfinityCalculation) :
    framework.EstablishedModuliInfinityReduction :=
  ⟨setup, calculation setup⟩

/-! ## Explicit seven-dimensional Type II classification -/

def SevenDimensionalTypeIISetup : Prop :=
  framework.EstablishedModuliInfinityReduction

def SevenDimensionalTypeIICalculationResult : Prop :=
  framework.sevenDimensionalChargeRepresentationIdentified
      .toroidallyCompactifiedTypeII ∧
    framework.sevenDimensionalMassWeightsCalculated
        .toroidallyCompactifiedTypeII ∧
      framework.sevenDimensionalExactlyTwoMaximalDegenerations
          .toroidallyCompactifiedTypeII ∧
        framework.sevenDimensionalWeakStringSpectrumMatched
            .toroidallyCompactifiedTypeII ∧
          framework.sevenDimensionalElevenDimensionalSpectrumMatched
              .toroidallyCompactifiedTypeII ∧
            framework.sevenDimensionalPartialLimitsMatched
                .toroidallyCompactifiedTypeII ∧
              framework.sevenDimensionalLorentzMixingSupported
                .toroidallyCompactifiedTypeII

def SevenDimensionalTypeIICalculation : Prop :=
  framework.SevenDimensionalTypeIISetup ->
    framework.SevenDimensionalTypeIICalculationResult

def EstablishedSevenDimensionalTypeIIClassification : Prop :=
  framework.SevenDimensionalTypeIISetup ∧
    framework.SevenDimensionalTypeIICalculationResult

theorem sl5_weight_analysis_yields_two_maximal_and_two_partial_limits
    (setup : framework.SevenDimensionalTypeIISetup)
    (calculation : framework.SevenDimensionalTypeIICalculation) :
    framework.EstablishedSevenDimensionalTypeIIClassification :=
  ⟨setup, calculation setup⟩

/-! ## Partially saturated states test the two maximal limits -/

def PartiallySaturatedStatesLocalSetup : Prop :=
  framework.stateIn framework.partiallySaturatedState
    .toroidallyCompactifiedTypeII .lowerDimensionalTypeII

def PartiallySaturatedStatesSetup : Prop :=
  framework.EstablishedSevenDimensionalTypeIIClassification ∧
    framework.PartiallySaturatedStatesLocalSetup

def PartiallySaturatedStatesCalculationResult : Prop :=
  framework.fullyBPSChargeVectorIsNull .toroidallyCompactifiedTypeII ∧
    framework.partiallySaturatedChargeVectorIsNonNull
        framework.partiallySaturatedState ∧
      framework.partiallySaturatedStateRemainsLightAtStringBoundary
          framework.partiallySaturatedState ∧
        framework.partiallySaturatedStateBecomesHeavyAtElevenDimensionalBoundary
          framework.partiallySaturatedState ∧
          ¬framework.membraneExcitationEvidenceFound
            .toroidallyCompactifiedTypeII

def PartiallySaturatedStatesCalculation : Prop :=
  framework.PartiallySaturatedStatesSetup ->
    framework.PartiallySaturatedStatesCalculationResult

def EstablishedPartiallySaturatedStatesAssessment : Prop :=
  framework.PartiallySaturatedStatesSetup ∧
    framework.PartiallySaturatedStatesCalculationResult

theorem half_bps_states_remain_stringy_but_decouple_in_the_eleven_dimensional_limit
    (setup : framework.PartiallySaturatedStatesSetup)
    (calculation : framework.PartiallySaturatedStatesCalculation) :
    framework.EstablishedPartiallySaturatedStatesAssessment :=
  ⟨setup, calculation setup⟩

/-! ## General Dynkin classification and four-dimensional check -/

def LowerDimensionalTypeIISetup : Prop :=
  framework.EstablishedModuliInfinityReduction ∧
    framework.EstablishedSevenDimensionalTypeIIClassification ∧
      framework.EstablishedPartiallySaturatedStatesAssessment

def TypeIIDegenerationClassificationAt (dimension : Nat) : Prop :=
  framework.uDualityActsOnCentralCharges
      .toroidallyCompactifiedTypeII dimension ∧
    framework.exactBPSMassFormulaAvailable
        .toroidallyCompactifiedTypeII dimension ∧
      framework.maximalDegenerationsClassified
          .toroidallyCompactifiedTypeII dimension ∧
        framework.weakStringDegenerationFound
            .toroidallyCompactifiedTypeII dimension ∧
          framework.elevenDimensionalDegenerationFound
              .toroidallyCompactifiedTypeII dimension ∧
            framework.partialDecompactificationsFound
                .toroidallyCompactifiedTypeII dimension ∧
              framework.halfBPSModesSelectEffectiveDescription
                  .toroidallyCompactifiedTypeII dimension ∧
                framework.rankEqualsElevenMinusDimension
                    .toroidallyCompactifiedTypeII dimension ∧
                  framework.distinguishedBoundaryDirectionsClassified
                      .toroidallyCompactifiedTypeII dimension ∧
                    framework.dynkinNodeDeletionGivesUnbrokenGroup
                        .toroidallyCompactifiedTypeII dimension ∧
                      framework.exactlyTwoGeneralMaximalDegenerations
                          .toroidallyCompactifiedTypeII dimension ∧
                        framework.remainingGeneralLimitsArePartialDecompactifications
                          .toroidallyCompactifiedTypeII dimension

def LowerDimensionalTypeIICalculation : Prop :=
  framework.LowerDimensionalTypeIISetup ->
    (∀ dimension, 4 ≤ dimension -> dimension < 10 ->
      framework.TypeIIDegenerationClassificationAt dimension) ∧
      framework.fourDimensionalE7ChecksGeneralClassification
        .toroidallyCompactifiedTypeII

def ClassifiedTypeIIDegenerations : Prop :=
  framework.LowerDimensionalTypeIISetup ∧
    (∀ dimension, 4 ≤ dimension -> dimension < 10 ->
      framework.TypeIIDegenerationClassificationAt dimension) ∧
      framework.fourDimensionalE7ChecksGeneralClassification
        .toroidallyCompactifiedTypeII

theorem u_duality_and_bps_masses_classify_maximal_type_ii_degenerations
    (setup : framework.LowerDimensionalTypeIISetup)
    (calculation : framework.LowerDimensionalTypeIICalculation) :
    framework.ClassifiedTypeIIDegenerations := by
  have result := calculation setup
  exact ⟨setup, result.1, result.2⟩

theorem complete_type_ii_classification_retains_dynamical_assumption_and_half_bps_test
    (classification : framework.ClassifiedTypeIIDegenerations) :
    framework.smallestBPSMassScaleControlsDynamics
        .toroidallyCompactifiedTypeII ∧
      framework.partiallySaturatedStateBecomesHeavyAtElevenDimensionalBoundary
          framework.partiallySaturatedState ∧
        ¬framework.membraneExcitationEvidenceFound
          .toroidallyCompactifiedTypeII := by
  have lowerFramework := classification.1.1.1
  have partialAssessment := classification.1.2.2
  have partialResult := partialAssessment.2
  exact
    ⟨lowerFramework.2.1, partialResult.2.2.2.1,
      partialResult.2.2.2.2⟩

/-! ## The unresolved five-dimensional heterotic instanton sector -/

def HeteroticFivePuzzleSetup : Prop :=
  framework.heteroticTwoFormDualizesToVector
      .fiveDimensionalHeterotic ∧
    framework.stateIn framework.heteroticInstanton
        .fiveDimensionalHeterotic .fiveDimensions ∧
      framework.heteroticCentralChargeFormulaAvailable
        framework.heteroticInstanton

def HeteroticFivePuzzleCalculationResult : Prop :=
  framework.anomalyEquationMakesInstantonElectricCurrent
      framework.heteroticInstanton ∧
    framework.instantonPreservesHalfSupersymmetry
        framework.heteroticInstanton ∧
      framework.instantonMassScalesAsInverseCouplingSquared
          framework.heteroticInstanton ∧
        framework.largeCircleArgumentSupportsInstantonBPSMultiplet
          framework.heteroticInstanton

def HeteroticFivePuzzleCalculation : Prop :=
  framework.HeteroticFivePuzzleSetup ->
    framework.HeteroticFivePuzzleCalculationResult

def HeteroticFivePuzzleAssessment : Prop :=
  framework.HeteroticFivePuzzleCalculationResult ->
    framework.instantonQuantizationWouldGiveBPSMultiplet
        framework.heteroticInstanton ∧
      ¬framework.collectiveCoordinateQuantizationControlled
          framework.heteroticInstanton ∧
      ¬framework.requiredHeteroticBPSMultipletEstablished
          framework.heteroticInstanton ∧
        ¬framework.heteroticStrongCouplingDescriptionKnown
          .fiveDimensionalHeterotic

def EstablishedHeteroticFivePuzzle : Prop :=
  framework.HeteroticFivePuzzleSetup ∧
    framework.HeteroticFivePuzzleCalculationResult ∧
      framework.instantonQuantizationWouldGiveBPSMultiplet
          framework.heteroticInstanton ∧
        ¬framework.collectiveCoordinateQuantizationControlled
            framework.heteroticInstanton ∧
          ¬framework.requiredHeteroticBPSMultipletEstablished
              framework.heteroticInstanton ∧
            ¬framework.heteroticStrongCouplingDescriptionKnown
              .fiveDimensionalHeterotic

theorem central_charge_formula_exposes_but_does_not_solve_the_heterotic_puzzle
    (setup : framework.HeteroticFivePuzzleSetup)
    (calculation : framework.HeteroticFivePuzzleCalculation)
    (assessment : framework.HeteroticFivePuzzleAssessment) :
    framework.EstablishedHeteroticFivePuzzle := by
  have result := calculation setup
  have scope := assessment result
  exact
    ⟨setup, result, scope.1, scope.2.1, scope.2.2.1, scope.2.2.2⟩

/-! ## Six-dimensional heterotic/Type IIA string-string duality -/

def SixDimensionalDualitySetup : Prop :=
  framework.descriptionModelsSystem .heterotic
      .sixDimensionalHeterotic .sixDimensions ∧
    framework.descriptionModelsSystem .typeIIAOnK3
      .sixDimensionalHeterotic .sixDimensions ∧
      framework.supersymmetryContentsMatch
          .heterotic .typeIIAOnK3 .sixDimensionalHeterotic ∧
        framework.masslessContentsMatch
            .heterotic .typeIIAOnK3 .sixDimensionalHeterotic ∧
          framework.sixDimensionalModuliSpacesMatch
            .heterotic .typeIIAOnK3

def SixDimensionalDualityConjecture : Prop :=
  framework.stringStringDualityConjectured
    .heterotic .typeIIAOnK3 .k3

def SixDimensionalDualityCalculationResult : Prop :=
  framework.lowEnergyActionsRelatedByWeylMap
      .heterotic .typeIIAOnK3 ∧
    framework.tensorDualizationRequiredByActionMap
        .heterotic .typeIIAOnK3 ∧
      framework.dualDilatonsHaveOppositeSign
          .heterotic .typeIIAOnK3 ∧
        framework.stringStringDualityMapsWeakToStrong
            .heterotic .typeIIAOnK3 ∧
          framework.exactEquivalenceRequiredBeyondLowEnergy
            .heterotic .typeIIAOnK3

def SixDimensionalDualityCalculation : Prop :=
  framework.SixDimensionalDualitySetup ->
    framework.SixDimensionalDualityConjecture ->
      framework.SixDimensionalDualityCalculationResult

def ConditionalSixDimensionalStringDuality : Prop :=
  framework.SixDimensionalDualitySetup ∧
    framework.SixDimensionalDualityConjecture ∧
      framework.SixDimensionalDualityCalculationResult

theorem low_energy_map_supports_but_does_not_prove_string_string_duality
    (setup : framework.SixDimensionalDualitySetup)
    (conjecture : framework.SixDimensionalDualityConjecture)
    (calculation : framework.SixDimensionalDualityCalculation) :
    framework.ConditionalSixDimensionalStringDuality := by
  have result := calculation setup conjecture
  exact ⟨setup, conjecture, result⟩

theorem six_dimensional_duality_retains_exact_equivalence_obligation
    (duality : framework.ConditionalSixDimensionalStringDuality) :
    framework.tensorDualizationRequiredByActionMap
        .heterotic .typeIIAOnK3 ∧
      framework.exactEquivalenceRequiredBeyondLowEnergy
        .heterotic .typeIIAOnK3 :=
  ⟨duality.2.2.2.1, duality.2.2.2.2.2.2⟩

/-! ## Five-dimensional consequence -/

def HeteroticFiveScalingLocalSetup : Prop :=
  framework.dualPairCompactifiesOnCircle
    .heterotic .typeIIAOnK3 .circle

def HeteroticFiveScalingSetup : Prop :=
  framework.ConditionalSixDimensionalStringDuality ∧
    framework.EstablishedHeteroticFivePuzzle ∧
      framework.HeteroticFiveScalingLocalSetup

def HeteroticFiveScalingCalculationResult : Prop :=
  framework.dualRadiusAndCouplingScalingCalculated
      .heterotic .typeIIAOnK3 ∧
    framework.tDualityMapsIIAToIIB
        .typeIIAOnK3 .typeIIBOnK3 .circle ∧
      framework.dualCouplingRemainsControlled
          .typeIIBOnK3 .fiveDimensions ∧
        framework.dualRadiusBecomesLarge .typeIIBOnK3 .circle ∧
          framework.compactificationScaleCouplingControlled
            .typeIIBOnK3 .fiveDimensions

def HeteroticFiveScalingCalculation : Prop :=
  framework.HeteroticFiveScalingSetup ->
    framework.HeteroticFiveScalingCalculationResult

def ConditionalHeteroticFiveScaling : Prop :=
  framework.HeteroticFiveScalingSetup ∧
    framework.HeteroticFiveScalingCalculationResult

theorem six_dimensional_duality_and_t_duality_yield_large_type_iib_circle
    (setup : framework.HeteroticFiveScalingSetup)
    (calculation : framework.HeteroticFiveScalingCalculation) :
    framework.ConditionalHeteroticFiveScaling :=
  ⟨setup, calculation setup⟩

def HeteroticFiveStateMatchingLocalSetup : Prop :=
  framework.fiveDimensionalThreeGaugeFieldsDistinguished .heterotic ∧
    framework.fiveDimensionalThreeGaugeFieldsDistinguished .typeIIAOnK3

def HeteroticFiveStateMatchingSetup : Prop :=
  framework.ConditionalHeteroticFiveScaling ∧
    framework.HeteroticFiveStateMatchingLocalSetup

def HeteroticFiveStateMatchingCalculationResult : Prop :=
  framework.fiveDimensionalModuliSpacesMatch
      .heterotic .typeIIBOnK3 ∧
    framework.fiveDimensionalBPSSpectraMatch
        .heterotic .typeIIBOnK3 ∧
      framework.heteroticMomentumWindingInstantonMassesCalculated
          .heterotic ∧
        framework.typeIIMomentumWindingSolitonMassesCalculated
            .typeIIAOnK3 ∧
          framework.circleMomentumMapsToCircleMomentum
              framework.heteroticMomentumState framework.typeIIMomentumState ∧
            framework.heteroticInstantonMapsToTypeIIWinding
                framework.heteroticInstanton framework.typeIIWindingState ∧
              framework.heteroticWindingMapsToTypeIISoliton
                framework.heteroticWindingState framework.typeIISolitonState

def HeteroticFiveStateMatchingCalculation : Prop :=
  framework.HeteroticFiveStateMatchingSetup ->
    framework.HeteroticFiveStateMatchingCalculationResult

def EstablishedHeteroticFiveStateMatch : Prop :=
  framework.HeteroticFiveStateMatchingSetup ∧
    framework.HeteroticFiveStateMatchingCalculationResult

theorem three_charge_sectors_match_with_instanton_and_winding_exchanged
    (setup : framework.HeteroticFiveStateMatchingSetup)
    (calculation : framework.HeteroticFiveStateMatchingCalculation) :
    framework.EstablishedHeteroticFiveStateMatch :=
  ⟨setup, calculation setup⟩

def HeteroticFiveResolutionInterpretation : Prop :=
  framework.ConditionalHeteroticFiveScaling ->
    framework.EstablishedHeteroticFiveStateMatch ->
      framework.suppliesEffectiveStrongCouplingDescription
        .typeIIBOnK3 .fiveDimensionalHeterotic

def ConditionalHeteroticFiveResolution : Prop :=
  framework.ConditionalHeteroticFiveScaling ∧
    framework.EstablishedHeteroticFiveStateMatch ∧
      framework.suppliesEffectiveStrongCouplingDescription
        .typeIIBOnK3 .fiveDimensionalHeterotic

theorem six_dimensional_duality_and_t_duality_resolve_the_five_dimensional_limit
    (scaling : framework.ConditionalHeteroticFiveScaling)
    (states : framework.EstablishedHeteroticFiveStateMatch)
    (interpretation : framework.HeteroticFiveResolutionInterpretation) :
    framework.ConditionalHeteroticFiveResolution :=
  ⟨scaling, states, interpretation scaling states⟩

theorem five_dimensional_resolution_retains_compactification_scale_not_all_scale_control
    (resolution : framework.ConditionalHeteroticFiveResolution) :
    framework.compactificationScaleCouplingControlled
        .typeIIBOnK3 .fiveDimensions ∧
      framework.dualRadiusBecomesLarge .typeIIBOnK3 .circle :=
  ⟨resolution.1.2.2.2.2.2, resolution.1.2.2.2.2.1⟩

/-! ## Four-dimensional S-duality consequence -/

def FourDimensionalSDualityLocalSetup : Prop :=
  framework.torusTDualityEstablished .heterotic .torusT ∧
    framework.torusTDualityEstablished .typeIIAOnK3 .torusT ∧
      framework.directFourDimensionalTypeIIDescriptionRemainsStrong
        .typeIIAOnK3

def FourDimensionalSDualitySetup : Prop :=
  framework.ConditionalSixDimensionalStringDuality ∧
    framework.FourDimensionalSDualityLocalSetup

def FourDimensionalSDualityCalculationResult : Prop :=
  ¬framework.directFourDimensionalLimitControlled .typeIIAOnK3 ∧
    framework.stringStringDualityPreservesModulus
        .heterotic .typeIIAOnK3 .complexStructure ∧
      framework.stringStringDualityExchangesModuli
          .coupling .kahler ∧
        framework.knownTDualityTransfersToSDuality .heterotic ∧
          framework.knownTDualityTransfersToSDuality .typeIIAOnK3 ∧
            framework.sDualityConditionallyEstablished .heterotic ∧
              framework.sDualityConditionallyEstablished .typeIIAOnK3 ∧
                framework.orbifoldPreservesTDuality .heterotic ∧
                  framework.orbifoldSDualityConditionallyEstablished
                    .heterotic

def FourDimensionalSDualityCalculation : Prop :=
  framework.FourDimensionalSDualitySetup ->
    framework.FourDimensionalSDualityCalculationResult

def ConditionalFourDimensionalSDuality : Prop :=
  framework.FourDimensionalSDualitySetup ∧
    framework.FourDimensionalSDualityCalculationResult

theorem exchanged_s_and_t_moduli_transfer_known_t_duality_to_conditional_s_duality
    (setup : framework.FourDimensionalSDualitySetup)
    (calculation : framework.FourDimensionalSDualityCalculation) :
    framework.ConditionalFourDimensionalSDuality := by
  have result := calculation setup
  exact ⟨setup, result⟩

theorem four_dimensional_route_retains_failed_direct_limit_and_orbifold_extension
    (result : framework.ConditionalFourDimensionalSDuality) :
    ¬framework.directFourDimensionalLimitControlled .typeIIAOnK3 ∧
      framework.orbifoldSDualityConditionallyEstablished .heterotic :=
  ⟨result.2.1, result.2.2.2.2.2.2.2.2.2⟩

/-! ## Enhanced gauge symmetry and its unresolved microscopic mechanism -/

def EnhancedGaugeSymmetryLocalSetup : Prop :=
  framework.heteroticEnhancedGaugeGroupAt .ade ∧
    framework.descriptionValidAt .typeIIAOnK3 .sixDimensions

def EnhancedGaugeSymmetrySetup : Prop :=
  framework.ConditionalSixDimensionalStringDuality ∧
    framework.EnhancedGaugeSymmetryLocalSetup

def EnhancedGaugeSymmetryCalculationResult : Prop :=
  framework.correspondingK3HasADESingularity .ade ∧
    framework.collapsedTwoSpheresRealizeDynkinIntersection .ade ∧
      framework.negativeTwoIntegralCyclesCharacterizeSingularity .ade ∧
        framework.heteroticRootLatticeMatchesCollapsedCycleLattice .ade ∧
          framework.chargeAndRootLatticesMatch .ade ∧
            framework.dualityMatchesEnhancedGaugeLocus .ade

def EnhancedGaugeSymmetryCalculation : Prop :=
  framework.EnhancedGaugeSymmetrySetup ->
    framework.EnhancedGaugeSymmetryCalculationResult

def QualifiedEnhancedGaugeSymmetryMatch : Prop :=
  framework.EnhancedGaugeSymmetrySetup ∧
    framework.EnhancedGaugeSymmetryCalculationResult ∧
      ¬framework.weakCouplingAndOrbifoldLimitsCommute .typeIIAOnK3 ∧
        ¬framework.masslessChargedStateMechanismEstablished .ade

theorem lattice_and_k3_singularity_match_retains_the_missing_state_mechanism
    (setup : framework.EnhancedGaugeSymmetrySetup)
    (calculation : framework.EnhancedGaugeSymmetryCalculation)
    (limitsDoNotCommute :
      ¬framework.weakCouplingAndOrbifoldLimitsCommute .typeIIAOnK3)
    (mechanismOpen :
      ¬framework.masslessChargedStateMechanismEstablished .ade) :
    framework.QualifiedEnhancedGaugeSymmetryMatch := by
  have result := calculation setup
  exact ⟨setup, result, limitsDoNotCommute, mechanismOpen⟩

theorem enhanced_gauge_match_retains_collapsed_cycle_logic_and_limit_order
    (gaugeMatch : framework.QualifiedEnhancedGaugeSymmetryMatch) :
    framework.negativeTwoIntegralCyclesCharacterizeSingularity .ade ∧
      framework.heteroticRootLatticeMatchesCollapsedCycleLattice .ade ∧
        ¬framework.weakCouplingAndOrbifoldLimitsCommute .typeIIAOnK3 :=
  ⟨gaugeMatch.2.1.2.2.1, gaugeMatch.2.1.2.2.2.1,
    gaugeMatch.2.2.1⟩

/-! ## Seven-dimensional heterotic strong coupling -/

def HeteroticSevenProposalSetup : Prop :=
  framework.heteroticAndK3ModuliSpacesMatch
    .sevenDimensionalHeterotic .elevenDimensionalSupergravityOnK3

def HeteroticSevenActionCalculationResult : Prop :=
  framework.elevenDimensionalReductionMatchesSevenDimensionalAction
      .elevenDimensionalSupergravityOnK3 .sevenDimensionalHeterotic ∧
    framework.k3RadiusScalesWithHeteroticCoupling
        framework.selectedRadius framework.selectedCoupling ∧
      framework.k3VolumeScalesAsCouplingFourThirds
          framework.selectedRadius framework.selectedCoupling ∧
        framework.strongCouplingDecompactifiesK3
            framework.selectedCoupling .k3

def HeteroticSevenActionCalculation : Prop :=
  framework.HeteroticSevenProposalSetup ->
    framework.HeteroticSevenActionCalculationResult

def ConditionalHeteroticSevenProposal : Prop :=
  framework.HeteroticSevenProposalSetup ∧
    framework.HeteroticSevenActionCalculationResult

theorem moduli_and_action_scaling_support_heterotic_seven_k3_proposal
    (setup : framework.HeteroticSevenProposalSetup)
    (calculation : framework.HeteroticSevenActionCalculation) :
    framework.ConditionalHeteroticSevenProposal :=
  ⟨setup, calculation setup⟩

def HeteroticSevenLimitLocalSetup : Prop :=
  framework.heteroticCircleDecompactificationTakenFirst
      .sevenDimensionalHeterotic ∧
    framework.heteroticStrongCouplingTakenSecond
      .sevenDimensionalHeterotic

def HeteroticSevenSetup : Prop :=
  framework.ConditionalSixDimensionalStringDuality ∧
    framework.ConditionalTypeIIAStrongCouplingLimit ∧
      framework.ConditionalHeteroticSevenProposal ∧
        framework.HeteroticSevenLimitLocalSetup

def ScaledK3StrongCouplingApplicabilityAssumption : Prop :=
  framework.flatSpaceStrongCouplingFormulaApplicableToScaledK3
    .typeIIAOnK3

def HeteroticSevenCalculationResult : Prop :=
  framework.typeIIK3VolumeScalesAsCircleRadiusSquared .typeIIAOnK3 ∧
    framework.tenDimensionalTypeIIACouplingDivergesInCircleLimit
        .typeIIAOnK3 ∧
      framework.elevenDimensionalK3VolumeIndependentOfCircleRadius
          .elevenDimensionalSupergravityOnK3 ∧
        framework.sixDimensionalDualityDerivesSevenDimensionalLimit
            .sevenDimensionalHeterotic
              .elevenDimensionalSupergravityOnK3 ∧
          framework.emergentCircleRestoresSevenDimensionalLorentzInvariance
              .elevenDimensionalSupergravityOnK3 ∧
            framework.supportsElevenDimensionalK3Description
              .sevenDimensionalHeterotic
                .elevenDimensionalSupergravityOnK3

def HeteroticSevenCalculation : Prop :=
  framework.HeteroticSevenSetup ->
    framework.ScaledK3StrongCouplingApplicabilityAssumption ->
      framework.HeteroticSevenCalculationResult

def ConditionalHeteroticSevenLimit : Prop :=
  framework.HeteroticSevenSetup ∧
    framework.ScaledK3StrongCouplingApplicabilityAssumption ∧
      framework.HeteroticSevenCalculationResult

/--
The seven-dimensional argument first decompactifies the heterotic circle and
then increases the seven-dimensional coupling. Its target is the particular
eleven-dimensional K3 description; reversed-order certification is absent.
-/
def toHeteroticSevenOrderedLimitContext :
    OrderedLimitContext
      PhysicalSystem HeteroticLimitOperation Description Description Regime where
  systemAdmissibleAt := fun system regime =>
    system = .sevenDimensionalHeterotic /\
      regime = .sevenDimensions /\ framework.HeteroticSevenSetup
  operationAvailableAt := fun operation system regime =>
    system = .sevenDimensionalHeterotic /\
      regime = .sevenDimensions /\
        match operation with
        | .circleDecompactification =>
            framework.heteroticCircleDecompactificationTakenFirst system
        | .strongCoupling =>
            framework.heteroticStrongCouplingTakenSecond system
  orderedOperationsAdmissibleAt := fun first second system regime =>
    first = .circleDecompactification /\
      second = .strongCoupling /\
        system = .sevenDimensionalHeterotic /\ regime = .sevenDimensions
  observableAvailableAt := fun target system regime =>
    target = .elevenDimensionalSupergravityOnK3 /\
      system = .sevenDimensionalHeterotic /\
        regime = .sevenDimensions /\
          framework.ConditionalHeteroticSevenProposal
  candidateValueAt := fun first second target value system regime =>
    first = .circleDecompactification /\
      second = .strongCoupling /\
        target = .elevenDimensionalSupergravityOnK3 /\
          value = .elevenDimensionalSupergravityOnK3 /\
            system = .sevenDimensionalHeterotic /\
              regime = .sevenDimensions /\
                framework.ConditionalHeteroticSevenProposal
  outcomeEstablishedAt := fun first second target value system regime =>
    first = .circleDecompactification /\
      second = .strongCoupling /\
        target = .elevenDimensionalSupergravityOnK3 /\
          value = .elevenDimensionalSupergravityOnK3 /\
            system = .sevenDimensionalHeterotic /\
              regime = .sevenDimensions /\
                framework.ScaledK3StrongCouplingApplicabilityAssumption /\
                  framework.HeteroticSevenCalculationResult

theorem action_reduction_and_duality_limit_support_eleven_dimensions_on_k3
    (setup : framework.HeteroticSevenSetup)
    (applicability : framework.ScaledK3StrongCouplingApplicabilityAssumption)
    (calculation : framework.HeteroticSevenCalculation) :
    framework.ConditionalHeteroticSevenLimit := by
  exact ⟨setup, applicability, calculation setup applicability⟩

/--
The checked eleven-dimensional result realizes a specific ordered physical
limit; neither the reversed operation sequence nor interchange is inferred.
-/
theorem heterotic_seven_limit_realizes_selected_order
    (limit : framework.ConditionalHeteroticSevenLimit) :
    framework.toHeteroticSevenOrderedLimitContext
      |>.EstablishedOrderedValueAt
        .sevenDimensionalHeterotic
          .circleDecompactification .strongCoupling
            .elevenDimensionalSupergravityOnK3
              .elevenDimensionalSupergravityOnK3 .sevenDimensions := by
  have setup := limit.1
  have proposal := setup.2.2.1
  have circleFirst := setup.2.2.2.1
  have couplingSecond := setup.2.2.2.2
  have applicability := limit.2.1
  have result := limit.2.2
  simp [OrderedLimitContext.EstablishedOrderedValueAt,
    OrderedLimitContext.CandidateOrderedValueAt,
    OrderedLimitContext.OrderedRouteSetupAt,
    toHeteroticSevenOrderedLimitContext, setup, proposal, circleFirst,
    couplingSecond, applicability, result]

theorem source_certified_heterotic_order_does_not_supply_reversed_order
    (limit : framework.ConditionalHeteroticSevenLimit) :
    (framework.toHeteroticSevenOrderedLimitContext
        |>.EstablishedOrderedValueAt
          .sevenDimensionalHeterotic
            .circleDecompactification .strongCoupling
              .elevenDimensionalSupergravityOnK3
                .elevenDimensionalSupergravityOnK3 .sevenDimensions) /\
      Not (exists target,
        framework.toHeteroticSevenOrderedLimitContext
          |>.EstablishedOrderedValueAt
            .sevenDimensionalHeterotic
              .strongCoupling .circleDecompactification
                .elevenDimensionalSupergravityOnK3 target .sevenDimensions) := by
  refine ⟨framework.heterotic_seven_limit_realizes_selected_order limit, ?_⟩
  rintro ⟨_target, reverse⟩
  have ordered := reverse.1.1.2.2.2.2.1
  simp [toHeteroticSevenOrderedLimitContext] at ordered

theorem action_reduction_and_duality_limit_establish_ordered_k3_result
    (setup : framework.HeteroticSevenSetup)
    (applicability : framework.ScaledK3StrongCouplingApplicabilityAssumption)
    (calculation : framework.HeteroticSevenCalculation) :
    framework.ConditionalHeteroticSevenLimit /\
      (framework.toHeteroticSevenOrderedLimitContext
        |>.EstablishedOrderedValueAt
          .sevenDimensionalHeterotic
            .circleDecompactification .strongCoupling
              .elevenDimensionalSupergravityOnK3
                .elevenDimensionalSupergravityOnK3 .sevenDimensions) := by
  have limit :=
    framework.action_reduction_and_duality_limit_support_eleven_dimensions_on_k3
      setup applicability calculation
  exact ⟨limit, framework.heterotic_seven_limit_realizes_selected_order limit⟩

theorem action_reduction_and_ordered_duality_limit_support_eleven_dimensions_on_k3
    (setup : framework.HeteroticSevenSetup)
    (applicability : framework.ScaledK3StrongCouplingApplicabilityAssumption)
    (calculation : framework.HeteroticSevenCalculation) :
    framework.ConditionalHeteroticSevenLimit :=
  (framework.action_reduction_and_duality_limit_establish_ordered_k3_result
    setup applicability calculation).1

theorem seven_dimensional_limit_retains_order_and_scaled_k3_assumption
    (limit : framework.ConditionalHeteroticSevenLimit) :
    framework.heteroticCircleDecompactificationTakenFirst
        .sevenDimensionalHeterotic ∧
      framework.heteroticStrongCouplingTakenSecond
          .sevenDimensionalHeterotic ∧
        framework.flatSpaceStrongCouplingFormulaApplicableToScaledK3
          .typeIIAOnK3 :=
  ⟨limit.1.2.2.2.1, limit.1.2.2.2.2, limit.2.1⟩

/-! ## Qualified heterotic/Type I proposal -/

def HeteroticTypeISetup : Prop :=
  framework.descriptionValidAt .so32Heterotic .weakCoupling ∧
    framework.descriptionValidAt .typeI .typeIWeakCoupling ∧
      framework.descriptionModelsSystem .so32Heterotic
          .tenDimensionalSO32Heterotic .weakCoupling ∧
        framework.descriptionModelsSystem .typeI
          .tenDimensionalSO32Heterotic .typeIWeakCoupling

def HeteroticTypeIConjecture : Prop :=
  framework.heteroticTypeIDualityConjectured .so32Heterotic .typeI

def HeteroticTypeICalculationResult : Prop :=
  framework.heteroticAndTypeIActionsMap .so32Heterotic .typeI ∧
    framework.heteroticAndTypeICouplingsInvert .so32Heterotic .typeI ∧
      framework.typeITDualityProducesUnusualOrbifold .typeI ∧
        (∀ dimension, 4 ≤ dimension -> dimension ≤ 9 ->
          framework.typeIDualCouplingScalingCalculated dimension) ∧
          framework.compactifiedTypeIDualityWeakAtAllScales 9 ∧
            framework.compactifiedTypeIDualitySolvesDimension 9 ∧
              framework.compactifiedTypeIDualityControlledAtCompactificationScale 8 ∧
                framework.compactifiedTypeIDualitySolvesDimension 8 ∧
                  (∀ dimension, dimension < 8 ->
                    framework.compactifiedTypeIDualityMapsStrongToStrong
                      dimension)

def HeteroticTypeICalculation : Prop :=
  framework.HeteroticTypeISetup -> framework.HeteroticTypeIConjecture ->
    framework.HeteroticTypeICalculationResult

def QualifiedHeteroticTypeIProposal : Prop :=
  framework.HeteroticTypeISetup ∧ framework.HeteroticTypeIConjecture ∧
    framework.HeteroticTypeICalculationResult ∧
      ¬framework.typeISpinorStatesAccountedFor .typeI ∧
        ¬framework.e8xE8TenDimensionalDualIdentified .e8xE8Heterotic

theorem action_scaling_supports_only_the_qualified_heterotic_type_i_proposal
    (setup : framework.HeteroticTypeISetup)
    (conjecture : framework.HeteroticTypeIConjecture)
    (calculation : framework.HeteroticTypeICalculation)
    (spinorOpen : ¬framework.typeISpinorStatesAccountedFor .typeI)
    (e8Open :
      ¬framework.e8xE8TenDimensionalDualIdentified .e8xE8Heterotic) :
    framework.QualifiedHeteroticTypeIProposal := by
  have result := calculation setup conjecture
  exact ⟨setup, conjecture, result, spinorOpen, e8Open⟩

theorem type_i_proposal_retains_nine_eight_and_below_eight_distinctions
    (proposal : framework.QualifiedHeteroticTypeIProposal) :
    framework.compactifiedTypeIDualityWeakAtAllScales 9 ∧
      framework.compactifiedTypeIDualityControlledAtCompactificationScale 8 ∧
        (∀ dimension, dimension < 8 ->
          framework.compactifiedTypeIDualityMapsStrongToStrong dimension) := by
  have calculation := proposal.2.2.1
  exact
    ⟨calculation.2.2.2.2.1,
      calculation.2.2.2.2.2.2.1,
      calculation.2.2.2.2.2.2.2.2⟩

/-! ## Scope and complete paper result -/

def ScopeAssessment : Prop :=
  ¬framework.fundamentalElevenDimensionalTheoryDefined
      .elevenDimensionalSupergravity ∧
    ¬framework.allStrongCouplingLimitsControlled .heterotic ∧
      ¬framework.fullQuantumEquivalencesProved .heterotic .typeIIAOnK3 ∧
        ¬framework.nonBPSStrongCouplingSpectrumDetermined
            .toroidallyCompactifiedTypeII ∧
          ¬framework.threeDimensionalTypeIIDynamicsAnalyzed
              .toroidallyCompactifiedTypeII ∧
            ¬framework.rrChargedBPSExistenceProvedWithoutDuality
                framework.selectedTypeIIASystem ∧
              ¬framework.membraneExcitationEvidenceFound
                .toroidallyCompactifiedTypeII

def EstablishedScopeAssessment : Prop :=
  framework.ScopeAssessment

theorem paper_scope_retains_unresolved_foundations_and_dynamics
    (scope : framework.ScopeAssessment) :
    framework.EstablishedScopeAssessment := scope

def CompleteResult : Prop :=
  framework.ConditionalTypeIIBAndUDuality ∧
    framework.EstablishedRRChargeProvenance ∧
      framework.EstablishedRRTower ∧
        framework.EstablishedStrongCouplingSpectrumAssessment ∧
          framework.SupportedElevenDimensionalTowerOrigin ∧
            framework.ConditionalTypeIIAStrongCouplingLimit ∧
              framework.EstablishedLowerDimensionalUDualityFramework ∧
                framework.EstablishedModuliInfinityReduction ∧
                  framework.EstablishedSevenDimensionalTypeIIClassification ∧
                    framework.EstablishedPartiallySaturatedStatesAssessment ∧
                      framework.ClassifiedTypeIIDegenerations ∧
                        framework.EstablishedHeteroticFivePuzzle ∧
                          framework.ConditionalSixDimensionalStringDuality ∧
                            framework.ConditionalHeteroticFiveScaling ∧
                              framework.EstablishedHeteroticFiveStateMatch ∧
                                framework.ConditionalHeteroticFiveResolution ∧
                                  framework.ConditionalFourDimensionalSDuality ∧
                                    framework.QualifiedEnhancedGaugeSymmetryMatch ∧
                                      framework.ConditionalHeteroticSevenProposal ∧
                                        framework.ConditionalHeteroticSevenLimit ∧
                                          framework.QualifiedHeteroticTypeIProposal ∧
                                            framework.EstablishedScopeAssessment

theorem complete_witten_1995_logic
    (iib : framework.ConditionalTypeIIBAndUDuality)
    (rrCharges : framework.EstablishedRRChargeProvenance)
    (rr : framework.EstablishedRRTower)
    (spectrum : framework.EstablishedStrongCouplingSpectrumAssessment)
    (origin : framework.SupportedElevenDimensionalTowerOrigin)
    (iia : framework.ConditionalTypeIIAStrongCouplingLimit)
    (lowerFramework : framework.EstablishedLowerDimensionalUDualityFramework)
    (infinity : framework.EstablishedModuliInfinityReduction)
    (sevenTypeII : framework.EstablishedSevenDimensionalTypeIIClassification)
    (partialAssessment : framework.EstablishedPartiallySaturatedStatesAssessment)
    (typeII : framework.ClassifiedTypeIIDegenerations)
    (puzzle : framework.EstablishedHeteroticFivePuzzle)
    (six : framework.ConditionalSixDimensionalStringDuality)
    (fiveScaling : framework.ConditionalHeteroticFiveScaling)
    (fiveStates : framework.EstablishedHeteroticFiveStateMatch)
    (five : framework.ConditionalHeteroticFiveResolution)
    (four : framework.ConditionalFourDimensionalSDuality)
    (gauge : framework.QualifiedEnhancedGaugeSymmetryMatch)
    (sevenProposal : framework.ConditionalHeteroticSevenProposal)
    (seven : framework.ConditionalHeteroticSevenLimit)
    (typeI : framework.QualifiedHeteroticTypeIProposal)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult :=
  ⟨iib, rrCharges, rr, spectrum, origin, iia, lowerFramework, infinity,
    sevenTypeII, partialAssessment, typeII, puzzle, six, fiveScaling, fiveStates,
    five, four, gauge, sevenProposal, seven, typeI, scope⟩

def TheoryModelGrounding : Prop :=
  framework.theoryUsesSelectedTower
      .elevenDimensionalStrongCouplingDescription ∧
    framework.selectedTowerRepresentsWorld .selectedTypeIIASystem

namespace Countermodels

structure ReducedRRTowerIdentificationReadout where
  couplingValue : Real
  towerMassCoefficientValue : Real
  chargeValue : Int
  protectedMassValue : Real
  circleRadiusValue : Real
  kaluzaKleinMassValue : Real
  lowerStateLabelValue : Nat
  higherStateLabelValue : Nat

def protectedTower
    (readout : ReducedRRTowerIdentificationReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.towerMassCoefficientValue /\
      readout.chargeValue != 0 /\
        readout.protectedMassValue =
          readout.towerMassCoefficientValue *
              abs (readout.chargeValue : Real) /
            readout.couplingValue

def higherDimensionalIdentity
    (readout : ReducedRRTowerIdentificationReadout) : Prop :=
  0 < readout.circleRadiusValue /\
    readout.kaluzaKleinMassValue =
        abs (readout.chargeValue : Real) / readout.circleRadiusValue /\
      readout.protectedMassValue = readout.kaluzaKleinMassValue /\
        readout.lowerStateLabelValue = readout.higherStateLabelValue

def protectedRRTowerWithoutKaluzaKleinIdentity :
    ReducedRRTowerIdentificationReadout where
  couplingValue := 2
  towerMassCoefficientValue := 2
  chargeValue := 1
  protectedMassValue := 1
  circleRadiusValue := 1
  kaluzaKleinMassValue := 1
  lowerStateLabelValue := 0
  higherStateLabelValue := 1

theorem protected_mass_tower_does_not_identify_kaluza_klein_states :
    protectedTower protectedRRTowerWithoutKaluzaKleinIdentity /\
      Not (higherDimensionalIdentity
        protectedRRTowerWithoutKaluzaKleinIdentity) := by
  norm_num [protectedTower, higherDimensionalIdentity,
    protectedRRTowerWithoutKaluzaKleinIdentity]

structure ReducedWittenTowerRouteReadout where
  couplingValue : Real
  circleRadiusValue : Real
  rrChargeValue : Int
  kaluzaKleinChargeValue : Int
  protectedMassValue : Real
  kaluzaKleinMassValue : Real
  compactificationSetupResidualValue : Real
  stateIdentificationResidualValue : Real
  originInterpretationResidualValue : Real

def testKaluzaKleinIdentificationSetup
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.circleRadiusValue /\
      readout.rrChargeValue != 0 /\
        readout.compactificationSetupResidualValue = 0

def testKaluzaKleinTowerMatchingResult
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  readout.rrChargeValue = readout.kaluzaKleinChargeValue /\
    0 < readout.protectedMassValue /\
      readout.protectedMassValue = readout.kaluzaKleinMassValue

def testKaluzaKleinTowerMatchingCalculation
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  testKaluzaKleinIdentificationSetup readout ->
    testKaluzaKleinTowerMatchingResult readout

def testIdentifiedTower (readout : ReducedWittenTowerRouteReadout) : Prop :=
  readout.stateIdentificationResidualValue = 0

def testKaluzaKleinStateIdentificationBridge
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  testKaluzaKleinTowerMatchingResult readout -> testIdentifiedTower readout

def testOriginSupport (readout : ReducedWittenTowerRouteReadout) : Prop :=
  readout.originInterpretationResidualValue = 0

def testElevenDimensionalOriginInterpretationBridge
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  testIdentifiedTower readout -> testOriginSupport readout

def testSupportedElevenDimensionalTowerOrigin
    (readout : ReducedWittenTowerRouteReadout) : Prop :=
  testKaluzaKleinIdentificationSetup readout /\
    testKaluzaKleinTowerMatchingResult readout /\
      testIdentifiedTower readout /\ testOriginSupport readout

def failedWittenTowerRoute : ReducedWittenTowerRouteReadout where
  couplingValue := 1
  circleRadiusValue := 1
  rrChargeValue := 1
  kaluzaKleinChargeValue := 2
  protectedMassValue := 1
  kaluzaKleinMassValue := 2
  compactificationSetupResidualValue := 1
  stateIdentificationResidualValue := 1
  originInterpretationResidualValue := 1

theorem vacuous_witten_tower_contracts_do_not_establish_origin :
    testKaluzaKleinTowerMatchingCalculation failedWittenTowerRoute /\
      testKaluzaKleinStateIdentificationBridge failedWittenTowerRoute /\
        testElevenDimensionalOriginInterpretationBridge failedWittenTowerRoute /\
          Not (testSupportedElevenDimensionalTowerOrigin
            failedWittenTowerRoute) := by
  simp [testKaluzaKleinTowerMatchingCalculation,
    testKaluzaKleinStateIdentificationBridge,
    testElevenDimensionalOriginInterpretationBridge,
    testSupportedElevenDimensionalTowerOrigin,
    testKaluzaKleinIdentificationSetup,
    testKaluzaKleinTowerMatchingResult, testIdentifiedTower,
    testOriginSupport, failedWittenTowerRoute]

structure ReducedTowerRadiusReadout where
  selectedCouplingValue : Real
  selectedChargeValue : Int
  protectedMassValue : Real
  kaluzaKleinMassValue : Real
  circleRadiusValueAt : Real -> Real

def towerIdentity (readout : ReducedTowerRadiusReadout) : Prop :=
  0 < readout.selectedCouplingValue /\
    readout.selectedChargeValue != 0 /\
      0 < readout.circleRadiusValueAt readout.selectedCouplingValue /\
        readout.kaluzaKleinMassValue =
            abs (readout.selectedChargeValue : Real) /
              readout.circleRadiusValueAt readout.selectedCouplingValue /\
          readout.protectedMassValue = readout.kaluzaKleinMassValue

def decompactification (readout : ReducedTowerRadiusReadout) : Prop :=
  forall targetRadius : Real,
    exists coupling : Real,
      readout.selectedCouplingValue <= coupling /\
        targetRadius < readout.circleRadiusValueAt coupling

def matchedTowerWithBoundedRadius : ReducedTowerRadiusReadout where
  selectedCouplingValue := 1
  selectedChargeValue := 1
  protectedMassValue := 1
  kaluzaKleinMassValue := 1
  circleRadiusValueAt := fun _ => 1

theorem tower_identity_does_not_supply_the_coupling_radius_limit :
    towerIdentity matchedTowerWithBoundedRadius /\
      Not (decompactification matchedTowerWithBoundedRadius) := by
  constructor
  · norm_num [towerIdentity, matchedTowerWithBoundedRadius]
  intro limit
  obtain ⟨coupling, _, radius⟩ := limit 2
  norm_num [matchedTowerWithBoundedRadius] at radius

/--
The radius power law is only one displayed equality in the reduction chain.
A selected positive coupling and exact two-thirds radius scaling can coexist
with a wrong Kaluza-Klein mass scale, so the Weyl and mass formulas are not
recoverable from that power law alone.
-/
structure ReducedRadiusFormulaModel where
  coupling : Real
  dilaton : Real
  gamma : Real
  radius : Real
  massScale : Real

def retainsRadiusPowerLaw
    (model : ReducedRadiusFormulaModel) : Prop :=
  0 < model.coupling ∧
    model.radius = Real.rpow model.coupling (2 / 3 : Real)

def retainsWeylAndMassFormulaChain
    (model : ReducedRadiusFormulaModel) : Prop :=
  model.coupling = Real.exp model.dilaton ∧
    Real.exp (-2 * model.dilaton) = Real.exp (-3 * model.gamma) ∧
      model.radius = Real.exp model.gamma ∧
        model.radius = Real.exp (2 * model.dilaton / 3) ∧
          model.massScale = Real.exp (-model.gamma / 2) / model.radius

def wrongMassScaleRadiusModel : ReducedRadiusFormulaModel :=
  { coupling := 1
    dilaton := 0
    gamma := 0
    radius := 1
    massScale := 2 }

theorem radius_power_law_does_not_supply_weyl_and_mass_formula_chain :
    retainsRadiusPowerLaw wrongMassScaleRadiusModel ∧
      ¬retainsWeylAndMassFormulaChain wrongMassScaleRadiusModel := by
  norm_num [retainsRadiusPowerLaw, retainsWeylAndMassFormulaChain,
    wrongMassScaleRadiusModel]

structure ReducedActionDualityReadout where
  firstCouplingValue : Real
  dualCouplingValue : Real
  lowEnergyActionResidualValue : Real
  quantumSpectrumResidualValue : Real
  quantumAmplitudeResidualValue : Real

def lowEnergyActionMatch (readout : ReducedActionDualityReadout) : Prop :=
  0 < readout.firstCouplingValue /\
    0 < readout.dualCouplingValue /\
      readout.firstCouplingValue * readout.dualCouplingValue = 1 /\
        readout.lowEnergyActionResidualValue = 0

def exactDuality (readout : ReducedActionDualityReadout) : Prop :=
  readout.quantumSpectrumResidualValue = 0 /\
    readout.quantumAmplitudeResidualValue = 0

noncomputable def matchedActionWithoutQuantumDuality :
    ReducedActionDualityReadout where
  firstCouplingValue := 2
  dualCouplingValue := 1 / 2
  lowEnergyActionResidualValue := 0
  quantumSpectrumResidualValue := 1
  quantumAmplitudeResidualValue := 1

theorem low_energy_action_matching_does_not_prove_quantum_duality :
    lowEnergyActionMatch matchedActionWithoutQuantumDuality /\
      Not (exactDuality matchedActionWithoutQuantumDuality) := by
  norm_num [lowEnergyActionMatch, exactDuality,
    matchedActionWithoutQuantumDuality]
  rfl

structure ReducedEnhancedGaugeReadout where
  firstModulusValue : Real
  dualModulusValue : Real
  firstEnhancementDiscriminantValue : Real
  dualEnhancementDiscriminantValue : Real
  candidateStateMassValue : Real
  masslessStateMultiplicityValue : Nat

def matchedEnhancedGaugeLocus
    (readout : ReducedEnhancedGaugeReadout) : Prop :=
  readout.firstModulusValue = readout.dualModulusValue /\
    readout.firstEnhancementDiscriminantValue = 0 /\
      readout.dualEnhancementDiscriminantValue = 0

def microscopicMasslessMechanism
    (readout : ReducedEnhancedGaugeReadout) : Prop :=
  readout.candidateStateMassValue = 0 /\
    0 < readout.masslessStateMultiplicityValue

def matchedLocusWithoutMasslessStates : ReducedEnhancedGaugeReadout where
  firstModulusValue := 1
  dualModulusValue := 1
  firstEnhancementDiscriminantValue := 0
  dualEnhancementDiscriminantValue := 0
  candidateStateMassValue := 1
  masslessStateMultiplicityValue := 0

theorem matched_enhancement_locus_does_not_supply_the_massless_state_mechanism :
    matchedEnhancedGaugeLocus matchedLocusWithoutMasslessStates /\
      Not (microscopicMasslessMechanism matchedLocusWithoutMasslessStates) := by
  norm_num [matchedEnhancedGaugeLocus, microscopicMasslessMechanism,
    matchedLocusWithoutMasslessStates]

structure ReducedDegenerationDynamicsReadout where
  couplingValue : Real
  fullySaturatedMultiplicityValue : Nat
  bpsMassFormulaResidualValue : Real
  nonBpsInteractionResidualValue : Real

def bpsDegenerationClassification
    (readout : ReducedDegenerationDynamicsReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.fullySaturatedMultiplicityValue /\
      readout.bpsMassFormulaResidualValue = 0

def completeNonBpsDynamics
    (readout : ReducedDegenerationDynamicsReadout) : Prop :=
  readout.nonBpsInteractionResidualValue = 0

def bpsClassificationWithoutNonBpsDynamics :
    ReducedDegenerationDynamicsReadout where
  couplingValue := 1
  fullySaturatedMultiplicityValue := 1
  bpsMassFormulaResidualValue := 0
  nonBpsInteractionResidualValue := 1

theorem bps_degenerations_do_not_determine_the_complete_non_bps_theory :
    bpsDegenerationClassification bpsClassificationWithoutNonBpsDynamics /\
      Not (completeNonBpsDynamics bpsClassificationWithoutNonBpsDynamics) := by
  norm_num [bpsDegenerationClassification, completeNonBpsDynamics,
    bpsClassificationWithoutNonBpsDynamics]

structure ReducedHeteroticTypeIReadout where
  heteroticCouplingValue : Real
  typeICouplingValue : Real
  so32RankValue : Nat
  firstE8RankValue : Nat
  secondE8RankValue : Nat
  so32ActionResidualValue : Real
  e8xE8DualSpectrumResidualValue : Real

def so32TypeIProposal (readout : ReducedHeteroticTypeIReadout) : Prop :=
  0 < readout.heteroticCouplingValue /\
    0 < readout.typeICouplingValue /\
      readout.heteroticCouplingValue * readout.typeICouplingValue = 1 /\
        readout.so32RankValue = 16 /\
          readout.so32ActionResidualValue = 0

def e8xE8TenDimensionalProposal
    (readout : ReducedHeteroticTypeIReadout) : Prop :=
  readout.firstE8RankValue = 8 /\
    readout.secondE8RankValue = 8 /\
      readout.e8xE8DualSpectrumResidualValue = 0

noncomputable def so32ProposalWithoutE8xE8Dual :
    ReducedHeteroticTypeIReadout where
  heteroticCouplingValue := 2
  typeICouplingValue := 1 / 2
  so32RankValue := 16
  firstE8RankValue := 8
  secondE8RankValue := 8
  so32ActionResidualValue := 0
  e8xE8DualSpectrumResidualValue := 1

theorem the_so32_type_i_proposal_does_not_supply_an_e8xE8_dual :
    so32TypeIProposal so32ProposalWithoutE8xE8Dual /\
      Not (e8xE8TenDimensionalProposal so32ProposalWithoutE8xE8Dual) := by
  norm_num [so32TypeIProposal, e8xE8TenDimensionalProposal,
    so32ProposalWithoutE8xE8Dual]
  rfl

structure ReducedContinuousSymmetryReadout where
  supergravityTransformationParameterValue : Real
  chargeQuantumValue : Real
  transformedChargeValue : Real
  supergravityActionResidualValue : Real
  chargeLatticeResidualValue : Real

def continuousSupergravitySymmetry
    (readout : ReducedContinuousSymmetryReadout) : Prop :=
  0 < readout.chargeQuantumValue /\
    readout.supergravityTransformationParameterValue != 0 /\
      readout.transformedChargeValue =
        readout.supergravityTransformationParameterValue *
          readout.chargeQuantumValue /\
        readout.supergravityActionResidualValue = 0

def exactDiscreteStringSymmetry
    (readout : ReducedContinuousSymmetryReadout) : Prop :=
  readout.chargeLatticeResidualValue = 0

noncomputable def continuousSymmetryWithoutChargeLattice :
    ReducedContinuousSymmetryReadout where
  supergravityTransformationParameterValue := 1 / 2
  chargeQuantumValue := 1
  transformedChargeValue := 1 / 2
  supergravityActionResidualValue := 0
  chargeLatticeResidualValue := 1 / 2

theorem continuous_supergravity_symmetry_does_not_supply_exact_string_duality :
    continuousSupergravitySymmetry continuousSymmetryWithoutChargeLattice /\
      Not (exactDiscreteStringSymmetry
        continuousSymmetryWithoutChargeLattice) := by
  norm_num [continuousSupergravitySymmetry, exactDiscreteStringSymmetry,
    continuousSymmetryWithoutChargeLattice]

structure ReducedCentralChargeReadout where
  couplingValue : Real
  boundCoefficientValue : Real
  chargeValue : Int
  bpsLowerBoundValue : Real
  saturatedStateMultiplicityValue : Nat

def centralChargeBoundAvailable
    (readout : ReducedCentralChargeReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.boundCoefficientValue /\
      readout.chargeValue != 0 /\
        readout.bpsLowerBoundValue =
          readout.boundCoefficientValue * abs (readout.chargeValue : Real) /
            readout.couplingValue

def chargedBPSStateExists (readout : ReducedCentralChargeReadout) : Prop :=
  0 < readout.saturatedStateMultiplicityValue

def centralChargeBoundWithoutSaturatedState : ReducedCentralChargeReadout where
  couplingValue := 2
  boundCoefficientValue := 2
  chargeValue := 1
  bpsLowerBoundValue := 1
  saturatedStateMultiplicityValue := 0

theorem a_central_charge_bound_does_not_supply_a_charged_bps_state :
    centralChargeBoundAvailable centralChargeBoundWithoutSaturatedState /\
      Not (chargedBPSStateExists centralChargeBoundWithoutSaturatedState) := by
  norm_num [centralChargeBoundAvailable, chargedBPSStateExists,
    centralChargeBoundWithoutSaturatedState]

structure ReducedBpsDynamicalScaleReadout where
  couplingValue : Real
  chargeValue : Int
  protectedMassValue : Real
  nonBpsDynamicalScaleValue : Real
  bpsMassFormulaResidualValue : Real

def protectedBPSClassification
    (readout : ReducedBpsDynamicalScaleReadout) : Prop :=
  0 < readout.couplingValue /\
    readout.chargeValue != 0 /\
      0 < readout.protectedMassValue /\
        readout.bpsMassFormulaResidualValue = 0

def smallestMassControlsDynamics
    (readout : ReducedBpsDynamicalScaleReadout) : Prop :=
  readout.protectedMassValue <= readout.nonBpsDynamicalScaleValue

def protectedMassAboveDynamicalScale : ReducedBpsDynamicalScaleReadout where
  couplingValue := 1
  chargeValue := 1
  protectedMassValue := 2
  nonBpsDynamicalScaleValue := 1
  bpsMassFormulaResidualValue := 0

theorem protected_bps_masses_do_not_supply_the_dynamical_scale_assumption :
    protectedBPSClassification protectedMassAboveDynamicalScale /\
      Not (smallestMassControlsDynamics protectedMassAboveDynamicalScale) := by
  norm_num [protectedBPSClassification, smallestMassControlsDynamics,
    protectedMassAboveDynamicalScale]

structure ReducedSaturationClassReadout where
  couplingValue : Real
  fullySaturatedMultiplicityValue : Nat
  fullySaturatedFormulaResidualValue : Real
  partiallySaturatedFormulaResidualValue : Real

def fullyBPSLimitClassified
    (readout : ReducedSaturationClassReadout) : Prop :=
  0 < readout.couplingValue /\
    0 < readout.fullySaturatedMultiplicityValue /\
      readout.fullySaturatedFormulaResidualValue = 0

def partiallySaturatedLimitClassified
    (readout : ReducedSaturationClassReadout) : Prop :=
  readout.partiallySaturatedFormulaResidualValue = 0

def fullySaturatedWithoutPartialClassification :
    ReducedSaturationClassReadout where
  couplingValue := 1
  fullySaturatedMultiplicityValue := 1
  fullySaturatedFormulaResidualValue := 0
  partiallySaturatedFormulaResidualValue := 1

theorem fully_bps_degenerations_do_not_determine_partially_saturated_states :
    fullyBPSLimitClassified fullySaturatedWithoutPartialClassification /\
      Not (partiallySaturatedLimitClassified
        fullySaturatedWithoutPartialClassification) := by
  norm_num [fullyBPSLimitClassified, partiallySaturatedLimitClassified,
    fullySaturatedWithoutPartialClassification]

structure ReducedDualCircleReadout where
  circleRadiusValue : Real
  infraredProbeLengthValue : Real
  ultravioletProbeLengthValue : Real
  infraredCouplingValue : Real
  ultravioletCouplingValue : Real

def largeDualCircle (readout : ReducedDualCircleReadout) : Prop :=
  0 < readout.ultravioletProbeLengthValue /\
    readout.ultravioletProbeLengthValue <
      readout.infraredProbeLengthValue /\
      readout.infraredProbeLengthValue < readout.circleRadiusValue /\
        0 <= readout.infraredCouplingValue /\
          readout.infraredCouplingValue < 1

def weakAtEveryLengthScale (readout : ReducedDualCircleReadout) : Prop :=
  readout.ultravioletCouplingValue < 1

noncomputable def largeCircleWithStrongUltraviolet :
    ReducedDualCircleReadout where
  circleRadiusValue := 10
  infraredProbeLengthValue := 2
  ultravioletProbeLengthValue := 1
  infraredCouplingValue := 1 / 2
  ultravioletCouplingValue := 2

theorem a_large_dual_circle_does_not_imply_weak_coupling_at_all_scales :
    largeDualCircle largeCircleWithStrongUltraviolet /\
      Not (weakAtEveryLengthScale largeCircleWithStrongUltraviolet) := by
  norm_num [largeDualCircle, weakAtEveryLengthScale,
    largeCircleWithStrongUltraviolet]

structure ReducedThreeChargeSectorReadout where
  firstModulusValue : Real
  dualModulusValue : Real
  moduliMetricResidualValue : Real
  fundamentalStringSectorResidualValue : Real
  solitonicStringSectorResidualValue : Real
  zeroBraneSectorResidualValue : Real

def moduliSpacesMatch (readout : ReducedThreeChargeSectorReadout) : Prop :=
  readout.firstModulusValue = readout.dualModulusValue /\
    readout.moduliMetricResidualValue = 0

def threeChargeSectorsMapped
    (readout : ReducedThreeChargeSectorReadout) : Prop :=
  readout.fundamentalStringSectorResidualValue = 0 /\
    readout.solitonicStringSectorResidualValue = 0 /\
      readout.zeroBraneSectorResidualValue = 0

def matchedModuliWithoutThreeChargeSectors :
    ReducedThreeChargeSectorReadout where
  firstModulusValue := 1
  dualModulusValue := 1
  moduliMetricResidualValue := 0
  fundamentalStringSectorResidualValue := 0
  solitonicStringSectorResidualValue := 1
  zeroBraneSectorResidualValue := 1

theorem matching_moduli_spaces_do_not_map_the_three_charge_sectors :
    moduliSpacesMatch matchedModuliWithoutThreeChargeSectors /\
      Not (threeChargeSectorsMapped matchedModuliWithoutThreeChargeSectors) := by
  norm_num [moduliSpacesMatch, threeChargeSectorsMapped,
    matchedModuliWithoutThreeChargeSectors]

structure ReducedSevenDimensionalLimitReadout where
  heteroticCouplingValue : Real
  scaledK3VolumeValue : Real
  actionScalingResidualValue : Real
  requiredCouplingThresholdValue : Real
  limitingK3VolumeBoundValue : Real

def sevenDimensionalActionScales
    (readout : ReducedSevenDimensionalLimitReadout) : Prop :=
  0 < readout.heteroticCouplingValue /\
    0 < readout.scaledK3VolumeValue /\
      readout.actionScalingResidualValue = 0

def orderedSevenDimensionalLimitDerived
    (readout : ReducedSevenDimensionalLimitReadout) : Prop :=
  readout.requiredCouplingThresholdValue < readout.heteroticCouplingValue /\
    readout.scaledK3VolumeValue <= readout.limitingK3VolumeBoundValue

def actionScalingWithoutOrderedSevenLimit :
    ReducedSevenDimensionalLimitReadout where
  heteroticCouplingValue := 2
  scaledK3VolumeValue := 2
  actionScalingResidualValue := 0
  requiredCouplingThresholdValue := 4
  limitingK3VolumeBoundValue := 1

theorem action_scaling_does_not_supply_the_ordered_seven_dimensional_limit :
    sevenDimensionalActionScales actionScalingWithoutOrderedSevenLimit /\
      Not (orderedSevenDimensionalLimitDerived
        actionScalingWithoutOrderedSevenLimit) := by
  norm_num [sevenDimensionalActionScales,
    orderedSevenDimensionalLimitDerived, actionScalingWithoutOrderedSevenLimit]

structure ReducedTypeISpinorReadout where
  heteroticCouplingValue : Real
  typeICouplingValue : Real
  actionMatchingResidualValue : Real
  heteroticSpinorMultiplicityValue : Nat
  typeISpinorMultiplicityValue : Nat

def heteroticTypeIActionsMatch (readout : ReducedTypeISpinorReadout) : Prop :=
  0 < readout.heteroticCouplingValue /\
    0 < readout.typeICouplingValue /\
      readout.heteroticCouplingValue * readout.typeICouplingValue = 1 /\
        readout.actionMatchingResidualValue = 0

def missingTypeISpinorsAccountedFor
    (readout : ReducedTypeISpinorReadout) : Prop :=
  readout.heteroticSpinorMultiplicityValue =
    readout.typeISpinorMultiplicityValue

noncomputable def matchedActionsWithMissingTypeISpinors :
    ReducedTypeISpinorReadout where
  heteroticCouplingValue := 2
  typeICouplingValue := 1 / 2
  actionMatchingResidualValue := 0
  heteroticSpinorMultiplicityValue := 1
  typeISpinorMultiplicityValue := 0

theorem heterotic_type_i_action_matching_does_not_supply_missing_spinor_states :
    heteroticTypeIActionsMatch matchedActionsWithMissingTypeISpinors /\
      Not (missingTypeISpinorsAccountedFor
        matchedActionsWithMissingTypeISpinors) := by
  norm_num [heteroticTypeIActionsMatch, missingTypeISpinorsAccountedFor,
    matchedActionsWithMissingTypeISpinors]
  rfl

end Countermodels

/-! ## Exact adapter to the shared Kaluza-Klein tower component -/

def selectedKaluzaKleinTowerContext :
    KaluzaKleinTowerContext
      Description PhysicalSystem State Int MassDatum Compactification Regime where
  selectedLowerDescription := .typeIIA
  selectedHigherDescription := .elevenDimensionalSupergravity
  selectedSystem := framework.selectedTypeIIASystem
  selectedCompactification := framework.circle
  selectedLowerRegime := .strongCoupling
  selectedHigherRegime := .elevenDimensionalCircle
  selectedLowerStateAt := framework.rrStateAt
  selectedKaluzaKleinStateAt := framework.kaluzaKleinStateAt
  selectedMassAt := framework.massAt
  validity := { validAt := framework.descriptionValidAt }
  describes := framework.descriptionModelsSystem
  compactifiesTo := framework.compactifiesTo
  chargeQuantizedFor := framework.chargeQuantizedFor
  nonperturbativeStateIn := framework.nonperturbativeStateIn
  carriesCharge := framework.carriesCharge
  protectedMassAt := framework.protectedBPSMassAt
  lowerMassCalculatedAt := framework.rrMassCalculatedAt
  kaluzaKleinModeAt := framework.kaluzaKleinModeAt
  kaluzaKleinMassCalculatedAt := framework.kaluzaKleinMassCalculatedAt
  sameChargeAndMassData := framework.sameChargeAndMassData
  identifiedAsSamePhysicalState := framework.rrAndKaluzaKleinStateIdentified
  supportsCompactifiedOrigin := framework.towerSupportsElevenDimensionalOrigin

def selectedKaluzaKleinTowerModel :
    KaluzaKleinTowerModel
      Description PhysicalSystem State Int MassDatum Compactification Regime :=
  framework.selectedKaluzaKleinTowerContext.modelAt

theorem kaluza_klein_tower_model_retains_witten_semantics :
    framework.selectedKaluzaKleinTowerContext
      |>.SelectedKaluzaKleinTowerSemanticsAt
        framework.selectedKaluzaKleinTowerModel :=
  rfl

/-- Witten's local eleven-to-ten-dimensional data select the shared setup. -/
theorem witten_local_data_realize_selected_compactification_setup
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup) :
    framework.selectedKaluzaKleinTowerContext
      |>.SelectedCompactificationSetupAt
        framework.selectedKaluzaKleinTowerModel :=
  ⟨framework.kaluza_klein_tower_model_retains_witten_semantics,
    localSetup.1, localSetup.2.1, localSetup.2.2.1,
    localSetup.2.2.2.1, localSetup.2.2.2.2⟩

/--
The exact raw Witten route retained by the source-sensitive reduction. The
later coupling-radius calculation and decompactification interpretation are
deliberately absent.
-/
def wittenCompactificationTowerDerivationObtains :
    WittenCompactificationTowerDerivation -> Prop
  | .rrBpsSparseSpectrumAndKaluzaKleinIdentification =>
      framework.RRTowerSetup ∧
        framework.RRSeedExistenceAssumption ∧
          framework.RRChargeQuantizationCalculation ∧
            framework.RRAllChargeTowerExpectation ∧
              framework.RRTowerCalculation ∧
                framework.StrongCouplingSpectrumCalculation ∧
                  framework.StrongCouplingSpectrumInterpretation ∧
                    framework.KaluzaKleinIdentificationLocalSetup ∧
                      framework.KaluzaKleinTowerMatchingCalculation ∧
                        framework.KaluzaKleinStateIdentificationBridge

/-!
The origin-explanation source extends the narrower RR/KK identification
derivation by exactly Witten's further eleven-dimensional-origin
interpretation bridge. The radius/decompactification calculation remains out.
-/
def wittenKaluzaKleinOriginExplanationDerivationObtains :
    WittenKaluzaKleinOriginExplanationDerivation -> Prop
  | .rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation =>
      framework.wittenCompactificationTowerDerivationObtains
          .rrBpsSparseSpectrumAndKaluzaKleinIdentification ∧
        framework.ElevenDimensionalOriginInterpretationBridge

/--
Original arXiv pp. 4-10: derive RR charge provenance, calculate the protected
RR tower, assess its sparse strong-coupling spectrum, match it to the
Kaluza-Klein tower, and apply the state-identification bridge. The later
eleven-dimensional-origin interpretation is not used by this reduction.
-/
theorem witten_source_inputs_realize_compactification_derivational_reduction
    (framework : PaperFramework)
    (rrSetup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (quantizationCalculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation)
    (towerCalculation : framework.RRTowerCalculation)
    (spectrumCalculation : framework.StrongCouplingSpectrumCalculation)
    (spectrumInterpretation : framework.StrongCouplingSpectrumInterpretation)
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectCompactificationTowerDerivationalReductionAt := by
  have quantization := quantizationCalculation rrSetup seed
  have provenance : framework.EstablishedRRChargeProvenance :=
    ⟨rrSetup, seed, quantization, completion seed quantization⟩
  have towerResult := towerCalculation provenance
  have tower : framework.EstablishedRRTower := ⟨provenance, towerResult⟩
  have spectrumResult := spectrumCalculation tower
  have spectrumAssessment := spectrumInterpretation spectrumResult
  have spectrum : framework.EstablishedStrongCouplingSpectrumAssessment :=
    ⟨tower, spectrumResult, spectrumAssessment.1,
      spectrumAssessment.2.1, spectrumAssessment.2.2⟩
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨tower, spectrum, localSetup⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.selected_setup_calculations_and_identification_realize_compactification_derivational_reduction
  · exact
      framework.witten_local_data_realize_selected_compactification_setup
        localSetup
  · intro charge
    have result := towerResult.1 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched

/--
Witten's RR charge provenance, all-charge expectation, protected BPS tower,
sparse-spectrum diagnosis, and state identification realize the shared
reduction while retaining that exact paper-local derivation.
-/
theorem
    witten_source_inputs_realize_source_compactification_derivational_reduction
    (framework : PaperFramework)
    (rrSetup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (quantizationCalculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation)
    (towerCalculation : framework.RRTowerCalculation)
    (spectrumCalculation : framework.StrongCouplingSpectrumCalculation)
    (spectrumInterpretation : framework.StrongCouplingSpectrumInterpretation)
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectSourceCompactificationTowerDerivationalReductionAt
        .rrBpsSparseSpectrumAndKaluzaKleinIdentification
          framework.wittenCompactificationTowerDerivationObtains := by
  have sourceRealized :
      framework.wittenCompactificationTowerDerivationObtains
        .rrBpsSparseSpectrumAndKaluzaKleinIdentification :=
    ⟨rrSetup, seed, quantizationCalculation, completion, towerCalculation,
      spectrumCalculation, spectrumInterpretation, localSetup,
      matchingCalculation, identificationBridge⟩
  have quantization := quantizationCalculation rrSetup seed
  have provenance : framework.EstablishedRRChargeProvenance :=
    ⟨rrSetup, seed, quantization, completion seed quantization⟩
  have towerResult := towerCalculation provenance
  have tower : framework.EstablishedRRTower := ⟨provenance, towerResult⟩
  have spectrumResult := spectrumCalculation tower
  have spectrumAssessment := spectrumInterpretation spectrumResult
  have spectrum : framework.EstablishedStrongCouplingSpectrumAssessment :=
    ⟨tower, spectrumResult, spectrumAssessment.1,
      spectrumAssessment.2.1, spectrumAssessment.2.2⟩
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨tower, spectrum, localSetup⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.source_derivation_and_selected_setup_calculations_and_identification_realize_source_compactification_derivational_reduction
        framework.selectedKaluzaKleinTowerModel
          .rrBpsSparseSpectrumAndKaluzaKleinIdentification
            framework.wittenCompactificationTowerDerivationObtains
              sourceRealized
  · exact
      framework.witten_local_data_realize_selected_compactification_setup
        localSetup
  · intro charge
    have result := towerResult.1 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched

/-!
Original arXiv pp. 4-10: the raw RR-provenance, protected-tower,
sparse-spectrum, matching, identification, and origin-interpretation inputs
make the full shared origin route applicable without a terminal origin result.
-/
theorem witten_source_inputs_make_shared_kaluza_klein_tower_route_applicable
    (framework : PaperFramework)
    (rrSetup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (quantizationCalculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation)
    (towerCalculation : framework.RRTowerCalculation)
    (spectrumCalculation : framework.StrongCouplingSpectrumCalculation)
    (spectrumInterpretation : framework.StrongCouplingSpectrumInterpretation)
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.ElevenDimensionalOriginInterpretationBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.KaluzaKleinTowerRouteApplicableAt
        framework.selectedKaluzaKleinTowerModel := by
  have quantization := quantizationCalculation rrSetup seed
  have provenance : framework.EstablishedRRChargeProvenance :=
    ⟨rrSetup, seed, quantization, completion seed quantization⟩
  have towerResult := towerCalculation provenance
  have tower : framework.EstablishedRRTower := ⟨provenance, towerResult⟩
  have spectrumResult := spectrumCalculation tower
  have spectrumAssessment := spectrumInterpretation spectrumResult
  have spectrum : framework.EstablishedStrongCouplingSpectrumAssessment :=
    ⟨tower, spectrumResult, spectrumAssessment.1,
      spectrumAssessment.2.1, spectrumAssessment.2.2⟩
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨tower, spectrum, localSetup⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
  · exact
      framework.witten_local_data_realize_selected_compactification_setup
        localSetup
  · intro charge
    have result := towerResult.1 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched
  · intro identified
    exact originBridge identified

/-!
The same raw Witten route structurally explains the selected supported
eleven-dimensional origin without consuming an established endpoint or a
compactification reduction.
-/
theorem
    witten_source_inputs_realize_structural_kaluza_klein_tower_origin_explanation
    (framework : PaperFramework)
    (rrSetup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (quantizationCalculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation)
    (towerCalculation : framework.RRTowerCalculation)
    (spectrumCalculation : framework.StrongCouplingSpectrumCalculation)
    (spectrumInterpretation : framework.StrongCouplingSpectrumInterpretation)
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.ElevenDimensionalOriginInterpretationBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.DirectStructuralKaluzaKleinTowerOriginExplanationAt
        framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
      (framework.witten_source_inputs_make_shared_kaluza_klein_tower_route_applicable
        rrSetup seed quantizationCalculation completion towerCalculation
          spectrumCalculation spectrumInterpretation localSetup
            matchingCalculation identificationBridge originBridge)

/-!
The full raw Witten route source-sensitively explains eleven-dimensional
origin while retaining the origin-interpretation step absent from the
narrower RR/KK compactification-reduction source token.
-/
theorem
    witten_source_inputs_realize_source_structural_kaluza_klein_tower_origin_explanation
    (framework : PaperFramework)
    (rrSetup : framework.RRTowerSetup)
    (seed : framework.RRSeedExistenceAssumption)
    (quantizationCalculation : framework.RRChargeQuantizationCalculation)
    (completion : framework.RRAllChargeTowerExpectation)
    (towerCalculation : framework.RRTowerCalculation)
    (spectrumCalculation : framework.StrongCouplingSpectrumCalculation)
    (spectrumInterpretation : framework.StrongCouplingSpectrumInterpretation)
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.ElevenDimensionalOriginInterpretationBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
        framework.selectedKaluzaKleinTowerModel
        .rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation
        framework.wittenKaluzaKleinOriginExplanationDerivationObtains := by
  have sourceRealized :
      framework.wittenKaluzaKleinOriginExplanationDerivationObtains
        .rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation :=
    ⟨⟨rrSetup, seed, quantizationCalculation, completion, towerCalculation,
        spectrumCalculation, spectrumInterpretation, localSetup,
        matchingCalculation, identificationBridge⟩,
      originBridge⟩
  exact
    framework.selectedKaluzaKleinTowerContext
      |>.source_derivation_and_applicable_route_realize_source_structural_kaluza_klein_tower_origin_explanation
        framework.selectedKaluzaKleinTowerModel
        .rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation
        framework.wittenKaluzaKleinOriginExplanationDerivationObtains
        sourceRealized
        (framework.witten_source_inputs_make_shared_kaluza_klein_tower_route_applicable
          rrSetup seed quantizationCalculation completion towerCalculation
            spectrumCalculation spectrumInterpretation localSetup
              matchingCalculation identificationBridge originBridge)

def selectedKaluzaKleinTowerInterpretation :
    KaluzaKleinTowerInterpretation
      Theory World Description PhysicalSystem State Int MassDatum
        Compactification Regime where
  theoryUsesKaluzaKleinTowerModel := fun theory model =>
    theory = .elevenDimensionalStrongCouplingDescription ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.theoryUsesSelectedTower theory
  kaluzaKleinTowerModelRepresentsWorld := fun model world =>
    world = .selectedTypeIIASystem ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedTowerRepresentsWorld world
  theoryClaim := fun theory model claim =>
    theory = .elevenDimensionalStrongCouplingDescription ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedKaluzaKleinTowerContext.SharedClaimHoldsAt
          model claim
  physicalClaim := fun world model claim =>
    world = .selectedTypeIIASystem ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedKaluzaKleinTowerContext.SharedClaimHoldsAt
          model claim

theorem witten_routes_make_shared_kaluza_klein_tower_route_applicable
    (origin : framework.SupportedElevenDimensionalTowerOrigin) :
    framework.selectedKaluzaKleinTowerContext
      |>.KaluzaKleinTowerRouteApplicableAt
        framework.selectedKaluzaKleinTowerModel := by
  rcases origin with ⟨setup, towerResult, originSupport⟩
  have tower := setup.1
  have localSetup := setup.2.2
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
  · exact
      framework.witten_local_data_realize_selected_compactification_setup
        localSetup
  · intro charge
    have result := tower.2.1 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := towerResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (towerResult charge).2.2.2.1
  · intro _setup _protectedTower _kaluzaKleinTower _matched
    exact fun charge => (towerResult charge).2.2.2.2
  · intro _identified
    exact originSupport

theorem witten_routes_establish_shared_kaluza_klein_tower_origin_evidence
    (origin : framework.SupportedElevenDimensionalTowerOrigin) :
    framework.selectedKaluzaKleinTowerContext
      |>.EstablishedKaluzaKleinTowerOriginEvidenceAt
        framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.applicable_route_establishes_kaluza_klein_tower_origin_evidence
      (framework.witten_routes_make_shared_kaluza_klein_tower_route_applicable
        origin)

/--
Witten's selected Kaluza-Klein identification realizes the scoped
derivational relation from the compactified eleven-dimensional description to
the identified Type IIA protected tower. The broader strong-coupling origin
interpretation remains separate.
-/
theorem
    witten_tower_origin_realizes_compactification_derivational_reduction
    (origin : framework.SupportedElevenDimensionalTowerOrigin) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectCompactificationTowerDerivationalReductionAt :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_realizes_compactification_derivational_reduction
      (framework.witten_routes_establish_shared_kaluza_klein_tower_origin_evidence
        origin)

theorem witten_routes_exhibit_nonvacuous_shared_kaluza_klein_tower_origin
    (origin : framework.SupportedElevenDimensionalTowerOrigin) :
    framework.selectedKaluzaKleinTowerModel
      |>.NonvacuousKaluzaKleinTowerOriginEvidenceAt :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_exhibits_nonvacuous_kaluza_klein_tower_origin
      (framework.witten_routes_establish_shared_kaluza_klein_tower_origin_evidence
        origin)

theorem kaluza_klein_tower_model_inputs_establish_theory_model_grounding
    (localSetup : framework.KaluzaKleinIdentificationLocalSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedKaluzaKleinTowerContext
      |>.TheoryModelGroundingAt
        framework.selectedKaluzaKleinTowerInterpretation
          .elevenDimensionalStrongCouplingDescription .selectedTypeIIASystem
            framework.selectedKaluzaKleinTowerModel := by
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedKaluzaKleinTowerInterpretation
  · exact
      framework.witten_local_data_realize_selected_compactification_setup
        localSetup
  · exact ⟨rfl, rfl, grounding.1⟩
  · exact ⟨rfl, rfl, grounding.2⟩
  · intro claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem witten_routes_establish_grounded_shared_kaluza_klein_tower_evidence
    (origin : framework.SupportedElevenDimensionalTowerOrigin)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedKaluzaKleinTowerContext
      |>.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
        framework.selectedKaluzaKleinTowerInterpretation
          .elevenDimensionalStrongCouplingDescription .selectedTypeIIASystem
            framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_and_grounding_establish_grounded_result
      framework.selectedKaluzaKleinTowerInterpretation
        (framework.witten_routes_establish_shared_kaluza_klein_tower_origin_evidence
          origin)
        (framework.kaluza_klein_tower_model_inputs_establish_theory_model_grounding
          origin.1.2.2 grounding)

theorem grounded_witten_tower_evidence_transfers_every_shared_claim
    (grounded :
      framework.selectedKaluzaKleinTowerContext
        |>.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
          framework.selectedKaluzaKleinTowerInterpretation
            .elevenDimensionalStrongCouplingDescription .selectedTypeIIASystem
              framework.selectedKaluzaKleinTowerModel) :
    ∀ claim,
      (framework.selectedKaluzaKleinTowerContext.toTheoryModelContext
          framework.selectedKaluzaKleinTowerInterpretation).theoryEntails
            (KaluzaKleinTowerContext.kaluzaKleinTowerTheoryAt
              .elevenDimensionalStrongCouplingDescription
              framework.selectedKaluzaKleinTowerModel) claim () ∧
        (framework.selectedKaluzaKleinTowerContext.toTheoryModelContext
          framework.selectedKaluzaKleinTowerInterpretation).trueIn
            (KaluzaKleinTowerContext.kaluzaKleinTowerWorldAt
              .selectedTypeIIASystem
              framework.selectedKaluzaKleinTowerModel) claim () :=
  framework.selectedKaluzaKleinTowerContext
    |>.grounded_tower_origin_evidence_transfers_all_claims_to_theory_and_world
      framework.selectedKaluzaKleinTowerInterpretation grounded

end PaperFramework

end PhysicsLogic.Papers.WittenStringDynamics1995
