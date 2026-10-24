import PhysicsLogic.Framework.BoundaryMajoranaMode
import PhysicsLogic.Framework.ParityResolvedFractionalJosephsonResponse
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Kitaev's Majorana-Wire Paper

This module parses the logical organization of A. Kitaev,
*Unpaired Majorana fermions in quantum wires* (original arXiv v1, 2000;
published 2001).

The diagonalization, boundary-root analysis, finite-size tunneling estimate,
adiabatic phase calculation, loop reconnection argument, Pfaffian
factorization, weak-pairing reduction, and Josephson response calculation
remain explicit proposition-valued inputs. Lean checks their consequences
without promoting the paper's speculative material-realization proposals to
established results.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Kitaev2001

open PhysicsLogic.Framework

universe u

inductive Phase where
  | trivial
  | majorana
deriving DecidableEq, Repr

inductive Boundary where
  | left
  | right
deriving DecidableEq, Repr

inductive FermionParity where
  | even
  | odd
deriving DecidableEq, Repr

inductive MajoranaNumber where
  | positive
  | negative
deriving DecidableEq, Repr

/-- Typed token for Kitaev's open-chain boundary-root derivation. -/
inductive KitaevBoundaryMajoranaDerivation where
  | gappedOpenChainBoundaryRootsAndUnpairedEndMode
deriving DecidableEq, Repr

/-- Typed token for Kitaev's finite-wire parity-cycle Josephson derivation. -/
inductive KitaevFractionalJosephsonDerivation where
  | finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch
deriving DecidableEq, Repr

inductive Period where
  | twoPi
  | fourPi
deriving DecidableEq, Repr

structure KitaevTypes where
  Chain : Type u
  Hamiltonian : Type u
  Mode : Type u
  State : Type u
  Matrix : Type u
  Momentum : Type u
  Cycle : Type u
  Junction : Type u
  Perturbation : Type u
  Coupling : Type u

/--
Paper-local scalar readout for the formula spine that does not require a
noncommutative operator algebra inside this file. The Hamiltonian
diagonalization, operator identities, and boundary-mode construction remain
imported calculations; this readout retains the printed bulk spectrum,
boundary roots, finite-size scaling, phase-cycle signs, loop parity, endpoint
Pfaffian, and weak-pairing parity formulas as propositions over selected
values.
-/
structure MajoranaWireScalarFormulaReadout (T : KitaevTypes) where
  trivialHamiltonian : T.Hamiltonian
  majoranaHamiltonian : T.Hamiltonian
  normalHamiltonian : T.Hamiltonian
  weaklyPairedHamiltonian : T.Hamiltonian
  quadraticMatrix : T.Matrix
  momentumZero : T.Momentum
  momentumPi : T.Momentum
  hoppingValueAt : T.Hamiltonian -> Real
  chemicalPotentialValueAt : T.Hamiltonian -> Real
  pairingMagnitudeValueAt : T.Hamiltonian -> Real
  positiveBulkEnergyValueAt : T.Hamiltonian -> Real -> Real
  negativeBulkEnergyValueAt : T.Hamiltonian -> Real -> Real
  boundaryDiscriminantSquareRootValueAt : T.Hamiltonian -> Complex
  boundaryRootPlusValueAt : T.Hamiltonian -> Complex
  boundaryRootMinusValueAt : T.Hamiltonian -> Complex
  chainLengthValue : Real
  localizationLengthValue : Real
  tunnelingAmplitudeValue : Real
  energySplittingValue : Real
  evenCycleEigenvalue : Complex
  oddCycleEigenvalue : Complex
  majoranaSignValueAt : T.Hamiltonian -> Int
  firstLoopParityValue : Int
  secondLoopParityValue : Int
  combinedLoopParityValue : Int
  pfaffianSignValueAt : T.Matrix -> T.Momentum -> Int
  negativeEigenvalueCountValueAt : T.Momentum -> Int

namespace MajoranaWireScalarFormulaReadout

variable {T : KitaevTypes}

/-- Positive length scales and the selected positive-w, nonzero-pairing
orientation used for the paper's displayed Majorana branch. -/
def FormulaDomainAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  0 < readout.chainLengthValue /\
    0 < readout.localizationLengthValue /\
      0 < readout.hoppingValueAt readout.majoranaHamiltonian /\
        0 <= readout.pairingMagnitudeValueAt readout.trivialHamiltonian /\
          0 < readout.pairingMagnitudeValueAt readout.majoranaHamiltonian

/-- The radicand in author TeX lines 358-361. -/
def BulkSpectrumRadicandValueAt
    (readout : MajoranaWireScalarFormulaReadout T)
    (hamiltonian : T.Hamiltonian) (momentum : Real) : Real :=
  (2 * readout.hoppingValueAt hamiltonian * Real.cos momentum +
      readout.chemicalPotentialValueAt hamiltonian) ^ 2 +
    4 * readout.pairingMagnitudeValueAt hamiltonian ^ 2 *
      Real.sin momentum ^ 2

/--
Author TeX lines 358-361: the two bulk-energy branches are the opposite
square roots of the printed radicand on -pi <= q <= pi.
-/
def EquationNineBulkSpectrumAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  (forall momentum,
      -Real.pi <= momentum -> momentum <= Real.pi ->
        0 <= readout.BulkSpectrumRadicandValueAt
            readout.trivialHamiltonian momentum /\
          readout.positiveBulkEnergyValueAt
              readout.trivialHamiltonian momentum =
            Real.sqrt
              (readout.BulkSpectrumRadicandValueAt
                readout.trivialHamiltonian momentum) /\
            readout.negativeBulkEnergyValueAt
                readout.trivialHamiltonian momentum =
              -Real.sqrt
                (readout.BulkSpectrumRadicandValueAt
                  readout.trivialHamiltonian momentum)) /\
    (forall momentum,
      -Real.pi <= momentum -> momentum <= Real.pi ->
        0 <= readout.BulkSpectrumRadicandValueAt
            readout.majoranaHamiltonian momentum /\
          readout.positiveBulkEnergyValueAt
              readout.majoranaHamiltonian momentum =
            Real.sqrt
              (readout.BulkSpectrumRadicandValueAt
                readout.majoranaHamiltonian momentum) /\
            readout.negativeBulkEnergyValueAt
                readout.majoranaHamiltonian momentum =
              -Real.sqrt
                (readout.BulkSpectrumRadicandValueAt
                  readout.majoranaHamiltonian momentum))

/-- The discriminant inside author TeX equation (10). -/
def BoundaryRootDiscriminantValueAt
    (readout : MajoranaWireScalarFormulaReadout T)
    (hamiltonian : T.Hamiltonian) : Real :=
  readout.chemicalPotentialValueAt hamiltonian ^ 2 -
      4 * readout.hoppingValueAt hamiltonian ^ 2 +
    4 * readout.pairingMagnitudeValueAt hamiltonian ^ 2

/--
Author TeX lines 375-383, equation (10): the two boundary roots retain the
printed complex square-root formula.
-/
def EquationTenBoundaryRootsAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  (forall hamiltonian,
      hamiltonian = readout.trivialHamiltonian \/
        hamiltonian = readout.majoranaHamiltonian ->
      2 * (readout.hoppingValueAt hamiltonian +
          readout.pairingMagnitudeValueAt hamiltonian) != 0 /\
        readout.boundaryDiscriminantSquareRootValueAt hamiltonian ^ 2 =
          ((readout.BoundaryRootDiscriminantValueAt hamiltonian : Real) :
            Complex) /\
          readout.boundaryRootPlusValueAt hamiltonian =
            (((-readout.chemicalPotentialValueAt hamiltonian : Real) :
                Complex) +
              readout.boundaryDiscriminantSquareRootValueAt hamiltonian) /
              ((2 * (readout.hoppingValueAt hamiltonian +
                readout.pairingMagnitudeValueAt hamiltonian) : Real) :
                  Complex) /\
            readout.boundaryRootMinusValueAt hamiltonian =
              (((-readout.chemicalPotentialValueAt hamiltonian : Real) :
                  Complex) -
                readout.boundaryDiscriminantSquareRootValueAt hamiltonian) /
                ((2 * (readout.hoppingValueAt hamiltonian +
                  readout.pairingMagnitudeValueAt hamiltonian) : Real) :
                    Complex))

/--
Author TeX lines 363-400: the trivial domain has one root inside and one
outside the unit disk, while the selected positive-w Majorana domain has both
roots inside and nonzero pairing. Squared norms retain the printed |x|
inequalities without choosing a square-root branch for the modulus.
-/
def BoundaryRootPhaseDomainsAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  2 * abs (readout.hoppingValueAt readout.trivialHamiltonian) <
      abs (readout.chemicalPotentialValueAt readout.trivialHamiltonian) /\
    ((1 < Complex.normSq
          (readout.boundaryRootPlusValueAt readout.trivialHamiltonian) /\
        Complex.normSq
            (readout.boundaryRootMinusValueAt readout.trivialHamiltonian) <
          1) \/
      (Complex.normSq
            (readout.boundaryRootPlusValueAt readout.trivialHamiltonian) <
          1 /\
        1 < Complex.normSq
          (readout.boundaryRootMinusValueAt readout.trivialHamiltonian))) /\
      2 * readout.hoppingValueAt readout.majoranaHamiltonian >
        abs (readout.chemicalPotentialValueAt readout.majoranaHamiltonian) /\
        readout.pairingMagnitudeValueAt readout.majoranaHamiltonian != 0 /\
          Complex.normSq
              (readout.boundaryRootPlusValueAt readout.majoranaHamiltonian) <
            1 /\
            Complex.normSq
                (readout.boundaryRootMinusValueAt
                  readout.majoranaHamiltonian) < 1

def BoundarySourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationNineBulkSpectrumAt /\
      readout.EquationTenBoundaryRootsAt /\
        readout.BoundaryRootPhaseDomainsAt

/--
Author TeX lines 403-423, equation (11): finite end-mode tunneling is
proportional to exp(-L/l0), and the ground-state energy splitting equals t.
-/
def EquationElevenFiniteTunnelingAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  exists prefactor : Real,
    prefactor != 0 /\
      readout.tunnelingAmplitudeValue =
        prefactor * Real.exp
          (-readout.chainLengthValue / readout.localizationLengthValue) /\
        readout.energySplittingValue = readout.tunnelingAmplitudeValue

def FiniteSizeSourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationElevenFiniteTunnelingAt

/--
Author TeX lines 425-439, equation (12): a 2pi phase cycle flips Majorana
signs and acts with opposite eigenvalues on the even and odd ground states.
-/
def EquationTwelvePhaseCycleAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.evenCycleEigenvalue = 1 /\
    readout.oddCycleEigenvalue = -1

def PhaseCycleSourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwelvePhaseCycleAt

/-- Author TeX lines 466-470, equation (13). -/
def EquationThirteenLoopParityAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.combinedLoopParityValue =
    readout.majoranaSignValueAt readout.majoranaHamiltonian *
      readout.firstLoopParityValue * readout.secondLoopParityValue

def LoopSourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThirteenLoopParityAt

/-- Every sign entering equations (20)-(21) is a physical +1 or -1 sign. -/
def SignDomainAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  (forall hamiltonian,
      readout.majoranaSignValueAt hamiltonian = 1 \/
        readout.majoranaSignValueAt hamiltonian = -1) /\
    (forall momentum,
      readout.pfaffianSignValueAt readout.quadraticMatrix momentum = 1 \/
        readout.pfaffianSignValueAt readout.quadraticMatrix momentum = -1)

/-- Author TeX lines 641-652, equation (20). -/
def EquationTwentyEndpointPfaffianAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.majoranaSignValueAt readout.majoranaHamiltonian =
    readout.pfaffianSignValueAt
        readout.quadraticMatrix readout.momentumZero *
      readout.pfaffianSignValueAt
        readout.quadraticMatrix readout.momentumPi

def PfaffianSourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.SignDomainAt /\
      readout.EquationTwentyEndpointPfaffianAt

/-- Parity sign represented without giving an integer exponent to -1. -/
def paritySignFromDifference (difference : Int) : Int :=
  if difference % 2 = 0 then 1 else -1

/-- Author TeX lines 670-679, equation (21). -/
def EquationTwentyOneWeakPairingAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.majoranaSignValueAt readout.weaklyPairedHamiltonian =
    paritySignFromDifference
      (readout.negativeEigenvalueCountValueAt readout.momentumPi -
        readout.negativeEigenvalueCountValueAt readout.momentumZero)

def WeakPairingSourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.SignDomainAt /\
      readout.EquationTwentyOneWeakPairingAt

def SourceFormulaAt
    (readout : MajoranaWireScalarFormulaReadout T) : Prop :=
  readout.BoundarySourceFormulaAt /\
    readout.FiniteSizeSourceFormulaAt /\
      readout.PhaseCycleSourceFormulaAt /\
        readout.LoopSourceFormulaAt /\
          readout.PfaffianSourceFormulaAt /\
            readout.WeakPairingSourceFormulaAt

theorem majorana_phase_roots_are_inside_unit_disk
    (readout : MajoranaWireScalarFormulaReadout T)
    (formulas : readout.BoundarySourceFormulaAt) :
    Complex.normSq
        (readout.boundaryRootPlusValueAt readout.majoranaHamiltonian) < 1 /\
      Complex.normSq
          (readout.boundaryRootMinusValueAt readout.majoranaHamiltonian) <
        1 := by
  rcases formulas with
    ⟨_domain, _spectrum, _roots, _trivialDomain, _trivialRoots,
      _majoranaDomain, _nonzeroPairing, plusInside, minusInside⟩
  exact ⟨plusInside, minusInside⟩

theorem opposite_endpoint_pfaffian_signs_force_negative_majorana_sign
    (readout : MajoranaWireScalarFormulaReadout T)
    (formula : readout.EquationTwentyEndpointPfaffianAt)
    (zeroSign :
      readout.pfaffianSignValueAt
          readout.quadraticMatrix readout.momentumZero = 1)
    (piSign :
      readout.pfaffianSignValueAt
          readout.quadraticMatrix readout.momentumPi = -1) :
    readout.majoranaSignValueAt readout.majoranaHamiltonian = -1 := by
  rw [formula, zeroSign, piSign]
  norm_num

theorem odd_weak_pairing_count_difference_forces_negative_sign
    (readout : MajoranaWireScalarFormulaReadout T)
    (formula : readout.EquationTwentyOneWeakPairingAt)
    (oddDifference :
      (readout.negativeEigenvalueCountValueAt readout.momentumPi -
        readout.negativeEigenvalueCountValueAt readout.momentumZero) % 2 = 1) :
    readout.majoranaSignValueAt readout.weaklyPairedHamiltonian = -1 := by
  rw [formula, paritySignFromDifference, oddDifference]
  norm_num

namespace Countermodels

def scalarFormulaTestTypes : KitaevTypes where
  Chain := Unit
  Hamiltonian := Unit
  Mode := Unit
  State := Unit
  Matrix := Unit
  Momentum := Unit
  Cycle := Unit
  Junction := Unit
  Perturbation := Unit
  Coupling := Unit

noncomputable def wrongNamedScalarFormulaReadout :
    MajoranaWireScalarFormulaReadout scalarFormulaTestTypes where
  trivialHamiltonian := ()
  majoranaHamiltonian := ()
  normalHamiltonian := ()
  weaklyPairedHamiltonian := ()
  quadraticMatrix := ()
  momentumZero := ()
  momentumPi := ()
  hoppingValueAt := fun _ => 1
  chemicalPotentialValueAt := fun _ => 0
  pairingMagnitudeValueAt := fun _ => 1
  positiveBulkEnergyValueAt := fun _ _ => 0
  negativeBulkEnergyValueAt := fun _ _ => 0
  boundaryDiscriminantSquareRootValueAt := fun _ => 0
  boundaryRootPlusValueAt := fun _ => 0
  boundaryRootMinusValueAt := fun _ => 0
  chainLengthValue := 1
  localizationLengthValue := 1
  tunnelingAmplitudeValue := 0
  energySplittingValue := 0
  evenCycleEigenvalue := 1
  oddCycleEigenvalue := -1
  majoranaSignValueAt := fun _ => 1
  firstLoopParityValue := 1
  secondLoopParityValue := 1
  combinedLoopParityValue := 1
  pfaffianSignValueAt := fun _ _ => 1
  negativeEigenvalueCountValueAt := fun _ => 0

def NamedMajoranaWireScalarOutputAt
    (readout : MajoranaWireScalarFormulaReadout scalarFormulaTestTypes) :
    Prop :=
  0 < readout.chainLengthValue ∧
    0 < readout.localizationLengthValue ∧
      0 < readout.hoppingValueAt readout.majoranaHamiltonian ∧
        0 < readout.pairingMagnitudeValueAt readout.majoranaHamiltonian

theorem named_majorana_wire_output_does_not_supply_printed_scalar_formulas :
    NamedMajoranaWireScalarOutputAt wrongNamedScalarFormulaReadout /\
      Not wrongNamedScalarFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedMajoranaWireScalarOutputAt,
      wrongNamedScalarFormulaReadout]
  · intro formulas
    have lower : -Real.pi <= (0 : Real) := by
      linarith [Real.pi_pos]
    have upper : (0 : Real) <= Real.pi := by
      linarith [Real.pi_pos]
    have spectrum := formulas.1.2.1.1 0 lower upper
    have positive := spectrum.2.1
    norm_num [BulkSpectrumRadicandValueAt,
      wrongNamedScalarFormulaReadout] at positive

end Countermodels

end MajoranaWireScalarFormulaReadout

/--
Paper-local physical vocabulary. The structure contains selected physical
data and proposition-valued relations, but no proofs of calculations or
desired conclusions.
-/
structure MajoranaWireFramework (T : KitaevTypes) where
  infiniteToyChain : T.Chain
  finiteToyChain : T.Chain
  generalOpenChain : T.Chain
  periodicChain : T.Chain

  trivialHamiltonian : T.Hamiltonian
  specialPointHamiltonian : T.Hamiltonian
  generalMajoranaHamiltonian : T.Hamiltonian
  normalHamiltonian : T.Hamiltonian
  weaklyPairedHamiltonian : T.Hamiltonian

  leftMode : T.Mode
  rightMode : T.Mode
  evenState : T.State
  oddState : T.State
  quadraticMatrix : T.Matrix
  momentumZero : T.Momentum
  momentumPi : T.Momentum
  superconductingPhaseCycle : T.Cycle
  wireJunction : T.Junction
  smallInteraction : T.Perturbation
  endModeCoupling : T.Coupling
  scalarFormulaReadout : MajoranaWireScalarFormulaReadout T

  chainCarriesHamiltonian : T.Chain → T.Hamiltonian → Prop
  chainInfinite : T.Chain → Prop
  chainFiniteAndLong : T.Chain → Prop
  translationallyInvariant : T.Hamiltonian → Prop
  shortRange : T.Hamiltonian → Prop
  quadraticHamiltonian : T.Hamiltonian → T.Matrix → Prop
  matrixNondegenerate : T.Matrix → Prop
  superconducting : T.Hamiltonian → Prop
  bulkSpectrumGapped : T.Hamiltonian → Prop
  normalSpectrumGapless : T.Hamiltonian → Prop

  trivialSpecialPoint : T.Hamiltonian → Prop
  majoranaSpecialPoint : T.Hamiltonian → Prop
  onSiteMajoranasPaired : T.Hamiltonian → Prop
  interSiteMajoranasPaired : T.Hamiltonian → Prop
  modeLocalizedAt : T.Mode → Boundary → T.Chain → Prop
  modeAbsentFor : T.Hamiltonian → Boundary → T.Chain → Prop
  modeUnpairedIn : T.Mode → T.Hamiltonian → Prop
  modeSolvesBoundaryEquation :
    T.Mode → Boundary → T.Hamiltonian → T.Chain → Prop
  modeAtZeroEnergyFor :
    T.Mode → T.Hamiltonian → T.Chain → Prop
  modeSelfConjugate : T.Mode → Prop
  stateGroundStateOf : T.State → T.Hamiltonian → Prop
  statesOrthogonal : T.State → T.State → Prop
  stateHasParity : T.State → FermionParity → Prop
  exactGroundStateDegeneracy : T.Hamiltonian → T.Chain → Prop

  hamiltonianInPhase : T.Hamiltonian → Phase → Prop
  boundaryRootConditionsSolvedFor :
    T.Hamiltonian → T.Chain → Prop
  boundarySeparatesPhases :
    Boundary → T.Hamiltonian → T.Hamiltonian → T.Chain → Prop
  sameBulkAlgebraAfterMajoranaShift :
    T.Hamiltonian → T.Hamiltonian → Prop
  physicallyEquivalentBoundaryPhase :
    T.Hamiltonian → T.Hamiltonian → Prop

  effectiveEndModeCoupling :
    T.Hamiltonian → T.Mode → T.Mode → T.Coupling → Prop
  couplingExponentiallySmallInChainLength :
    T.Coupling → T.Chain → Prop
  groundStateEnergyDifferenceGivenBy :
    T.State → T.State → T.Coupling → Prop
  perturbationSmallAndParityPreserving :
    T.Perturbation → Prop
  finiteSizeResultStableUnder :
    T.Hamiltonian → T.Perturbation → Prop

  phaseCycleChangesMajoranaSigns :
    T.Cycle → T.Hamiltonian → Prop
  phaseCycleReturnsPhysicalHamiltonian :
    T.Cycle → T.Hamiltonian → Prop
  phaseCycleAdiabaticForGroundSector :
    T.Cycle → T.Hamiltonian → Prop
  cycleActsWithParitySignOn :
    T.Cycle → T.State → FermionParity → Prop
  cycleTransfersElectronBetweenEnds :
    T.Cycle → T.Chain → Prop

  selectedMajoranaNumber :
    T.Hamiltonian → MajoranaNumber
  stackedHamiltonian :
    T.Hamiltonian → T.Hamiltonian → T.Hamiltonian
  majoranaNumberMultipliesUnderStacking :
    T.Hamiltonian → T.Hamiltonian → Prop
  closedChainGroundStateUnique : T.Chain → Prop
  loopGroundParity : T.Chain → FermionParity
  loopReconnectionParityRelation :
    T.Hamiltonian → T.Chain → Prop
  loopParityDiagnosesMajoranaNumber :
    T.Hamiltonian → T.Chain → Prop

  groundParityEqualsPfaffianSign :
    T.Hamiltonian → T.Matrix → Prop
  endpointPfaffianSignsDetermineMajoranaNumber :
    T.Hamiltonian → T.Matrix → T.Momentum → T.Momentum → Prop
  nonEndpointMomentumFactorsPositive :
    T.Hamiltonian → T.Matrix → Prop

  pairingWeakAtEndpoints :
    T.Hamiltonian → T.Momentum → T.Momentum → Prop
  oddFermiPointParityOnHalfBrillouinZone :
    T.Hamiltonian → Prop
  weakPairingReductionGivesNegativeMajoranaNumber :
    T.Hamiltonian → T.Hamiltonian → Prop
  perturbationOpensSuperconductingGap :
    T.Hamiltonian → T.Hamiltonian → Prop

  junctionUsesMajoranaWire :
    T.Junction → T.Chain → Prop
  transportedQuasiparticleRemainsLocalized :
    T.Junction → Prop
  parityBranchSwitchesAfterTwoPi :
    T.Junction → Prop
  parityBranchReturnsAfterFourPi :
    T.Junction → FermionParity → Prop
  fixedParityJosephsonCurrentNotPeriodicUnder :
    T.Junction → Period → Prop
  josephsonCurrentHasPeriod : T.Junction → Period → Prop
  josephsonEnergyHasPeriod : T.Junction → Period → Prop
  josephsonEnergyTwoValued : T.Junction → Prop
  avoidedCrossingSetByEndTunneling :
    T.Junction → T.Coupling → Prop
  fractionalJosephsonEffectAt : T.Junction → Prop
  physicalRealizationEstablished : T.Junction → Prop
  quantumGateFaultToleranceEstablished : T.Junction → Prop

namespace MajoranaWireFramework

variable {T : KitaevTypes}

/--
The scalar readout is attached to the exact Hamiltonians, matrix, and endpoint
momenta selected by this paper-local framework.
-/
def ScalarFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : MajoranaWireFramework T) : Prop :=
  let readout := framework.scalarFormulaReadout
  readout.trivialHamiltonian = framework.trivialHamiltonian /\
    readout.majoranaHamiltonian = framework.generalMajoranaHamiltonian /\
      readout.normalHamiltonian = framework.normalHamiltonian /\
        readout.weaklyPairedHamiltonian = framework.weaklyPairedHamiltonian /\
          readout.quadraticMatrix = framework.quadraticMatrix /\
            readout.momentumZero = framework.momentumZero /\
              readout.momentumPi = framework.momentumPi

def SelectedBoundaryFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.BoundarySourceFormulaAt

def SelectedFiniteSizeFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.FiniteSizeSourceFormulaAt

def SelectedPhaseCycleFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.PhaseCycleSourceFormulaAt

def SelectedLoopFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.LoopSourceFormulaAt

def SelectedPfaffianFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.PfaffianSourceFormulaAt

def SelectedWeakPairingFormulaPackageAt
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ScalarFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalarFormulaReadout.WeakPairingSourceFormulaAt

def MajoranaBoundaryCriterionAt
    (framework : MajoranaWireFramework T)
    (hamiltonian : T.Hamiltonian) (chain : T.Chain) : Prop :=
  framework.selectedMajoranaNumber hamiltonian = .negative ↔
    framework.modeLocalizedAt framework.leftMode .left chain ∧
      framework.modeLocalizedAt framework.rightMode .right chain ∧
        framework.modeUnpairedIn framework.leftMode hamiltonian ∧
          framework.modeUnpairedIn framework.rightMode hamiltonian

def ExactSpecialPointSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.chainCarriesHamiltonian
      framework.finiteToyChain framework.specialPointHamiltonian ∧
    framework.majoranaSpecialPoint framework.specialPointHamiltonian

def ExactSpecialPointCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ExactSpecialPointSetup →
    framework.interSiteMajoranasPaired framework.specialPointHamiltonian ∧
      framework.modeUnpairedIn
          framework.leftMode framework.specialPointHamiltonian ∧
        framework.modeUnpairedIn
            framework.rightMode framework.specialPointHamiltonian ∧
          framework.modeLocalizedAt
              framework.leftMode .left framework.finiteToyChain ∧
            framework.modeLocalizedAt
                framework.rightMode .right framework.finiteToyChain ∧
              framework.stateGroundStateOf
                  framework.evenState framework.specialPointHamiltonian ∧
                framework.stateGroundStateOf
                    framework.oddState framework.specialPointHamiltonian ∧
                  framework.statesOrthogonal
                      framework.evenState framework.oddState ∧
                    framework.stateHasParity
                        framework.evenState .even ∧
                      framework.stateHasParity framework.oddState .odd ∧
                        framework.exactGroundStateDegeneracy
                          framework.specialPointHamiltonian
                            framework.finiteToyChain

def ExactSpecialPointResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ExactSpecialPointSetup ∧
    framework.interSiteMajoranasPaired framework.specialPointHamiltonian ∧
      framework.modeUnpairedIn
          framework.leftMode framework.specialPointHamiltonian ∧
        framework.modeUnpairedIn
            framework.rightMode framework.specialPointHamiltonian ∧
          framework.modeLocalizedAt
              framework.leftMode .left framework.finiteToyChain ∧
            framework.modeLocalizedAt
                framework.rightMode .right framework.finiteToyChain ∧
              framework.stateGroundStateOf
                  framework.evenState framework.specialPointHamiltonian ∧
                framework.stateGroundStateOf
                    framework.oddState framework.specialPointHamiltonian ∧
                  framework.statesOrthogonal
                      framework.evenState framework.oddState ∧
                    framework.stateHasParity
                        framework.evenState .even ∧
                      framework.stateHasParity framework.oddState .odd ∧
                        framework.exactGroundStateDegeneracy
                          framework.specialPointHamiltonian
                            framework.finiteToyChain

theorem exact_special_point_has_parity_distinguished_boundary_doublet
    (framework : MajoranaWireFramework T)
    (setup : framework.ExactSpecialPointSetup)
    (calculation : framework.ExactSpecialPointCalculation) :
    framework.ExactSpecialPointResult :=
  ⟨setup, calculation setup⟩

def BoundaryPhaseSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.chainInfinite framework.generalOpenChain ∧
    framework.chainCarriesHamiltonian
        framework.generalOpenChain framework.trivialHamiltonian ∧
      framework.chainCarriesHamiltonian
          framework.generalOpenChain framework.generalMajoranaHamiltonian ∧
        framework.superconducting framework.generalMajoranaHamiltonian ∧
        framework.hamiltonianInPhase framework.trivialHamiltonian .trivial ∧
          framework.hamiltonianInPhase
              framework.generalMajoranaHamiltonian .majorana ∧
            framework.bulkSpectrumGapped framework.trivialHamiltonian ∧
              framework.bulkSpectrumGapped
                  framework.generalMajoranaHamiltonian ∧
                framework.boundarySeparatesPhases
                  .left framework.generalMajoranaHamiltonian
                    framework.trivialHamiltonian framework.generalOpenChain

def BoundaryModeCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.BoundaryPhaseSetup →
    framework.boundaryRootConditionsSolvedFor
        framework.trivialHamiltonian framework.generalOpenChain ∧
      framework.boundaryRootConditionsSolvedFor
          framework.generalMajoranaHamiltonian framework.generalOpenChain ∧
        framework.modeAbsentFor
            framework.trivialHamiltonian .left framework.generalOpenChain ∧
          framework.modeAbsentFor
              framework.trivialHamiltonian .right framework.generalOpenChain ∧
            framework.modeSolvesBoundaryEquation
                framework.leftMode .left
                  framework.generalMajoranaHamiltonian
                    framework.generalOpenChain ∧
              framework.modeAtZeroEnergyFor
                  framework.leftMode framework.generalMajoranaHamiltonian
                    framework.generalOpenChain ∧
                framework.modeSelfConjugate framework.leftMode ∧
                  framework.modeLocalizedAt
                      framework.leftMode .left framework.generalOpenChain ∧
                    framework.modeLocalizedAt
                        framework.rightMode .right framework.generalOpenChain ∧
                      framework.modeUnpairedIn
                          framework.leftMode
                            framework.generalMajoranaHamiltonian ∧
                        framework.modeUnpairedIn
                            framework.rightMode
                              framework.generalMajoranaHamiltonian ∧
                          framework.sameBulkAlgebraAfterMajoranaShift
                            framework.trivialHamiltonian
                              framework.generalMajoranaHamiltonian ∧
                            ¬framework.physicallyEquivalentBoundaryPhase
                              framework.trivialHamiltonian
                                framework.generalMajoranaHamiltonian ∧
                              framework.SelectedBoundaryFormulaPackageAt

def BoundaryPhaseResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.BoundaryPhaseSetup ∧
    framework.boundaryRootConditionsSolvedFor
        framework.trivialHamiltonian framework.generalOpenChain ∧
      framework.boundaryRootConditionsSolvedFor
          framework.generalMajoranaHamiltonian framework.generalOpenChain ∧
        framework.modeAbsentFor
            framework.trivialHamiltonian .left framework.generalOpenChain ∧
          framework.modeAbsentFor
              framework.trivialHamiltonian .right framework.generalOpenChain ∧
            framework.modeSolvesBoundaryEquation
                framework.leftMode .left
                  framework.generalMajoranaHamiltonian
                    framework.generalOpenChain ∧
              framework.modeAtZeroEnergyFor
                  framework.leftMode framework.generalMajoranaHamiltonian
                    framework.generalOpenChain ∧
                framework.modeSelfConjugate framework.leftMode ∧
                  framework.modeLocalizedAt
                      framework.leftMode .left framework.generalOpenChain ∧
                    framework.modeLocalizedAt
                        framework.rightMode .right framework.generalOpenChain ∧
                      framework.modeUnpairedIn
                          framework.leftMode
                            framework.generalMajoranaHamiltonian ∧
                        framework.modeUnpairedIn
                            framework.rightMode
                              framework.generalMajoranaHamiltonian ∧
                          framework.sameBulkAlgebraAfterMajoranaShift
                            framework.trivialHamiltonian
                              framework.generalMajoranaHamiltonian ∧
                            ¬framework.physicallyEquivalentBoundaryPhase
                              framework.trivialHamiltonian
                                framework.generalMajoranaHamiltonian ∧
                              framework.SelectedBoundaryFormulaPackageAt

theorem boundary_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryPhaseSetup)
    (calculation : framework.BoundaryModeCalculation) :
    framework.SelectedBoundaryFormulaPackageAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, formulas⟩
  exact formulas

theorem boundary_root_calculation_distinguishes_the_two_gapped_phases
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryPhaseSetup)
    (calculation : framework.BoundaryModeCalculation)
    (formulaPackage : framework.SelectedBoundaryFormulaPackageAt) :
    framework.BoundaryPhaseResult := by
  rcases calculation setup with
    ⟨trivialRoots, majoranaRoots, absentLeft, absentRight,
      solvesBoundary, zeroEnergy, selfConjugate, localizedLeft,
      localizedRight, unpairedLeft, unpairedRight, shiftedAlgebra,
      notEquivalent, _⟩
  exact
    ⟨setup, trivialRoots, majoranaRoots, absentLeft, absentRight,
      solvesBoundary, zeroEnergy, selfConjugate, localizedLeft,
      localizedRight, unpairedLeft, unpairedRight, shiftedAlgebra,
      notEquivalent, formulaPackage⟩

def toBoundaryMajoranaModeContext
    (framework : MajoranaWireFramework T) :
    BoundaryMajoranaModeContext
      T.Hamiltonian T.Chain T.Hamiltonian Phase Boundary T.Mode Unit where
  selectedDescription := framework.generalMajoranaHamiltonian
  selectedSystem := framework.generalOpenChain
  selectedMajoranaHamiltonian := framework.generalMajoranaHamiltonian
  selectedTrivialHamiltonian := framework.trivialHamiltonian
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .left
  selectedMode := framework.leftMode
  selectedRegime := ()
  validity :=
    { validAt := fun description _ =>
        description = framework.generalMajoranaHamiltonian }
  descriptionModelsSystem := fun description chain _ =>
    framework.chainCarriesHamiltonian chain description
  hamiltonianGovernsSystem := fun hamiltonian chain _ =>
    framework.chainCarriesHamiltonian chain hamiltonian
  superconductingSystem := fun chain _ =>
    framework.chainCarriesHamiltonian
        chain framework.generalMajoranaHamiltonian ∧
      framework.superconducting framework.generalMajoranaHamiltonian
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun boundary majoranaPhase trivialPhase _ =>
    majoranaPhase = .majorana ∧
      trivialPhase = .trivial ∧
        framework.boundarySeparatesPhases
          boundary framework.generalMajoranaHamiltonian
            framework.trivialHamiltonian framework.generalOpenChain
  phaseSelectedByBulkCriterion := fun _ hamiltonian phase _ =>
    framework.hamiltonianInPhase hamiltonian phase
  bulkSpectrumGapped := fun hamiltonian _ =>
    framework.bulkSpectrumGapped hamiltonian
  modeSolvesBoundaryEquation := fun mode boundary hamiltonian _ =>
    framework.modeSolvesBoundaryEquation
      mode boundary hamiltonian framework.generalOpenChain
  modeLocalizedAt := fun mode boundary _ =>
    framework.modeLocalizedAt mode boundary framework.generalOpenChain
  modeAtZeroEnergyFor := fun mode hamiltonian _ =>
    framework.modeAtZeroEnergyFor
      mode hamiltonian framework.generalOpenChain
  modeSelfConjugate := framework.modeSelfConjugate

def boundaryMajoranaModel
    (framework : MajoranaWireFramework T) :
    BoundaryMajoranaCalculationModel
      T.Hamiltonian T.Chain T.Hamiltonian Phase Boundary T.Mode Unit :=
  framework.toBoundaryMajoranaModeContext.modelAt
    framework.generalMajoranaHamiltonian framework.generalOpenChain
      framework.generalMajoranaHamiltonian framework.trivialHamiltonian
        .majorana .trivial .left framework.leftMode ()

theorem boundary_majorana_model_retains_paper_semantics
    (framework : MajoranaWireFramework T) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSemanticsAt
        framework.boundaryMajoranaModel :=
  rfl

/-!
Author TeX lines 358-400: the source relation retains the two gapped open-
chain phase domains and the explicit boundary-root calculation that excludes
the trivial zero mode and constructs localized unpaired end modes. It stores
neither the terminal paper result nor a shared Majorana endpoint.
-/
def kitaevBoundaryMajoranaDerivationObtains
    (framework : MajoranaWireFramework T) :
    KitaevBoundaryMajoranaDerivation -> Prop
  | .gappedOpenChainBoundaryRootsAndUnpairedEndMode =>
      framework.BoundaryPhaseSetup ∧
        framework.BoundaryModeCalculation

/--
The paper-local physical input needed to ground the shared boundary model,
before bulk phase classification or a boundary-mode calculation is used.
-/
def BoundaryMajoranaGroundingSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.chainCarriesHamiltonian
      framework.generalOpenChain framework.trivialHamiltonian ∧
    framework.chainCarriesHamiltonian
        framework.generalOpenChain framework.generalMajoranaHamiltonian ∧
      framework.superconducting framework.generalMajoranaHamiltonian ∧
        framework.boundarySeparatesPhases
          .left framework.generalMajoranaHamiltonian
            framework.trivialHamiltonian framework.generalOpenChain

theorem boundary_phase_setup_realizes_boundary_majorana_grounding_setup
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryPhaseSetup) :
    framework.BoundaryMajoranaGroundingSetup := by
  rcases setup with
    ⟨_infinite, trivialCarries, majoranaCarries, superconducting,
      _trivialPhase, _majoranaPhase, _trivialGap, _majoranaGap, interface⟩
  exact
    ⟨trivialCarries, majoranaCarries, superconducting, interface⟩

def toBoundaryMajoranaInterpretation
    (framework : MajoranaWireFramework T) :
    BoundaryMajoranaInterpretation
      (MajoranaWireFramework T) T.Chain
      T.Hamiltonian T.Chain T.Hamiltonian Phase Boundary T.Mode Unit where
  theoryUsesBoundaryMajoranaModel := fun theory model =>
    theory = framework ∧
      model = framework.boundaryMajoranaModel
  boundaryMajoranaModelRepresentsWorld := fun model world =>
    model = framework.boundaryMajoranaModel ∧
      world = framework.generalOpenChain
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = framework.generalOpenChain ∧
      framework.toBoundaryMajoranaModeContext.SharedClaimHoldsAt
        model claim

theorem boundary_phase_result_realizes_shared_interface_setup
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext.BoundaryMajoranaSetupAt
      framework.generalMajoranaHamiltonian framework.generalOpenChain
        framework.generalMajoranaHamiltonian framework.trivialHamiltonian
        .majorana .trivial .left () := by
  have groundingSetup :=
    framework.boundary_phase_setup_realizes_boundary_majorana_grounding_setup
      result.1
  rcases groundingSetup with
    ⟨trivialCarries, majoranaCarries, superconducting, interface⟩
  exact
    ⟨rfl, majoranaCarries, majoranaCarries, trivialCarries,
      ⟨majoranaCarries, superconducting⟩,
      by
        show Phase.majorana ≠ Phase.trivial
        decide,
      by
        show Phase.majorana ≠ Phase.trivial
        decide,
      rfl, rfl, interface⟩

theorem boundary_majorana_grounding_setup_realizes_shared_selected_setup
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryMajoranaGroundingSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel := by
  rcases setup with
    ⟨trivialCarries, majoranaCarries, superconducting, interface⟩
  apply
    framework.toBoundaryMajoranaModeContext
      |>.selected_semantics_and_interface_setup_establish_selected_setup
        framework.boundary_majorana_model_retains_paper_semantics
  exact
    ⟨rfl, majoranaCarries, majoranaCarries, trivialCarries,
      ⟨majoranaCarries, superconducting⟩,
      by
        show Phase.majorana ≠ Phase.trivial
        decide,
      by
        show Phase.majorana ≠ Phase.trivial
        decide,
      rfl, rfl, interface⟩

theorem boundary_phase_result_realizes_shared_selected_setup
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext
      |>.SelectedBoundaryMajoranaSetupAt framework.boundaryMajoranaModel :=
  framework.boundary_majorana_grounding_setup_realizes_shared_selected_setup
    (framework.boundary_phase_setup_realizes_boundary_majorana_grounding_setup
      result.1)

theorem boundary_phase_result_realizes_shared_bulk_calculation
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext.BulkPhaseCalculationAt
      framework.generalMajoranaHamiltonian framework.generalOpenChain
        framework.generalMajoranaHamiltonian framework.trivialHamiltonian
        .majorana .trivial .left () := by
  intro _
  rcases result.1 with
    ⟨_, _, _, _, trivialPhase, majoranaPhase,
      trivialGap, majoranaGap, _⟩
  exact ⟨majoranaPhase, trivialPhase, majoranaGap, trivialGap⟩

theorem boundary_phase_result_realizes_shared_boundary_calculation
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext.BoundaryModeCalculationAt
      framework.generalMajoranaHamiltonian framework.generalOpenChain
        framework.generalMajoranaHamiltonian framework.trivialHamiltonian
        .majorana .trivial .left framework.leftMode () := by
  intro _ _
  rcases result with
    ⟨_, _, _, _, _, boundaryEquation, zeroEnergy, selfConjugate,
      localized, _, _, _, _, _⟩
  exact ⟨boundaryEquation, localized, zeroEnergy, selfConjugate⟩

theorem boundary_phase_result_makes_shared_route_applicable
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext
      |>.BoundaryMajoranaRouteApplicableAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.setup_bulk_and_boundary_calculations_make_route_applicable
      framework.boundary_majorana_model_retains_paper_semantics
      (framework.boundary_phase_result_realizes_shared_interface_setup result)
      (framework.boundary_phase_result_realizes_shared_bulk_calculation result)
      (framework
        |>.boundary_phase_result_realizes_shared_boundary_calculation result)

theorem boundary_phase_result_establishes_shared_boundary_majorana
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext
      |>.EstablishedBoundaryMajoranaModeAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.applicable_route_establishes_boundary_majorana_mode
      (framework.boundary_phase_result_makes_shared_route_applicable result)

/--
Author TeX lines 358-400: Kitaev's gapped-domain classification, boundary
root solution, localization, and unpaired self-conjugate end mode exhibit one
direct shared boundary-Majorana model.
-/
theorem boundary_phase_result_exhibits_nonvacuous_shared_boundary_majorana
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.boundaryMajoranaModel
      |>.NonvacuousBoundaryMajoranaModeAt :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_exhibits_nonvacuous_mode
      (framework
        |>.boundary_phase_result_establishes_shared_boundary_majorana result)

/-- Kitaev's complete chain-end route structurally explains its end mode. -/
theorem boundary_phase_result_realizes_structural_boundary_majorana_explanation
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.established_boundary_majorana_realizes_structural_explanation
      (framework
        |>.boundary_phase_result_establishes_shared_boundary_majorana result)

/-!
Kitaev's gapped-domain and boundary-root inputs realize the source-sensitive
explanation before an established paper result or ordinary explanation is
consumed.
-/
theorem
    boundary_root_inputs_realize_source_structural_boundary_majorana_explanation
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryPhaseSetup)
    (calculation : framework.BoundaryModeCalculation) :
    framework.toBoundaryMajoranaModeContext
      |>.DirectSourceStructuralBoundaryMajoranaExplanationAt
        framework.boundaryMajoranaModel
          .gappedOpenChainBoundaryRootsAndUnpairedEndMode
            framework.kitaevBoundaryMajoranaDerivationObtains := by
  have result :=
    let formulaPackage :=
      framework.boundary_calculation_retains_scalar_formula_package
        setup calculation
    framework.boundary_root_calculation_distinguishes_the_two_gapped_phases
      setup calculation formulaPackage
  exact
    framework.toBoundaryMajoranaModeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_boundary_majorana_explanation
        .gappedOpenChainBoundaryRootsAndUnpairedEndMode
          framework.kitaevBoundaryMajoranaDerivationObtains
            ⟨setup, calculation⟩
            (framework
              |>.boundary_phase_result_makes_shared_route_applicable result)

theorem boundary_majorana_model_inputs_establish_theory_model_grounding
    (framework : MajoranaWireFramework T)
    (setup : framework.BoundaryMajoranaGroundingSetup) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundingAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.generalOpenChain
        framework.boundaryMajoranaModel :=
  framework.toBoundaryMajoranaModeContext
    |>.theory_model_inputs_establish_grounding
      framework.toBoundaryMajoranaInterpretation
      (framework
        |>.boundary_majorana_grounding_setup_realizes_shared_selected_setup
          setup)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)
      (fun _ modelClaim => ⟨rfl, modelClaim⟩)

theorem boundary_phase_result_establishes_grounded_shared_boundary_majorana
    (framework : MajoranaWireFramework T)
    (result : framework.BoundaryPhaseResult) :
    framework.toBoundaryMajoranaModeContext
      |>.TheoryModelGroundedBoundaryMajoranaModeAt
        framework.toBoundaryMajoranaInterpretation
        framework framework.generalOpenChain
        framework.boundaryMajoranaModel := by
  have established :=
    framework.boundary_phase_result_establishes_shared_boundary_majorana result
  exact
    framework.toBoundaryMajoranaModeContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toBoundaryMajoranaInterpretation established
        (framework
          |>.boundary_majorana_model_inputs_establish_theory_model_grounding
            (framework
              |>.boundary_phase_setup_realizes_boundary_majorana_grounding_setup
                result.1))

theorem grounded_boundary_phase_transfers_every_shared_majorana_claim
    (framework : MajoranaWireFramework T)
    (grounded :
      framework.toBoundaryMajoranaModeContext
        |>.TheoryModelGroundedBoundaryMajoranaModeAt
          framework.toBoundaryMajoranaInterpretation
          framework framework.generalOpenChain
          framework.boundaryMajoranaModel) :
    ∀ claim : BoundaryMajoranaClaim,
      (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
        framework.toBoundaryMajoranaInterpretation
        |>.theoryEntails
          (BoundaryMajoranaModeContext.boundaryMajoranaTheoryAt
            framework
              framework.boundaryMajoranaModel)
          claim ()) ∧
        (framework.toBoundaryMajoranaModeContext.toTheoryModelContext
          framework.toBoundaryMajoranaInterpretation
          |>.trueIn
            (BoundaryMajoranaModeContext.boundaryMajoranaWorldAt
              framework.generalOpenChain
                framework.boundaryMajoranaModel)
            claim ()) :=
  framework.toBoundaryMajoranaModeContext
    |>.grounded_boundary_majorana_transfers_all_claims_to_theory_and_world
      framework.toBoundaryMajoranaInterpretation grounded

def FiniteChainLocalSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.chainFiniteAndLong framework.finiteToyChain ∧
    framework.chainCarriesHamiltonian
      framework.finiteToyChain framework.generalMajoranaHamiltonian ∧
      framework.perturbationSmallAndParityPreserving
        framework.smallInteraction

def FiniteChainSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.BoundaryPhaseResult ∧ framework.FiniteChainLocalSetup

def FiniteSizeTunnelingCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.FiniteChainSetup →
    framework.effectiveEndModeCoupling
        framework.generalMajoranaHamiltonian framework.leftMode
          framework.rightMode framework.endModeCoupling ∧
      framework.couplingExponentiallySmallInChainLength
          framework.endModeCoupling framework.finiteToyChain ∧
        framework.groundStateEnergyDifferenceGivenBy
            framework.evenState framework.oddState
              framework.endModeCoupling ∧
          ¬framework.exactGroundStateDegeneracy
              framework.generalMajoranaHamiltonian framework.finiteToyChain ∧
            framework.finiteSizeResultStableUnder
              framework.generalMajoranaHamiltonian framework.smallInteraction ∧
              framework.SelectedFiniteSizeFormulaPackageAt

def FiniteSizeResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.FiniteChainSetup ∧
    framework.effectiveEndModeCoupling
        framework.generalMajoranaHamiltonian framework.leftMode
          framework.rightMode framework.endModeCoupling ∧
      framework.couplingExponentiallySmallInChainLength
          framework.endModeCoupling framework.finiteToyChain ∧
        framework.groundStateEnergyDifferenceGivenBy
            framework.evenState framework.oddState
              framework.endModeCoupling ∧
          ¬framework.exactGroundStateDegeneracy
              framework.generalMajoranaHamiltonian framework.finiteToyChain ∧
            framework.finiteSizeResultStableUnder
              framework.generalMajoranaHamiltonian framework.smallInteraction ∧
              framework.SelectedFiniteSizeFormulaPackageAt

theorem finite_size_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.FiniteChainSetup)
    (calculation : framework.FiniteSizeTunnelingCalculation) :
    framework.SelectedFiniteSizeFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, _, _, formulas⟩
  exact formulas

theorem finite_chain_has_exponentially_split_not_exactly_degenerate_states
    (framework : MajoranaWireFramework T)
    (setup : framework.FiniteChainSetup)
    (calculation : framework.FiniteSizeTunnelingCalculation)
    (formulaPackage : framework.SelectedFiniteSizeFormulaPackageAt) :
    framework.FiniteSizeResult := by
  rcases calculation setup with
    ⟨coupling, exponential, splitting, notExact, stable, _⟩
  exact
    ⟨setup, coupling, exponential, splitting, notExact, stable,
      formulaPackage⟩

def PhaseCycleLocalSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.superconducting framework.generalMajoranaHamiltonian ∧
    framework.phaseCycleAdiabaticForGroundSector
      framework.superconductingPhaseCycle
        framework.generalMajoranaHamiltonian

def PhaseCycleSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.FiniteSizeResult ∧ framework.PhaseCycleLocalSetup

def PhaseCycleCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PhaseCycleSetup →
    framework.phaseCycleChangesMajoranaSigns
        framework.superconductingPhaseCycle
          framework.generalMajoranaHamiltonian ∧
      framework.phaseCycleReturnsPhysicalHamiltonian
          framework.superconductingPhaseCycle
            framework.generalMajoranaHamiltonian ∧
        framework.cycleActsWithParitySignOn
            framework.superconductingPhaseCycle framework.evenState .even ∧
            framework.cycleActsWithParitySignOn
              framework.superconductingPhaseCycle framework.oddState .odd ∧
            framework.cycleTransfersElectronBetweenEnds
              framework.superconductingPhaseCycle framework.finiteToyChain ∧
              framework.SelectedPhaseCycleFormulaPackageAt

def PhaseCycleResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PhaseCycleSetup ∧
    framework.phaseCycleChangesMajoranaSigns
        framework.superconductingPhaseCycle
          framework.generalMajoranaHamiltonian ∧
      framework.phaseCycleReturnsPhysicalHamiltonian
          framework.superconductingPhaseCycle
            framework.generalMajoranaHamiltonian ∧
        framework.cycleActsWithParitySignOn
            framework.superconductingPhaseCycle framework.evenState .even ∧
            framework.cycleActsWithParitySignOn
              framework.superconductingPhaseCycle framework.oddState .odd ∧
            framework.cycleTransfersElectronBetweenEnds
              framework.superconductingPhaseCycle framework.finiteToyChain ∧
              framework.SelectedPhaseCycleFormulaPackageAt

theorem phase_cycle_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.PhaseCycleSetup)
    (calculation : framework.PhaseCycleCalculation) :
    framework.SelectedPhaseCycleFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, _, _, formulas⟩
  exact formulas

theorem two_pi_phase_cycle_acts_by_the_ground_state_parity
    (framework : MajoranaWireFramework T)
    (setup : framework.PhaseCycleSetup)
    (calculation : framework.PhaseCycleCalculation)
    (formulaPackage : framework.SelectedPhaseCycleFormulaPackageAt) :
    framework.PhaseCycleResult := by
  rcases calculation setup with
    ⟨signs, returns, evenAction, oddAction, transfer, _⟩
  exact
    ⟨setup, signs, returns, evenAction, oddAction, transfer,
      formulaPackage⟩

def MajoranaNumberSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.translationallyInvariant framework.generalMajoranaHamiltonian ∧
    framework.shortRange framework.generalMajoranaHamiltonian ∧
      framework.bulkSpectrumGapped framework.generalMajoranaHamiltonian ∧
        framework.closedChainGroundStateUnique framework.periodicChain ∧
          framework.MajoranaBoundaryCriterionAt
            framework.generalMajoranaHamiltonian framework.generalOpenChain

def LoopReconnectionCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.MajoranaNumberSetup →
    framework.majoranaNumberMultipliesUnderStacking
        framework.generalMajoranaHamiltonian
          framework.generalMajoranaHamiltonian ∧
      framework.loopReconnectionParityRelation
          framework.generalMajoranaHamiltonian framework.periodicChain ∧
        framework.loopParityDiagnosesMajoranaNumber
          framework.generalMajoranaHamiltonian framework.periodicChain ∧
          framework.SelectedLoopFormulaPackageAt

def MajoranaNumberResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.MajoranaNumberSetup ∧
    framework.majoranaNumberMultipliesUnderStacking
        framework.generalMajoranaHamiltonian
          framework.generalMajoranaHamiltonian ∧
      framework.loopReconnectionParityRelation
          framework.generalMajoranaHamiltonian framework.periodicChain ∧
        framework.loopParityDiagnosesMajoranaNumber
          framework.generalMajoranaHamiltonian framework.periodicChain ∧
          framework.SelectedLoopFormulaPackageAt

theorem loop_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.MajoranaNumberSetup)
    (calculation : framework.LoopReconnectionCalculation) :
    framework.SelectedLoopFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, formulas⟩
  exact formulas

theorem loop_reconnection_exposes_the_majorana_number
    (framework : MajoranaWireFramework T)
    (setup : framework.MajoranaNumberSetup)
    (calculation : framework.LoopReconnectionCalculation)
    (formulaPackage : framework.SelectedLoopFormulaPackageAt) :
    framework.MajoranaNumberResult := by
  rcases calculation setup with ⟨stacking, reconnection, diagnostic, _⟩
  exact ⟨setup, stacking, reconnection, diagnostic, formulaPackage⟩

def PfaffianLocalSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.quadraticHamiltonian
      framework.generalMajoranaHamiltonian framework.quadraticMatrix ∧
    framework.matrixNondegenerate framework.quadraticMatrix ∧
      framework.chainCarriesHamiltonian
        framework.periodicChain framework.generalMajoranaHamiltonian

def PfaffianSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.MajoranaNumberResult ∧ framework.PfaffianLocalSetup

def PfaffianCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PfaffianSetup →
    framework.groundParityEqualsPfaffianSign
        framework.generalMajoranaHamiltonian framework.quadraticMatrix ∧
      framework.nonEndpointMomentumFactorsPositive
          framework.generalMajoranaHamiltonian framework.quadraticMatrix ∧
        framework.endpointPfaffianSignsDetermineMajoranaNumber
          framework.generalMajoranaHamiltonian framework.quadraticMatrix
            framework.momentumZero framework.momentumPi ∧
          framework.SelectedPfaffianFormulaPackageAt

def PfaffianResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PfaffianSetup ∧
    framework.groundParityEqualsPfaffianSign
        framework.generalMajoranaHamiltonian framework.quadraticMatrix ∧
      framework.nonEndpointMomentumFactorsPositive
          framework.generalMajoranaHamiltonian framework.quadraticMatrix ∧
        framework.endpointPfaffianSignsDetermineMajoranaNumber
          framework.generalMajoranaHamiltonian framework.quadraticMatrix
            framework.momentumZero framework.momentumPi ∧
          framework.SelectedPfaffianFormulaPackageAt

theorem pfaffian_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.PfaffianSetup)
    (calculation : framework.PfaffianCalculation) :
    framework.SelectedPfaffianFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, formulas⟩
  exact formulas

theorem quadratic_chain_majorana_number_is_fixed_by_endpoint_pfaffians
    (framework : MajoranaWireFramework T)
    (setup : framework.PfaffianSetup)
    (calculation : framework.PfaffianCalculation)
    (formulaPackage : framework.SelectedPfaffianFormulaPackageAt) :
    framework.PfaffianResult := by
  rcases calculation setup with ⟨parity, positiveFactors, endpoint, _⟩
  exact ⟨setup, parity, positiveFactors, endpoint, formulaPackage⟩

def WeakPairingLocalSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.pairingWeakAtEndpoints
      framework.weaklyPairedHamiltonian
        framework.momentumZero framework.momentumPi ∧
    framework.oddFermiPointParityOnHalfBrillouinZone
        framework.normalHamiltonian ∧
      framework.normalSpectrumGapless framework.normalHamiltonian ∧
        framework.perturbationOpensSuperconductingGap
            framework.normalHamiltonian framework.weaklyPairedHamiltonian ∧
          framework.MajoranaBoundaryCriterionAt
            framework.weaklyPairedHamiltonian framework.generalOpenChain

def WeakPairingSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PfaffianResult ∧ framework.WeakPairingLocalSetup

def WeakPairingCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.WeakPairingSetup →
    framework.weakPairingReductionGivesNegativeMajoranaNumber
        framework.normalHamiltonian framework.weaklyPairedHamiltonian ∧
      framework.selectedMajoranaNumber
          framework.weaklyPairedHamiltonian = .negative ∧
        framework.superconducting framework.weaklyPairedHamiltonian ∧
          framework.bulkSpectrumGapped framework.weaklyPairedHamiltonian ∧
          framework.SelectedWeakPairingFormulaPackageAt

def WeakPairingResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.WeakPairingSetup ∧
    framework.weakPairingReductionGivesNegativeMajoranaNumber
        framework.normalHamiltonian framework.weaklyPairedHamiltonian ∧
      framework.selectedMajoranaNumber
          framework.weaklyPairedHamiltonian = .negative ∧
        framework.superconducting framework.weaklyPairedHamiltonian ∧
          framework.bulkSpectrumGapped framework.weaklyPairedHamiltonian ∧
            framework.modeLocalizedAt
                framework.leftMode .left framework.generalOpenChain ∧
              framework.modeLocalizedAt
                  framework.rightMode .right framework.generalOpenChain ∧
                framework.modeUnpairedIn
                    framework.leftMode framework.weaklyPairedHamiltonian ∧
                  framework.modeUnpairedIn
                    framework.rightMode framework.weaklyPairedHamiltonian ∧
                    framework.SelectedWeakPairingFormulaPackageAt

theorem weak_pairing_calculation_retains_scalar_formula_package
    (framework : MajoranaWireFramework T)
    (setup : framework.WeakPairingSetup)
    (calculation : framework.WeakPairingCalculation) :
    framework.SelectedWeakPairingFormulaPackageAt := by
  rcases calculation setup with ⟨_, _, _, _, formulas⟩
  exact formulas

theorem odd_fermi_point_parity_with_gap_opening_gives_majorana_wire
    (framework : MajoranaWireFramework T)
    (setup : framework.WeakPairingSetup)
    (calculation : framework.WeakPairingCalculation)
    (formulaPackage : framework.SelectedWeakPairingFormulaPackageAt) :
    framework.WeakPairingResult := by
  rcases calculation setup with
    ⟨reduction, negative, superconducting, gapped, _⟩
  have boundaryModes :=
    setup.2.2.2.2.2.mp negative
  rcases boundaryModes with
    ⟨localizedLeft, localizedRight, unpairedLeft, unpairedRight⟩
  exact
    ⟨setup, reduction, negative, superconducting, gapped,
      localizedLeft, localizedRight, unpairedLeft, unpairedRight,
      formulaPackage⟩

def JosephsonTestLocalSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.junctionUsesMajoranaWire
      framework.wireJunction framework.finiteToyChain ∧
    framework.transportedQuasiparticleRemainsLocalized
      framework.wireJunction

def JosephsonTestSetup
    (framework : MajoranaWireFramework T) : Prop :=
  framework.PhaseCycleResult ∧ framework.JosephsonTestLocalSetup

def JosephsonResponseCalculation
    (framework : MajoranaWireFramework T) : Prop :=
  framework.JosephsonTestSetup →
    framework.parityBranchSwitchesAfterTwoPi framework.wireJunction ∧
      framework.parityBranchReturnsAfterFourPi
          framework.wireJunction .even ∧
        framework.parityBranchReturnsAfterFourPi
            framework.wireJunction .odd ∧
          framework.fixedParityJosephsonCurrentNotPeriodicUnder
              framework.wireJunction .twoPi ∧
            framework.josephsonCurrentHasPeriod
                framework.wireJunction .fourPi ∧
              framework.josephsonEnergyHasPeriod
                  framework.wireJunction .twoPi ∧
                framework.josephsonEnergyTwoValued
                    framework.wireJunction ∧
                  framework.avoidedCrossingSetByEndTunneling
                      framework.wireJunction framework.endModeCoupling ∧
                    framework.fractionalJosephsonEffectAt
                      framework.wireJunction

def JosephsonTestResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.JosephsonTestSetup ∧
    framework.parityBranchSwitchesAfterTwoPi framework.wireJunction ∧
      framework.parityBranchReturnsAfterFourPi
          framework.wireJunction .even ∧
        framework.parityBranchReturnsAfterFourPi
            framework.wireJunction .odd ∧
          framework.fixedParityJosephsonCurrentNotPeriodicUnder
              framework.wireJunction .twoPi ∧
            framework.josephsonCurrentHasPeriod
                framework.wireJunction .fourPi ∧
              framework.josephsonEnergyHasPeriod
                  framework.wireJunction .twoPi ∧
                framework.josephsonEnergyTwoValued
                    framework.wireJunction ∧
                  framework.avoidedCrossingSetByEndTunneling
                      framework.wireJunction framework.endModeCoupling ∧
                    framework.fractionalJosephsonEffectAt
                        framework.wireJunction ∧
                      ¬framework.physicalRealizationEstablished
                          framework.wireJunction ∧
                        ¬framework.quantumGateFaultToleranceEstablished
                          framework.wireJunction

theorem localized_parity_branch_gives_qualified_four_pi_josephson_test
    (framework : MajoranaWireFramework T)
    (setup : framework.JosephsonTestSetup)
    (calculation : framework.JosephsonResponseCalculation)
    (realizationOpen :
      ¬framework.physicalRealizationEstablished framework.wireJunction)
    (faultToleranceOpen :
      ¬framework.quantumGateFaultToleranceEstablished
        framework.wireJunction) :
    framework.JosephsonTestResult := by
  rcases calculation setup with
    ⟨branchSwitch, evenReturn, oddReturn, notTwoPi, currentPeriod,
      energyPeriod, twoValued, avoidedCrossing, fractional⟩
  exact
    ⟨setup, branchSwitch, evenReturn, oddReturn, notTwoPi,
      currentPeriod, energyPeriod, twoValued, avoidedCrossing,
      fractional, realizationOpen, faultToleranceOpen⟩

def toParityResolvedFractionalJosephsonContext
    (framework : MajoranaWireFramework T) :
    ParityResolvedFractionalJosephsonContext
      T.Junction FermionParity Period Unit where
  selectedJunction := framework.wireJunction
  selectedFirstSector := .even
  selectedSecondSector := .odd
  selectedTwoPiAdvance := .twoPi
  selectedFourPiAdvance := .fourPi
  selectedRegime := ()
  superconductingJunctionAt := fun junction _ =>
    framework.junctionUsesMajoranaWire
        junction framework.finiteToyChain ∧
      framework.superconducting framework.generalMajoranaHamiltonian
  paritySectorOfAt := fun sector junction _ =>
    junction = framework.wireJunction ∧
      match sector with
      | .even =>
          framework.cycleActsWithParitySignOn
            framework.superconductingPhaseCycle framework.evenState .even
      | .odd =>
          framework.cycleActsWithParitySignOn
            framework.superconductingPhaseCycle framework.oddState .odd
  sectorsPhysicallyDistinct := fun first second => first ≠ second
  sectorsHaveOppositeFermionParity := fun first second =>
    (first = .even ∧ second = .odd) ∨
      (first = .odd ∧ second = .even)
  branchRetentionConditionAt := fun junction _ =>
    framework.transportedQuasiparticleRemainsLocalized junction
  localJunctionDescriptionReturnsAfterAt := fun junction advance _ =>
    junction = framework.wireJunction ∧
      advance = .twoPi ∧
        framework.phaseCycleReturnsPhysicalHamiltonian
          framework.superconductingPhaseCycle
            framework.generalMajoranaHamiltonian
  phaseAdvanceExchangesSectorsAt :=
    fun junction advance first second _ =>
      junction = framework.wireJunction ∧
        advance = .twoPi ∧
          ((first = .even ∧ second = .odd) ∨
            (first = .odd ∧ second = .even)) ∧
            framework.parityBranchSwitchesAfterTwoPi junction
  phaseAdvanceReturnsSectorAt := fun junction advance sector _ =>
    junction = framework.wireJunction ∧
      advance = .fourPi ∧
        framework.parityBranchReturnsAfterFourPi junction sector
  fixedSectorCurrentNotPeriodicUnderAt := fun junction advance _ =>
    framework.fixedParityJosephsonCurrentNotPeriodicUnder
      junction advance
  fixedSectorCurrentHasPeriodAt := fun junction advance _ =>
    framework.josephsonCurrentHasPeriod junction advance
  fractionalJosephsonEffectAt := fun junction _ =>
    framework.fractionalJosephsonEffectAt junction

def parityResolvedJosephsonModel
    (framework : MajoranaWireFramework T) :
    ParityResolvedJosephsonModel
      T.Junction FermionParity Period Unit :=
  framework.toParityResolvedFractionalJosephsonContext.selectedModel

theorem parity_resolved_josephson_model_retains_exact_paper_semantics
    (framework : MajoranaWireFramework T) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.SelectedParityResolvedJosephsonSemanticsAt
        framework.parityResolvedJosephsonModel :=
  rfl

theorem kitaev_inputs_realize_selected_fractional_josephson_setup
    (framework : MajoranaWireFramework T)
    (setup : framework.JosephsonTestSetup) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.SelectedParityResolvedJosephsonSetupAt
        framework.parityResolvedJosephsonModel := by
  rcases setup with ⟨cycleResult, junctionUse, localized⟩
  rcases cycleResult with
    ⟨cycleSetup, _signChange, _localReturn, evenAction,
      oddAction, _electronTransfer⟩
  rcases cycleSetup with ⟨_finiteResult, superconducting, _adiabatic⟩
  exact
    ⟨framework.parity_resolved_josephson_model_retains_exact_paper_semantics,
      ⟨junctionUse, superconducting⟩,
      ⟨rfl, evenAction⟩,
      ⟨rfl, oddAction⟩,
      by
        show FermionParity.even ≠ FermionParity.odd
        decide,
      Or.inl ⟨rfl, rfl⟩,
      localized⟩

/-!
Original author TeX lines 403-442 and 682-722 (sections II and IV, Figure 4):
finite-chain end-mode tunneling first controls the two low-energy parity
states. An adiabatic `2pi` phase cycle changes the Majorana signs, acts with
the ground-state parity, and transfers one electron between the ends. In the
proposed junction a localized transported quasiparticle therefore moves to the
other parity branch after `2pi` and returns after `4pi`; the energy is locally
`2pi` periodic but two-valued, while the fixed-parity current is `4pi`
periodic. Author TeX lines 69-73 and 793-794 explicitly leave physical
implementation and quantum-gate fault tolerance open.
-/
def kitaevFractionalJosephsonDerivationObtains
    (framework : MajoranaWireFramework T) :
    KitaevFractionalJosephsonDerivation → Prop
  | .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch =>
      framework.FiniteChainSetup ∧
        framework.FiniteSizeTunnelingCalculation ∧
          framework.superconducting framework.generalMajoranaHamiltonian ∧
            framework.phaseCycleAdiabaticForGroundSector
                framework.superconductingPhaseCycle
                  framework.generalMajoranaHamiltonian ∧
              framework.PhaseCycleCalculation ∧
                framework.junctionUsesMajoranaWire
                    framework.wireJunction framework.finiteToyChain ∧
                  framework.transportedQuasiparticleRemainsLocalized
                      framework.wireJunction ∧
                    framework.JosephsonResponseCalculation ∧
                      (¬framework.physicalRealizationEstablished
                        framework.wireJunction) ∧
                        (¬framework.quantumGateFaultToleranceEstablished
                          framework.wireJunction)

theorem kitaev_source_derivation_establishes_phase_cycle_result
    (framework : MajoranaWireFramework T)
    (source : framework.kitaevFractionalJosephsonDerivationObtains
      .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch) :
    framework.PhaseCycleResult := by
  rcases source with
    ⟨finiteSetup, finiteCalculation, superconducting, adiabatic,
      phaseCalculation, _junctionUse, _localized, _responseCalculation,
      _realizationOpen, _faultToleranceOpen⟩
  have finiteFormula :=
    framework.finite_size_calculation_retains_scalar_formula_package
      finiteSetup finiteCalculation
  have finiteResult :=
    framework.finite_chain_has_exponentially_split_not_exactly_degenerate_states
      finiteSetup finiteCalculation finiteFormula
  have phaseSetup : framework.PhaseCycleSetup :=
    ⟨finiteResult, superconducting, adiabatic⟩
  have phaseFormula :=
    framework.phase_cycle_calculation_retains_scalar_formula_package
      phaseSetup phaseCalculation
  exact
    framework.two_pi_phase_cycle_acts_by_the_ground_state_parity
      phaseSetup phaseCalculation phaseFormula

theorem
    kitaev_source_derivation_exposes_phase_transfer_and_two_valued_energy
    (framework : MajoranaWireFramework T)
    (source : framework.kitaevFractionalJosephsonDerivationObtains
      .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch) :
    framework.cycleTransfersElectronBetweenEnds
        framework.superconductingPhaseCycle framework.finiteToyChain ∧
      framework.transportedQuasiparticleRemainsLocalized
          framework.wireJunction ∧
        framework.josephsonEnergyHasPeriod
            framework.wireJunction .twoPi ∧
          framework.josephsonEnergyTwoValued framework.wireJunction ∧
            framework.avoidedCrossingSetByEndTunneling
              framework.wireJunction framework.endModeCoupling := by
  have phaseResult :=
    framework.kitaev_source_derivation_establishes_phase_cycle_result source
  rcases source with
    ⟨_finiteSetup, _finiteCalculation, _superconducting, _adiabatic,
      _phaseCalculation, junctionUse, localized, responseCalculation,
      _realizationOpen, _faultToleranceOpen⟩
  have response := responseCalculation ⟨phaseResult, junctionUse, localized⟩
  rcases phaseResult with
    ⟨_phaseSetup, _signChange, _localReturn, _evenAction,
      _oddAction, electronTransfer, _phaseFormula⟩
  rcases response with
    ⟨_branchSwitch, _evenReturn, _oddReturn, _notTwoPi, _fourPi,
      energyTwoPi, twoValuedEnergy, avoidedCrossing, _fractional⟩
  exact
    ⟨electronTransfer, localized, energyTwoPi, twoValuedEnergy,
      avoidedCrossing⟩

theorem
    kitaev_source_derivation_makes_shared_fractional_josephson_route_applicable
    (framework : MajoranaWireFramework T)
    (source : framework.kitaevFractionalJosephsonDerivationObtains
      .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.ParityResolvedFractionalJosephsonRouteApplicableAt
        framework.parityResolvedJosephsonModel := by
  have phaseResult :=
    framework.kitaev_source_derivation_establishes_phase_cycle_result source
  rcases source with
    ⟨_finiteSetup, _finiteCalculation, _superconducting, _adiabatic,
      _phaseCalculation, junctionUse, localized, responseCalculation,
      _realizationOpen, _faultToleranceOpen⟩
  have localSetup : framework.JosephsonTestSetup :=
    ⟨phaseResult, junctionUse, localized⟩
  have response := responseCalculation localSetup
  rcases response with
    ⟨branchSwitch, evenReturn, oddReturn, notTwoPi, fourPi,
      _energyTwoPi, _twoValuedEnergy, _avoidedCrossing, fractional⟩
  rcases phaseResult with
    ⟨_cycleSetup, _signChange, localReturn, _evenAction,
      _oddAction, _electronTransfer⟩
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have selectedSetup :=
    framework.kitaev_inputs_realize_selected_fractional_josephson_setup
      localSetup
  have branch :
      shared.BranchEvolutionCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _
    exact
      ⟨⟨rfl, rfl, localReturn⟩,
        ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, branchSwitch⟩,
        ⟨rfl, rfl, evenReturn⟩,
        ⟨rfl, rfl, oddReturn⟩⟩
  have current :
      shared.CurrentResponseCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact ⟨notTwoPi, fourPi⟩
  have interpretation :
      shared.FractionalJosephsonInterpretationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact fractional
  exact
    shared.setup_and_calculations_make_route_applicable
      framework.parityResolvedJosephsonModel
      framework.parity_resolved_josephson_model_retains_exact_paper_semantics
      selectedSetup.2 branch current interpretation

theorem
    kitaev_source_derivation_realizes_source_structural_fractional_josephson_explanation
    (framework : MajoranaWireFramework T)
    (source : framework.kitaevFractionalJosephsonDerivationObtains
      .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.DirectSourceStructuralFractionalJosephsonExplanationAt
        framework.parityResolvedJosephsonModel
        .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch
        framework.kitaevFractionalJosephsonDerivationObtains :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.source_derivation_and_applicable_route_realize_source_structural_fractional_josephson_explanation
      .finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch
      framework.kitaevFractionalJosephsonDerivationObtains source
      (framework
        |>.kitaev_source_derivation_makes_shared_fractional_josephson_route_applicable
          source)

def toParityResolvedJosephsonInterpretation
    (framework : MajoranaWireFramework T) :
    ParityResolvedJosephsonInterpretation
      (MajoranaWireFramework T) T.Junction
        T.Junction FermionParity Period Unit where
  theoryUsesParityResolvedJosephsonModel := fun theory model =>
    theory = framework ∧
      model = framework.parityResolvedJosephsonModel
  parityResolvedJosephsonModelRepresentsWorld := fun model world =>
    world = framework.wireJunction ∧
      model = framework.parityResolvedJosephsonModel ∧
        framework.junctionUsesMajoranaWire
          world framework.finiteToyChain
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      (framework.toParityResolvedFractionalJosephsonContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = framework.wireJunction ∧
      model = framework.parityResolvedJosephsonModel ∧
        framework.junctionUsesMajoranaWire
            world framework.finiteToyChain ∧
          (framework.toParityResolvedFractionalJosephsonContext
            |>.ClaimHoldsAt model claim)

theorem local_josephson_result_establishes_shared_fractional_response
    (framework : MajoranaWireFramework T)
    (result : framework.JosephsonTestResult) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.EstablishedParityResolvedFractionalJosephsonResponseAt
        framework.parityResolvedJosephsonModel := by
  have selectedSetup :=
    framework.kitaev_inputs_realize_selected_fractional_josephson_setup
      result.1
  rcases result with
    ⟨setup, branchSwitch, evenReturn, oddReturn, notTwoPi,
      fourPi, _energyTwoPi, _twoValuedEnergy, _avoidedCrossing,
      fractional, _realizationOpen, _faultToleranceOpen⟩
  rcases setup with ⟨cycleResult, junctionUse, localized⟩
  rcases cycleResult with
    ⟨cycleSetup, _signChange, localReturn, evenAction,
      oddAction, _electronTransfer⟩
  rcases cycleSetup with
    ⟨_finiteResult, superconducting, _adiabatic⟩
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have sharedSetup :
      shared.SelectedJunctionSetupAt
        framework.parityResolvedJosephsonModel := by
    exact selectedSetup.2
  have branch :
      shared.BranchEvolutionCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _
    exact
      ⟨⟨rfl, rfl, localReturn⟩,
        ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, branchSwitch⟩,
        ⟨rfl, rfl, evenReturn⟩,
        ⟨rfl, rfl, oddReturn⟩⟩
  have current :
      shared.CurrentResponseCalculationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact ⟨notTwoPi, fourPi⟩
  have interpretation :
      shared.FractionalJosephsonInterpretationAt
        framework.parityResolvedJosephsonModel := by
    intro _ _
    exact fractional
  exact
    shared
      |>.applicable_route_establishes_parity_resolved_fractional_response
        (shared.setup_and_calculations_make_route_applicable
          framework.parityResolvedJosephsonModel
            framework.parity_resolved_josephson_model_retains_exact_paper_semantics
              sharedSetup branch current interpretation)

theorem
    local_josephson_result_exhibits_nonvacuous_shared_fractional_response
    (framework : MajoranaWireFramework T)
    (result : framework.JosephsonTestResult) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.NonvacuousParityResolvedFractionalJosephsonResponseAt
        framework.parityResolvedJosephsonModel :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.established_response_exhibits_nonvacuous_fractional_josephson_response
      (framework.local_josephson_result_establishes_shared_fractional_response
        result)

/-- Kitaev's complete parity-branch route structurally explains the response. -/
theorem
    local_josephson_result_realizes_structural_fractional_josephson_explanation
    (framework : MajoranaWireFramework T)
    (result : framework.JosephsonTestResult) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.DirectStructuralFractionalJosephsonExplanationAt
        framework.parityResolvedJosephsonModel :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.established_response_realizes_structural_fractional_josephson_explanation
      (framework.local_josephson_result_establishes_shared_fractional_response
        result)

theorem kitaev_fractional_josephson_model_inputs_establish_grounding
    (framework : MajoranaWireFramework T)
    (setup : framework.JosephsonTestSetup) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.TheoryModelGroundingAt
        framework.toParityResolvedJosephsonInterpretation
          framework framework.wireJunction
            framework.parityResolvedJosephsonModel := by
  let shared := framework.toParityResolvedFractionalJosephsonContext
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toParityResolvedJosephsonInterpretation
  · exact framework.kitaev_inputs_realize_selected_fractional_josephson_setup
      setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup.2.1⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, rfl, setup.2.1, modelConclusion⟩

theorem local_josephson_result_establishes_grounded_shared_response
    (framework : MajoranaWireFramework T)
    (result : framework.JosephsonTestResult) :
    framework.toParityResolvedFractionalJosephsonContext
      |>.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
        framework.toParityResolvedJosephsonInterpretation
          framework framework.wireJunction
            framework.parityResolvedJosephsonModel := by
  let shared := framework.toParityResolvedFractionalJosephsonContext
  have established :=
    framework
      |>.local_josephson_result_establishes_shared_fractional_response
        result
  exact
    shared.established_response_and_grounding_establish_grounded_result
      framework.toParityResolvedJosephsonInterpretation
      established
      (framework.kitaev_fractional_josephson_model_inputs_establish_grounding
        result.1)

theorem grounded_kitaev_response_transfers_every_shared_claim
    (framework : MajoranaWireFramework T)
    (grounded :
      framework.toParityResolvedFractionalJosephsonContext
        |>.TheoryModelGroundedParityResolvedFractionalJosephsonResponseAt
          framework.toParityResolvedJosephsonInterpretation
            framework framework.wireJunction
              framework.parityResolvedJosephsonModel) :
    ∀ claim,
      (framework.toParityResolvedFractionalJosephsonContext
        |>.toTheoryModelContext
          framework.toParityResolvedJosephsonInterpretation
        |>.theoryEntails
          (ParityResolvedFractionalJosephsonContext.theoryAt
            framework framework.parityResolvedJosephsonModel)
          claim ()) ∧
        (framework.toParityResolvedFractionalJosephsonContext
          |>.toTheoryModelContext
            framework.toParityResolvedJosephsonInterpretation
          |>.trueIn
            (ParityResolvedFractionalJosephsonContext.worldAt
              framework.wireJunction framework.parityResolvedJosephsonModel)
            claim ()) :=
  framework.toParityResolvedFractionalJosephsonContext
    |>.grounded_response_transfers_every_claim_to_theory_and_world
      framework.toParityResolvedJosephsonInterpretation grounded

def CompleteScopedResult
    (framework : MajoranaWireFramework T) : Prop :=
  framework.ExactSpecialPointResult ∧
    framework.BoundaryPhaseResult ∧
      framework.FiniteSizeResult ∧
        framework.PhaseCycleResult ∧
          framework.MajoranaNumberResult ∧
            framework.PfaffianResult ∧
              framework.WeakPairingResult ∧
                framework.JosephsonTestResult

theorem established_routes_establish_complete_scoped_result
    (framework : MajoranaWireFramework T)
    (special : framework.ExactSpecialPointResult)
    (boundary : framework.BoundaryPhaseResult)
    (finite : framework.FiniteSizeResult)
    (cycle : framework.PhaseCycleResult)
    (number : framework.MajoranaNumberResult)
    (pfaffian : framework.PfaffianResult)
    (weak : framework.WeakPairingResult)
    (josephson : framework.JosephsonTestResult) :
    framework.CompleteScopedResult :=
  ⟨special, boundary, finite, cycle, number, pfaffian, weak, josephson⟩

theorem independent_routes_establish_complete_scoped_result
    (framework : MajoranaWireFramework T)
    (specialSetup : framework.ExactSpecialPointSetup)
    (specialCalculation : framework.ExactSpecialPointCalculation)
    (boundarySetup : framework.BoundaryPhaseSetup)
    (boundaryCalculation : framework.BoundaryModeCalculation)
    (finiteLocalSetup : framework.FiniteChainLocalSetup)
    (finiteCalculation : framework.FiniteSizeTunnelingCalculation)
    (cycleLocalSetup : framework.PhaseCycleLocalSetup)
    (cycleCalculation : framework.PhaseCycleCalculation)
    (numberSetup : framework.MajoranaNumberSetup)
    (numberCalculation : framework.LoopReconnectionCalculation)
    (pfaffianLocalSetup : framework.PfaffianLocalSetup)
    (pfaffianCalculation : framework.PfaffianCalculation)
    (weakLocalSetup : framework.WeakPairingLocalSetup)
    (weakCalculation : framework.WeakPairingCalculation)
    (josephsonLocalSetup : framework.JosephsonTestLocalSetup)
    (josephsonCalculation : framework.JosephsonResponseCalculation)
    (realizationOpen :
      ¬framework.physicalRealizationEstablished framework.wireJunction)
    (faultToleranceOpen :
      ¬framework.quantumGateFaultToleranceEstablished
        framework.wireJunction) :
    framework.CompleteScopedResult := by
  have specialResult :=
    framework.exact_special_point_has_parity_distinguished_boundary_doublet
      specialSetup specialCalculation
  have boundaryFormula :=
    framework.boundary_calculation_retains_scalar_formula_package
      boundarySetup boundaryCalculation
  have boundaryResult :=
    framework.boundary_root_calculation_distinguishes_the_two_gapped_phases
      boundarySetup boundaryCalculation boundaryFormula
  have finiteSetup : framework.FiniteChainSetup :=
    ⟨boundaryResult, finiteLocalSetup⟩
  have finiteFormula :=
    framework.finite_size_calculation_retains_scalar_formula_package
      finiteSetup finiteCalculation
  have finiteResult :=
    framework.finite_chain_has_exponentially_split_not_exactly_degenerate_states
      finiteSetup finiteCalculation finiteFormula
  have cycleSetup : framework.PhaseCycleSetup :=
    ⟨finiteResult, cycleLocalSetup⟩
  have cycleFormula :=
    framework.phase_cycle_calculation_retains_scalar_formula_package
      cycleSetup cycleCalculation
  have cycleResult :=
    framework.two_pi_phase_cycle_acts_by_the_ground_state_parity
      cycleSetup cycleCalculation cycleFormula
  have loopFormula :=
    framework.loop_calculation_retains_scalar_formula_package
      numberSetup numberCalculation
  have numberResult :=
    framework.loop_reconnection_exposes_the_majorana_number
      numberSetup numberCalculation loopFormula
  have pfaffianSetup : framework.PfaffianSetup :=
    ⟨numberResult, pfaffianLocalSetup⟩
  have pfaffianFormula :=
    framework.pfaffian_calculation_retains_scalar_formula_package
      pfaffianSetup pfaffianCalculation
  have pfaffianResult :=
    framework.quadratic_chain_majorana_number_is_fixed_by_endpoint_pfaffians
      pfaffianSetup pfaffianCalculation pfaffianFormula
  have weakSetup : framework.WeakPairingSetup :=
    ⟨pfaffianResult, weakLocalSetup⟩
  have weakFormula :=
    framework.weak_pairing_calculation_retains_scalar_formula_package
      weakSetup weakCalculation
  have weakResult :=
    framework.odd_fermi_point_parity_with_gap_opening_gives_majorana_wire
      weakSetup weakCalculation weakFormula
  have josephsonSetup : framework.JosephsonTestSetup :=
    ⟨cycleResult, josephsonLocalSetup⟩
  have josephsonResult :=
    framework.localized_parity_branch_gives_qualified_four_pi_josephson_test
      josephsonSetup josephsonCalculation realizationOpen
        faultToleranceOpen
  exact
    ⟨specialResult, boundaryResult, finiteResult, cycleResult,
      numberResult, pfaffianResult, weakResult, josephsonResult⟩

namespace Countermodels

structure ReducedKitaevFiniteChainModel where
  bulkGap : Real
  chainLength : Real
  localizationLength : Real
  tunnelingAmplitude : Real
  energySplitting : Real

def gappedFiniteChainWithTunneling
    (model : ReducedKitaevFiniteChainModel) : Prop :=
  0 < model.bulkGap ∧
    0 < model.chainLength ∧
      0 < model.localizationLength ∧
        0 < model.tunnelingAmplitude ∧
          model.energySplitting = model.tunnelingAmplitude

def exactFiniteDegeneracy
    (model : ReducedKitaevFiniteChainModel) : Prop :=
  model.energySplitting = 0

def gappedChainWithFiniteSplitting :
    ReducedKitaevFiniteChainModel :=
  { bulkGap := 1
    chainLength := 1
    localizationLength := 1
    tunnelingAmplitude := 1
    energySplitting := 1 }

structure ReducedKitaevBoundaryPairingModel where
  algebraShiftCount : Nat
  onsiteBoundaryModeCount : Nat
  shiftedBoundaryModeCount : Nat

def algebraShiftAvailable
    (model : ReducedKitaevBoundaryPairingModel) : Prop :=
  0 < model.algebraShiftCount

def physicalBoundaryEquivalence
    (model : ReducedKitaevBoundaryPairingModel) : Prop :=
  model.onsiteBoundaryModeCount = model.shiftedBoundaryModeCount

def algebraShiftWithDifferentBoundaries :
    ReducedKitaevBoundaryPairingModel :=
  { algebraShiftCount := 1
    onsiteBoundaryModeCount := 0
    shiftedBoundaryModeCount := 2 }

structure ReducedKitaevWeakPairingModel where
  negativeEigenvalueCountAtZero : Int
  negativeEigenvalueCountAtPi : Int
  pairingMagnitude : Real
  bulkGap : Real
  boundaryModeCount : Nat

def oddNormalFermiPointParity
    (model : ReducedKitaevWeakPairingModel) : Prop :=
  (model.negativeEigenvalueCountAtPi -
      model.negativeEigenvalueCountAtZero) % 2 = 1

def boundaryMajoranasFromNormalMetal
    (model : ReducedKitaevWeakPairingModel) : Prop :=
  0 < model.pairingMagnitude ∧
    0 < model.bulkGap ∧ 0 < model.boundaryModeCount

def oddNormalMetalWithoutGapOpening :
    ReducedKitaevWeakPairingModel :=
  { negativeEigenvalueCountAtZero := 0
    negativeEigenvalueCountAtPi := 1
    pairingMagnitude := 0
    bulkGap := 0
    boundaryModeCount := 0 }

structure ReducedKitaevJosephsonProposalModel where
  parityBranchCount : Nat
  localEnergyPeriod : Nat
  branchCurrentPeriod : Nat
  proposedSignatureCount : Nat
  validatedMaterialCount : Nat

def conditionalJosephsonSignature
    (model : ReducedKitaevJosephsonProposalModel) : Prop :=
  model.parityBranchCount = 2 ∧
    model.localEnergyPeriod = 2 ∧
      model.branchCurrentPeriod = 4 ∧
        0 < model.proposedSignatureCount

def establishedMaterialRealization
    (model : ReducedKitaevJosephsonProposalModel) : Prop :=
  0 < model.validatedMaterialCount

def conditionalSignatureWithoutMaterial :
    ReducedKitaevJosephsonProposalModel :=
  { parityBranchCount := 2
    localEnergyPeriod := 2
    branchCurrentPeriod := 4
    proposedSignatureCount := 1
    validatedMaterialCount := 0 }

theorem a_bulk_gap_does_not_force_exact_finite_chain_degeneracy :
    gappedFiniteChainWithTunneling gappedChainWithFiniteSplitting ∧
      ¬exactFiniteDegeneracy gappedChainWithFiniteSplitting := by
  norm_num [gappedFiniteChainWithTunneling, exactFiniteDegeneracy,
    gappedChainWithFiniteSplitting]

theorem an_algebra_shift_does_not_establish_physical_boundary_equivalence :
    algebraShiftAvailable algebraShiftWithDifferentBoundaries ∧
      ¬physicalBoundaryEquivalence
        algebraShiftWithDifferentBoundaries := by
  norm_num [algebraShiftAvailable, physicalBoundaryEquivalence,
    algebraShiftWithDifferentBoundaries]

theorem odd_normal_fermi_point_parity_without_gap_opening_does_not_supply_boundary_modes :
    oddNormalFermiPointParity oddNormalMetalWithoutGapOpening ∧
      ¬boundaryMajoranasFromNormalMetal
        oddNormalMetalWithoutGapOpening := by
  norm_num [oddNormalFermiPointParity,
    boundaryMajoranasFromNormalMetal, oddNormalMetalWithoutGapOpening]

theorem a_conditional_josephson_signature_does_not_establish_a_material_realization :
    conditionalJosephsonSignature conditionalSignatureWithoutMaterial ∧
      ¬establishedMaterialRealization
        conditionalSignatureWithoutMaterial := by
  norm_num [conditionalJosephsonSignature,
    establishedMaterialRealization, conditionalSignatureWithoutMaterial]

end Countermodels


/-! Actual finite-operator realizations of equations (1), (2), (7), and (11). -/
noncomputable section

open FermionicModeAlgebra

def FiniteEndPairRepresentationAt
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (framework : MajoranaWireFramework T) (data : FiniteMajoranaParity.Data Basis) : Prop :=
  data.splitting = framework.scalarFormulaReadout.energySplittingValue ∧
    (framework.modeSelfConjugate framework.leftMode ↔ SelfConjugateAt data.pair.first) ∧
    (framework.modeSelfConjugate framework.rightMode ↔ SelfConjugateAt data.pair.second) ∧
    (framework.modeAtZeroEnergyFor framework.leftMode framework.generalMajoranaHamiltonian
      framework.finiteToyChain ↔ EigenoperatorAt data.hamiltonian data.pair.first 0) ∧
    (framework.modeAtZeroEnergyFor framework.rightMode framework.generalMajoranaHamiltonian
      framework.finiteToyChain ↔ EigenoperatorAt data.hamiltonian data.pair.second 0)

theorem canonical_electron_algebra_derives_kitaev_majorana_relations
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis] [Nonempty Basis]
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    (MajoranaPair.ofFermion annihilation).NonvacuousCanonicalMajoranaPairAt ∧
      (MajoranaPair.ofFermion annihilation).parity =
        1 - (2 : Complex) • (star annihilation * annihilation) :=
  ⟨MajoranaPair.canonical_fermion_realizes_nonvacuous_majorana_pair annihilation canonical,
    MajoranaPair.actual_fermion_parity_is_one_minus_twice_occupation annihilation canonical⟩

theorem actual_end_pair_derives_paper_self_conjugacy_and_parity
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (framework : MajoranaWireFramework T) (data : FiniteMajoranaParity.Data Basis)
    (representation : framework.FiniteEndPairRepresentationAt data)
    (pair : data.pair.NonvacuousCanonicalMajoranaPairAt) :
    framework.modeSelfConjugate framework.leftMode ∧
      framework.modeSelfConjugate framework.rightMode ∧
        data.NonvacuousEffectiveParityPairAt :=
  ⟨representation.2.1.mpr pair.1.1, representation.2.2.1.mpr pair.1.2.1,
    data.canonical_majorana_pair_realizes_nonvacuous_effective_parity pair⟩

theorem finite_end_coupling_has_the_source_number_hamiltonian
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation)
    (coupling : Real) :
    (MajoranaPair.ofFermion annihilation).effectiveHamiltonian coupling =
      (coupling : Complex) •
        (star annihilation * annihilation - (1 / 2 : Complex) • (1 : Operator Basis)) :=
  MajoranaPair.effective_pair_hamiltonian_is_the_number_splitting annihilation canonical coupling

theorem nonzero_finite_end_coupling_rejects_exact_paper_zero_modes
    {Basis : Type*} [Fintype Basis] [DecidableEq Basis]
    (framework : MajoranaWireFramework T) (data : FiniteMajoranaParity.Data Basis)
    (representation : framework.FiniteEndPairRepresentationAt data)
    (pair : data.pair.NonvacuousCanonicalMajoranaPairAt)
    (nonzero : framework.scalarFormulaReadout.energySplittingValue ≠ 0) :
    ¬framework.modeAtZeroEnergyFor framework.leftMode framework.generalMajoranaHamiltonian
        framework.finiteToyChain ∧
      ¬framework.modeAtZeroEnergyFor framework.rightMode framework.generalMajoranaHamiltonian
        framework.finiteToyChain := by
  have residuals := nonzero_effective_splitting_prevents_exact_majorana_zero_modes data.pair pair
    data.splitting (by rwa [representation.1])
  constructor
  · intro zero
    have mode := representation.2.2.2.1.mp zero
    exact residuals.1 (by simpa [FiniteMajoranaParity.Data.hamiltonian] using mode.2)
  · intro zero
    have mode := representation.2.2.2.2.mp zero
    exact residuals.2 (by simpa [FiniteMajoranaParity.Data.hamiltonian] using mode.2)

end


end MajoranaWireFramework

end PhysicsLogic.Papers.Kitaev2001
