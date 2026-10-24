import PhysicsLogic.Framework.AdiabaticCyclePhase
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.FractionalHallQuasiholeCharge
import PhysicsLogic.Framework.PlanarExchangeStatistics
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

/-!
# Formal Logic of Arovas-Schrieffer-Wilczek 1984

This module parses the argument of *Fractional Statistics and the Quantum
Hall Effect*. It keeps the adiabatic theorem, density evaluation, charge
matching, two-quasihole comparison, exchange interpretation, statistical
vector-potential reformulation, arbitrary flux-tube extension, and
variational-state qualification as distinct logical routes.

The wavefunction integrals, screening estimates, density calculation, and
phase evaluations remain explicit proposition-valued hypotheses. Lean checks
how their exact outputs establish the paper's charge and statistics
conclusions without importing later topological-order language.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ArovasSchriefferWilczek1984

open PhysicsLogic.Framework

universe u

structure ArovasTypes where
  System : Type u
  Hamiltonian : Type u
  ParameterSpace : Type u
  State : Type u
  Position : Type u
  Loop : Type u
  Excitation : Type u
  Flux : Type u
  Density : Type u
  VectorPotential : Type u
  Regime : Type u

/--
Typed readout of PRL p. 723 equations (13)-(14). The paper writes a planar
statistical vector potential as a circulation condition plus an explicit
azimuthal field around the second quasihole. Real pairs retain the printed
two-component vector content without importing a generic gauge-field layer.
-/
structure StatisticalPotentialFormulaReadout
    (VectorPotential Position : Type u) where
  selectedPotential : VectorPotential
  selectedSourcePosition : Position
  hbarValue : Real
  speedOfLightValue : Real
  selectedChargeValue : Real
  fluxQuantumValue : Real
  fermionicFluxValue : Real
  fillingValue : Real
  encirclingPhaseValue : Real
  coordinateAt : Position -> Real × Real
  potentialCoordinateAt : VectorPotential -> Position -> Real × Real
  circulationValueAt : VectorPotential -> Position -> Real

namespace StatisticalPotentialFormulaReadout

variable {VectorPotential Position : Type u}

def DisplacementXAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position)
    (probe : Position) : Real :=
  (readout.coordinateAt probe).1 -
    (readout.coordinateAt readout.selectedSourcePosition).1

def DisplacementYAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position)
    (probe : Position) : Real :=
  (readout.coordinateAt probe).2 -
    (readout.coordinateAt readout.selectedSourcePosition).2

def SquaredSeparationAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position)
    (probe : Position) : Real :=
  readout.DisplacementXAt probe ^ 2 +
    readout.DisplacementYAt probe ^ 2

/--
Equation (13): e*/(hbar c) times the circulation of the statistical
potential is the encircling phase, and that phase is 2 pi nu.
-/
def EquationThirteenAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position) :
    Prop :=
  readout.hbarValue ≠ 0 ∧
    readout.speedOfLightValue ≠ 0 ∧
      (readout.selectedChargeValue /
          (readout.hbarValue * readout.speedOfLightValue)) *
          readout.circulationValueAt
            readout.selectedPotential readout.selectedSourcePosition =
        readout.encirclingPhaseValue ∧
      readout.encirclingPhaseValue =
        2 * Real.pi * readout.fillingValue

/--
Equation (14): away from the second quasihole, the printed
phi_0 z-hat cross (r-r_b) / (2 pi |r-r_b|^2) potential is retained
componentwise as (-dy, dx).
-/
def EquationFourteenAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position) :
    Prop :=
  ∀ probe : Position,
    probe ≠ readout.selectedSourcePosition ->
      readout.SquaredSeparationAt probe ≠ 0 ∧
        readout.potentialCoordinateAt readout.selectedPotential probe =
          (readout.fluxQuantumValue /
              (2 * Real.pi * readout.SquaredSeparationAt probe) *
                (-readout.DisplacementYAt probe),
            readout.fluxQuantumValue /
              (2 * Real.pi * readout.SquaredSeparationAt probe) *
                readout.DisplacementXAt probe)

/--
The sentence after equation (14) keeps the separate fermionic convention:
replace phi_0 by phi_0(1 - 1/nu).
-/
def FermionicFluxReplacementAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position) :
    Prop :=
  readout.fillingValue ≠ 0 ∧
    readout.fermionicFluxValue =
      readout.fluxQuantumValue * (1 - 1 / readout.fillingValue)

def SourceFormulaAt
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position) :
    Prop :=
  readout.EquationThirteenAt ∧
    readout.EquationFourteenAt ∧
      readout.FermionicFluxReplacementAt

/-- The source package retains both equations and the fermionic branch. -/
theorem source_formula_retains_equations_thirteen_and_fourteen
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position)
    (formula : readout.SourceFormulaAt) :
    readout.EquationThirteenAt ∧
      readout.EquationFourteenAt ∧
        readout.FermionicFluxReplacementAt :=
  formula

/--
The equation-(14) vector is transverse to the radial displacement, as the
printed z-hat cross (r-r_b) numerator requires.
-/
theorem equation_fourteen_is_transverse_to_radial_displacement
    (readout : StatisticalPotentialFormulaReadout VectorPotential Position)
    (formula : readout.EquationFourteenAt)
    (probe : Position)
    (distinct : probe ≠ readout.selectedSourcePosition) :
    readout.DisplacementXAt probe *
          (readout.potentialCoordinateAt
            readout.selectedPotential probe).1 +
        readout.DisplacementYAt probe *
          (readout.potentialCoordinateAt
            readout.selectedPotential probe).2 = 0 := by
  rw [(formula probe distinct).2]
  simp only
  ring

end StatisticalPotentialFormulaReadout

inductive ArovasCycleTheory where
  | quasiholeAdiabaticTransport

inductive ArovasCycleWorld where
  | selectedHallQuasihole

/-- Typed identity of the normalized quasihole slow-loop derivation. -/
inductive ArovasAdiabaticCycleDerivation where
  | normalizedQuasiholeTransportAndStateInnerProductPhase
deriving DecidableEq, Repr

/-- Typed identity of the density-phase charge-matching derivation. -/
inductive ArovasFractionalHallChargeDerivation where
  | normalizedDensityBerryPhaseAndElectromagneticLoopMatching
deriving DecidableEq, Repr

/-- Source-local join from normalized Berry transport to fractional charge. -/
inductive ArovasFunctionalFractionalChargeHandoffDerivation where
  | normalizedDensityDecompositionLargeLoopAndElectromagneticPhaseMatching
deriving DecidableEq, Repr

inductive ArovasExchangeTheory where
  | hallQuasiholeExchangeStatistics

inductive ArovasExchangeWorld where
  | selectedTwoQuasiholeConfiguration

/-- Typed identity of the two-quasihole adiabatic encircling derivation. -/
inductive ArovasPlanarExchangeDerivation where
  | adiabaticEncirclingPhaseAndExchangeHalfPhase
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary. Numerical data and physical predicates are
stored here; unresolved calculations and conclusions are not proof fields.
-/
structure FractionalStatisticsFramework (T : ArovasTypes) where
  electronGas : T.System
  quasiholeHamiltonian : T.Hamiltonian
  quasiholeParameterSpace : T.ParameterSpace
  laughlinGroundState : T.State
  oneQuasiholeState : T.State
  quasiparticleState : T.State
  twoQuasiholeState : T.State
  movingQuasiholePosition : T.Position
  secondQuasiholeInside : T.Position
  secondQuasiholeOutside : T.Position
  transportLoop : T.Loop
  exchangePath : T.Loop
  quasihole : T.Excitation
  quasiparticle : T.Excitation
  physicalFluxTube : T.Flux
  statisticalVectorPotential : T.VectorPotential
  bulkRegime : T.Regime
  separatedQuasiholeRegime : T.Regime

  fillingDenominator : Nat
  filling : Real
  electronChargeMagnitude : Real
  fluxQuantum : Real
  loopFlux : Real
  insertedFluxMagnitude : Real
  singleQuasiholeLoopPhase : Real
  secondHoleOutsidePhase : Real
  secondHoleInsidePhase : Real
  encirclingStatisticalPhase : Real
  exchangePhase : Real
  hbarValue : Real
  speedOfLightValue : Real
  fermionicStatisticalFluxValue : Real
  statisticalPotentialFormulaReadout :
    StatisticalPotentialFormulaReadout T.VectorPotential T.Position

  chargeMagnitudeAt : T.Excitation → T.Regime → Real
  accumulatedChargeMagnitudeAt : T.Flux → Real

  strongMagneticFieldQuantumLimit : T.System → Prop
  lowestLandauLevelFilling :
    T.System → Real → Prop
  oddFillingDenominator : Nat → Prop
  fillingEqualsInverseDenominator : Real → Nat → Prop
  laughlinGroundStateAtFilling :
    T.State → T.System → Real → Prop
  oneQuasiholeWavefunction :
    T.State → T.State → T.Position → Prop
  quasiparticleWavefunction :
    T.State → T.State → T.Position → Prop
  twoQuasiholeWavefunction :
    T.State → T.State → T.Position → T.Position → Prop
  twoQuasiholeStateRepresentsIdenticalPair :
    T.State → Prop
  twoQuasiholePairRestrictedToPlane :
    T.System → T.State → T.Regime → Prop
  stateNormalized : T.State → Prop
  excitationRepresentedBy :
    T.Excitation → T.State → Prop
  excitationLocalizedAt :
    T.Excitation → T.Position → Prop
  admissibleExcitation :
    T.Excitation → T.Regime → Prop

  hamiltonianDependsOnQuasiholePosition :
    T.Hamiltonian → T.ParameterSpace → Prop
  loopInParameterSpace :
    T.Loop → T.ParameterSpace → Prop
  loopIsClosed : T.Loop → Prop
  quasiholeMovedSlowlyAround :
    T.Position → T.Loop → Prop
  selectedStateAdiabaticallyTransportable :
    T.Hamiltonian → T.State → T.Loop → Prop
  hamiltonianReturnsAfterLoop :
    T.Hamiltonian → T.Loop → Prop
  adiabaticTheoremKeepsSelectedState :
    T.Hamiltonian → T.State → T.Loop → Prop
  additionalAdiabaticPhaseObtained :
    T.Hamiltonian → T.State → T.Loop → Real → Prop
  adiabaticPhaseSeparateFromDynamicalPhase :
    T.Hamiltonian → T.State → T.Loop → Real → Prop
  adiabaticPhaseIndependentOfTraversalDuration :
    Real → T.Loop → Prop
  phaseDerivativeEqualsStateInnerProduct :
    T.State → T.Position → T.Loop → Prop

  oneElectronDensityInState :
    T.State → T.Density → Prop
  densitySplitsIntoUniformAndLocalizedCorrection :
    T.Density → Real → T.Position → Prop
  loopLargeComparedWithMagneticLength : T.Loop → Prop
  localizedDensityCorrectionVanishesAtLargeLoop :
    T.Density → T.Loop → Prop
  meanEnclosedElectronNumber :
    T.Density → T.Loop → Real → Prop
  loopEnclosesMagneticFlux :
    T.Loop → Real → Prop
  densityPhaseIntegralEvaluated :
    T.State → T.Density → T.Loop → Real → Prop

  electromagneticLoopPhase :
    Real → Real → Real → Prop
  adiabaticPhaseMatchedToElectromagneticPhase :
    Real → Real → Prop
  chargeIdentificationCalculation :
    Real → Real → Real → Prop
  oppositeQuasiparticleChargeCalculation :
    T.State → Real → Real → Prop

  secondQuasiholeWellOutsideLoop :
    T.Position → T.Loop → Prop
  secondQuasiholeWellInsideLoop :
    T.Position → T.Loop → Prop
  quasiholesWellSeparated :
    T.Position → T.Position → Prop
  fullWindingPathForTwoQuasiholes :
    T.State → T.Loop → Prop
  exchangePathForTwoQuasiholes :
    T.State → T.Loop → Prop
  twoExchangesTraceFullWinding :
    T.Loop → T.Loop → Prop
  outsideHoleLeavesLoopPhaseUnchanged :
    T.State → T.Position → Real → Prop
  insideHoleChangesEnclosedElectronNumberBy :
    T.State → T.Position → Real → Prop
  insideOutsidePhaseDifference :
    Real → Real → Real → Prop
  encirclingPhaseIsTwiceExchangePhase :
    Real → Real → Prop
  exchangePhaseHasFermionicStatistics :
    Real → Prop
  exchangePhaseHasFractionalStatistics :
    Real → Prop
  nonintegralFilling : Real → Prop
  thirdQuasiholeNearby :
    T.Position → T.Position → T.Position → Prop
  exchangePhaseDependsOnPathWithThirdQuasihole :
    T.State → T.Loop → Prop
  pairPermutationClassificationSufficient :
    T.State → Prop

  statisticalPotentialHasNoIndependentDynamics :
    T.VectorPotential → Prop
  statisticalPotentialCirculationGivesPhase :
    T.VectorPotential → T.Position → Real → Prop
  statisticalPotentialHasInverseSeparationForm :
    T.VectorPotential → Prop
  conventionalStatisticsWithPotentialEquivalent :
    T.State → T.VectorPotential → Prop

  physicalFluxTubePiercesPlane :
    T.Flux → Real → Prop
  chargeAccumulatesAroundFluxTube :
    T.Flux → Real → Prop
  fluxChargeFormula :
    Real → Real → Real → Real → Prop
  fluxRatioNeedNotBeRational :
    Real → Real → Prop

  quasiholeStateVariationalNotExactAdiabatic :
    T.State → Prop
  statisticsExpectedInsensitiveToVariationalMismatch :
    T.State → Prop
  modelHamiltonianCanMakeStateExact :
    T.Hamiltonian → T.State → Prop
  arbitraryManyBodyCorrectionsProvenHarmless :
    T.State → Prop

namespace FractionalStatisticsFramework

variable {T : ArovasTypes}

def excitationChargeContext
    (framework : FractionalStatisticsFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeAssignmentContext T.Excitation Real T.Regime :=
  ChargeAssignmentContext.ofFunction
    framework.admissibleExcitation framework.chargeMagnitudeAt
    excitation regime

/--
The excitation-charge map as a model of the selected fractional-statistics
framework and one represented Hall excitation.
-/
def excitationChargeInterpretation
    (framework : FractionalStatisticsFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeInterpretation
      (FractionalStatisticsFramework T) T.Excitation
      T.Excitation Real T.Regime where
  theoryUsesChargeModel := fun theory model =>
    theory = framework ∧
      ∀ excitation regime,
        model.chargeAt excitation regime =
          framework.chargeMagnitudeAt excitation regime
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge regime =>
    theory = framework ∧
      theory.admissibleExcitation model.carrier regime ∧
        theory.chargeMagnitudeAt model.carrier regime = charge
  physicalCarriesCharge := fun world model charge regime =>
    world = model.carrier ∧
      framework.admissibleExcitation world regime ∧
        framework.chargeMagnitudeAt world regime = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = framework ∧
      (framework.excitationChargeContext excitation regime).ClaimHoldsAt
        model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      (framework.excitationChargeContext excitation regime).ClaimHoldsAt
        model claim

/-- Exact proof-free charge model for one localized excitation. -/
def excitationChargeModel
    (framework : FractionalStatisticsFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeModel T.Excitation Real T.Regime :=
  (framework.excitationChargeContext excitation regime).selectedModel

theorem excitation_charge_model_retains_paper_semantics
    (framework : FractionalStatisticsFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    (framework.excitationChargeContext excitation regime)
      |>.SelectedChargeSemanticsAt
      (framework.excitationChargeModel excitation regime) :=
  rfl

theorem excitation_charge_context_is_realized
    (framework : FractionalStatisticsFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    (framework.excitationChargeContext excitation regime)
      |>.FunctionallyRealizedBy
      framework.chargeMagnitudeAt :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    framework.admissibleExcitation framework.chargeMagnitudeAt
    excitation regime

theorem admissible_excitation_makes_shared_charge_route_applicable
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.FunctionalAssignmentRouteApplicableAt
        (framework.excitationChargeModel excitation regime) :=
  ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
    (framework.excitationChargeContext excitation regime)
    (framework.excitation_charge_context_is_realized excitation regime)
    admissible

/--
The raw admissible-excitation assignment route explains the selected charge
before the output-led assignment is consumed.
-/
theorem
    admissible_excitation_realizes_structural_functional_charge_assignment_explanation
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        (framework.excitationChargeModel excitation regime) :=
  (framework.excitationChargeContext excitation regime)
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      (framework.admissible_excitation_makes_shared_charge_route_applicable
        admissible)

theorem admissible_excitation_establishes_shared_charge_assignment
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.EstablishedFunctionalChargeAssignmentAt
      (framework.excitationChargeModel excitation regime) := by
  have functional :
      (framework.excitationChargeModel excitation regime)
        |>.FunctionallyRealized := by
    intro carrier charge selectedRegime
    rfl
  have selectedAdmissible :
      (framework.excitationChargeModel excitation regime)
        |>.SelectedCarrierAdmissible := by
    change framework.admissibleExcitation excitation regime
    exact admissible
  have carries :
      (framework.excitationChargeModel excitation regime).carriesCharge
        (framework.excitationChargeModel excitation regime).carrier
        ((framework.excitationChargeModel excitation regime).chargeAt
          (framework.excitationChargeModel excitation regime).carrier
          (framework.excitationChargeModel excitation regime).regime)
        (framework.excitationChargeModel excitation regime).regime :=
    (functional
      (framework.excitationChargeModel excitation regime).carrier
      ((framework.excitationChargeModel excitation regime).chargeAt
        (framework.excitationChargeModel excitation regime).carrier
        (framework.excitationChargeModel excitation regime).regime)
      (framework.excitationChargeModel excitation regime).regime).mpr
        ⟨selectedAdmissible, rfl⟩
  have unique :
      (framework.excitationChargeModel excitation regime)
        |>.SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional
        (framework.excitationChargeModel excitation regime).carrier left
        (framework.excitationChargeModel excitation regime).regime).mp
          leftCharge
    have rightData :=
      (functional
        (framework.excitationChargeModel excitation regime).carrier right
        (framework.excitationChargeModel excitation regime).regime).mp
          rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨selectedAdmissible, carries⟩,
      ⟨selectedAdmissible,
        ⟨(framework.excitationChargeModel excitation regime).chargeAt
          (framework.excitationChargeModel excitation regime).carrier
          (framework.excitationChargeModel excitation regime).regime,
          carries⟩,
        unique⟩⟩

/--
Original source: pp. 722-723, equations (4)-(10). Adiabatic phase matching
assigns the quasihole charge `nu e`, while the quasiparticle calculation
assigns the opposite value. This adapter retains only the inhabited exact
charge-map route for the selected admissible excitation.
-/
theorem admissible_excitation_exhibits_nonvacuous_shared_charge_assignment
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeModel excitation regime)
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (framework.excitationChargeContext excitation regime)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.admissible_excitation_establishes_shared_charge_assignment
        admissible)

theorem established_excitation_charge_assignment_realizes_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (established :
      (framework.excitationChargeContext excitation regime)
        |>.EstablishedFunctionalChargeAssignmentAt
        (framework.excitationChargeModel excitation regime)) :
    ∀ claim,
      (framework.excitationChargeContext excitation regime).ClaimHoldsAt
        (framework.excitationChargeModel excitation regime) claim :=
  (framework.excitationChargeContext excitation regime)
    |>.established_assignment_realizes_every_shared_claim
      established

theorem excitation_charge_model_inputs_establish_theory_model_grounding
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime).TheoryModelGroundingAt
      (framework.excitationChargeInterpretation excitation regime)
      framework excitation
      (framework.excitationChargeModel excitation regime) := by
  exact
    (framework.excitationChargeContext excitation regime)
      |>.theory_model_inputs_establish_grounding
        (framework.excitationChargeInterpretation excitation regime)
        framework excitation
        (framework.excitationChargeModel excitation regime)
        ⟨framework.excitation_charge_model_retains_paper_semantics
            excitation regime,
          by
            change framework.admissibleExcitation excitation regime
            exact admissible⟩
        ⟨rfl, fun _ _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

theorem admissible_excitation_establishes_theory_model_grounded_charge_assignment
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.TheoryModelGroundedFunctionalChargeAssignmentAt
        (framework.excitationChargeInterpretation excitation regime)
      framework excitation
      (framework.excitationChargeModel excitation regime) := by
  have established :=
    framework.admissible_excitation_establishes_shared_charge_assignment
      admissible
  exact
    (framework.excitationChargeContext excitation regime)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        (framework.excitationChargeInterpretation excitation regime)
        established
        (framework
          |>.excitation_charge_model_inputs_establish_theory_model_grounding
            admissible)

theorem grounded_excitation_charge_assignment_transfers_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    ∀ claim,
      ((framework.excitationChargeContext excitation regime)
          |>.toAssignmentTheoryModelContext
            (framework.excitationChargeInterpretation excitation regime)
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            framework (framework.excitationChargeModel excitation regime))
          claim ()) ∧
        ((framework.excitationChargeContext excitation regime)
            |>.toAssignmentTheoryModelContext
              (framework.excitationChargeInterpretation excitation regime)
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              excitation (framework.excitationChargeModel excitation regime))
            claim ()) := by
  have grounded :=
    framework.admissible_excitation_establishes_theory_model_grounded_charge_assignment
      admissible
  exact
    (framework.excitationChargeContext excitation regime)
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

def toAdiabaticCyclePhaseContext
    (framework : FractionalStatisticsFramework T) :
    AdiabaticCyclePhaseContext
      T.Hamiltonian T.ParameterSpace T.Loop T.State Real where
  selectedFamily := framework.quasiholeHamiltonian
  selectedParameterSpace := framework.quasiholeParameterSpace
  selectedCycle := framework.transportLoop
  selectedSector := framework.oneQuasiholeState
  selectedPhase := framework.singleQuasiholeLoopPhase
  familyDependsOnParameters :=
    framework.hamiltonianDependsOnQuasiholePosition
  cycleLiesInParameterSpace := framework.loopInParameterSpace
  cycleIsClosed := framework.loopIsClosed
  cycleIsSlowEnough :=
    fun _ loop =>
      framework.quasiholeMovedSlowlyAround
        framework.movingQuasiholePosition loop
  selectedSectorTransportableAlong :=
    framework.selectedStateAdiabaticallyTransportable
  cycleReturnsFamilyToEquivalentForm :=
    framework.hamiltonianReturnsAfterLoop
  additionalPhaseObtained :=
    framework.additionalAdiabaticPhaseObtained
  additionalPhaseDistinctFromDynamicalPhase :=
    framework.adiabaticPhaseSeparateFromDynamicalPhase
  phaseIndependentOfTraversalDuration :=
    framework.adiabaticPhaseIndependentOfTraversalDuration

def adiabaticCyclePhaseModel
    (framework : FractionalStatisticsFramework T) :
    AdiabaticCyclePhaseModel
      T.Hamiltonian T.ParameterSpace T.Loop T.State Real :=
  framework.toAdiabaticCyclePhaseContext.selectedModel

theorem adiabatic_cycle_phase_model_retains_exact_paper_semantics
    (framework : FractionalStatisticsFramework T) :
    framework.toAdiabaticCyclePhaseContext
      |>.SelectedAdiabaticCyclePhaseSemanticsAt
        framework.adiabaticCyclePhaseModel :=
  rfl

/--
The shared phase calculation is interpreted through the quasihole transport
theory and the represented localized Hall excitation. Charge and statistics
interpretations remain downstream paper-local routes.
-/
def toAdiabaticCyclePhaseInterpretation
    (framework : FractionalStatisticsFramework T) :
    AdiabaticCyclePhaseInterpretation
      ArovasCycleTheory ArovasCycleWorld
      T.Hamiltonian T.ParameterSpace T.Loop T.State Real where
  theoryUsesCyclePhaseModel := fun theory model =>
    model = framework.adiabaticCyclePhaseModel ∧
      theory = .quasiholeAdiabaticTransport ∧
        framework.hamiltonianDependsOnQuasiholePosition
          model.family model.parameterSpace ∧
        framework.selectedStateAdiabaticallyTransportable
          model.family model.sector model.cycle
  cyclePhaseModelRepresentsWorld := fun model world =>
    model = framework.adiabaticCyclePhaseModel ∧
      world = .selectedHallQuasihole ∧
        framework.excitationRepresentedBy
          framework.quasihole model.sector ∧
          framework.stateNormalized model.sector ∧
            framework.quasiholeMovedSlowlyAround
              framework.movingQuasiholePosition model.cycle
  theoryClaim := fun _ model claim =>
    framework.toAdiabaticCyclePhaseContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toAdiabaticCyclePhaseContext.ClaimHoldsAt model claim

def toPlanarExchangeStatisticsContext
    (framework : FractionalStatisticsFramework T) :
    PlanarExchangeStatisticsContext
      T.System T.State T.Loop Real T.Regime where
  selectedSystem := framework.electronGas
  selectedPair := framework.twoQuasiholeState
  selectedFullWindingPath := framework.transportLoop
  selectedExchangePath := framework.exchangePath
  selectedFullWindingPhase := framework.encirclingStatisticalPhase
  selectedExchangePhase := framework.exchangePhase
  selectedRegime := framework.separatedQuasiholeRegime
  pairConsistsOfIdenticalExcitations :=
    fun system pair regime =>
      system = framework.electronGas ∧
        pair = framework.twoQuasiholeState ∧
          regime = framework.separatedQuasiholeRegime ∧
            framework.twoQuasiholeStateRepresentsIdenticalPair pair
  pairRestrictedToPlanarConfiguration :=
    fun system pair regime =>
      system = framework.electronGas ∧
        pair = framework.twoQuasiholeState ∧
          regime = framework.separatedQuasiholeRegime ∧
            framework.twoQuasiholePairRestrictedToPlane
              system pair regime
  fullWindingPathForPair :=
    fun pair path =>
      pair = framework.twoQuasiholeState ∧
        path = framework.transportLoop ∧
          framework.fullWindingPathForTwoQuasiholes pair path
  exchangePathForPair :=
    fun pair path =>
      pair = framework.twoQuasiholeState ∧
        path = framework.exchangePath ∧
          framework.exchangePathForTwoQuasiholes pair path
  twoExchangesTraceFullWinding :=
    fun exchangePath fullWindingPath =>
      exchangePath = framework.exchangePath ∧
        fullWindingPath = framework.transportLoop ∧
          framework.twoExchangesTraceFullWinding
            exchangePath fullWindingPath
  fullWindingPhaseObtained :=
    fun system pair path phase regime =>
      system = framework.electronGas ∧
        pair = framework.twoQuasiholeState ∧
          path = framework.transportLoop ∧
            phase = framework.encirclingStatisticalPhase ∧
              regime = framework.separatedQuasiholeRegime ∧
                phase = 2 * Real.pi * framework.filling
  exchangePhaseObtained :=
    fun system pair path phase regime =>
      system = framework.electronGas ∧
        pair = framework.twoQuasiholeState ∧
          path = framework.exchangePath ∧
            phase = framework.exchangePhase ∧
              regime = framework.separatedQuasiholeRegime ∧
                phase = Real.pi * framework.filling
  fullWindingPhaseComposedOfTwoExchangePhases :=
    fun fullWinding exchange =>
      fullWinding = framework.encirclingStatisticalPhase ∧
        exchange = framework.exchangePhase ∧
          framework.encirclingPhaseIsTwiceExchangePhase
              fullWinding exchange ∧
            fullWinding = 2 * exchange
  exchangePhaseClassifiedAsFractional :=
    fun pair phase regime =>
      pair = framework.twoQuasiholeState ∧
        phase = framework.exchangePhase ∧
          regime = framework.separatedQuasiholeRegime ∧
            framework.exchangePhaseHasFractionalStatistics phase

def planarExchangeStatisticsModel
    (framework : FractionalStatisticsFramework T) :
    PlanarExchangeStatisticsModel
      T.System T.State T.Loop Real T.Regime :=
  framework.toPlanarExchangeStatisticsContext.modelAt
    framework.electronGas framework.twoQuasiholeState framework.transportLoop
      framework.exchangePath framework.encirclingStatisticalPhase
        framework.exchangePhase framework.separatedQuasiholeRegime

theorem planar_exchange_statistics_model_retains_paper_semantics
    (framework : FractionalStatisticsFramework T) :
    framework.toPlanarExchangeStatisticsContext
      |>.SelectedPlanarExchangeStatisticsSemanticsAt
        framework.planarExchangeStatisticsModel :=
  rfl

theorem two_quasihole_setup_realizes_shared_selected_exchange_setup
    (framework : FractionalStatisticsFramework T)
    (identical :
      framework.twoQuasiholeStateRepresentsIdenticalPair
        framework.twoQuasiholeState)
    (planar :
      framework.twoQuasiholePairRestrictedToPlane
        framework.electronGas framework.twoQuasiholeState
          framework.separatedQuasiholeRegime)
    (fullPath :
      framework.fullWindingPathForTwoQuasiholes
        framework.twoQuasiholeState framework.transportLoop)
    (exchangePath :
      framework.exchangePathForTwoQuasiholes
        framework.twoQuasiholeState framework.exchangePath)
    (twice :
      framework.twoExchangesTraceFullWinding
        framework.exchangePath framework.transportLoop) :
    framework.toPlanarExchangeStatisticsContext
      |>.SelectedSetupAt framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  apply shared.selected_semantics_and_context_setup_establish_model_setup
    framework.planar_exchange_statistics_model_retains_paper_semantics
  exact
    ⟨⟨rfl, rfl, rfl, identical⟩,
      ⟨rfl, rfl, rfl, planar⟩,
      ⟨rfl, rfl, fullPath⟩,
      ⟨rfl, rfl, exchangePath⟩,
      ⟨rfl, rfl, twice⟩⟩

def toPlanarExchangeStatisticsInterpretation
    (framework : FractionalStatisticsFramework T) :
    PlanarExchangeStatisticsInterpretation
      ArovasExchangeTheory ArovasExchangeWorld
      T.System T.State T.Loop Real T.Regime where
  theoryUsesExchangeModel := fun theory model =>
    theory = .hallQuasiholeExchangeStatistics ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.quasiholesWellSeparated
          framework.movingQuasiholePosition
            framework.secondQuasiholeInside
  exchangeModelRepresentsWorld := fun model world =>
    world = .selectedTwoQuasiholeConfiguration ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.twoQuasiholeWavefunction
          model.pair framework.laughlinGroundState
            framework.movingQuasiholePosition
              framework.secondQuasiholeInside ∧
          framework.secondQuasiholeWellOutsideLoop
            framework.secondQuasiholeOutside model.fullWindingPath ∧
            framework.secondQuasiholeWellInsideLoop
              framework.secondQuasiholeInside model.fullWindingPath ∧
              framework.twoQuasiholeStateRepresentsIdenticalPair model.pair ∧
                framework.twoQuasiholePairRestrictedToPlane
                  model.system model.pair model.regime ∧
                  framework.fullWindingPathForTwoQuasiholes
                    model.pair model.fullWindingPath ∧
                    framework.exchangePathForTwoQuasiholes
                      model.pair model.exchangePath ∧
                      framework.twoExchangesTraceFullWinding
                        model.exchangePath model.fullWindingPath
  theoryClaim := fun theory model claim =>
    theory = .hallQuasiholeExchangeStatistics ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.toPlanarExchangeStatisticsContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = .selectedTwoQuasiholeConfiguration ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.toPlanarExchangeStatisticsContext.ClaimHoldsAt model claim

def QuantumHallStateSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.strongMagneticFieldQuantumLimit framework.electronGas ∧
    0 < framework.fillingDenominator ∧
      framework.oddFillingDenominator framework.fillingDenominator ∧
        framework.fillingEqualsInverseDenominator
          framework.filling framework.fillingDenominator ∧
          framework.lowestLandauLevelFilling
            framework.electronGas framework.filling ∧
            framework.laughlinGroundStateAtFilling
              framework.laughlinGroundState framework.electronGas
                framework.filling

def QuasiparticleStateCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.QuantumHallStateSetup →
    framework.oneQuasiholeWavefunction
        framework.oneQuasiholeState framework.laughlinGroundState
          framework.movingQuasiholePosition ∧
      framework.quasiparticleWavefunction
        framework.quasiparticleState framework.laughlinGroundState
          framework.movingQuasiholePosition ∧
        framework.excitationRepresentedBy
          framework.quasihole framework.oneQuasiholeState ∧
          framework.excitationRepresentedBy
            framework.quasiparticle framework.quasiparticleState ∧
            framework.excitationLocalizedAt
              framework.quasihole framework.movingQuasiholePosition ∧
              framework.excitationLocalizedAt
                framework.quasiparticle
                  framework.movingQuasiholePosition

theorem selected_wavefunctions_realize_localized_excitations
    (framework : FractionalStatisticsFramework T)
    (setup : framework.QuantumHallStateSetup)
    (calculation : framework.QuasiparticleStateCalculation) :
    framework.excitationRepresentedBy
        framework.quasihole framework.oneQuasiholeState ∧
      framework.excitationRepresentedBy
        framework.quasiparticle framework.quasiparticleState ∧
      framework.excitationLocalizedAt
        framework.quasihole framework.movingQuasiholePosition ∧
      framework.excitationLocalizedAt
        framework.quasiparticle framework.movingQuasiholePosition := by
  have result := calculation setup
  exact
    ⟨result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2⟩

def AdiabaticLocalSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.stateNormalized framework.oneQuasiholeState ∧
    framework.adiabaticCyclePhaseModel.SelectedSetupAt

def AdiabaticTransportSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.excitationRepresentedBy
      framework.quasihole framework.oneQuasiholeState ∧
    framework.AdiabaticLocalSetup

theorem quasihole_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup) :
    framework.toAdiabaticCyclePhaseContext
      |>.SelectedAdiabaticCyclePhaseSetupAt
        framework.adiabaticCyclePhaseModel :=
  ⟨framework.adiabatic_cycle_phase_model_retains_exact_paper_semantics,
    setup.2.2⟩

def AdiabaticTheoremCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.AdiabaticTransportSetup →
    framework.adiabaticTheoremKeepsSelectedState
        framework.quasiholeHamiltonian framework.oneQuasiholeState
          framework.transportLoop ∧
      framework.additionalAdiabaticPhaseObtained
        framework.quasiholeHamiltonian framework.oneQuasiholeState
          framework.transportLoop framework.singleQuasiholeLoopPhase ∧
        framework.adiabaticPhaseSeparateFromDynamicalPhase
          framework.quasiholeHamiltonian framework.oneQuasiholeState
            framework.transportLoop framework.singleQuasiholeLoopPhase ∧
          framework.adiabaticPhaseIndependentOfTraversalDuration
            framework.singleQuasiholeLoopPhase framework.transportLoop ∧
            framework.phaseDerivativeEqualsStateInnerProduct
              framework.oneQuasiholeState
                framework.movingQuasiholePosition framework.transportLoop

/--
Raw source premises for Arovas-Schrieffer-Wilczek 1984 p. 722, equations
(5)-(7). The represented normalized quasihole setup and state-inner-product
phase calculation remain separate; no shared route, established cycle phase,
density, charge, exchange-statistics, or statistical-potential result is
stored.
-/
def ArovasAdiabaticCycleDerivationObtains
    (framework : FractionalStatisticsFramework T) :
    ArovasAdiabaticCycleDerivation → Prop
  | .normalizedQuasiholeTransportAndStateInnerProductPhase =>
      framework.AdiabaticTransportSetup ∧
        framework.AdiabaticTheoremCalculation

theorem quasihole_adiabatic_inputs_make_shared_cycle_phase_route_applicable
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.RouteApplicableAt
        framework.adiabaticCyclePhaseModel := by
  let shared := framework.toAdiabaticCyclePhaseContext
  have paperResult := calculation setup
  have selectedSetup :=
    framework
      |>.quasihole_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
        setup
  have sharedCalculation :
      framework.adiabaticCyclePhaseModel.PhaseCalculationAt := by
    intro _
    exact
      ⟨paperResult.2.1, paperResult.2.2.1,
        paperResult.2.2.2.1⟩
  exact
    shared.setup_and_calculation_make_route_applicable
      framework.adiabatic_cycle_phase_model_retains_exact_paper_semantics
      selectedSetup.2 sharedCalculation

theorem adiabatic_transport_establishes_shared_cycle_phase
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.EstablishedAdiabaticCyclePhaseAt
        framework.adiabaticCyclePhaseModel :=
  framework.toAdiabaticCyclePhaseContext
    |>.applicable_route_establishes_adiabatic_cycle_phase
      (framework
        |>.quasihole_adiabatic_inputs_make_shared_cycle_phase_route_applicable
          setup calculation)

/--
Arovas-Schrieffer-Wilczek 1984, p. 722, eqs. (4)-(7): slow quasihole
transport around the closed loop yields an additional phase, separate from
the usual dynamical phase and independent of traversal duration.
-/
theorem adiabatic_transport_exhibits_nonvacuous_shared_cycle_phase
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.adiabaticCyclePhaseModel
      |>.NonvacuousAdiabaticCyclePhaseAt := by
  let shared := framework.toAdiabaticCyclePhaseContext
  exact
    shared.established_cycle_phase_exhibits_nonvacuous_adiabatic_cycle_phase
      (framework.adiabatic_transport_establishes_shared_cycle_phase
        setup calculation)

/--
The selected slow quasihole loop realizes the shared structural explanation
of its additional nondynamical phase. Charge and exchange-statistics
interpretations remain downstream paper-local routes.
-/
theorem adiabatic_transport_realizes_structural_cycle_phase_explanation
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.DirectStructuralAdiabaticCyclePhaseExplanationAt
        framework.adiabaticCyclePhaseModel :=
  framework.toAdiabaticCyclePhaseContext
    |>.applicable_route_realizes_structural_adiabatic_cycle_phase
      (framework
        |>.quasihole_adiabatic_inputs_make_shared_cycle_phase_route_applicable
        setup calculation)

/--
The exact normalized-quasihole state-inner-product derivation realizes a
source-sensitive explanation of the nondynamical phase. It consumes neither
density/charge calculations nor an established shared endpoint.
-/
theorem
    quasihole_adiabatic_inputs_realize_source_structural_cycle_phase_explanation
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.SourceStructuralAdiabaticCyclePhaseExplanationAt
        framework.adiabaticCyclePhaseModel
        .normalizedQuasiholeTransportAndStateInnerProductPhase
        framework.ArovasAdiabaticCycleDerivationObtains := by
  have sourceRealized :
      framework.ArovasAdiabaticCycleDerivationObtains
        .normalizedQuasiholeTransportAndStateInnerProductPhase :=
    ⟨setup, calculation⟩
  exact
    framework.toAdiabaticCyclePhaseContext
      |>.source_derivation_and_applicable_route_realize_source_structural_adiabatic_cycle_phase
        .normalizedQuasiholeTransportAndStateInnerProductPhase
        framework.ArovasAdiabaticCycleDerivationObtains sourceRealized
        (framework
          |>.quasihole_adiabatic_inputs_make_shared_cycle_phase_route_applicable
            setup calculation)

theorem established_quasihole_cycle_phase_realizes_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    (established :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel) :
    ∀ claim,
      framework.toAdiabaticCyclePhaseContext
        |>.ClaimHoldsAt framework.adiabaticCyclePhaseModel claim :=
  framework.toAdiabaticCyclePhaseContext
    |>.established_cycle_phase_realizes_every_shared_claim established

theorem quasihole_cycle_phase_model_inputs_establish_theory_model_grounding
    (framework : FractionalStatisticsFramework T)
    (selectedSetup :
      framework.toAdiabaticCyclePhaseContext
        |>.SelectedAdiabaticCyclePhaseSetupAt
          framework.adiabaticCyclePhaseModel)
    (theoryUse :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryUsesCyclePhaseModel
          .quasiholeAdiabaticTransport
            framework.adiabaticCyclePhaseModel)
    (worldRepresentation :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.cyclePhaseModelRepresentsWorld
          framework.adiabaticCyclePhaseModel .selectedHallQuasihole) :
    framework.toAdiabaticCyclePhaseContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticCyclePhaseInterpretation
          .quasiholeAdiabaticTransport .selectedHallQuasihole
            framework.adiabaticCyclePhaseModel := by
  exact
    framework.toAdiabaticCyclePhaseContext
      |>.theory_model_inputs_establish_grounding
        framework.toAdiabaticCyclePhaseInterpretation
        .quasiholeAdiabaticTransport .selectedHallQuasihole
        framework.adiabaticCyclePhaseModel
        selectedSetup
        theoryUse worldRepresentation
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem adiabatic_transport_establishes_theory_model_grounded_cycle_phase
    (framework : FractionalStatisticsFramework T)
    (setup : framework.AdiabaticTransportSetup)
    (calculation : framework.AdiabaticTheoremCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.TheoryModelGroundedAdiabaticCyclePhaseAt
        framework.toAdiabaticCyclePhaseInterpretation
          .quasiholeAdiabaticTransport .selectedHallQuasihole
            framework.adiabaticCyclePhaseModel := by
  have groundingSetup := setup
  rcases groundingSetup with
    ⟨represented, normalized, dependence, _inSpace, _closed, slow,
      transportable, _returns⟩
  let model := framework.adiabaticCyclePhaseModel
  have theoryUse :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryUsesCyclePhaseModel
          .quasiholeAdiabaticTransport model :=
    ⟨rfl, rfl, dependence, transportable⟩
  have worldRepresentation :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.cyclePhaseModelRepresentsWorld
          model .selectedHallQuasihole :=
    ⟨rfl, rfl, represented, normalized, slow⟩
  let shared := framework.toAdiabaticCyclePhaseContext
  have established :=
    framework.adiabatic_transport_establishes_shared_cycle_phase
      setup calculation
  have selectedSetup :=
    framework
      |>.quasihole_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
        setup
  exact
    shared.established_cycle_phase_and_grounding_establish_grounded_result
      framework.toAdiabaticCyclePhaseInterpretation
      established
      (framework
        |>.quasihole_cycle_phase_model_inputs_establish_theory_model_grounding
          selectedSetup theoryUse worldRepresentation)

theorem grounded_quasihole_cycle_phase_transfers_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    (grounded :
      framework.toAdiabaticCyclePhaseContext
        |>.TheoryModelGroundedAdiabaticCyclePhaseAt
          framework.toAdiabaticCyclePhaseInterpretation
          .quasiholeAdiabaticTransport .selectedHallQuasihole
          framework.adiabaticCyclePhaseModel) :
    ∀ claim : AdiabaticCyclePhaseClaim,
      (framework.toAdiabaticCyclePhaseContext.toTheoryModelContext
        framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryEntails
          (AdiabaticCyclePhaseContext.theoryModelAt
            ArovasCycleTheory.quasiholeAdiabaticTransport
              framework.adiabaticCyclePhaseModel)
          claim ()) ∧
        (framework.toAdiabaticCyclePhaseContext.toTheoryModelContext
          framework.toAdiabaticCyclePhaseInterpretation
          |>.trueIn
            (AdiabaticCyclePhaseContext.physicalWorldAt
              ArovasCycleWorld.selectedHallQuasihole
                framework.adiabaticCyclePhaseModel)
            claim ()) :=
  framework.toAdiabaticCyclePhaseContext
    |>.grounded_cycle_phase_transfers_all_claims_to_theory_and_world
      grounded

/--
Equations (5)-(10), represented without choosing a concrete density object in
the framework data: the calculation exposes one density witnessing the
uniform-plus-localized decomposition and the resulting loop phase.
-/
def DensityPhaseCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  ∃ density : T.Density,
    framework.oneElectronDensityInState
        framework.oneQuasiholeState density ∧
      framework.densitySplitsIntoUniformAndLocalizedCorrection
        density framework.filling framework.movingQuasiholePosition ∧
      framework.loopLargeComparedWithMagneticLength
        framework.transportLoop ∧
      framework.localizedDensityCorrectionVanishesAtLargeLoop
        density framework.transportLoop ∧
      framework.meanEnclosedElectronNumber
        density framework.transportLoop
          (framework.filling * framework.loopFlux /
            framework.fluxQuantum) ∧
      framework.loopEnclosesMagneticFlux
        framework.transportLoop framework.loopFlux ∧
      framework.densityPhaseIntegralEvaluated
        framework.oneQuasiholeState density framework.transportLoop
          framework.singleQuasiholeLoopPhase

def QuasiholeChargeCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.toAdiabaticCyclePhaseContext
      |>.EstablishedAdiabaticCyclePhaseAt
        framework.adiabaticCyclePhaseModel →
    framework.DensityPhaseCalculation →
      framework.electromagneticLoopPhase
          (framework.chargeMagnitudeAt
            framework.quasihole framework.bulkRegime)
          framework.loopFlux framework.singleQuasiholeLoopPhase ∧
        framework.adiabaticPhaseMatchedToElectromagneticPhase
          framework.singleQuasiholeLoopPhase
            framework.singleQuasiholeLoopPhase ∧
          framework.chargeIdentificationCalculation
            framework.singleQuasiholeLoopPhase framework.loopFlux
              (framework.chargeMagnitudeAt
                framework.quasihole framework.bulkRegime) ∧
            framework.chargeMagnitudeAt
                framework.quasihole framework.bulkRegime =
              framework.filling * framework.electronChargeMagnitude

def QuasiholeFractionalChargeSector
    (framework : FractionalStatisticsFramework T) : Prop :=
  (framework.excitationChargeContext
    framework.quasihole framework.bulkRegime).OccupiesChargeSectorAt
      framework.quasihole
        (framework.filling * framework.electronChargeMagnitude)
          framework.bulkRegime

theorem adiabatic_density_phase_identifies_quasihole_charge
    (framework : FractionalStatisticsFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (established :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel)
    (density : framework.DensityPhaseCalculation)
    (calculation : framework.QuasiholeChargeCalculation) :
    framework.QuasiholeFractionalChargeSector := by
  have chargeResult := calculation established density
  have assignment :=
    framework.admissible_excitation_establishes_shared_charge_assignment
      admissible
  have sectorRaw :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime)
      assignment
  have sector :
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime).OccupiesChargeSectorAt
        framework.quasihole
          (framework.chargeMagnitudeAt
            framework.quasihole framework.bulkRegime)
          framework.bulkRegime := by
    simpa [excitationChargeModel, excitationChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction] using sectorRaw
  exact
    ⟨sector.1,
      sector.2.1,
      sector.2.2.trans chargeResult.2.2.2⟩

def toFractionalHallQuasiholeChargeContext
    (framework : FractionalStatisticsFramework T) :
    FractionalHallQuasiholeChargeContext
      T.System T.Excitation T.Regime where
  selectedSystem := framework.electronGas
  selectedQuasihole := framework.quasihole
  selectedFilling := framework.filling
  selectedElectronChargeMagnitude := framework.electronChargeMagnitude
  selectedRegime := framework.bulkRegime
  chargeAssignment :=
    framework.excitationChargeContext
      framework.quasihole framework.bulkRegime
  chargeAt := framework.chargeMagnitudeAt
  hallFluidAtFilling := fun system filling regime =>
    system = framework.electronGas ∧
      filling = framework.filling ∧
        regime = framework.bulkRegime ∧
          framework.strongMagneticFieldQuantumLimit system ∧
            framework.lowestLandauLevelFilling system filling ∧
              framework.laughlinGroundStateAtFilling
                framework.laughlinGroundState system filling
  localizedQuasiholeIn := fun excitation system regime =>
    excitation = framework.quasihole ∧
      system = framework.electronGas ∧
        regime = framework.bulkRegime ∧
          framework.excitationRepresentedBy
              excitation framework.oneQuasiholeState ∧
            framework.excitationLocalizedAt
              excitation framework.movingQuasiholePosition

def fractionalHallQuasiholeChargeModel
    (framework : FractionalStatisticsFramework T) :
    FractionalHallQuasiholeChargeModel
      T.System T.Excitation T.Regime :=
  framework.toFractionalHallQuasiholeChargeContext.calculationModel

theorem fractional_hall_quasihole_charge_model_retains_paper_semantics
    (framework : FractionalStatisticsFramework T) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeChargeSemanticsAt
        framework.fractionalHallQuasiholeChargeModel :=
  rfl

/-!
Physical Review Letters pp. 722-723, equations (4)-(10): the source relation
retains the normalized quasihole state, adiabatic state-inner-product phase,
density decomposition, and electromagnetic phase matching. It stores neither
an established cycle phase nor a shared fractional-charge endpoint.
-/
def arovasFractionalHallChargeDerivationObtains
    (framework : FractionalStatisticsFramework T) :
    ArovasFractionalHallChargeDerivation -> Prop
  | .normalizedDensityBerryPhaseAndElectromagneticLoopMatching =>
      framework.QuantumHallStateSetup ∧
        framework.QuasiparticleStateCalculation ∧
          framework.admissibleExcitation
              framework.quasihole framework.bulkRegime ∧
            framework.AdiabaticTransportSetup ∧
              framework.AdiabaticTheoremCalculation ∧
                framework.DensityPhaseCalculation ∧
                  framework.QuasiholeChargeCalculation ∧
                    FractionalHallQuasiholeChargeContext.ProperFractionAt
                        framework.filling ∧
                    FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
                        framework.electronChargeMagnitude

theorem arovas_fractional_charge_source_makes_shared_charge_route_applicable
    (framework : FractionalStatisticsFramework T)
    (source :
      framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching) :
    (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
      |>.FunctionalAssignmentRouteApplicableAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime) :=
  framework.admissible_excitation_makes_shared_charge_route_applicable
    source.2.2.1

/--
The normalized density-phase and electromagnetic-loop matching derivation
realizes the source-sensitive base charge explanation without consuming the
fractional-charge endpoint.
-/
theorem
    normalized_density_phase_matching_realizes_source_structural_functional_charge_assignment_explanation
    (framework : FractionalStatisticsFramework T)
    (source :
      framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching) :
    (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
      |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime)
          .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
            framework.arovasFractionalHallChargeDerivationObtains :=
  (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
    |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
      .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
        framework.arovasFractionalHallChargeDerivationObtains
          source
          (framework
            |>.arovas_fractional_charge_source_makes_shared_charge_route_applicable
              source)

def toFractionalHallQuasiholeChargeInterpretation
    (framework : FractionalStatisticsFramework T) :
    FractionalHallQuasiholeChargeInterpretation
      (FractionalStatisticsFramework T) T.Excitation
        T.System T.Excitation T.Regime where
  theoryUsesFractionalChargeModel := fun theory model =>
    theory = framework ∧
      model = framework.fractionalHallQuasiholeChargeModel
  fractionalChargeModelRepresentsWorld := fun model world =>
    model = framework.fractionalHallQuasiholeChargeModel ∧
      world = framework.quasihole ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.HallQuasiholeSetupAt
            framework.fractionalHallQuasiholeChargeModel)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.fractionalHallQuasiholeChargeModel ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = framework.quasihole ∧
      model = framework.fractionalHallQuasiholeChargeModel ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.ClaimHoldsAt model claim)

theorem selected_quasihole_realizes_shared_hall_quasihole_setup
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.HallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel := by
  have selected :=
    framework.selected_wavefunctions_realize_localized_excitations
      stateSetup stateCalculation
  exact
    ⟨⟨rfl, rfl, rfl, stateSetup.1, stateSetup.2.2.2.2.1,
        stateSetup.2.2.2.2.2⟩,
      ⟨rfl, rfl, rfl, selected.1, selected.2.2.1⟩⟩

theorem density_phase_matching_inputs_make_shared_fractional_charge_route_applicable
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (adiabaticSetup : framework.AdiabaticTransportSetup)
    (adiabaticCalculation : framework.AdiabaticTheoremCalculation)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.FractionalHallQuasiholeChargeRouteApplicableAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_quasihole_realizes_shared_hall_quasihole_setup
      stateSetup stateCalculation
  have establishedPhase :=
    framework.adiabatic_transport_establishes_shared_cycle_phase
      adiabaticSetup adiabaticCalculation
  have chargeResult := chargeCalculation establishedPhase density
  have exactValue := chargeResult.2.2.2
  have assignment :=
    framework.admissible_excitation_establishes_shared_charge_assignment
      admissible
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _ _ _
    exact exactValue
  exact
    shared.setup_assignment_and_calculation_make_route_applicable
      framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
      setup proper positive assignment sharedCalculation

theorem adiabatic_phase_matching_realizes_shared_fractional_hall_quasihole_charge
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (establishedPhase :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.EstablishedFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_quasihole_realizes_shared_hall_quasihole_setup
      stateSetup stateCalculation
  have chargeResult := chargeCalculation establishedPhase density
  have exactValue := chargeResult.2.2.2
  have assignment :=
    framework.admissible_excitation_establishes_shared_charge_assignment
      admissible
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _ _ _
    exact exactValue
  exact
    shared.applicable_route_establishes_fractional_hall_quasihole_charge
      (shared.setup_assignment_and_calculation_make_route_applicable
        framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
        setup proper positive assignment sharedCalculation)

theorem
    adiabatic_phase_matching_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (establishedPhase :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.NonvacuousFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
      (framework
        |>.adiabatic_phase_matching_realizes_shared_fractional_hall_quasihole_charge
          stateSetup stateCalculation admissible establishedPhase density
            chargeCalculation proper positive)

/--
The adiabatic electromagnetic phase-matching route independently realizes the
shared structural charge explanation. Exchange statistics remains downstream.
-/
theorem adiabatic_phase_matching_realizes_structural_fractional_hall_charge_explanation
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (establishedPhase :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_realizes_structural_explanation
      (framework
        |>.adiabatic_phase_matching_realizes_shared_fractional_hall_quasihole_charge
          stateSetup stateCalculation admissible establishedPhase density
            chargeCalculation proper positive)

/-!
The normalized adiabatic state, density phase, and electromagnetic matching
inputs realize Arovas-Schrieffer-Wilczek's source-sensitive charge explanation
before the exchange-statistics route is introduced.
-/
theorem
    density_phase_matching_inputs_realize_source_structural_fractional_hall_charge_explanation
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (adiabaticSetup : framework.AdiabaticTransportSetup)
    (adiabaticCalculation : framework.AdiabaticTheoremCalculation)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectSourceStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel
          .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
            framework.arovasFractionalHallChargeDerivationObtains :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
      .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
        framework.arovasFractionalHallChargeDerivationObtains
          ⟨stateSetup, stateCalculation, admissible, adiabaticSetup,
            adiabaticCalculation, density, chargeCalculation, proper,
            positive⟩
          (framework
            |>.density_phase_matching_inputs_make_shared_fractional_charge_route_applicable
              stateSetup stateCalculation admissible adiabaticSetup
                adiabaticCalculation density chargeCalculation proper positive)

/--
Arovas-Schrieffer-Wilczek's joining route retains the normalized selected
quasihole, the nondynamical state-inner-product phase, its traversal-time
independence, the actual density decomposition and large-loop correction
control, electromagnetic phase matching, and the exact filling-charge
equation. Two-hole encircling and exchange remain separate later routes.
-/
def arovasFunctionalFractionalChargeHandoffDerivationObtains
    (framework : FractionalStatisticsFramework T) :
    ArovasFunctionalFractionalChargeHandoffDerivation → Prop
  | .normalizedDensityDecompositionLargeLoopAndElectromagneticPhaseMatching =>
      framework.arovasFractionalHallChargeDerivationObtains
          .normalizedDensityBerryPhaseAndElectromagneticLoopMatching ∧
        framework.stateNormalized framework.oneQuasiholeState ∧
          framework.adiabaticPhaseSeparateFromDynamicalPhase
              framework.quasiholeHamiltonian framework.oneQuasiholeState
                framework.transportLoop framework.singleQuasiholeLoopPhase ∧
            framework.adiabaticPhaseIndependentOfTraversalDuration
                framework.singleQuasiholeLoopPhase framework.transportLoop ∧
              framework.phaseDerivativeEqualsStateInnerProduct
                  framework.oneQuasiholeState
                    framework.movingQuasiholePosition framework.transportLoop ∧
                framework.DensityPhaseCalculation ∧
                  framework.electromagneticLoopPhase
                      (framework.chargeMagnitudeAt
                        framework.quasihole framework.bulkRegime)
                      framework.loopFlux framework.singleQuasiholeLoopPhase ∧
                    framework.adiabaticPhaseMatchedToElectromagneticPhase
                        framework.singleQuasiholeLoopPhase
                          framework.singleQuasiholeLoopPhase ∧
                      framework.chargeIdentificationCalculation
                          framework.singleQuasiholeLoopPhase
                            framework.loopFlux
                              (framework.chargeMagnitudeAt
                                framework.quasihole framework.bulkRegime) ∧
                        framework.chargeMagnitudeAt
                            framework.quasihole framework.bulkRegime =
                          framework.filling * framework.electronChargeMagnitude

/--
The normalized one-hole Berry-density calculation realizes source-sensitive
fractional charge. Its actual density witness, finite-loop correction
qualification, nondynamical phase, and electromagnetic matching remain
distinct from Laughlin's plasma and orbital-counting derivations.
-/
theorem
    normalized_berry_density_and_electromagnetic_matching_realize_source_sensitive_fractional_hall_charge
    (framework : FractionalStatisticsFramework T)
    (source :
      framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime)
        framework.fractionalHallQuasiholeChargeModel
          .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
            framework.arovasFractionalHallChargeDerivationObtains
          .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
            framework.arovasFractionalHallChargeDerivationObtains
          .normalizedDensityDecompositionLargeLoopAndElectromagneticPhaseMatching
            framework.arovasFunctionalFractionalChargeHandoffDerivationObtains := by
  obtain ⟨stateSetup, stateCalculation, admissible,
    adiabaticSetup, adiabaticCalculation, density,
    chargeCalculation, proper, positive⟩ := source
  have realizedSource :
      framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching :=
    ⟨stateSetup, stateCalculation, admissible,
      adiabaticSetup, adiabaticCalculation, density,
      chargeCalculation, proper, positive⟩
  have adiabaticResult := adiabaticCalculation adiabaticSetup
  have establishedPhase :=
    framework.adiabatic_transport_establishes_shared_cycle_phase
      adiabaticSetup adiabaticCalculation
  have chargeResult := chargeCalculation establishedPhase density
  have fractional :=
    framework
      |>.adiabatic_phase_matching_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
        stateSetup stateCalculation admissible establishedPhase density
          chargeCalculation proper positive
  have chargeExplanation :=
    framework
      |>.normalized_density_phase_matching_realizes_source_structural_functional_charge_assignment_explanation
        realizedSource
  have hallExplanation :=
    framework
      |>.density_phase_matching_inputs_realize_source_structural_fractional_hall_charge_explanation
        stateSetup stateCalculation admissible adiabaticSetup
          adiabaticCalculation density chargeCalculation proper positive
  apply
    framework.toFractionalHallQuasiholeChargeContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_fractional_hall_charge
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
        framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityBerryPhaseAndElectromagneticLoopMatching
        framework.arovasFractionalHallChargeDerivationObtains
        .normalizedDensityDecompositionLargeLoopAndElectromagneticPhaseMatching
        framework.arovasFunctionalFractionalChargeHandoffDerivationObtains
  · exact
      framework.excitation_charge_model_retains_paper_semantics
        framework.quasihole framework.bulkRegime
  · exact framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
  · rfl
  · exact fractional
  · exact chargeExplanation
  · exact hallExplanation
  · exact
      ⟨realizedSource, adiabaticSetup.2.1,
        adiabaticResult.2.2.1, adiabaticResult.2.2.2.1,
        adiabaticResult.2.2.2.2, density, chargeResult.1,
        chargeResult.2.1, chargeResult.2.2.1,
        chargeResult.2.2.2⟩

theorem arovas_inputs_realize_selected_fractional_hall_quasihole_setup
    (framework : FractionalStatisticsFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel :=
  ⟨framework.fractional_hall_quasihole_charge_model_retains_paper_semantics,
    setup, proper, positive⟩

theorem established_fractional_charge_establishes_shared_grounding
    (framework : FractionalStatisticsFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.TheoryModelGroundingAt
        framework.toFractionalHallQuasiholeChargeInterpretation
        framework framework.quasihole
          framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  let interpretation := framework.toFractionalHallQuasiholeChargeInterpretation
  apply shared.theory_model_inputs_establish_grounding interpretation
  · exact
      framework.arovas_inputs_realize_selected_fractional_hall_quasihole_setup
        setup proper positive
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem adiabatic_phase_matching_establishes_grounded_shared_fractional_charge
    (framework : FractionalStatisticsFramework T)
    (stateSetup : framework.QuantumHallStateSetup)
    (stateCalculation : framework.QuasiparticleStateCalculation)
    (admissible :
      framework.admissibleExcitation
        framework.quasihole framework.bulkRegime)
    (establishedPhase :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel)
    (density : framework.DensityPhaseCalculation)
    (chargeCalculation : framework.QuasiholeChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.filling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.TheoryModelGroundedFractionalHallQuasiholeChargeAt
        framework.toFractionalHallQuasiholeChargeInterpretation
        framework framework.quasihole
          framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_quasihole_realizes_shared_hall_quasihole_setup
      stateSetup stateCalculation
  have established :=
    framework
      |>.adiabatic_phase_matching_realizes_shared_fractional_hall_quasihole_charge
        stateSetup stateCalculation admissible establishedPhase density
          chargeCalculation proper positive
  exact
    shared
      |>.established_fractional_charge_and_grounding_establish_grounded_result
        established
        (framework
          |>.established_fractional_charge_establishes_shared_grounding
            setup proper positive)

theorem grounded_arovas_fractional_charge_transfers_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    (grounded :
      framework.toFractionalHallQuasiholeChargeContext
        |>.TheoryModelGroundedFractionalHallQuasiholeChargeAt
          framework.toFractionalHallQuasiholeChargeInterpretation
          framework framework.quasihole
            framework.fractionalHallQuasiholeChargeModel) :
    ∀ claim : FractionalHallQuasiholeChargeClaim,
      (framework.toFractionalHallQuasiholeChargeContext
        |>.toTheoryModelContext
          framework.toFractionalHallQuasiholeChargeInterpretation
        |>.theoryEntails
          (framework.toFractionalHallQuasiholeChargeContext.theoryAt
            framework framework.fractionalHallQuasiholeChargeModel)
          claim ()) ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.toTheoryModelContext
            framework.toFractionalHallQuasiholeChargeInterpretation
          |>.trueIn
            (framework.toFractionalHallQuasiholeChargeContext.worldAt
              framework.quasihole
                framework.fractionalHallQuasiholeChargeModel)
            claim ()) :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.grounded_fractional_charge_transfers_every_claim_to_theory_and_world
      framework.toFractionalHallQuasiholeChargeInterpretation grounded

def QuasiparticleChargeCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.excitationRepresentedBy
      framework.quasiparticle framework.quasiparticleState →
    framework.oppositeQuasiparticleChargeCalculation
        framework.quasiparticleState framework.filling
          (framework.chargeMagnitudeAt
            framework.quasiparticle framework.bulkRegime) ∧
      framework.chargeMagnitudeAt
          framework.quasiparticle framework.bulkRegime =
        -(framework.filling * framework.electronChargeMagnitude)

def QuasiparticleOppositeChargeSector
    (framework : FractionalStatisticsFramework T) : Prop :=
  (framework.excitationChargeContext
    framework.quasiparticle framework.bulkRegime).OccupiesChargeSectorAt
      framework.quasiparticle
        (-(framework.filling * framework.electronChargeMagnitude))
          framework.bulkRegime

theorem quasiparticle_calculation_identifies_opposite_charge
    (framework : FractionalStatisticsFramework T)
    (represented :
      framework.excitationRepresentedBy
        framework.quasiparticle framework.quasiparticleState)
    (admissible :
      framework.admissibleExcitation
        framework.quasiparticle framework.bulkRegime)
    (calculation : framework.QuasiparticleChargeCalculation) :
    framework.QuasiparticleOppositeChargeSector := by
  have chargeResult := calculation represented
  have assignment :=
    framework.admissible_excitation_establishes_shared_charge_assignment
      admissible
  have sectorRaw :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasiparticle framework.bulkRegime)
      assignment
  have sector :
      (framework.excitationChargeContext
        framework.quasiparticle framework.bulkRegime).OccupiesChargeSectorAt
        framework.quasiparticle
          (framework.chargeMagnitudeAt
            framework.quasiparticle framework.bulkRegime)
          framework.bulkRegime := by
    simpa [excitationChargeModel, excitationChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction] using sectorRaw
  exact
    ⟨sector.1, sector.2.1,
      sector.2.2.trans chargeResult.2⟩

def TwoQuasiholeConfigurationSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.twoQuasiholeWavefunction
      framework.twoQuasiholeState framework.laughlinGroundState
        framework.movingQuasiholePosition
          framework.secondQuasiholeInside ∧
    framework.secondQuasiholeWellOutsideLoop
      framework.secondQuasiholeOutside framework.transportLoop ∧
    framework.secondQuasiholeWellInsideLoop
      framework.secondQuasiholeInside framework.transportLoop ∧
    framework.quasiholesWellSeparated
      framework.movingQuasiholePosition
        framework.secondQuasiholeInside ∧
    framework.twoQuasiholeStateRepresentsIdenticalPair
      framework.twoQuasiholeState ∧
    framework.twoQuasiholePairRestrictedToPlane
      framework.electronGas framework.twoQuasiholeState
        framework.separatedQuasiholeRegime ∧
    framework.fullWindingPathForTwoQuasiholes
      framework.twoQuasiholeState framework.transportLoop ∧
    framework.exchangePathForTwoQuasiholes
      framework.twoQuasiholeState framework.exchangePath ∧
    framework.twoExchangesTraceFullWinding
      framework.exchangePath framework.transportLoop

def TwoQuasiholeStatisticsSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  (framework.toAdiabaticCyclePhaseContext
      |>.EstablishedAdiabaticCyclePhaseAt
        framework.adiabaticCyclePhaseModel) ∧
    framework.TwoQuasiholeConfigurationSetup

def TwoQuasiholePhaseCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.TwoQuasiholeStatisticsSetup →
    framework.outsideHoleLeavesLoopPhaseUnchanged
        framework.twoQuasiholeState framework.secondQuasiholeOutside
          framework.secondHoleOutsidePhase ∧
      framework.secondHoleOutsidePhase =
        framework.singleQuasiholeLoopPhase ∧
      framework.insideHoleChangesEnclosedElectronNumberBy
        framework.twoQuasiholeState framework.secondQuasiholeInside
          (-framework.filling) ∧
      framework.insideOutsidePhaseDifference
        framework.secondHoleInsidePhase framework.secondHoleOutsidePhase
          framework.encirclingStatisticalPhase ∧
      framework.encirclingStatisticalPhase =
        2 * Real.pi * framework.filling ∧
      framework.encirclingPhaseIsTwiceExchangePhase
        framework.encirclingStatisticalPhase framework.exchangePhase ∧
      framework.encirclingStatisticalPhase =
        2 * framework.exchangePhase

def ExchangePhaseResult
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.encirclingStatisticalPhase =
      2 * Real.pi * framework.filling ∧
    framework.exchangePhase = Real.pi * framework.filling

theorem two_quasihole_comparison_identifies_exchange_phase
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation) :
    framework.ExchangePhaseResult := by
  have result := calculation setup
  constructor
  · exact result.2.2.2.2.1
  · have encircling := result.2.2.2.2.1
    have exchange := result.2.2.2.2.2.2
    linarith

def StatisticsClassificationBridge
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.ExchangePhaseResult →
    (framework.filling = 1 →
      framework.exchangePhaseHasFermionicStatistics
        framework.exchangePhase) ∧
    (framework.nonintegralFilling framework.filling →
      framework.exchangePhaseHasFractionalStatistics
        framework.exchangePhase)

/-- Narrow nonintegral-filling classification needed by the shared endpoint. -/
def AdiabaticEncirclingFractionalStatisticsClassification
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.ExchangePhaseResult ->
    framework.nonintegralFilling framework.filling ->
      framework.exchangePhaseHasFractionalStatistics framework.exchangePhase

/-- The broader statistics bridge supplies the narrow source classification. -/
theorem
    statistics_classification_bridge_supplies_adiabatic_encircling_classification
    (framework : FractionalStatisticsFramework T)
    (bridge : framework.StatisticsClassificationBridge) :
    framework.AdiabaticEncirclingFractionalStatisticsClassification :=
  fun exchange nonintegral => (bridge exchange).2 nonintegral

/--
Raw source premises for Arovas-Schrieffer-Wilczek 1984 p. 723, equation (12).
They retain the established adiabatic predecessor, separated two-quasihole
configuration, encircling-phase calculation, and nonintegral-filling
classification, but no shared route, established exchange endpoint, Hall
charge conclusion, statistical vector potential, or topological-order claim.
-/
def ArovasPlanarExchangeDerivationObtains
    (framework : FractionalStatisticsFramework T) :
    ArovasPlanarExchangeDerivation -> Prop
  | .adiabaticEncirclingPhaseAndExchangeHalfPhase =>
      framework.TwoQuasiholeStatisticsSetup ∧
        framework.TwoQuasiholePhaseCalculation ∧
          framework.nonintegralFilling framework.filling ∧
            framework.AdiabaticEncirclingFractionalStatisticsClassification

theorem nonintegral_filling_establishes_fractional_statistics
    (framework : FractionalStatisticsFramework T)
    (exchange : framework.ExchangePhaseResult)
    (nonintegral :
      framework.nonintegralFilling framework.filling)
    (bridge : framework.StatisticsClassificationBridge) :
    framework.exchangePhaseHasFractionalStatistics
      framework.exchangePhase :=
  (bridge exchange).2 nonintegral

theorem unit_filling_recovers_fermionic_statistics
    (framework : FractionalStatisticsFramework T)
    (exchange : framework.ExchangePhaseResult)
    (unitFilling : framework.filling = 1)
    (bridge : framework.StatisticsClassificationBridge) :
    framework.exchangePhaseHasFermionicStatistics
      framework.exchangePhase :=
  (bridge exchange).1 unitFilling

theorem two_quasihole_inputs_make_shared_planar_exchange_route_applicable
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral :
      framework.nonintegralFilling framework.filling)
    (classification : framework.StatisticsClassificationBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.RouteApplicableAt
        framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have sharedSetup :
      shared.SelectedSetupAt framework.planarExchangeStatisticsModel :=
    framework.two_quasihole_setup_realizes_shared_selected_exchange_setup
      setup.2.2.2.2.2.1 setup.2.2.2.2.2.2.1
        setup.2.2.2.2.2.2.2.1 setup.2.2.2.2.2.2.2.2.1
          setup.2.2.2.2.2.2.2.2.2
  have exchangeResult :=
    framework.two_quasihole_comparison_identifies_exchange_phase
      setup calculation
  have phaseCalculation :
      shared.PhaseCalculationAt framework.planarExchangeStatisticsModel := by
    intro _data
    have calculationResult := calculation setup
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      ⟨⟨rfl, rfl, rfl, rfl, rfl, exchangeResult.1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, exchangeResult.2⟩,
        ⟨rfl, rfl, calculationResult.2.2.2.2.2.1,
          calculationResult.2.2.2.2.2.2⟩⟩
  have fractional :=
    framework.nonintegral_filling_establishes_fractional_statistics
      exchangeResult nonintegral classification
  have classificationBridge :
      shared.FractionalStatisticsBridgeAt
        framework.planarExchangeStatisticsModel := by
    intro _dataAndPhases
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      (⟨rfl, rfl, rfl, fractional⟩)
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSetup phaseCalculation classificationBridge

theorem two_quasihole_route_realizes_shared_planar_exchange_statistics
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral :
      framework.nonintegralFilling framework.filling)
    (classification : framework.StatisticsClassificationBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.EstablishedPlanarExchangeStatisticsAt
        framework.planarExchangeStatisticsModel :=
  framework.toPlanarExchangeStatisticsContext
    |>.applicable_route_establishes_planar_exchange_statistics
      (framework
        |>.two_quasihole_inputs_make_shared_planar_exchange_route_applicable
          setup calculation nonintegral classification)

/--
The p. 723 adiabatic encircling and exchange-half-phase inputs execute
directly into the common route without the Hall-charge or statistical-vector-
potential conclusions.
-/
theorem
    adiabatic_encircling_inputs_make_shared_planar_exchange_route_applicable
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral : framework.nonintegralFilling framework.filling)
    (classification :
      framework.AdiabaticEncirclingFractionalStatisticsClassification) :
    framework.toPlanarExchangeStatisticsContext
      |>.RouteApplicableAt framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have sharedSetup :
      shared.SelectedSetupAt framework.planarExchangeStatisticsModel :=
    framework.two_quasihole_setup_realizes_shared_selected_exchange_setup
      setup.2.2.2.2.2.1 setup.2.2.2.2.2.2.1
        setup.2.2.2.2.2.2.2.1 setup.2.2.2.2.2.2.2.2.1
          setup.2.2.2.2.2.2.2.2.2
  have exchangeResult :=
    framework.two_quasihole_comparison_identifies_exchange_phase
      setup calculation
  have phaseCalculation :
      shared.PhaseCalculationAt framework.planarExchangeStatisticsModel := by
    intro _data
    have calculationResult := calculation setup
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      ⟨⟨rfl, rfl, rfl, rfl, rfl, exchangeResult.1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, exchangeResult.2⟩,
        ⟨rfl, rfl, calculationResult.2.2.2.2.2.1,
          calculationResult.2.2.2.2.2.2⟩⟩
  have fractional := classification exchangeResult nonintegral
  have classificationBridge :
      shared.FractionalStatisticsBridgeAt
        framework.planarExchangeStatisticsModel := by
    intro _dataAndPhases
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      (⟨rfl, rfl, rfl, fractional⟩)
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSetup phaseCalculation classificationBridge

theorem two_quasihole_route_exhibits_nonvacuous_shared_planar_exchange_statistics
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral :
      framework.nonintegralFilling framework.filling)
    (classification : framework.StatisticsClassificationBridge) :
    framework.planarExchangeStatisticsModel
      |>.NonvacuousPlanarExchangeStatisticsAt :=
  framework.toPlanarExchangeStatisticsContext
    |>.established_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics
      (framework
        |>.two_quasihole_route_realizes_shared_planar_exchange_statistics
          setup calculation nonintegral classification)

/--
The two-quasihole encircling/exchange calculation and nonintegral-filling
classification bridge realize the shared structural explanation. Hall charge,
electromagnetic response, and topological-order claims remain paper-local.
-/
theorem
    two_quasihole_route_realizes_structural_planar_exchange_statistics_explanation
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral : framework.nonintegralFilling framework.filling)
    (classification : framework.StatisticsClassificationBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.DirectStructuralPlanarExchangeStatisticsExplanationAt
        framework.planarExchangeStatisticsModel :=
  framework.toPlanarExchangeStatisticsContext
    |>.applicable_route_realizes_structural_planar_exchange_statistics
      (framework
        |>.two_quasihole_inputs_make_shared_planar_exchange_route_applicable
        setup calculation nonintegral classification)

/--
The exact two-quasihole adiabatic encircling derivation realizes a
source-sensitive fractional-statistics explanation. It consumes neither Hall
charge nor an established shared exchange endpoint.
-/
theorem
    adiabatic_encircling_inputs_realize_source_structural_planar_exchange_statistics_explanation
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral : framework.nonintegralFilling framework.filling)
    (classification :
      framework.AdiabaticEncirclingFractionalStatisticsClassification) :
    framework.toPlanarExchangeStatisticsContext
      |>.SourceStructuralPlanarExchangeStatisticsExplanationAt
        framework.planarExchangeStatisticsModel
        .adiabaticEncirclingPhaseAndExchangeHalfPhase
        framework.ArovasPlanarExchangeDerivationObtains := by
  have sourceRealized :
      framework.ArovasPlanarExchangeDerivationObtains
        .adiabaticEncirclingPhaseAndExchangeHalfPhase :=
    ⟨setup, calculation, nonintegral, classification⟩
  exact
    framework.toPlanarExchangeStatisticsContext
      |>.source_derivation_and_applicable_route_realize_source_structural_planar_exchange_statistics
        .adiabaticEncirclingPhaseAndExchangeHalfPhase
        framework.ArovasPlanarExchangeDerivationObtains
        sourceRealized
        (framework
          |>.adiabatic_encircling_inputs_make_shared_planar_exchange_route_applicable
            setup calculation nonintegral classification)

theorem two_quasihole_exchange_model_inputs_establish_theory_model_grounding
    (framework : FractionalStatisticsFramework T)
    (separated :
      framework.quasiholesWellSeparated
        framework.movingQuasiholePosition framework.secondQuasiholeInside)
    (wavefunction :
      framework.twoQuasiholeWavefunction
        framework.twoQuasiholeState framework.laughlinGroundState
          framework.movingQuasiholePosition framework.secondQuasiholeInside)
    (outside :
      framework.secondQuasiholeWellOutsideLoop
        framework.secondQuasiholeOutside framework.transportLoop)
    (inside :
      framework.secondQuasiholeWellInsideLoop
        framework.secondQuasiholeInside framework.transportLoop)
    (identical :
      framework.twoQuasiholeStateRepresentsIdenticalPair
        framework.twoQuasiholeState)
    (planar :
      framework.twoQuasiholePairRestrictedToPlane
        framework.electronGas framework.twoQuasiholeState
          framework.separatedQuasiholeRegime)
    (fullPath :
      framework.fullWindingPathForTwoQuasiholes
        framework.twoQuasiholeState framework.transportLoop)
    (exchangePath :
      framework.exchangePathForTwoQuasiholes
        framework.twoQuasiholeState framework.exchangePath)
    (twice :
      framework.twoExchangesTraceFullWinding
        framework.exchangePath framework.transportLoop) :
    framework.toPlanarExchangeStatisticsContext
      |>.TheoryModelGroundingAt
        framework.toPlanarExchangeStatisticsInterpretation
          .hallQuasiholeExchangeStatistics
            .selectedTwoQuasiholeConfiguration
              framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toPlanarExchangeStatisticsInterpretation
  · exact
      framework.two_quasihole_setup_realizes_shared_selected_exchange_setup
        identical planar fullPath exchangePath twice
  · exact ⟨rfl, rfl, separated⟩
  · exact
      ⟨rfl, rfl, wavefunction, outside, inside, identical, planar, fullPath,
        exchangePath, twice⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem two_quasihole_route_establishes_theory_model_grounded_exchange_statistics
    (framework : FractionalStatisticsFramework T)
    (setup : framework.TwoQuasiholeStatisticsSetup)
    (calculation : framework.TwoQuasiholePhaseCalculation)
    (nonintegral :
      framework.nonintegralFilling framework.filling)
    (classification : framework.StatisticsClassificationBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.TheoryModelGroundedPlanarExchangeStatisticsAt
        framework.toPlanarExchangeStatisticsInterpretation
          .hallQuasiholeExchangeStatistics
            .selectedTwoQuasiholeConfiguration
              framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have established :=
    framework.two_quasihole_route_realizes_shared_planar_exchange_statistics
      setup calculation nonintegral classification
  rcases setup with
    ⟨_adiabatic, wavefunction, outside, inside, separated, identical, planar,
      fullPath, exchangePath, twice⟩
  exact
    shared
      |>.established_exchange_statistics_and_grounding_establish_grounded_result
        framework.toPlanarExchangeStatisticsInterpretation
        established
        (framework.two_quasihole_exchange_model_inputs_establish_theory_model_grounding
          separated wavefunction outside inside identical planar fullPath
            exchangePath twice)

theorem grounded_two_quasihole_exchange_transfers_every_shared_claim
    (framework : FractionalStatisticsFramework T)
    (grounded :
      framework.toPlanarExchangeStatisticsContext
        |>.TheoryModelGroundedPlanarExchangeStatisticsAt
          framework.toPlanarExchangeStatisticsInterpretation
          .hallQuasiholeExchangeStatistics
          .selectedTwoQuasiholeConfiguration
          framework.planarExchangeStatisticsModel) :
    ∀ claim : PlanarExchangeStatisticsClaim,
      (framework.toPlanarExchangeStatisticsContext.toTheoryModelContext
        framework.toPlanarExchangeStatisticsInterpretation
        |>.theoryEntails
          (planarExchangeStatisticsTheoryAt
            ArovasExchangeTheory.hallQuasiholeExchangeStatistics
              framework.planarExchangeStatisticsModel)
          claim ()) ∧
        (framework.toPlanarExchangeStatisticsContext.toTheoryModelContext
          framework.toPlanarExchangeStatisticsInterpretation
          |>.trueIn
            (planarExchangeStatisticsWorldAt
              ArovasExchangeWorld.selectedTwoQuasiholeConfiguration
                framework.planarExchangeStatisticsModel)
            claim ()) :=
  framework.toPlanarExchangeStatisticsContext
    |>.grounded_exchange_statistics_transfers_all_claims_to_theory_and_world
      grounded

def ThirdQuasiholePathAssessment
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.thirdQuasiholeNearby
      framework.movingQuasiholePosition framework.secondQuasiholeInside
        framework.secondQuasiholeOutside →
    framework.exchangePhaseDependsOnPathWithThirdQuasihole
        framework.twoQuasiholeState framework.transportLoop ∧
      ¬framework.pairPermutationClassificationSufficient
        framework.twoQuasiholeState

theorem nearby_third_quasihole_rejects_bare_pair_permutation_classification
    (framework : FractionalStatisticsFramework T)
    (nearby :
      framework.thirdQuasiholeNearby
        framework.movingQuasiholePosition framework.secondQuasiholeInside
          framework.secondQuasiholeOutside)
    (assessment : framework.ThirdQuasiholePathAssessment) :
    framework.exchangePhaseDependsOnPathWithThirdQuasihole
        framework.twoQuasiholeState framework.transportLoop ∧
      ¬framework.pairPermutationClassificationSufficient
        framework.twoQuasiholeState :=
  assessment nearby

def StatisticalPotentialSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.QuasiholeFractionalChargeSector ∧
    framework.ExchangePhaseResult ∧
      framework.exchangePhaseHasFractionalStatistics
        framework.exchangePhase

/--
The selected p. 723 readout binds equations (13)-(14) to the paper's
statistical vector potential, second quasihole, quasihole charge, flux
quantum, filling, and encircling phase.
-/
def SelectedStatisticalPotentialFormulaAt
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.statisticalPotentialFormulaReadout.selectedPotential =
      framework.statisticalVectorPotential ∧
    framework.statisticalPotentialFormulaReadout.selectedSourcePosition =
      framework.secondQuasiholeInside ∧
    framework.statisticalPotentialFormulaReadout.hbarValue =
      framework.hbarValue ∧
    framework.statisticalPotentialFormulaReadout.speedOfLightValue =
      framework.speedOfLightValue ∧
    framework.statisticalPotentialFormulaReadout.selectedChargeValue =
      framework.chargeMagnitudeAt framework.quasihole framework.bulkRegime ∧
    framework.statisticalPotentialFormulaReadout.fluxQuantumValue =
      framework.fluxQuantum ∧
    framework.statisticalPotentialFormulaReadout.fermionicFluxValue =
      framework.fermionicStatisticalFluxValue ∧
    framework.statisticalPotentialFormulaReadout.fillingValue =
      framework.filling ∧
    framework.statisticalPotentialFormulaReadout.encirclingPhaseValue =
      framework.encirclingStatisticalPhase ∧
    framework.statisticalPotentialFormulaReadout.SourceFormulaAt

def StatisticalPotentialCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.StatisticalPotentialSetup →
    framework.SelectedStatisticalPotentialFormulaAt ∧
      framework.statisticalPotentialHasNoIndependentDynamics
          framework.statisticalVectorPotential ∧
        framework.statisticalPotentialCirculationGivesPhase
          framework.statisticalVectorPotential
            framework.secondQuasiholeInside
              framework.encirclingStatisticalPhase ∧
        framework.statisticalPotentialHasInverseSeparationForm
          framework.statisticalVectorPotential ∧
        framework.conventionalStatisticsWithPotentialEquivalent
          framework.twoQuasiholeState framework.statisticalVectorPotential

/-- The statistical-potential setup exposes the literal p. 723 equations. -/
theorem statistical_potential_calculation_retains_equations_thirteen_and_fourteen
    (framework : FractionalStatisticsFramework T)
    (setup : framework.StatisticalPotentialSetup)
    (calculation : framework.StatisticalPotentialCalculation) :
    framework.SelectedStatisticalPotentialFormulaAt :=
  (calculation setup).1

theorem nondynamical_statistical_potential_reexpresses_fractional_statistics
    (framework : FractionalStatisticsFramework T)
    (setup : framework.StatisticalPotentialSetup)
    (calculation : framework.StatisticalPotentialCalculation) :
    framework.SelectedStatisticalPotentialFormulaAt ∧
      framework.statisticalPotentialHasNoIndependentDynamics
          framework.statisticalVectorPotential ∧
        framework.statisticalPotentialCirculationGivesPhase
          framework.statisticalVectorPotential
            framework.secondQuasiholeInside
              framework.encirclingStatisticalPhase ∧
        framework.statisticalPotentialHasInverseSeparationForm
          framework.statisticalVectorPotential ∧
        framework.conventionalStatisticsWithPotentialEquivalent
          framework.twoQuasiholeState framework.statisticalVectorPotential := by
  have result := calculation setup
  exact result

namespace Countermodels

def HasNamedStatisticalPotentialAt
    (readout : StatisticalPotentialFormulaReadout Bool Bool) : Prop :=
  readout.selectedPotential = true ∧
    readout.coordinateAt true ≠
      readout.coordinateAt readout.selectedSourcePosition

def wrongStatisticalPotentialFormulaReadout :
    StatisticalPotentialFormulaReadout Bool Bool where
  selectedPotential := true
  selectedSourcePosition := false
  hbarValue := 1
  speedOfLightValue := 1
  selectedChargeValue := 1
  fluxQuantumValue := 1
  fermionicFluxValue := 0
  fillingValue := 1
  encirclingPhaseValue := 0
  coordinateAt := fun probe => if probe then (1, 0) else (0, 0)
  potentialCoordinateAt := fun _potential _probe => (0, 0)
  circulationValueAt := fun _potential _source => 0

theorem a_named_statistical_potential_does_not_supply_equations_thirteen_and_fourteen :
    HasNamedStatisticalPotentialAt
        wrongStatisticalPotentialFormulaReadout ∧
      ¬wrongStatisticalPotentialFormulaReadout.EquationThirteenAt ∧
        ¬wrongStatisticalPotentialFormulaReadout.EquationFourteenAt ∧
          ¬wrongStatisticalPotentialFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [HasNamedStatisticalPotentialAt,
      wrongStatisticalPotentialFormulaReadout]
  constructor
  · norm_num [wrongStatisticalPotentialFormulaReadout,
      StatisticalPotentialFormulaReadout.EquationThirteenAt,
      Real.pi_ne_zero]
  constructor
  · intro formula
    have atProbe := formula true (by decide)
    norm_num [wrongStatisticalPotentialFormulaReadout,
      StatisticalPotentialFormulaReadout.SquaredSeparationAt,
      StatisticalPotentialFormulaReadout.DisplacementXAt,
      StatisticalPotentialFormulaReadout.DisplacementYAt,
      Real.pi_ne_zero] at atProbe
  · intro formula
    norm_num [StatisticalPotentialFormulaReadout.SourceFormulaAt,
      wrongStatisticalPotentialFormulaReadout,
      StatisticalPotentialFormulaReadout.EquationThirteenAt,
      Real.pi_ne_zero] at formula

end Countermodels

def PhysicalFluxTubeLocalSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.physicalFluxTubePiercesPlane
      framework.physicalFluxTube framework.insertedFluxMagnitude ∧
    framework.fluxQuantum ≠ 0

def PhysicalFluxTubeSetup
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.QuasiholeFractionalChargeSector ∧
    framework.PhysicalFluxTubeLocalSetup

def PhysicalFluxTubeCalculation
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.PhysicalFluxTubeSetup →
    framework.chargeAccumulatesAroundFluxTube
      framework.physicalFluxTube
        (framework.accumulatedChargeMagnitudeAt
          framework.physicalFluxTube) ∧
    framework.fluxChargeFormula
      framework.filling framework.electronChargeMagnitude
        framework.insertedFluxMagnitude
          (framework.accumulatedChargeMagnitudeAt
            framework.physicalFluxTube) ∧
    framework.accumulatedChargeMagnitudeAt framework.physicalFluxTube =
      framework.filling * framework.electronChargeMagnitude *
        (framework.insertedFluxMagnitude / framework.fluxQuantum) ∧
    framework.fluxRatioNeedNotBeRational
      framework.insertedFluxMagnitude framework.fluxQuantum

theorem arbitrary_flux_tube_accumulates_fractional_charge
    (framework : FractionalStatisticsFramework T)
    (setup : framework.PhysicalFluxTubeSetup)
    (calculation : framework.PhysicalFluxTubeCalculation) :
    framework.chargeAccumulatesAroundFluxTube
        framework.physicalFluxTube
          (framework.accumulatedChargeMagnitudeAt
            framework.physicalFluxTube) ∧
      framework.accumulatedChargeMagnitudeAt framework.physicalFluxTube =
        framework.filling * framework.electronChargeMagnitude *
          (framework.insertedFluxMagnitude / framework.fluxQuantum) ∧
      framework.fluxRatioNeedNotBeRational
        framework.insertedFluxMagnitude framework.fluxQuantum := by
  have result := calculation setup
  exact ⟨result.1, result.2.2.1, result.2.2.2⟩

def VariationalScopeAssessment
    (framework : FractionalStatisticsFramework T) : Prop :=
  framework.quasiholeStateVariationalNotExactAdiabatic
      framework.oneQuasiholeState ∧
    framework.statisticsExpectedInsensitiveToVariationalMismatch
      framework.oneQuasiholeState ∧
    framework.modelHamiltonianCanMakeStateExact
      framework.quasiholeHamiltonian framework.oneQuasiholeState ∧
    ¬framework.arbitraryManyBodyCorrectionsProvenHarmless
      framework.oneQuasiholeState

theorem paper_scope_preserves_variational_qualification
    (framework : FractionalStatisticsFramework T)
    (assessment : framework.VariationalScopeAssessment) :
    framework.quasiholeStateVariationalNotExactAdiabatic
        framework.oneQuasiholeState ∧
      framework.statisticsExpectedInsensitiveToVariationalMismatch
        framework.oneQuasiholeState ∧
      framework.modelHamiltonianCanMakeStateExact
        framework.quasiholeHamiltonian framework.oneQuasiholeState ∧
      ¬framework.arbitraryManyBodyCorrectionsProvenHarmless
        framework.oneQuasiholeState :=
  assessment

end FractionalStatisticsFramework

end PhysicsLogic.Papers.ArovasSchriefferWilczek1984
