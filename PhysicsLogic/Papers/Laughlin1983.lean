import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.FractionalHallQuasiholeCharge
import PhysicsLogic.Framework.GappedIncompressibleFluid
import PhysicsLogic.Philosophy.Evidence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Laughlin 1983

This module parses the argument of *Anomalous Quantum Hall Effect: An
Incompressible Quantum Fluid with Fractionally Charged Excitations*. It keeps
the trial-state construction, finite-system evidence, plasma analogy,
fractional-charge calculations, excitation algebra, and transport
interpretation as distinct logical routes.

The many-body diagonalizations, plasma calculations, screening argument,
state-counting argument, and Hall-response calculation remain explicit
proposition-valued hypotheses. Their precise paper-level outputs are used by
checked Lean theorems.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Laughlin1983

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.Evidence
open scoped BigOperators

universe u

noncomputable section

structure LaughlinTypes where
  Theory : Type u
  System : Type u
  State : Type u
  Configuration : Type u
  PairFactor : Type u
  Plasma : Type u
  Excitation : Type u
  Flux : Type u
  Position : Type u
  Operator : Type u
  Evidence : Type u
  Outcome : Type u
  Regime : Type u

/-- The source-specific gapped-fluid route used in Laughlin's Letter. -/
inductive LaughlinGappedFluidDerivation where
  | finiteExcitationEnergyCompressionAndLongWavelengthInterpretation

/-- Typed identities of Laughlin's two independent charge derivations. -/
inductive LaughlinFractionalHallChargeDerivation where
  | plasmaPhantomChargeScreening
  | fluxInsertionOrbitalStateCounting
deriving DecidableEq, Repr

/-- The two independent source-local joins to Laughlin's charge equation. -/
inductive LaughlinFunctionalFractionalChargeHandoffDerivation where
  | oneComponentPlasmaPhantomScreeningAndExponentChargeIdentification
  | adiabaticFluxInsertionSingleOrbitalCountingAndExponentChargeIdentification
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary. Numerical values and physical predicates are
data or relations; unresolved calculations and conclusions are not stored as
proof fields.
-/
structure QuantumHallFramework (T : LaughlinTypes) where
  selectedTheory : T.Theory
  electronGas : T.System
  selectedGroundState : T.State
  quasiholeState : T.State
  quasielelectronState : T.State
  selectedPairFactor : T.PairFactor
  selectedPlasma : T.Plasma
  quasihole : T.Excitation
  quasielelectron : T.Excitation
  insertedFlux : T.Flux
  insertionPoint : T.Position
  selectedCreationOperator : T.Operator
  smallSystemEvidence : T.Evidence
  plasmaEnergyEvidence : T.Evidence
  finiteSystemRegime : T.Regime
  bulkRegime : T.Regime
  localizedBandRegime : T.Regime

  particleNumber : Nat
  exponent : Nat
  electronChargeMagnitude : Real
  hallConductance : Real
  conductanceQuantum : Real
  magneticLengthValue : Real

  coordinateAt : T.Configuration → Fin particleNumber → Complex
  pairFactorValueAt : T.PairFactor → Complex → Complex
  wavefunctionValueAt : T.State → T.Configuration → Complex
  inverseTemperatureValueAt : T.Plasma → Real
  plasmaPotentialEnergyValueAt : T.Plasma → T.Configuration → Real
  jastrowState : Nat → T.State
  quasiholeDeformation : T.State → T.Position → T.State
  quasielelectronApproximation : T.State → T.Position → T.State
  chargeMagnitudeAt : T.Excitation → T.Regime → Real

  admissibleExcitation : T.Excitation → T.Regime → Prop
  lowestLandauLevelRestriction : T.System → Prop
  jastrowPairProductAnsatz : T.State → T.PairFactor → Prop
  polynomialPairFactor : T.PairFactor → Prop
  oddPairFactor : T.PairFactor → Prop
  homogeneousAtAngularMomentum : T.State → Nat → Prop
  pairFactorIsMonomialOfDegree : T.PairFactor → Nat → Prop
  fermionicAntisymmetric : T.State → Prop
  stateAtFillingDenominator : T.State → Nat → Prop
  variationalGroundStateCandidate : T.State → T.System → Prop
  exactGroundStateFor : T.State → T.System → Prop

  evidenceAccessible : T.Evidence → T.Regime → Prop
  evidenceObtains : T.Evidence → T.Regime → Prop
  evidenceSupportsState : T.Evidence → T.State → T.Regime → Prop
  evidenceIndicates : T.Evidence → T.Outcome → T.Regime → Prop
  statePredicts : T.State → T.Outcome → T.Regime → Prop
  predictedBeforeEvidence :
    T.State → T.Outcome → T.Evidence → T.Regime → Prop
  adjustedAfterEvidence : T.State → T.Evidence → T.Regime → Prop
  independentEvidence : T.Evidence → T.Evidence → Prop

  finiteParticleDiagonalizationPerformed : T.System → Prop
  projectionNearlyUnity : T.Evidence → T.State → Prop
  plasmaEnergyComparisonPerformed : T.Plasma → Prop
  energyBelowChargeDensityWave : T.State → Prop

  normSquaredHasBoltzmannForm : T.State → T.Plasma → Prop
  oneComponentPlasma : T.Plasma → Prop
  plasmaCouplingEqualsTwiceExponent : T.Plasma → Nat → Prop
  plasmaUniformAtSelectedDensity : T.Plasma → Prop
  plasmaInFluidPhase : T.Plasma → Prop
  plasmaCompletelyScreensAt : T.Plasma → T.Position → Prop
  electronicDensityUniform : T.State → Prop
  electronicFluidState : T.State → Prop
  incompressibleQuantumFluid : T.State → Prop

  fluxQuantumInsertedAdiabatically :
    T.System → T.Flux → T.Position → Prop
  fluxInsertionActsOnEveryOrbital : T.Flux → T.State → T.State → Prop
  excitationRepresentedBy : T.Excitation → T.State → Prop
  phantomChargeInsertedAt : T.Plasma → T.Position → Prop
  fluxInsertionMovesFluidByOneOrbital : T.Flux → T.State → Prop

  operatorCoefficientInQuasiholeExpansion :
    T.Operator → T.State → Prop
  elementarySymmetricPolynomialOperator : T.Operator → Prop
  symmetricOperatorsSpanSymmetricFunctions : T.Operator → Prop
  everyFermionicStateFactorsThroughGroundState : T.State → Prop
  operatorsGenerateEntireStateSpace : T.Operator → Prop
  independentParticleCreationOperator : T.Operator → Prop

  finiteExcitationCreationEnergy : T.Excitation → Prop
  compressionEquivalentToExcitationInjection : T.State → Prop
  longWavelengthCompressionModeGapped : T.State → Prop
  zeroTemperatureResistiveLossAbsent : T.State → Prop
  impurityBandLocalizesExtraExcitations : T.Regime → Prop
  smallDensityVariationLeavesConductanceFixed : T.Regime → Prop
  gaugeInvarianceRelatesChargeAndConductance : T.Regime → Prop

  quasiholeRepresentationControlled : T.State → Prop
  quasielelectronRepresentationApproximate : T.State → Prop
  exactCrystallizationPointDetermined : T.System → Prop
  arbitraryDisorderPreservesHallEffect : T.System → Prop

namespace QuantumHallFramework

variable {T : LaughlinTypes}

def toRobustEvidenceContext
    (framework : QuantumHallFramework T) :
    RobustEvidenceContext T.State T.Evidence T.Regime where
  modelEvidence :=
    { accessible := framework.evidenceAccessible
      obtains := framework.evidenceObtains
      supportsModel := framework.evidenceSupportsState }
  independent := framework.independentEvidence

def excitationChargeContext
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeAssignmentContext T.Excitation Real T.Regime :=
  ChargeAssignmentContext.ofFunction
    framework.admissibleExcitation framework.chargeMagnitudeAt
    excitation regime

/--
The charge-magnitude map as a model of Laughlin's selected quantum Hall
theory and one represented physical excitation.
-/
def excitationChargeInterpretation
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeInterpretation
      (QuantumHallFramework T) T.Excitation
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

/-- Exact proof-free charge model for one excitation and physical regime. -/
def excitationChargeModel
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    ChargeModel T.Excitation Real T.Regime :=
  (framework.excitationChargeContext excitation regime).selectedModel

theorem excitation_charge_model_retains_paper_semantics
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    (framework.excitationChargeContext excitation regime)
      |>.SelectedChargeSemanticsAt
      (framework.excitationChargeModel excitation regime) :=
  rfl

theorem excitation_charge_context_is_functionally_realized
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    (framework.excitationChargeContext excitation regime)
      |>.FunctionallyRealized :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized
    framework.admissibleExcitation framework.chargeMagnitudeAt
    excitation regime

theorem excitation_charge_context_is_realized_by_charge_magnitude
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) :
    (framework.excitationChargeContext excitation regime)
      |>.FunctionallyRealizedBy
      framework.chargeMagnitudeAt :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    framework.admissibleExcitation framework.chargeMagnitudeAt
    excitation regime

theorem admissible_excitation_makes_charge_route_applicable
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.FunctionalAssignmentRouteApplicableAt
      (framework.excitationChargeModel excitation regime) := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      (framework.excitationChargeContext excitation regime)
      (framework.excitation_charge_context_is_realized_by_charge_magnitude
        excitation regime)
      admissible

/--
The raw admissible-excitation assignment route explains the selected charge
before the output-led assignment is consumed.
-/
theorem
    admissible_excitation_realizes_structural_functional_charge_assignment_explanation
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        (framework.excitationChargeModel excitation regime) :=
  (framework.excitationChargeContext excitation regime)
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      (framework.admissible_excitation_makes_charge_route_applicable
        admissible)

theorem admissible_excitation_establishes_charge_assignment
    (framework : QuantumHallFramework T)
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
Original source: p. 1397. Complete plasma screening and the independent
Schrieffer counting argument assign charge `1/m` to the selected excitation.
This adapter records only that an admissible excitation occupies an actual
paper-local charge sector; the fractional value calculations remain separate.
-/
theorem admissible_excitation_exhibits_nonvacuous_shared_charge_assignment
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeModel excitation regime)
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (framework.excitationChargeContext excitation regime)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.admissible_excitation_establishes_charge_assignment
        admissible)

theorem established_excitation_charge_assignment_realizes_every_shared_claim
    (framework : QuantumHallFramework T)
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
    (framework : QuantumHallFramework T)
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
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime)
      |>.TheoryModelGroundedFunctionalChargeAssignmentAt
        (framework.excitationChargeInterpretation excitation regime)
      framework excitation
      (framework.excitationChargeModel excitation regime) := by
  have established :=
    framework.admissible_excitation_establishes_charge_assignment
      admissible
  exact
    (framework.excitationChargeContext excitation regime)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        (framework.excitationChargeInterpretation excitation regime)
        established
        (framework
          |>.excitation_charge_model_inputs_establish_theory_model_grounding
            admissible)

/--
The grounded paper-local charge map faithfully represents the selected
excitation's physical charge quantity. This bridge uses the actual
model-to-excitation charge transfer; functional assignment alone is
insufficient.
-/
theorem admissible_excitation_realizes_faithful_physical_charge_representation
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    ((framework.excitationChargeContext excitation regime)
      |>.toQuantityRepresentationContext
        (framework.excitationChargeInterpretation excitation regime)
          excitation (framework.excitationChargeModel excitation regime))
      |>.FaithfullyRepresentsAt
        (framework.excitationChargeModel excitation regime
          |>.selectedMathematicalChargeQuantity)
        (framework.excitationChargeModel excitation regime
          |>.selectedPhysicalChargeQuantity)
        excitation regime :=
  (framework.excitationChargeContext excitation regime)
    |>.grounded_assignment_realizes_faithful_charge_representation
      (framework
        |>.admissible_excitation_establishes_theory_model_grounded_charge_assignment
          admissible)

theorem grounded_excitation_charge_assignment_transfers_every_shared_claim
    (framework : QuantumHallFramework T)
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

theorem admissible_excitation_has_well_defined_shared_charge
    (framework : QuantumHallFramework T)
    {excitation : T.Excitation} {regime : T.Regime}
    (admissible : framework.admissibleExcitation excitation regime) :
    (framework.excitationChargeContext excitation regime).ChargeWellDefinedAt
      excitation regime :=
  ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
    (framework.excitationChargeContext excitation regime)
    (framework.admissible_excitation_establishes_charge_assignment
      admissible)

/--
Original p. 1395, equation (6): in the paper's magnetic-length-one units, the
selected many-body wavefunction is a Jastrow pair product times the lowest-
Landau-level Gaussian. The finite product over `j < k` and the configuration-
indexed Gaussian are retained explicitly; evaluating either remains imported
mathematics.
-/
def equationSixJastrowWavefunctionValueAt
    (framework : QuantumHallFramework T) : Prop :=
  ∀ configuration : T.Configuration,
    framework.wavefunctionValueAt
        framework.selectedGroundState configuration =
      (∏ j : Fin framework.particleNumber,
        ∏ k : Fin framework.particleNumber,
          if j < k then
            framework.pairFactorValueAt framework.selectedPairFactor
              (framework.coordinateAt configuration j -
                framework.coordinateAt configuration k)
          else 1) *
        Complex.exp
          (-((1 / 4 : Real) : Complex) *
            (∑ j : Fin framework.particleNumber,
              (Complex.normSq
                (framework.coordinateAt configuration j) : Complex)))

/--
Original p. 1396, immediately after equation (6): lowest-Landau
holomorphy, antisymmetry, and angular momentum select `f(z) = z^m`.
-/
def selectedPairFactorHasMonomialValueAt
    (framework : QuantumHallFramework T) : Prop :=
  ∀ z : Complex,
    framework.pairFactorValueAt framework.selectedPairFactor z =
      z ^ framework.exponent

/--
The source's selected trial wavefunction keeps both equation (6)'s Jastrow-
Gaussian form and the adjacent `f(z) = z^m` selection. Neither is replaced by
the abstract `jastrowState` constructor.
-/
def selectedEquationSixWavefunctionValueAt
    (framework : QuantumHallFramework T) : Prop :=
  framework.equationSixJastrowWavefunctionValueAt ∧
    framework.selectedPairFactorHasMonomialValueAt

def TrialStateSetup
    (framework : QuantumHallFramework T) : Prop :=
  0 < framework.particleNumber ∧
    0 < framework.exponent ∧
      Odd framework.exponent ∧
        framework.magneticLengthValue = 1 ∧
          framework.lowestLandauLevelRestriction framework.electronGas ∧
            framework.jastrowPairProductAnsatz
              framework.selectedGroundState framework.selectedPairFactor ∧
              framework.polynomialPairFactor framework.selectedPairFactor ∧
                framework.oddPairFactor framework.selectedPairFactor ∧
                  framework.homogeneousAtAngularMomentum
                    framework.selectedGroundState
                      (framework.exponent *
                        (framework.particleNumber *
                          (framework.particleNumber - 1) / 2))

/--
Equations (6)-(8): within the pair-product ansatz, lowest-Landau-level
holomorphy, fermionic antisymmetry, and angular-momentum homogeneity select
the odd monomial pair factor and the corresponding Jastrow state.
-/
def TrialStateCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.TrialStateSetup →
    framework.pairFactorIsMonomialOfDegree
        framework.selectedPairFactor framework.exponent ∧
      framework.selectedGroundState =
        framework.jastrowState framework.exponent ∧
        framework.selectedEquationSixWavefunctionValueAt ∧
          framework.fermionicAntisymmetric
            framework.selectedGroundState ∧
            framework.stateAtFillingDenominator
              framework.selectedGroundState framework.exponent ∧
              framework.variationalGroundStateCandidate
                framework.selectedGroundState framework.electronGas

theorem lowest_landau_constraints_select_the_odd_jastrow_trial_state
    (framework : QuantumHallFramework T)
    (setup : framework.TrialStateSetup)
    (calculation : framework.TrialStateCalculation) :
    framework.pairFactorIsMonomialOfDegree
        framework.selectedPairFactor framework.exponent ∧
      framework.selectedGroundState =
        framework.jastrowState framework.exponent ∧
        framework.selectedEquationSixWavefunctionValueAt ∧
          framework.fermionicAntisymmetric
            framework.selectedGroundState ∧
            framework.stateAtFillingDenominator
              framework.selectedGroundState framework.exponent ∧
              framework.variationalGroundStateCandidate
                framework.selectedGroundState framework.electronGas :=
  calculation setup

/--
The completed trial-state route retains the coordinate-space equation-(6)
wavefunction and adjacent monomial selection instead of only a named Jastrow
state identity.
-/
theorem trial_state_construction_retains_equation_six_wavefunction
    (framework : QuantumHallFramework T)
    (setup : framework.TrialStateSetup)
    (calculation : framework.TrialStateCalculation) :
    framework.selectedEquationSixWavefunctionValueAt :=
  (calculation setup).2.2.1

/--
The logarithmic plasma potential is finite only away from particle
coincidences. Laughlin's displayed equations (7)-(8) use this implicit
configuration domain; the collision limit is not silently replaced by
Lean's totalized `Real.log 0`.
-/
def NoncoincidentConfigurationAt
    (framework : QuantumHallFramework T)
    (configuration : T.Configuration) : Prop :=
  ∀ j k : Fin framework.particleNumber,
    j < k →
      framework.coordinateAt configuration j ≠
        framework.coordinateAt configuration k

/--
Original p. 1396, equation (7): the norm square of the selected
equation-(6) state is the Boltzmann weight `exp(-β Φ)`, with
`β = 1 / m` and positive inverse temperature.
-/
def EquationSevenBoltzmannWeightAt
    (framework : QuantumHallFramework T) : Prop :=
  0 < framework.particleNumber ∧
    0 < framework.inverseTemperatureValueAt framework.selectedPlasma ∧
      0 < framework.exponent ∧
        framework.inverseTemperatureValueAt framework.selectedPlasma =
          1 / (framework.exponent : Real) ∧
          ∀ configuration : T.Configuration,
            framework.NoncoincidentConfigurationAt configuration →
              Complex.normSq
                  (framework.wavefunctionValueAt
                    framework.selectedGroundState configuration) =
                Real.exp
                  (-framework.inverseTemperatureValueAt
                      framework.selectedPlasma *
                    framework.plasmaPotentialEnergyValueAt
                      framework.selectedPlasma configuration)

/--
Original p. 1396, equation (8): the selected OCP potential is the
two-dimensional logarithmic pair interaction plus the quadratic neutralizing
background term. The finite sums retain `j < k`, `2 m^2`, and `m / 2`
literally; evaluating them remains imported mathematics.
-/
def EquationEightPlasmaPotentialAt
    (framework : QuantumHallFramework T) : Prop :=
  ∀ configuration : T.Configuration,
    framework.NoncoincidentConfigurationAt configuration →
      framework.plasmaPotentialEnergyValueAt
          framework.selectedPlasma configuration =
        - (∑ j : Fin framework.particleNumber,
            ∑ k : Fin framework.particleNumber,
              if j < k then
                2 * (framework.exponent : Real) ^ 2 *
                  Real.log
                    (Real.sqrt
                      (Complex.normSq
                        (framework.coordinateAt configuration j -
                          framework.coordinateAt configuration k)))
              else 0) +
          ((1 / 2 : Real) * (framework.exponent : Real)) *
            (∑ j : Fin framework.particleNumber,
              Complex.normSq
                (framework.coordinateAt configuration j))

def EquationsSevenAndEightPlasmaFormulaAt
    (framework : QuantumHallFramework T) : Prop :=
  framework.EquationSevenBoltzmannWeightAt ∧
    framework.EquationEightPlasmaPotentialAt

/--
Equations (7)-(8) retain both the selected Boltzmann relation and the
logarithmic OCP potential rather than only a named plasma analogy.
-/
theorem
    equations_seven_and_eight_retain_boltzmann_weight_and_logarithmic_potential
    (framework : QuantumHallFramework T)
    (formulas : framework.EquationsSevenAndEightPlasmaFormulaAt) :
    0 < framework.particleNumber ∧
      0 < framework.inverseTemperatureValueAt framework.selectedPlasma ∧
        0 < framework.exponent ∧
          framework.inverseTemperatureValueAt framework.selectedPlasma =
            1 / (framework.exponent : Real) ∧
            (∀ configuration : T.Configuration,
                framework.NoncoincidentConfigurationAt configuration →
                  Complex.normSq
                      (framework.wavefunctionValueAt
                        framework.selectedGroundState configuration) =
                    Real.exp
                      (-framework.inverseTemperatureValueAt
                          framework.selectedPlasma *
                        framework.plasmaPotentialEnergyValueAt
                          framework.selectedPlasma configuration)) ∧
              ∀ configuration : T.Configuration,
                framework.NoncoincidentConfigurationAt configuration →
                  framework.plasmaPotentialEnergyValueAt
                      framework.selectedPlasma configuration =
                    - (∑ j : Fin framework.particleNumber,
                        ∑ k : Fin framework.particleNumber,
                          if j < k then
                            2 * (framework.exponent : Real) ^ 2 *
                              Real.log
                                (Real.sqrt
                                  (Complex.normSq
                                    (framework.coordinateAt configuration j -
                                      framework.coordinateAt configuration k)))
                          else 0) +
                      ((1 / 2 : Real) * (framework.exponent : Real)) *
                        (∑ j : Fin framework.particleNumber,
                          Complex.normSq
                            (framework.coordinateAt configuration j)) := by
  exact
    ⟨formulas.1.1, formulas.1.2.1, formulas.1.2.2.1,
      formulas.1.2.2.2.1, formulas.1.2.2.2.2, formulas.2⟩

def FiniteSystemEvidenceSetup
    (framework : QuantumHallFramework T) : Prop :=
  framework.finiteParticleDiagonalizationPerformed framework.electronGas ∧
    framework.projectionNearlyUnity
      framework.smallSystemEvidence framework.selectedGroundState

def SmallSystemDiagonalizationCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.FiniteSystemEvidenceSetup →
    framework.toRobustEvidenceContext.SupportsModel
      framework.smallSystemEvidence framework.selectedGroundState
        framework.finiteSystemRegime

def PlasmaEnergyEvidenceSetup
    (framework : QuantumHallFramework T) : Prop :=
  framework.plasmaEnergyComparisonPerformed framework.selectedPlasma ∧
    framework.energyBelowChargeDensityWave framework.selectedGroundState

def PlasmaEnergySupportCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.PlasmaEnergyEvidenceSetup →
    framework.toRobustEvidenceContext.SupportsModel
      framework.plasmaEnergyEvidence framework.selectedGroundState
        framework.finiteSystemRegime

theorem independent_diagonalization_and_energy_routes_robustly_support_trial_state
    (framework : QuantumHallFramework T)
    (finiteSetup : framework.FiniteSystemEvidenceSetup)
    (energySetup : framework.PlasmaEnergyEvidenceSetup)
    (finiteCalculation : framework.SmallSystemDiagonalizationCalculation)
    (energyCalculation : framework.PlasmaEnergySupportCalculation)
    (independent :
      framework.independentEvidence framework.smallSystemEvidence
        framework.plasmaEnergyEvidence)
    (distinct :
      framework.smallSystemEvidence ≠ framework.plasmaEnergyEvidence) :
    framework.toRobustEvidenceContext.RobustlySupports
      framework.selectedGroundState framework.finiteSystemRegime := by
  exact
    ⟨framework.smallSystemEvidence, framework.plasmaEnergyEvidence,
      distinct, independent, finiteCalculation finiteSetup,
      energyCalculation energySetup⟩

/--
Equations (7)-(8): the selected wavefunction has the complete paper-local
one-component-plasma interpretation used by later screening arguments.
-/
def PlasmaMappingResult
    (framework : QuantumHallFramework T) : Prop :=
  framework.normSquaredHasBoltzmannForm
      framework.selectedGroundState framework.selectedPlasma ∧
    framework.oneComponentPlasma framework.selectedPlasma ∧
      framework.plasmaCouplingEqualsTwiceExponent
          framework.selectedPlasma framework.exponent ∧
        framework.plasmaUniformAtSelectedDensity framework.selectedPlasma ∧
          framework.EquationsSevenAndEightPlasmaFormulaAt

def PlasmaAnalogyCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.selectedGroundState =
      framework.jastrowState framework.exponent →
    framework.selectedEquationSixWavefunctionValueAt →
      framework.PlasmaMappingResult

def PlasmaFluidAssessment
    (framework : QuantumHallFramework T) : Prop :=
  framework.oneComponentPlasma framework.selectedPlasma →
    framework.plasmaCouplingEqualsTwiceExponent
        framework.selectedPlasma framework.exponent →
      framework.plasmaInFluidPhase framework.selectedPlasma

/--
The classical plasma analogy has physical consequences only through the
paper's screening interpretation: a uniform screening OCP is interpreted as
a uniform incompressible electronic fluid.
-/
def PlasmaToQuantumFluidBridge
    (framework : QuantumHallFramework T) : Prop :=
  framework.normSquaredHasBoltzmannForm
      framework.selectedGroundState framework.selectedPlasma →
    framework.plasmaUniformAtSelectedDensity framework.selectedPlasma →
      framework.plasmaInFluidPhase framework.selectedPlasma →
        framework.electronicDensityUniform framework.selectedGroundState ∧
          framework.electronicFluidState
            framework.selectedGroundState

theorem plasma_analogy_and_screening_bridge_yield_uniform_quantum_fluid
    (framework : QuantumHallFramework T)
    (stateIdentity :
      framework.selectedGroundState =
        framework.jastrowState framework.exponent)
    (wavefunction :
      framework.selectedEquationSixWavefunctionValueAt)
    (analogy : framework.PlasmaAnalogyCalculation)
    (fluidAssessment : framework.PlasmaFluidAssessment)
    (bridge : framework.PlasmaToQuantumFluidBridge) :
    framework.normSquaredHasBoltzmannForm
        framework.selectedGroundState framework.selectedPlasma ∧
      framework.plasmaInFluidPhase framework.selectedPlasma ∧
        framework.electronicDensityUniform framework.selectedGroundState ∧
          framework.electronicFluidState
            framework.selectedGroundState := by
  have result := analogy stateIdentity wavefunction
  have fluid := fluidAssessment result.2.1 result.2.2.1
  have quantum := bridge result.1 result.2.2.2.1 fluid
  exact ⟨result.1, fluid, quantum.1, quantum.2⟩

/--
The source-map plasma atom retains the literal equations-(7)-(8) value
relations beside the abstract OCP mapping predicates.
-/
theorem plasma_mapping_result_retains_equations_seven_and_eight
    (framework : QuantumHallFramework T)
    (mapping : framework.PlasmaMappingResult) :
    framework.EquationsSevenAndEightPlasmaFormulaAt :=
  mapping.2.2.2.2

def FluxInsertionSetup
    (framework : QuantumHallFramework T) : Prop :=
  framework.fluxQuantumInsertedAdiabatically framework.electronGas
      framework.insertedFlux framework.insertionPoint ∧
    framework.admissibleExcitation framework.quasihole
      framework.bulkRegime

def FluxInsertionCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.FluxInsertionSetup →
    framework.quasiholeState =
        framework.quasiholeDeformation framework.selectedGroundState
          framework.insertionPoint ∧
      framework.fluxInsertionActsOnEveryOrbital framework.insertedFlux
        framework.selectedGroundState framework.quasiholeState ∧
        framework.excitationRepresentedBy
          framework.quasihole framework.quasiholeState ∧
          framework.phantomChargeInsertedAt
            framework.selectedPlasma framework.insertionPoint

def ScreeningFractionalChargeCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.normSquaredHasBoltzmannForm
      framework.selectedGroundState framework.selectedPlasma →
    framework.oneComponentPlasma framework.selectedPlasma →
      framework.plasmaCouplingEqualsTwiceExponent
          framework.selectedPlasma framework.exponent →
        framework.phantomChargeInsertedAt
            framework.selectedPlasma framework.insertionPoint →
          framework.plasmaCompletelyScreensAt
              framework.selectedPlasma framework.insertionPoint →
            framework.excitationRepresentedBy
                framework.quasihole framework.quasiholeState →
              (framework.exponent : Real) *
                  framework.chargeMagnitudeAt
                    framework.quasihole framework.bulkRegime =
                framework.electronChargeMagnitude

def StateCountingFractionalChargeCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.stateAtFillingDenominator
      framework.selectedGroundState framework.exponent →
    framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState →
      (framework.exponent : Real) *
          framework.chargeMagnitudeAt
            framework.quasihole framework.bulkRegime =
        framework.electronChargeMagnitude

def FractionalChargeSectorAt
    (framework : QuantumHallFramework T)
    (excitation : T.Excitation) (regime : T.Regime) : Prop :=
  ∃ charge,
    (framework.excitationChargeContext excitation regime).OccupiesChargeSectorAt
        excitation charge regime ∧
      (framework.exponent : Real) * charge =
        framework.electronChargeMagnitude

theorem screening_establishes_quasihole_fractional_charge_sector
    (framework : QuantumHallFramework T)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation) :
    framework.FractionalChargeSectorAt
      framework.quasihole framework.bulkRegime := by
  have inserted := fluxCalculation fluxSetup
  have chargeEquation :=
    chargeCalculation plasmaMapping.1 plasmaMapping.2.1
      plasmaMapping.2.2.1 inserted.2.2.2 screening inserted.2.2.1
  have established :=
    framework.admissible_excitation_establishes_charge_assignment
      fluxSetup.2
  have sector :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime)
      established
  exact
    ⟨framework.chargeMagnitudeAt
        framework.quasihole framework.bulkRegime,
      by simpa [excitationChargeModel, excitationChargeContext,
        ChargeAssignmentContext.selectedModel,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction]
        using sector,
      chargeEquation⟩

theorem state_counting_independently_establishes_quasihole_fractional_charge
    (framework : QuantumHallFramework T)
    (admissible :
      framework.admissibleExcitation framework.quasihole
        framework.bulkRegime)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (calculation : framework.StateCountingFractionalChargeCalculation) :
    framework.FractionalChargeSectorAt
      framework.quasihole framework.bulkRegime := by
  have established :=
    framework.admissible_excitation_establishes_charge_assignment
      admissible
  have sector :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime)
      established
  exact
    ⟨framework.chargeMagnitudeAt
        framework.quasihole framework.bulkRegime,
      by simpa [excitationChargeModel, excitationChargeContext,
        ChargeAssignmentContext.selectedModel,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction]
        using sector,
      calculation filling orbitalShift⟩

def QuasielectronApproximationSetup
    (framework : QuantumHallFramework T) : Prop :=
  framework.admissibleExcitation
      framework.quasielelectron framework.bulkRegime ∧
    framework.quasielelectronState =
        framework.quasielelectronApproximation
          framework.selectedGroundState framework.insertionPoint ∧
      framework.quasielelectronRepresentationApproximate
        framework.quasielelectronState

/--
Page 1397: the quasielelectron charge uses the analogous plasma-screening
reasoning only after retaining the projected-state approximation and filling.
-/
def QuasielectronFractionalChargeCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.normSquaredHasBoltzmannForm
      framework.selectedGroundState framework.selectedPlasma →
    framework.oneComponentPlasma framework.selectedPlasma →
      framework.plasmaCouplingEqualsTwiceExponent
          framework.selectedPlasma framework.exponent →
        framework.plasmaCompletelyScreensAt
            framework.selectedPlasma framework.insertionPoint →
          framework.stateAtFillingDenominator
              framework.selectedGroundState framework.exponent →
            framework.QuasielectronApproximationSetup →
              (framework.exponent : Real) *
                  framework.chargeMagnitudeAt
                    framework.quasielelectron framework.bulkRegime =
                framework.electronChargeMagnitude

theorem approximate_quasielectron_route_establishes_scoped_fractional_charge_sector
    (framework : QuantumHallFramework T)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (setup : framework.QuasielectronApproximationSetup)
    (calculation : framework.QuasielectronFractionalChargeCalculation) :
    framework.FractionalChargeSectorAt
      framework.quasielelectron framework.bulkRegime := by
  have established :=
    framework.admissible_excitation_establishes_charge_assignment
      setup.1
  have sector :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasielelectron framework.bulkRegime)
      established
  exact
    ⟨framework.chargeMagnitudeAt
        framework.quasielelectron framework.bulkRegime,
      by simpa [excitationChargeModel, excitationChargeContext,
        ChargeAssignmentContext.selectedModel,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction]
        using sector,
      calculation plasmaMapping.1 plasmaMapping.2.1
        plasmaMapping.2.2.1 screening filling setup⟩

theorem two_charge_routes_agree_on_the_selected_quasihole
    (framework : QuantumHallFramework T)
    (screening :
      framework.FractionalChargeSectorAt
        framework.quasihole framework.bulkRegime)
    (counting :
      framework.FractionalChargeSectorAt
        framework.quasihole framework.bulkRegime) :
    ∃ screeningCharge countingCharge,
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime).OccupiesChargeSectorAt
          framework.quasihole screeningCharge framework.bulkRegime ∧
        (framework.excitationChargeContext
          framework.quasihole framework.bulkRegime).OccupiesChargeSectorAt
          framework.quasihole countingCharge framework.bulkRegime ∧
        screeningCharge = countingCharge ∧
        (framework.exponent : Real) * screeningCharge =
          framework.electronChargeMagnitude := by
  rcases screening with ⟨screeningCharge, screeningSector, screeningEq⟩
  rcases counting with ⟨countingCharge, countingSector, _⟩
  have unique :=
    ChargeAssignmentContext.functionally_realized_charge_is_unique
      (framework.excitationChargeContext
        framework.quasihole framework.bulkRegime)
        (framework.excitation_charge_context_is_functionally_realized
          framework.quasihole framework.bulkRegime)
          framework.quasihole framework.bulkRegime
  exact
    ⟨screeningCharge, countingCharge, screeningSector, countingSector,
      unique screeningCharge countingCharge screeningSector.2
        countingSector.2,
      screeningEq⟩

def toFractionalHallQuasiholeChargeContext
    (framework : QuantumHallFramework T) :
    FractionalHallQuasiholeChargeContext
      T.System T.Excitation T.Regime where
  selectedSystem := framework.electronGas
  selectedQuasihole := framework.quasihole
  selectedFilling := (framework.exponent : Real)⁻¹
  selectedElectronChargeMagnitude := framework.electronChargeMagnitude
  selectedRegime := framework.bulkRegime
  chargeAssignment :=
    framework.excitationChargeContext
      framework.quasihole framework.bulkRegime
  chargeAt := framework.chargeMagnitudeAt
  hallFluidAtFilling := fun system filling regime =>
    system = framework.electronGas ∧
      regime = framework.bulkRegime ∧
        filling = (framework.exponent : Real)⁻¹ ∧
          framework.stateAtFillingDenominator
              framework.selectedGroundState framework.exponent ∧
            framework.electronicFluidState framework.selectedGroundState
  localizedQuasiholeIn := fun excitation system regime =>
    excitation = framework.quasihole ∧
      system = framework.electronGas ∧
        regime = framework.bulkRegime ∧
          framework.excitationRepresentedBy
              excitation framework.quasiholeState ∧
            framework.quasiholeState =
              framework.quasiholeDeformation
                framework.selectedGroundState framework.insertionPoint

def fractionalHallQuasiholeChargeModel
    (framework : QuantumHallFramework T) :
    FractionalHallQuasiholeChargeModel
      T.System T.Excitation T.Regime :=
  framework.toFractionalHallQuasiholeChargeContext.calculationModel

theorem fractional_hall_quasihole_charge_model_retains_paper_semantics
    (framework : QuantumHallFramework T) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeChargeSemanticsAt
        framework.fractionalHallQuasiholeChargeModel :=
  rfl

/-!
Physical Review Letters pp. 1396-1397: the two source relations keep
Laughlin's plasma-screening and orbital-counting arguments distinct. Neither
stores a terminal paper-local charge sector or shared fractional-charge
endpoint.
-/
def laughlinFractionalHallChargeDerivationObtains
    (framework : QuantumHallFramework T) :
    LaughlinFractionalHallChargeDerivation -> Prop
  | .plasmaPhantomChargeScreening =>
      framework.electronicFluidState framework.selectedGroundState ∧
        framework.stateAtFillingDenominator
            framework.selectedGroundState framework.exponent ∧
          framework.FluxInsertionSetup ∧
            framework.FluxInsertionCalculation ∧
              framework.PlasmaMappingResult ∧
                framework.plasmaCompletelyScreensAt
                    framework.selectedPlasma framework.insertionPoint ∧
                  framework.ScreeningFractionalChargeCalculation ∧
                    FractionalHallQuasiholeChargeContext.ProperFractionAt
                        (framework.exponent : Real)⁻¹ ∧
                      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
                        framework.electronChargeMagnitude
  | .fluxInsertionOrbitalStateCounting =>
      framework.electronicFluidState framework.selectedGroundState ∧
        framework.stateAtFillingDenominator
            framework.selectedGroundState framework.exponent ∧
          framework.FluxInsertionSetup ∧
            framework.FluxInsertionCalculation ∧
              framework.fluxInsertionMovesFluidByOneOrbital
                  framework.insertedFlux framework.selectedGroundState ∧
                framework.StateCountingFractionalChargeCalculation ∧
                  FractionalHallQuasiholeChargeContext.ProperFractionAt
                      (framework.exponent : Real)⁻¹ ∧
                    FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
                      framework.electronChargeMagnitude

theorem laughlin_fractional_charge_source_makes_shared_charge_route_applicable
    (framework : QuantumHallFramework T)
    (derivation : LaughlinFractionalHallChargeDerivation)
    (source :
      framework.laughlinFractionalHallChargeDerivationObtains derivation) :
    (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
      |>.FunctionalAssignmentRouteApplicableAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime) := by
  cases derivation with
  | plasmaPhantomChargeScreening =>
      exact
        framework.admissible_excitation_makes_charge_route_applicable
          source.2.2.1.2
  | fluxInsertionOrbitalStateCounting =>
      exact
        framework.admissible_excitation_makes_charge_route_applicable
          source.2.2.1.2

/--
Either original Laughlin charge derivation realizes the source-sensitive base
charge explanation without collapsing plasma screening and orbital counting.
-/
theorem
    laughlin_fractional_charge_source_realizes_source_structural_functional_charge_assignment_explanation
    (framework : QuantumHallFramework T)
    (derivation : LaughlinFractionalHallChargeDerivation)
    (source :
      framework.laughlinFractionalHallChargeDerivationObtains derivation) :
    (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
      |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime)
          derivation framework.laughlinFractionalHallChargeDerivationObtains :=
  (framework.excitationChargeContext
      framework.quasihole framework.bulkRegime)
    |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
      derivation framework.laughlinFractionalHallChargeDerivationObtains
        source
        (framework
          |>.laughlin_fractional_charge_source_makes_shared_charge_route_applicable
            derivation source)

def toFractionalHallQuasiholeChargeInterpretation
    (framework : QuantumHallFramework T) :
    FractionalHallQuasiholeChargeInterpretation
      (QuantumHallFramework T) T.Excitation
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

theorem flux_insertion_realizes_shared_hall_quasihole_setup
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.HallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel := by
  have inserted := fluxCalculation fluxSetup
  exact
    ⟨⟨rfl, rfl, rfl, filling, fluid⟩,
      ⟨rfl, rfl, rfl, inserted.2.2.1, inserted.1⟩⟩

theorem exponent_charge_equation_identifies_filling_charge
    (framework : QuantumHallFramework T)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (equation :
      (framework.exponent : Real) *
          framework.chargeMagnitudeAt
            framework.quasihole framework.bulkRegime =
        framework.electronChargeMagnitude) :
    framework.chargeMagnitudeAt
        framework.quasihole framework.bulkRegime =
      (framework.exponent : Real)⁻¹ *
        framework.electronChargeMagnitude := by
  have exponentNonzero : (framework.exponent : Real) ≠ 0 := by
    intro zeroExponent
    have impossible : (0 : Real) < 0 := by
      simpa [zeroExponent] using proper.1
    exact (lt_irrefl 0) impossible
  calc
    framework.chargeMagnitudeAt
          framework.quasihole framework.bulkRegime =
        (((framework.exponent : Real)⁻¹ *
            (framework.exponent : Real)) *
          framework.chargeMagnitudeAt
            framework.quasihole framework.bulkRegime) := by
      rw [inv_mul_cancel₀ exponentNonzero, one_mul]
    _ =
        (framework.exponent : Real)⁻¹ *
          ((framework.exponent : Real) *
            framework.chargeMagnitudeAt
              framework.quasihole framework.bulkRegime) := by
      rw [mul_assoc]
    _ =
        (framework.exponent : Real)⁻¹ *
          framework.electronChargeMagnitude := by
      rw [equation]

theorem screening_inputs_make_shared_fractional_charge_route_applicable
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.FractionalHallQuasiholeChargeRouteApplicableAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.flux_insertion_realizes_shared_hall_quasihole_setup
      fluid filling fluxSetup fluxCalculation
  have inserted := fluxCalculation fluxSetup
  have exponentEquation :=
    chargeCalculation
      plasmaMapping.1 plasmaMapping.2.1 plasmaMapping.2.2.1
        inserted.2.2.2 screening inserted.2.2.1
  have exactValue :=
    framework.exponent_charge_equation_identifies_filling_charge
      proper exponentEquation
  have assignment :=
    framework.admissible_excitation_establishes_charge_assignment fluxSetup.2
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _ _ _
    exact exactValue
  exact
    shared.setup_assignment_and_calculation_make_route_applicable
      framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
      setup proper positive assignment sharedCalculation

theorem state_counting_inputs_make_shared_fractional_charge_route_applicable
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (chargeCalculation : framework.StateCountingFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.FractionalHallQuasiholeChargeRouteApplicableAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.flux_insertion_realizes_shared_hall_quasihole_setup
      fluid filling fluxSetup fluxCalculation
  have exactValue :=
    framework.exponent_charge_equation_identifies_filling_charge
      proper (chargeCalculation filling orbitalShift)
  have assignment :=
    framework.admissible_excitation_establishes_charge_assignment fluxSetup.2
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _ _ _
    exact exactValue
  exact
    shared.setup_assignment_and_calculation_make_route_applicable
      framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
      setup proper positive assignment sharedCalculation

theorem screening_realizes_shared_fractional_hall_quasihole_charge
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.EstablishedFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.flux_insertion_realizes_shared_hall_quasihole_setup
      fluid filling fluxSetup fluxCalculation
  have inserted := fluxCalculation fluxSetup
  have exponentEquation :=
    chargeCalculation
      plasmaMapping.1 plasmaMapping.2.1 plasmaMapping.2.2.1
        inserted.2.2.2 screening inserted.2.2.1
  have exactValue :=
    framework.exponent_charge_equation_identifies_filling_charge
      proper exponentEquation
  have assignment :=
    framework.admissible_excitation_establishes_charge_assignment
      fluxSetup.2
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
    screening_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.NonvacuousFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
      (framework.screening_realizes_shared_fractional_hall_quasihole_charge
        fluid filling fluxSetup fluxCalculation plasmaMapping screening
          chargeCalculation proper positive)

/--
Laughlin's screening route realizes the shared structural explanation of the
localized fractional charge. Plasma mapping and screening remain paper-local.
-/
theorem screening_realizes_structural_fractional_hall_charge_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_realizes_structural_explanation
      (framework.screening_realizes_shared_fractional_hall_quasihole_charge
        fluid filling fluxSetup fluxCalculation plasmaMapping screening
          chargeCalculation proper positive)

theorem state_counting_realizes_shared_fractional_hall_quasihole_charge
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (chargeCalculation : framework.StateCountingFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.EstablishedFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.flux_insertion_realizes_shared_hall_quasihole_setup
      fluid filling fluxSetup fluxCalculation
  have exactValue :=
    framework.exponent_charge_equation_identifies_filling_charge
      proper (chargeCalculation filling orbitalShift)
  have assignment :=
    framework.admissible_excitation_establishes_charge_assignment
      fluxSetup.2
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
    state_counting_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (chargeCalculation : framework.StateCountingFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.NonvacuousFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
      (framework.state_counting_realizes_shared_fractional_hall_quasihole_charge
        fluid filling fluxSetup fluxCalculation orbitalShift
          chargeCalculation proper positive)

/--
Laughlin's independent orbital-counting route realizes the same shared
structural explanation without identifying counting with plasma screening.
-/
theorem state_counting_realizes_structural_fractional_hall_charge_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (chargeCalculation : framework.StateCountingFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_realizes_structural_explanation
      (framework.state_counting_realizes_shared_fractional_hall_quasihole_charge
        fluid filling fluxSetup fluxCalculation orbitalShift
          chargeCalculation proper positive)

/-!
Laughlin's plasma-screening inputs realize one source-sensitive explanation
without consuming the paper's terminal charge sector or a shared endpoint.
-/
theorem
    plasma_screening_inputs_realize_source_structural_fractional_hall_charge_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectSourceStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel
          LaughlinFractionalHallChargeDerivation.plasmaPhantomChargeScreening
            framework.laughlinFractionalHallChargeDerivationObtains :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
      LaughlinFractionalHallChargeDerivation.plasmaPhantomChargeScreening
        framework.laughlinFractionalHallChargeDerivationObtains
          (show framework.laughlinFractionalHallChargeDerivationObtains
              .plasmaPhantomChargeScreening from
            ⟨fluid, filling, fluxSetup, fluxCalculation, plasmaMapping,
              screening, chargeCalculation, proper, positive⟩)
          (framework
            |>.screening_inputs_make_shared_fractional_charge_route_applicable
              fluid filling fluxSetup fluxCalculation plasmaMapping screening
                chargeCalculation proper positive)

/-!
Laughlin's independent orbital-counting inputs realize a distinct
source-sensitive explanation of the same fractional-charge phenomenon.
-/
theorem
    orbital_counting_inputs_realize_source_structural_fractional_hall_charge_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (orbitalShift :
      framework.fluxInsertionMovesFluidByOneOrbital
        framework.insertedFlux framework.selectedGroundState)
    (chargeCalculation : framework.StateCountingFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectSourceStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel
          LaughlinFractionalHallChargeDerivation.fluxInsertionOrbitalStateCounting
            framework.laughlinFractionalHallChargeDerivationObtains :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
      LaughlinFractionalHallChargeDerivation.fluxInsertionOrbitalStateCounting
        framework.laughlinFractionalHallChargeDerivationObtains
          (show framework.laughlinFractionalHallChargeDerivationObtains
              .fluxInsertionOrbitalStateCounting from
            ⟨fluid, filling, fluxSetup, fluxCalculation, orbitalShift,
              chargeCalculation, proper, positive⟩)
          (framework
            |>.state_counting_inputs_make_shared_fractional_charge_route_applicable
              fluid filling fluxSetup fluxCalculation orbitalShift
                chargeCalculation proper positive)

/--
Laughlin's plasma and orbital routes have different joining propositions.
The screening route retains the literal equations-(7)-(8) Boltzmann/plasma
formulas, phantom insertion, complete screening, and exponent-charge
equation. The counting route retains adiabatic one-flux insertion and the
one-orbital shift but assumes neither the plasma analogy nor screening.
-/
def laughlinFunctionalFractionalChargeHandoffDerivationObtains
    (framework : QuantumHallFramework T) :
    LaughlinFunctionalFractionalChargeHandoffDerivation → Prop
  | .oneComponentPlasmaPhantomScreeningAndExponentChargeIdentification =>
      framework.laughlinFractionalHallChargeDerivationObtains
          .plasmaPhantomChargeScreening ∧
        framework.EquationsSevenAndEightPlasmaFormulaAt ∧
          framework.normSquaredHasBoltzmannForm
              framework.selectedGroundState framework.selectedPlasma ∧
            framework.oneComponentPlasma framework.selectedPlasma ∧
              framework.plasmaCouplingEqualsTwiceExponent
                  framework.selectedPlasma framework.exponent ∧
                framework.phantomChargeInsertedAt
                    framework.selectedPlasma framework.insertionPoint ∧
                  framework.plasmaCompletelyScreensAt
                      framework.selectedPlasma framework.insertionPoint ∧
                    framework.fluxInsertionActsOnEveryOrbital
                        framework.insertedFlux framework.selectedGroundState
                          framework.quasiholeState ∧
                      (framework.exponent : Real) *
                          framework.chargeMagnitudeAt
                            framework.quasihole framework.bulkRegime =
                        framework.electronChargeMagnitude
  | .adiabaticFluxInsertionSingleOrbitalCountingAndExponentChargeIdentification =>
      framework.laughlinFractionalHallChargeDerivationObtains
          .fluxInsertionOrbitalStateCounting ∧
        framework.fluxQuantumInsertedAdiabatically
            framework.electronGas framework.insertedFlux
              framework.insertionPoint ∧
          framework.fluxInsertionActsOnEveryOrbital
              framework.insertedFlux framework.selectedGroundState
                framework.quasiholeState ∧
            framework.fluxInsertionMovesFluidByOneOrbital
                framework.insertedFlux framework.selectedGroundState ∧
              framework.stateAtFillingDenominator
                  framework.selectedGroundState framework.exponent ∧
                (framework.exponent : Real) *
                    framework.chargeMagnitudeAt
                      framework.quasihole framework.bulkRegime =
                  framework.electronChargeMagnitude

/--
The original screened-phantom argument joins the functional charge assignment
to fractional Hall charge while retaining the literal plasma formulas and
independent complete-screening assumption.
-/
theorem
    plasma_phantom_screening_realizes_source_sensitive_fractional_hall_charge
    (framework : QuantumHallFramework T)
    (source :
      framework.laughlinFractionalHallChargeDerivationObtains
        .plasmaPhantomChargeScreening) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime)
        framework.fractionalHallQuasiholeChargeModel
          .plasmaPhantomChargeScreening
            framework.laughlinFractionalHallChargeDerivationObtains
          .plasmaPhantomChargeScreening
            framework.laughlinFractionalHallChargeDerivationObtains
          .oneComponentPlasmaPhantomScreeningAndExponentChargeIdentification
            framework.laughlinFunctionalFractionalChargeHandoffDerivationObtains := by
  obtain ⟨fluid, filling, fluxSetup, fluxCalculation, plasmaMapping,
    screening, chargeCalculation, proper, positive⟩ := source
  have realizedSource :
      framework.laughlinFractionalHallChargeDerivationObtains
        .plasmaPhantomChargeScreening :=
    ⟨fluid, filling, fluxSetup, fluxCalculation, plasmaMapping,
      screening, chargeCalculation, proper, positive⟩
  have inserted := fluxCalculation fluxSetup
  have exponentEquation :=
    chargeCalculation plasmaMapping.1 plasmaMapping.2.1
      plasmaMapping.2.2.1 inserted.2.2.2 screening inserted.2.2.1
  have fractional :=
    framework.screening_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
      fluid filling fluxSetup fluxCalculation plasmaMapping screening
        chargeCalculation proper positive
  have chargeExplanation :=
    framework
      |>.laughlin_fractional_charge_source_realizes_source_structural_functional_charge_assignment_explanation
        .plasmaPhantomChargeScreening realizedSource
  have hallExplanation :=
    framework
      |>.plasma_screening_inputs_realize_source_structural_fractional_hall_charge_explanation
        fluid filling fluxSetup fluxCalculation plasmaMapping screening
          chargeCalculation proper positive
  apply
    framework.toFractionalHallQuasiholeChargeContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_fractional_hall_charge
        .plasmaPhantomChargeScreening
        framework.laughlinFractionalHallChargeDerivationObtains
        .plasmaPhantomChargeScreening
        framework.laughlinFractionalHallChargeDerivationObtains
        .oneComponentPlasmaPhantomScreeningAndExponentChargeIdentification
        framework.laughlinFunctionalFractionalChargeHandoffDerivationObtains
  · exact
      framework.excitation_charge_model_retains_paper_semantics
        framework.quasihole framework.bulkRegime
  · exact framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
  · rfl
  · exact fractional
  · exact chargeExplanation
  · exact hallExplanation
  · exact
      ⟨realizedSource,
        framework.plasma_mapping_result_retains_equations_seven_and_eight
          plasmaMapping,
        plasmaMapping.1, plasmaMapping.2.1, plasmaMapping.2.2.1,
        inserted.2.2.2, screening, inserted.2.1, exponentEquation⟩

/--
Laughlin's independent adiabatic one-flux/one-orbital counting argument joins
the same functional charge assignment to the same fractional-charge value
without requiring complete plasma screening or the plasma analogy.
-/
theorem
    single_orbital_flux_counting_realizes_source_sensitive_fractional_hall_charge
    (framework : QuantumHallFramework T)
    (source :
      framework.laughlinFractionalHallChargeDerivationObtains
        .fluxInsertionOrbitalStateCounting) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        (framework.excitationChargeModel
          framework.quasihole framework.bulkRegime)
        framework.fractionalHallQuasiholeChargeModel
          .fluxInsertionOrbitalStateCounting
            framework.laughlinFractionalHallChargeDerivationObtains
          .fluxInsertionOrbitalStateCounting
            framework.laughlinFractionalHallChargeDerivationObtains
          .adiabaticFluxInsertionSingleOrbitalCountingAndExponentChargeIdentification
            framework.laughlinFunctionalFractionalChargeHandoffDerivationObtains := by
  obtain ⟨fluid, filling, fluxSetup, fluxCalculation,
    orbitalShift, chargeCalculation, proper, positive⟩ := source
  have realizedSource :
      framework.laughlinFractionalHallChargeDerivationObtains
        .fluxInsertionOrbitalStateCounting :=
    ⟨fluid, filling, fluxSetup, fluxCalculation,
      orbitalShift, chargeCalculation, proper, positive⟩
  have inserted := fluxCalculation fluxSetup
  have exponentEquation := chargeCalculation filling orbitalShift
  have fractional :=
    framework
      |>.state_counting_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
        fluid filling fluxSetup fluxCalculation orbitalShift
          chargeCalculation proper positive
  have chargeExplanation :=
    framework
      |>.laughlin_fractional_charge_source_realizes_source_structural_functional_charge_assignment_explanation
        .fluxInsertionOrbitalStateCounting realizedSource
  have hallExplanation :=
    framework
      |>.orbital_counting_inputs_realize_source_structural_fractional_hall_charge_explanation
        fluid filling fluxSetup fluxCalculation orbitalShift
          chargeCalculation proper positive
  apply
    framework.toFractionalHallQuasiholeChargeContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_fractional_hall_charge
        .fluxInsertionOrbitalStateCounting
        framework.laughlinFractionalHallChargeDerivationObtains
        .fluxInsertionOrbitalStateCounting
        framework.laughlinFractionalHallChargeDerivationObtains
        .adiabaticFluxInsertionSingleOrbitalCountingAndExponentChargeIdentification
        framework.laughlinFunctionalFractionalChargeHandoffDerivationObtains
  · exact
      framework.excitation_charge_model_retains_paper_semantics
        framework.quasihole framework.bulkRegime
  · exact framework.fractional_hall_quasihole_charge_model_retains_paper_semantics
  · rfl
  · exact fractional
  · exact chargeExplanation
  · exact hallExplanation
  · exact
      ⟨realizedSource, fluxSetup.1, inserted.2.1,
        orbitalShift, filling, exponentEquation⟩

theorem laughlin_inputs_realize_selected_fractional_hall_quasihole_setup
    (framework : QuantumHallFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel :=
  ⟨framework.fractional_hall_quasihole_charge_model_retains_paper_semantics,
    setup, proper, positive⟩

theorem established_fractional_charge_establishes_shared_grounding
    (framework : QuantumHallFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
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
      framework.laughlin_inputs_realize_selected_fractional_hall_quasihole_setup
        setup proper positive
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem screening_establishes_grounded_shared_fractional_hall_quasihole_charge
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (filling :
      framework.stateAtFillingDenominator
        framework.selectedGroundState framework.exponent)
    (fluxSetup : framework.FluxInsertionSetup)
    (fluxCalculation : framework.FluxInsertionCalculation)
    (plasmaMapping : framework.PlasmaMappingResult)
    (screening :
      framework.plasmaCompletelyScreensAt
        framework.selectedPlasma framework.insertionPoint)
    (chargeCalculation : framework.ScreeningFractionalChargeCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        (framework.exponent : Real)⁻¹)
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
    framework.flux_insertion_realizes_shared_hall_quasihole_setup
      fluid filling fluxSetup fluxCalculation
  have established :=
    framework.screening_realizes_shared_fractional_hall_quasihole_charge
      fluid filling fluxSetup fluxCalculation plasmaMapping screening
        chargeCalculation proper positive
  exact
    shared
      |>.established_fractional_charge_and_grounding_establish_grounded_result
        established
        (framework
          |>.established_fractional_charge_establishes_shared_grounding
            setup proper positive)

theorem grounded_laughlin_fractional_charge_transfers_every_shared_claim
    (framework : QuantumHallFramework T)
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

def ChargeMagnitudePreservedUnderLocalization
    (framework : QuantumHallFramework T) : Prop :=
  framework.chargeMagnitudeAt
      framework.quasihole framework.bulkRegime =
    framework.chargeMagnitudeAt
      framework.quasihole framework.localizedBandRegime

theorem localization_transports_the_quasihole_fractional_charge_sector
    (framework : QuantumHallFramework T)
    (bulk :
      framework.FractionalChargeSectorAt
        framework.quasihole framework.bulkRegime)
    (localizedAdmissible :
      framework.admissibleExcitation
        framework.quasihole framework.localizedBandRegime)
    (preserves :
      framework.ChargeMagnitudePreservedUnderLocalization) :
    framework.FractionalChargeSectorAt
      framework.quasihole framework.localizedBandRegime := by
  rcases bulk with ⟨bulkCharge, bulkSector, bulkEquation⟩
  have localizedEstablished :=
    framework.admissible_excitation_establishes_charge_assignment
      localizedAdmissible
  have localizedSector :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.excitationChargeContext
        framework.quasihole framework.localizedBandRegime)
      localizedEstablished
  refine
    ⟨framework.chargeMagnitudeAt
      framework.quasihole framework.localizedBandRegime,
      by simpa [excitationChargeModel, excitationChargeContext,
        ChargeAssignmentContext.selectedModel,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction]
        using localizedSector,
      ?_⟩
  have bulkAssigned :
      framework.chargeMagnitudeAt
          framework.quasihole framework.bulkRegime = bulkCharge :=
    bulkSector.2.2
  have localizedAssigned :
      framework.chargeMagnitudeAt
          framework.quasihole framework.localizedBandRegime = bulkCharge :=
    preserves.symm.trans bulkAssigned
  simpa [localizedAssigned] using bulkEquation

def ExcitationAlgebraSetup
    (framework : QuantumHallFramework T) : Prop :=
  framework.operatorCoefficientInQuasiholeExpansion
      framework.selectedCreationOperator framework.quasiholeState ∧
    framework.elementarySymmetricPolynomialOperator
      framework.selectedCreationOperator ∧
      framework.symmetricOperatorsSpanSymmetricFunctions
        framework.selectedCreationOperator ∧
        framework.everyFermionicStateFactorsThroughGroundState
          framework.selectedGroundState

def ExcitationAlgebraCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.selectedGroundState =
      framework.jastrowState framework.exponent →
    framework.ExcitationAlgebraSetup →
      framework.operatorsGenerateEntireStateSpace
          framework.selectedCreationOperator ∧
        framework.independentParticleCreationOperator
          framework.selectedCreationOperator

theorem symmetric_operator_algebra_generates_the_fermionic_state_space
    (framework : QuantumHallFramework T)
    (stateIdentity :
      framework.selectedGroundState =
        framework.jastrowState framework.exponent)
    (setup : framework.ExcitationAlgebraSetup)
    (calculation : framework.ExcitationAlgebraCalculation) :
    framework.operatorsGenerateEntireStateSpace
        framework.selectedCreationOperator ∧
      framework.independentParticleCreationOperator
        framework.selectedCreationOperator :=
  calculation stateIdentity setup

def IncompressibilityTransportCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.electronicFluidState framework.selectedGroundState →
    framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState →
      framework.finiteExcitationCreationEnergy framework.quasihole →
        framework.incompressibleQuantumFluid
            framework.selectedGroundState ∧
          framework.longWavelengthCompressionModeGapped
              framework.selectedGroundState ∧
            framework.zeroTemperatureResistiveLossAbsent
            framework.selectedGroundState

/-!
Laughlin's source relation retains the journal p. 1397 dependency: the
selected electronic fluid, finite quasihole creation energy, compression as
excitation injection, and the calculation identifying the long-wavelength
compression gap, incompressibility, and zero-temperature loss suppression.
-/
def laughlinGappedFluidDerivationObtains
    (framework : QuantumHallFramework T) :
    LaughlinGappedFluidDerivation -> Prop
  | .finiteExcitationEnergyCompressionAndLongWavelengthInterpretation =>
      framework.electronicFluidState framework.selectedGroundState ∧
        framework.compressionEquivalentToExcitationInjection
            framework.selectedGroundState ∧
          framework.finiteExcitationCreationEnergy framework.quasihole ∧
            framework.IncompressibilityTransportCalculation

def toGappedIncompressibleFluidContext
    (framework : QuantumHallFramework T) :
    GappedIncompressibleFluidContext T.State T.State T.Regime where
  selectedDescription := framework.selectedGroundState
  selectedFluid := framework.selectedGroundState
  selectedRegime := framework.bulkRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.selectedGroundState ∧
          regime = framework.bulkRegime }
  quantumFluidState := fun description fluid regime =>
    description = fluid ∧
      framework.electronicFluidState fluid ∧
        regime = framework.bulkRegime
  excitationSpectrumGapped := fun _ fluid _ =>
    framework.longWavelengthCompressionModeGapped fluid
  incompressibleQuantumFluid := fun fluid _ =>
    framework.incompressibleQuantumFluid fluid
  lowEnergyDissipationSuppressed := fun fluid _ =>
    framework.zeroTemperatureResistiveLossAbsent fluid

def sharedGappedFluidModel
    (framework : QuantumHallFramework T) :
    GappedFluidModel T.State T.State T.Regime :=
  framework.toGappedIncompressibleFluidContext.selectedModel

theorem gapped_fluid_model_retains_paper_semantics
    (framework : QuantumHallFramework T) :
    framework.toGappedIncompressibleFluidContext
      |>.SelectedGappedFluidSemanticsAt
        framework.sharedGappedFluidModel :=
  rfl

def toGappedIncompressibleFluidInterpretation
    (framework : QuantumHallFramework T) :
    GappedIncompressibleFluidInterpretation
      (QuantumHallFramework T) T.State T.State T.State T.Regime where
  theoryUsesGappedFluidModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedGappedFluidModel
  gappedFluidModelRepresentsWorld := fun model world =>
    model = framework.sharedGappedFluidModel ∧
      world = model.fluid ∧
        framework.electronicFluidState world
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toGappedIncompressibleFluidContext.SharedClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = model.fluid ∧
      framework.toGappedIncompressibleFluidContext.SharedClaimHoldsAt
        model claim

theorem incompressible_fluid_inputs_realize_shared_gapped_fluid_setup
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState) :
    framework.toGappedIncompressibleFluidContext
      |>.GappedFluidSetupAt framework.sharedGappedFluidModel :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, fluid, rfl⟩⟩

theorem compression_calculation_realizes_shared_gap_establishment
    (framework : QuantumHallFramework T)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.GapEstablishmentAt framework.sharedGappedFluidModel := by
  intro setup
  exact (calculation setup.2.2.1 compression finiteEnergy).2.1

theorem compression_calculation_realizes_shared_gap_interpretation
    (framework : QuantumHallFramework T)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.GapInterpretationAt framework.sharedGappedFluidModel := by
  intro setup _gap
  have result := calculation setup.2.2.1 compression finiteEnergy
  exact ⟨result.1, result.2.2⟩

theorem laughlin_inputs_make_shared_gapped_fluid_route_applicable
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.GappedIncompressibleFluidRouteApplicableAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.setup_gap_and_interpretation_make_route_applicable
      framework.sharedGappedFluidModel
      framework.gapped_fluid_model_retains_paper_semantics
      (framework
        |>.incompressible_fluid_inputs_realize_shared_gapped_fluid_setup
          fluid)
      (framework
        |>.compression_calculation_realizes_shared_gap_establishment
          compression finiteEnergy calculation)
      (framework
        |>.compression_calculation_realizes_shared_gap_interpretation
          compression finiteEnergy calculation)

theorem laughlin_route_realizes_shared_gapped_incompressible_fluid
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.EstablishedGappedIncompressibleFluidAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.applicable_route_establishes_gapped_incompressible_fluid
      framework.sharedGappedFluidModel
      (framework.laughlin_inputs_make_shared_gapped_fluid_route_applicable
        fluid compression finiteEnergy calculation)

theorem laughlin_route_exhibits_nonvacuous_shared_gapped_incompressible_fluid
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.sharedGappedFluidModel
      |>.NonvacuousGappedIncompressibleFluidAt :=
  framework.toGappedIncompressibleFluidContext
    |>.established_gapped_fluid_exhibits_nonvacuous_gapped_incompressible_fluid
      framework.sharedGappedFluidModel
      (framework.laughlin_route_realizes_shared_gapped_incompressible_fluid
        fluid compression finiteEnergy calculation)

/--
Laughlin's compression and finite-excitation-energy route realizes the
structural explanation only together with its explicit incompressibility and
low-dissipation interpretation.
-/
theorem laughlin_route_realizes_structural_gapped_fluid_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.DirectStructuralGappedFluidExplanationAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.applicable_route_realizes_structural_gapped_fluid_explanation
      framework.sharedGappedFluidModel
      (framework.laughlin_inputs_make_shared_gapped_fluid_route_applicable
        fluid compression finiteEnergy calculation)

/-!
The p. 1397 finite-energy compression route realizes the source-sensitive
gapped-fluid explanation. It consumes neither the established shared endpoint
nor the ordinary structural explanation.
-/
theorem
    finite_excitation_compression_route_realizes_source_structural_gapped_fluid_explanation
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.DirectSourceStructuralGappedFluidExplanationAt
        framework.sharedGappedFluidModel
          .finiteExcitationEnergyCompressionAndLongWavelengthInterpretation
            framework.laughlinGappedFluidDerivationObtains :=
  framework.toGappedIncompressibleFluidContext
    |>.source_derivation_and_applicable_route_realize_source_structural_gapped_fluid_explanation
      .finiteExcitationEnergyCompressionAndLongWavelengthInterpretation
        framework.laughlinGappedFluidDerivationObtains
          ⟨fluid, compression, finiteEnergy, calculation⟩
          (framework.laughlin_inputs_make_shared_gapped_fluid_route_applicable
            fluid compression finiteEnergy calculation)

theorem laughlin_fluid_model_inputs_establish_theory_model_grounding
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState) :
    framework.toGappedIncompressibleFluidContext
      |>.TheoryModelGroundingAt
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.selectedGroundState
          framework.sharedGappedFluidModel := by
  let model := framework.sharedGappedFluidModel
  have theoryUse :
      framework.toGappedIncompressibleFluidInterpretation
        |>.theoryUsesGappedFluidModel framework model :=
    ⟨rfl, rfl⟩
  have worldRepresentation :
      framework.toGappedIncompressibleFluidInterpretation
        |>.gappedFluidModelRepresentsWorld
          model framework.selectedGroundState :=
    ⟨rfl, rfl, fluid⟩
  apply
    framework.toGappedIncompressibleFluidContext
      |>.theory_model_inputs_establish_grounding
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.selectedGroundState model
  · exact
      ⟨framework.gapped_fluid_model_retains_paper_semantics,
        framework.incompressible_fluid_inputs_realize_shared_gapped_fluid_setup
          fluid⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem laughlin_route_establishes_theory_model_grounded_gapped_fluid
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (calculation : framework.IncompressibilityTransportCalculation) :
    framework.toGappedIncompressibleFluidContext
      |>.TheoryModelGroundedGappedIncompressibleFluidAt
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.selectedGroundState
          framework.sharedGappedFluidModel := by
  have established :=
    framework.laughlin_route_realizes_shared_gapped_incompressible_fluid
      fluid compression finiteEnergy calculation
  exact
    framework.toGappedIncompressibleFluidContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.selectedGroundState
          framework.sharedGappedFluidModel
        established
        (framework
          |>.laughlin_fluid_model_inputs_establish_theory_model_grounding
            fluid)

theorem grounded_laughlin_gapped_fluid_transfers_every_shared_claim
    (framework : QuantumHallFramework T)
    (grounded :
      framework.toGappedIncompressibleFluidContext
        |>.TheoryModelGroundedGappedIncompressibleFluidAt
          framework.toGappedIncompressibleFluidInterpretation
          framework framework.selectedGroundState
            framework.sharedGappedFluidModel) :
    ∀ claim,
      (framework.toGappedIncompressibleFluidContext
        |>.toTheoryModelContext
          framework.toGappedIncompressibleFluidInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.GappedIncompressibleFluidContext.gappedFluidTheoryAt
            framework framework.sharedGappedFluidModel)
          claim ()) ∧
        (framework.toGappedIncompressibleFluidContext
          |>.toTheoryModelContext
            framework.toGappedIncompressibleFluidInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.GappedIncompressibleFluidContext.gappedFluidWorldAt
              framework.selectedGroundState
                framework.sharedGappedFluidModel)
            claim ()) :=
  framework.toGappedIncompressibleFluidContext
    |>.grounded_gapped_fluid_transfers_all_claims_to_theory_and_world
      framework.toGappedIncompressibleFluidInterpretation
        framework framework.selectedGroundState
          framework.sharedGappedFluidModel grounded

def HallPlateauCalculation
    (framework : QuantumHallFramework T) : Prop :=
  framework.FractionalChargeSectorAt
      framework.quasihole framework.localizedBandRegime →
    framework.impurityBandLocalizesExtraExcitations
        framework.localizedBandRegime →
      framework.gaugeInvarianceRelatesChargeAndConductance
          framework.localizedBandRegime →
        framework.smallDensityVariationLeavesConductanceFixed
            framework.localizedBandRegime ∧
          (framework.exponent : Real) * framework.hallConductance =
            framework.conductanceQuantum

def PaperScopeAssessment
    (framework : QuantumHallFramework T) : Prop :=
  framework.quasiholeRepresentationControlled framework.quasiholeState ∧
      framework.quasielelectronRepresentationApproximate
        framework.quasielelectronState ∧
      ¬framework.exactCrystallizationPointDetermined
          framework.electronGas ∧
        ¬framework.arbitraryDisorderPreservesHallEffect
          framework.electronGas

theorem incompressibility_fractional_charge_and_localization_yield_scoped_hall_response
    (framework : QuantumHallFramework T)
    (fluid :
      framework.electronicFluidState framework.selectedGroundState)
    (compression :
      framework.compressionEquivalentToExcitationInjection
        framework.selectedGroundState)
    (finiteEnergy :
      framework.finiteExcitationCreationEnergy framework.quasihole)
    (transportCalculation :
      framework.IncompressibilityTransportCalculation)
    (localizedFractionalCharge :
      framework.FractionalChargeSectorAt
        framework.quasihole framework.localizedBandRegime)
    (localization :
      framework.impurityBandLocalizesExtraExcitations
        framework.localizedBandRegime)
    (gaugeRelation :
      framework.gaugeInvarianceRelatesChargeAndConductance
        framework.localizedBandRegime)
    (hallCalculation : framework.HallPlateauCalculation)
    (scope : framework.PaperScopeAssessment) :
    framework.incompressibleQuantumFluid
          framework.selectedGroundState ∧
      framework.longWavelengthCompressionModeGapped
          framework.selectedGroundState ∧
        framework.zeroTemperatureResistiveLossAbsent
            framework.selectedGroundState ∧
          framework.smallDensityVariationLeavesConductanceFixed
              framework.localizedBandRegime ∧
            (framework.exponent : Real) * framework.hallConductance =
                framework.conductanceQuantum ∧
              framework.quasielelectronRepresentationApproximate
                framework.quasielelectronState ∧
                ¬framework.exactCrystallizationPointDetermined
                    framework.electronGas ∧
                  ¬framework.arbitraryDisorderPreservesHallEffect
                    framework.electronGas := by
  have transport :=
    transportCalculation fluid compression finiteEnergy
  have hall :=
    hallCalculation localizedFractionalCharge localization gaugeRelation
  exact
    ⟨transport.1, transport.2.1, transport.2.2, hall.1, hall.2, scope.2.1,
      scope.2.2.1, scope.2.2.2⟩

namespace Countermodels

structure ReducedEquationSixWavefunctionModel where
  particleNumberValue : Nat
  jastrowExponentValue : Nat
  selectedWavefunctionValue : Nat
  equationSixWavefunctionValue : Nat

def hasNamedJastrowState
    (model : ReducedEquationSixWavefunctionModel) : Prop :=
  1 < model.particleNumberValue ∧
    0 < model.jastrowExponentValue

def retainsEquationSixWavefunction
    (model : ReducedEquationSixWavefunctionModel) : Prop :=
  model.selectedWavefunctionValue = model.equationSixWavefunctionValue

def wrongEquationSixWavefunctionModel : ReducedEquationSixWavefunctionModel :=
  { particleNumberValue := 2
    jastrowExponentValue := 3
    selectedWavefunctionValue := 0
    equationSixWavefunctionValue := 1 }

theorem named_jastrow_state_does_not_supply_equation_six_wavefunction :
    hasNamedJastrowState wrongEquationSixWavefunctionModel ∧
      ¬retainsEquationSixWavefunction wrongEquationSixWavefunctionModel := by
  constructor
  · norm_num [hasNamedJastrowState,
      wrongEquationSixWavefunctionModel]
  · intro equality
    exact Nat.zero_ne_one equality

structure ReducedPlasmaFormulaModel where
  particleNumberValue : Nat
  inverseTemperatureValue : Real
  exponentValue : Nat
  normSquaredValue : Real
  boltzmannWeightValue : Real
  potentialValue : Real
  logarithmicPotentialValue : Real

def hasNamedBoltzmannPlasmaMapping
    (model : ReducedPlasmaFormulaModel) : Prop :=
  0 < model.particleNumberValue ∧
    0 < model.inverseTemperatureValue ∧
      0 < model.exponentValue

def retainsEquationsSevenAndEight
    (model : ReducedPlasmaFormulaModel) : Prop :=
  0 < model.particleNumberValue ∧
    0 < model.inverseTemperatureValue ∧
      0 < model.exponentValue ∧
        model.inverseTemperatureValue =
          1 / (model.exponentValue : Real) ∧
          model.normSquaredValue = model.boltzmannWeightValue ∧
            model.potentialValue = model.logarithmicPotentialValue

def wrongNamedBoltzmannPlasmaMapping : ReducedPlasmaFormulaModel where
  particleNumberValue := 1
  inverseTemperatureValue := 1
  exponentValue := 2
  normSquaredValue := 1
  boltzmannWeightValue := 1
  potentialValue := 0
  logarithmicPotentialValue := 0

/--
A named OCP Boltzmann mapping can preserve the displayed weight and potential
equalities while failing the source's `β = 1 / m` relation.
-/
theorem
    named_boltzmann_plasma_mapping_does_not_supply_equations_seven_and_eight :
    hasNamedBoltzmannPlasmaMapping wrongNamedBoltzmannPlasmaMapping ∧
      ¬retainsEquationsSevenAndEight wrongNamedBoltzmannPlasmaMapping := by
  constructor
  · norm_num [hasNamedBoltzmannPlasmaMapping,
      wrongNamedBoltzmannPlasmaMapping]
  · intro formulas
    norm_num [retainsEquationsSevenAndEight,
      wrongNamedBoltzmannPlasmaMapping] at formulas

structure ReducedTrialStateEnergyModel where
  independentEvidenceCount : Nat
  trialEnergyValue : Real
  groundEnergyLowerBoundValue : Real
  eigenstateResidualValue : Real

def HasVariationalTrialSupportAt
    (model : ReducedTrialStateEnergyModel) : Prop :=
  1 < model.independentEvidenceCount ∧
    model.groundEnergyLowerBoundValue ≤ model.trialEnergyValue

def IsExactGroundStateAt
    (model : ReducedTrialStateEnergyModel) : Prop :=
  model.trialEnergyValue = model.groundEnergyLowerBoundValue ∧
    model.eigenstateResidualValue = 0

def supportedTrialStateWithNonzeroResidual :
    ReducedTrialStateEnergyModel where
  independentEvidenceCount := 2
  trialEnergyValue := 1
  groundEnergyLowerBoundValue := 0
  eigenstateResidualValue := 1

theorem variational_support_does_not_establish_exact_ground_state :
    HasVariationalTrialSupportAt
        supportedTrialStateWithNonzeroResidual ∧
      ¬IsExactGroundStateAt
        supportedTrialStateWithNonzeroResidual := by
  norm_num [HasVariationalTrialSupportAt, IsExactGroundStateAt,
    supportedTrialStateWithNonzeroResidual]

structure ReducedPlasmaIncompressibilityModel where
  boltzmannMappingResidualValue : Real
  screeningResidualValue : Real
  quantumCompressionGapValue : Real
  compressionResponseValue : Real

def HasPlasmaRepresentationAt
    (model : ReducedPlasmaIncompressibilityModel) : Prop :=
  model.boltzmannMappingResidualValue = 0 ∧
    model.screeningResidualValue = 0

def HasQuantumIncompressibilityBridgeAt
    (model : ReducedPlasmaIncompressibilityModel) : Prop :=
  0 < model.quantumCompressionGapValue ∧
    model.compressionResponseValue = 0

def plasmaRepresentationWithoutQuantumGap :
    ReducedPlasmaIncompressibilityModel where
  boltzmannMappingResidualValue := 0
  screeningResidualValue := 0
  quantumCompressionGapValue := 0
  compressionResponseValue := 1

theorem plasma_mapping_alone_does_not_establish_quantum_incompressibility :
    HasPlasmaRepresentationAt
        plasmaRepresentationWithoutQuantumGap ∧
      ¬HasQuantumIncompressibilityBridgeAt
        plasmaRepresentationWithoutQuantumGap := by
  norm_num [HasPlasmaRepresentationAt,
    HasQuantumIncompressibilityBridgeAt,
    plasmaRepresentationWithoutQuantumGap]

structure ReducedHallPlateauModel where
  compressionGapValue : Real
  compressionResponseValue : Real
  localizedExcitationCount : Nat
  fractionalChargeValue : Real
  hallResponseDeviationValue : Real

def HasIncompressibleFluidAt
    (model : ReducedHallPlateauModel) : Prop :=
  0 < model.compressionGapValue ∧
    model.compressionResponseValue = 0

def HasLocalizedFractionalExcitationsAt
    (model : ReducedHallPlateauModel) : Prop :=
  0 < model.localizedExcitationCount ∧
    0 < |model.fractionalChargeValue|

def HasHallPlateauAt
    (model : ReducedHallPlateauModel) : Prop :=
  model.hallResponseDeviationValue = 0

def incompressibleFluidWithoutLocalizedPlateau :
    ReducedHallPlateauModel where
  compressionGapValue := 1
  compressionResponseValue := 0
  localizedExcitationCount := 0
  fractionalChargeValue := 0
  hallResponseDeviationValue := 1

theorem incompressibility_alone_does_not_establish_fractional_hall_plateau :
    HasIncompressibleFluidAt
        incompressibleFluidWithoutLocalizedPlateau ∧
      ¬HasLocalizedFractionalExcitationsAt
          incompressibleFluidWithoutLocalizedPlateau ∧
        ¬HasHallPlateauAt
          incompressibleFluidWithoutLocalizedPlateau := by
  norm_num [HasIncompressibleFluidAt,
    HasLocalizedFractionalExcitationsAt, HasHallPlateauAt,
    incompressibleFluidWithoutLocalizedPlateau]

end Countermodels

end QuantumHallFramework

end

end PhysicsLogic.Papers.Laughlin1983
