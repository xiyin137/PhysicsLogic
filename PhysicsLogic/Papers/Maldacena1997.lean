import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.ClassicalQuantum
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.QuantizedBraneRRFluxCharge
import PhysicsLogic.Framework.BraneWorldvolumeDecoupling
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Logic of Maldacena's 1997 D3-Brane Argument

This module formalizes the D3-brane route in sections 1 and 2 of the original
arXiv v1 paper. The large-`N` supergravity-sector conclusion is kept distinct
from the stronger full quantum duality conjecture.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Maldacena1997

universe u v w x y z

/-- Defining paper-local data for the stack sourcing the D3 geometry. -/
structure D3BraneStack where
  spatialWorldvolumeDimension : Nat
  braneCount : Nat
  fiveFormFluxUnits : Int
deriving DecidableEq, Repr

/-- The self-dual RR field strength appearing in the D3 solution. -/
structure D3RRFieldStrengthSelection where
  degree : Nat
deriving DecidableEq, Repr

/-- The sphere linking the D3 source in the six transverse dimensions. -/
structure D3LinkingSphereSelection where
  dimension : Nat
deriving DecidableEq, Repr

/-- Maldacena's charged D3 solution and quantized five-form-flux route. -/
inductive MaldacenaD3RRFluxDerivation where
  | chargedSupergravitySolutionAndQuantizedFiveFormFlux
deriving DecidableEq, Repr

namespace D3BraneStack

open PhysicsLogic.Framework

/--
Shared technical-framework view of the integer D3 charge measured by the
self-dual five-form flux. Admissibility records the paper's positive
three-dimensional brane stack; charge assignment remains a relation.
-/
def fiveFormChargeContext (selectedStack : D3BraneStack) :
    PhysicsLogic.Framework.ChargeAssignmentContext
      D3BraneStack Int Unit :=
  ChargeAssignmentContext.ofFunction
    (fun stack _ =>
      stack.spatialWorldvolumeDimension = 3 ∧ 0 < stack.braneCount)
    (fun stack _ => stack.fiveFormFluxUnits)
    selectedStack ()

theorem five_form_charge_context_is_functionally_realized
    (selectedStack : D3BraneStack) :
    (fiveFormChargeContext selectedStack).FunctionallyRealized := by
  exact
    ChargeAssignmentContext.ofFunction_is_functionally_realized
      (fun stack : D3BraneStack => fun (_ : Unit) =>
        stack.spatialWorldvolumeDimension = 3 ∧ 0 < stack.braneCount)
      (fun stack : D3BraneStack => fun (_ : Unit) =>
        stack.fiveFormFluxUnits)
      selectedStack ()

theorem five_form_charge_context_is_realized_by_flux_units
    (selectedStack : D3BraneStack) :
    (fiveFormChargeContext selectedStack).FunctionallyRealizedBy
      (fun stack : D3BraneStack => fun (_ : Unit) =>
        stack.fiveFormFluxUnits) :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    (fun stack : D3BraneStack => fun (_ : Unit) =>
      stack.spatialWorldvolumeDimension = 3 ∧ 0 < stack.braneCount)
    (fun stack : D3BraneStack => fun (_ : Unit) =>
      stack.fiveFormFluxUnits)
    selectedStack ()

end D3BraneStack

/--
Paper-local scaling data for the D3 decoupling limit. The sequence index
represents approaching `alpha' = 0`; no limiting or physical claim is stored as
a proof field.
-/
structure D3ScalingProfile where
  alphaPrime : Nat → Real
  bulkRadialCoordinate : Nat → Real
  interBraneSeparation : Nat → Real
  radialEnergyScale : Real
  higgsExpectationScale : Real
  stretchedStringMassScale : Real
  stringCouplingStrength : Real
  rrScalar : Real
  inverseYangMillsCouplingSquared : Real
  yangMillsThetaAngle : Real
  gaugeEnergy : Real
  properEnergy : Nat → Real
  worldvolumeEnergyDensity : Real
  worldvolumeEnergyDensityAt : Nat → Real
  nearExtremalHorizonScale : Real
  nearExtremalHorizonScaleAt : Nat → Real
  adsRadiusFourthInStringUnits : Real

/--
Dimensionless coefficients of the near-horizon metric after factoring out
`alpha'`. The radial argument is the fixed energy coordinate `U`.
-/
structure NearHorizonMetricData where
  antiDeSitterDimension : Nat
  sphereDimension : Nat
  radiusSquaredInStringUnits : Real
  worldvolumeWarpCoefficient : Real → Real
  radialWarpCoefficient : Real → Real
  sphereWarpCoefficient : Real

/--
Coefficient data for the full extremal D3-brane metric before the
near-horizon limit.  The four entries retain the paper's harmonic function
and the three coefficients multiplying `dx_parallel^2`, `dr^2`, and
`dOmega_5^2`; they are physical readouts, not definitions that make the
source equation true automatically.
-/
structure FullD3MetricData where
  harmonicFunctionValueAtStep : Nat → Real
  worldvolumeWarpCoefficientAtStep : Nat → Real
  transverseRadialWarpCoefficientAtStep : Nat → Real
  sphereWarpCoefficientAtStep : Nat → Real

/-- Gauge-group family used by the D3 worldvolume theory. -/
inductive GaugeGroupFamily where
  | unitary
deriving DecidableEq, Repr

/-- Representation of the worldvolume fields used explicitly in section 2. -/
inductive GaugeRepresentation where
  | adjoint
deriving DecidableEq, Repr

/-- The point on the D3-brane moduli space selected in the paper. -/
inductive WorldvolumeRegime where
  | superconformalPoint
deriving DecidableEq, Repr

/-- Orthogonal groups displayed in the D3 superconformal symmetry argument. -/
inductive D3OrthogonalSymmetry where
  | conformalSO24
  | rSymmetrySO6
deriving DecidableEq, Repr

/-- Explicit bosonic and supersymmetry content compared in section 2. -/
structure D3SuperconformalSymmetryData where
  conformalGroup : D3OrthogonalSymmetry
  rSymmetryGroup : D3OrthogonalSymmetry
  poincareSupersymmetryOrder : Nat
  superconformalEnhancementFactor : Nat
deriving DecidableEq, Repr

/--
Defining paper-local data for the D3 worldvolume theory. These are data, not
proof fields: the low-energy calculation must identify their displayed values.
-/
structure D3WorldvolumeTheoryData where
  spacetimeDimension : Nat
  supersymmetryOrder : Nat
  gaugeGroupFamily : GaugeGroupFamily
  gaugeRank : Nat
  realScalarFieldCount : Nat
  scalarRepresentation : GaugeRepresentation
  regime : WorldvolumeRegime
deriving DecidableEq, Repr

namespace D3ScalingProfile

def AlphaPrimeTendsToZero (profile : D3ScalingProfile) : Prop :=
  Filter.Tendsto profile.alphaPrime Filter.atTop (nhds 0)

def PositiveStringScale (profile : D3ScalingProfile) : Prop :=
  ∀ step, 0 < profile.alphaPrime step

/-- The defining fixed-energy relation `U = r / alpha'`, written without division. -/
def FixedRadialEnergyScale (profile : D3ScalingProfile) : Prop :=
  ∀ step,
    profile.bulkRadialCoordinate step =
      profile.alphaPrime step * profile.radialEnergyScale

/--
The brane separation is scaled independently of the bulk radial coordinate.
Keeping its ratio to `alpha'` fixed preserves the Coulomb-branch Higgs scale.
-/
def FixedHiggsExpectationScale (profile : D3ScalingProfile) : Prop :=
  ∀ step,
    profile.interBraneSeparation step =
      profile.alphaPrime step * profile.higgsExpectationScale

/-- The stretched-string mass is the fixed Higgs scale in paper units. -/
def FixedStretchedStringMass (profile : D3ScalingProfile) : Prop :=
  profile.stretchedStringMassScale = profile.higgsExpectationScale

/--
The later specialization to coincident D3 branes. This is a distinct choice
from merely keeping a possibly nonzero Higgs scale fixed in the limit.
-/
def AtSuperconformalPoint (profile : D3ScalingProfile) : Prop :=
  profile.higgsExpectationScale = 0 ∧
    profile.stretchedStringMassScale = 0

/-- The positive near-extremal energy density kept fixed on the brane. -/
def PositiveFixedWorldvolumeEnergyDensity
    (profile : D3ScalingProfile) : Prop :=
  0 < profile.worldvolumeEnergyDensity ∧
    ∀ step,
      profile.worldvolumeEnergyDensityAt step =
        profile.worldvolumeEnergyDensity

/--
The horizon coordinate `U_0` stays fixed while `alpha'` is taken to zero.
The scalar field stores the finite selected value; this relation keeps the
limit-indexed values tied to it.
-/
def FixedNearExtremalHorizonScale
    (profile : D3ScalingProfile) : Prop :=
  ∀ step,
    profile.nearExtremalHorizonScaleAt step =
      profile.nearExtremalHorizonScale

def DecouplingLimit (profile : D3ScalingProfile) : Prop :=
  profile.AlphaPrimeTendsToZero ∧
    profile.PositiveStringScale ∧
      0 < profile.radialEnergyScale ∧
        profile.FixedRadialEnergyScale ∧
          profile.FixedHiggsExpectationScale ∧
            profile.FixedStretchedStringMass

end D3ScalingProfile

/-- Physical descriptions appearing in the D3-brane argument. -/
inductive Description where
  | typeIIBWithD3Branes
  | d3WorldvolumeSYM
  | asymptoticClosedStringBulk
  | nearHorizonTypeIIB
  | nearHorizonSupergravity
  | nearExtremalD3BlackHole
deriving DecidableEq, Repr

/-- The limiting operation used in the D3-brane construction. -/
inductive PhysicalLimit where
  | d3Decoupling
deriving DecidableEq, Repr

/-- Regimes whose calculational roles must remain distinct. -/
inductive Regime where
  | largeNCurvatureControlled
  | perturbativeGaugeTheory
  | finiteNQuantumBulk
deriving DecidableEq, Repr

/-- The two descriptions compared by the observable dictionary. -/
inductive DualitySide where
  | fieldTheory
  | bulk
deriving DecidableEq, Repr

/-- Scaling assignments used in the large-`N` interpretation. -/
inductive RankScaling where
  | leadingLargeN
  | oneOverN
deriving DecidableEq, Repr

/--
The local-process scope stated in section 1.  Supergravity is used only when
the proper energy is parametrically above the AdS curvature scale while still
below the Planck scale.  The largeness relation remains paper-local because
the paper states a hierarchy rather than a numerical cutoff.
-/
def LocalSupergravityEnergyWindow
    (energyRatioIsLarge : Real → Prop)
    (adsCurvatureEnergyScale properEnergy planckEnergyScale : Real) : Prop :=
  0 < adsCurvatureEnergyScale ∧
    adsCurvatureEnergyScale < properEnergy ∧
      energyRatioIsLarge (properEnergy / adsCurvatureEnergyScale) ∧
        properEnergy < planckEnergyScale

/--
Paper-local semantic data. The relation-valued fields describe physical
notions; none carries a proof that the paper's conjecture is true.
-/
structure D3Framework
    (Boundary : Type u) (Observable : Type v) (Value : Type w)
    (Symmetry : Type x) (Coupling : Type y) (Effect : Type z) where
  rank : Nat
  stack : D3BraneStack
  scaling : D3ScalingProfile
  fullD3Metric : FullD3MetricData
  nearHorizonMetric : NearHorizonMetricData
  worldvolumeTheory : D3WorldvolumeTheoryData

  symmetryDataOf : Description → D3SuperconformalSymmetryData
  fieldTheoryValue : Observable → Value
  exactBulkValue : Boundary → Observable → Value
  supergravityValue : Observable → Value
  localProcessProperEnergy : Observable → Real
  adsCurvatureEnergyScale : Real
  planckEnergyScale : Real

  dimensionlessScaleIsLarge : Real → Prop
  energyRatioIsLarge : Real → Prop
  survivesLimit : Description → PhysicalLimit → Prop
  lowEnergySectorOf :
    Description → Description → PhysicalLimit → Prop
  decouplesFrom :
    Description → Description → PhysicalLimit → Prop
  sameQuantumTheory : Description → Description → Prop
  unitaryDescription : Description → Prop
  finiteProperExcitationsRemain :
    Description → PhysicalLimit → Prop
  finiteHawkingTemperature : Description → Prop
  hawkingRadiatesInto : Description → Description → Prop
  reliableApproximation :
    Description → Description → Regime → Prop
  hilbertSectorIncludedIn :
    Description → Description → Regime → Prop

  admissibleBoundaryCondition : Boundary → Prop
  exactDualWithBoundary :
    Description → Boundary → Description → Prop
  perturbativeDescriptionReliable : Description → Regime → Prop
  localSupergravityComputes : Observable → Prop

  bulkEffectScaling : Effect → RankScaling
  providesNonperturbativeDefinition :
    Description → Description → Prop

  supergravitySolutionCarriesD3Charge : D3BraneStack → Prop
  selfDualFiveFormFieldStrengthNonzero : D3BraneStack → Prop
  fiveFormFluxThroughLinkingSphere : D3BraneStack → Prop
  fiveFormFluxQuantized : D3BraneStack → Prop

inductive D3DecouplingTheory where
  | fourDimensionalN4YangMills
deriving DecidableEq, Repr

inductive D3DecouplingWorld where
  | selectedD3LowEnergySystem
deriving DecidableEq, Repr

/-- Maldacena's fixed-`U` D3 open-string decoupling derivation. -/
inductive D3WorldvolumeDecouplingDerivation where
  | fixedUOpenStringLowEnergyAndSuperconformalSpecialization
deriving DecidableEq, Repr

namespace D3Framework

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ClassicalQuantum

variable
  {Boundary : Type u} {Observable : Type v} {Value : Type w}
  {Symmetry : Type x} {Coupling : Type y} {Effect : Type z}

def D3Setup
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.stack.spatialWorldvolumeDimension = 3 ∧
    framework.stack.braneCount = framework.rank ∧
      framework.stack.fiveFormFluxUnits = framework.rank ∧
        0 < framework.rank ∧
          0 < framework.scaling.stringCouplingStrength

/--
The five-form flux map as a model of the selected D3-brane framework and its
represented physical brane stack.
-/
def fiveFormChargeInterpretation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    ChargeInterpretation
      (D3Framework Boundary Observable Value Symmetry Coupling Effect)
      D3BraneStack D3BraneStack Int Unit where
  theoryUsesChargeModel := fun theory model =>
    theory = framework ∧
      ∀ stack,
        model.chargeAt stack () = stack.fiveFormFluxUnits
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge _ =>
    theory = framework ∧
      model.carrier.spatialWorldvolumeDimension = 3 ∧
        0 < model.carrier.braneCount ∧
          model.carrier.fiveFormFluxUnits = charge
  physicalCarriesCharge := fun world model charge _ =>
    world = model.carrier ∧
      world.spatialWorldvolumeDimension = 3 ∧
        0 < world.braneCount ∧
          world.fiveFormFluxUnits = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = framework ∧
      (D3BraneStack.fiveFormChargeContext framework.stack).ClaimHoldsAt
        model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      (D3BraneStack.fiveFormChargeContext framework.stack).ClaimHoldsAt
        model claim

/-- Exact proof-free five-form charge model for the selected D3 stack. -/
def fiveFormChargeModel
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    ChargeModel D3BraneStack Int Unit :=
  (D3BraneStack.fiveFormChargeContext framework.stack).selectedModel

theorem five_form_charge_model_retains_paper_semantics
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.SelectedChargeSemanticsAt
      framework.fiveFormChargeModel :=
  rfl

theorem d3_stack_charge_and_rank_agree
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    framework.stack.spatialWorldvolumeDimension = 3 ∧
      framework.stack.braneCount = framework.rank ∧
        framework.stack.fiveFormFluxUnits = framework.rank :=
  ⟨setup.1, setup.2.1, setup.2.2.1⟩

theorem d3_stack_has_applicable_five_form_charge_assignment
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.FunctionalAssignmentRouteApplicableAt
      framework.fiveFormChargeModel := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      (D3BraneStack.fiveFormChargeContext framework.stack)
      (D3BraneStack.five_form_charge_context_is_realized_by_flux_units
        framework.stack)
      (by
        change framework.stack.spatialWorldvolumeDimension = 3 ∧
          0 < framework.stack.braneCount
        exact ⟨setup.1, by rw [setup.2.1]; exact setup.2.2.2.1⟩)

/--
The raw D3 setup and functional flux-units route explain the selected
five-form charge before the established assignment is consumed.
-/
theorem d3_stack_realizes_structural_functional_charge_assignment_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        framework.fiveFormChargeModel :=
  (D3BraneStack.fiveFormChargeContext framework.stack)
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      (framework.d3_stack_has_applicable_five_form_charge_assignment setup)

theorem d3_stack_establishes_five_form_charge_assignment
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.EstablishedFunctionalChargeAssignmentAt
      framework.fiveFormChargeModel := by
  have functional : framework.fiveFormChargeModel.FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have admissible :
      framework.fiveFormChargeModel.SelectedCarrierAdmissible := by
    change framework.stack.spatialWorldvolumeDimension = 3 ∧
      0 < framework.stack.braneCount
    exact ⟨setup.1, by rw [setup.2.1]; exact setup.2.2.2.1⟩
  have carries :
      framework.fiveFormChargeModel.carriesCharge
        framework.fiveFormChargeModel.carrier
        (framework.fiveFormChargeModel.chargeAt
          framework.fiveFormChargeModel.carrier
          framework.fiveFormChargeModel.regime)
        framework.fiveFormChargeModel.regime :=
    (functional
      framework.fiveFormChargeModel.carrier
      (framework.fiveFormChargeModel.chargeAt
        framework.fiveFormChargeModel.carrier
        framework.fiveFormChargeModel.regime)
      framework.fiveFormChargeModel.regime).mpr
        ⟨admissible, rfl⟩
  have unique : framework.fiveFormChargeModel.SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional framework.fiveFormChargeModel.carrier left
        framework.fiveFormChargeModel.regime).mp leftCharge
    have rightData :=
      (functional framework.fiveFormChargeModel.carrier right
        framework.fiveFormChargeModel.regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨admissible, carries⟩,
      ⟨admissible,
        ⟨framework.fiveFormChargeModel.chargeAt
          framework.fiveFormChargeModel.carrier
          framework.fiveFormChargeModel.regime,
          carries⟩,
        unique⟩⟩

/--
Original source: section 2. The D3 supergravity solution carries D3 charge,
its self-dual five-form has flux through `S^5`, and flux quantization fixes
the selected stack sector by `N`. This adapter adds no duality claim.
-/
theorem d3_stack_exhibits_nonvacuous_shared_charge_assignment
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    framework.fiveFormChargeModel
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (D3BraneStack.fiveFormChargeContext framework.stack)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.d3_stack_establishes_five_form_charge_assignment setup)

theorem established_d3_charge_assignment_realizes_every_shared_claim
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (established :
      (D3BraneStack.fiveFormChargeContext framework.stack)
        |>.EstablishedFunctionalChargeAssignmentAt
        framework.fiveFormChargeModel) :
    ∀ claim,
      (D3BraneStack.fiveFormChargeContext framework.stack).ClaimHoldsAt
        framework.fiveFormChargeModel claim :=
  (D3BraneStack.fiveFormChargeContext framework.stack)
    |>.established_assignment_realizes_every_shared_claim
      established

theorem d3_charge_model_inputs_establish_theory_model_grounding
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack).TheoryModelGroundingAt
      framework.fiveFormChargeInterpretation
      framework framework.stack
      framework.fiveFormChargeModel := by
  exact
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.theory_model_inputs_establish_grounding
        framework.fiveFormChargeInterpretation
        framework framework.stack
        framework.fiveFormChargeModel
        ⟨framework.five_form_charge_model_retains_paper_semantics,
          by
            change framework.stack.spatialWorldvolumeDimension = 3 ∧
              0 < framework.stack.braneCount
            exact
              ⟨setup.1, by rw [setup.2.1]; exact setup.2.2.2.1⟩⟩
        ⟨rfl, fun _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1.1, modelConclusion.1.2,
            modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1.1, modelConclusion.1.2,
            modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

theorem d3_stack_establishes_theory_model_grounded_five_form_charge_assignment
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.TheoryModelGroundedFunctionalChargeAssignmentAt
      framework.fiveFormChargeInterpretation
      framework framework.stack
      framework.fiveFormChargeModel := by
  have established :=
    framework.d3_stack_establishes_five_form_charge_assignment setup
  exact
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        framework.fiveFormChargeInterpretation
        established
        (framework
          |>.d3_charge_model_inputs_establish_theory_model_grounding setup)

theorem grounded_d3_charge_assignment_transfers_every_shared_claim
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    ∀ claim,
      ((D3BraneStack.fiveFormChargeContext framework.stack)
          |>.toAssignmentTheoryModelContext
            framework.fiveFormChargeInterpretation
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            framework framework.fiveFormChargeModel)
          claim ()) ∧
        ((D3BraneStack.fiveFormChargeContext framework.stack)
            |>.toAssignmentTheoryModelContext
              framework.fiveFormChargeInterpretation
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              framework.stack framework.fiveFormChargeModel)
            claim ()) := by
  have grounded :=
    framework.d3_stack_establishes_theory_model_grounded_five_form_charge_assignment
      setup
  exact
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

theorem d3_stack_has_well_defined_five_form_charge
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack).ChargeWellDefinedAt
      framework.stack () := by
  exact
    ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
      (D3BraneStack.fiveFormChargeContext framework.stack)
      (framework.d3_stack_establishes_five_form_charge_assignment setup)

theorem d3_stack_occupies_rank_five_form_charge_sector
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup) :
    (D3BraneStack.fiveFormChargeContext framework.stack).OccupiesChargeSectorAt
      framework.stack (framework.rank : Int) () := by
  have established :=
    framework.d3_stack_establishes_five_form_charge_assignment setup
  have assigned :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (D3BraneStack.fiveFormChargeContext framework.stack)
      established
  simpa [fiveFormChargeModel, D3BraneStack.fiveFormChargeContext,
    ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
    ChargeAssignmentContext.ofFunction, setup.2.2.1] using assigned

/-! ## Shared quantized brane RR-flux charge route -/

def selectedD3RRFieldStrength : D3RRFieldStrengthSelection :=
  ⟨5⟩

def selectedD3LinkingSphere : D3LinkingSphereSelection :=
  ⟨5⟩

/-- Exact section-2 calculation boundary for the D3 five-form source. -/
def D3FiveFormFluxQuantizationCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.D3Setup ->
    framework.supergravitySolutionCarriesD3Charge framework.stack ∧
      framework.selfDualFiveFormFieldStrengthNonzero framework.stack ∧
        framework.fiveFormFluxThroughLinkingSphere framework.stack ∧
          framework.fiveFormFluxQuantized framework.stack

/-- Raw source relation, independent of every shared established endpoint. -/
def maldacenaD3RRFluxDerivationObtains
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    MaldacenaD3RRFluxDerivation -> Prop
  | .chargedSupergravitySolutionAndQuantizedFiveFormFlux =>
      framework.D3Setup ∧
        framework.D3FiveFormFluxQuantizationCalculation

theorem maldacena_d3_rr_flux_source_makes_shared_charge_route_applicable
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source :
      framework.maldacenaD3RRFluxDerivationObtains
        .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.FunctionalAssignmentRouteApplicableAt
        framework.fiveFormChargeModel :=
  framework.d3_stack_has_applicable_five_form_charge_assignment source.1

/--
The charged D3 solution and quantized five-form source relation realize the
source-sensitive base charge explanation without consuming any shared RR-flux
endpoint.
-/
theorem
    charged_d3_solution_and_quantized_five_form_flux_realize_source_structural_functional_charge_assignment_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source :
      framework.maldacenaD3RRFluxDerivationObtains
        .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    (D3BraneStack.fiveFormChargeContext framework.stack)
      |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        framework.fiveFormChargeModel
          .chargedSupergravitySolutionAndQuantizedFiveFormFlux
            framework.maldacenaD3RRFluxDerivationObtains :=
  (D3BraneStack.fiveFormChargeContext framework.stack)
    |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux
        framework.maldacenaD3RRFluxDerivationObtains source
          (framework
            |>.maldacena_d3_rr_flux_source_makes_shared_charge_route_applicable
              source)

def quantizedD3RRFluxChargeContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    QuantizedBraneRRFluxChargeContext
      D3BraneStack D3RRFieldStrengthSelection
        D3LinkingSphereSelection Unit where
  selectedSource := framework.stack
  selectedFieldStrength := selectedD3RRFieldStrength
  selectedLinkingCycle := selectedD3LinkingSphere
  selectedChargeUnits := framework.rank
  selectedRegime := ()
  chargeAssignment := D3BraneStack.fiveFormChargeContext framework.stack
  chargeAt := fun stack _ => stack.fiveFormFluxUnits
  rrFieldStrengthSourcedBy := fun field stack _ =>
    field.degree = 5 ∧
      framework.supergravitySolutionCarriesD3Charge stack ∧
        framework.selfDualFiveFormFieldStrengthNonzero stack
  linkingCycleFor := fun sphere stack _ =>
    sphere.dimension = 5 ∧
      framework.fiveFormFluxThroughLinkingSphere stack
  rrFluxQuantizedOn := fun field sphere units _ =>
    field.degree = 5 ∧ sphere.dimension = 5 ∧
      units = framework.rank ∧
        framework.fiveFormFluxQuantized framework.stack

def quantizedD3RRFluxChargeModel
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    QuantizedBraneRRFluxChargeModel
      D3BraneStack D3RRFieldStrengthSelection
        D3LinkingSphereSelection Unit :=
  framework.quantizedD3RRFluxChargeContext.calculationModel

theorem quantized_d3_rr_flux_charge_model_retains_paper_semantics
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    framework.quantizedD3RRFluxChargeContext
      |>.SelectedQuantizedBraneRRFluxSemanticsAt
        framework.quantizedD3RRFluxChargeModel :=
  rfl

theorem maldacena_source_derivation_realizes_shared_quantized_d3_rr_flux_route
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.QuantizedBraneRRFluxChargeRouteApplicableAt
        framework.quantizedD3RRFluxChargeModel := by
  rcases source with ⟨setup, calculation⟩
  have calculationAt : framework.D3FiveFormFluxQuantizationCalculation :=
    calculation
  have outputs := calculationAt setup
  have sharedSetup :
      framework.quantizedD3RRFluxChargeContext.BraneRRFluxSetupAt
        framework.quantizedD3RRFluxChargeModel := by
    refine ⟨?_, ?_, ?_⟩
    · change framework.stack.spatialWorldvolumeDimension = 3 ∧
        0 < framework.stack.braneCount
      exact ⟨setup.1, by rw [setup.2.1]; exact setup.2.2.2.1⟩
    · change
        (selectedD3RRFieldStrength.degree = 5 ∧
          framework.supergravitySolutionCarriesD3Charge framework.stack ∧
            framework.selfDualFiveFormFieldStrengthNonzero framework.stack)
      exact ⟨rfl, outputs.1, outputs.2.1⟩
    · change
        (selectedD3LinkingSphere.dimension = 5 ∧
          framework.fiveFormFluxThroughLinkingSphere framework.stack)
      exact ⟨rfl, outputs.2.2.1⟩
  have assignment :
      framework.quantizedD3RRFluxChargeModel.chargeAssignment
        |>.EstablishedFunctionalChargeAssignmentAt
          framework.quantizedD3RRFluxChargeModel.selectedChargeModel := by
    simpa [quantizedD3RRFluxChargeModel,
      quantizedD3RRFluxChargeContext,
      QuantizedBraneRRFluxChargeContext.calculationModel,
      QuantizedBraneRRFluxChargeModel.selectedChargeModel,
      fiveFormChargeModel] using
        framework.d3_stack_establishes_five_form_charge_assignment setup
  refine
    ⟨framework.quantized_d3_rr_flux_charge_model_retains_paper_semantics,
      sharedSetup, assignment, ?_⟩
  intro _sharedSetup
  exact
    ⟨⟨rfl, rfl, rfl, outputs.2.2.2⟩, setup.2.2.1⟩

theorem maldacena_source_derivation_establishes_shared_quantized_d3_rr_flux_charge
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.EstablishedQuantizedBraneRRFluxChargeAt
        framework.quantizedD3RRFluxChargeModel :=
  framework.quantizedD3RRFluxChargeContext
    |>.applicable_route_establishes_quantized_brane_rr_flux_charge
      (framework
        |>.maldacena_source_derivation_realizes_shared_quantized_d3_rr_flux_route
          source)

theorem maldacena_source_derivation_exhibits_nonvacuous_quantized_d3_rr_flux_charge
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.NonvacuousQuantizedBraneRRFluxChargeAt
        framework.quantizedD3RRFluxChargeModel :=
  framework.quantizedD3RRFluxChargeContext
    |>.established_quantized_charge_exhibits_nonvacuous_route
      (framework
        |>.maldacena_source_derivation_establishes_shared_quantized_d3_rr_flux_charge
          source)

theorem maldacena_inputs_realize_structural_quantized_d3_rr_flux_charge_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.DirectStructuralQuantizedBraneRRFluxChargeExplanationAt
        framework.quantizedD3RRFluxChargeModel :=
  framework.quantizedD3RRFluxChargeContext
    |>.applicable_route_realizes_structural_quantized_brane_rr_flux_charge_explanation
      (framework
        |>.maldacena_source_derivation_realizes_shared_quantized_d3_rr_flux_route
          source)

theorem maldacena_inputs_realize_source_structural_quantized_d3_rr_flux_charge_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.DirectSourceStructuralQuantizedBraneRRFluxChargeExplanationAt
        framework.quantizedD3RRFluxChargeModel
          .chargedSupergravitySolutionAndQuantizedFiveFormFlux
            framework.maldacenaD3RRFluxDerivationObtains :=
  framework.quantizedD3RRFluxChargeContext
    |>.source_derivation_and_applicable_route_realize_source_structural_quantized_brane_rr_flux_charge_explanation
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux
      framework.maldacenaD3RRFluxDerivationObtains source
      (framework
        |>.maldacena_source_derivation_realizes_shared_quantized_d3_rr_flux_route
          source)

def quantizedD3RRFluxChargeInterpretation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    QuantizedBraneRRFluxChargeInterpretation
      (D3Framework Boundary Observable Value Symmetry Coupling Effect)
      D3BraneStack D3BraneStack D3RRFieldStrengthSelection
        D3LinkingSphereSelection Unit where
  theoryUsesQuantizedBraneRRFluxModel := fun theory model =>
    theory = framework ∧ model = framework.quantizedD3RRFluxChargeModel
  quantizedBraneRRFluxModelRepresentsWorld := fun model world =>
    model = framework.quantizedD3RRFluxChargeModel ∧ world = model.source
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.quantizedD3RRFluxChargeContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = model.source ∧
      framework.quantizedD3RRFluxChargeContext.ClaimHoldsAt model claim

theorem maldacena_quantized_d3_rr_flux_inputs_establish_theory_model_grounding
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext.TheoryModelGroundingAt
      framework.quantizedD3RRFluxChargeInterpretation
      framework framework.stack framework.quantizedD3RRFluxChargeModel := by
  have route :=
    framework.maldacena_source_derivation_realizes_shared_quantized_d3_rr_flux_route
      source
  exact
    framework.quantizedD3RRFluxChargeContext
      |>.theory_model_inputs_establish_grounding
        framework.quantizedD3RRFluxChargeInterpretation
        framework framework.stack framework.quantizedD3RRFluxChargeModel
        ⟨route.1, route.2.1⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (fun _claim claim => ⟨rfl, claim⟩)
        (fun _claim claim => ⟨rfl, claim⟩)

theorem maldacena_source_derivation_establishes_grounded_quantized_d3_rr_flux_charge
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    framework.quantizedD3RRFluxChargeContext
      |>.TheoryModelGroundedQuantizedBraneRRFluxChargeAt
        framework.quantizedD3RRFluxChargeInterpretation
        framework framework.stack framework.quantizedD3RRFluxChargeModel :=
  ⟨framework
      |>.maldacena_source_derivation_establishes_shared_quantized_d3_rr_flux_charge
        source,
    framework
      |>.maldacena_quantized_d3_rr_flux_inputs_establish_theory_model_grounding
        source⟩

theorem grounded_maldacena_quantized_d3_rr_flux_charge_transfers_every_claim
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source : framework.maldacenaD3RRFluxDerivationObtains
      .chargedSupergravitySolutionAndQuantizedFiveFormFlux) :
    ∀ claim,
      (framework.quantizedD3RRFluxChargeContext.toTheoryModelContext
          framework.quantizedD3RRFluxChargeInterpretation).theoryEntails
        (QuantizedBraneRRFluxChargeContext.theoryAt
          framework framework.quantizedD3RRFluxChargeModel) claim () ∧
      (framework.quantizedD3RRFluxChargeContext.toTheoryModelContext
          framework.quantizedD3RRFluxChargeInterpretation).trueIn
        (QuantizedBraneRRFluxChargeContext.worldAt
          framework.stack framework.quantizedD3RRFluxChargeModel) claim () :=
  framework.quantizedD3RRFluxChargeContext
    |>.grounded_charge_transfers_every_claim
      (framework
        |>.maldacena_source_derivation_establishes_grounded_quantized_d3_rr_flux_charge
          source)

def D3DecouplingLimit
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.scaling.DecouplingLimit

/-- The dimensionless D3 effective coupling `g N` in the paper's conventions. -/
def EffectiveTHooftCoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Real :=
  framework.scaling.stringCouplingStrength * framework.rank

/--
The dimensionless large-`N` parameter `N/g` in the S-dual frame used in the
footnote following equation (2.4).
-/
noncomputable def SDualEffectiveCoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Real :=
  framework.rank / framework.scaling.stringCouplingStrength

/-- The D3 radius relation `R^4 / alpha'^2 = 4 pi g N`. -/
def D3RadiusRelation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.scaling.adsRadiusFourthInStringUnits =
    4 * Real.pi * framework.EffectiveTHooftCoupling

/--
The harmonic function in the full extremal D3-brane solution, equation (2.2):
`H(r)=1+4 pi g N alpha'^2/r^4`.
-/
noncomputable def D3HarmonicFunctionAtStep
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (step : Nat) : Real :=
  1 +
    4 * Real.pi * framework.EffectiveTHooftCoupling *
        framework.scaling.alphaPrime step ^ 2 /
        framework.scaling.bulkRadialCoordinate step ^ 4

/--
Original section-2 equation (2.2) at one positive radial coordinate:

`ds^2 = f^(-1/2) dx_parallel^2
  + f^(1/2) (dr^2 + r^2 dOmega_5^2)`,

with `f = 1 + 4 pi g N alpha'^2 / r^4`.

The radial-domain premise is kept outside this proposition because the
printed supergravity solution is used away from the D3 source.  The square
root encoding retains the source's half-powers while making their positive
branch explicit.
-/
def EquationTwoTwoFullD3MetricFormulaAtStep
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (step : Nat) : Prop :=
  framework.fullD3Metric.harmonicFunctionValueAtStep step =
      framework.D3HarmonicFunctionAtStep step ∧
    0 < framework.fullD3Metric.harmonicFunctionValueAtStep step ∧
      framework.fullD3Metric.worldvolumeWarpCoefficientAtStep step =
        (Real.sqrt
          (framework.fullD3Metric.harmonicFunctionValueAtStep step))⁻¹ ∧
        framework.fullD3Metric.transverseRadialWarpCoefficientAtStep step =
          Real.sqrt
            (framework.fullD3Metric.harmonicFunctionValueAtStep step) ∧
          framework.fullD3Metric.sphereWarpCoefficientAtStep step =
            Real.sqrt
                (framework.fullD3Metric.harmonicFunctionValueAtStep step) *
              framework.scaling.bulkRadialCoordinate step ^ 2

/--
The full equation-(2.2) metric formula on every selected positive-radial
point.  This is a paper-local physical input; it is deliberately not inferred
from the name "D3 solution" or from the later near-horizon output.
-/
def EquationTwoTwoFullD3MetricFormula
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ step,
    0 < framework.scaling.bulkRadialCoordinate step →
      framework.EquationTwoTwoFullD3MetricFormulaAtStep step

theorem equation_two_two_full_d3_metric_formula_retains_harmonic_function
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (formula : framework.EquationTwoTwoFullD3MetricFormula)
    (step : Nat)
    (radialPositive : 0 < framework.scaling.bulkRadialCoordinate step) :
    framework.fullD3Metric.harmonicFunctionValueAtStep step =
      framework.D3HarmonicFunctionAtStep step :=
  (formula step radialPositive).1

/--
Multiplying the harmonic function by `alpha'^2` isolates the finite
near-horizon quantity after `r=alpha' U`.
-/
noncomputable def RescaledD3HarmonicFunctionAtStep
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (step : Nat) : Real :=
  framework.scaling.alphaPrime step ^ 2 *
    framework.fullD3Metric.harmonicFunctionValueAtStep step

def D3HarmonicNearHorizonLimit
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  Filter.Tendsto
    framework.RescaledD3HarmonicFunctionAtStep
    Filter.atTop
    (nhds
      (4 * Real.pi * framework.EffectiveTHooftCoupling /
        framework.scaling.radialEnergyScale ^ 4))

theorem rescaled_d3_harmonic_function_after_fixed_u_substitution
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (limit : framework.D3DecouplingLimit)
    (formula : framework.EquationTwoTwoFullD3MetricFormula)
    (step : Nat) :
    framework.RescaledD3HarmonicFunctionAtStep step =
      framework.scaling.alphaPrime step ^ 2 +
        4 * Real.pi * framework.EffectiveTHooftCoupling /
          framework.scaling.radialEnergyScale ^ 4 := by
  have alphaNonzero : framework.scaling.alphaPrime step ≠ 0 :=
    ne_of_gt (limit.2.1 step)
  have radialNonzero : framework.scaling.radialEnergyScale ≠ 0 :=
    ne_of_gt limit.2.2.1
  have radialPositive :
      0 < framework.scaling.bulkRadialCoordinate step := by
    rw [limit.2.2.2.1 step]
    exact mul_pos (limit.2.1 step) limit.2.2.1
  have harmonicFormula :=
    framework.equation_two_two_full_d3_metric_formula_retains_harmonic_function
      formula step radialPositive
  unfold RescaledD3HarmonicFunctionAtStep
  rw [harmonicFormula]
  unfold D3HarmonicFunctionAtStep
  rw [show framework.scaling.bulkRadialCoordinate step =
      framework.scaling.alphaPrime step *
        framework.scaling.radialEnergyScale from limit.2.2.2.1 step]
  field_simp [alphaNonzero, radialNonzero]

/--
The constant `1` in the full D3 harmonic function disappears in the
decoupling limit, while the charge term remains finite in rescaled units.
-/
theorem d3_harmonic_function_loses_constant_term
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (limit : framework.D3DecouplingLimit)
    (formula : framework.EquationTwoTwoFullD3MetricFormula) :
    framework.D3HarmonicNearHorizonLimit := by
  have alphaSquared :
      Filter.Tendsto
        (fun step => framework.scaling.alphaPrime step ^ 2)
        Filter.atTop (nhds 0) := by
    simpa using limit.1.pow 2
  have shifted :=
    alphaSquared.add_const
      (4 * Real.pi * framework.EffectiveTHooftCoupling /
        framework.scaling.radialEnergyScale ^ 4)
  unfold D3HarmonicNearHorizonLimit
  convert shifted using 1
  · funext step
    exact
      rescaled_d3_harmonic_function_after_fixed_u_substitution
        framework limit formula step
  · simp

def HasAdS5TimesS5Dimensions
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.nearHorizonMetric.antiDeSitterDimension = 5 ∧
    framework.nearHorizonMetric.sphereDimension = 5

/--
The metric in equation (2.3), after extracting the overall `alpha'`:

`U²/L² dx_parallel² + L² dU²/U² + L² dOmega_5²`,

where `L² = sqrt(4 pi g N)`.
-/
def HasD3NearHorizonMetricCoefficients
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.nearHorizonMetric.radiusSquaredInStringUnits =
      Real.sqrt (4 * Real.pi * framework.EffectiveTHooftCoupling) ∧
    framework.scaling.adsRadiusFourthInStringUnits =
      framework.nearHorizonMetric.radiusSquaredInStringUnits ^ 2 ∧
    (∀ radialEnergy,
      framework.nearHorizonMetric.worldvolumeWarpCoefficient radialEnergy =
        radialEnergy ^ 2 /
          framework.nearHorizonMetric.radiusSquaredInStringUnits) ∧
    (∀ radialEnergy,
      framework.nearHorizonMetric.radialWarpCoefficient radialEnergy =
        framework.nearHorizonMetric.radiusSquaredInStringUnits /
          radialEnergy ^ 2) ∧
    framework.nearHorizonMetric.sphereWarpCoefficient =
      framework.nearHorizonMetric.radiusSquaredInStringUnits

def NearHorizonGeometryIsAdS5xS5
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.HasAdS5TimesS5Dimensions ∧
    framework.HasD3NearHorizonMetricCoefficients

theorem near_horizon_metric_coefficients_imply_radius_relation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (metric : framework.HasD3NearHorizonMetricCoefficients) :
    framework.D3RadiusRelation := by
  have effectiveNonnegative :
      0 ≤ framework.EffectiveTHooftCoupling := by
    unfold EffectiveTHooftCoupling
    exact mul_nonneg (le_of_lt setup.2.2.2.2) (Nat.cast_nonneg _)
  have scaleNonnegative :
      0 ≤ 4 * Real.pi * framework.EffectiveTHooftCoupling :=
    mul_nonneg
      (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos))
      effectiveNonnegative
  calc
    framework.scaling.adsRadiusFourthInStringUnits =
        framework.nearHorizonMetric.radiusSquaredInStringUnits ^ 2 :=
      metric.2.1
    _ = (Real.sqrt
          (4 * Real.pi * framework.EffectiveTHooftCoupling)) ^ 2 := by
      rw [metric.1]
    _ = 4 * Real.pi * framework.EffectiveTHooftCoupling :=
      Real.sq_sqrt scaleNonnegative

/--
The near-extremal horizon relation displayed with equation (2.5):
`U_0^4 = (2^7/3) pi^4 g^2 mu`.  The nonnegative branch records that
`U_0` is a horizon radius rather than an arbitrary fourth root.
-/
def NearExtremalHorizonScaleRelation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  0 ≤ framework.scaling.nearExtremalHorizonScale ∧
    framework.scaling.nearExtremalHorizonScale ^ 4 =
      ((2 : Real) ^ 7 / 3) * Real.pi ^ 4 *
        framework.scaling.stringCouplingStrength ^ 2 *
          framework.scaling.worldvolumeEnergyDensity

/-- The positive finite horizon scale retained through the decoupling limit. -/
def FiniteNearExtremalHorizonScale
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  0 < framework.scaling.nearExtremalHorizonScale ∧
    framework.scaling.FixedNearExtremalHorizonScale

/--
The displayed relation makes the selected nonnegative horizon scale positive
when the near-extremal energy density and string coupling are positive.
-/
theorem near_extremal_energy_density_and_relation_give_finite_horizon_scale
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (energyDensity :
      framework.scaling.PositiveFixedWorldvolumeEnergyDensity)
    (relation : framework.NearExtremalHorizonScaleRelation)
    (fixedScale : framework.scaling.FixedNearExtremalHorizonScale) :
    framework.FiniteNearExtremalHorizonScale := by
  have rightHandSidePositive :
      0 <
        ((2 : Real) ^ 7 / 3) * Real.pi ^ 4 *
          framework.scaling.stringCouplingStrength ^ 2 *
            framework.scaling.worldvolumeEnergyDensity := by
    have couplingPositive : 0 < framework.scaling.stringCouplingStrength :=
      setup.2.2.2.2
    have energyDensityPositive :
        0 < framework.scaling.worldvolumeEnergyDensity :=
      energyDensity.1
    positivity
  have fourthPowerPositive :
      0 < framework.scaling.nearExtremalHorizonScale ^ 4 := by
    rw [relation.2]
    exact rightHandSidePositive
  have scaleNonzero :
      framework.scaling.nearExtremalHorizonScale ≠ 0 := by
    intro scaleZero
    rw [scaleZero] at fourthPowerPositive
    norm_num at fourthPowerPositive
  exact
    ⟨lt_of_le_of_ne relation.1 (Ne.symm scaleNonzero), fixedScale⟩

/--
The redshift relation following the near-extremal metric. Multiplication by
`sqrt alpha'` expresses proper energy in string units, and the right-hand side
is independent of the step approaching the limit.
-/
def ProperEnergyRedshiftRelation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ step,
    Real.sqrt (framework.scaling.alphaPrime step) *
        framework.scaling.properEnergy step =
      framework.scaling.gaugeEnergy *
          Real.sqrt (Real.sqrt
            (4 * Real.pi * framework.EffectiveTHooftCoupling)) /
        framework.scaling.radialEnergyScale

def StringUnitProperEnergyIsConstant
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∃ energyInStringUnits,
    ∀ step,
      Real.sqrt (framework.scaling.alphaPrime step) *
          framework.scaling.properEnergy step =
        energyInStringUnits

theorem proper_energy_redshift_is_alpha_prime_independent
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (redshift : framework.ProperEnergyRedshiftRelation) :
    framework.StringUnitProperEnergyIsConstant := by
  refine
    ⟨framework.scaling.gaugeEnergy *
          Real.sqrt (Real.sqrt
            (4 * Real.pi * framework.EffectiveTHooftCoupling)) /
        framework.scaling.radialEnergyScale, ?_⟩
  exact redshift

/--
The explicit field-theory content identified in section 2: a four-dimensional
`N = 4` `U(N)` theory at the superconformal point, including the six real
adjoint scalar fields displayed immediately after the identification.
-/
def HasFourDimensionalN4UNSYMContent
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.worldvolumeTheory.spacetimeDimension = 4 ∧
    framework.worldvolumeTheory.supersymmetryOrder = 4 ∧
      framework.worldvolumeTheory.gaugeGroupFamily = .unitary ∧
        framework.worldvolumeTheory.gaugeRank = framework.rank ∧
          framework.worldvolumeTheory.realScalarFieldCount = 6 ∧
            framework.worldvolumeTheory.scalarRepresentation = .adjoint ∧
              framework.worldvolumeTheory.regime = .superconformalPoint

/--
The low-energy D3 description both survives the decoupling limit and has the
defining worldvolume content of four-dimensional `N = 4` `U(N)` SYM.
-/
def WorldvolumeLimitIsSYM
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.survivesLimit
      .d3WorldvolumeSYM .d3Decoupling ∧
    framework.scaling.AtSuperconformalPoint ∧
      framework.HasFourDimensionalN4UNSYMContent

theorem worldvolume_limit_has_four_dimensional_n4_un_content
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (worldvolume : framework.WorldvolumeLimitIsSYM) :
    framework.survivesLimit .d3WorldvolumeSYM .d3Decoupling ∧
      framework.scaling.AtSuperconformalPoint ∧
        framework.worldvolumeTheory.spacetimeDimension = 4 ∧
          framework.worldvolumeTheory.supersymmetryOrder = 4 ∧
            framework.worldvolumeTheory.gaugeGroupFamily = .unitary ∧
              framework.worldvolumeTheory.gaugeRank = framework.rank ∧
                framework.worldvolumeTheory.realScalarFieldCount = 6 ∧
                  framework.worldvolumeTheory.scalarRepresentation =
                    .adjoint ∧
                    framework.worldvolumeTheory.regime =
                      .superconformalPoint :=
  ⟨worldvolume.1, worldvolume.2.1, worldvolume.2.2⟩

/-- The worldvolume degrees of freedom decouple from asymptotic bulk modes. -/
def WorldvolumeDecouplesFromBulk
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.decouplesFrom
    .d3WorldvolumeSYM .asymptoticClosedStringBulk .d3Decoupling

/--
A low-energy decomposition records two sectors of the same parent description
that become dynamically independent in the selected limit.
-/
def LowEnergyDecomposition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (parent retained spectator : Description)
    (limit : PhysicalLimit) : Prop :=
  framework.lowEnergySectorOf retained parent limit ∧
    framework.lowEnergySectorOf spectator parent limit ∧
      framework.decouplesFrom retained spectator limit ∧
        framework.decouplesFrom spectator retained limit

/--
The open-string description of the D3 limit: the worldvolume theory and
asymptotic closed strings are the two decoupled low-energy sectors.
-/
def WorldvolumeBulkLowEnergyDecomposition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.LowEnergyDecomposition
    .typeIIBWithD3Branes .d3WorldvolumeSYM
      .asymptoticClosedStringBulk .d3Decoupling

/-- The near-horizon type-IIB description survives the same limit. -/
def NearHorizonLimitIsAdS5xS5
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.survivesLimit
      .nearHorizonTypeIIB .d3Decoupling ∧
    framework.NearHorizonGeometryIsAdS5xS5

/--
The closed-string description of the same limit: the redshifted near-horizon
region and the asymptotic closed-string region are the two decoupled
low-energy sectors.
-/
def NearHorizonBulkLowEnergyDecomposition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.LowEnergyDecomposition
    .typeIIBWithD3Branes .nearHorizonTypeIIB
      .asymptoticClosedStringBulk .d3Decoupling

/-- The direct-frame large-radius condition `gN >> 1` in equation (2.4). -/
def LargeNStrongTHooftCondition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.dimensionlessScaleIsLarge
    framework.EffectiveTHooftCoupling

/-- The paper's S-dual large-radius condition `N/g >> 1` when `g > 1`. -/
def SDualLargeNCondition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.dimensionlessScaleIsLarge
    framework.SDualEffectiveCoupling

/--
The complete curvature-control condition stated in equation (2.4) and its
footnote: use `gN >> 1` in the direct frame when `g ≤ 1`, and `N/g >> 1` in
the S-dual frame when `g > 1`.
-/
def LargeNCurvatureControlCondition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  (framework.scaling.stringCouplingStrength ≤ 1 ∧
      framework.LargeNStrongTHooftCondition) ∨
    (1 < framework.scaling.stringCouplingStrength ∧
      framework.SDualLargeNCondition)

theorem direct_frame_large_radius_supplies_curvature_control
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (directFrame :
      framework.scaling.stringCouplingStrength ≤ 1)
    (largeRadius : framework.LargeNStrongTHooftCondition) :
    framework.LargeNCurvatureControlCondition :=
  Or.inl ⟨directFrame, largeRadius⟩

theorem s_dual_large_radius_supplies_curvature_control
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (sDualFrame :
      1 < framework.scaling.stringCouplingStrength)
    (largeRadius : framework.SDualLargeNCondition) :
    framework.LargeNCurvatureControlCondition :=
  Or.inr ⟨sDualFrame, largeRadius⟩

/--
Exact logical output imported from the low-energy open-string analysis: in the
scaling limit the worldvolume theory survives as `N = 4` `U(N)` SYM and
decouples from asymptotic closed strings.
-/
def WorldvolumeLowEnergyCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  (framework.D3Setup →
      framework.D3DecouplingLimit →
        (framework.scaling.FixedHiggsExpectationScale ∧
          framework.scaling.FixedStretchedStringMass) →
          framework.scaling.AtSuperconformalPoint →
            (∀ step,
              framework.scaling.interBraneSeparation step = 0) →
              framework.WorldvolumeLimitIsSYM) ∧
    (framework.D3Setup →
      framework.D3DecouplingLimit →
        framework.WorldvolumeBulkLowEnergyDecomposition)

/--
Exact output imported from substituting `r = alpha' U` into the D3 solution:
the near-horizon description survives with the represented `AdS_5 x S^5`
metric. The radius relation is then derived from those coefficients.
-/
def NearHorizonMetricCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.D3Setup →
    framework.D3DecouplingLimit →
      framework.D3HarmonicNearHorizonLimit →
        framework.NearHorizonLimitIsAdS5xS5

/--
The imported near-extremal metric calculation: fixed positive brane energy
density and the D3 near-horizon limit produce the displayed horizon relation.
-/
def NearExtremalHorizonRelationCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.D3Setup →
    framework.D3DecouplingLimit →
      framework.NearHorizonLimitIsAdS5xS5 →
        framework.scaling.PositiveFixedWorldvolumeEnergyDensity →
          framework.NearExtremalHorizonScaleRelation

/--
Exact physical output of separating the low-energy closed-string geometry
into the redshifted throat and the asymptotically flat spectator region.
-/
def NearHorizonBulkDecompositionCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.D3Setup →
    framework.D3DecouplingLimit →
      framework.NearHorizonLimitIsAdS5xS5 →
        framework.NearHorizonBulkLowEnergyDecomposition

theorem worldvolume_decomposition_implies_bulk_decoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (decomposition : framework.WorldvolumeBulkLowEnergyDecomposition) :
    framework.WorldvolumeDecouplesFromBulk :=
  decomposition.2.2.1

/-- Exact output of the proper-energy redshift calculation after equation (2.5). -/
def ProperEnergyScalingCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.D3Setup →
    framework.D3DecouplingLimit →
      framework.NearHorizonLimitIsAdS5xS5 →
        framework.D3RadiusRelation →
          framework.ProperEnergyRedshiftRelation

theorem decoupling_limit_keeps_radial_energy_fixed
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (limit : framework.D3DecouplingLimit) :
    ∀ step,
      framework.scaling.bulkRadialCoordinate step =
        framework.scaling.alphaPrime step *
          framework.scaling.radialEnergyScale :=
  limit.2.2.2.1

theorem decoupling_limit_keeps_higgs_and_stretched_string_scales_fixed
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (limit : framework.D3DecouplingLimit) :
    framework.scaling.FixedHiggsExpectationScale ∧
      framework.scaling.FixedStretchedStringMass :=
  ⟨limit.2.2.2.2.1, limit.2.2.2.2.2⟩

theorem superconformal_specialization_has_coincident_branes
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint) :
    ∀ step, framework.scaling.interBraneSeparation step = 0 := by
  intro step
  rw [limit.2.2.2.2.1 step, conformal.1, mul_zero]

def toBraneWorldvolumeDecouplingContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    BraneWorldvolumeDecouplingContext
      D3BraneStack Description PhysicalLimit where
  selectedSystem := framework.stack
  selectedParentDescription := .typeIIBWithD3Branes
  selectedWorldvolumeDescription := .d3WorldvolumeSYM
  selectedAsymptoticBulkDescription := .asymptoticClosedStringBulk
  selectedLimit := .d3Decoupling
  selectedBraneSystem := fun stack =>
    stack = framework.stack ∧ framework.D3Setup
  parentDescription := fun stack description =>
    stack = framework.stack ∧ description = .typeIIBWithD3Branes
  worldvolumeDescription := fun stack description =>
    stack = framework.stack ∧
      description = .d3WorldvolumeSYM ∧
        framework.scaling.AtSuperconformalPoint ∧
          ∀ step, framework.scaling.interBraneSeparation step = 0
  asymptoticBulkDescription := fun stack description =>
    stack = framework.stack ∧ description = .asymptoticClosedStringBulk
  fieldTheoryLimit := fun stack limit =>
    stack = framework.stack ∧ limit = .d3Decoupling ∧
      framework.D3DecouplingLimit
  survivesLimit := framework.survivesLimit
  lowEnergySectorOf := framework.lowEnergySectorOf
  decouplesFrom := framework.decouplesFrom

def selectedD3DecouplingModel
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    BraneWorldvolumeDecouplingModel
      D3BraneStack Description PhysicalLimit :=
  framework.toBraneWorldvolumeDecouplingContext.selectedModel

theorem d3_decoupling_model_retains_paper_semantics
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
        framework.selectedD3DecouplingModel :=
  rfl

def toBraneWorldvolumeDecouplingInterpretation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    BraneWorldvolumeDecouplingInterpretation
      D3DecouplingTheory D3DecouplingWorld
        D3BraneStack Description PhysicalLimit where
  theoryUsesDecouplingModel := fun theory model =>
    theory = .fourDimensionalN4YangMills ∧
      model.system = framework.stack ∧
        framework.D3Setup ∧
          framework.D3DecouplingLimit ∧
            framework.scaling.AtSuperconformalPoint ∧
              (∀ step,
                framework.scaling.interBraneSeparation step = 0) ∧
              model.parent = .typeIIBWithD3Branes ∧
                model.worldvolume = .d3WorldvolumeSYM ∧
                  model.asymptoticBulk =
                    .asymptoticClosedStringBulk ∧
                    model.limit = .d3Decoupling
  decouplingModelRepresentsWorld := fun model world =>
    world = .selectedD3LowEnergySystem ∧
      model.system = framework.stack ∧
        framework.D3Setup ∧
          framework.D3DecouplingLimit ∧
            framework.scaling.AtSuperconformalPoint ∧
              (∀ step,
                framework.scaling.interBraneSeparation step = 0) ∧
              model.parent = .typeIIBWithD3Branes ∧
                model.worldvolume = .d3WorldvolumeSYM ∧
                  model.asymptoticBulk =
                    .asymptoticClosedStringBulk ∧
                    model.limit = .d3Decoupling
  theoryClaim := fun _ model claim =>
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingClaimHoldsAt model claim

/--
Raw paper-local inputs constituting Maldacena's D3 worldvolume-decoupling
derivation. The token retains the fixed-`U` scaling limit, the later
superconformal specialization, and the open-string low-energy calculation;
it stores no shared established or nonvacuous endpoint.
-/
def D3WorldvolumeDecouplingDerivationObtains
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    D3WorldvolumeDecouplingDerivation -> Prop
  | .fixedUOpenStringLowEnergyAndSuperconformalSpecialization =>
      framework.D3Setup ∧
        framework.D3DecouplingLimit ∧
          framework.scaling.AtSuperconformalPoint ∧
            framework.WorldvolumeLowEnergyCalculation

theorem d3_inputs_realize_shared_brane_limit_setup
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneLimitSetupAt
        framework.selectedD3DecouplingModel := by
  have coincident :=
    framework.superconformal_specialization_has_coincident_branes
      limit conformal
  exact
    ⟨⟨rfl, setup⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, conformal, coincident⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, limit⟩,
      by simp [selectedD3DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt],
      by simp [selectedD3DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt],
      by simp [selectedD3DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt]⟩

theorem d3_worldvolume_calculation_realizes_shared_decoupling_calculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.WorldvolumeDecouplingCalculationAt
        framework.selectedD3DecouplingModel := by
  intro sharedSetup
  have setup : framework.D3Setup := sharedSetup.1.2
  have limit : framework.D3DecouplingLimit :=
    sharedSetup.2.2.2.2.1.2.2
  have conformal : framework.scaling.AtSuperconformalPoint :=
    sharedSetup.2.2.1.2.2.1
  have coincident :
      ∀ step, framework.scaling.interBraneSeparation step = 0 :=
    sharedSetup.2.2.1.2.2.2
  have fixedScales :=
    framework.decoupling_limit_keeps_higgs_and_stretched_string_scales_fixed
      limit
  have worldvolume :=
    calculation.1 setup limit fixedScales conformal coincident
  have decomposition := calculation.2 setup limit
  exact ⟨worldvolume.1, decomposition⟩

theorem d3_inputs_make_shared_decoupling_route_applicable
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingRouteApplicableAt
        framework.selectedD3DecouplingModel := by
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.setup_and_calculation_make_decoupling_route_applicable
  · exact framework.d3_decoupling_model_retains_paper_semantics
  · exact
      framework.d3_inputs_realize_shared_brane_limit_setup
        setup limit conformal
  · exact
      framework.d3_worldvolume_calculation_realizes_shared_decoupling_calculation
        calculation

/--
The raw D3 setup, fixed-`U` limit, conformal specialization, and
worldvolume calculation structurally explain the selected surviving,
mutually-decoupled worldvolume sector without consuming a shared endpoint or
derivational-reduction wrapper.
-/
theorem
    d3_inputs_realize_structural_brane_worldvolume_decoupling_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.DirectStructuralBraneWorldvolumeDecouplingExplanationAt
        framework.selectedD3DecouplingModel :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_realizes_structural_brane_worldvolume_decoupling_explanation
      (framework.d3_inputs_make_shared_decoupling_route_applicable
        setup limit conformal calculation)

/--
Maldacena's typed D3 source reconstructs the raw shared route rather than
storing an established decoupling output or ordinary explanation.
-/
theorem d3_source_derivation_makes_shared_decoupling_route_applicable
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source :
      framework.D3WorldvolumeDecouplingDerivationObtains
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingRouteApplicableAt
        framework.selectedD3DecouplingModel := by
  rcases source with ⟨setup, limit, conformal, calculation⟩
  exact
    framework.d3_inputs_make_shared_decoupling_route_applicable
      setup limit conformal calculation

/--
The typed D3 source realizes the stronger source-sensitive structural
explanation without identifying this fixed-`U` construction with the D2
field-theory scaling route.
-/
theorem
    d3_source_inputs_realize_source_structural_brane_worldvolume_decoupling_explanation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (source :
      framework.D3WorldvolumeDecouplingDerivationObtains
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
        framework.selectedD3DecouplingModel
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization
        framework.D3WorldvolumeDecouplingDerivationObtains := by
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_brane_worldvolume_decoupling_explanation
        framework.selectedD3DecouplingModel
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization
        framework.D3WorldvolumeDecouplingDerivationObtains
  · exact source
  · exact
      framework
        |>.d3_source_derivation_makes_shared_decoupling_route_applicable
          source

theorem d3_open_string_limit_realizes_shared_worldvolume_decoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.EstablishedBraneWorldvolumeDecouplingAt
        framework.selectedD3DecouplingModel :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_establishes_brane_worldvolume_decoupling
      (framework.d3_inputs_make_shared_decoupling_route_applicable
        setup limit conformal calculation)

theorem
    d3_open_string_limit_exhibits_nonvacuous_shared_worldvolume_decoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.selectedD3DecouplingModel
      |>.NonvacuousBraneWorldvolumeDecouplingAt :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.established_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling
      (framework.d3_open_string_limit_realizes_shared_worldvolume_decoupling
        setup limit conformal calculation)

/-- The D3 field-theory limit realizes derivational, not equivalence, semantics. -/
theorem d3_open_string_limit_realizes_derivational_reduction
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.selectedD3DecouplingModel
      |>.DirectBraneWorldvolumeDerivationalReductionAt :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_realizes_brane_worldvolume_derivational_reduction
      (framework.d3_inputs_make_shared_decoupling_route_applicable
        setup limit conformal calculation)

/--
Maldacena's raw D3 inputs realize a source-sensitive derivational reduction
without identifying the fixed-`U` open-string route with the D2 scaling route
of Itzhaki et al. or with the paper's stronger AdS/CFT conjecture.

Primary-source anchor: original arXiv v1 section 2, especially eq. (2.1) and
the statements immediately before and after it.
-/
theorem
    d3_source_inputs_realize_source_brane_worldvolume_derivational_reduction
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.selectedD3DecouplingModel
      |>.DirectSourceBraneWorldvolumeDerivationalReductionAt
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization
          framework.D3WorldvolumeDecouplingDerivationObtains := by
  have route :=
    framework.d3_inputs_make_shared_decoupling_route_applicable
      setup limit conformal calculation
  exact
    framework.toBraneWorldvolumeDecouplingContext
      |>.source_derivation_and_applicable_route_realize_brane_worldvolume_derivational_reduction
        .fixedUOpenStringLowEnergyAndSuperconformalSpecialization
          framework.D3WorldvolumeDecouplingDerivationObtains
            ⟨setup, limit, conformal, calculation⟩ route

/--
The selected D3 stack, field-theory limit, and conformal specialization
identify the worldvolume model and represented low-energy system without
assuming the calculation that later proves survival and mutual decoupling.

Primary-source anchor: original arXiv v1, section 2 through eqs. (2.1)-(2.3).
-/
theorem d3_model_inputs_establish_theory_model_grounding
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint) :
    framework.toBraneWorldvolumeDecouplingContext.TheoryModelGroundingAt
      framework.toBraneWorldvolumeDecouplingInterpretation
      .fourDimensionalN4YangMills .selectedD3LowEnergySystem
      framework.selectedD3DecouplingModel := by
  have coincident :=
    framework.superconformal_specialization_has_coincident_branes
      limit conformal
  have theoryUses :
      framework.toBraneWorldvolumeDecouplingInterpretation
        |>.theoryUsesDecouplingModel
          .fourDimensionalN4YangMills
          framework.selectedD3DecouplingModel :=
    ⟨rfl, rfl, setup, limit, conformal, coincident,
      rfl, rfl, rfl, rfl⟩
  have representsWorld :
      framework.toBraneWorldvolumeDecouplingInterpretation
        |>.decouplingModelRepresentsWorld
          framework.selectedD3DecouplingModel
          .selectedD3LowEnergySystem :=
    ⟨rfl, rfl, setup, limit, conformal, coincident,
      rfl, rfl, rfl, rfl⟩
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.theory_model_inputs_establish_grounding
        framework.toBraneWorldvolumeDecouplingInterpretation
  · exact framework.d3_decoupling_model_retains_paper_semantics
  · exact
      framework.d3_inputs_realize_shared_brane_limit_setup
        setup limit conformal
  · exact theoryUses
  · exact representsWorld
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem d3_open_string_limit_establishes_grounded_shared_decoupling
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (conformal : framework.scaling.AtSuperconformalPoint)
    (calculation : framework.WorldvolumeLowEnergyCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.TheoryModelGroundedBraneWorldvolumeDecouplingAt
        framework.toBraneWorldvolumeDecouplingInterpretation
        .fourDimensionalN4YangMills .selectedD3LowEnergySystem
        framework.selectedD3DecouplingModel := by
  exact
    ⟨framework.d3_open_string_limit_realizes_shared_worldvolume_decoupling
        setup limit conformal calculation,
      framework.d3_model_inputs_establish_theory_model_grounding
        setup limit conformal⟩

theorem grounded_d3_decoupling_transfers_every_shared_claim
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (grounded :
      framework.toBraneWorldvolumeDecouplingContext
        |>.TheoryModelGroundedBraneWorldvolumeDecouplingAt
          framework.toBraneWorldvolumeDecouplingInterpretation
          .fourDimensionalN4YangMills .selectedD3LowEnergySystem
          framework.selectedD3DecouplingModel) :
    ∀ claim,
      (framework.toBraneWorldvolumeDecouplingContext
        |>.toTheoryModelContext
          framework.toBraneWorldvolumeDecouplingInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.BraneWorldvolumeDecouplingContext.decouplingTheoryAt
            D3DecouplingTheory.fourDimensionalN4YangMills
            framework.selectedD3DecouplingModel)
          claim ()) ∧
        (framework.toBraneWorldvolumeDecouplingContext
          |>.toTheoryModelContext
            framework.toBraneWorldvolumeDecouplingInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.BraneWorldvolumeDecouplingContext.decouplingWorldAt
              D3DecouplingWorld.selectedD3LowEnergySystem
              framework.selectedD3DecouplingModel)
            claim ()) :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.grounded_decoupling_transfers_all_shared_claims grounded

theorem near_horizon_radius_from_metric_calculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (formula : framework.EquationTwoTwoFullD3MetricFormula)
    (calculation : framework.NearHorizonMetricCalculation) :
    framework.D3RadiusRelation :=
  framework.near_horizon_metric_coefficients_imply_radius_relation
    setup
      (calculation setup limit
        (framework.d3_harmonic_function_loses_constant_term
          limit formula)).2.2

/--
If two decompositions of one parent low-energy system isolate a retained
sector from the same spectator sector, those retained descriptions represent
the same quantum system. This is the identification step actually used in the
D3 argument.
-/
def ParallelLowEnergyDecompositionPrinciple
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ parent left right spectator limit,
    framework.survivesLimit left limit →
      framework.survivesLimit right limit →
        framework.LowEnergyDecomposition
            parent left spectator limit →
          framework.LowEnergyDecomposition
              parent right spectator limit →
            framework.sameQuantumTheory left right

/-- The weakly curved supergravity description is valid in the large-`N` regime. -/
def SupergravityReliableAtLargeN
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.reliableApproximation
    .nearHorizonSupergravity .nearHorizonTypeIIB
      .largeNCurvatureControlled

/--
Imported direct-frame curvature calculation: the D3 radius relation and
`gN >> 1` make the supergravity description reliable when `g ≤ 1`.
-/
def DirectFrameSupergravityReliabilityCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.scaling.stringCouplingStrength ≤ 1 →
    framework.D3RadiusRelation →
      framework.LargeNStrongTHooftCondition →
        framework.SupergravityReliableAtLargeN

/--
Imported S-dual curvature calculation from the footnote after equation (2.4):
`N/g >> 1` makes the S-dual supergravity description reliable when `g > 1`.
-/
def SDualSupergravityReliabilityCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  1 < framework.scaling.stringCouplingStrength →
    framework.SDualLargeNCondition →
      framework.SupergravityReliableAtLargeN

theorem curvature_control_yields_supergravity_reliability
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (radius : framework.D3RadiusRelation)
    (control : framework.LargeNCurvatureControlCondition)
    (directCalculation :
      framework.DirectFrameSupergravityReliabilityCalculation)
    (sDualCalculation :
      framework.SDualSupergravityReliabilityCalculation) :
    framework.SupergravityReliableAtLargeN := by
  rcases control with directControl | sDualControl
  · exact directCalculation directControl.1 radius directControl.2
  · exact sDualCalculation sDualControl.1 sDualControl.2

/-- Finite gauge-theory energies retain finite proper bulk excitations. -/
def FiniteProperExcitationsRemainInNearHorizonLimit
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.finiteProperExcitationsRemain
    .nearHorizonTypeIIB .d3Decoupling

/--
Physical bridge used by the paper: constant proper energy in string units means
that nonzero throat excitations survive rather than collapsing to zero modes.
-/
def ProperEnergyScalingRetainsExcitations
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.StringUnitProperEnergyIsConstant →
    framework.FiniteProperExcitationsRemainInNearHorizonLimit

theorem finite_proper_excitations_from_redshift
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (nearHorizon : framework.NearHorizonLimitIsAdS5xS5)
    (radius : framework.D3RadiusRelation)
    (calculation : framework.ProperEnergyScalingCalculation)
    (retention : framework.ProperEnergyScalingRetainsExcitations) :
    framework.FiniteProperExcitationsRemainInNearHorizonLimit :=
  retention
    (framework.proper_energy_redshift_is_alpha_prime_independent
      (calculation setup limit nearHorizon radius))

/-- The near-extremal D3 black hole radiates into the surviving AdS region. -/
def NearExtremalBlackHoleRadiatesIntoAdS
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.hawkingRadiatesInto
    .nearExtremalD3BlackHole .nearHorizonTypeIIB

/-- The selected near-extremal D3 black hole has finite Hawking temperature. -/
def NearExtremalHawkingTemperatureIsFinite
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.finiteHawkingTemperature .nearExtremalD3BlackHole

/--
The paper's physical bridge from finite horizon scale in the surviving throat
to finite Hawking temperature.
-/
def FiniteNearExtremalHorizonScaleGivesFiniteHawkingTemperature
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.FiniteNearExtremalHorizonScale →
    framework.NearHorizonLimitIsAdS5xS5 →
      framework.NearExtremalHawkingTemperatureIsFinite

/-- The decoupled `N = 4` worldvolume theory is unitary. -/
def WorldvolumeTheoryIsUnitary
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.unitaryDescription .d3WorldvolumeSYM

/-- The surviving `N = 4` worldvolume theory is used as a unitary host. -/
def WorldvolumeLimitIsUnitary
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.WorldvolumeLimitIsSYM →
    framework.WorldvolumeTheoryIsUnitary

/--
Finite throat excitations in the represented near-horizon geometry, together
with finite near-extremal Hawking temperature, produce the Hawking channel
used in the sector argument.
-/
def FiniteExcitationsAndNearHorizonGiveHawkingFlux
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.FiniteProperExcitationsRemainInNearHorizonLimit →
    framework.NearHorizonLimitIsAdS5xS5 →
      framework.NearExtremalHawkingTemperatureIsFinite →
        framework.NearExtremalBlackHoleRadiatesIntoAdS

/--
A reliable approximation to a description of the same quantum theory appears
as a sector of the host theory's Hilbert space.
-/
def ReliableApproximationGivesHilbertSector
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ host exact approximate regime,
    framework.sameQuantumTheory host exact →
      framework.reliableApproximation approximate exact regime →
        framework.hilbertSectorIncludedIn approximate host regime

/--
A unitary host containing the same finite excitations as a radiating exact
description must contain the states of a reliable approximation to that
description. This is the physical inference rule used in the Hawking argument,
stated independently of the D3-specific descriptions.
-/
def RadiativeDecouplingGivesHilbertSector
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ host exact emitter approximate limit regime,
    framework.sameQuantumTheory host exact →
      framework.unitaryDescription host →
        framework.finiteProperExcitationsRemain exact limit →
          framework.hawkingRadiatesInto emitter exact →
            framework.reliableApproximation approximate exact regime →
              framework.hilbertSectorIncludedIn
                approximate host regime

/-- Maldacena's stronger, explicitly conjectural, full quantum equivalence. -/
def FullQuantumDualityConjecture
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∃ boundary,
    framework.admissibleBoundaryCondition boundary ∧
      framework.exactDualWithBoundary
        .nearHorizonTypeIIB boundary .d3WorldvolumeSYM

/-- A surviving AdS description requires admissible boundary data. -/
def NearHorizonRequiresAdSBoundaryCondition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.NearHorizonLimitIsAdS5xS5 →
    ∃ boundary, framework.admissibleBoundaryCondition boundary

/-- The explicit D3 superconformal-group content stated in section 2. -/
def d3SuperconformalSymmetryData : D3SuperconformalSymmetryData :=
  { conformalGroup := .conformalSO24
    rSymmetryGroup := .rSymmetrySO6
    poincareSupersymmetryOrder := 4
    superconformalEnhancementFactor := 2 }

def HasD3SuperconformalSymmetryContent
    (data : D3SuperconformalSymmetryData) : Prop :=
  data = d3SuperconformalSymmetryData

/--
Both descriptions have conformal group `SO(2,4)`, R-symmetry `SO(6)`,
`N = 4` Poincare supersymmetry, and the doubled superconformal generators.
-/
def SuperconformalSymmetryMatch
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  HasD3SuperconformalSymmetryContent
      (framework.symmetryDataOf .nearHorizonTypeIIB) ∧
    HasD3SuperconformalSymmetryContent
      (framework.symmetryDataOf .d3WorldvolumeSYM)

theorem matched_descriptions_have_same_superconformal_symmetry_data
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (symmetryMatch : framework.SuperconformalSymmetryMatch) :
    framework.symmetryDataOf .nearHorizonTypeIIB =
      framework.symmetryDataOf .d3WorldvolumeSYM := by
  exact symmetryMatch.1.trans symmetryMatch.2.symm

/--
The v1 complex-coupling dictionary, represented by equality of its real and
imaginary components:

`1/gYM² + i theta/(8 pi²) = (1/(2 pi)) (1/g + i chi/(2 pi))`.
-/
def CouplingDictionary
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.scaling.inverseYangMillsCouplingSquared =
      (1 / (2 * Real.pi)) *
        (1 / framework.scaling.stringCouplingStrength) ∧
    framework.scaling.yangMillsThetaAngle / (8 * Real.pi ^ 2) =
      (1 / (2 * Real.pi)) *
        (framework.scaling.rrScalar / (2 * Real.pi))

/--
The displayed v1 complex-coupling equation fixes both Yang-Mills parameters in
terms of the IIB dilaton and RR scalar conventions used in the paper.
-/
theorem coupling_dictionary_fixes_yang_mills_parameters
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (dictionary : framework.CouplingDictionary) :
    framework.scaling.inverseYangMillsCouplingSquared =
        1 / (2 * Real.pi *
          framework.scaling.stringCouplingStrength) ∧
      framework.scaling.yangMillsThetaAngle =
        2 * framework.scaling.rrScalar := by
  have stringCouplingNonzero :
      framework.scaling.stringCouplingStrength ≠ 0 :=
    ne_of_gt setup.2.2.2.2
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  constructor
  · rw [dictionary.1]
    field_simp [piNonzero, stringCouplingNonzero]
  · have imaginaryPart := dictionary.2
    field_simp [piNonzero] at imaginaryPart
    linarith

/-- Exact output of comparing the two surviving descriptions' symmetries. -/
def D3DescriptionSymmetryMatchingCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.NearHorizonLimitIsAdS5xS5 →
    framework.WorldvolumeLimitIsSYM →
      framework.SuperconformalSymmetryMatch

/-- Exact output of comparing their complex coupling parameters. -/
def D3DescriptionCouplingMatchingCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.NearHorizonLimitIsAdS5xS5 →
    framework.WorldvolumeLimitIsSYM →
      framework.CouplingDictionary

/--
The paper's two central pieces of evidence are recorded independently of the
duality conjecture.
-/
def CoreDualityEvidence
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.SuperconformalSymmetryMatch ∧ framework.CouplingDictionary

/-- Exact duality transfers each observable through an explicit dictionary. -/
def ExactDualityTransfersObservables
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ boundary,
    framework.exactDualWithBoundary
        .nearHorizonTypeIIB boundary .d3WorldvolumeSYM →
      ∀ observable,
        framework.fieldTheoryValue observable =
          framework.exactBulkValue boundary observable

/--
The selected local observable lies in the energy range where section 1 says
large-`N` supergravity can calculate local properties while remaining below
the Planck scale.
-/
def LocalSupergravityProcessEnergyWindow
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (observable : Observable) : Prop :=
  LocalSupergravityEnergyWindow framework.energyRatioIsLarge
    framework.adsCurvatureEnergyScale
      (framework.localProcessProperEnergy observable)
        framework.planckEnergyScale

/--
The paper's proper-energy scope really is an ordered three-scale hierarchy;
it is not merely another name for large-`N` curvature control.
-/
theorem local_supergravity_energy_window_retains_scale_hierarchy
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (observable : Observable)
    (window : framework.LocalSupergravityProcessEnergyWindow observable) :
    framework.adsCurvatureEnergyScale <
        framework.localProcessProperEnergy observable ∧
      framework.localProcessProperEnergy observable <
          framework.planckEnergyScale ∧
        framework.adsCurvatureEnergyScale < framework.planckEnergyScale := by
  refine ⟨window.2.1, window.2.2.2, ?_⟩
  exact lt_trans window.2.1 window.2.2.2

/--
Prediction semantics for the two sides of the proposed duality at one boundary
condition.  A prediction is the value assigned to an observable.
-/
def dualityPredictionContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary) :
    PhysicsLogic.Philosophy.Representation.PredictionContext
      DualitySide Unit Observable Value where
  observableIn := fun _ _ => True
  predicts
    | .fieldTheory, observable, value =>
        framework.fieldTheoryValue observable = value
    | .bulk, observable, value =>
        framework.exactBulkValue boundary observable = value

/--
Paper-local realization of the mature approximation semantics. The exact
near-horizon description predicts `exactBulkValue`; the supergravity
description predicts `supergravityValue`. The represented observable sector
is restricted to local processes in the paper's proper-energy window.
Validity of the former requires the paper's still-unspecified admissible
boundary condition, while validity of the latter is exactly the declared
supergravity-reliability relation.
-/
def supergravityApproximationContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ApproximationContext
      Description Regime Observable Value Unit where
  predictions :=
    { observableIn := fun observable regime =>
        match regime with
        | .largeNCurvatureControlled =>
            framework.LocalSupergravityProcessEnergyWindow observable
        | _ => False
      predicts
        | .nearHorizonSupergravity, observable, value =>
            framework.supergravityValue observable = value
        | .nearHorizonTypeIIB, observable, value =>
            framework.exactBulkValue boundary observable = value
        | _, _, _ => False }
  validity :=
    { validAt := fun description regime =>
        match description with
        | .nearHorizonSupergravity =>
            framework.reliableApproximation
              .nearHorizonSupergravity .nearHorizonTypeIIB regime
        | .nearHorizonTypeIIB =>
            framework.admissibleBoundaryCondition boundary
        | _ => False }
  agreesWithin := fun _ approximate exact => approximate = exact

/--
The paper-local exact observable dictionary and one selected observable
realize nonvacuous empirical equivalence for the full represented sector.
-/
theorem exact_duality_dictionary_realizes_empirical_equivalence
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary)
    (exactDuality :
      framework.exactDualWithBoundary
        .nearHorizonTypeIIB boundary .d3WorldvolumeSYM)
    (dictionary : framework.ExactDualityTransfersObservables)
    (selectedObservable : Observable) :
    (framework.dualityPredictionContext boundary).EmpiricallyEquivalent
      .fieldTheory .bulk () (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · exact
      ⟨selectedObservable, framework.fieldTheoryValue selectedObservable,
        trivial, trivial, rfl,
        (dictionary boundary exactDuality selectedObservable).symm⟩
  intro observable _ _ value
  have valuesAgree := dictionary boundary exactDuality observable
  exact
    ⟨fun fieldPrediction => valuesAgree.symm.trans fieldPrediction,
      fun bulkPrediction => valuesAgree.trans bulkPrediction⟩

/--
In the large-`N`, strong-'t Hooft-coupling regime, perturbative gauge theory is
not reliable while supergravity is.
-/
def StrongWeakComplementarity
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ¬framework.perturbativeDescriptionReliable
      .d3WorldvolumeSYM .largeNCurvatureControlled ∧
    framework.SupergravityReliableAtLargeN

/--
The paper's regime comparison: once the worldvolume theory is in the
large-`gN` regime where the bulk is weakly curved, gauge perturbation theory
is not the reliable description.
-/
def StrongCouplingInvalidatesGaugePerturbationTheory
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  framework.WorldvolumeLimitIsSYM →
    framework.LargeNCurvatureControlCondition →
      framework.SupergravityReliableAtLargeN →
        ¬framework.perturbativeDescriptionReliable
          .d3WorldvolumeSYM .largeNCurvatureControlled

/--
A declared local supergravity calculation computes the exact bulk observable
only when its proper energy lies in the section-1 window, the boundary
condition is admissible, and the approximation is reliable.  The calculation
predicate itself is boundary-independent, retaining the paper's point that
such local processes can be isolated from the unresolved boundary problem.
-/
def ReliableSupergravityCalculationsAreCorrect
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ boundary observable,
    framework.admissibleBoundaryCondition boundary →
      framework.SupergravityReliableAtLargeN →
        framework.LocalSupergravityProcessEnergyWindow observable →
          framework.localSupergravityComputes observable →
            framework.exactBulkValue boundary observable =
              framework.supergravityValue observable

/--
Classical bulk recovery is confined to an admissible boundary, one actual
local process, the paper's proper-energy window, and controlled large rank.
It does not assert full quantum duality or global classical equivalence.
-/
def toLocalSupergravityClassicalRecoveryContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) :
    ClassicalRecoveryContext
      Description Description (Boundary × Observable)
        (Boundary × Observable) where
  classicalDescriptionOf := fun _ => .nearHorizonSupergravity
  quantumDescriptionValidAt := fun description selected =>
    description = .nearHorizonTypeIIB ∧
      framework.admissibleBoundaryCondition selected.1 ∧
        framework.LocalSupergravityProcessEnergyWindow selected.2
  controlConditionAt := fun description quantumRegime classicalRegime =>
    description = .nearHorizonTypeIIB ∧
      quantumRegime = classicalRegime ∧
        framework.SupergravityReliableAtLargeN ∧
          framework.localSupergravityComputes quantumRegime.2
  recoveryCalculationAt :=
    fun quantum classical quantumRegime classicalRegime =>
      quantum = .nearHorizonTypeIIB ∧
        classical = .nearHorizonSupergravity ∧
          quantumRegime = classicalRegime ∧
            framework.exactBulkValue quantumRegime.1 quantumRegime.2 =
              framework.supergravityValue quantumRegime.2
  classicalBehaviorAt := fun description selected =>
    description = .nearHorizonSupergravity ∧
      framework.admissibleBoundaryCondition selected.1 ∧
        framework.LocalSupergravityProcessEnergyWindow selected.2 ∧
          framework.localSupergravityComputes selected.2 ∧
            framework.exactBulkValue selected.1 selected.2 =
              framework.supergravityValue selected.2

/--
The source's quantum bulk description recovers one controlled classical
supergravity prediction; the exact full-duality conjecture is not a premise.
-/
theorem local_supergravity_window_realizes_controlled_classical_bulk_recovery
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary) (observable : Observable)
    (admissible : framework.admissibleBoundaryCondition boundary)
    (window : framework.LocalSupergravityProcessEnergyWindow observable)
    (reliable : framework.SupergravityReliableAtLargeN)
    (computes : framework.localSupergravityComputes observable)
    (correct : framework.ReliableSupergravityCalculationsAreCorrect) :
    framework.toLocalSupergravityClassicalRecoveryContext
      |>.EstablishedAt
        .nearHorizonTypeIIB (boundary, observable)
          (boundary, observable) := by
  apply
    applicable_route_establishes_controlled_classical_recovery
      framework.toLocalSupergravityClassicalRecoveryContext
        .nearHorizonTypeIIB (boundary, observable)
          (boundary, observable)
  have agreement := correct boundary observable admissible reliable window computes
  refine
    ⟨⟨⟨rfl, admissible, window⟩,
        ⟨rfl, rfl, reliable, computes⟩⟩,
      ⟨rfl, rfl, rfl, agreement⟩, ?_⟩
  intro setup calculation
  exact
    ⟨rfl, setup.1.2.1, setup.1.2.2,
      setup.2.2.2.2, calculation.2.2.2⟩

/--
Admissible boundary data, large-`N` reliability, the local proper-energy
window, and correctness of every declared local bulk calculation jointly
realize a controlled approximation in the selected observable sector.
Reliability alone is not used as predictive agreement.
-/
theorem reliable_supergravity_realizes_controlled_approximation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary)
    (sector :
      PhysicsLogic.Philosophy.Representation.ObservableSector Observable)
    (selectedObservable : Observable)
    (selected : sector selectedObservable)
    (admissible : framework.admissibleBoundaryCondition boundary)
    (reliable : framework.SupergravityReliableAtLargeN)
    (selectedWindow :
      framework.LocalSupergravityProcessEnergyWindow selectedObservable)
    (computes :
      ∀ observable,
        sector observable →
          framework.localSupergravityComputes observable)
    (calculationCorrect :
      framework.ReliableSupergravityCalculationsAreCorrect) :
    (framework.supergravityApproximationContext boundary).ControlledApproximation
        .nearHorizonSupergravity .nearHorizonTypeIIB
          .largeNCurvatureControlled sector () := by
  refine ⟨reliable, admissible, ?_, ?_⟩
  · exact
      ⟨selectedObservable, framework.exactBulkValue boundary selectedObservable,
        selected,
        (by
          simpa [supergravityApproximationContext] using selectedWindow),
        rfl⟩
  intro observable inSector observableIn targetValue targetPrediction
  refine ⟨framework.supergravityValue observable, rfl, ?_⟩
  have localWindow :
      framework.LocalSupergravityProcessEnergyWindow observable := by
    simpa [supergravityApproximationContext] using observableIn
  have exactEqualsApproximate :=
    calculationCorrect boundary observable admissible reliable
      localWindow (computes observable inSector)
  exact exactEqualsApproximate.symm.trans targetPrediction

/--
The same local D3 prediction match has a separate classical-supergravity
interpretation. The singleton sector keeps the actual observable visible;
controlled approximation alone is not promoted to classical recovery.
-/
def localSupergravityPredictionRecoveryContext
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary) (observable : Observable) :
    PredictionGroundedClassicalRecoveryContext
      Description Regime Observable Value Unit where
  approximation := framework.supergravityApproximationContext boundary
  quantumDescription := .nearHorizonTypeIIB
  classicalDescription := .nearHorizonSupergravity
  selectedSector := fun candidate => candidate = observable
  selectedAccuracy := ()
  classicalBehaviorAt := fun description regime =>
    description = .nearHorizonSupergravity ∧
      regime = .largeNCurvatureControlled ∧
        framework.LocalSupergravityProcessEnergyWindow observable ∧
          framework.localSupergravityComputes observable ∧
            framework.exactBulkValue boundary observable =
              framework.supergravityValue observable

theorem local_supergravity_prediction_match_realizes_classical_recovery
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (boundary : Boundary) (observable : Observable)
    (admissible : framework.admissibleBoundaryCondition boundary)
    (window : framework.LocalSupergravityProcessEnergyWindow observable)
    (reliable : framework.SupergravityReliableAtLargeN)
    (computes : framework.localSupergravityComputes observable)
    (correct : framework.ReliableSupergravityCalculationsAreCorrect) :
    (framework.localSupergravityPredictionRecoveryContext boundary observable)
      |>.toClassicalRecoveryContext.EstablishedAt
        .nearHorizonTypeIIB .largeNCurvatureControlled
          .largeNCurvatureControlled := by
  apply
    controlled_approximation_and_classical_interpretation_establish_recovery
  · refine
      ⟨by simp [localSupergravityPredictionRecoveryContext], ?_⟩
    apply framework.reliable_supergravity_realizes_controlled_approximation
      boundary (fun candidate => candidate = observable) observable rfl
        admissible reliable window
    · intro candidate selected
      subst candidate
      exact computes
    · exact correct
  · intro _controlled
    exact
      ⟨rfl, rfl, window, computes,
        correct boundary observable admissible reliable window computes⟩

/-- A concrete supergravity calculation has produced the stated value. -/
def SupergravityCalculation
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (observable : Observable) (value : Value) : Prop :=
  framework.supergravityValue observable = value

/-- Bulk quantum effects are interpreted as finite-rank corrections. -/
def QuantumEffectsAreOneOverN
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (effect : Effect) : Prop :=
  framework.bulkEffectScaling effect = .oneOverN

/-- Exact duality supplies the paper's finite-rank interpretation of bulk loops. -/
def DualityInterpretsBulkQuantumEffects
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ boundary effect,
    framework.admissibleBoundaryCondition boundary →
      framework.exactDualWithBoundary
          .nearHorizonTypeIIB boundary .d3WorldvolumeSYM →
        framework.QuantumEffectsAreOneOverN effect

/-- Exact duality supplies the paper's proposed nonperturbative definition. -/
def DualityProvidesNonperturbativeDefinition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect) : Prop :=
  ∀ boundary,
    framework.admissibleBoundaryCondition boundary →
      framework.exactDualWithBoundary
          .nearHorizonTypeIIB boundary .d3WorldvolumeSYM →
        framework.providesNonperturbativeDefinition
          .d3WorldvolumeSYM .nearHorizonTypeIIB

theorem worldvolume_and_near_horizon_describe_same_quantum_theory
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (worldvolumeLimit : framework.WorldvolumeLimitIsSYM)
    (worldvolumeDecomposition :
      framework.WorldvolumeBulkLowEnergyDecomposition)
    (nearHorizonLimit : framework.NearHorizonLimitIsAdS5xS5)
    (nearHorizonDecomposition :
      framework.NearHorizonBulkLowEnergyDecomposition)
    (identification :
      framework.ParallelLowEnergyDecompositionPrinciple) :
    framework.sameQuantumTheory
      .d3WorldvolumeSYM .nearHorizonTypeIIB :=
  identification
    .typeIIBWithD3Branes .d3WorldvolumeSYM .nearHorizonTypeIIB
      .asymptoticClosedStringBulk .d3Decoupling
        worldvolumeLimit.1 nearHorizonLimit.1
          worldvolumeDecomposition nearHorizonDecomposition

/--
The checked conclusion supported by the decoupling and large-`N`
supergravity argument, without assuming full quantum duality.
-/
theorem large_n_supergravity_sector_is_included
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (worldvolumeLimit : framework.WorldvolumeLimitIsSYM)
    (worldvolumeDecomposition :
      framework.WorldvolumeBulkLowEnergyDecomposition)
    (nearHorizonLimit : framework.NearHorizonLimitIsAdS5xS5)
    (nearHorizonDecomposition :
      framework.NearHorizonBulkLowEnergyDecomposition)
    (identification :
      framework.ParallelLowEnergyDecompositionPrinciple)
    (supergravityReliable : framework.SupergravityReliableAtLargeN)
    (sectorPrinciple :
      framework.ReliableApproximationGivesHilbertSector) :
    framework.hilbertSectorIncludedIn
      .nearHorizonSupergravity .d3WorldvolumeSYM
        .largeNCurvatureControlled :=
  sectorPrinciple
    .d3WorldvolumeSYM .nearHorizonTypeIIB .nearHorizonSupergravity
      .largeNCurvatureControlled
      (worldvolume_and_near_horizon_describe_same_quantum_theory
        framework worldvolumeLimit worldvolumeDecomposition
          nearHorizonLimit nearHorizonDecomposition identification)
      supergravityReliable

/--
The section 2 sector-inclusion conclusion with the finite-excitation,
unitarity, and Hawking-radiation bridge exposed.
-/
theorem large_n_supergravity_sector_from_hawking_argument
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (setup : framework.D3Setup)
    (limit : framework.D3DecouplingLimit)
    (fullD3MetricFormula : framework.EquationTwoTwoFullD3MetricFormula)
    (conformalPoint : framework.scaling.AtSuperconformalPoint)
    (worldvolumeCalculation : framework.WorldvolumeLowEnergyCalculation)
    (nearHorizonCalculation : framework.NearHorizonMetricCalculation)
    (nearHorizonDecompositionCalculation :
      framework.NearHorizonBulkDecompositionCalculation)
    (identification :
      framework.ParallelLowEnergyDecompositionPrinciple)
    (curvatureControl : framework.LargeNCurvatureControlCondition)
    (directReliability :
      framework.DirectFrameSupergravityReliabilityCalculation)
    (sDualReliability :
      framework.SDualSupergravityReliabilityCalculation)
    (unitary : framework.WorldvolumeTheoryIsUnitary)
    (properEnergyCalculation : framework.ProperEnergyScalingCalculation)
    (retention : framework.ProperEnergyScalingRetainsExcitations)
    (hawkingFlux : framework.NearExtremalBlackHoleRadiatesIntoAdS)
    (radiativeDecoupling :
      framework.RadiativeDecouplingGivesHilbertSector) :
    framework.hilbertSectorIncludedIn
      .nearHorizonSupergravity .d3WorldvolumeSYM
        .largeNCurvatureControlled := by
  have fixedHiggs :=
    framework.decoupling_limit_keeps_higgs_and_stretched_string_scales_fixed
      limit
  have coincidentBranes :=
    framework.superconformal_specialization_has_coincident_branes
      limit conformalPoint
  have worldvolumeLimit :=
    worldvolumeCalculation.1 setup limit fixedHiggs conformalPoint
      coincidentBranes
  have worldvolumeDecomposition :=
    worldvolumeCalculation.2 setup limit
  have harmonicLimit :=
    framework.d3_harmonic_function_loses_constant_term
      limit fullD3MetricFormula
  have nearHorizonLimit :=
    nearHorizonCalculation setup limit harmonicLimit
  have nearHorizonDecomposition :=
    nearHorizonDecompositionCalculation setup limit nearHorizonLimit
  have radiusRelation :=
    framework.near_horizon_metric_coefficients_imply_radius_relation
      setup nearHorizonLimit.2.2
  have finiteExcitations :=
    framework.finite_proper_excitations_from_redshift
      setup limit nearHorizonLimit radiusRelation
        properEnergyCalculation retention
  exact radiativeDecoupling
    .d3WorldvolumeSYM .nearHorizonTypeIIB
      .nearExtremalD3BlackHole .nearHorizonSupergravity
        .d3Decoupling .largeNCurvatureControlled
    (worldvolume_and_near_horizon_describe_same_quantum_theory
      framework worldvolumeLimit worldvolumeDecomposition
        nearHorizonLimit nearHorizonDecomposition identification)
    unitary finiteExcitations hawkingFlux
      (framework.curvature_control_yields_supergravity_reliability
        radiusRelation curvatureControl directReliability sDualReliability)

/-- The conjecture retains the paper's unspecified boundary condition. -/
theorem full_duality_supplies_admissible_boundary_data
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (duality : framework.FullQuantumDualityConjecture) :
    ∃ boundary,
      framework.admissibleBoundaryCondition boundary ∧
        framework.exactDualWithBoundary
          .nearHorizonTypeIIB boundary .d3WorldvolumeSYM :=
  duality

/--
The strong/weak calculational route. The field-theory value follows only after
exact duality, the observable dictionary, regime validity, the local-process
proper-energy window, and the bulk calculation are all supplied.
-/
theorem strong_coupling_observable_from_supergravity
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (observable : Observable) (value : Value)
    (duality : framework.FullQuantumDualityConjecture)
    (observableDictionary : framework.ExactDualityTransfersObservables)
    (complementarity : framework.StrongWeakComplementarity)
    (localWindow :
      framework.LocalSupergravityProcessEnergyWindow observable)
    (calculationCorrect :
      framework.ReliableSupergravityCalculationsAreCorrect)
    (bulkCalculation : framework.localSupergravityComputes observable)
    (calculatedValue :
      framework.SupergravityCalculation observable value) :
    ¬framework.perturbativeDescriptionReliable
        .d3WorldvolumeSYM .largeNCurvatureControlled ∧
      framework.fieldTheoryValue observable = value := by
  constructor
  · exact complementarity.1
  · obtain ⟨boundary, admissible, exactDuality⟩ := duality
    have controlled :=
      framework.reliable_supergravity_realizes_controlled_approximation
        boundary (fun candidate => candidate = observable)
          observable rfl admissible complementarity.2 localWindow
          (by
            intro candidate selected
            subst candidate
            exact bulkCalculation)
          calculationCorrect
    obtain ⟨approximateValue, approximatePrediction, agreement⟩ :=
      controlled.2.2.2 observable rfl
        (by
          simpa [supergravityApproximationContext] using localWindow)
        (framework.exactBulkValue boundary observable) rfl
    have supergravityMatchesExact :
        framework.supergravityValue observable =
          framework.exactBulkValue boundary observable :=
      approximatePrediction.trans agreement
    calc
      framework.fieldTheoryValue observable =
          framework.exactBulkValue boundary observable :=
        observableDictionary boundary exactDuality observable
      _ = framework.supergravityValue observable :=
        supergravityMatchesExact.symm
      _ = value := calculatedValue

/--
The `1/N` interpretation is a conditional consequence of the full duality and
its rank dictionary.
-/
theorem bulk_quantum_effects_are_finite_rank_corrections
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (effect : Effect)
    (duality : framework.FullQuantumDualityConjecture)
    (rankDictionary : framework.DualityInterpretsBulkQuantumEffects) :
    framework.QuantumEffectsAreOneOverN effect := by
  obtain ⟨boundary, admissible, exactDuality⟩ := duality
  exact rankDictionary boundary effect admissible exactDuality

/--
The proposed nonperturbative definition is conditional on the exact duality,
not on the decoupling-sector theorem alone.
-/
theorem gauge_theory_provides_nonperturbative_bulk_definition
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (duality : framework.FullQuantumDualityConjecture)
    (definitionPrinciple :
      framework.DualityProvidesNonperturbativeDefinition) :
    framework.providesNonperturbativeDefinition
      .d3WorldvolumeSYM .nearHorizonTypeIIB := by
  obtain ⟨boundary, admissible, exactDuality⟩ := duality
  exact definitionPrinciple boundary admissible exactDuality

/--
Symmetry and coupling matches can be retained as evidence without being
silently consumed as a proof of the conjecture.
-/
theorem core_evidence_decomposes_without_duality
    (framework :
      D3Framework Boundary Observable Value Symmetry Coupling Effect)
    (evidence : framework.CoreDualityEvidence) :
    framework.SuperconformalSymmetryMatch ∧ framework.CouplingDictionary :=
  evidence

namespace Countermodels

def fixedNonzeroHiggsProfile : D3ScalingProfile where
  alphaPrime := fun _ => 1
  bulkRadialCoordinate := fun _ => 2
  interBraneSeparation := fun _ => 1
  radialEnergyScale := 2
  higgsExpectationScale := 1
  stretchedStringMassScale := 1
  stringCouplingStrength := 0
  rrScalar := 0
  inverseYangMillsCouplingSquared := 0
  yangMillsThetaAngle := 0
  gaugeEnergy := 0
  properEnergy := fun _ => 0
  worldvolumeEnergyDensity := 0
  worldvolumeEnergyDensityAt := fun _ => 0
  nearExtremalHorizonScale := 0
  nearExtremalHorizonScaleAt := fun _ => 0
  adsRadiusFourthInStringUnits := 0

theorem fixed_higgs_scale_does_not_select_superconformal_point :
    fixedNonzeroHiggsProfile.FixedHiggsExpectationScale ∧
      fixedNonzeroHiggsProfile.FixedStretchedStringMass ∧
        ¬fixedNonzeroHiggsProfile.AtSuperconformalPoint := by
  simp [
    D3ScalingProfile.FixedHiggsExpectationScale,
    D3ScalingProfile.FixedStretchedStringMass,
    D3ScalingProfile.AtSuperconformalPoint,
    fixedNonzeroHiggsProfile
  ]

theorem bulk_radial_coordinate_is_not_interbrane_separation :
    fixedNonzeroHiggsProfile.bulkRadialCoordinate 0 ≠
      fixedNonzeroHiggsProfile.interBraneSeparation 0 := by
  norm_num [fixedNonzeroHiggsProfile]

/-- A concrete scale classifier used to test the two frame conditions. -/
def TestScaleIsLarge (scale : Real) : Prop :=
  scale = 4

/--
At `g = 2`, `N = 2`, the bare product `gN` passes a chosen largeness test,
but the paper requires the S-dual parameter `N/g`, which fails it. Thus
unconditional use of `gN >> 1` does not represent the full equation-(2.4)
regime.
-/
theorem large_gn_alone_does_not_establish_curvature_control :
    TestScaleIsLarge ((2 : Real) * (2 : Nat)) ∧
      ¬(((2 : Real) ≤ 1 ∧
          TestScaleIsLarge ((2 : Real) * (2 : Nat))) ∨
        (1 < (2 : Real) ∧
          TestScaleIsLarge ((2 : Nat) / (2 : Real)))) := by
  norm_num [TestScaleIsLarge]

/-- A concrete hierarchy classifier for testing the section-1 energy scope. -/
def TestEnergyRatioIsLarge (ratio : Real) : Prop :=
  ratio = 4

def energyWindowTestMetric : NearHorizonMetricData where
  antiDeSitterDimension := 5
  sphereDimension := 5
  radiusSquaredInStringUnits := 0
  worldvolumeWarpCoefficient := fun _ => 0
  radialWarpCoefficient := fun _ => 0
  sphereWarpCoefficient := 0

def zeroFullD3Metric : FullD3MetricData where
  harmonicFunctionValueAtStep := fun _ => 0
  worldvolumeWarpCoefficientAtStep := fun _ => 0
  transverseRadialWarpCoefficientAtStep := fun _ => 0
  sphereWarpCoefficientAtStep := fun _ => 0

def energyWindowTestWorldvolume : D3WorldvolumeTheoryData where
  spacetimeDimension := 4
  supersymmetryOrder := 4
  gaugeGroupFamily := .unitary
  gaugeRank := 1
  realScalarFieldCount := 6
  scalarRepresentation := .adjoint
  regime := .superconformalPoint

def energyWindowTestSymmetry : D3SuperconformalSymmetryData where
  conformalGroup := .conformalSO24
  rSymmetryGroup := .rSymmetrySO6
  poincareSupersymmetryOrder := 4
  superconformalEnhancementFactor := 2

/--
The model deliberately puts the selected process at the AdS curvature scale.
Its unrelated fields are inert because the countermodel tests only whether the
already-retained reliability and boundary hypotheses imply the new scope.
-/
def energyWindowCountermodel :
    D3Framework Unit Unit Unit Unit Unit Unit where
  rank := 1
  stack :=
    { spatialWorldvolumeDimension := 3
      braneCount := 1
      fiveFormFluxUnits := 1 }
  scaling := fixedNonzeroHiggsProfile
  fullD3Metric := zeroFullD3Metric
  nearHorizonMetric := energyWindowTestMetric
  worldvolumeTheory := energyWindowTestWorldvolume
  symmetryDataOf := fun _ => energyWindowTestSymmetry
  fieldTheoryValue := fun _ => ()
  exactBulkValue := fun _ _ => ()
  supergravityValue := fun _ => ()
  localProcessProperEnergy := fun _ => 1
  adsCurvatureEnergyScale := 1
  planckEnergyScale := 2
  dimensionlessScaleIsLarge := fun _ => True
  energyRatioIsLarge := TestEnergyRatioIsLarge
  survivesLimit := fun _ _ => False
  lowEnergySectorOf := fun _ _ _ => False
  decouplesFrom := fun _ _ _ => False
  sameQuantumTheory := fun _ _ => False
  unitaryDescription := fun _ => False
  finiteProperExcitationsRemain := fun _ _ => False
  finiteHawkingTemperature := fun _ => False
  hawkingRadiatesInto := fun _ _ => False
  reliableApproximation := fun _ _ _ => True
  hilbertSectorIncludedIn := fun _ _ _ => False
  admissibleBoundaryCondition := fun _ => True
  exactDualWithBoundary := fun _ _ _ => False
  perturbativeDescriptionReliable := fun _ _ => False
  localSupergravityComputes := fun _ => True
  bulkEffectScaling := fun _ => .leadingLargeN
  providesNonperturbativeDefinition := fun _ _ => False
  supergravitySolutionCarriesD3Charge := fun _ => False
  selfDualFiveFormFieldStrengthNonzero := fun _ => False
  fiveFormFluxThroughLinkingSphere := fun _ => False
  fiveFormFluxQuantized := fun _ => False

/-- D3 dimension and five-form charge data do not by themselves determine the
printed harmonic-function and metric coefficients. -/
def namedFullD3MetricCalculation (_ : Unit) : Prop :=
  energyWindowCountermodel.stack.spatialWorldvolumeDimension = 3 ∧
    energyWindowCountermodel.stack.fiveFormFluxUnits = 1

/--
A named D3-solution label can hold while the literal equation-(2.2) harmonic
and metric coefficients fail.  The source formula must therefore remain an
explicit proposition consumed by the near-horizon route.
-/
theorem named_d3_metric_calculation_does_not_supply_equation_two_two_formula :
    namedFullD3MetricCalculation () ∧
      ¬energyWindowCountermodel.EquationTwoTwoFullD3MetricFormula := by
  constructor
  · simp [namedFullD3MetricCalculation, energyWindowCountermodel]
  · intro formula
    have atZero :=
      formula 0 (by
        norm_num [energyWindowCountermodel, fixedNonzeroHiggsProfile])
    have harmonic := atZero.1
    norm_num [D3HarmonicFunctionAtStep, EffectiveTHooftCoupling,
      energyWindowCountermodel, zeroFullD3Metric,
      fixedNonzeroHiggsProfile] at harmonic

/--
Large-`N` reliability, admissible boundary data, and a declared local
calculation can all hold while a process at the AdS curvature scale fails the
paper's proper-energy window.  The window is therefore not recoverable from
the already-retained curvature or boundary hypotheses.
-/
theorem
    reliability_boundary_and_calculation_do_not_supply_local_energy_window :
    energyWindowCountermodel.SupergravityReliableAtLargeN ∧
      energyWindowCountermodel.admissibleBoundaryCondition () ∧
        energyWindowCountermodel.localSupergravityComputes () ∧
          ¬energyWindowCountermodel.LocalSupergravityProcessEnergyWindow () := by
  norm_num [energyWindowCountermodel, SupergravityReliableAtLargeN,
    LocalSupergravityProcessEnergyWindow, LocalSupergravityEnergyWindow,
    TestEnergyRatioIsLarge]

/-- Large rank and a bulk calculation do not erase the paper's local energy scope. -/
theorem
    large_n_reliability_without_energy_window_does_not_establish_classical_recovery :
    energyWindowCountermodel.SupergravityReliableAtLargeN ∧
      Not (energyWindowCountermodel
        |>.toLocalSupergravityClassicalRecoveryContext.EstablishedAt
          .nearHorizonTypeIIB ((), ()) ((), ())) := by
  obtain ⟨reliable, _boundary, _calculation, noWindow⟩ :=
    reliability_boundary_and_calculation_do_not_supply_local_energy_window
  refine ⟨reliable, ?_⟩
  intro established
  exact noWindow established.1.1.1.2.2

/--
Positive IIB coupling and the paper's exact symmetry and coupling evidence
can coexist without any admissible boundary-condition realization of full
quantum duality. Matching evidence does not silently establish the conjecture.
-/
noncomputable def positiveCouplingEvidenceWithoutDuality :
    D3Framework Unit Unit Unit Unit Unit Unit :=
  { energyWindowCountermodel with
    scaling :=
      { fixedNonzeroHiggsProfile with
        stringCouplingStrength := 1
        inverseYangMillsCouplingSquared := 1 / (2 * Real.pi) } }

theorem matched_symmetry_and_coupling_evidence_do_not_establish_duality :
    positiveCouplingEvidenceWithoutDuality.CoreDualityEvidence ∧
      0 < positiveCouplingEvidenceWithoutDuality.scaling.stringCouplingStrength ∧
        ¬positiveCouplingEvidenceWithoutDuality.FullQuantumDualityConjecture := by
  constructor
  · simp [CoreDualityEvidence, SuperconformalSymmetryMatch,
      HasD3SuperconformalSymmetryContent, CouplingDictionary,
      positiveCouplingEvidenceWithoutDuality, energyWindowCountermodel,
      energyWindowTestSymmetry, d3SuperconformalSymmetryData,
      fixedNonzeroHiggsProfile]
  constructor
  · norm_num [positiveCouplingEvidenceWithoutDuality, energyWindowCountermodel,
      fixedNonzeroHiggsProfile]
  · simp [FullQuantumDualityConjecture, positiveCouplingEvidenceWithoutDuality,
      energyWindowCountermodel]

end Countermodels

end D3Framework

end PhysicsLogic.Papers.Maldacena1997
