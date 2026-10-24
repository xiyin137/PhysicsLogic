import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gapped-Band Hall Quantization

TKNN 1982 and Haldane 1988 independently reach the same narrow physical
conclusion. A noninteracting two-dimensional periodic band system is selected
in a paper-specified linear-response regime with the Fermi level in a gap.
Paper-local calculations supply an integer Hall index for the occupied band
sector and a Hall conductance identified with that index times the conductance
quantum. The shared route deliberately leaves those two calculations as
siblings: TKNN obtains integrality before normalization, while Haldane's
Streda calculation supplies the index and transport relation together.

Source-qualified physical readouts additionally distinguish TKNN's magnetic
Bloch boundary winding, rational-flux Diophantine branch, and conditional gap
protection from Haldane's zero-net-flux honeycomb, exact corner-mass formula,
weak-field spectral flow, Streda response, lattice anomaly completion, and
spin/Zeeman qualifications. Analytic and spectral calculations remain
paper-local inputs; disorder plateaus and interacting Hall phases are not
silently obtained from either noninteracting band argument.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

/-!
The common response is a derivative, not a finite-field quotient. TKNN uses
an electric-field current response; Haldane uses a magnetic-field charge
density response at fixed chemical potential and temperature. Their physical
identification and index calculations remain separate source inputs.
-/
namespace DifferentialHallResponse

noncomputable def conductanceQuantum (charge planck : ℝ) : ℝ :=
  charge ^ 2 / planck

def At (response : ℝ → ℝ) (coefficient : ℝ) : Prop :=
  HasDerivAt response coefficient 0

def IntegerNormalizedAt (response : ℝ → ℝ) (index : ℤ) (quantum : ℝ) : Prop :=
  0 < quantum ∧ At response ((index : ℝ) * quantum)

theorem conductance_quantum_pos (charge planck : ℝ)
    (charged : charge ≠ 0) (positivePlanck : 0 < planck) :
    0 < conductanceQuantum charge planck :=
  div_pos (sq_pos_of_ne_zero charged) positivePlanck

theorem normalized_coefficient_gives_integer_response
    (response : ℝ → ℝ) (coefficient quantum : ℝ) (index : ℤ)
    (derivative : At response coefficient) (positiveQuantum : 0 < quantum)
    (normalization : coefficient = (index : ℝ) * quantum) :
    IntegerNormalizedAt response index quantum :=
  ⟨positiveQuantum, normalization ▸ derivative⟩

theorem number_density_slope_gives_charge_density_slope
    (numberDensity chargeDensity : ℝ → ℝ) (charge planck : ℝ) (index : ℤ)
    (density : HasDerivAt numberDensity ((index : ℝ) * charge / planck) 0)
    (conversion : chargeDensity = fun field => charge * numberDensity field) :
    At chargeDensity ((index : ℝ) * conductanceQuantum charge planck) := by
  rw [conversion]
  unfold At conductanceQuantum
  convert density.const_mul charge using 1
  ring

theorem signed_density_and_streda_determine_hall_response
    (numberDensity chargeDensity : ℝ → ℝ) (charge planck coefficient : ℝ)
    (index : ℤ) (charged : charge ≠ 0) (positivePlanck : 0 < planck)
    (density : HasDerivAt numberDensity ((index : ℝ) * charge / planck) 0)
    (conversion : chargeDensity = fun field => charge * numberDensity field)
    (streda : At chargeDensity coefficient) :
    coefficient = (index : ℝ) * conductanceQuantum charge planck ∧
      IntegerNormalizedAt chargeDensity index (conductanceQuantum charge planck) := by
  have derivative := number_density_slope_gives_charge_density_slope
    numberDensity chargeDensity charge planck index density conversion
  have equality := streda.unique derivative
  exact ⟨equality, normalized_coefficient_gives_integer_response
    chargeDensity coefficient (conductanceQuantum charge planck) index streda
      (conductance_quantum_pos charge planck charged positivePlanck) equality⟩

/-- Higher-order corrections must have zero value and derivative at the probe origin. -/
def FirstOrderRemainderAt (remainder : ℝ → ℝ) : Prop :=
  remainder 0 = 0 ∧ HasDerivAt remainder 0 0

theorem first_order_remainder_preserves_response
    (coefficient : ℝ) (remainder : ℝ → ℝ)
    (higherOrder : FirstOrderRemainderAt remainder) :
    (fun field => coefficient * field + remainder field) 0 = 0 ∧
      At (fun field => coefficient * field + remainder field) coefficient := by
  refine ⟨by simp [higherOrder.1], ?_⟩
  simpa only [At, id_eq, mul_one, add_zero] using
    ((hasDerivAt_id (0 : ℝ)).const_mul coefficient).add higherOrder.2

end DifferentialHallResponse

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uBand uIntegerInvariant uConductance uQuantum uRegime
  uTheory uWorld uDerivation

/--
The seven selected physical indices constrained by one complete gapped-band
Hall route. This type contains no setup, calculation, or response proof.
-/
structure GappedBandHallQuantizationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  description : Description
  system : System
  band : Band
  index : IntegerInvariant
  conductance : Conductance
  conductanceQuantum : Quantum
  regime : Regime

/--
The selected integer-normalized Hall response. Its type is distinct from the
gapped-band constraint so a declared response cannot explain itself.
-/
structure IntegerNormalizedHallResponsePhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  description : Description
  system : System
  band : Band
  index : IntegerInvariant
  conductance : Conductance
  conductanceQuantum : Quantum
  regime : Regime

/-!
The proof-free model retains all seven selected physical indices and all ten
relation families consumed by the shared route. It contains no proof that the
setup, either calculation, or the quantized response holds.
-/
structure GappedBandHallModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  description : Description
  system : System
  band : Band
  index : IntegerInvariant
  conductance : Conductance
  conductanceQuantum : Quantum
  regime : Regime
  validity : ValidityContext Description Regime
  periodicTwoDimensionalBandSystemAt :
    Description -> System -> Regime -> Prop
  noninteractingBandDescriptionAt :
    Description -> System -> Regime -> Prop
  selectedOccupiedBandSectorAt :
    Band -> Description -> System -> Regime -> Prop
  fermiLevelLiesInGapAt :
    Band -> Description -> System -> Regime -> Prop
  selectedLinearResponseAt :
    Description -> System -> Regime -> Prop
  integerHallIndexAt :
    IntegerInvariant -> Band -> Description -> System -> Regime -> Prop
  hallConductanceAt :
    Conductance -> Description -> System -> Regime -> Prop
  conductanceQuantumAt :
    Quantum -> Regime -> Prop
  conductanceEqualsIndexQuantumAt :
    Conductance -> IntegerInvariant -> Quantum -> Regime -> Prop

/--
Proof-free source constraint for one paper-local gapped-band Hall derivation.
It retains the exact selected physical model, a typed derivation token, and
the proposition-valued interpretation of that token, but neither a proof that
the derivation obtains nor an integer-normalized response output.
-/
structure GappedBandHallSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    GappedBandHallModel
      Description System Band IntegerInvariant Conductance Quantum Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace GappedBandHallModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Band : Type uBand}
  {IntegerInvariant : Type uIntegerInvariant}
  {Conductance : Type uConductance}
  {Quantum : Type uQuantum}
  {Regime : Type uRegime}

/-- The complete typed constraint selected by one gapped-band Hall model. -/
def selectedGappedBandHallQuantizationConstraint
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    GappedBandHallQuantizationConstraint
      Description System Band IntegerInvariant Conductance Quantum Regime where
  description := model.description
  system := model.system
  band := model.band
  index := model.index
  conductance := model.conductance
  conductanceQuantum := model.conductanceQuantum
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedGappedBandHallSourceConstraint
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GappedBandHallSourceConstraint
      Description System Band IntegerInvariant Conductance Quantum Regime
        Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact integer-normalized response whose structural origin is tracked. -/
def selectedIntegerNormalizedHallResponsePhenomenon
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    IntegerNormalizedHallResponsePhenomenon
      Description System Band IntegerInvariant Conductance Quantum Regime where
  description := model.description
  system := model.system
  band := model.band
  index := model.index
  conductance := model.conductance
  conductanceQuantum := model.conductanceQuantum
  regime := model.regime

/-- Direct terminal response produced by the selected Hall route. -/
def SelectedIntegerNormalizedHallResponseAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  model.integerHallIndexAt
      model.index model.band model.description model.system model.regime /\
    model.hallConductanceAt
        model.conductance model.description model.system model.regime /\
      model.conductanceEqualsIndexQuantumAt
        model.conductance model.index model.conductanceQuantum model.regime

/--
Direct physical content of one gapped-band Hall-quantization route. Unlike the
implication-valued index and transport calculations, this proposition requires
the retained band setup, integer index, Hall response, and index-times-quantum
relation to hold at one actual model.
-/
def NonvacuousGappedBandHallQuantizationAt
    {Description : Type uDescription}
    {System : Type uSystem}
    {Band : Type uBand}
    {IntegerInvariant : Type uIntegerInvariant}
    {Conductance : Type uConductance}
    {Quantum : Type uQuantum}
    {Regime : Type uRegime}
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  model.validity.validAt model.description model.regime /\
    model.periodicTwoDimensionalBandSystemAt
        model.description model.system model.regime /\
      model.noninteractingBandDescriptionAt
          model.description model.system model.regime /\
        model.selectedOccupiedBandSectorAt
            model.band model.description model.system model.regime /\
          model.fermiLevelLiesInGapAt
              model.band model.description model.system model.regime /\
            model.selectedLinearResponseAt
                model.description model.system model.regime /\
              model.conductanceQuantumAt
                  model.conductanceQuantum model.regime /\
                model.integerHallIndexAt
                    model.index model.band model.description model.system
                      model.regime /\
                  model.hallConductanceAt
                      model.conductance model.description model.system
                        model.regime /\
                    model.conductanceEqualsIndexQuantumAt
                      model.conductance model.index model.conductanceQuantum
                        model.regime

end GappedBandHallModel

structure GappedBandHallTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    GappedBandHallModel
      Description System Band IntegerInvariant Conductance Quantum Regime

structure GappedBandHallWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  world : World
  model :
    GappedBandHallModel
      Description System Band IntegerInvariant Conductance Quantum Regime

inductive GappedBandHallClaim where
  | selectedGappedBandHallSemantics
  | selectedBandSetup
  | fermiLevelGap
  | integerIndexCalculation
  | selectedIntegerIndex
  | transportCalculation
  | selectedHallConductance
  | conductanceQuantization
  | establishedHallQuantization
deriving DecidableEq, Repr

structure GappedBandHallInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  theoryUsesGappedBandHallModel :
    Theory ->
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime ->
      Prop
  gappedBandHallModelRepresentsWorld :
    GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime ->
      GappedBandHallClaim -> Prop
  physicalClaim :
    World ->
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime ->
      GappedBandHallClaim -> Prop

/-!
Paper-local semantics for the repeated inference. The selected indices are
part of the context because each paper supplies one named shared model. Every
physical and mathematical identity remains an explicit relation.
-/
structure GappedBandHallContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Band : Type uBand)
    (IntegerInvariant : Type uIntegerInvariant)
    (Conductance : Type uConductance)
    (Quantum : Type uQuantum)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedBand : Band
  selectedIndex : IntegerInvariant
  selectedConductance : Conductance
  selectedConductanceQuantum : Quantum
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  periodicTwoDimensionalBandSystemAt :
    Description -> System -> Regime -> Prop
  noninteractingBandDescriptionAt :
    Description -> System -> Regime -> Prop
  selectedOccupiedBandSectorAt :
    Band -> Description -> System -> Regime -> Prop
  fermiLevelLiesInGapAt :
    Band -> Description -> System -> Regime -> Prop
  selectedLinearResponseAt :
    Description -> System -> Regime -> Prop
  integerHallIndexAt :
    IntegerInvariant -> Band -> Description -> System -> Regime -> Prop
  hallConductanceAt :
    Conductance -> Description -> System -> Regime -> Prop
  conductanceQuantumAt :
    Quantum -> Regime -> Prop
  conductanceEqualsIndexQuantumAt :
    Conductance -> IntegerInvariant -> Quantum -> Regime -> Prop

namespace GappedBandHallContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Band : Type uBand}
  {IntegerInvariant : Type uIntegerInvariant}
  {Conductance : Type uConductance}
  {Quantum : Type uQuantum}
  {Regime : Type uRegime}
  (context :
    GappedBandHallContext
      Description System Band IntegerInvariant Conductance Quantum Regime)

def modelAt
    (description : Description) (system : System) (band : Band)
    (index : IntegerInvariant) (conductance : Conductance) (quantum : Quantum)
    (regime : Regime) :
    GappedBandHallModel
      Description System Band IntegerInvariant Conductance Quantum Regime where
  description := description
  system := system
  band := band
  index := index
  conductance := conductance
  conductanceQuantum := quantum
  regime := regime
  validity := context.validity
  periodicTwoDimensionalBandSystemAt :=
    context.periodicTwoDimensionalBandSystemAt
  noninteractingBandDescriptionAt := context.noninteractingBandDescriptionAt
  selectedOccupiedBandSectorAt := context.selectedOccupiedBandSectorAt
  fermiLevelLiesInGapAt := context.fermiLevelLiesInGapAt
  selectedLinearResponseAt := context.selectedLinearResponseAt
  integerHallIndexAt := context.integerHallIndexAt
  hallConductanceAt := context.hallConductanceAt
  conductanceQuantumAt := context.conductanceQuantumAt
  conductanceEqualsIndexQuantumAt := context.conductanceEqualsIndexQuantumAt

def calculationModel :
    GappedBandHallModel
      Description System Band IntegerInvariant Conductance Quantum Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedBand context.selectedIndex context.selectedConductance
      context.selectedConductanceQuantum context.selectedRegime

def SelectedGappedBandHallSemanticsAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  model = context.calculationModel

def ModelSelectedGappedBandSetupAt
    (_context :
      GappedBandHallContext
        Description System Band IntegerInvariant Conductance Quantum Regime)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  model.validity.validAt model.description model.regime /\
    model.periodicTwoDimensionalBandSystemAt
        model.description model.system model.regime /\
      model.noninteractingBandDescriptionAt
          model.description model.system model.regime /\
        model.selectedOccupiedBandSectorAt
            model.band model.description model.system model.regime /\
          model.fermiLevelLiesInGapAt
              model.band model.description model.system model.regime /\
            model.selectedLinearResponseAt
                model.description model.system model.regime /\
              model.conductanceQuantumAt
                model.conductanceQuantum model.regime

def SelectedGappedBandSetupAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  context.SelectedGappedBandHallSemanticsAt model /\
    context.ModelSelectedGappedBandSetupAt model

def IntegerHallIndexCalculationAt
    (_context :
      GappedBandHallContext
        Description System Band IntegerInvariant Conductance Quantum Regime)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  _context.ModelSelectedGappedBandSetupAt model ->
    model.integerHallIndexAt
      model.index model.band model.description model.system model.regime

/--
The transport calculation is a sibling of the integer-index calculation, not
its shared-layer consequence. TKNN locally normalizes an already calculated
integer, while Haldane's Streda route returns the integer label and normalized
conductance together. Both paper orders therefore realize this neutral
contract without being rewritten into one another.
-/
def HallTransportCalculationAt
    (_context :
      GappedBandHallContext
        Description System Band IntegerInvariant Conductance Quantum Regime)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  _context.ModelSelectedGappedBandSetupAt model ->
    model.hallConductanceAt
        model.conductance model.description model.system model.regime /\
      model.conductanceEqualsIndexQuantumAt
        model.conductance model.index model.conductanceQuantum model.regime

def HallQuantizationRouteApplicableAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  context.SelectedGappedBandSetupAt model /\
    context.IntegerHallIndexCalculationAt model /\
      context.HallTransportCalculationAt model

/-!
The structural projection is deliberately route-bounded. Satisfaction
requires the exact selected model, its inhabited periodic noninteracting
gapped-band setup, and both paper-local calculations. The explained
phenomenon is only the selected integer index, Hall response, and
index-times-quantum relation in that regime. It does not assert disorder
plateaus, interacting quantization, deformation stability, bulk-boundary
correspondence, or a common microscopic mechanism.
-/
def toStructuralExplanationContext
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    StructuralExplanationContext
      (GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
      (GappedBandHallQuantizationConstraint
        Description System Band IntegerInvariant Conductance Quantum Regime)
      (IntegerNormalizedHallResponsePhenomenon
        Description System Band IntegerInvariant Conductance Quantum Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedGappedBandHallQuantizationConstraint /\
        regime = model.regime /\
          context.HallQuantizationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedIntegerNormalizedHallResponsePhenomenon /\
        regime = model.regime /\
          candidate.SelectedIntegerNormalizedHallResponseAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The physical route and integer-normalized response remain
exactly those of the ordinary gapped-band Hall projection.
-/
def toSourceStructuralExplanationContext
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
      (GappedBandHallSourceConstraint
        Description System Band IntegerInvariant Conductance Quantum Regime
          Derivation)
      (IntegerNormalizedHallResponsePhenomenon
        Description System Band IntegerInvariant Conductance Quantum Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedGappedBandHallSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedGappedBandHallQuantizationConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected gapped-band calculation route structurally explains
its integer-normalized Hall response in the declared regime.
-/
def RouteStructuralGappedBandHallQuantizationExplanationAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedIntegerNormalizedHallResponsePhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralGappedBandHallQuantizationExplanationAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedIntegerNormalizedHallResponsePhenomenon model.regime

def EstablishedGappedBandHallQuantizationAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  context.SelectedGappedBandHallSemanticsAt model /\
    model.NonvacuousGappedBandHallQuantizationAt

theorem established_quantization_iff_selected_and_nonvacuous
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime} :
    context.EstablishedGappedBandHallQuantizationAt model ↔
      context.SelectedGappedBandHallSemanticsAt model /\
        model.NonvacuousGappedBandHallQuantizationAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    GappedBandHallClaim -> Prop
  | .selectedGappedBandHallSemantics =>
      context.SelectedGappedBandHallSemanticsAt model
  | .selectedBandSetup => context.SelectedGappedBandSetupAt model
  | .fermiLevelGap =>
      model.fermiLevelLiesInGapAt
        model.band model.description model.system model.regime
  | .integerIndexCalculation =>
      context.IntegerHallIndexCalculationAt model
  | .selectedIntegerIndex =>
      model.integerHallIndexAt
        model.index model.band model.description model.system model.regime
  | .transportCalculation => context.HallTransportCalculationAt model
  | .selectedHallConductance =>
      model.hallConductanceAt
        model.conductance model.description model.system model.regime
  | .conductanceQuantization =>
      model.conductanceEqualsIndexQuantumAt
        model.conductance model.index model.conductanceQuantum model.regime
  | .establishedHallQuantization =>
      context.EstablishedGappedBandHallQuantizationAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    GappedBandHallTheory
      Theory Description System Band IntegerInvariant Conductance Quantum
        Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    GappedBandHallWorld
      World Description System Band IntegerInvariant Conductance Quantum
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime) :
    TheoryModelContext
      (GappedBandHallWorld
        World Description System Band IntegerInvariant Conductance Quantum
          Regime)
      (GappedBandHallTheory
        Theory Description System Band IntegerInvariant Conductance Quantum
          Regime)
      (GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime)
      GappedBandHallClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model /\
      context.SelectedGappedBandSetupAt model /\
        interpretation.theoryUsesGappedBandHallModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model /\
      context.SelectedGappedBandSetupAt model /\
        interpretation.gappedBandHallModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedGappedBandHallSemanticsAt model /\
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesGappedBandHallModel
        theoryUse.theory theoryUse.model /\
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.gappedBandHallModelRepresentsWorld
        representedWorld.model representedWorld.world /\
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime)
    (theory : Theory) (world : World)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (theoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (worldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime)
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (setup : context.SelectedGappedBandSetupAt model)
    (theoryUse :
      interpretation.theoryUsesGappedBandHallModel theory model)
    (worldRepresentation :
      interpretation.gappedBandHallModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime}
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedGappedBandSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedGappedBandHallQuantizationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime)
    (theory : Theory) (world : World)
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    Prop :=
  context.EstablishedGappedBandHallQuantizationAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_quantization_route_applicable
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (setup : context.SelectedGappedBandSetupAt model)
    (indexCalculation : context.IntegerHallIndexCalculationAt model)
    (transportCalculation : context.HallTransportCalculationAt model) :
    context.HallQuantizationRouteApplicableAt model :=
  ⟨setup, indexCalculation, transportCalculation⟩

/--
Applying both paper-local calculations to the inhabited selected setup gives
the direct integer-normalized Hall phenomenon. This theorem does not consume
the output-led established endpoint.
-/
theorem applicable_route_establishes_selected_integer_normalized_hall_response
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (applicable : context.HallQuantizationRouteApplicableAt model) :
    model.SelectedIntegerNormalizedHallResponseAt := by
  have indexResult := applicable.2.1 applicable.1.2
  have transportResult := applicable.2.2 applicable.1.2
  exact ⟨indexResult, transportResult.1, transportResult.2⟩

/--
The selected gapped-band Hall constraint necessitates the response by applying
the retained index and transport calculations to the inhabited setup.
-/
theorem selected_gapped_band_hall_constraint_necessitates_response
    (model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime) :
    forall candidate,
      (context.toStructuralExplanationContext model).satisfies candidate
          model.selectedGappedBandHallQuantizationConstraint model.regime ->
        (context.toStructuralExplanationContext model).phenomenonObtains
          candidate model.selectedIntegerNormalizedHallResponsePhenomenon
            model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
  exact
    ⟨rfl, rfl, rfl,
      context
        |>.applicable_route_establishes_selected_integer_normalized_hall_response
          candidateRoute⟩

/--
The exact gapped-band setup and its two calculations form a satisfied
constraint that necessitates the selected integer-normalized Hall response.
-/
theorem applicable_route_realizes_structural_gapped_band_hall_explanation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (applicable : context.HallQuantizationRouteApplicableAt model) :
    context.RouteStructuralGappedBandHallQuantizationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGappedBandHallQuantizationConstraint
        model.selectedIntegerNormalizedHallResponsePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · exact
      context.selected_gapped_band_hall_constraint_necessitates_response model

/--
A realized paper derivation and the raw applicable route explain the selected
Hall response without consuming an established or nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_gapped_band_hall_explanation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.HallQuantizationRouteApplicableAt model) :
    context.SourceStructuralGappedBandHallQuantizationExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedGappedBandHallSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedIntegerNormalizedHallResponsePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_gapped_band_hall_constraint_necessitates_response
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_gapped_band_hall_explanation_exposes_derivation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGappedBandHallQuantizationExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected
gapped-band Hall quantization explanation.
-/
theorem
    source_structural_gapped_band_hall_explanation_entails_ordinary_explanation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGappedBandHallQuantizationExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralGappedBandHallQuantizationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_gapped_band_hall_explanation
      ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact selected Hall response. -/
theorem structural_gapped_band_hall_explanation_entails_response
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (explanation :
      context.RouteStructuralGappedBandHallQuantizationExplanationAt model) :
    model.SelectedIntegerNormalizedHallResponseAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedIntegerNormalizedHallResponsePhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected Hall response. -/
theorem source_structural_gapped_band_hall_explanation_entails_response
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralGappedBandHallQuantizationExplanationAt model
        sourceDerivation derivationObtains) :
    model.SelectedIntegerNormalizedHallResponseAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedIntegerNormalizedHallResponsePhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_gapped_band_hall_quantization
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (applicable : context.HallQuantizationRouteApplicableAt model) :
    context.EstablishedGappedBandHallQuantizationAt model := by
  rcases applicable with ⟨setup, indexCalculation, transportCalculation⟩
  have response :=
    context
      |>.applicable_route_establishes_selected_integer_normalized_hall_response
        ⟨setup, indexCalculation, transportCalculation⟩
  exact
    ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2,
      response.1, response.2.1, response.2.2⟩

/--
An established Hall result exhibits the direct setup, integer index, response,
and quantization relation at its calculation model. The implication-valued
paper calculations have therefore been applied to an actual gapped setup.
-/
theorem established_quantization_exhibits_nonvacuous_gapped_band_hall_route
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    model.NonvacuousGappedBandHallQuantizationAt :=
  established.2

theorem established_quantization_exposes_selected_semantics
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.SelectedGappedBandHallSemanticsAt model :=
  established.1

theorem established_quantization_exposes_complete_setup
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.SelectedGappedBandSetupAt model :=
  ⟨established.1,
    ⟨established.2.1, established.2.2.1, established.2.2.2.1,
      established.2.2.2.2.1, established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.1⟩⟩

theorem established_quantization_exposes_integer_calculation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.IntegerHallIndexCalculationAt model :=
  fun _setup => established.2.2.2.2.2.2.2.2.1

theorem established_quantization_exposes_transport_calculation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.HallTransportCalculationAt model :=
  fun _setup =>
    ⟨established.2.2.2.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.2.2.2⟩

theorem established_quantization_exposes_complete_route
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.HallQuantizationRouteApplicableAt model :=
  ⟨context.established_quantization_exposes_complete_setup established,
    context.established_quantization_exposes_integer_calculation established,
    context.established_quantization_exposes_transport_calculation established⟩

/-- An established endpoint reconstructs the route and hence its explanation. -/
theorem established_quantization_realizes_structural_gapped_band_hall_explanation
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    context.RouteStructuralGappedBandHallQuantizationExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_gapped_band_hall_explanation
      (context.established_quantization_exposes_complete_route established)

theorem established_quantization_exposes_index_and_response
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    model.integerHallIndexAt
        model.index model.band model.description model.system model.regime /\
      model.hallConductanceAt
          model.conductance model.description model.system model.regime /\
        model.conductanceEqualsIndexQuantumAt
          model.conductance model.index model.conductanceQuantum model.regime :=
  ⟨established.2.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.2.2⟩

theorem established_quantization_realizes_every_shared_claim
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedGappedBandHallSemantics => exact established.1
  | selectedBandSetup =>
      exact context.established_quantization_exposes_complete_setup established
  | fermiLevelGap => exact established.2.2.2.2.2.1
  | integerIndexCalculation =>
      exact
        context.established_quantization_exposes_integer_calculation established
  | selectedIntegerIndex => exact established.2.2.2.2.2.2.2.2.1
  | transportCalculation =>
      exact
        context.established_quantization_exposes_transport_calculation established
  | selectedHallConductance =>
      exact established.2.2.2.2.2.2.2.2.2.1
  | conductanceQuantization =>
      exact established.2.2.2.2.2.2.2.2.2.2
  | establishedHallQuantization => exact established

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime)
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (established : context.EstablishedGappedBandHallQuantizationAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedGappedBandHallQuantizationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_quantization_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime}
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (grounded :
      context.TheoryModelGroundedGappedBandHallQuantizationAt
        interpretation theory world model) :
    context.HallQuantizationRouteApplicableAt model :=
  context.established_quantization_exposes_complete_route grounded.1

theorem grounded_quantization_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime}
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (grounded :
      context.TheoryModelGroundedGappedBandHallQuantizationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_quantization_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GappedBandHallInterpretation
        Theory World Description System Band IntegerInvariant Conductance
          Quantum Regime)
    {theory : Theory} {world : World}
    {model :
      GappedBandHallModel
        Description System Band IntegerInvariant Conductance Quantum Regime}
    (grounded :
      context.TheoryModelGroundedGappedBandHallQuantizationAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_quantization_exposes_selected_semantics grounded.1,
      context.established_quantization_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDescription where
  | source
  | target
deriving DecidableEq, Repr

inductive TestSystem where
  | selected
  | other
deriving DecidableEq, Repr

inductive TestBand where
  | occupied
  | other
deriving DecidableEq, Repr

inductive TestConductance where
  | selected
  | other
deriving DecidableEq, Repr

inductive TestQuantum where
  | selected
  | other
deriving DecidableEq, Repr

inductive TestRegime where
  | selected
  | other
deriving DecidableEq, Repr

def setupWithoutIndex :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => True
  noninteractingBandDescriptionAt := fun _ _ _ => True
  selectedOccupiedBandSectorAt := fun _ _ _ _ => True
  fermiLevelLiesInGapAt := fun _ _ _ _ => True
  selectedLinearResponseAt := fun _ _ _ => True
  integerHallIndexAt := fun _ _ _ _ _ => False
  hallConductanceAt := fun _ _ _ _ => False
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => False

theorem a_gapped_band_setup_does_not_supply_an_integer_index :
    setupWithoutIndex.SelectedGappedBandSetupAt
        setupWithoutIndex.calculationModel /\
      ¬setupWithoutIndex.calculationModel.integerHallIndexAt
        1 .occupied .source .selected .selected := by
  constructor
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  · exact id

def indexWithoutTransport :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => True
  noninteractingBandDescriptionAt := fun _ _ _ => True
  selectedOccupiedBandSectorAt := fun _ _ _ _ => True
  fermiLevelLiesInGapAt := fun _ _ _ _ => True
  selectedLinearResponseAt := fun _ _ _ => True
  integerHallIndexAt := fun _ _ _ _ _ => True
  hallConductanceAt := fun _ _ _ _ => False
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => False

theorem an_integer_index_does_not_definitionally_supply_hall_response :
    indexWithoutTransport.calculationModel.integerHallIndexAt
        1 .occupied .source .selected .selected /\
      ¬indexWithoutTransport.calculationModel.hallConductanceAt
        .selected .source .selected .selected /\
      ¬indexWithoutTransport.calculationModel.conductanceEqualsIndexQuantumAt
        .selected 1 .selected .selected := by
  exact ⟨trivial, id, id⟩

def transportWithoutIndex :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => True
  noninteractingBandDescriptionAt := fun _ _ _ => True
  selectedOccupiedBandSectorAt := fun _ _ _ _ => True
  fermiLevelLiesInGapAt := fun _ _ _ _ => True
  selectedLinearResponseAt := fun _ _ _ => True
  integerHallIndexAt := fun _ _ _ _ _ => False
  hallConductanceAt := fun _ _ _ _ => True
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => True

theorem hall_transport_and_normalization_do_not_supply_an_integer_index :
    transportWithoutIndex.SelectedGappedBandSetupAt
        transportWithoutIndex.calculationModel /\
      transportWithoutIndex.HallTransportCalculationAt
          transportWithoutIndex.calculationModel /\
        ¬transportWithoutIndex.calculationModel.integerHallIndexAt
          1 .occupied .source .selected .selected /\
          ¬transportWithoutIndex.HallQuantizationRouteApplicableAt
            transportWithoutIndex.calculationModel := by
  have setup :
      transportWithoutIndex.SelectedGappedBandSetupAt
        transportWithoutIndex.calculationModel :=
    ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩
  refine ⟨setup, ?_, id, ?_⟩
  · intro _setup
    exact ⟨trivial, trivial⟩
  · intro route
    exact route.2.1 route.1.2

/--
Transport and an index-unit normalization relation do not supply the integer
predicate required by the selected response, and therefore do not explain it.
-/
theorem transport_without_integer_index_does_not_realize_hall_explanation :
    transportWithoutIndex.HallTransportCalculationAt
        transportWithoutIndex.calculationModel /\
      ¬(transportWithoutIndex.toStructuralExplanationContext
          transportWithoutIndex.calculationModel).phenomenonObtains
        transportWithoutIndex.calculationModel
          (transportWithoutIndex.calculationModel
            |>.selectedIntegerNormalizedHallResponsePhenomenon)
        transportWithoutIndex.calculationModel.regime /\
        ¬(transportWithoutIndex
          |>.RouteStructuralGappedBandHallQuantizationExplanationAt
            transportWithoutIndex.calculationModel) := by
  have routeFacts :=
    hall_transport_and_normalization_do_not_supply_an_integer_index
  have noPhenomenon :
      ¬(transportWithoutIndex.toStructuralExplanationContext
          transportWithoutIndex.calculationModel).phenomenonObtains
        transportWithoutIndex.calculationModel
          (transportWithoutIndex.calculationModel
            |>.selectedIntegerNormalizedHallResponsePhenomenon)
        transportWithoutIndex.calculationModel.regime := by
    intro obtains
    exact routeFacts.2.2.1 obtains.2.2.2.1
  refine ⟨routeFacts.2.1, noPhenomenon, ?_⟩
  intro explanation
  exact noPhenomenon
    (structural_explanation_entails_explained_phenomenon
      (transportWithoutIndex.toStructuralExplanationContext
        transportWithoutIndex.calculationModel)
      transportWithoutIndex.calculationModel
      (transportWithoutIndex.calculationModel
        |>.selectedIntegerNormalizedHallResponsePhenomenon)
      transportWithoutIndex.calculationModel.regime explanation)

/--
All three terminal response relations can be true while the selected
periodic, noninteracting, gapped-band setup is false.
-/
def quantizedOutputsWithoutGappedBandSetup :
    GappedBandHallContext Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedBand := ()
  selectedIndex := ()
  selectedConductance := ()
  selectedConductanceQuantum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => False
  noninteractingBandDescriptionAt := fun _ _ _ => False
  selectedOccupiedBandSectorAt := fun _ _ _ _ => False
  fermiLevelLiesInGapAt := fun _ _ _ _ => False
  selectedLinearResponseAt := fun _ _ _ => False
  integerHallIndexAt := fun _ _ _ _ _ => True
  hallConductanceAt := fun _ _ _ _ => True
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => True

def quantizedOutputsWithoutGappedBandSetupModel :=
  quantizedOutputsWithoutGappedBandSetup.calculationModel

/--
A declared integer-normalized Hall output is not its own structural
explanation: the complete gapped-band route must also be applicable.
-/
theorem quantized_outputs_without_gapped_band_setup_do_not_explain_themselves :
    (quantizedOutputsWithoutGappedBandSetup.toStructuralExplanationContext
      quantizedOutputsWithoutGappedBandSetupModel).phenomenonObtains
        quantizedOutputsWithoutGappedBandSetupModel
          (quantizedOutputsWithoutGappedBandSetupModel
            |>.selectedIntegerNormalizedHallResponsePhenomenon)
        quantizedOutputsWithoutGappedBandSetupModel.regime /\
      ¬(quantizedOutputsWithoutGappedBandSetup
        |>.HallQuantizationRouteApplicableAt
          quantizedOutputsWithoutGappedBandSetupModel) /\
        ¬(quantizedOutputsWithoutGappedBandSetup
          |>.RouteStructuralGappedBandHallQuantizationExplanationAt
            quantizedOutputsWithoutGappedBandSetupModel) := by
  have phenomenon :
      (quantizedOutputsWithoutGappedBandSetup.toStructuralExplanationContext
        quantizedOutputsWithoutGappedBandSetupModel).phenomenonObtains
          quantizedOutputsWithoutGappedBandSetupModel
            (quantizedOutputsWithoutGappedBandSetupModel
              |>.selectedIntegerNormalizedHallResponsePhenomenon)
          quantizedOutputsWithoutGappedBandSetupModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  have noRoute :
      ¬(quantizedOutputsWithoutGappedBandSetup
        |>.HallQuantizationRouteApplicableAt
          quantizedOutputsWithoutGappedBandSetupModel) := by
    intro route
    exact route.1.2.1
  have noExplanation :
      ¬(quantizedOutputsWithoutGappedBandSetup
        |>.RouteStructuralGappedBandHallQuantizationExplanationAt
          quantizedOutputsWithoutGappedBandSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def establishedContext :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => True
  noninteractingBandDescriptionAt := fun _ _ _ => True
  selectedOccupiedBandSectorAt := fun _ _ _ _ => True
  fermiLevelLiesInGapAt := fun _ _ _ _ => True
  selectedLinearResponseAt := fun _ _ _ => True
  integerHallIndexAt := fun _ _ _ _ _ => True
  hallConductanceAt := fun _ _ _ _ => True
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => True

def completedQuantizationRoute :
    establishedContext.HallQuantizationRouteApplicableAt
      establishedContext.calculationModel :=
  ⟨⟨rfl,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩⟩,
    fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

theorem completedQuantization :
    establishedContext.EstablishedGappedBandHallQuantizationAt
      establishedContext.calculationModel := by
  apply
    establishedContext
      |>.applicable_route_establishes_gapped_band_hall_quantization
  exact completedQuantizationRoute

def physicalHallContext :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity.validAt
    | .source, .selected => True
    | .target, .other => True
    | _, _ => False
  periodicTwoDimensionalBandSystemAt
    | .source, .selected, .selected => True
    | .target, .other, .other => True
    | _, _, _ => False
  noninteractingBandDescriptionAt
    | .source, .selected, .selected => True
    | .target, .other, .other => True
    | _, _, _ => False
  selectedOccupiedBandSectorAt
    | .occupied, .source, .selected, .selected => True
    | .other, .target, .other, .other => True
    | _, _, _, _ => False
  fermiLevelLiesInGapAt
    | .occupied, .source, .selected, .selected => True
    | .other, .target, .other, .other => True
    | _, _, _, _ => False
  selectedLinearResponseAt
    | .source, .selected, .selected => True
    | .target, .other, .other => True
    | _, _, _ => False
  integerHallIndexAt index band description system regime :=
    match band, description, system, regime with
    | .occupied, .source, .selected, .selected => index = 1
    | .other, .target, .other, .other => index = 2
    | _, _, _, _ => False
  hallConductanceAt
    | .selected, .source, .selected, .selected => True
    | .other, .target, .other, .other => True
    | _, _, _, _ => False
  conductanceQuantumAt
    | .selected, .selected => True
    | .other, .other => True
    | _, _ => False
  conductanceEqualsIndexQuantumAt conductance index quantum regime :=
    match conductance, quantum, regime with
    | .selected, .selected, .selected => index = 1
    | .other, .other, .other => index = 2
    | _, _, _ => False

def physicalHallModel := physicalHallContext.calculationModel

def physicalHallWithoutIndexContext :=
  { physicalHallContext with
      integerHallIndexAt :=
        fun index band description system regime =>
          match band, description, system, regime with
          | .other, .target, .other, .other => index = 2
          | _, _, _, _ => False }

def physicalHallWithoutIndexModel :=
  physicalHallWithoutIndexContext.calculationModel

def physicalIndexWithoutHallContext :=
  { physicalHallContext with
      hallConductanceAt :=
        fun
          | .other, .target, .other, .other => True
          | _, _, _, _ => False
      conductanceEqualsIndexQuantumAt :=
        fun conductance index quantum regime =>
          match conductance, quantum, regime with
          | .other, .other, .other => index = 2
          | _, _, _ => False }

def physicalIndexWithoutHallModel :=
  physicalIndexWithoutHallContext.calculationModel

def physicalHallControlContext :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime :=
  { physicalHallContext with
      selectedDescription := .target
      selectedSystem := .other
      selectedBand := .other
      selectedIndex := 2
      selectedConductance := .other
      selectedConductanceQuantum := .other
      selectedRegime := .other }

def physicalHallControlModel := physicalHallControlContext.calculationModel

theorem gapped_hall_roles_distinguish_bands_indices_conductance_and_controls :
    physicalHallModel.index = 1 ∧
      physicalHallControlModel.index = 2 ∧
        physicalHallModel.description ≠
            physicalHallControlModel.description ∧
          physicalHallModel.band ≠ physicalHallControlModel.band ∧
            physicalHallModel.conductance ≠
                physicalHallControlModel.conductance ∧
              physicalHallModel.fermiLevelLiesInGapAt
                  .occupied .source .selected .selected ∧
                ¬physicalHallModel.fermiLevelLiesInGapAt
                    .other .source .selected .selected ∧
                  physicalHallWithoutIndexContext.SelectedGappedBandSetupAt
                      physicalHallWithoutIndexModel ∧
                    ¬physicalHallWithoutIndexModel.integerHallIndexAt
                        1 .occupied .source .selected .selected ∧
                      physicalIndexWithoutHallModel.integerHallIndexAt
                          1 .occupied .source .selected .selected ∧
                        ¬physicalIndexWithoutHallModel.hallConductanceAt
                            .selected .source .selected .selected ∧
                          physicalHallContext.EstablishedGappedBandHallQuantizationAt
                              physicalHallModel ∧
                            physicalHallControlContext.EstablishedGappedBandHallQuantizationAt
                              physicalHallControlModel := by
  simp [physicalHallModel, physicalHallContext,
    physicalHallControlModel, physicalHallControlContext,
    physicalHallWithoutIndexModel, physicalHallWithoutIndexContext,
    physicalIndexWithoutHallModel, physicalIndexWithoutHallContext,
    GappedBandHallContext.SelectedGappedBandSetupAt,
    GappedBandHallContext.ModelSelectedGappedBandSetupAt,
    GappedBandHallContext.EstablishedGappedBandHallQuantizationAt,
    GappedBandHallContext.SelectedGappedBandHallSemanticsAt,
    GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
    GappedBandHallContext.calculationModel, GappedBandHallContext.modelAt]

/--
A completed quantization and its full shared route do not manufacture a
paper-local derivation. TKNN and Haldane therefore remain source-distinct even
when their selected shared responses coincide.
-/
theorem
    completed_quantization_and_route_without_source_derivation_have_no_source_structural_explanation :
    establishedContext.EstablishedGappedBandHallQuantizationAt
        establishedContext.calculationModel /\
      establishedContext.HallQuantizationRouteApplicableAt
          establishedContext.calculationModel /\
        ((establishedContext.toSourceStructuralExplanationContext
            establishedContext.calculationModel () (fun _ : Unit => False))
          |>.phenomenonObtains establishedContext.calculationModel
            (establishedContext.calculationModel
              |>.selectedIntegerNormalizedHallResponsePhenomenon)
            establishedContext.calculationModel.regime) /\
          ¬(establishedContext
            |>.SourceStructuralGappedBandHallQuantizationExplanationAt
              establishedContext.calculationModel ()
                (fun _ : Unit => False)) := by
  let model := establishedContext.calculationModel
  have outputs : model.SelectedIntegerNormalizedHallResponseAt :=
    establishedContext
      |>.applicable_route_establishes_selected_integer_normalized_hall_response
        completedQuantizationRoute
  have phenomenon :
      (establishedContext.toSourceStructuralExplanationContext
          model () (fun _ : Unit => False))
        |>.phenomenonObtains model
          model.selectedIntegerNormalizedHallResponsePhenomenon model.regime :=
    ⟨rfl, rfl, rfl, outputs⟩
  refine ⟨completedQuantization, completedQuantizationRoute, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

inductive TestTheory where
  | selected
deriving DecidableEq, Repr

inductive TestWorld where
  | selected
deriving DecidableEq, Repr

def rejectingInterpretation :
    GappedBandHallInterpretation
      TestTheory TestWorld TestDescription TestSystem TestBand Int
        TestConductance TestQuantum TestRegime where
  theoryUsesGappedBandHallModel := fun _ _ => False
  gappedBandHallModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

def allClaimsDeclaredTrue :
    GappedBandHallInterpretation
      TestTheory TestWorld TestDescription TestSystem TestBand Int
        TestConductance TestQuantum TestRegime where
  theoryUsesGappedBandHallModel := fun _ _ => True
  gappedBandHallModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allUnitClaimsDeclaredTrue :
    GappedBandHallInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesGappedBandHallModel := fun _ _ => True
  gappedBandHallModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_quantization_does_not_supply_theory_model_grounding :
    establishedContext.EstablishedGappedBandHallQuantizationAt
        establishedContext.calculationModel /\
      ¬establishedContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected
          establishedContext.calculationModel := by
  constructor
  · exact completedQuantization
  · intro grounding
    exact grounding.1.1.2.2

theorem theory_model_grounding_does_not_supply_quantization_route :
    setupWithoutIndex.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          setupWithoutIndex.calculationModel /\
      ¬setupWithoutIndex.HallQuantizationRouteApplicableAt
        setupWithoutIndex.calculationModel := by
  constructor
  · apply setupWithoutIndex.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue
    · exact a_gapped_band_setup_does_not_supply_an_integer_index.1
    · trivial
    · trivial
    · intro _ _
      trivial
    · intro _ _
      trivial
  · intro route
    exact route.2.1 route.1.2

theorem theory_and_world_claims_do_not_reconstruct_quantization_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim
          .selected setupWithoutIndex.calculationModel claim /\
        allClaimsDeclaredTrue.physicalClaim
          .selected setupWithoutIndex.calculationModel claim) /\
      ¬setupWithoutIndex.HallQuantizationRouteApplicableAt
        setupWithoutIndex.calculationModel := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · intro route
    exact route.2.1 route.1.2

def vacuousCalculationsWithoutSetup :
    GappedBandHallContext Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedBand := ()
  selectedIndex := ()
  selectedConductance := ()
  selectedConductanceQuantum := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => False
  noninteractingBandDescriptionAt := fun _ _ _ => False
  selectedOccupiedBandSectorAt := fun _ _ _ _ => False
  fermiLevelLiesInGapAt := fun _ _ _ _ => False
  selectedLinearResponseAt := fun _ _ _ => False
  integerHallIndexAt := fun _ _ _ _ _ => False
  hallConductanceAt := fun _ _ _ _ => False
  conductanceQuantumAt := fun _ _ => False
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => False

def vacuousCalculationsWithoutSetupModel :=
  vacuousCalculationsWithoutSetup.calculationModel

theorem implication_valued_hall_calculations_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationsWithoutSetup.IntegerHallIndexCalculationAt
        vacuousCalculationsWithoutSetupModel /\
      vacuousCalculationsWithoutSetup.HallTransportCalculationAt
          vacuousCalculationsWithoutSetupModel /\
        ¬vacuousCalculationsWithoutSetupModel.NonvacuousGappedBandHallQuantizationAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1

theorem absent_gapped_band_setup_cannot_supply_theory_model_grounding :
    ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
      allUnitClaimsDeclaredTrue () ()
        vacuousCalculationsWithoutSetupModel := by
  intro grounding
  have setup :=
    vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact setup.2.1

/-!
The direct witness below is deliberately finite. Every selected Bool datum and
every route-used relation is true exactly at one gapped-band Hall model, so
mutating any retained field breaks the realized quantization route itself.
-/

def directHallContext :
    GappedBandHallContext Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedBand := false
  selectedIndex := false
  selectedConductance := false
  selectedConductanceQuantum := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  periodicTwoDimensionalBandSystemAt :=
    fun description system regime =>
      description = false ∧ system = false ∧ regime = false
  noninteractingBandDescriptionAt :=
    fun description system regime =>
      description = false ∧ system = false ∧ regime = false
  selectedOccupiedBandSectorAt :=
    fun band description system regime =>
      band = false ∧ description = false ∧ system = false ∧ regime = false
  fermiLevelLiesInGapAt :=
    fun band description system regime =>
      band = false ∧ description = false ∧ system = false ∧ regime = false
  selectedLinearResponseAt :=
    fun description system regime =>
      description = false ∧ system = false ∧ regime = false
  integerHallIndexAt :=
    fun index band description system regime =>
      index = false ∧ band = false ∧ description = false ∧
        system = false ∧ regime = false
  hallConductanceAt :=
    fun conductance description system regime =>
      conductance = false ∧ description = false ∧ system = false ∧
        regime = false
  conductanceQuantumAt :=
    fun quantum regime => quantum = false ∧ regime = false
  conductanceEqualsIndexQuantumAt :=
    fun conductance index quantum regime =>
      conductance = false ∧ index = false ∧ quantum = false ∧
        regime = false

def directHallModel :=
  directHallContext.calculationModel

theorem direct_hall_model_realizes_nonvacuous_gapped_band_quantization :
    directHallModel.NonvacuousGappedBandHallQuantizationAt := by
  simp [GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
    directHallModel, directHallContext, calculationModel, modelAt]

inductive DirectGappedBandHallIndex where
  | description
  | system
  | band
  | hallIndex
  | conductance
  | conductanceQuantum
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectGappedBandHallIndex
    (index : DirectGappedBandHallIndex) :
    GappedBandHallModel Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directHallModel with description := true }
  | .system => { directHallModel with system := true }
  | .band => { directHallModel with band := true }
  | .hallIndex => { directHallModel with index := true }
  | .conductance => { directHallModel with conductance := true }
  | .conductanceQuantum =>
      { directHallModel with conductanceQuantum := true }
  | .regime => { directHallModel with regime := true }

inductive DirectGappedBandHallRelation where
  | validity
  | periodicSystem
  | noninteractingDescription
  | occupiedSector
  | fermiGap
  | linearResponse
  | integerHallIndex
  | hallConductance
  | conductanceQuantum
  | normalization
deriving DecidableEq, Repr

def modelWithChangedDirectGappedBandHallRelation
    (relation : DirectGappedBandHallRelation) :
    GappedBandHallModel Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directHallModel with
          validity := { validAt := fun _ _ => False } }
  | .periodicSystem =>
      { directHallModel with
          periodicTwoDimensionalBandSystemAt := fun _ _ _ => False }
  | .noninteractingDescription =>
      { directHallModel with
          noninteractingBandDescriptionAt := fun _ _ _ => False }
  | .occupiedSector =>
      { directHallModel with
          selectedOccupiedBandSectorAt := fun _ _ _ _ => False }
  | .fermiGap =>
      { directHallModel with
          fermiLevelLiesInGapAt := fun _ _ _ _ => False }
  | .linearResponse =>
      { directHallModel with
          selectedLinearResponseAt := fun _ _ _ => False }
  | .integerHallIndex =>
      { directHallModel with
          integerHallIndexAt := fun _ _ _ _ _ => False }
  | .hallConductance =>
      { directHallModel with
          hallConductanceAt := fun _ _ _ _ => False }
  | .conductanceQuantum =>
      { directHallModel with
          conductanceQuantumAt := fun _ _ => False }
  | .normalization =>
      { directHallModel with
          conductanceEqualsIndexQuantumAt := fun _ _ _ _ => False }

theorem all_seven_gapped_band_hall_indices_change_direct_quantization_semantics :
    directHallModel.NonvacuousGappedBandHallQuantizationAt /\
      forall index,
        ¬(modelWithChangedDirectGappedBandHallIndex index
          |>.NonvacuousGappedBandHallQuantizationAt) := by
  constructor
  · exact direct_hall_model_realizes_nonvacuous_gapped_band_quantization
  · intro index
    cases index <;>
      simp [modelWithChangedDirectGappedBandHallIndex,
        GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
        directHallModel, directHallContext, calculationModel, modelAt]

theorem all_ten_gapped_band_hall_relations_change_direct_quantization_semantics :
    directHallModel.NonvacuousGappedBandHallQuantizationAt /\
      forall relation,
        ¬(modelWithChangedDirectGappedBandHallRelation relation
          |>.NonvacuousGappedBandHallQuantizationAt) := by
  constructor
  · exact direct_hall_model_realizes_nonvacuous_gapped_band_quantization
  · intro relation
    cases relation <;>
      simp [modelWithChangedDirectGappedBandHallRelation,
        GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
        directHallModel, directHallContext, calculationModel, modelAt]

def retainedContext :
    GappedBandHallContext
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime where
  selectedDescription := .source
  selectedSystem := .selected
  selectedBand := .occupied
  selectedIndex := 1
  selectedConductance := .selected
  selectedConductanceQuantum := .selected
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  periodicTwoDimensionalBandSystemAt := fun _ _ _ => True
  noninteractingBandDescriptionAt := fun _ _ _ => True
  selectedOccupiedBandSectorAt := fun _ _ _ _ => True
  fermiLevelLiesInGapAt := fun _ _ _ _ => True
  selectedLinearResponseAt := fun _ _ _ => True
  integerHallIndexAt := fun _ _ _ _ _ => True
  hallConductanceAt := fun _ _ _ _ => True
  conductanceQuantumAt := fun _ _ => True
  conductanceEqualsIndexQuantumAt := fun _ _ _ _ => True

def retainedModel := retainedContext.calculationModel

def changedDescriptionModel :=
  { retainedModel with description := TestDescription.target }

def changedSystemModel :=
  { retainedModel with system := TestSystem.other }

def changedBandModel :=
  { retainedModel with band := TestBand.other }

def changedIndexModel :=
  { retainedModel with index := 2 }

def changedConductanceModel :=
  { retainedModel with conductance := TestConductance.other }

def changedQuantumModel :=
  { retainedModel with conductanceQuantum := TestQuantum.other }

def changedRegimeModel :=
  { retainedModel with regime := TestRegime.other }

def changedValidityModel :=
  { retainedModel with validity := { validAt := fun _ _ => False } }

def changedPeriodicSystemModel :=
  { retainedModel with
      periodicTwoDimensionalBandSystemAt := fun _ _ _ => False }

def changedNoninteractingDescriptionModel :=
  { retainedModel with
      noninteractingBandDescriptionAt := fun _ _ _ => False }

def changedOccupiedSectorModel :=
  { retainedModel with
      selectedOccupiedBandSectorAt := fun _ _ _ _ => False }

def changedGapModel :=
  { retainedModel with fermiLevelLiesInGapAt := fun _ _ _ _ => False }

def changedLinearResponseModel :=
  { retainedModel with selectedLinearResponseAt := fun _ _ _ => False }

def changedIntegerIndexRelationModel :=
  { retainedModel with integerHallIndexAt := fun _ _ _ _ _ => False }

def changedHallConductanceRelationModel :=
  { retainedModel with hallConductanceAt := fun _ _ _ _ => False }

def changedConductanceQuantumRelationModel :=
  { retainedModel with conductanceQuantumAt := fun _ _ => False }

def changedNormalizationRelationModel :=
  { retainedModel with
      conductanceEqualsIndexQuantumAt := fun _ _ _ _ => False }

theorem selected_gapped_band_hall_indices_and_relations_are_not_semantically_inert :
    retainedContext.SelectedGappedBandHallSemanticsAt retainedModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedDescriptionModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedSystemModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedBandModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedIndexModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedConductanceModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedQuantumModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedRegimeModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedValidityModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedPeriodicSystemModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedNoninteractingDescriptionModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedOccupiedSectorModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt changedGapModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedLinearResponseModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedIntegerIndexRelationModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedHallConductanceRelationModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedConductanceQuantumRelationModel /\
      ¬retainedContext.SelectedGappedBandHallSemanticsAt
          changedNormalizationRelationModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg GappedBandHallModel.description selected
    cases changed
  · intro selected
    have changed := congrArg GappedBandHallModel.system selected
    cases changed
  · intro selected
    have changed := congrArg GappedBandHallModel.band selected
    cases changed
  · intro selected
    have changed := congrArg GappedBandHallModel.index selected
    exact (by decide : (2 : Int) ≠ 1) changed
  · intro selected
    have changed := congrArg GappedBandHallModel.conductance selected
    cases changed
  · intro selected
    have changed := congrArg GappedBandHallModel.conductanceQuantum selected
    cases changed
  · intro selected
    have changed := congrArg GappedBandHallModel.regime selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.validity.validAt .source .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.periodicTwoDimensionalBandSystemAt
        .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.noninteractingBandDescriptionAt
        .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.selectedOccupiedBandSectorAt
        .occupied .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.fermiLevelLiesInGapAt
        .occupied .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.selectedLinearResponseAt
        .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.integerHallIndexAt
        1 .occupied .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.hallConductanceAt
        .selected .source .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.conductanceQuantumAt .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.conductanceEqualsIndexQuantumAt
        .selected 1 .selected .selected) selected
    change False = True at changed
    exact Eq.mpr changed trivial

inductive PhysicalGappedHallSource where
  | thoulessKohmotoNightingaleDenNijs1982
  | haldane1988
deriving DecidableEq

inductive PhysicalGappedHallSystem where
  | uniformMagneticPeriodicElectronGas
  | spinlessZeroNetFluxHoneycomb
  | spinfulZeroNetFluxHoneycomb
  | interactingOrDisorderedComparison
deriving DecidableEq

inductive PhysicalGappedHallFluxGeometry where
  | rationalUniformMagneticFlux
  | locallyAlternatingZeroNetFlux
  | timeReversalInvariantZeroFlux
  | weakAuxiliaryProbeField
deriving DecidableEq

inductive PhysicalGappedHallDerivation where
  | magneticBlochKuboBoundaryPhaseWinding
  | oppositeDiracMassZeroModeStreda
  | sameMassTimeReversalReference
  | latticeUltravioletAnomalyCompletion
deriving DecidableEq

inductive PhysicalGappedHallEvidence where
  | rationalMagneticBlochBoundaryConditions
  | kuboVelocityDerivativeIdentity
  | magneticMomentumBoundaryPhaseWinding
  | harperDiophantineGapEquation
  | unprovedMagneticGapInterpolationBelief
  | honeycombComplexSecondNeighborHopping
  | printedOppositeCornerMassFormula
  | weakProbeDiracZeroModeFlow
  | stredaDensityDerivative
  | highEnergyLatticeHalfContribution
  | spinDegeneracyAndZeemanOverlap
deriving DecidableEq

inductive PhysicalGappedHallScopeClaim where
  | sourceQualifiedIntegerBandHallResponse
  | tknnInterpolationGapNeverCloses
  | tknnEqualFractionalHallContributionPerSubband
  | tknnPeriodicOneBodyProofCoversArbitraryInteractions
  | tknnLinearResponseExcludesStrongFieldTunneling
  | haldaneZeroNetFluxImpliesTimeReversalSymmetry
  | haldaneQuantumHallResponseNeedsUniformBackgroundField
  | haldaneSingleContinuumConeFixesAbsoluteHalfIntegerHallValue
  | haldaneSpinDegeneracyPreventsZeemanMetal
  | haldaneTimeReversalInvariantSpinOrbitAlreadyProducesAnomaly
  | eitherPaperEstablishesFractionalInteractingHallPlateaus
deriving DecidableEq

/--
Values and scope flags from the original magnetic-Bloch and zero-net-flux
honeycomb calculations. The shared Hall model is retained separately from
the paper-specific mechanism, exact source formulas, and overclaim controls.
-/
structure PhysicalSourceGappedHallReadout where
  source : PhysicalGappedHallSource
  system : PhysicalGappedHallSystem
  fluxGeometry : PhysicalGappedHallFluxGeometry
  comparisonFluxGeometry : PhysicalGappedHallFluxGeometry
  derivation : PhysicalGappedHallDerivation
  selectedEvidence : PhysicalGappedHallEvidence
  comparisonEvidence : PhysicalGappedHallEvidence
  model :
    GappedBandHallModel
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime
  uniformBackgroundMagneticFieldValue : Real
  localFluxAValue : Real
  localFluxBValue : Real
  netUnitCellFluxValue : Real
  rationalFluxNumeratorValue : Nat
  rationalFluxDenominatorValue : Nat
  magneticSubbandCountValue : Nat
  selectedGapIndexValue : Nat
  diophantineSCoefficientValue : Int
  diophantineTCoefficientValue : Int
  occupiedLandauLevelNumberValue : Nat
  magneticBoundaryPhaseWindingValue : Int
  curvatureIntegralValue : Real
  kuboResponseResidualValue : Real
  selectedHallIndexValue : Int
  conductanceQuantumValue : Real
  hallConductanceValue : Real
  firstSubbandConductanceValue : Real
  secondSubbandConductanceValue : Real
  thirdSubbandConductanceValue : Real
  bandGapValue : Real
  minimumInterpolationGapValue : Real
  initialInterpolationIndexValue : Int
  finalInterpolationIndexValue : Int
  weakElectricFieldValue : Real
  strongElectricFieldValue : Real
  tunnelingThresholdValue : Real
  strongFieldTunnelingRateValue : Real
  selectedInteractionStrengthValue : Real
  selectedDisorderStrengthValue : Real
  comparisonInteractionStrengthValue : Real
  comparisonDisorderStrengthValue : Real
  nearestNeighborHoppingValue : Real
  secondNeighborHoppingValue : Real
  secondNeighborPhaseValue : Real
  staggeredSublatticeEnergyValue : Real
  chiralCornerMassShiftValue : Real
  positiveCornerMassValue : Real
  negativeCornerMassValue : Real
  positiveCornerMassSignValue : Int
  negativeCornerMassSignValue : Int
  probeMagneticFieldValue : Real
  electronChargeValue : Real
  planckConstantValue : Real
  inducedNumberDensityDifferenceValue : Real
  inducedChargeDensityDifferenceValue : Real
  numberDensityDerivativeValue : Real
  densityDerivativeValue : Real
  continuumSingleConeContributionValue : Real
  latticeHighEnergyContributionValue : Real
  latticeCompletionResidualValue : Real
  spinMultiplicityValue : Nat
  doubledHallIndexValue : Int
  zeemanShiftValue : Real
  generalizedMagneticBlochBoundaryConditionsRetained : Bool
  kuboVelocityDerivativeIdentityRetained : Bool
  boundaryPhasePatchingRetained : Bool
  harperDifferenceEquationRetained : Bool
  authorsBelieveInterpolationGapPreserved : Bool
  interpolationGapPreservationProved : Bool
  irrationalFluxGapPersistenceAssumed : Bool
  allIrrationalFluxGapsEstablished : Bool
  periodicLocalFluxBreaksTimeReversal : Bool
  periodicVectorPotentialExists : Bool
  independentCornerDiracHamiltoniansRetained : Bool
  pairedNonzeroLandauLevelsRetained : Bool
  zeroModeDependsOnCornerMassSign : Bool
  stredaDensityRelationRetained : Bool
  berryCurvatureDerivationPerformed : Bool
  continuumDiracSeaHasNoLowerBound : Bool
  absoluteSingleConeHallValueAmbiguous : Bool
  fullLatticeHallValueIntegral : Bool
  undoubledCriticalConeRetained : Bool
  spinfulMetallicOverlapOccurs : Bool
  spinfulHallGapProtected : Bool
  microscopicHoneycombRealizationEstablished : Bool
  arbitraryDisorderPlateauEstablished : Bool
  interactingFractionalHallPlateauEstablished : Bool

def PhysicalTKNNMagneticBlochBoundaryWindingAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.source = .thoulessKohmotoNightingaleDenNijs1982 ∧
    readout.system = .uniformMagneticPeriodicElectronGas ∧
      readout.fluxGeometry = .rationalUniformMagneticFlux ∧
        readout.derivation = .magneticBlochKuboBoundaryPhaseWinding ∧
          readout.model.NonvacuousGappedBandHallQuantizationAt ∧
            0 < readout.uniformBackgroundMagneticFieldValue ∧
              0 < readout.rationalFluxNumeratorValue ∧
                0 < readout.rationalFluxDenominatorValue ∧
                  Nat.Coprime readout.rationalFluxNumeratorValue
                    readout.rationalFluxDenominatorValue ∧
                    readout.generalizedMagneticBlochBoundaryConditionsRetained =
                      true ∧
                      readout.kuboVelocityDerivativeIdentityRetained = true ∧
                        readout.boundaryPhasePatchingRetained = true ∧
                          readout.kuboResponseResidualValue = 0 ∧
                            readout.curvatureIntegralValue =
                              (readout.magneticBoundaryPhaseWindingValue : Real) ∧
                              readout.magneticBoundaryPhaseWindingValue =
                                readout.selectedHallIndexValue ∧
                                readout.hallConductanceValue =
                                  readout.conductanceQuantumValue *
                                    (readout.selectedHallIndexValue : Real)

def PhysicalTKNNDiophantineSubbandFormulaAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.harperDifferenceEquationRetained = true ∧
    (readout.selectedGapIndexValue : Int) =
      readout.diophantineSCoefficientValue *
          (readout.rationalFluxDenominatorValue : Int) +
        readout.diophantineTCoefficientValue *
          (readout.rationalFluxNumeratorValue : Int) ∧
      2 * Int.natAbs readout.diophantineSCoefficientValue <
        readout.rationalFluxNumeratorValue ∧
        readout.magneticSubbandCountValue =
          readout.rationalFluxNumeratorValue ∧
          readout.selectedHallIndexValue =
            readout.diophantineTCoefficientValue +
              (readout.occupiedLandauLevelNumberValue : Int) - 1 ∧
            readout.hallConductanceValue =
              readout.firstSubbandConductanceValue +
                readout.secondSubbandConductanceValue +
                  readout.thirdSubbandConductanceValue ∧
              readout.firstSubbandConductanceValue ≠
                readout.hallConductanceValue /
                  (readout.magneticSubbandCountValue : Real)

def PhysicalTKNNConditionalGapAndLinearScopeAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  0 < readout.bandGapValue ∧
    readout.authorsBelieveInterpolationGapPreserved = true ∧
      readout.interpolationGapPreservationProved = false ∧
        (0 < readout.minimumInterpolationGapValue →
          readout.finalInterpolationIndexValue =
            readout.initialInterpolationIndexValue) ∧
          0 < readout.weakElectricFieldValue ∧
            readout.weakElectricFieldValue < readout.tunnelingThresholdValue ∧
              readout.tunnelingThresholdValue <
                readout.strongElectricFieldValue ∧
                0 < readout.strongFieldTunnelingRateValue ∧
                  readout.selectedInteractionStrengthValue = 0 ∧
                    readout.selectedDisorderStrengthValue = 0 ∧
                      0 < readout.comparisonInteractionStrengthValue ∧
                        0 < readout.comparisonDisorderStrengthValue ∧
                          readout.irrationalFluxGapPersistenceAssumed = true ∧
                            readout.allIrrationalFluxGapsEstablished = false

def PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.source = .haldane1988 ∧
    readout.system = .spinlessZeroNetFluxHoneycomb ∧
      readout.fluxGeometry = .locallyAlternatingZeroNetFlux ∧
        readout.derivation = .oppositeDiracMassZeroModeStreda ∧
          readout.model.NonvacuousGappedBandHallQuantizationAt ∧
            readout.localFluxAValue + readout.localFluxBValue =
              readout.netUnitCellFluxValue ∧
              readout.netUnitCellFluxValue = 0 ∧
                readout.uniformBackgroundMagneticFieldValue = 0 ∧
                  readout.localFluxAValue ≠ 0 ∧
                    readout.periodicLocalFluxBreaksTimeReversal = true ∧
                      readout.periodicVectorPotentialExists = true ∧
                        |readout.secondNeighborHoppingValue /
                            readout.nearestNeighborHoppingValue| <
                          (1 / 3 : Real) ∧
                          readout.chiralCornerMassShiftValue =
                            3 * Real.sqrt 3 *
                              readout.secondNeighborHoppingValue *
                                Real.sin readout.secondNeighborPhaseValue ∧
                            readout.positiveCornerMassValue =
                              readout.staggeredSublatticeEnergyValue -
                                readout.chiralCornerMassShiftValue ∧
                              readout.negativeCornerMassValue =
                                readout.staggeredSublatticeEnergyValue +
                                  readout.chiralCornerMassShiftValue ∧
                                readout.positiveCornerMassValue *
                                    readout.negativeCornerMassValue < 0 ∧
                                  readout.positiveCornerMassSignValue = -1 ∧
                                    readout.negativeCornerMassSignValue = 1 ∧
                                      2 * readout.selectedHallIndexValue =
                                        readout.negativeCornerMassSignValue -
                                          readout.positiveCornerMassSignValue ∧
                                        readout.bandGapValue =
                                          readout.negativeCornerMassValue -
                                            readout.positiveCornerMassValue ∧
                                          0 < readout.bandGapValue

def PhysicalHaldaneWeakProbeStredaTransportAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  0 < readout.probeMagneticFieldValue ∧
    readout.probeMagneticFieldValue ≠
      readout.uniformBackgroundMagneticFieldValue ∧
      0 < readout.planckConstantValue ∧
        readout.independentCornerDiracHamiltoniansRetained = true ∧
          readout.pairedNonzeroLandauLevelsRetained = true ∧
            readout.zeroModeDependsOnCornerMassSign = true ∧
              readout.stredaDensityRelationRetained = true ∧
                readout.berryCurvatureDerivationPerformed = false ∧
                  readout.inducedNumberDensityDifferenceValue =
                    readout.electronChargeValue *
                      readout.probeMagneticFieldValue /
                        readout.planckConstantValue ∧
                    readout.inducedChargeDensityDifferenceValue =
                        readout.electronChargeValue *
                          readout.inducedNumberDensityDifferenceValue ∧
                      readout.inducedChargeDensityDifferenceValue =
                          readout.electronChargeValue ^ 2 *
                            readout.probeMagneticFieldValue /
                              readout.planckConstantValue ∧
                        readout.numberDensityDerivativeValue =
                          readout.electronChargeValue *
                            (1 / readout.planckConstantValue) ∧
                          readout.densityDerivativeValue =
                              readout.electronChargeValue *
                                readout.numberDensityDerivativeValue ∧
                            readout.densityDerivativeValue =
                                readout.electronChargeValue ^ 2 /
                                  readout.planckConstantValue ∧
                              readout.conductanceQuantumValue =
                                  readout.electronChargeValue ^ 2 /
                                    readout.planckConstantValue ∧
                                readout.hallConductanceValue =
                                    readout.densityDerivativeValue ∧
                                  readout.hallConductanceValue =
                                    (readout.selectedHallIndexValue : Real) *
                                      readout.conductanceQuantumValue

def PhysicalHaldaneContinuumLatticeCompletionAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.continuumDiracSeaHasNoLowerBound = true ∧
    readout.absoluteSingleConeHallValueAmbiguous = true ∧
      2 * readout.continuumSingleConeContributionValue = 1 ∧
        2 * readout.latticeHighEnergyContributionValue = 1 ∧
          readout.latticeCompletionResidualValue = 0 ∧
            readout.hallConductanceValue =
              readout.conductanceQuantumValue *
                (readout.continuumSingleConeContributionValue +
                  readout.latticeHighEnergyContributionValue +
                    readout.latticeCompletionResidualValue) ∧
              readout.fullLatticeHallValueIntegral = true

def PhysicalHaldaneSameMassTrivialPhaseAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.source = .haldane1988 ∧
    0 < readout.bandGapValue ∧
      readout.periodicLocalFluxBreaksTimeReversal = false ∧
        readout.chiralCornerMassShiftValue = 0 ∧
          0 < readout.positiveCornerMassValue ∧
            readout.positiveCornerMassValue =
              readout.negativeCornerMassValue ∧
              readout.selectedHallIndexValue = 0 ∧
                readout.hallConductanceValue = 0

def PhysicalHaldaneCriticalUndoubledConeAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.source = .haldane1988 ∧
    readout.positiveCornerMassValue = 0 ∧
      0 < readout.negativeCornerMassValue ∧
        readout.bandGapValue = 0 ∧
          readout.undoubledCriticalConeRetained = true

def PhysicalHaldaneSpinDoubledProtectedResponseAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.spinMultiplicityValue = 2 ∧
    0 ≤ readout.zeemanShiftValue ∧
      readout.zeemanShiftValue < readout.bandGapValue ∧
        readout.doubledHallIndexValue =
          (readout.spinMultiplicityValue : Int) *
            readout.selectedHallIndexValue ∧
          readout.spinfulHallGapProtected = true ∧
            readout.spinfulMetallicOverlapOccurs = false

def PhysicalHaldaneSpinfulZeemanMetalAt
    (readout : PhysicalSourceGappedHallReadout) : Prop :=
  readout.spinMultiplicityValue = 2 ∧
    0 < readout.bandGapValue ∧
      readout.bandGapValue < readout.zeemanShiftValue ∧
        readout.spinfulMetallicOverlapOccurs = true ∧
          readout.spinfulHallGapProtected = false

noncomputable def physicalTKNN1982MagneticBlochReadout :
    PhysicalSourceGappedHallReadout where
  source := .thoulessKohmotoNightingaleDenNijs1982
  system := .uniformMagneticPeriodicElectronGas
  fluxGeometry := .rationalUniformMagneticFlux
  comparisonFluxGeometry := .weakAuxiliaryProbeField
  derivation := .magneticBlochKuboBoundaryPhaseWinding
  selectedEvidence := .magneticMomentumBoundaryPhaseWinding
  comparisonEvidence := .harperDiophantineGapEquation
  model := physicalHallModel
  uniformBackgroundMagneticFieldValue := 1
  localFluxAValue := 1
  localFluxBValue := 0
  netUnitCellFluxValue := 1
  rationalFluxNumeratorValue := 3
  rationalFluxDenominatorValue := 1
  magneticSubbandCountValue := 3
  selectedGapIndexValue := 3
  diophantineSCoefficientValue := 0
  diophantineTCoefficientValue := 1
  occupiedLandauLevelNumberValue := 1
  magneticBoundaryPhaseWindingValue := 1
  curvatureIntegralValue := 1
  kuboResponseResidualValue := 0
  selectedHallIndexValue := 1
  conductanceQuantumValue := 1
  hallConductanceValue := 1
  firstSubbandConductanceValue := 0
  secondSubbandConductanceValue := 1
  thirdSubbandConductanceValue := 0
  bandGapValue := 1
  minimumInterpolationGapValue := 1
  initialInterpolationIndexValue := 1
  finalInterpolationIndexValue := 1
  weakElectricFieldValue := 1 / 4
  strongElectricFieldValue := 2
  tunnelingThresholdValue := 1
  strongFieldTunnelingRateValue := 1
  selectedInteractionStrengthValue := 0
  selectedDisorderStrengthValue := 0
  comparisonInteractionStrengthValue := 1
  comparisonDisorderStrengthValue := 1
  nearestNeighborHoppingValue := 0
  secondNeighborHoppingValue := 0
  secondNeighborPhaseValue := 0
  staggeredSublatticeEnergyValue := 0
  chiralCornerMassShiftValue := 0
  positiveCornerMassValue := 0
  negativeCornerMassValue := 0
  positiveCornerMassSignValue := 0
  negativeCornerMassSignValue := 0
  probeMagneticFieldValue := 0
  electronChargeValue := 1
  planckConstantValue := 1
  inducedNumberDensityDifferenceValue := 0
  inducedChargeDensityDifferenceValue := 0
  numberDensityDerivativeValue := 0
  densityDerivativeValue := 0
  continuumSingleConeContributionValue := 0
  latticeHighEnergyContributionValue := 0
  latticeCompletionResidualValue := 0
  spinMultiplicityValue := 1
  doubledHallIndexValue := 0
  zeemanShiftValue := 0
  generalizedMagneticBlochBoundaryConditionsRetained := true
  kuboVelocityDerivativeIdentityRetained := true
  boundaryPhasePatchingRetained := true
  harperDifferenceEquationRetained := true
  authorsBelieveInterpolationGapPreserved := true
  interpolationGapPreservationProved := false
  irrationalFluxGapPersistenceAssumed := true
  allIrrationalFluxGapsEstablished := false
  periodicLocalFluxBreaksTimeReversal := false
  periodicVectorPotentialExists := false
  independentCornerDiracHamiltoniansRetained := false
  pairedNonzeroLandauLevelsRetained := false
  zeroModeDependsOnCornerMassSign := false
  stredaDensityRelationRetained := false
  berryCurvatureDerivationPerformed := false
  continuumDiracSeaHasNoLowerBound := false
  absoluteSingleConeHallValueAmbiguous := false
  fullLatticeHallValueIntegral := false
  undoubledCriticalConeRetained := false
  spinfulMetallicOverlapOccurs := false
  spinfulHallGapProtected := false
  microscopicHoneycombRealizationEstablished := false
  arbitraryDisorderPlateauEstablished := false
  interactingFractionalHallPlateauEstablished := false

noncomputable def physicalHaldane1988ZeroFluxReadout :
    PhysicalSourceGappedHallReadout where
  source := .haldane1988
  system := .spinlessZeroNetFluxHoneycomb
  fluxGeometry := .locallyAlternatingZeroNetFlux
  comparisonFluxGeometry := .weakAuxiliaryProbeField
  derivation := .oppositeDiracMassZeroModeStreda
  selectedEvidence := .printedOppositeCornerMassFormula
  comparisonEvidence := .stredaDensityDerivative
  model := physicalHallModel
  uniformBackgroundMagneticFieldValue := 0
  localFluxAValue := 1
  localFluxBValue := -1
  netUnitCellFluxValue := 0
  rationalFluxNumeratorValue := 0
  rationalFluxDenominatorValue := 1
  magneticSubbandCountValue := 0
  selectedGapIndexValue := 0
  diophantineSCoefficientValue := 0
  diophantineTCoefficientValue := 0
  occupiedLandauLevelNumberValue := 0
  magneticBoundaryPhaseWindingValue := 0
  curvatureIntegralValue := 0
  kuboResponseResidualValue := 0
  selectedHallIndexValue := 1
  conductanceQuantumValue := 4
  hallConductanceValue := 4
  firstSubbandConductanceValue := 0
  secondSubbandConductanceValue := 0
  thirdSubbandConductanceValue := 0
  bandGapValue := 6 * Real.sqrt 3
  minimumInterpolationGapValue := 0
  initialInterpolationIndexValue := 0
  finalInterpolationIndexValue := 0
  weakElectricFieldValue := 0
  strongElectricFieldValue := 0
  tunnelingThresholdValue := 0
  strongFieldTunnelingRateValue := 0
  selectedInteractionStrengthValue := 0
  selectedDisorderStrengthValue := 0
  comparisonInteractionStrengthValue := 1
  comparisonDisorderStrengthValue := 1
  nearestNeighborHoppingValue := 4
  secondNeighborHoppingValue := 1
  secondNeighborPhaseValue := Real.pi / 2
  staggeredSublatticeEnergyValue := 0
  chiralCornerMassShiftValue := 3 * Real.sqrt 3
  positiveCornerMassValue := -(3 * Real.sqrt 3)
  negativeCornerMassValue := 3 * Real.sqrt 3
  positiveCornerMassSignValue := -1
  negativeCornerMassSignValue := 1
  probeMagneticFieldValue := 1 / 4
  electronChargeValue := 2
  planckConstantValue := 1
  inducedNumberDensityDifferenceValue := 1 / 2
  inducedChargeDensityDifferenceValue := 1
  numberDensityDerivativeValue := 2
  densityDerivativeValue := 4
  continuumSingleConeContributionValue := 1 / 2
  latticeHighEnergyContributionValue := 1 / 2
  latticeCompletionResidualValue := 0
  spinMultiplicityValue := 1
  doubledHallIndexValue := 2
  zeemanShiftValue := 0
  generalizedMagneticBlochBoundaryConditionsRetained := false
  kuboVelocityDerivativeIdentityRetained := false
  boundaryPhasePatchingRetained := false
  harperDifferenceEquationRetained := false
  authorsBelieveInterpolationGapPreserved := false
  interpolationGapPreservationProved := false
  irrationalFluxGapPersistenceAssumed := false
  allIrrationalFluxGapsEstablished := false
  periodicLocalFluxBreaksTimeReversal := true
  periodicVectorPotentialExists := true
  independentCornerDiracHamiltoniansRetained := true
  pairedNonzeroLandauLevelsRetained := true
  zeroModeDependsOnCornerMassSign := true
  stredaDensityRelationRetained := true
  berryCurvatureDerivationPerformed := false
  continuumDiracSeaHasNoLowerBound := true
  absoluteSingleConeHallValueAmbiguous := true
  fullLatticeHallValueIntegral := true
  undoubledCriticalConeRetained := false
  spinfulMetallicOverlapOccurs := false
  spinfulHallGapProtected := false
  microscopicHoneycombRealizationEstablished := false
  arbitraryDisorderPlateauEstablished := false
  interactingFractionalHallPlateauEstablished := false

theorem physical_tknn_magnetic_bloch_boundary_winding_is_nonvacuous :
    PhysicalTKNNMagneticBlochBoundaryWindingAt
      physicalTKNN1982MagneticBlochReadout := by
  simp [PhysicalTKNNMagneticBlochBoundaryWindingAt,
    physicalTKNN1982MagneticBlochReadout, physicalHallModel,
    physicalHallContext, GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
    GappedBandHallContext.calculationModel, GappedBandHallContext.modelAt]

theorem physical_tknn_original_diophantine_subband_formula_is_nonvacuous :
    PhysicalTKNNDiophantineSubbandFormulaAt
      physicalTKNN1982MagneticBlochReadout := by
  norm_num [PhysicalTKNNDiophantineSubbandFormulaAt,
    physicalTKNN1982MagneticBlochReadout]

theorem physical_tknn_conditional_gap_and_linear_response_scope_is_nonvacuous :
    PhysicalTKNNConditionalGapAndLinearScopeAt
      physicalTKNN1982MagneticBlochReadout := by
  norm_num [PhysicalTKNNConditionalGapAndLinearScopeAt,
    physicalTKNN1982MagneticBlochReadout]

theorem physical_haldane_corner_square_root_is_positive :
    0 < Real.sqrt 3 :=
  Real.sqrt_pos.2 (by norm_num)

theorem physical_haldane_zero_flux_honeycomb_mass_formula_is_nonvacuous :
    PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
      physicalHaldane1988ZeroFluxReadout := by
  have squareRootPositive := physical_haldane_corner_square_root_is_positive
  norm_num [PhysicalHaldaneZeroFluxHoneycombMassFormulaAt,
    physicalHaldane1988ZeroFluxReadout, physicalHallModel,
    physicalHallContext,
    GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
    GappedBandHallContext.calculationModel, GappedBandHallContext.modelAt,
    Real.sin_pi_div_two, squareRootPositive]
  all_goals nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3)]

theorem physical_haldane_weak_probe_streda_transport_is_nonvacuous :
    PhysicalHaldaneWeakProbeStredaTransportAt
      physicalHaldane1988ZeroFluxReadout := by
  norm_num [PhysicalHaldaneWeakProbeStredaTransportAt,
    physicalHaldane1988ZeroFluxReadout]
  rfl

theorem physical_haldane_continuum_lattice_completion_is_nonvacuous :
    PhysicalHaldaneContinuumLatticeCompletionAt
      physicalHaldane1988ZeroFluxReadout := by
  dsimp [PhysicalHaldaneContinuumLatticeCompletionAt,
    physicalHaldane1988ZeroFluxReadout]
  norm_num

noncomputable def physicalTKNNZeroUniformFluxControl :=
  { physicalTKNN1982MagneticBlochReadout with
    uniformBackgroundMagneticFieldValue := 0 }

noncomputable def physicalTKNNMissingMagneticBlochBoundaryControl :=
  { physicalTKNN1982MagneticBlochReadout with
    generalizedMagneticBlochBoundaryConditionsRetained := false }

noncomputable def physicalTKNNMissingKuboIdentityControl :=
  { physicalTKNN1982MagneticBlochReadout with
    kuboVelocityDerivativeIdentityRetained := false }

noncomputable def physicalTKNNMissingBoundaryPhasePatchingControl :=
  { physicalTKNN1982MagneticBlochReadout with
    boundaryPhasePatchingRetained := false }

noncomputable def physicalTKNNWrongDiophantineGapControl :=
  { physicalTKNN1982MagneticBlochReadout with
    selectedGapIndexValue := 2 }

noncomputable def physicalTKNNEvenFluxMissingGapControl :=
  { physicalTKNN1982MagneticBlochReadout with
    rationalFluxNumeratorValue := 2
    selectedGapIndexValue := 1
    diophantineSCoefficientValue := 1
    diophantineTCoefficientValue := 0 }

noncomputable def physicalTKNNEqualFractionalSubbandControl :=
  { physicalTKNN1982MagneticBlochReadout with
    firstSubbandConductanceValue := 1 / 3
    secondSubbandConductanceValue := 1 / 3
    thirdSubbandConductanceValue := 1 / 3 }

noncomputable def physicalTKNNBelievedInterpolationGapClosureControl :=
  { physicalTKNN1982MagneticBlochReadout with
    minimumInterpolationGapValue := 0
    finalInterpolationIndexValue := 2 }

noncomputable def physicalTKNNClaimedGapNonclosureProofControl :=
  { physicalTKNN1982MagneticBlochReadout with
    interpolationGapPreservationProved := true }

noncomputable def physicalTKNNNoStrongFieldTunnelingControl :=
  { physicalTKNN1982MagneticBlochReadout with
    strongFieldTunnelingRateValue := 0 }

noncomputable def physicalTKNNInteractingDisorderedSystemControl :=
  { physicalTKNN1982MagneticBlochReadout with
    selectedInteractionStrengthValue := 1
    selectedDisorderStrengthValue := 1 }

noncomputable def physicalHaldaneNonzeroNetFluxControl :=
  { physicalHaldane1988ZeroFluxReadout with
    localFluxBValue := 0
    netUnitCellFluxValue := 1 }

noncomputable def physicalHaldaneTimeReversalInvariantHoppingControl :=
  { physicalHaldane1988ZeroFluxReadout with
    secondNeighborPhaseValue := 0 }

noncomputable def physicalHaldaneWrongCornerMassCoefficientControl :=
  { physicalHaldane1988ZeroFluxReadout with
    chiralCornerMassShiftValue := 2 * Real.sqrt 3 }

noncomputable def physicalHaldaneSameMassTrivialReadout :=
  { physicalHaldane1988ZeroFluxReadout with
    secondNeighborHoppingValue := 0
    secondNeighborPhaseValue := 0
    staggeredSublatticeEnergyValue := 1
    chiralCornerMassShiftValue := 0
    positiveCornerMassValue := 1
    negativeCornerMassValue := 1
    positiveCornerMassSignValue := 1
    negativeCornerMassSignValue := 1
    bandGapValue := 1
    selectedHallIndexValue := 0
    hallConductanceValue := 0
    periodicLocalFluxBreaksTimeReversal := false }

noncomputable def physicalHaldaneCriticalUndoubledConeReadout :=
  { physicalHaldane1988ZeroFluxReadout with
    staggeredSublatticeEnergyValue := 3 * Real.sqrt 3
    positiveCornerMassValue := 0
    negativeCornerMassValue := 6 * Real.sqrt 3
    bandGapValue := 0
    undoubledCriticalConeRetained := true }

noncomputable def physicalHaldaneMissingWeakProbeControl :=
  { physicalHaldane1988ZeroFluxReadout with
    probeMagneticFieldValue := 0 }

noncomputable def physicalHaldaneWrongStredaDensityControl :=
  { physicalHaldane1988ZeroFluxReadout with
    inducedChargeDensityDifferenceValue := 1 / 2 }

noncomputable def physicalHaldaneNumberDensityUsedAsChargeControl :=
  { physicalHaldane1988ZeroFluxReadout with
    inducedChargeDensityDifferenceValue := 1 / 2
    densityDerivativeValue := 2 }

noncomputable def physicalHaldaneExtraChargeInStredaControl :=
  { physicalHaldane1988ZeroFluxReadout with
    hallConductanceValue := 8 }

noncomputable def physicalHaldaneUnnormalizedContinuumHalvesControl :=
  { physicalHaldane1988ZeroFluxReadout with
    hallConductanceValue := 1 }

theorem
    physical_haldane_charge_density_direct_streda_and_dimensionless_halves_are_distinct :
    PhysicalHaldaneWeakProbeStredaTransportAt
        physicalHaldane1988ZeroFluxReadout ∧
      physicalHaldane1988ZeroFluxReadout.inducedNumberDensityDifferenceValue ≠
          physicalHaldane1988ZeroFluxReadout.inducedChargeDensityDifferenceValue ∧
        physicalHaldane1988ZeroFluxReadout.numberDensityDerivativeValue ≠
            physicalHaldane1988ZeroFluxReadout.densityDerivativeValue ∧
          ¬PhysicalHaldaneWeakProbeStredaTransportAt
              physicalHaldaneNumberDensityUsedAsChargeControl ∧
            ¬PhysicalHaldaneWeakProbeStredaTransportAt
                physicalHaldaneExtraChargeInStredaControl ∧
              PhysicalHaldaneContinuumLatticeCompletionAt
                  physicalHaldane1988ZeroFluxReadout ∧
                ¬PhysicalHaldaneContinuumLatticeCompletionAt
                  physicalHaldaneUnnormalizedContinuumHalvesControl := by
  refine ⟨physical_haldane_weak_probe_streda_transport_is_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_haldane_continuum_lattice_completion_is_nonvacuous, ?_⟩
  all_goals
    norm_num [PhysicalHaldaneWeakProbeStredaTransportAt,
      PhysicalHaldaneContinuumLatticeCompletionAt,
      physicalHaldane1988ZeroFluxReadout,
      physicalHaldaneNumberDensityUsedAsChargeControl,
      physicalHaldaneExtraChargeInStredaControl,
      physicalHaldaneUnnormalizedContinuumHalvesControl]

noncomputable def physicalHaldaneBerryCalculationSubstitutionControl :=
  { physicalHaldane1988ZeroFluxReadout with
    stredaDensityRelationRetained := false
    berryCurvatureDerivationPerformed := true }

noncomputable def physicalHaldaneMissingLatticeHalfControl :=
  { physicalHaldane1988ZeroFluxReadout with
    latticeHighEnergyContributionValue := 0 }

noncomputable def physicalHaldaneSpinDoubledProtectedReadout :=
  { physicalHaldane1988ZeroFluxReadout with
    system := .spinfulZeroNetFluxHoneycomb
    spinMultiplicityValue := 2
    doubledHallIndexValue := 2
    zeemanShiftValue := 0
    spinfulHallGapProtected := true }

noncomputable def physicalHaldaneSpinfulZeemanMetalReadout :=
  { physicalHaldaneSpinDoubledProtectedReadout with
    zeemanShiftValue := 6 * Real.sqrt 3 + 1
    spinfulMetallicOverlapOccurs := true
    spinfulHallGapProtected := false }

noncomputable def physicalHaldaneMicroscopicRealizabilityOverclaim :=
  { physicalHaldane1988ZeroFluxReadout with
    microscopicHoneycombRealizationEstablished := true }

theorem physical_haldane_same_mass_trivial_phase_is_nonvacuous :
    PhysicalHaldaneSameMassTrivialPhaseAt
      physicalHaldaneSameMassTrivialReadout := by
  norm_num [PhysicalHaldaneSameMassTrivialPhaseAt,
    physicalHaldaneSameMassTrivialReadout,
    physicalHaldane1988ZeroFluxReadout]

theorem physical_haldane_critical_undoubled_cone_is_nonvacuous :
    PhysicalHaldaneCriticalUndoubledConeAt
      physicalHaldaneCriticalUndoubledConeReadout := by
  have squareRootPositive := physical_haldane_corner_square_root_is_positive
  norm_num [PhysicalHaldaneCriticalUndoubledConeAt,
    physicalHaldaneCriticalUndoubledConeReadout,
    physicalHaldane1988ZeroFluxReadout, squareRootPositive]

theorem physical_haldane_spin_doubled_protected_response_is_nonvacuous :
    PhysicalHaldaneSpinDoubledProtectedResponseAt
      physicalHaldaneSpinDoubledProtectedReadout := by
  have squareRootPositive := physical_haldane_corner_square_root_is_positive
  norm_num [PhysicalHaldaneSpinDoubledProtectedResponseAt,
    physicalHaldaneSpinDoubledProtectedReadout,
    physicalHaldane1988ZeroFluxReadout, squareRootPositive]

theorem physical_haldane_spinful_zeeman_metal_is_nonvacuous :
    PhysicalHaldaneSpinfulZeemanMetalAt
      physicalHaldaneSpinfulZeemanMetalReadout := by
  have squareRootPositive := physical_haldane_corner_square_root_is_positive
  norm_num [PhysicalHaldaneSpinfulZeemanMetalAt,
    physicalHaldaneSpinfulZeemanMetalReadout,
    physicalHaldaneSpinDoubledProtectedReadout,
    physicalHaldane1988ZeroFluxReadout, squareRootPositive]

theorem tknn_magnetic_flux_boundary_winding_and_diophantine_branch_are_independent :
    PhysicalTKNNMagneticBlochBoundaryWindingAt
        physicalTKNN1982MagneticBlochReadout ∧
      ¬PhysicalTKNNMagneticBlochBoundaryWindingAt
          physicalTKNNZeroUniformFluxControl ∧
        ¬PhysicalTKNNMagneticBlochBoundaryWindingAt
            physicalTKNNMissingMagneticBlochBoundaryControl ∧
          ¬PhysicalTKNNMagneticBlochBoundaryWindingAt
              physicalTKNNMissingKuboIdentityControl ∧
            ¬PhysicalTKNNMagneticBlochBoundaryWindingAt
                physicalTKNNMissingBoundaryPhasePatchingControl ∧
              PhysicalTKNNDiophantineSubbandFormulaAt
                  physicalTKNN1982MagneticBlochReadout ∧
                ¬PhysicalTKNNDiophantineSubbandFormulaAt
                    physicalTKNNWrongDiophantineGapControl ∧
                  ¬PhysicalTKNNDiophantineSubbandFormulaAt
                      physicalTKNNEvenFluxMissingGapControl ∧
                    ¬PhysicalTKNNDiophantineSubbandFormulaAt
                        physicalTKNNEqualFractionalSubbandControl := by
  refine ⟨physical_tknn_magnetic_bloch_boundary_winding_is_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_tknn_original_diophantine_subband_formula_is_nonvacuous,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalTKNNMagneticBlochBoundaryWindingAt,
      PhysicalTKNNDiophantineSubbandFormulaAt,
      physicalTKNNZeroUniformFluxControl,
      physicalTKNNMissingMagneticBlochBoundaryControl,
      physicalTKNNMissingKuboIdentityControl,
      physicalTKNNMissingBoundaryPhasePatchingControl,
      physicalTKNNWrongDiophantineGapControl,
      physicalTKNNEvenFluxMissingGapControl,
      physicalTKNNEqualFractionalSubbandControl,
      physicalTKNN1982MagneticBlochReadout, physicalHallModel,
      physicalHallContext,
      GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
      GappedBandHallContext.calculationModel, GappedBandHallContext.modelAt]

theorem tknn_conditional_gap_stability_tunneling_and_clean_scope_are_independent :
    PhysicalTKNNConditionalGapAndLinearScopeAt
        physicalTKNN1982MagneticBlochReadout ∧
      PhysicalTKNNConditionalGapAndLinearScopeAt
          physicalTKNNBelievedInterpolationGapClosureControl ∧
        physicalTKNNBelievedInterpolationGapClosureControl.minimumInterpolationGapValue =
            0 ∧
          physicalTKNNBelievedInterpolationGapClosureControl.initialInterpolationIndexValue ≠
            physicalTKNNBelievedInterpolationGapClosureControl.finalInterpolationIndexValue ∧
            ¬PhysicalTKNNConditionalGapAndLinearScopeAt
                physicalTKNNClaimedGapNonclosureProofControl ∧
              ¬PhysicalTKNNConditionalGapAndLinearScopeAt
                  physicalTKNNNoStrongFieldTunnelingControl ∧
                ¬PhysicalTKNNConditionalGapAndLinearScopeAt
                    physicalTKNNInteractingDisorderedSystemControl := by
  norm_num [PhysicalTKNNConditionalGapAndLinearScopeAt,
    physicalTKNN1982MagneticBlochReadout,
    physicalTKNNBelievedInterpolationGapClosureControl,
    physicalTKNNClaimedGapNonclosureProofControl,
    physicalTKNNNoStrongFieldTunnelingControl,
    physicalTKNNInteractingDisorderedSystemControl]

theorem haldane_zero_flux_mass_sign_streda_and_lattice_halves_are_independent :
    PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
        physicalHaldane1988ZeroFluxReadout ∧
      ¬PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
          physicalHaldaneNonzeroNetFluxControl ∧
        ¬PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
            physicalHaldaneTimeReversalInvariantHoppingControl ∧
          ¬PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
              physicalHaldaneWrongCornerMassCoefficientControl ∧
            ¬PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
                physicalHaldaneSameMassTrivialReadout ∧
              PhysicalHaldaneWeakProbeStredaTransportAt
                  physicalHaldane1988ZeroFluxReadout ∧
                ¬PhysicalHaldaneWeakProbeStredaTransportAt
                    physicalHaldaneMissingWeakProbeControl ∧
                  ¬PhysicalHaldaneWeakProbeStredaTransportAt
                      physicalHaldaneWrongStredaDensityControl ∧
                    ¬PhysicalHaldaneWeakProbeStredaTransportAt
                        physicalHaldaneBerryCalculationSubstitutionControl ∧
                      PhysicalHaldaneContinuumLatticeCompletionAt
                          physicalHaldane1988ZeroFluxReadout ∧
                        ¬PhysicalHaldaneContinuumLatticeCompletionAt
                            physicalHaldaneMissingLatticeHalfControl := by
  refine ⟨physical_haldane_zero_flux_honeycomb_mass_formula_is_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_haldane_weak_probe_streda_transport_is_nonvacuous,
    ?_, ?_, ?_,
    physical_haldane_continuum_lattice_completion_is_nonvacuous, ?_⟩
  all_goals
    norm_num [PhysicalHaldaneZeroFluxHoneycombMassFormulaAt,
      PhysicalHaldaneWeakProbeStredaTransportAt,
      PhysicalHaldaneContinuumLatticeCompletionAt,
      physicalHaldaneNonzeroNetFluxControl,
      physicalHaldaneTimeReversalInvariantHoppingControl,
      physicalHaldaneWrongCornerMassCoefficientControl,
      physicalHaldaneSameMassTrivialReadout,
      physicalHaldaneMissingWeakProbeControl,
      physicalHaldaneWrongStredaDensityControl,
      physicalHaldaneBerryCalculationSubstitutionControl,
      physicalHaldaneMissingLatticeHalfControl,
      physicalHaldane1988ZeroFluxReadout, physicalHallModel,
      physicalHallContext,
      GappedBandHallModel.NonvacuousGappedBandHallQuantizationAt,
      GappedBandHallContext.calculationModel, GappedBandHallContext.modelAt,
      Real.sin_zero, Real.sin_pi_div_two]
  all_goals
    intro impossible
    have contradiction : (1 / 2 : Real) = 1 := impossible
    norm_num at contradiction

theorem haldane_trivial_critical_spin_doubled_and_zeeman_metal_phases_are_distinct :
    PhysicalHaldaneSameMassTrivialPhaseAt
        physicalHaldaneSameMassTrivialReadout ∧
      PhysicalHaldaneCriticalUndoubledConeAt
          physicalHaldaneCriticalUndoubledConeReadout ∧
        PhysicalHaldaneSpinDoubledProtectedResponseAt
            physicalHaldaneSpinDoubledProtectedReadout ∧
          PhysicalHaldaneSpinfulZeemanMetalAt
              physicalHaldaneSpinfulZeemanMetalReadout ∧
            ¬PhysicalHaldaneSpinDoubledProtectedResponseAt
                physicalHaldaneSpinfulZeemanMetalReadout ∧
              physicalHaldaneSameMassTrivialReadout.selectedHallIndexValue =
                  0 ∧
                physicalHaldane1988ZeroFluxReadout.selectedHallIndexValue =
                    1 ∧
                  physicalHaldaneCriticalUndoubledConeReadout.bandGapValue =
                    0 := by
  refine ⟨physical_haldane_same_mass_trivial_phase_is_nonvacuous,
    physical_haldane_critical_undoubled_cone_is_nonvacuous,
    physical_haldane_spin_doubled_protected_response_is_nonvacuous,
    physical_haldane_spinful_zeeman_metal_is_nonvacuous,
    ?_, by rfl, by rfl, by rfl⟩
  norm_num [PhysicalHaldaneSpinDoubledProtectedResponseAt,
    physicalHaldaneSpinfulZeemanMetalReadout,
    physicalHaldaneSpinDoubledProtectedReadout,
    physicalHaldane1988ZeroFluxReadout]

def physicalGappedHallInterpretationPossibility :
    PossibilityStatusContext
      PhysicalGappedHallScopeClaim PhysicalGappedHallSource where
  consideredPossibleAt := fun claim source =>
    (source = .thoulessKohmotoNightingaleDenNijs1982 ∧
      (claim = .tknnInterpolationGapNeverCloses ∨
        claim = .tknnEqualFractionalHallContributionPerSubband ∨
        claim = .tknnPeriodicOneBodyProofCoversArbitraryInteractions ∨
        claim = .tknnLinearResponseExcludesStrongFieldTunneling)) ∨
      (source = .haldane1988 ∧
        (claim = .haldaneZeroNetFluxImpliesTimeReversalSymmetry ∨
          claim = .haldaneQuantumHallResponseNeedsUniformBackgroundField ∨
          claim = .haldaneSingleContinuumConeFixesAbsoluteHalfIntegerHallValue ∨
          claim = .haldaneSpinDegeneracyPreventsZeemanMetal ∨
          claim =
            .haldaneTimeReversalInvariantSpinOrbitAlreadyProducesAnomaly ∨
          claim = .eitherPaperEstablishesFractionalInteractingHallPlateaus))

def physicalGappedHallInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalGappedHallScopeClaim PhysicalGappedHallSource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedIntegerBandHallResponse

theorem gapped_hall_source_overclaims_remain_epistemically_open :
    physicalGappedHallInterpretationPossibility.TentativeAt
        physicalGappedHallInterpretationEstablishment
          .tknnInterpolationGapNeverCloses
            .thoulessKohmotoNightingaleDenNijs1982 ∧
      physicalGappedHallInterpretationPossibility.TentativeAt
          physicalGappedHallInterpretationEstablishment
            .tknnEqualFractionalHallContributionPerSubband
              .thoulessKohmotoNightingaleDenNijs1982 ∧
        physicalGappedHallInterpretationPossibility.TentativeAt
            physicalGappedHallInterpretationEstablishment
              .tknnPeriodicOneBodyProofCoversArbitraryInteractions
                .thoulessKohmotoNightingaleDenNijs1982 ∧
          physicalGappedHallInterpretationPossibility.TentativeAt
              physicalGappedHallInterpretationEstablishment
                .haldaneZeroNetFluxImpliesTimeReversalSymmetry .haldane1988 ∧
            physicalGappedHallInterpretationPossibility.TentativeAt
                physicalGappedHallInterpretationEstablishment
                  .haldaneQuantumHallResponseNeedsUniformBackgroundField
                    .haldane1988 ∧
              physicalGappedHallInterpretationPossibility.TentativeAt
                  physicalGappedHallInterpretationEstablishment
                    .haldaneSingleContinuumConeFixesAbsoluteHalfIntegerHallValue
                      .haldane1988 ∧
                physicalGappedHallInterpretationPossibility.TentativeAt
                    physicalGappedHallInterpretationEstablishment
                      .haldaneSpinDegeneracyPreventsZeemanMetal .haldane1988 ∧
                  physicalGappedHallInterpretationPossibility.TentativeAt
                      physicalGappedHallInterpretationEstablishment
                        .eitherPaperEstablishesFractionalInteractingHallPlateaus
                          .haldane1988 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGappedHallInterpretationPossibility,
    physicalGappedHallInterpretationEstablishment]

theorem
    gapped_hall_sources_distinguish_magnetic_bloch_diophantine_zero_flux_dirac_streda_and_scope :
    physicalTKNN1982MagneticBlochReadout.source ≠
        physicalHaldane1988ZeroFluxReadout.source ∧
      physicalTKNN1982MagneticBlochReadout.system ≠
          physicalHaldane1988ZeroFluxReadout.system ∧
        physicalTKNN1982MagneticBlochReadout.fluxGeometry ≠
            physicalHaldane1988ZeroFluxReadout.fluxGeometry ∧
          physicalTKNN1982MagneticBlochReadout.derivation ≠
              physicalHaldane1988ZeroFluxReadout.derivation ∧
            PhysicalTKNNMagneticBlochBoundaryWindingAt
                physicalTKNN1982MagneticBlochReadout ∧
              PhysicalTKNNDiophantineSubbandFormulaAt
                  physicalTKNN1982MagneticBlochReadout ∧
                PhysicalTKNNConditionalGapAndLinearScopeAt
                    physicalTKNN1982MagneticBlochReadout ∧
                  PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
                      physicalHaldane1988ZeroFluxReadout ∧
                    PhysicalHaldaneWeakProbeStredaTransportAt
                        physicalHaldane1988ZeroFluxReadout ∧
                      PhysicalHaldaneContinuumLatticeCompletionAt
                          physicalHaldane1988ZeroFluxReadout ∧
                        PhysicalHaldaneSameMassTrivialPhaseAt
                            physicalHaldaneSameMassTrivialReadout ∧
                          PhysicalHaldaneCriticalUndoubledConeAt
                              physicalHaldaneCriticalUndoubledConeReadout ∧
                            PhysicalHaldaneSpinfulZeemanMetalAt
                                physicalHaldaneSpinfulZeemanMetalReadout ∧
                              ¬PhysicalTKNNMagneticBlochBoundaryWindingAt
                                  physicalTKNNZeroUniformFluxControl ∧
                                ¬PhysicalTKNNDiophantineSubbandFormulaAt
                                    physicalTKNNEqualFractionalSubbandControl ∧
                                  ¬PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
                                      physicalHaldaneNonzeroNetFluxControl ∧
                                    ¬PhysicalHaldaneWeakProbeStredaTransportAt
                                        physicalHaldaneBerryCalculationSubstitutionControl ∧
                                      ¬PhysicalHaldaneContinuumLatticeCompletionAt
                                          physicalHaldaneMissingLatticeHalfControl := by
  refine ⟨by simp [physicalTKNN1982MagneticBlochReadout,
    physicalHaldane1988ZeroFluxReadout],
    by simp [physicalTKNN1982MagneticBlochReadout,
      physicalHaldane1988ZeroFluxReadout],
    by simp [physicalTKNN1982MagneticBlochReadout,
      physicalHaldane1988ZeroFluxReadout],
    by simp [physicalTKNN1982MagneticBlochReadout,
      physicalHaldane1988ZeroFluxReadout],
    physical_tknn_magnetic_bloch_boundary_winding_is_nonvacuous,
    physical_tknn_original_diophantine_subband_formula_is_nonvacuous,
    physical_tknn_conditional_gap_and_linear_response_scope_is_nonvacuous,
    physical_haldane_zero_flux_honeycomb_mass_formula_is_nonvacuous,
    physical_haldane_weak_probe_streda_transport_is_nonvacuous,
    physical_haldane_continuum_lattice_completion_is_nonvacuous,
    physical_haldane_same_mass_trivial_phase_is_nonvacuous,
    physical_haldane_critical_undoubled_cone_is_nonvacuous,
    physical_haldane_spinful_zeeman_metal_is_nonvacuous,
    tknn_magnetic_flux_boundary_winding_and_diophantine_branch_are_independent.2.1,
    tknn_magnetic_flux_boundary_winding_and_diophantine_branch_are_independent.2.2.2.2.2.2.2.2,
    haldane_zero_flux_mass_sign_streda_and_lattice_halves_are_independent.2.1,
    haldane_zero_flux_mass_sign_streda_and_lattice_halves_are_independent.2.2.2.2.2.2.2.2.1,
    haldane_zero_flux_mass_sign_streda_and_lattice_halves_are_independent.2.2.2.2.2.2.2.2.2.2⟩

end Countermodels

end GappedBandHallContext

end PhysicsLogic.Framework
