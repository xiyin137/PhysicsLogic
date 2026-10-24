import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysicsLogic.Framework.CorrelationDecayChannel
import PhysicsLogic.Framework.FiniteVelocityCommutatorCone
import PhysicsLogic.Framework.SpectralGapClustering
import PhysicsLogic.Paradigm.ThermodynamicLimit

/-!
# Formal Logic of Hastings-Koma Spectral-Gap Clustering

This module parses Matthew Hastings and Tohru Koma's paper
*Spectral Gap and Exponential Decay of Correlations*.

The lattice estimates, spectral decomposition, Fourier/Gaussian filtering,
Lieb-Robinson iteration, matrix-element argument, and model-specific bounds
remain explicit proposition-valued inputs. Lean checks how the paper combines
those inputs and preserves the distinctions among corrected bosonic
clustering, fermionic correlation decay, self-similarity strengthening,
U(1)-symmetric examples, and the infinite-degeneracy extension.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace PhysicsLogic.Papers.HastingsKoma2006

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ThermodynamicLimit

structure QuantumDescription where
  label : Nat
deriving DecidableEq, Repr

structure QuantumSystem where
  label : Nat
deriving DecidableEq, Repr

structure Lattice where
  label : Nat
deriving DecidableEq, Repr

structure Interaction where
  label : Nat
deriving DecidableEq, Repr

structure Hamiltonian where
  label : Nat
deriving DecidableEq, Repr

structure Observable where
  label : Nat
deriving DecidableEq, Repr

structure SpatialRegion where
  label : Nat
deriving DecidableEq, Repr

structure Representation where
  label : Nat
deriving DecidableEq, Repr

structure GroundState where
  label : Nat
deriving DecidableEq, Repr

structure GroundSector where
  label : Nat
deriving DecidableEq, Repr

structure GroundProjection where
  label : Nat
deriving DecidableEq, Repr

structure SymmetryTransformation where
  label : Nat
deriving DecidableEq, Repr

structure DynamicalRegime where
  label : Nat
deriving DecidableEq, Repr

structure SpectralGap where
  value : Real

structure PropagationBound where
  decayParameter : Real
  velocityScale : Real

/-- Typed token for the exponential support-chain propagation derivation. -/
inductive HastingsKomaFiniteVelocityDerivation where
  | exponentialTimeSlicingAndSupportChainIteration
deriving DecidableEq, Repr

/-- Typed token for the corrected bosonic clustering derivation. -/
inductive HastingsKomaCorrectedClusteringDerivation where
  | gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer
deriving DecidableEq, Repr

/-- The exponential support-chain to finite-volume corrected-boson join. -/
inductive HastingsKomaConeClusteringHandoffDerivation where
  | exponentialSupportChainGaussianGroundCorrectionAndFiniteVolumeTransfer
deriving DecidableEq, Repr

structure CorrelationBound where
  decayRate : Real

inductive InteractionClass where
  | powerLaw
  | exponential
deriving DecidableEq, Repr

inductive HastingsKomaCorrelationChannel where
  | correctedBosonic
deriving DecidableEq, Repr

/--
Typed token for the printed corrected-bosonic correlation formula. This is
narrower than the full Gaussian-filter and finite-volume clustering
derivation below.
-/
inductive HastingsKomaCorrectedCorrelationFormulaDerivation where
  | printedCorrectedBosonicCorrelationFormula
deriving DecidableEq, Repr

/--
Original v3 pp. 5-6, equations (3.2)-(3.4), as a scalar profile of the
corrected bosonic clustering theorem. The selected value is identified below
with an actual weak-star ground-state correlation. The remaining profile is
an analytic envelope; it does not assert that every positive real distance
is realized by a pair of lattice supports.
-/
structure CorrectedBosonicClusteringFormulaReadout where
  selectedInteractionClass : InteractionClass
  selectedDistanceValue : Real
  gapValue : Real
  etaValue : Real
  muValue : Real
  etaVelocityValue : Real
  muVelocityValue : Real
  tildeEtaValue : Real
  tildeMuValue : Real
  constantValue : Real
  distanceInSelectedRegimeAt : Real -> Prop
  bosonicCorrelationValueAt : Real -> Complex
  forwardGroundSectorValueAt : Real -> Complex
  reverseGroundSectorValueAt : Real -> Complex

namespace CorrectedBosonicClusteringFormulaReadout

/--
The selected pair is genuinely separated and lies in the formula's domain.
The positive gap, positive bare decay parameters, nonnegative velocity
scales, and nonnegative prefactor retain the hypotheses needed to read the
printed rates and bounds as physical decay estimates.
-/
def FormulaDomainAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  0 < readout.selectedDistanceValue /\
    readout.distanceInSelectedRegimeAt readout.selectedDistanceValue /\
      (forall distance,
        readout.distanceInSelectedRegimeAt distance -> 0 < distance) /\
        0 < readout.gapValue /\
          0 < readout.etaValue /\
            0 < readout.muValue /\
              0 <= readout.etaVelocityValue /\
                0 <= readout.muVelocityValue /\
                  0 <= readout.constantValue

/-- The scalar envelope covers every positive separation; physical pairs are realized separately. -/
def LongDistanceFormulaDomainAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  forall distance,
    0 < distance -> readout.distanceInSelectedRegimeAt distance

/--
The left-hand side of the corrected bosonic theorem:
`omega(A_X B_Y) -
  1/2 [omega(A_X P_0 B_Y) + omega(B_Y P_0 A_X)]`.
-/
def CorrectedCorrelationValueAt
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (distance : Real) : Complex :=
  readout.bosonicCorrelationValueAt distance -
    (1 / 2 : Complex) *
      (readout.forwardGroundSectorValueAt distance +
        readout.reverseGroundSectorValueAt distance)

/--
Original v3 p. 5, equation (3.3):
`tilde eta = eta / (1 + 2 v_eta / Delta E)` and
`tilde mu = mu / (1 + 2 v_mu / Delta E)`.
-/
def TildeDecayRatesAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  readout.tildeEtaValue =
      readout.etaValue /
        (1 + 2 * readout.etaVelocityValue / readout.gapValue) /\
    readout.tildeMuValue =
      readout.muValue /
        (1 + 2 * readout.muVelocityValue / readout.gapValue)

/--
Original v3 p. 6, the power-law branch of the corrected bosonic theorem.
-/
def PowerLawBranchAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  forall distance,
    readout.distanceInSelectedRegimeAt distance ->
      norm (readout.CorrectedCorrelationValueAt distance) <=
        readout.constantValue *
          Real.rpow (1 + distance) (-readout.tildeEtaValue)

/--
Original v3 p. 6, the exponentially decaying branch of the corrected
bosonic theorem.
-/
def ExponentialBranchAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  forall distance,
    readout.distanceInSelectedRegimeAt distance ->
      norm (readout.CorrectedCorrelationValueAt distance) <=
        readout.constantValue *
          Real.exp (-readout.tildeMuValue * distance)

/--
The selected interaction class chooses exactly the printed branch that
applies to the selected lattice system, while both branch formulas remain
explicit paper-local definitions.
-/
def SelectedBranchAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  match readout.selectedInteractionClass with
  | .powerLaw => readout.PowerLawBranchAt
  | .exponential => readout.ExponentialBranchAt

def decayRateValue (readout : CorrectedBosonicClusteringFormulaReadout) : Real :=
  match readout.selectedInteractionClass with
  | .powerLaw => readout.tildeEtaValue
  | .exponential => readout.tildeMuValue

def boundValueAt (readout : CorrectedBosonicClusteringFormulaReadout) (distance : Real) : Real :=
  match readout.selectedInteractionClass with
  | .powerLaw => readout.constantValue * Real.rpow (1 + distance) (-readout.tildeEtaValue)
  | .exponential => readout.constantValue * Real.exp (-readout.tildeMuValue * distance)

def SourceFormulaAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.LongDistanceFormulaDomainAt /\
      readout.TildeDecayRatesAt /\
        readout.SelectedBranchAt

theorem source_formula_bounds_actual_domain
    (readout : CorrectedBosonicClusteringFormulaReadout) (formula : readout.SourceFormulaAt)
    (distance : Real) (inDomain : readout.distanceInSelectedRegimeAt distance) :
    ‖readout.CorrectedCorrelationValueAt distance‖ ≤ readout.boundValueAt distance := by
  have branch := formula.2.2.2
  cases selected : readout.selectedInteractionClass with
  | powerLaw =>
      simpa only [boundValueAt, selected] using
        (show readout.PowerLawBranchAt from by simpa [SelectedBranchAt, selected] using branch)
          distance inDomain
  | exponential =>
      simpa only [boundValueAt, selected] using
        (show readout.ExponentialBranchAt from by simpa [SelectedBranchAt, selected] using branch)
          distance inDomain

theorem source_formula_positive_decay_parameters
    (readout : CorrectedBosonicClusteringFormulaReadout) (formula : readout.SourceFormulaAt) :
    0 < readout.decayRateValue ∧ 0 ≤ readout.constantValue := by
  rcases formula with
    ⟨⟨_distance, _selected, _domain, gap, eta, mu, etaVelocity, muVelocity, prefactor⟩,
      _longDistance, rates, _branch⟩
  refine ⟨?_, prefactor⟩
  cases selected : readout.selectedInteractionClass with
  | powerLaw =>
      simp only [decayRateValue, selected]
      rw [rates.1]
      positivity
  | exponential =>
      simp only [decayRateValue, selected]
      rw [rates.2]
      positivity

def hastingsKomaCorrectedCorrelationFormulaDerivationObtains
    (readout : CorrectedBosonicClusteringFormulaReadout) :
    HastingsKomaCorrectedCorrelationFormulaDerivation -> Prop
  | .printedCorrectedBosonicCorrelationFormula => readout.SourceFormulaAt

/-- The shared channel is the ground-sector-corrected bosonic correlator. -/
def toCorrelationDecayChannelContext
    (readout : CorrectedBosonicClusteringFormulaReadout) :
    PhysicsLogic.Framework.CorrelationDecayChannelContext
      CorrectedBosonicClusteringFormulaReadout InteractionClass
        HastingsKomaCorrelationChannel where
  selectedDescription := readout
  selectedRegime := readout.selectedInteractionClass
  selectedChannel := .correctedBosonic
  minimumSeparation := 0
  algebraicOffset := 1
  algebraicScale := 1
  algebraicExponent := readout.tildeEtaValue
  exponentialRate := readout.tildeMuValue
  prefactor := readout.constantValue
  correlationNorm := fun distance =>
    norm (readout.CorrectedCorrelationValueAt distance)
  validity :=
    { validAt := fun selected interactionClass =>
        selected.FormulaDomainAt /\
          selected.selectedInteractionClass = interactionClass }

def CorrectedCorrelationDecayAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  match readout.selectedInteractionClass with
  | .powerLaw =>
      readout.toCorrelationDecayChannelContext
        |>.ScopedAlgebraicCorrelationDecayAt
  | .exponential =>
      readout.toCorrelationDecayChannelContext
        |>.ScopedExponentialCorrelationDecayAt

def NonvacuousCorrectedCorrelationDecayAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  match readout.selectedInteractionClass with
  | .powerLaw =>
      readout.toCorrelationDecayChannelContext
        |>.NonvacuousAlgebraicCorrelationDecayAt
  | .exponential =>
      readout.toCorrelationDecayChannelContext
        |>.NonvacuousExponentialCorrelationDecayAt

/--
Source-sensitive explanation of the selected corrected bosonic channel,
keeping the power-law and exponential formula branches distinct.
-/
def SourceStructuralCorrectedCorrelationDecayExplanationAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  match readout.selectedInteractionClass with
  | .powerLaw =>
      readout.toCorrelationDecayChannelContext
        |>.SourceStructuralAlgebraicCorrelationDecayExplanationAt
          .printedCorrectedBosonicCorrelationFormula
            (hastingsKomaCorrectedCorrelationFormulaDerivationObtains readout)
  | .exponential =>
      readout.toCorrelationDecayChannelContext
        |>.SourceStructuralExponentialCorrelationDecayExplanationAt
          .printedCorrectedBosonicCorrelationFormula
            (hastingsKomaCorrectedCorrelationFormulaDerivationObtains readout)

theorem source_formula_realizes_shared_corrected_correlation_decay
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.CorrectedCorrelationDecayAt := by
  rcases formula with
    ⟨⟨_selectedDistance, _selectedInDomain, _positiveDomain, gap, eta, mu,
        etaVelocity, muVelocity, prefactor⟩,
      longDistance, rates, branch⟩
  have tildeEta : 0 < readout.tildeEtaValue := by
    rw [rates.1]
    positivity
  have tildeMu : 0 < readout.tildeMuValue := by
    rw [rates.2]
    positivity
  cases interactionClass : readout.selectedInteractionClass with
  | powerLaw =>
      simp only [CorrectedCorrelationDecayAt, interactionClass]
      refine ⟨?_, ?_, ?_⟩
      · exact
          ⟨⟨_selectedDistance, _selectedInDomain, _positiveDomain, gap, eta,
              mu, etaVelocity, muVelocity, prefactor⟩,
            rfl⟩
      · change
          (0 : Real) <= 0 /\ (0 : Real) <= 1 /\
            (0 : Real) < 1 /\ (0 : Real) <= readout.constantValue
        exact ⟨le_rfl, by norm_num, by norm_num, prefactor⟩
      · refine ⟨tildeEta, ?_⟩
        have powerLawBranch : readout.PowerLawBranchAt := by
          simpa [SelectedBranchAt, interactionClass] using branch
        intro distance positiveDistance
        change
          0 <= norm (readout.CorrectedCorrelationValueAt distance) /\
            norm (readout.CorrectedCorrelationValueAt distance) <=
              readout.constantValue *
                ((1 : Real) + distance / 1) ^ (-readout.tildeEtaValue)
        exact
          ⟨norm_nonneg _, by
            simpa using
              powerLawBranch distance
                (longDistance distance positiveDistance)⟩
  | exponential =>
      simp only [CorrectedCorrelationDecayAt, interactionClass]
      refine ⟨?_, ?_, ?_⟩
      · exact
          ⟨⟨_selectedDistance, _selectedInDomain, _positiveDomain, gap, eta,
              mu, etaVelocity, muVelocity, prefactor⟩,
            rfl⟩
      · change
          (0 : Real) <= 0 /\ (0 : Real) <= 1 /\
            (0 : Real) < 1 /\ (0 : Real) <= readout.constantValue
        exact ⟨le_rfl, by norm_num, by norm_num, prefactor⟩
      · refine ⟨tildeMu, ?_⟩
        have exponentialBranch : readout.ExponentialBranchAt := by
          simpa [SelectedBranchAt, interactionClass] using branch
        intro distance positiveDistance
        change
          0 <= norm (readout.CorrectedCorrelationValueAt distance) /\
            norm (readout.CorrectedCorrelationValueAt distance) <=
              readout.constantValue *
                Real.exp (-readout.tildeMuValue * distance)
        exact
          ⟨norm_nonneg _,
            exponentialBranch distance
              (longDistance distance positiveDistance)⟩

theorem nonzero_source_formula_realizes_nonvacuous_corrected_decay
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (nonzero :
      norm
        (readout.CorrectedCorrelationValueAt
          readout.selectedDistanceValue) ≠ 0) :
    readout.NonvacuousCorrectedCorrelationDecayAt := by
  have decay :=
    readout.source_formula_realizes_shared_corrected_correlation_decay formula
  have outside :
      readout.toCorrelationDecayChannelContext.minimumSeparation <
        readout.selectedDistanceValue :=
    formula.1.1
  cases interactionClass : readout.selectedInteractionClass with
  | powerLaw =>
      simp only [NonvacuousCorrectedCorrelationDecayAt, interactionClass]
      exact
        readout.toCorrelationDecayChannelContext
          |>.scoped_algebraic_decay_with_nonzero_correlation_is_nonvacuous
            (by simpa [CorrectedCorrelationDecayAt, interactionClass]
              using decay)
            readout.selectedDistanceValue outside nonzero
  | exponential =>
      simp only [NonvacuousCorrectedCorrelationDecayAt, interactionClass]
      exact
        readout.toCorrelationDecayChannelContext
          |>.scoped_exponential_decay_with_nonzero_correlation_is_nonvacuous
            (by simpa [CorrectedCorrelationDecayAt, interactionClass]
              using decay)
            readout.selectedDistanceValue outside nonzero

/--
The printed source formula and an independently nonzero selected corrected
correlation source-sensitively explain the selected corrected channel. This
does not promote the result to unsubtracted bosonic decay.
-/
theorem
    nonzero_source_formula_realizes_source_structural_corrected_correlation_decay_explanation
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (nonzero :
      norm
        (readout.CorrectedCorrelationValueAt
          readout.selectedDistanceValue) ≠ 0) :
    readout.SourceStructuralCorrectedCorrelationDecayExplanationAt := by
  have nonvacuous :=
    readout.nonzero_source_formula_realizes_nonvacuous_corrected_decay
      formula nonzero
  cases interactionClass : readout.selectedInteractionClass with
  | powerLaw =>
      simp only [SourceStructuralCorrectedCorrelationDecayExplanationAt,
        interactionClass]
      exact
        readout.toCorrelationDecayChannelContext
          |>.source_derivation_and_nonvacuous_decay_route_realize_source_structural_correlation_decay_explanation
            .algebraic .printedCorrectedBosonicCorrelationFormula
              (hastingsKomaCorrectedCorrelationFormulaDerivationObtains
                readout)
              (by
                simpa
                  [hastingsKomaCorrectedCorrelationFormulaDerivationObtains]
                  using formula)
              (by
                simpa [NonvacuousCorrectedCorrelationDecayAt,
                  interactionClass] using nonvacuous)
  | exponential =>
      simp only [SourceStructuralCorrectedCorrelationDecayExplanationAt,
        interactionClass]
      exact
        readout.toCorrelationDecayChannelContext
          |>.source_derivation_and_nonvacuous_decay_route_realize_source_structural_correlation_decay_explanation
            .exponential .printedCorrectedBosonicCorrelationFormula
              (hastingsKomaCorrectedCorrelationFormulaDerivationObtains
                readout)
              (by
                simpa
                  [hastingsKomaCorrectedCorrelationFormulaDerivationObtains]
                  using formula)
              (by
                simpa [NonvacuousCorrectedCorrelationDecayAt,
                  interactionClass] using nonvacuous)

theorem source_formula_suppresses_the_corrected_correlation_channel
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    Tendsto
      (fun distance => norm (readout.CorrectedCorrelationValueAt distance))
      atTop (nhds 0) := by
  have decay :=
    readout.source_formula_realizes_shared_corrected_correlation_decay formula
  cases interactionClass : readout.selectedInteractionClass with
  | powerLaw =>
      exact
        readout.toCorrelationDecayChannelContext
          |>.scoped_algebraic_decay_suppresses_long_range_channel
            (by simpa [CorrectedCorrelationDecayAt, interactionClass]
              using decay)
  | exponential =>
      exact
        readout.toCorrelationDecayChannelContext
          |>.scoped_exponential_decay_suppresses_long_range_channel
            (by simpa [CorrectedCorrelationDecayAt, interactionClass]
              using decay)

/--
The power-law case specializes the source formula to the selected separation.
-/
theorem power_law_source_formula_bounds_selected_distance
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (powerLaw :
      readout.selectedInteractionClass = InteractionClass.powerLaw) :
    norm
        (readout.CorrectedCorrelationValueAt readout.selectedDistanceValue) <=
      readout.constantValue *
        Real.rpow
          (1 + readout.selectedDistanceValue) (-readout.tildeEtaValue) := by
  rcases formula with
    ⟨⟨_distancePositive, selectedDistance, _positiveDomain, _gapPositive,
        _etaPositive, _muPositive, _etaVelocity, _muVelocity, _constant⟩,
      _longDistance, _rates, branch⟩
  have powerLawBranch : readout.PowerLawBranchAt := by
    simpa [SelectedBranchAt, powerLaw] using branch
  exact powerLawBranch readout.selectedDistanceValue selectedDistance

/--
The exponential case specializes the source formula to the selected
separation. This is a literal use of the printed corrected-correlation
inequality, not a projection from a name-only clustering conclusion.
-/
theorem exponential_source_formula_bounds_selected_distance
    (readout : CorrectedBosonicClusteringFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (exponential :
      readout.selectedInteractionClass = InteractionClass.exponential) :
    norm
        (readout.CorrectedCorrelationValueAt readout.selectedDistanceValue) <=
      readout.constantValue *
        Real.exp
          (-readout.tildeMuValue * readout.selectedDistanceValue) := by
  rcases formula with
    ⟨⟨_distancePositive, selectedDistance, _positiveDomain, _gapPositive,
        _etaPositive, _muPositive, _etaVelocity, _muVelocity, _constant⟩,
      _longDistance, _rates, branch⟩
  have exponentialBranch : readout.ExponentialBranchAt := by
    simpa [SelectedBranchAt, exponential] using branch
  exact exponentialBranch readout.selectedDistanceValue selectedDistance

namespace Countermodels

def correctedClusteringDomainAndRatesAt
    (readout : CorrectedBosonicClusteringFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.TildeDecayRatesAt /\
      readout.selectedInteractionClass = InteractionClass.exponential

def wrongNamedCorrectedBosonicClustering :
    CorrectedBosonicClusteringFormulaReadout where
  selectedInteractionClass := .exponential
  selectedDistanceValue := 1
  gapValue := 1
  etaValue := 1
  muValue := 1
  etaVelocityValue := 0
  muVelocityValue := 0
  tildeEtaValue := 1
  tildeMuValue := 1
  constantValue := 0
  distanceInSelectedRegimeAt := fun distance => distance = 1
  bosonicCorrelationValueAt := fun _ => 1
  forwardGroundSectorValueAt := fun _ => 0
  reverseGroundSectorValueAt := fun _ => 0

/--
The full positive formula domain and the printed renormalized decay rates can
hold while the selected exponential bound fails: at the selected separation
the corrected correlation is one but the claimed prefactor is zero.
-/
theorem corrected_clustering_domain_and_rates_do_not_supply_printed_bound :
    correctedClusteringDomainAndRatesAt
        wrongNamedCorrectedBosonicClustering /\
      ¬wrongNamedCorrectedBosonicClustering.SourceFormulaAt := by
  constructor
  · norm_num [correctedClusteringDomainAndRatesAt, FormulaDomainAt,
      TildeDecayRatesAt, wrongNamedCorrectedBosonicClustering]
  intro formula
  have bound :=
    wrongNamedCorrectedBosonicClustering
      |>.exponential_source_formula_bounds_selected_distance formula rfl
  norm_num [CorrectedCorrelationValueAt,
    wrongNamedCorrectedBosonicClustering] at bound

end Countermodels

end CorrectedBosonicClusteringFormulaReadout

inductive ModelFamily where
  | xxzHeisenberg
  | hubbard
deriving DecidableEq, Repr

inductive HastingsKomaTheory where
  | gappedQuantumLatticeSystems
deriving DecidableEq, Repr

inductive HastingsKomaWorld where
  | selectedManyBodySystem
deriving DecidableEq, Repr

section GroundSectorSemantics

set_option backward.isDefEq.respectTransparency false

/-!
Original v3 pp. 5-6, 11-13: finite ground bands and their vector and trace
states are distinct. Restriction is multiplicative on the finite local algebra,
not on the whole infinite-volume algebra. The projected terms have their own
weak-star limit.
-/

open QuantumGroundSector

local instance (model : QuantumSpinOperatorModel Interaction Observable SpatialRegion) :
    CStarAlgebra model.Operator := model.operatorAlgebra

structure ThermodynamicGroundSectorData
    (model : QuantumSpinOperatorModel Interaction Observable SpatialRegion) where
  metric : MetricSpace model.Site
  finiteSites : Lattice → Finset model.Site
  volumeSequence : Nat → Lattice
  admissibleVolume : Lattice → Prop
  finiteSector : Lattice → FiniteSpectralSector
  restriction : ∀ volume, model.Operator →L[Complex] Operator (finiteSector volume).StateSpace
  finiteVector : ∀ volume, (finiteSector volume).StateSpace
  vectorLimit : GroundState → ProjectedCorrelationFunctional model.Operator
  averageLimit : ProjectedCorrelationFunctional model.Operator

namespace ThermodynamicGroundSectorData

variable {model : QuantumSpinOperatorModel Interaction Observable SpatialRegion}
variable (ground : ThermodynamicGroundSectorData model)

def supportDistance (first second : SpatialRegion) : Real := by
  classical
  letI := ground.metric
  let pairs := model.sites first ×ˢ model.sites second
  exact if inhabited : pairs.Nonempty then pairs.inf' inhabited (fun pair => dist pair.1 pair.2)
    else 0

def VolumesExhaustAt : Prop :=
  Tendsto (fun index => ground.finiteSites (ground.volumeSequence index)) atTop atTop ∧
    Tendsto (fun index => (ground.finiteSites (ground.volumeSequence index)).card) atTop atTop ∧
      ∀ index, ground.admissibleVolume (ground.volumeSequence index)

def FiniteRestrictionAt (volume : Lattice) : Prop :=
  (ground.finiteSector volume).PositiveUnitalRestrictionAt (ground.restriction volume) ∧
    (∀ observable, ground.restriction volume (star observable) = star (ground.restriction volume observable)) ∧
    (∀ first ∈ model.localAlgebra (ground.finiteSites volume),
      ∀ second ∈ model.localAlgebra (ground.finiteSites volume),
        ground.restriction volume (first * second) =
          ground.restriction volume first * ground.restriction volume second) ∧
    Set.InjOn (ground.restriction volume) (model.localAlgebra (ground.finiteSites volume) : Set model.Operator) ∧
      ∀ operator, ∃ observable ∈ model.localAlgebra (ground.finiteSites volume),
        ground.restriction volume observable = operator

def FiniteRestrictionsAt : Prop :=
  ∀ volume, ground.admissibleVolume volume → ground.FiniteRestrictionAt volume

def HamiltonianDynamicsAt (interaction : Interaction) : Prop :=
  model.LocalSelfAdjointInteractionAt interaction ∧ model.StronglyContinuousAt interaction ∧
    model.FiniteVolumeConvergenceAt interaction ∧
      ∀ volume, ground.admissibleVolume volume →
        (ground.finiteSector volume).hamiltonianOperator =
          ground.restriction volume (model.finiteVolumeHamiltonian interaction (ground.finiteSites volume)) ∧
        ∀ (time : Real) (observable : model.Operator),
          observable ∈ model.localAlgebra (ground.finiteSites volume) →
            ground.restriction volume
              (QuantumCommutator.finiteVolumeHeisenberg
                (model.finiteVolumeHamiltonian interaction (ground.finiteSites volume)) time observable) =
              QuantumCommutator.finiteVolumeHeisenberg
                (ground.finiteSector volume).hamiltonianOperator time (ground.restriction volume observable)

def GroundBandsAt : Prop :=
  ∀ volume, ground.admissibleVolume volume → (ground.finiteSector volume).GroundBandAt

def GroundSplittingVanishesAt : Prop :=
  Tendsto (fun index => (ground.finiteSector (ground.volumeSequence index)).splitting) atTop (nhds 0)

def UniformGapAt (gap : SpectralGap) : Prop :=
  0 < gap.value ∧ ∀ volume, ground.admissibleVolume volume →
    (ground.finiteSector volume).GapAboveAt gap.value

def FiniteGroundDegeneracyAt : Prop :=
  ∃ degeneracy : Nat, 0 < degeneracy ∧
    ∀ᶠ index in atTop, (ground.finiteSector (ground.volumeSequence index)).rank = degeneracy

def FiniteGroundVectorsAt : Prop :=
  ∀ volume, ground.admissibleVolume volume →
    (ground.finiteSector volume).NormalizedVectorAt (ground.finiteVector volume)

def finiteVectorFunctional (volume : Lattice) : ProjectedCorrelationFunctional model.Operator :=
  ((ground.finiteSector volume).vectorFunctional (ground.finiteVector volume)).pullback
    (ground.restriction volume)

def finiteAverageFunctional (volume : Lattice) : ProjectedCorrelationFunctional model.Operator :=
  (ground.finiteSector volume).averageFunctional.pullback (ground.restriction volume)

def VectorWeakStarLimitAt (state : GroundState) : Prop :=
  (ground.vectorLimit state).WeakStarLimitAt
    (fun index => ground.finiteVectorFunctional (ground.volumeSequence index)) atTop

def AverageWeakStarLimitAt : Prop :=
  ground.averageLimit.WeakStarLimitAt
    (fun index => ground.finiteAverageFunctional (ground.volumeSequence index)) atTop

def StateRealizationAt (state : GroundState) : Prop :=
  ground.VolumesExhaustAt ∧ ground.FiniteRestrictionsAt ∧
    ground.FiniteGroundVectorsAt ∧ ground.VectorWeakStarLimitAt state

def AdmissibleAt (interaction : Interaction) (state : GroundState) (gap : SpectralGap) : Prop :=
  ground.StateRealizationAt state ∧ ground.HamiltonianDynamicsAt interaction ∧
    ground.GroundBandsAt ∧ ground.GroundSplittingVanishesAt ∧ ground.UniformGapAt gap

theorem vector_limit_is_normalized_positive (state : GroundState)
    (realized : ground.StateRealizationAt state) :
    (ground.vectorLimit state).NormalizedPositiveAt := by
  rcases realized with ⟨exhausts, restrictions, vectors, converges⟩
  apply (ground.vectorLimit state).weak_star_limit_preserves_normalized_positivity
    _ atTop converges
  intro index
  exact (ground.finiteSector (ground.volumeSequence index)).restricted_vector_functional_normalized_positive
    _ (restrictions _ (exhausts.2.2 index)).1 _ (vectors _ (exhausts.2.2 index)).1

theorem average_limit_is_normalized_positive
    (exhausts : ground.VolumesExhaustAt) (restrictions : ground.FiniteRestrictionsAt)
    (bands : ground.GroundBandsAt) (converges : ground.AverageWeakStarLimitAt) :
    ground.averageLimit.NormalizedPositiveAt := by
  apply ground.averageLimit.weak_star_limit_preserves_normalized_positivity _ atTop converges
  intro index
  exact (ground.finiteSector (ground.volumeSequence index)).restricted_average_functional_normalized_positive
    _ (restrictions _ (exhausts.2.2 index)).1 (bands _ (exhausts.2.2 index))

theorem finite_ground_average_projection_identity (volume : Lattice) :
    (ground.finiteAverageFunctional volume).GroundAverageIdentityAt :=
  (ground.finiteSector volume).averageFunctional.pullback_preserves_ground_average_identity
    (ground.restriction volume) (ground.finiteSector volume).average_functional_ground_average_identity

theorem ground_average_limit_projection_identity (converges : ground.AverageWeakStarLimitAt) :
    ground.averageLimit.GroundAverageIdentityAt :=
  ground.averageLimit.weak_star_limit_preserves_ground_average_identity _ atTop converges
    (fun index => ground.finite_ground_average_projection_identity (ground.volumeSequence index))

theorem average_corrected_fermionic_bound_is_raw_bound
    (converges : ground.AverageWeakStarLimitAt) (first second : model.Operator) (bound : Real)
    (estimate : ‖ground.averageLimit.fermionic first second‖ ≤ bound) :
    ‖ground.averageLimit.expectation (first * second)‖ ≤ bound := by
  rwa [ground.averageLimit.symmetric_ground_average_removes_fermionic_correction
    (ground.ground_average_limit_projection_identity converges) first second] at estimate

theorem vanishing_finite_volume_error_transfers_bosonic_bound
    (state : GroundState) (converges : ground.VectorWeakStarLimitAt state)
    (first second : model.Operator) (bound : Real) (error : Nat → Real)
    (vanishes : Tendsto error atTop (nhds 0))
    (estimate : ∀ᶠ index in atTop,
      ‖(ground.finiteVectorFunctional (ground.volumeSequence index)).bosonic first second‖ ≤
        bound + error index) :
    ‖(ground.vectorLimit state).bosonic first second‖ ≤ bound := by
  have limit := ((ground.vectorLimit state).weak_star_limit_preserves_corrected_correlations
    _ atTop converges first second).1.norm
  simpa using le_of_tendsto_of_tendsto limit (tendsto_const_nhds.add vanishes) estimate

theorem vanishing_finite_volume_error_transfers_average_fermionic_bound
    (converges : ground.AverageWeakStarLimitAt)
    (first second : model.Operator) (bound : Real) (error : Nat → Real)
    (vanishes : Tendsto error atTop (nhds 0))
    (estimate : ∀ᶠ index in atTop,
      ‖(ground.finiteAverageFunctional (ground.volumeSequence index)).fermionic first second‖ ≤
        bound + error index) :
    ‖ground.averageLimit.expectation (first * second)‖ ≤ bound := by
  apply ground.average_corrected_fermionic_bound_is_raw_bound converges first second bound
  have limit := (ground.averageLimit.weak_star_limit_preserves_corrected_correlations
    _ atTop converges first second).2.norm
  simpa using le_of_tendsto_of_tendsto limit (tendsto_const_nhds.add vanishes) estimate

open scoped ComplexOrder Matrix in
theorem ground_bands_realize_finite_hamiltonian_dynamics
    (interaction : Interaction) (bands : ground.GroundBandsAt)
    (sourceDynamics : ground.HamiltonianDynamicsAt interaction)
    (volume : Lattice) (admissible : ground.admissibleVolume volume) :
    let dynamics := (ground.finiteSector volume).hamiltonianDynamics (bands volume admissible).1
    dynamics.RealTimeGeneratorAt ∧
      ∀ (time : Real) (observable : model.Operator),
        observable ∈ model.localAlgebra (ground.finiteSites volume) →
          ground.restriction volume
            (QuantumCommutator.finiteVolumeHeisenberg
              (model.finiteVolumeHamiltonian interaction (ground.finiteSites volume)) time observable) =
            (dynamics.unitaryAt time : Operator (ground.finiteSector volume).StateSpace) *
              ground.restriction volume observable *
              star (dynamics.unitaryAt time : Operator (ground.finiteSector volume).StateSpace) := by
  refine ⟨FiniteSpectralSector.hamiltonian_dynamics_real_generator _ _, ?_⟩
  intro time observable localized
  rw [(sourceDynamics.2.2.2 volume admissible).2 time observable localized]
  exact bounded_real_time_conjugation
    ((ground.finiteSector volume).boundedHamiltonian (bands volume admissible).1)
    time (ground.restriction volume observable)

open scoped ComplexOrder Matrix in
theorem nonnegative_finite_hamiltonian_realizes_heat_dynamics
    (volume : Lattice) (positive : (ground.finiteSector volume).hamiltonian.PosSemidef) :
    ((ground.finiteSector volume).hamiltonianDynamics positive.isHermitian).ImaginaryTimeGeneratorAt :=
  FiniteSpectralSector.hamiltonian_dynamics_imaginary_generator _ positive

end ThermodynamicGroundSectorData

namespace QuasiDegenerateGroundControl

open GroundSectorControls

def ExactKernelIdentificationAt (volume : Nat) : Prop :=
  KernelProjectionAt (quasiDegenerateDynamics volume).hamiltonian
    (quasiDegenerateSector volume).projectionOperator

theorem actual_finite_band_dynamics_do_not_require_exact_kernel :
    ActualQuasiDegenerateHamiltonianFamily ∧ ¬ ∃ volume, ExactKernelIdentificationAt volume := by
  refine ⟨actual_quasi_degenerate_band_is_not_exact_kernel.1, ?_⟩
  rintro ⟨volume, kernel⟩
  exact actual_quasi_degenerate_band_is_not_exact_kernel.2 volume kernel

end QuasiDegenerateGroundControl

end GroundSectorSemantics

/--
Paper-local physical vocabulary. The fields are data and predicates only;
none carries a proof of a desired conclusion.
-/
structure PaperFramework where
  selectedDescription : QuantumDescription
  selectedSystem : QuantumSystem
  selectedLattice : Lattice
  selectedInteraction : Interaction
  selectedHamiltonian : Hamiltonian
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : SpatialRegion
  targetRegion : SpatialRegion
  selectedRepresentation : Representation
  selectedGroundState : GroundState
  selectedGroundAverageState : GroundState
  finiteVolumeGroundState : Lattice → GroundState
  selectedGroundSector : GroundSector
  selectedGroundProjection : GroundProjection
  selectedGap : SpectralGap
  selectedPropagationBound : PropagationBound
  selectedCorrelationBound : CorrelationBound
  selectedTransformation : SymmetryTransformation
  selectedRegime : DynamicalRegime
  selectedModelFamily : ModelFamily
  operatorModel : QuantumSpinOperatorModel Interaction Observable SpatialRegion
  groundData : ThermodynamicGroundSectorData operatorModel
  finiteVolumeClusteringError : Lattice → Real
  correctedBosonicClusteringFormulaReadout :
    CorrectedBosonicClusteringFormulaReadout

  descriptionValidInRegime :
    QuantumDescription → DynamicalRegime → Prop
  descriptionModelsSystem :
    QuantumDescription → QuantumSystem → DynamicalRegime → Prop
  systemDefinedOnLattice :
    QuantumSystem → Lattice → Prop
  latticeHasGraphMetric :
    Lattice → Prop
  localHilbertSpacesFiniteDimensional :
    QuantumSystem → Lattice → Prop
  fermionicFockDescriptionAvailable :
    QuantumSystem → Lattice → Prop
  HamiltonianIsLocalSum :
    Hamiltonian → Interaction → Lattice → Prop
  interactionGovernsSystemAt :
    Interaction → QuantumSystem → DynamicalRegime → Prop
  dynamicsDefinedByHamiltonian :
    Hamiltonian → Interaction → DynamicalRegime → Prop

  powerLawInteractionAssumption :
    Interaction → Lattice → Prop
  exponentialInteractionAssumption :
    Interaction → Lattice → Prop
  finiteRangeInteraction :
    Interaction → Lattice → Prop
  interactionClassSelected :
    Interaction → InteractionClass → Prop

  timeSlicingYieldsCommutatorIntegralInequality :
    Hamiltonian → Interaction → Observable → Observable → Prop
  iterativeSupportChainExpansionConverges :
    Interaction → Observable → Observable → Prop
  powerLawChainSumsControlled :
    Interaction → Lattice → PropagationBound → Prop
  exponentialChainSumsControlled :
    Interaction → Lattice → PropagationBound → Prop
  powerLawLiebRobinsonBoundCalculated :
    Interaction → Observable → Observable → SpatialRegion → SpatialRegion →
      PropagationBound → Prop
  exponentialLiebRobinsonBoundCalculated :
    Interaction → Observable → Observable → SpatialRegion → SpatialRegion →
      PropagationBound → Prop
  propagationBoundStateIndependent :
    PropagationBound → Prop
  exponentialBoundSuppressesOutsideCone :
    PropagationBound → SpatialRegion → SpatialRegion → Prop
  powerLawBoundHasAlgebraicSpatialTail :
    PropagationBound → SpatialRegion → SpatialRegion → Prop
  finiteInformationVelocityInterpreted :
    QuantumSystem → Interaction → PropagationBound → Prop
  complexTimePropagationBoundEstablished :
    Interaction → PropagationBound → Prop

  groundStateSpectralDecompositionCalculated :
    GroundState → GroundSector → Hamiltonian → Prop
  gaussianFrequencyFilterLemmaCalculated :
    SpectralGap → Prop
  negativeFrequencyPartExtracted :
    GroundState → GroundProjection → Observable → Observable → Prop
  groundSectorContributionSeparated :
    GroundState → GroundProjection → Observable → Observable → Prop
  finitePropagationControlsRealTimeIntegral :
    PropagationBound → SpectralGap → CorrelationBound → Prop
  decayParameterOptimized :
    SpectralGap → PropagationBound → CorrelationBound → Prop
  filteringUsesOnlyRealTimePropagation :
    PropagationBound → Prop

  selfSimilarityTransformationsExist :
    QuantumSystem → GroundSector → SymmetryTransformation → Prop
  distantSymmetryCopiesPreserveHamiltonian :
    SymmetryTransformation → Hamiltonian → Observable → Prop
  priorCorrelationDecayToZero :
    Observable → Observable → Prop
  selfSimilarityForcesGroundSectorMatrixElementsToVanish :
    GroundSector → GroundProjection → Observable → Prop
  modelFamilyRealizedBySystem :
    ModelFamily → QuantumSystem → Prop
  globalUOneSymmetry :
    ModelFamily → Hamiltonian → Prop
  latticeDimensionBelowTwo :
    Lattice → Prop
  observableTransformsAsUOneVector :
    Observable → Prop
  importedStretchedExponentialDecay :
    ModelFamily → Observable → Observable → CorrelationBound → Prop
  translationProvidesSelfSimilarity :
    ModelFamily → SymmetryTransformation → Prop
  modelCorrelationUpgradedToExponential :
    ModelFamily → Observable → Observable → CorrelationBound → Prop

  finiteVolumeGroundDegeneracySmallRelativeToVolume :
    GroundSector → Lattice → Prop
  finiteVolumeDistantCopiesSatisfyMatrixEstimate :
    GroundSector → Observable → CorrelationBound → Prop
  infiniteDegeneracyExtensionCalculated :
    GroundSector → Observable → Observable → CorrelationBound → Prop

  optimalExponentialRateFinite :
    SpectralGap → PropagationBound → CorrelationBound → Prop
  clusteringImpliesGap :
    CorrelationBound → SpectralGap → Prop
  everyGappedBosonicCorrelationDecaysWithoutCorrection :
    GroundSector → Observable → Observable → Prop

namespace PaperFramework

variable (framework : PaperFramework)

local instance : CStarAlgebra framework.operatorModel.Operator := framework.operatorModel.operatorAlgebra

def groundSectorAtBottomOfSpectrum (sector : GroundSector) (hamiltonian : Hamiltonian) : Prop :=
  sector = framework.selectedGroundSector ∧ hamiltonian = framework.selectedHamiltonian ∧
    framework.groundData.GroundBandsAt

def finiteVolumeGroundSplittingVanishes (sector : GroundSector) (hamiltonian : Hamiltonian) : Prop :=
  sector = framework.selectedGroundSector ∧ hamiltonian = framework.selectedHamiltonian ∧
    framework.groundData.GroundSplittingVanishesAt

def gapPositive (_framework : PaperFramework) (gap : SpectralGap) : Prop := 0 < gap.value

def gapSeparatesGroundSectorUniformlyInVolume (gap : SpectralGap)
    (sector : GroundSector) (hamiltonian : Hamiltonian) : Prop :=
  sector = framework.selectedGroundSector ∧ hamiltonian = framework.selectedHamiltonian ∧
    framework.groundData.UniformGapAt gap

def representationImplementsHamiltonianDynamics (representation : Representation)
    (hamiltonian : Hamiltonian) (interaction : Interaction) : Prop :=
  representation = framework.selectedRepresentation ∧ hamiltonian = framework.selectedHamiltonian ∧
    framework.groundData.HamiltonianDynamicsAt interaction

def stateIsInfiniteVolumeGroundState (state : GroundState) (sector : GroundSector)
    (representation : Representation) : Prop :=
  sector = framework.selectedGroundSector ∧ representation = framework.selectedRepresentation ∧
    framework.groundData.StateRealizationAt state

def projectionProjectsOntoGroundSector (projection : GroundProjection) (sector : GroundSector)
    (representation : Representation) : Prop :=
  projection = framework.selectedGroundProjection ∧ sector = framework.selectedGroundSector ∧
    representation = framework.selectedRepresentation ∧ framework.groundData.GroundBandsAt

def finiteVolumeGroundExpectationsWeakStarConverge (state : GroundState) (sector : GroundSector) : Prop :=
  sector = framework.selectedGroundSector ∧ framework.groundData.VectorWeakStarLimitAt state

def finiteVolumeAdmissible (volume : Lattice) : Prop := framework.groundData.admissibleVolume volume

def finiteGroundDegeneracy (sector : GroundSector) : Prop :=
  sector = framework.selectedGroundSector ∧ framework.groundData.FiniteGroundDegeneracyAt

def observableLocalizedIn (observable : Observable) (region : SpatialRegion) : Prop :=
  framework.operatorModel.LocalizedIn observable region

def regionsDisjoint (first second : SpatialRegion) : Prop :=
  Disjoint (framework.operatorModel.sites first) (framework.operatorModel.sites second)

def regionsMetricSeparatedAt (first second : SpatialRegion) (regime : DynamicalRegime) : Prop :=
  regime = framework.selectedRegime ∧ 0 < framework.groundData.supportDistance first second

def observablesFormBosonicPair (first second : Observable) : Prop :=
  Commute (framework.operatorModel.observable first) (framework.operatorModel.observable second)

def observablesFormFermionicPair (first second : Observable) : Prop :=
  framework.operatorModel.observable first * framework.operatorModel.observable second +
    framework.operatorModel.observable second * framework.operatorModel.observable first = 0

def separatedBosonicObservablesCommute (first second : Observable)
    (source target : SpatialRegion) : Prop :=
  framework.observableLocalizedIn first source ∧ framework.observableLocalizedIn second target ∧
    framework.regionsDisjoint source target ∧ framework.observablesFormBosonicPair first second

def separatedFermionicObservablesAnticommute (first second : Observable)
    (source target : SpatialRegion) : Prop :=
  framework.observableLocalizedIn first source ∧ framework.observableLocalizedIn second target ∧
    framework.regionsDisjoint source target ∧ framework.observablesFormFermionicPair first second

def decayBoundValueAt (bound : CorrelationBound) (distance : Real) : Real :=
  match framework.correctedBosonicClusteringFormulaReadout.selectedInteractionClass with
  | .powerLaw => framework.correctedBosonicClusteringFormulaReadout.constantValue *
      Real.rpow (1 + distance) (-bound.decayRate)
  | .exponential => framework.correctedBosonicClusteringFormulaReadout.constantValue *
      Real.exp (-bound.decayRate * distance)

def PositiveDecayParametersAt (bound : CorrelationBound) : Prop :=
  0 < bound.decayRate ∧ 0 ≤ framework.correctedBosonicClusteringFormulaReadout.constantValue

def ClusteringParametersAt (gap : SpectralGap) (propagation : PropagationBound)
    (bound : CorrelationBound) : Prop :=
  let readout := framework.correctedBosonicClusteringFormulaReadout
  readout.gapValue = gap.value ∧ readout.decayRateValue = bound.decayRate ∧
    (match readout.selectedInteractionClass with
    | .powerLaw => readout.etaValue = propagation.decayParameter ∧
        readout.etaVelocityValue = propagation.velocityScale
    | .exponential => readout.muValue = propagation.decayParameter ∧
        readout.muVelocityValue = propagation.velocityScale)

def correctedBosonicClusteringFormulaRepresentsAt
    (readout : CorrectedBosonicClusteringFormulaReadout) (interaction : Interaction)
    (state : GroundState) (projection : GroundProjection) (first second : Observable)
    (source target : SpatialRegion) (gap : SpectralGap) (propagation : PropagationBound)
    (bound : CorrelationBound) : Prop :=
  interaction = framework.selectedInteraction ∧ projection = framework.selectedGroundProjection ∧
    readout.gapValue = gap.value ∧ readout.decayRateValue = bound.decayRate ∧
    (match readout.selectedInteractionClass with
    | .powerLaw => readout.etaValue = propagation.decayParameter ∧
        readout.etaVelocityValue = propagation.velocityScale
    | .exponential => readout.muValue = propagation.decayParameter ∧
        readout.muVelocityValue = propagation.velocityScale) ∧
    readout.selectedDistanceValue = framework.groundData.supportDistance source target ∧
    readout.bosonicCorrelationValueAt readout.selectedDistanceValue =
      (framework.groundData.vectorLimit state).expectation
        (framework.operatorModel.observable first * framework.operatorModel.observable second) ∧
    readout.forwardGroundSectorValueAt readout.selectedDistanceValue =
      (framework.groundData.vectorLimit state).groundTerm
        (framework.operatorModel.observable first) (framework.operatorModel.observable second) ∧
    readout.reverseGroundSectorValueAt readout.selectedDistanceValue =
      (framework.groundData.vectorLimit state).groundTerm
        (framework.operatorModel.observable second) (framework.operatorModel.observable first)

def bosonicGroundSectorCorrectionSpecified (state : GroundState) (sector : GroundSector)
    (projection : GroundProjection) (first second : Observable) : Prop :=
  sector = framework.selectedGroundSector ∧ projection = framework.selectedGroundProjection ∧
    Tendsto (fun index =>
      (framework.groundData.finiteVectorFunctional (framework.groundData.volumeSequence index)).bosonic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)) atTop
      (nhds ((framework.groundData.vectorLimit state).bosonic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)))

def fermionicGroundSectorCorrectionSpecified (state : GroundState) (sector : GroundSector)
    (projection : GroundProjection) (first second : Observable) : Prop :=
  sector = framework.selectedGroundSector ∧ projection = framework.selectedGroundProjection ∧
    Tendsto (fun index =>
      (framework.groundData.finiteVectorFunctional (framework.groundData.volumeSequence index)).fermionic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)) atTop
      (nhds ((framework.groundData.vectorLimit state).fermionic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)))

def bosonicCorrectedCorrelationBoundCalculated (state : GroundState) (projection : GroundProjection)
    (first second : Observable) (source target : SpatialRegion) (gap : SpectralGap)
    (propagation : PropagationBound) (bound : CorrelationBound) : Prop :=
  projection = framework.selectedGroundProjection ∧ framework.ClusteringParametersAt gap propagation bound ∧
    framework.PositiveDecayParametersAt bound ∧
      ‖(framework.groundData.vectorLimit state).bosonic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)‖ ≤
      framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

def fermionicCorrectedCorrelationBoundCalculated (state : GroundState) (projection : GroundProjection)
    (first second : Observable) (source target : SpatialRegion) (gap : SpectralGap)
    (propagation : PropagationBound) (bound : CorrelationBound) : Prop :=
  projection = framework.selectedGroundProjection ∧ framework.ClusteringParametersAt gap propagation bound ∧
    framework.PositiveDecayParametersAt bound ∧
      ‖(framework.groundData.vectorLimit state).fermionic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second)‖ ≤
      framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

def bosonicCorrectedCorrelationDecays (bound : CorrelationBound) (source target : SpatialRegion) : Prop :=
  framework.PositiveDecayParametersAt bound ∧
    ‖(framework.groundData.vectorLimit framework.selectedGroundState).bosonic
      (framework.operatorModel.observable framework.sourceObservable)
      (framework.operatorModel.observable framework.targetObservable)‖ ≤
    framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

def finiteVolumeBosonicCorrectedClusteringAt (state : GroundState) (bound : CorrelationBound) : Prop :=
  (∃ volume, framework.finiteVolumeAdmissible volume ∧ state = framework.finiteVolumeGroundState volume) ∧
    ∀ volume, framework.finiteVolumeAdmissible volume → state = framework.finiteVolumeGroundState volume →
      ‖(framework.groundData.finiteVectorFunctional volume).bosonic
        (framework.operatorModel.observable framework.sourceObservable)
        (framework.operatorModel.observable framework.targetObservable)‖ ≤
      framework.decayBoundValueAt bound
        (framework.groundData.supportDistance framework.sourceRegion framework.targetRegion) +
        framework.finiteVolumeClusteringError volume

def finiteVolumeClusteringEstimateUniform (family : Lattice → GroundState) (bound : CorrelationBound) : Prop :=
  family = framework.finiteVolumeGroundState ∧ framework.PositiveDecayParametersAt bound ∧
    (∀ volume, framework.finiteVolumeAdmissible volume → 0 ≤ framework.finiteVolumeClusteringError volume) ∧
      Tendsto (fun index => framework.finiteVolumeClusteringError
        (framework.groundData.volumeSequence index)) atTop (nhds 0)

def selectedGroundStateThermodynamicLimitOf (state : GroundState) (family : Lattice → GroundState) : Prop :=
  family = framework.finiteVolumeGroundState ∧ framework.groundData.VectorWeakStarLimitAt state

def normalizedGroundAverageProjectionIdentity (projection : GroundProjection)
    (first second : Observable) : Prop :=
  projection = framework.selectedGroundProjection ∧ framework.groundData.AverageWeakStarLimitAt ∧
    framework.groundData.averageLimit.groundTerm
        (framework.operatorModel.observable first) (framework.operatorModel.observable second) =
      framework.groundData.averageLimit.groundTerm
        (framework.operatorModel.observable second) (framework.operatorModel.observable first)

def FermionicGroundAverageCorrectedBoundAt (first second : Observable)
    (source target : SpatialRegion) (bound : CorrelationBound) : Prop :=
  framework.PositiveDecayParametersAt bound ∧
    ‖framework.groundData.averageLimit.fermionic
      (framework.operatorModel.observable first) (framework.operatorModel.observable second)‖ ≤
    framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

def fermionicUnsubtractedCorrelationDecays (state : GroundState) (first second : Observable)
    (source target : SpatialRegion) (bound : CorrelationBound) : Prop :=
  state = framework.selectedGroundAverageState ∧ framework.PositiveDecayParametersAt bound ∧
    ‖framework.groundData.averageLimit.expectation
      (framework.operatorModel.observable first * framework.operatorModel.observable second)‖ ≤
    framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

def unsubtractedBosonicCorrelationDecays (state : GroundState) (first second : Observable)
    (source target : SpatialRegion) (bound : CorrelationBound) : Prop :=
  framework.PositiveDecayParametersAt bound ∧
    ‖(framework.groundData.vectorLimit state).expectation
      (framework.operatorModel.observable first * framework.operatorModel.observable second)‖ ≤
    framework.decayBoundValueAt bound (framework.groundData.supportDistance source target)

theorem represented_profile_is_actual_corrected_correlation
    (readout : CorrectedBosonicClusteringFormulaReadout) (interaction : Interaction)
    (state : GroundState) (projection : GroundProjection) (first second : Observable)
    (source target : SpatialRegion) (gap : SpectralGap) (propagation : PropagationBound)
    (bound : CorrelationBound)
    (represented : framework.correctedBosonicClusteringFormulaRepresentsAt readout interaction state projection
      first second source target gap propagation bound) :
    readout.CorrectedCorrelationValueAt readout.selectedDistanceValue =
      (framework.groundData.vectorLimit state).bosonic
        (framework.operatorModel.observable first) (framework.operatorModel.observable second) := by
  rcases represented with ⟨_interaction, _projection, _gap, _rate, _propagation, _distance, raw, forward, reverse⟩
  simp only [CorrectedBosonicClusteringFormulaReadout.CorrectedCorrelationValueAt,
    QuantumGroundSector.ProjectedCorrelationFunctional.bosonic, raw, forward, reverse]

theorem decay_bound_matches_readout (bound : CorrelationBound)
    (rate : framework.correctedBosonicClusteringFormulaReadout.decayRateValue = bound.decayRate)
    (distance : Real) :
    framework.decayBoundValueAt bound distance =
      framework.correctedBosonicClusteringFormulaReadout.boundValueAt distance := by
  cases selected : framework.correctedBosonicClusteringFormulaReadout.selectedInteractionClass <;>
    simp_all [decayBoundValueAt, CorrectedBosonicClusteringFormulaReadout.boundValueAt,
      CorrectedBosonicClusteringFormulaReadout.decayRateValue]

def LocalQuantumSystemSetup : Prop :=
  framework.descriptionValidInRegime
      framework.selectedDescription framework.selectedRegime ∧
    framework.descriptionModelsSystem
        framework.selectedDescription framework.selectedSystem
          framework.selectedRegime ∧
      framework.systemDefinedOnLattice
          framework.selectedSystem framework.selectedLattice ∧
        framework.latticeHasGraphMetric framework.selectedLattice ∧
          framework.localHilbertSpacesFiniteDimensional
              framework.selectedSystem framework.selectedLattice ∧
            framework.fermionicFockDescriptionAvailable
                framework.selectedSystem framework.selectedLattice ∧
              framework.HamiltonianIsLocalSum
                  framework.selectedHamiltonian framework.selectedInteraction
                    framework.selectedLattice ∧
                framework.interactionGovernsSystemAt
                    framework.selectedInteraction framework.selectedSystem
                      framework.selectedRegime ∧
                  framework.dynamicsDefinedByHamiltonian
                    framework.selectedHamiltonian framework.selectedInteraction
                      framework.selectedRegime

def UniformGapSetup : Prop :=
  framework.LocalQuantumSystemSetup ∧
    framework.groundSectorAtBottomOfSpectrum
        framework.selectedGroundSector framework.selectedHamiltonian ∧
      framework.finiteVolumeGroundSplittingVanishes
          framework.selectedGroundSector framework.selectedHamiltonian ∧
        framework.gapPositive framework.selectedGap ∧
          framework.gapSeparatesGroundSectorUniformlyInVolume
              framework.selectedGap framework.selectedGroundSector
                framework.selectedHamiltonian ∧
            framework.representationImplementsHamiltonianDynamics
                framework.selectedRepresentation framework.selectedHamiltonian
                  framework.selectedInteraction ∧
              framework.stateIsInfiniteVolumeGroundState
                  framework.selectedGroundState framework.selectedGroundSector
                    framework.selectedRepresentation ∧
                framework.projectionProjectsOntoGroundSector
                    framework.selectedGroundProjection
                      framework.selectedGroundSector
                        framework.selectedRepresentation ∧
                  framework.finiteVolumeGroundExpectationsWeakStarConverge
                    framework.selectedGroundState
                      framework.selectedGroundSector

theorem actual_ground_sector_realizes_uniform_gap_setup
    (localSystem : framework.LocalQuantumSystemSetup)
    (ground : framework.groundData.AdmissibleAt framework.selectedInteraction
      framework.selectedGroundState framework.selectedGap) : framework.UniformGapSetup := by
  rcases ground with ⟨state, dynamics, bands, splitting, gap⟩
  exact ⟨localSystem, ⟨rfl, rfl, bands⟩, ⟨rfl, rfl, splitting⟩, gap.1,
    ⟨rfl, rfl, gap⟩, ⟨rfl, rfl, dynamics⟩, ⟨rfl, rfl, state⟩,
    ⟨rfl, rfl, rfl, bands⟩, ⟨rfl, state.2.2.2⟩⟩

theorem uniform_gap_setup_retains_actual_ground_sector (setup : framework.UniformGapSetup) :
    framework.groundData.AdmissibleAt framework.selectedInteraction
      framework.selectedGroundState framework.selectedGap := by
  rcases setup with ⟨_localSystem, bands, splitting, _positive, gap, dynamics, state, _projection, _limit⟩
  exact ⟨state.2.2, dynamics.2.2, bands.2.2, splitting.2.2, gap.2.2⟩

def ObservableSeparationSetup : Prop :=
  framework.observableLocalizedIn
      framework.sourceObservable framework.sourceRegion ∧
    framework.observableLocalizedIn
        framework.targetObservable framework.targetRegion ∧
      framework.regionsDisjoint
          framework.sourceRegion framework.targetRegion ∧
        framework.regionsMetricSeparatedAt
          framework.sourceRegion framework.targetRegion framework.selectedRegime

def PropagationDerivationSetup : Prop :=
  framework.LocalQuantumSystemSetup ∧
    framework.ObservableSeparationSetup

def SupportChainCalculation : Prop :=
  framework.PropagationDerivationSetup →
    framework.timeSlicingYieldsCommutatorIntegralInequality
        framework.selectedHamiltonian framework.selectedInteraction
          framework.sourceObservable framework.targetObservable ∧
      framework.iterativeSupportChainExpansionConverges
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable

def PowerLawPropagationSetup : Prop :=
  framework.PropagationDerivationSetup ∧
    framework.powerLawInteractionAssumption
        framework.selectedInteraction framework.selectedLattice ∧
      framework.interactionClassSelected
        framework.selectedInteraction .powerLaw

def PowerLawPropagationCalculation : Prop :=
  framework.PowerLawPropagationSetup →
    framework.timeSlicingYieldsCommutatorIntegralInequality
        framework.selectedHamiltonian framework.selectedInteraction
          framework.sourceObservable framework.targetObservable →
      framework.iterativeSupportChainExpansionConverges
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable →
        framework.powerLawChainSumsControlled
            framework.selectedInteraction framework.selectedLattice
              framework.selectedPropagationBound ∧
          framework.powerLawLiebRobinsonBoundCalculated
              framework.selectedInteraction framework.sourceObservable
                framework.targetObservable framework.sourceRegion
                  framework.targetRegion framework.selectedPropagationBound ∧
            framework.propagationBoundStateIndependent
              framework.selectedPropagationBound ∧
              framework.powerLawBoundHasAlgebraicSpatialTail
                framework.selectedPropagationBound framework.sourceRegion
                  framework.targetRegion

def PowerLawPropagationInterpretation : Prop :=
  framework.PowerLawPropagationSetup →
    framework.powerLawLiebRobinsonBoundCalculated
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable framework.sourceRegion
            framework.targetRegion framework.selectedPropagationBound →
      framework.propagationBoundStateIndependent
          framework.selectedPropagationBound →
        framework.powerLawBoundHasAlgebraicSpatialTail
            framework.selectedPropagationBound framework.sourceRegion
              framework.targetRegion →
          framework.finiteInformationVelocityInterpreted
            framework.selectedSystem framework.selectedInteraction
              framework.selectedPropagationBound

def EstablishedPowerLawPropagation : Prop :=
  framework.PowerLawPropagationSetup ∧
    framework.powerLawChainSumsControlled
        framework.selectedInteraction framework.selectedLattice
          framework.selectedPropagationBound ∧
      framework.powerLawLiebRobinsonBoundCalculated
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable framework.sourceRegion
              framework.targetRegion framework.selectedPropagationBound ∧
        framework.propagationBoundStateIndependent
            framework.selectedPropagationBound ∧
          framework.powerLawBoundHasAlgebraicSpatialTail
            framework.selectedPropagationBound framework.sourceRegion
              framework.targetRegion ∧
            framework.finiteInformationVelocityInterpreted
              framework.selectedSystem framework.selectedInteraction
                framework.selectedPropagationBound

theorem support_chain_iteration_establishes_power_law_propagation
    (setup : framework.PowerLawPropagationSetup)
    (supportChain : framework.SupportChainCalculation)
    (calculation : framework.PowerLawPropagationCalculation)
    (interpretation : framework.PowerLawPropagationInterpretation) :
    framework.EstablishedPowerLawPropagation := by
  have chain := supportChain setup.1
  have result := calculation setup chain.1 chain.2
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1, result.2.2.2,
      interpretation setup result.2.1 result.2.2.1 result.2.2.2⟩

def ExponentialPropagationSetup : Prop :=
  framework.PropagationDerivationSetup ∧
    framework.exponentialInteractionAssumption
        framework.selectedInteraction framework.selectedLattice ∧
      framework.interactionClassSelected
        framework.selectedInteraction .exponential

def ExponentialPropagationCalculation : Prop :=
  framework.ExponentialPropagationSetup →
    framework.timeSlicingYieldsCommutatorIntegralInequality
        framework.selectedHamiltonian framework.selectedInteraction
          framework.sourceObservable framework.targetObservable →
      framework.iterativeSupportChainExpansionConverges
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable →
        framework.exponentialChainSumsControlled
            framework.selectedInteraction framework.selectedLattice
              framework.selectedPropagationBound ∧
          framework.exponentialLiebRobinsonBoundCalculated
              framework.selectedInteraction framework.sourceObservable
                framework.targetObservable framework.sourceRegion
                  framework.targetRegion framework.selectedPropagationBound ∧
            framework.propagationBoundStateIndependent
                framework.selectedPropagationBound ∧
              framework.exponentialBoundSuppressesOutsideCone
                framework.selectedPropagationBound framework.sourceRegion
                  framework.targetRegion

def PropagationInterpretation : Prop :=
  framework.ExponentialPropagationSetup →
    framework.exponentialLiebRobinsonBoundCalculated
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable framework.sourceRegion
            framework.targetRegion framework.selectedPropagationBound →
      framework.propagationBoundStateIndependent
          framework.selectedPropagationBound →
        framework.exponentialBoundSuppressesOutsideCone
            framework.selectedPropagationBound framework.sourceRegion
              framework.targetRegion →
          framework.finiteInformationVelocityInterpreted
            framework.selectedSystem framework.selectedInteraction
              framework.selectedPropagationBound

def EstablishedExponentialPropagation : Prop :=
  framework.ExponentialPropagationSetup ∧
    framework.exponentialChainSumsControlled
        framework.selectedInteraction framework.selectedLattice
          framework.selectedPropagationBound ∧
      framework.exponentialLiebRobinsonBoundCalculated
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable framework.sourceRegion
              framework.targetRegion framework.selectedPropagationBound ∧
        framework.propagationBoundStateIndependent
            framework.selectedPropagationBound ∧
          framework.exponentialBoundSuppressesOutsideCone
              framework.selectedPropagationBound framework.sourceRegion
                framework.targetRegion ∧
            framework.finiteInformationVelocityInterpreted
              framework.selectedSystem framework.selectedInteraction
                framework.selectedPropagationBound

theorem support_chain_iteration_establishes_exponential_propagation
    (setup : framework.ExponentialPropagationSetup)
    (supportChain : framework.SupportChainCalculation)
    (calculation : framework.ExponentialPropagationCalculation)
    (interpretation : framework.PropagationInterpretation) :
    framework.EstablishedExponentialPropagation := by
  have chain := supportChain setup.1
  have result := calculation setup chain.1 chain.2
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1, result.2.2.2,
      interpretation setup result.2.1 result.2.2.1 result.2.2.2⟩

/--
Raw source premises for original v3 pp. 1-2, 6, and 18-22. The exponential
setup, time-sliced support-chain calculation, chain resummation, explicit
bound, and physical velocity interpretation remain separate; no established
propagation endpoint is stored.
-/
def HastingsKomaFiniteVelocityDerivationObtains
    (framework : PaperFramework) :
    HastingsKomaFiniteVelocityDerivation -> Prop
  | .exponentialTimeSlicingAndSupportChainIteration =>
      framework.ExponentialPropagationSetup ∧
        framework.SupportChainCalculation ∧
          framework.ExponentialPropagationCalculation ∧
            framework.PropagationInterpretation

def SpectralFilteringSetup : Prop :=
  framework.UniformGapSetup ∧
    framework.ObservableSeparationSetup

def SpectralFilteringCalculation : Prop :=
  framework.SpectralFilteringSetup →
    framework.groundStateSpectralDecompositionCalculated
        framework.selectedGroundState framework.selectedGroundSector
          framework.selectedHamiltonian →
      framework.gaussianFrequencyFilterLemmaCalculated framework.selectedGap →
        framework.negativeFrequencyPartExtracted
            framework.selectedGroundState framework.selectedGroundProjection
              framework.sourceObservable framework.targetObservable ∧
          framework.groundSectorContributionSeparated
            framework.selectedGroundState framework.selectedGroundProjection
              framework.sourceObservable framework.targetObservable

def EstablishedSpectralFiltering : Prop :=
  framework.SpectralFilteringSetup ∧
    framework.groundStateSpectralDecompositionCalculated
        framework.selectedGroundState framework.selectedGroundSector
          framework.selectedHamiltonian ∧
      framework.gaussianFrequencyFilterLemmaCalculated framework.selectedGap ∧
        framework.negativeFrequencyPartExtracted
            framework.selectedGroundState framework.selectedGroundProjection
              framework.sourceObservable framework.targetObservable ∧
          framework.groundSectorContributionSeparated
            framework.selectedGroundState framework.selectedGroundProjection
              framework.sourceObservable framework.targetObservable

theorem gaussian_filter_separates_excited_and_ground_sector_terms
    (setup : framework.SpectralFilteringSetup)
    (spectral :
      framework.groundStateSpectralDecompositionCalculated
        framework.selectedGroundState framework.selectedGroundSector
          framework.selectedHamiltonian)
    (filterLemma :
      framework.gaussianFrequencyFilterLemmaCalculated framework.selectedGap)
    (calculation : framework.SpectralFilteringCalculation) :
    framework.EstablishedSpectralFiltering := by
  have result := calculation setup spectral filterLemma
  exact ⟨setup, spectral, filterLemma, result.1, result.2⟩

def BosonicClusteringSetup : Prop :=
  (framework.EstablishedPowerLawPropagation ∨
      framework.EstablishedExponentialPropagation) ∧
    framework.EstablishedSpectralFiltering ∧
      framework.observablesFormBosonicPair
        framework.sourceObservable framework.targetObservable ∧
        framework.separatedBosonicObservablesCommute
          framework.sourceObservable framework.targetObservable
            framework.sourceRegion framework.targetRegion

theorem bosonic_setup_derives_actual_corrected_limit (setup : framework.BosonicClusteringSetup) :
    framework.bosonicGroundSectorCorrectionSpecified framework.selectedGroundState framework.selectedGroundSector
      framework.selectedGroundProjection framework.sourceObservable framework.targetObservable := by
  have ground := framework.uniform_gap_setup_retains_actual_ground_sector setup.2.1.1.1
  exact ⟨rfl, rfl,
    ((framework.groundData.vectorLimit framework.selectedGroundState).weak_star_limit_preserves_corrected_correlations
      _ Filter.atTop ground.1.2.2.2
      (framework.operatorModel.observable framework.sourceObservable)
      (framework.operatorModel.observable framework.targetObservable)).1⟩

/--
The selected scalar corrected-clustering readout is attached to the exact
interaction, ground state, projection, observable pair, supports, gap,
propagation bound, and correlation bound used by the paper-local route. The
formula remains Hastings-Koma-local rather than entering the shared
`SpectralGapClustering` interface.
-/
def CorrectedBosonicClusteringFormulaAt : Prop :=
  framework.interactionClassSelected framework.selectedInteraction
      framework.correctedBosonicClusteringFormulaReadout.selectedInteractionClass /\
    framework.correctedBosonicClusteringFormulaRepresentsAt
        framework.correctedBosonicClusteringFormulaReadout
          framework.selectedInteraction framework.selectedGroundState
            framework.selectedGroundProjection framework.sourceObservable
              framework.targetObservable framework.sourceRegion
                framework.targetRegion framework.selectedGap
                  framework.selectedPropagationBound
                    framework.selectedCorrelationBound /\
      framework.correctedBosonicClusteringFormulaReadout.SourceFormulaAt

theorem corrected_formula_derives_actual_bosonic_bound
    (formula : framework.CorrectedBosonicClusteringFormulaAt) :
    framework.bosonicCorrectedCorrelationBoundCalculated
      framework.selectedGroundState framework.selectedGroundProjection
      framework.sourceObservable framework.targetObservable framework.sourceRegion framework.targetRegion
      framework.selectedGap framework.selectedPropagationBound framework.selectedCorrelationBound := by
  rcases formula with ⟨_selectedClass, represented, source⟩
  have actual := framework.represented_profile_is_actual_corrected_correlation _ _ _ _ _ _ _ _ _ _ _ represented
  rcases represented with ⟨_interaction, projection, gap, rate, propagation, distance, _raw, _forward, _reverse⟩
  have positive := framework.correctedBosonicClusteringFormulaReadout.source_formula_positive_decay_parameters source
  have selectedBound := framework.correctedBosonicClusteringFormulaReadout.source_formula_bounds_actual_domain
    source _ source.1.2.1
  rw [actual] at selectedBound
  refine ⟨projection, ⟨gap, rate, propagation⟩, ⟨rate ▸ positive.1, positive.2⟩, ?_⟩
  rw [framework.decay_bound_matches_readout _ rate, ← distance]
  exact selectedBound

/--
The finite-volume route used in the proof of the infinite-volume bosonic
bound. Pointwise finite-volume control, uniformity, and the selected weak-star
limit are deliberately separate premises.
-/
def FiniteVolumeThermodynamicSetup : Prop :=
  framework.BosonicClusteringSetup ∧
    framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound ∧
      framework.decayParameterOptimized
          framework.selectedGap framework.selectedPropagationBound
            framework.selectedCorrelationBound ∧
        framework.finiteVolumeAdmissible framework.selectedLattice ∧
          (∀ volume,
            framework.finiteVolumeAdmissible volume →
              framework.finiteVolumeBosonicCorrectedClusteringAt
                (framework.finiteVolumeGroundState volume)
                  framework.selectedCorrelationBound) ∧
            framework.finiteVolumeClusteringEstimateUniform
                framework.finiteVolumeGroundState
                  framework.selectedCorrelationBound ∧
              framework.selectedGroundStateThermodynamicLimitOf
                framework.selectedGroundState
                  framework.finiteVolumeGroundState

def FiniteVolumeThermodynamicTransfer : Prop :=
  framework.FiniteVolumeThermodynamicSetup →
    framework.bosonicCorrectedCorrelationDecays
      framework.selectedCorrelationBound framework.sourceRegion
        framework.targetRegion

theorem actual_weak_star_semantics_supply_finite_volume_transfer :
    framework.FiniteVolumeThermodynamicTransfer := by
  rintro ⟨bosonic, _integral, _optimization, _selectedAdmissible, everyFinite, uniform, limit⟩
  have ground := framework.uniform_gap_setup_retains_actual_ground_sector bosonic.2.1.1.1
  refine ⟨uniform.2.1, ?_⟩
  apply framework.groundData.vanishing_finite_volume_error_transfers_bosonic_bound
    framework.selectedGroundState limit.2
    (framework.operatorModel.observable framework.sourceObservable)
    (framework.operatorModel.observable framework.targetObservable) _
    (fun index => framework.finiteVolumeClusteringError (framework.groundData.volumeSequence index))
    uniform.2.2.2
  exact Filter.Eventually.of_forall fun index =>
    (everyFinite _ (ground.1.1.2.2 index)).2 _ (ground.1.1.2.2 index) rfl

def EstablishedFiniteVolumeThermodynamicClustering : Prop :=
  framework.FiniteVolumeThermodynamicSetup ∧
    framework.bosonicCorrectedCorrelationDecays
      framework.selectedCorrelationBound framework.sourceRegion
        framework.targetRegion

def toFiniteVolumeLimitContext :
    FiniteVolumeLimitContext Lattice GroundState CorrelationBound where
  finiteDescription := framework.finiteVolumeGroundState
  limitingDescription := framework.selectedGroundState
  volumeAdmissible := framework.finiteVolumeAdmissible
  finiteFamilyAdmissibleFor := fun family property =>
    family = framework.finiteVolumeGroundState ∧
      property = framework.selectedCorrelationBound ∧
        framework.BosonicClusteringSetup ∧
          framework.finitePropagationControlsRealTimeIntegral
              framework.selectedPropagationBound framework.selectedGap
                property ∧
            framework.decayParameterOptimized
              framework.selectedGap framework.selectedPropagationBound
                property ∧
              framework.finiteVolumeAdmissible framework.selectedLattice
  finiteHasPropertyAt :=
    framework.finiteVolumeBosonicCorrectedClusteringAt
  limitHasPropertyAt := fun state property =>
    state = framework.selectedGroundState ∧
      framework.bosonicCorrectedCorrelationDecays
        property framework.sourceRegion framework.targetRegion
  uniformInVolume := fun family property =>
    family = framework.finiteVolumeGroundState ∧
      property = framework.selectedCorrelationBound ∧
        framework.finiteVolumeClusteringEstimateUniform family property
  thermodynamicLimitOf :=
    framework.selectedGroundStateThermodynamicLimitOf

theorem finite_volume_setup_realizes_shared_thermodynamic_transfer_setup
    (setup : framework.FiniteVolumeThermodynamicSetup) :
    framework.toFiniteVolumeLimitContext.ThermodynamicTransferSetupAt
      framework.selectedCorrelationBound := by
  rcases setup with
    ⟨bosonicSetup, integral, optimization, selectedAdmissible,
      everyFinite, uniformEstimate, limitRelation⟩
  exact
    ⟨⟨framework.selectedLattice, selectedAdmissible⟩,
      ⟨rfl, rfl, bosonicSetup, integral, optimization,
        selectedAdmissible⟩,
      everyFinite, ⟨rfl, rfl, uniformEstimate⟩, limitRelation⟩

theorem finite_volume_transfer_realizes_shared_uniform_property_bridge
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.toFiniteVolumeLimitContext.UniformPropertyTransferBridge := by
  intro property sharedSetup
  rcases sharedSetup with
    ⟨_nonempty, familyAdmissible, everyFinite, uniform, limitRelation⟩
  rcases familyAdmissible with
    ⟨_family, propertyEquality, bosonicSetup, integral, optimization,
      selectedAdmissible⟩
  rcases uniform with ⟨_uniformFamily, _uniformProperty, uniformEstimate⟩
  subst property
  exact
    ⟨rfl,
      transfer
        ⟨bosonicSetup, integral, optimization,
          selectedAdmissible, everyFinite, uniformEstimate,
            limitRelation⟩⟩

theorem uniform_finite_volume_route_realizes_shared_limit_property
    (setup : framework.FiniteVolumeThermodynamicSetup)
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.toFiniteVolumeLimitContext.EstablishedThermodynamicPropertyAt
      framework.selectedCorrelationBound :=
  uniform_finite_volume_property_transfers_through_limit_bridge
    framework.toFiniteVolumeLimitContext framework.selectedCorrelationBound
      (framework.finite_volume_setup_realizes_shared_thermodynamic_transfer_setup
        setup)
      (framework.finite_volume_transfer_realizes_shared_uniform_property_bridge
        transfer)

theorem uniform_finite_volume_bounds_transfer_bosonic_clustering
    (setup : framework.FiniteVolumeThermodynamicSetup)
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.EstablishedFiniteVolumeThermodynamicClustering := by
  have shared :=
    framework.uniform_finite_volume_route_realizes_shared_limit_property
      setup transfer
  exact ⟨setup, shared.2.2⟩

def BosonicClusteringCalculation : Prop :=
  framework.BosonicClusteringSetup →
    framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound →
      framework.decayParameterOptimized
          framework.selectedGap framework.selectedPropagationBound
            framework.selectedCorrelationBound →
        framework.EstablishedFiniteVolumeThermodynamicClustering →
        framework.bosonicGroundSectorCorrectionSpecified
            framework.selectedGroundState framework.selectedGroundSector
              framework.selectedGroundProjection framework.sourceObservable
                framework.targetObservable ∧
          framework.bosonicCorrectedCorrelationBoundCalculated
              framework.selectedGroundState framework.selectedGroundProjection
                framework.sourceObservable framework.targetObservable
                  framework.sourceRegion framework.targetRegion
                    framework.selectedGap framework.selectedPropagationBound
                      framework.selectedCorrelationBound ∧
            framework.CorrectedBosonicClusteringFormulaAt

theorem source_formula_and_actual_ground_state_supply_bosonic_calculation
    (calculated : framework.BosonicClusteringSetup →
      framework.finitePropagationControlsRealTimeIntegral framework.selectedPropagationBound framework.selectedGap
        framework.selectedCorrelationBound →
      framework.decayParameterOptimized framework.selectedGap framework.selectedPropagationBound
        framework.selectedCorrelationBound →
      framework.EstablishedFiniteVolumeThermodynamicClustering →
        framework.CorrectedBosonicClusteringFormulaAt) : framework.BosonicClusteringCalculation := by
  intro setup integral optimization thermodynamic
  have formula := calculated setup integral optimization thermodynamic
  exact ⟨framework.bosonic_setup_derives_actual_corrected_limit setup,
    framework.corrected_formula_derives_actual_bosonic_bound formula, formula⟩

def EstablishedBosonicCorrectedClustering : Prop :=
  framework.BosonicClusteringSetup ∧
    framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound ∧
      framework.decayParameterOptimized
          framework.selectedGap framework.selectedPropagationBound
            framework.selectedCorrelationBound ∧
        framework.bosonicGroundSectorCorrectionSpecified
            framework.selectedGroundState framework.selectedGroundSector
              framework.selectedGroundProjection framework.sourceObservable
                framework.targetObservable ∧
          framework.bosonicCorrectedCorrelationBoundCalculated
              framework.selectedGroundState framework.selectedGroundProjection
                framework.sourceObservable framework.targetObservable
                  framework.sourceRegion framework.targetRegion
                    framework.selectedGap framework.selectedPropagationBound
                      framework.selectedCorrelationBound ∧
            framework.bosonicCorrectedCorrelationDecays
              framework.selectedCorrelationBound framework.sourceRegion
                framework.targetRegion

/--
The source-map bosonic-clustering output retains the reusable established
clustering route together with the literal corrected-correlation formula.
-/
def BosonicCorrectedClusteringResult : Prop :=
  framework.EstablishedBosonicCorrectedClustering ∧
    framework.CorrectedBosonicClusteringFormulaAt ∧
      (framework.correctedBosonicClusteringFormulaReadout
        |>.CorrectedCorrelationDecayAt)

theorem gap_filter_and_real_time_bound_establish_bosonic_clustering
    (setup : framework.BosonicClusteringSetup)
    (integral :
      framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound)
    (optimization :
      framework.decayParameterOptimized
        framework.selectedGap framework.selectedPropagationBound
          framework.selectedCorrelationBound)
    (thermodynamic :
      framework.EstablishedFiniteVolumeThermodynamicClustering)
    (calculation : framework.BosonicClusteringCalculation) :
    framework.EstablishedBosonicCorrectedClustering := by
  have result := calculation setup integral optimization thermodynamic
  exact
    ⟨setup, integral, optimization, result.1, result.2.1,
      thermodynamic.2⟩

/--
The checked paper route preserves the printed corrected-correlation bound
beside the shared clustering endpoint.
-/
theorem
    gap_filter_and_real_time_bound_establish_bosonic_clustering_with_formula
    (setup : framework.BosonicClusteringSetup)
    (integral :
      framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound)
    (optimization :
      framework.decayParameterOptimized
        framework.selectedGap framework.selectedPropagationBound
          framework.selectedCorrelationBound)
    (thermodynamic :
      framework.EstablishedFiniteVolumeThermodynamicClustering)
    (calculation : framework.BosonicClusteringCalculation) :
    framework.BosonicCorrectedClusteringResult := by
  have result := calculation setup integral optimization thermodynamic
  exact
    ⟨⟨setup, integral, optimization, result.1, result.2.1,
        thermodynamic.2⟩,
      result.2.2,
      framework.correctedBosonicClusteringFormulaReadout
        |>.source_formula_realizes_shared_corrected_correlation_decay
          result.2.2.2.2⟩

theorem bosonic_clustering_result_retains_printed_bound
    (result : framework.BosonicCorrectedClusteringResult) :
    framework.CorrectedBosonicClusteringFormulaAt :=
  result.2.1

theorem bosonic_clustering_result_retains_shared_correlation_decay
    (result : framework.BosonicCorrectedClusteringResult) :
    framework.correctedBosonicClusteringFormulaReadout
      |>.CorrectedCorrelationDecayAt :=
  result.2.2

def FermionicClusteringSetup : Prop :=
  (framework.EstablishedPowerLawPropagation ∨
      framework.EstablishedExponentialPropagation) ∧
    framework.EstablishedSpectralFiltering ∧
      framework.observablesFormFermionicPair
        framework.sourceObservable framework.targetObservable ∧
        framework.separatedFermionicObservablesAnticommute
          framework.sourceObservable framework.targetObservable
            framework.sourceRegion framework.targetRegion

theorem fermionic_setup_derives_actual_corrected_limit (setup : framework.FermionicClusteringSetup) :
    framework.fermionicGroundSectorCorrectionSpecified framework.selectedGroundState framework.selectedGroundSector
      framework.selectedGroundProjection framework.sourceObservable framework.targetObservable := by
  have ground := framework.uniform_gap_setup_retains_actual_ground_sector setup.2.1.1.1
  exact ⟨rfl, rfl,
    ((framework.groundData.vectorLimit framework.selectedGroundState).weak_star_limit_preserves_corrected_correlations
      _ Filter.atTop ground.1.2.2.2
      (framework.operatorModel.observable framework.sourceObservable)
      (framework.operatorModel.observable framework.targetObservable)).2⟩

def FermionicClusteringCalculation : Prop :=
  framework.FermionicClusteringSetup →
    framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound →
      framework.decayParameterOptimized
          framework.selectedGap framework.selectedPropagationBound
            framework.selectedCorrelationBound →
        framework.fermionicGroundSectorCorrectionSpecified
            framework.selectedGroundState framework.selectedGroundSector
              framework.selectedGroundProjection framework.sourceObservable
                framework.targetObservable ∧
          framework.fermionicCorrectedCorrelationBoundCalculated
              framework.selectedGroundState framework.selectedGroundProjection
                framework.sourceObservable framework.targetObservable
                  framework.sourceRegion framework.targetRegion
                    framework.selectedGap framework.selectedPropagationBound
                      framework.selectedCorrelationBound ∧
            framework.FermionicGroundAverageCorrectedBoundAt
              framework.sourceObservable framework.targetObservable
                framework.sourceRegion framework.targetRegion framework.selectedCorrelationBound

def FermionicProjectionIdentityBridge : Prop :=
  framework.FermionicGroundAverageCorrectedBoundAt
      framework.sourceObservable framework.targetObservable framework.sourceRegion
        framework.targetRegion framework.selectedCorrelationBound →
    framework.normalizedGroundAverageProjectionIdentity
      framework.selectedGroundProjection framework.sourceObservable
        framework.targetObservable →
    framework.fermionicUnsubtractedCorrelationDecays
      framework.selectedGroundAverageState framework.sourceObservable
        framework.targetObservable framework.sourceRegion framework.targetRegion
          framework.selectedCorrelationBound

theorem actual_ground_average_supplies_projection_identity
    (converges : framework.groundData.AverageWeakStarLimitAt) :
    framework.normalizedGroundAverageProjectionIdentity framework.selectedGroundProjection
      framework.sourceObservable framework.targetObservable :=
  ⟨rfl, converges, framework.groundData.ground_average_limit_projection_identity converges
    (framework.operatorModel.observable framework.sourceObservable)
    (framework.operatorModel.observable framework.targetObservable)⟩

theorem actual_ground_average_correction_derives_fermionic_bridge :
    framework.FermionicProjectionIdentityBridge := by
  intro corrected identity
  exact ⟨rfl, corrected.1,
    framework.groundData.average_corrected_fermionic_bound_is_raw_bound identity.2.1
      (framework.operatorModel.observable framework.sourceObservable)
      (framework.operatorModel.observable framework.targetObservable) _ corrected.2⟩

def EstablishedFermionicCorrelationDecay : Prop :=
  framework.FermionicClusteringSetup ∧
    framework.fermionicGroundSectorCorrectionSpecified
        framework.selectedGroundState framework.selectedGroundSector
          framework.selectedGroundProjection framework.sourceObservable
            framework.targetObservable ∧
      framework.fermionicCorrectedCorrelationBoundCalculated
          framework.selectedGroundState framework.selectedGroundProjection
            framework.sourceObservable framework.targetObservable
              framework.sourceRegion framework.targetRegion
                  framework.selectedGap framework.selectedPropagationBound
                    framework.selectedCorrelationBound ∧
        framework.FermionicGroundAverageCorrectedBoundAt
            framework.sourceObservable framework.targetObservable
              framework.sourceRegion framework.targetRegion framework.selectedCorrelationBound ∧
          framework.normalizedGroundAverageProjectionIdentity
            framework.selectedGroundProjection framework.sourceObservable
              framework.targetObservable ∧
          framework.fermionicUnsubtractedCorrelationDecays
            framework.selectedGroundAverageState framework.sourceObservable
              framework.targetObservable framework.sourceRegion
                framework.targetRegion framework.selectedCorrelationBound

theorem anticommutator_route_and_projection_identity_yield_fermion_decay
    (setup : framework.FermionicClusteringSetup)
    (integral :
      framework.finitePropagationControlsRealTimeIntegral
        framework.selectedPropagationBound framework.selectedGap
          framework.selectedCorrelationBound)
    (optimization :
      framework.decayParameterOptimized
        framework.selectedGap framework.selectedPropagationBound
          framework.selectedCorrelationBound)
    (calculation : framework.FermionicClusteringCalculation)
    (identity :
      framework.normalizedGroundAverageProjectionIdentity
        framework.selectedGroundProjection framework.sourceObservable
          framework.targetObservable)
    (bridge : framework.FermionicProjectionIdentityBridge) :
    framework.EstablishedFermionicCorrelationDecay := by
  have result := calculation setup integral optimization
  exact
    ⟨setup, result.1, result.2.1, result.2.2, identity, bridge result.2.2 identity⟩

def SelfSimilaritySetup : Prop :=
  framework.EstablishedBosonicCorrectedClustering ∧
    framework.finiteGroundDegeneracy framework.selectedGroundSector ∧
      framework.selfSimilarityTransformationsExist
          framework.selectedSystem framework.selectedGroundSector
            framework.selectedTransformation ∧
        framework.distantSymmetryCopiesPreserveHamiltonian
            framework.selectedTransformation framework.selectedHamiltonian
              framework.sourceObservable ∧
          framework.priorCorrelationDecayToZero
            framework.sourceObservable framework.targetObservable

def SelfSimilarityMatrixCalculation : Prop :=
  framework.SelfSimilaritySetup →
    framework.selfSimilarityForcesGroundSectorMatrixElementsToVanish
      framework.selectedGroundSector framework.selectedGroundProjection
        framework.sourceObservable

def SelfSimilarityDecayBridge : Prop :=
  framework.SelfSimilaritySetup →
    framework.selfSimilarityForcesGroundSectorMatrixElementsToVanish
        framework.selectedGroundSector framework.selectedGroundProjection
          framework.sourceObservable →
      framework.unsubtractedBosonicCorrelationDecays
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable framework.sourceRegion
            framework.targetRegion framework.selectedCorrelationBound

def EstablishedSelfSimilarityStrengthening : Prop :=
  framework.SelfSimilaritySetup ∧
    framework.selfSimilarityForcesGroundSectorMatrixElementsToVanish
        framework.selectedGroundSector framework.selectedGroundProjection
          framework.sourceObservable ∧
      framework.unsubtractedBosonicCorrelationDecays
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable framework.sourceRegion
            framework.targetRegion framework.selectedCorrelationBound

theorem self_similarity_removes_the_ground_sector_correction
    (setup : framework.SelfSimilaritySetup)
    (matrix : framework.SelfSimilarityMatrixCalculation)
    (bridge : framework.SelfSimilarityDecayBridge) :
    framework.EstablishedSelfSimilarityStrengthening := by
  have vanishing := matrix setup
  exact ⟨setup, vanishing, bridge setup vanishing⟩

def UOneModelSetup : Prop :=
  framework.modelFamilyRealizedBySystem
      framework.selectedModelFamily framework.selectedSystem ∧
    framework.globalUOneSymmetry
        framework.selectedModelFamily framework.selectedHamiltonian ∧
      framework.finiteRangeInteraction
          framework.selectedInteraction framework.selectedLattice ∧
        framework.latticeDimensionBelowTwo framework.selectedLattice ∧
          framework.observableTransformsAsUOneVector
              framework.sourceObservable ∧
            framework.observableTransformsAsUOneVector
              framework.targetObservable

def ImportedUOneDecayCalculation : Prop :=
  framework.UOneModelSetup →
    framework.importedStretchedExponentialDecay
      framework.selectedModelFamily framework.sourceObservable
        framework.targetObservable framework.selectedCorrelationBound

def TranslationSelfSimilarityCalculation : Prop :=
  framework.UOneModelSetup →
    framework.translationProvidesSelfSimilarity
      framework.selectedModelFamily framework.selectedTransformation

def UOneExponentialUpgradeCalculation : Prop :=
  framework.UOneModelSetup →
    framework.importedStretchedExponentialDecay
        framework.selectedModelFamily framework.sourceObservable
          framework.targetObservable framework.selectedCorrelationBound →
      framework.translationProvidesSelfSimilarity
          framework.selectedModelFamily framework.selectedTransformation →
        framework.EstablishedBosonicCorrectedClustering →
          framework.modelCorrelationUpgradedToExponential
            framework.selectedModelFamily framework.sourceObservable
              framework.targetObservable framework.selectedCorrelationBound

def EstablishedUOneModelUpgrade : Prop :=
  framework.UOneModelSetup ∧
    framework.importedStretchedExponentialDecay
        framework.selectedModelFamily framework.sourceObservable
          framework.targetObservable framework.selectedCorrelationBound ∧
      framework.translationProvidesSelfSimilarity
          framework.selectedModelFamily framework.selectedTransformation ∧
        framework.modelCorrelationUpgradedToExponential
          framework.selectedModelFamily framework.sourceObservable
            framework.targetObservable framework.selectedCorrelationBound

theorem imported_uone_decay_and_translation_upgrade_model_correlations
    (setup : framework.UOneModelSetup)
    (prior : framework.ImportedUOneDecayCalculation)
    (translation : framework.TranslationSelfSimilarityCalculation)
    (clustering : framework.EstablishedBosonicCorrectedClustering)
    (upgrade : framework.UOneExponentialUpgradeCalculation) :
    framework.EstablishedUOneModelUpgrade := by
  have priorResult := prior setup
  have translationResult := translation setup
  exact
    ⟨setup, priorResult, translationResult,
      upgrade setup priorResult translationResult clustering⟩

def InfiniteDegeneracyExtensionSetup : Prop :=
  framework.EstablishedBosonicCorrectedClustering ∧
    framework.finiteVolumeGroundDegeneracySmallRelativeToVolume
      framework.selectedGroundSector framework.selectedLattice

def InfiniteDegeneracyMatrixCalculation : Prop :=
  framework.InfiniteDegeneracyExtensionSetup →
    framework.finiteVolumeDistantCopiesSatisfyMatrixEstimate
      framework.selectedGroundSector framework.sourceObservable
        framework.selectedCorrelationBound

def InfiniteDegeneracyExtensionCalculation : Prop :=
  framework.InfiniteDegeneracyExtensionSetup →
    framework.finiteVolumeDistantCopiesSatisfyMatrixEstimate
        framework.selectedGroundSector framework.sourceObservable
          framework.selectedCorrelationBound →
      framework.infiniteDegeneracyExtensionCalculated
        framework.selectedGroundSector framework.sourceObservable
          framework.targetObservable framework.selectedCorrelationBound

def EstablishedInfiniteDegeneracyExtension : Prop :=
  framework.InfiniteDegeneracyExtensionSetup ∧
    framework.finiteVolumeDistantCopiesSatisfyMatrixEstimate
        framework.selectedGroundSector framework.sourceObservable
          framework.selectedCorrelationBound ∧
      framework.infiniteDegeneracyExtensionCalculated
        framework.selectedGroundSector framework.sourceObservable
          framework.targetObservable framework.selectedCorrelationBound

theorem controlled_finite_volume_degeneracy_extends_clustering
    (setup : framework.InfiniteDegeneracyExtensionSetup)
    (matrix : framework.InfiniteDegeneracyMatrixCalculation)
    (extension : framework.InfiniteDegeneracyExtensionCalculation) :
    framework.EstablishedInfiniteDegeneracyExtension := by
  have estimate := matrix setup
  exact ⟨setup, estimate, extension setup estimate⟩

def PaperScopeAssessment : Prop :=
  framework.optimalExponentialRateFinite
      framework.selectedGap framework.selectedPropagationBound
        framework.selectedCorrelationBound ∧
    framework.filteringUsesOnlyRealTimePropagation
        framework.selectedPropagationBound ∧
      ¬framework.complexTimePropagationBoundEstablished
          framework.selectedInteraction framework.selectedPropagationBound ∧
        ¬framework.clusteringImpliesGap
            framework.selectedCorrelationBound framework.selectedGap ∧
          ¬framework.everyGappedBosonicCorrelationDecaysWithoutCorrection
            framework.selectedGroundSector framework.sourceObservable
              framework.targetObservable

def CompleteScopedResult : Prop :=
  framework.EstablishedPowerLawPropagation ∧
    framework.EstablishedExponentialPropagation ∧
      framework.EstablishedSpectralFiltering ∧
        framework.EstablishedBosonicCorrectedClustering ∧
          framework.EstablishedFermionicCorrelationDecay ∧
            framework.EstablishedSelfSimilarityStrengthening ∧
              framework.EstablishedUOneModelUpgrade ∧
                framework.EstablishedInfiniteDegeneracyExtension ∧
                  framework.PaperScopeAssessment

theorem independent_routes_establish_complete_scoped_result
    (power : framework.EstablishedPowerLawPropagation)
    (exponential : framework.EstablishedExponentialPropagation)
    (filtering : framework.EstablishedSpectralFiltering)
    (bosonic : framework.EstablishedBosonicCorrectedClustering)
    (fermionic : framework.EstablishedFermionicCorrelationDecay)
    (selfSimilarity : framework.EstablishedSelfSimilarityStrengthening)
    (uOne : framework.EstablishedUOneModelUpgrade)
    (infiniteDegeneracy :
      framework.EstablishedInfiniteDegeneracyExtension)
    (scope : framework.PaperScopeAssessment) :
    framework.CompleteScopedResult :=
  ⟨power, exponential, filtering, bosonic, fermionic, selfSimilarity, uOne,
    infiniteDegeneracy, scope⟩

/-! ## Shared finite-velocity adapter -/

def toFiniteVelocityCommutatorConeContext :
    FiniteVelocityCommutatorConeContext
      QuantumDescription QuantumSystem Interaction Observable SpatialRegion
        PropagationBound DynamicalRegime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedInteraction := framework.selectedInteraction
  selectedSourceObservable := framework.sourceObservable
  selectedTargetObservable := framework.targetObservable
  selectedSourceRegion := framework.sourceRegion
  selectedTargetRegion := framework.targetRegion
  selectedBound := framework.selectedPropagationBound
  selectedRegime := framework.selectedRegime
  validity :=
    { validAt := framework.descriptionValidInRegime }
  localizedIn := framework.observableLocalizedIn
  descriptionModelsSystem := framework.descriptionModelsSystem
  interactionGovernsSystem := framework.interactionGovernsSystemAt
  dynamicsDefinedFor := fun _ interaction regime =>
    framework.dynamicsDefinedByHamiltonian
      framework.selectedHamiltonian interaction regime
  regionsMetricSeparatedAt := framework.regionsMetricSeparatedAt
  interactionDecayControlledAt := fun interaction _ =>
    framework.exponentialInteractionAssumption
      interaction framework.selectedLattice
  commutatorConeCalculatedFor :=
    fun _ interaction source target sourceRegion targetRegion bound _ =>
      framework.exponentialLiebRobinsonBoundCalculated
        interaction source target sourceRegion targetRegion bound
  commutatorBoundStateIndependent := fun bound _ =>
    framework.propagationBoundStateIndependent bound
  commutatorSuppressedOutsideCone := fun bound source target _ =>
    framework.exponentialBoundSuppressesOutsideCone bound source target
  finiteInformationVelocityFor := fun system interaction bound _ =>
    framework.finiteInformationVelocityInterpreted system interaction bound

def finiteVelocityCommutatorModel :
    FiniteVelocityCommutatorModel
      QuantumDescription QuantumSystem Interaction Observable SpatialRegion
        PropagationBound DynamicalRegime :=
  framework.toFiniteVelocityCommutatorConeContext.selectedModel

theorem finite_velocity_commutator_model_retains_paper_semantics :
    framework.toFiniteVelocityCommutatorConeContext
      |>.SelectedFiniteVelocityCommutatorSemanticsAt
        framework.finiteVelocityCommutatorModel :=
  rfl

/--
Execute the exponential time-slicing and support-chain route directly into
the shared model. No established propagation or clustering result is used.
-/
theorem exponential_source_inputs_make_shared_commutator_route_applicable
    (setup : framework.ExponentialPropagationSetup)
    (supportChain : framework.SupportChainCalculation)
    (calculation : framework.ExponentialPropagationCalculation)
    (interpretation : framework.PropagationInterpretation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.FiniteVelocityCommutatorRouteApplicableAt
        framework.finiteVelocityCommutatorModel := by
  have chain := supportChain setup.1
  have result := calculation setup chain.1 chain.2
  have finiteVelocity :=
    interpretation setup result.2.1 result.2.2.1 result.2.2.2
  have sharedSetup :
      framework.toFiniteVelocityCommutatorConeContext.LocalDynamicsSetupAt
        framework.finiteVelocityCommutatorModel := by
    rcases setup with ⟨derivation, exponentialDecay, _classSelected⟩
    rcases derivation with ⟨localSetup, separated⟩
    rcases localSetup with
      ⟨valid, models, _lattice, _metric, _hilbert, _fock, _localSum, governs,
        dynamics⟩
    rcases separated with
      ⟨sourceLocalized, targetLocalized, _disjoint, metricSeparated⟩
    exact
      ⟨valid, models, governs, dynamics, sourceLocalized, targetLocalized,
        metricSeparated, exponentialDecay⟩
  have sharedCalculation :
      framework.toFiniteVelocityCommutatorConeContext
        |>.CommutatorConeCalculationAt
          framework.finiteVelocityCommutatorModel := by
    intro _
    exact ⟨result.2.1, result.2.2.1, result.2.2.2⟩
  have sharedInterpretation :
      framework.toFiniteVelocityCommutatorConeContext
        |>.FiniteVelocityInterpretationAt
          framework.finiteVelocityCommutatorModel := by
    intro _ _ _ _
    exact finiteVelocity
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.setup_calculation_and_interpretation_make_route_applicable
        framework.finite_velocity_commutator_model_retains_paper_semantics
        sharedSetup sharedCalculation sharedInterpretation

/--
Interpret the exact selected exponential-interaction dynamics model once its
setup is available. Support-chain iteration and the finite-velocity conclusion
remain in the separate propagation route.
-/
def toFiniteVelocityCommutatorInterpretation :
    FiniteVelocityCommutatorInterpretation
      PaperFramework QuantumSystem QuantumDescription QuantumSystem Interaction
        Observable SpatialRegion PropagationBound DynamicalRegime where
  theoryUsesCommutatorModel := fun theory model =>
    theory = framework ∧
      model = framework.finiteVelocityCommutatorModel ∧
        (framework.toFiniteVelocityCommutatorConeContext
          |>.SelectedFiniteVelocityCommutatorSemanticsAt model) ∧
          (framework.toFiniteVelocityCommutatorConeContext
            |>.LocalDynamicsSetupAt model)
  commutatorModelRepresentsWorld := fun model world =>
    world = framework.selectedSystem ∧
      model = framework.finiteVelocityCommutatorModel ∧
        (framework.toFiniteVelocityCommutatorConeContext
          |>.SelectedFiniteVelocityCommutatorSemanticsAt model) ∧
          (framework.toFiniteVelocityCommutatorConeContext
            |>.LocalDynamicsSetupAt model) ∧
            framework.descriptionModelsSystem
              model.description world model.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toFiniteVelocityCommutatorConeContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedSystem ∧
      framework.toFiniteVelocityCommutatorConeContext.claimHoldsAt model claim

theorem exponential_propagation_realizes_shared_setup
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext.LocalDynamicsSetupAt
      framework.finiteVelocityCommutatorModel := by
  rcases propagation with
    ⟨setup, _chain, _bound, _stateIndependent, _suppressed, _finiteVelocity⟩
  rcases setup with ⟨derivation, exponentialDecay, _classSelected⟩
  rcases derivation with ⟨localSetup, separated⟩
  rcases localSetup with
    ⟨valid, models, _lattice, _metric, _hilbert, _fock, _localSum, governs,
      dynamics⟩
  rcases separated with
    ⟨sourceLocalized, targetLocalized, _disjoint, metricSeparated⟩
  exact
    ⟨valid, models, governs, dynamics, sourceLocalized, targetLocalized,
      metricSeparated, exponentialDecay⟩

theorem exponential_propagation_realizes_shared_calculation
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.CommutatorConeCalculationAt
        framework.finiteVelocityCommutatorModel := by
  intro _
  rcases propagation with
    ⟨_setup, _chain, bound, stateIndependent, suppressed, _finiteVelocity⟩
  exact
    ⟨bound, stateIndependent, suppressed⟩

theorem exponential_propagation_realizes_shared_interpretation
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.FiniteVelocityInterpretationAt
        framework.finiteVelocityCommutatorModel := by
  intro _ _ _ _
  rcases propagation with
    ⟨_setup, _chain, _bound, _stateIndependent, _suppressed, finiteVelocity⟩
  exact finiteVelocity

theorem exponential_propagation_makes_shared_commutator_route_applicable
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.FiniteVelocityCommutatorRouteApplicableAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.setup_calculation_and_interpretation_make_route_applicable
      framework.finite_velocity_commutator_model_retains_paper_semantics
      (framework.exponential_propagation_realizes_shared_setup propagation)
      (framework.exponential_propagation_realizes_shared_calculation
        propagation)
      (framework.exponential_propagation_realizes_shared_interpretation
        propagation)

/--
The exponential support-chain calculation and its upper
information-propagation-velocity interpretation directly realize the shared
structural explanation. The power-law branch and spectral-gap clustering
remain separate.

Primary-source anchors: original v3 pp. 1-2, 6, and 18-22.
-/
theorem exponential_propagation_realizes_structural_information_propagation_explanation
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.RouteStructuralFiniteInformationPropagationExplanationAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.applicable_route_realizes_structural_finite_information_propagation
      (framework
        |>.exponential_propagation_makes_shared_commutator_route_applicable
          propagation)

/-
Source: original v3 pp. 1-2, 6, and 18-22. Time slicing gives the commutator
integral inequality, support-chain iteration and exponential chain control
give the state-independent exterior-cone bound, and the paper separately
interprets its velocity scale as an upper information-propagation velocity.
-/
theorem
    exponential_support_chain_source_inputs_realize_source_structural_information_propagation_explanation
    (setup : framework.ExponentialPropagationSetup)
    (supportChain : framework.SupportChainCalculation)
    (calculation : framework.ExponentialPropagationCalculation)
    (interpretation : framework.PropagationInterpretation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.SourceStructuralFiniteInformationPropagationExplanationAt
        framework.finiteVelocityCommutatorModel
        .exponentialTimeSlicingAndSupportChainIteration
        framework.HastingsKomaFiniteVelocityDerivationObtains := by
  have applicable :=
    framework.exponential_source_inputs_make_shared_commutator_route_applicable
      setup supportChain calculation interpretation
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_finite_information_propagation
        .exponentialTimeSlicingAndSupportChainIteration
        framework.HastingsKomaFiniteVelocityDerivationObtains
        ⟨setup, supportChain, calculation, interpretation⟩
        applicable

theorem exponential_propagation_establishes_shared_commutator_cone
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.EstablishedFiniteVelocityCommutatorConeAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.applicable_route_establishes_finite_velocity_commutator_cone
      (framework
        |>.exponential_propagation_makes_shared_commutator_route_applicable
          propagation)

/--
The original v3 pp. 18-22 derive the real-time support-chain estimate and its
exponentially suppressed, state-independent bound; pp. 1-2, 6, and 18 retain
the interpretation as an upper information-propagation velocity.  The
exponential branch therefore realizes every physical relation in the shared
route, while the paper's power-law branch remains separate.
-/
theorem exponential_propagation_exhibits_nonvacuous_shared_commutator_route
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.finiteVelocityCommutatorModel
      |>.NonvacuousFiniteVelocityCommutatorConeAt :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.established_cone_exhibits_nonvacuous_finite_velocity_route
      (framework.exponential_propagation_establishes_shared_commutator_cone
        propagation)

/--
Ground the Hastings-Koma dynamics model from exact retained semantics and the
local-dynamics setup, before the propagation calculation or cone
interpretation is established.
-/
theorem exponential_dynamics_model_inputs_establish_theory_model_grounding
    (setup :
      framework.toFiniteVelocityCommutatorConeContext
        |>.LocalDynamicsSetupAt
          framework.finiteVelocityCommutatorModel) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.TheoryModelGroundingAt
        framework.toFiniteVelocityCommutatorInterpretation
        framework framework.selectedSystem
          framework.finiteVelocityCommutatorModel := by
  apply
    framework.toFiniteVelocityCommutatorConeContext
      |>.theory_model_inputs_establish_grounding
        framework.toFiniteVelocityCommutatorInterpretation
          framework framework.selectedSystem
            framework.finiteVelocityCommutatorModel
  · exact framework.finite_velocity_commutator_model_retains_paper_semantics
  · exact setup
  · exact
      ⟨rfl, rfl,
        framework.finite_velocity_commutator_model_retains_paper_semantics,
        setup⟩
  · exact
      ⟨rfl, rfl,
        framework.finite_velocity_commutator_model_retains_paper_semantics,
        setup, setup.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem exponential_propagation_establishes_grounded_shared_commutator_cone
    (propagation : framework.EstablishedExponentialPropagation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.TheoryModelGroundedFiniteVelocityCommutatorConeAt
        framework.toFiniteVelocityCommutatorInterpretation
        framework framework.selectedSystem
          framework.finiteVelocityCommutatorModel := by
  have established :=
    framework.exponential_propagation_establishes_shared_commutator_cone
      propagation
  have setup :=
    framework.exponential_propagation_realizes_shared_setup propagation
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.established_cone_and_grounding_establish_grounded_cone
        framework.toFiniteVelocityCommutatorInterpretation established
        (framework
          |>.exponential_dynamics_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_exponential_propagation_transfers_every_shared_claim
    (grounded :
      framework.toFiniteVelocityCommutatorConeContext
        |>.TheoryModelGroundedFiniteVelocityCommutatorConeAt
          framework.toFiniteVelocityCommutatorInterpretation
          framework framework.selectedSystem
            framework.finiteVelocityCommutatorModel) :
    ∀ claim : FiniteVelocityCommutatorClaim,
      (framework.toFiniteVelocityCommutatorConeContext.toTheoryModelContext
        framework.toFiniteVelocityCommutatorInterpretation
        |>.theoryEntails
          (FiniteVelocityCommutatorConeContext.theoryAt framework
            framework.finiteVelocityCommutatorModel)
          claim ()) ∧
        (framework.toFiniteVelocityCommutatorConeContext.toTheoryModelContext
          framework.toFiniteVelocityCommutatorInterpretation
          |>.trueIn
            (FiniteVelocityCommutatorConeContext.worldAt
              framework.selectedSystem
              framework.finiteVelocityCommutatorModel)
            claim ()) :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.grounded_cone_transfers_all_claims_to_theory_and_world
      framework.toFiniteVelocityCommutatorInterpretation grounded

/-! ## Shared spectral-gap clustering adapter -/

def toSpectralGapClusteringContext :
    SpectralGapClusteringContext
      QuantumDescription QuantumSystem Interaction Representation GroundState
        GroundSector GroundProjection Observable SpatialRegion SpectralGap
          PropagationBound CorrelationBound DynamicalRegime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedInteraction := framework.selectedInteraction
  selectedRepresentation := framework.selectedRepresentation
  selectedState := framework.selectedGroundState
  selectedGroundSector := framework.selectedGroundSector
  selectedProjection := framework.selectedGroundProjection
  selectedSourceObservable := framework.sourceObservable
  selectedTargetObservable := framework.targetObservable
  selectedSourceRegion := framework.sourceRegion
  selectedTargetRegion := framework.targetRegion
  selectedGap := framework.selectedGap
  selectedPropagationBound := framework.selectedPropagationBound
  selectedCorrelationBound := framework.selectedCorrelationBound
  selectedRegime := framework.selectedRegime
  validity :=
    { validAt := framework.descriptionValidInRegime }
  descriptionModelsSystem := framework.descriptionModelsSystem
  interactionGovernsSystem := framework.interactionGovernsSystemAt
  dynamicsDefinedFor := fun _ interaction regime =>
    framework.dynamicsDefinedByHamiltonian
      framework.selectedHamiltonian interaction regime
  representationImplementsDynamics := fun representation interaction _ =>
    framework.representationImplementsHamiltonianDynamics
      representation framework.selectedHamiltonian interaction
  stateBelongsToGroundSector :=
    framework.stateIsInfiniteVolumeGroundState
  projectionRepresentsGroundSector :=
    framework.projectionProjectsOntoGroundSector
  nonzeroGapAboveGroundSector := fun gap sector _ =>
    framework.gapPositive gap ∧
      framework.gapSeparatesGroundSectorUniformlyInVolume
        gap sector framework.selectedHamiltonian
  observableLocalizedIn := framework.observableLocalizedIn
  regionsMetricSeparatedAt := framework.regionsMetricSeparatedAt
  interactionDecayControlledAt := fun interaction _ =>
    framework.powerLawInteractionAssumption
        interaction framework.selectedLattice ∨
      framework.exponentialInteractionAssumption
        interaction framework.selectedLattice
  finitePropagationBoundAvailableFor :=
    fun interaction source target sourceRegion targetRegion bound _ =>
      (framework.powerLawLiebRobinsonBoundCalculated
            interaction source target sourceRegion targetRegion bound ∧
          framework.propagationBoundStateIndependent bound ∧
            framework.powerLawBoundHasAlgebraicSpatialTail
              bound sourceRegion targetRegion) ∨
        (framework.exponentialLiebRobinsonBoundCalculated
              interaction source target sourceRegion targetRegion bound ∧
            framework.propagationBoundStateIndependent bound ∧
              framework.exponentialBoundSuppressesOutsideCone
                bound sourceRegion targetRegion)
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun state sector projection source target gap _ _ =>
      framework.groundStateSpectralDecompositionCalculated
          state sector framework.selectedHamiltonian ∧
        framework.gaussianFrequencyFilterLemmaCalculated gap ∧
          framework.negativeFrequencyPartExtracted
              state projection source target ∧
            framework.groundSectorContributionSeparated
              state projection source target
  groundSectorCorrectionSpecifiedFor :=
    framework.bosonicGroundSectorCorrectionSpecified
  correctedCorrelationBoundCalculatedFor :=
    fun state projection source target sourceRegion targetRegion gap
        propagationBound correlationBound _ =>
      framework.bosonicCorrectedCorrelationBoundCalculated
        state projection source target sourceRegion targetRegion gap
          propagationBound correlationBound
  correctedCorrelationDecaysWithSeparation :=
    fun bound source target _ =>
      framework.bosonicCorrectedCorrelationDecays bound source target

def selectedSpectralGapClusteringModel :
    SpectralGapClusteringModel
      QuantumDescription QuantumSystem Interaction Representation GroundState
        GroundSector GroundProjection Observable SpatialRegion SpectralGap
          PropagationBound CorrelationBound DynamicalRegime :=
  framework.toSpectralGapClusteringContext.selectedModel

theorem spectral_gap_clustering_model_retains_paper_semantics :
    framework.toSpectralGapClusteringContext
      |>.SelectedSpectralGapClusteringSemanticsAt
        framework.selectedSpectralGapClusteringModel :=
  rfl

/-!
Original v3 pp. 10-14 and 17-22: the source relation retains the finite-volume
thermodynamic setup, Gaussian spectral-filter calculation, limit transfer,
and corrected bosonic calculation. It stores neither the terminal paper-local
clustering result nor the shared clustering endpoint.
-/
def hastingsKomaCorrectedClusteringDerivationObtains
    (framework : PaperFramework) :
    HastingsKomaCorrectedClusteringDerivation -> Prop
  | .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer =>
      framework.FiniteVolumeThermodynamicSetup ∧
        framework.SpectralFilteringCalculation ∧
          framework.FiniteVolumeThermodynamicTransfer ∧
            framework.BosonicClusteringCalculation

/--
Interpret the exact selected gapped-local-system model once its setup is
available. Propagation, Gaussian filtering, and corrected bosonic decay remain
in the separate clustering route.
-/
def toSpectralGapClusteringInterpretation :
    SpectralGapClusteringInterpretation
      HastingsKomaTheory HastingsKomaWorld QuantumDescription QuantumSystem
        Interaction Representation GroundState GroundSector GroundProjection
          Observable SpatialRegion SpectralGap PropagationBound
            CorrelationBound DynamicalRegime where
  theoryUsesClusteringModel := fun theory model =>
    theory = .gappedQuantumLatticeSystems ∧
      model = framework.selectedSpectralGapClusteringModel ∧
        (framework.toSpectralGapClusteringContext
          |>.SelectedSpectralGapClusteringSemanticsAt model) ∧
          (framework.toSpectralGapClusteringContext
            |>.GappedLocalSystemSetupAt model)
  clusteringModelRepresentsWorld := fun model world =>
    world = .selectedManyBodySystem ∧
      model = framework.selectedSpectralGapClusteringModel ∧
        (framework.toSpectralGapClusteringContext
          |>.SelectedSpectralGapClusteringSemanticsAt model) ∧
          (framework.toSpectralGapClusteringContext
            |>.GappedLocalSystemSetupAt model) ∧
            framework.descriptionModelsSystem
              model.description framework.selectedSystem model.regime
  theoryClaim := fun theory model claim =>
    theory = .gappedQuantumLatticeSystems ∧
      framework.toSpectralGapClusteringContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = .selectedManyBodySystem ∧
      framework.toSpectralGapClusteringContext.claimHoldsAt model claim

theorem exponential_cone_bound_is_admissible_for_shared_clustering :
    framework.toSpectralGapClusteringContext
      |>.ConeBoundAdmissibleAsClusteringPropagationAt
        framework.toFiniteVelocityCommutatorConeContext
        framework.selectedSpectralGapClusteringModel := by
  intro _selected calculated stateIndependent suppressed
  exact Or.inr ⟨calculated, stateIndependent, suppressed⟩

theorem bosonic_clustering_realizes_shared_setup
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext.GappedLocalSystemSetupAt
      framework.selectedSpectralGapClusteringModel := by
  rcases clustering with
    ⟨bosonicSetup, _integral, _optimization, _correction, _calculated,
      _decay⟩
  rcases bosonicSetup with
    ⟨propagation, filtering, _bosonicPair, _commute⟩
  rcases filtering with
    ⟨filteringSetup, _spectral, _filterLemma, _negativeFrequency,
      _groundCorrection⟩
  rcases filteringSetup with ⟨gapSetup, separated⟩
  rcases gapSetup with
    ⟨localSetup, _groundBottom, _splitting, gapPositive, gapUniform,
      representation, groundState, projection, _weakLimit⟩
  rcases localSetup with
    ⟨valid, models, _lattice, _metric, _hilbert, _fock, _localSum, governs,
      dynamics⟩
  rcases separated with
    ⟨sourceLocalized, targetLocalized, _disjoint, metricSeparated⟩
  have interactionDecay :
      framework.powerLawInteractionAssumption
          framework.selectedInteraction framework.selectedLattice ∨
        framework.exponentialInteractionAssumption
          framework.selectedInteraction framework.selectedLattice := by
    rcases propagation with powerLaw | exponential
    · exact Or.inl powerLaw.1.2.1
    · exact Or.inr exponential.1.2.1
  exact
    ⟨valid, models, governs, dynamics, representation, groundState,
      projection, ⟨gapPositive, gapUniform⟩, sourceLocalized,
      targetLocalized, metricSeparated, interactionDecay⟩

theorem bosonic_clustering_realizes_shared_propagation
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.FinitePropagationCalculationAt
        framework.selectedSpectralGapClusteringModel := by
  rcases clustering with
    ⟨⟨propagation, _filtering, _bosonicPair, _commute⟩, _integral,
      _optimization, _correction, _calculated, _decay⟩
  rcases propagation with powerLaw | exponential
  · intro _
    rcases powerLaw with
      ⟨_setup, _chain, bound, stateIndependent, tail, _finiteVelocity⟩
    exact Or.inl ⟨bound, stateIndependent, tail⟩
  · exact
      framework.toSpectralGapClusteringContext
        |>.established_cone_and_admissibility_supply_finite_propagation
          framework.toFiniteVelocityCommutatorConeContext
          framework.spectral_gap_clustering_model_retains_paper_semantics
          (framework
            |>.exponential_propagation_establishes_shared_commutator_cone
              exponential)
          framework.exponential_cone_bound_is_admissible_for_shared_clustering

theorem bosonic_clustering_realizes_shared_filtering
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.FrequencyGapFilteringCalculationAt
        framework.selectedSpectralGapClusteringModel := by
  intro _
  rcases clustering with
    ⟨⟨_propagation, filtering, _bosonicPair, _commute⟩, _integral,
      _optimization, _correction, _calculated, _decay⟩
  rcases filtering with
    ⟨_setup, spectral, filterLemma, negativeFrequency, groundCorrection⟩
  exact
    ⟨spectral, filterLemma, negativeFrequency, groundCorrection⟩

theorem bosonic_clustering_realizes_shared_correlation_calculation
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.CorrectedCorrelationCalculationAt
        framework.selectedSpectralGapClusteringModel := by
  intro _ _ _
  rcases clustering with
    ⟨_setup, _integral, _optimization, correction, calculated, decay⟩
  exact ⟨correction, calculated, decay⟩

theorem bosonic_clustering_makes_shared_route_applicable
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.SpectralGapClusteringRouteApplicableAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.setup_and_calculations_make_route_applicable
      framework.spectral_gap_clustering_model_retains_paper_semantics
      (framework.bosonic_clustering_realizes_shared_setup clustering)
      (framework.bosonic_clustering_realizes_shared_propagation clustering)
      (framework.bosonic_clustering_realizes_shared_filtering clustering)
      (framework
        |>.bosonic_clustering_realizes_shared_correlation_calculation
          clustering)

theorem bosonic_clustering_establishes_shared_spectral_gap_clustering
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.EstablishedSpectralGapClusteringAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.applicable_route_establishes_spectral_gap_clustering
      (framework.bosonic_clustering_makes_shared_route_applicable clustering)

theorem
    bosonic_clustering_exhibits_nonvacuous_shared_spectral_gap_clustering
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.selectedSpectralGapClusteringModel
      |>.NonvacuousSpectralGapClusteringAt :=
  framework.toSpectralGapClusteringContext
    |>.established_clustering_exhibits_nonvacuous_spectral_gap_clustering
      (framework
        |>.bosonic_clustering_establishes_shared_spectral_gap_clustering
          clustering)

/--
The complete Hastings-Koma bosonic route structurally explains its selected
corrected correlation decay. This projection covers both admissible
propagation branches without identifying power-law and exponential bounds or
promoting the corrected result to raw correlation decay.
-/
theorem
    bosonic_clustering_realizes_structural_corrected_clustering_explanation
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.DirectStructuralCorrectedClusteringExplanationAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.established_clustering_realizes_structural_corrected_clustering_explanation
      (framework
        |>.bosonic_clustering_establishes_shared_spectral_gap_clustering
          clustering)

/-!
The paper's Gaussian-filter and finite-volume-transfer inputs realize the
source-sensitive explanation before any shared clustering endpoint or
ordinary explanation is consumed.
-/
theorem
    gaussian_filter_and_finite_volume_inputs_realize_source_structural_corrected_clustering_explanation
    (framework : PaperFramework)
    (finiteVolume : framework.FiniteVolumeThermodynamicSetup)
    (filteringCalculation : framework.SpectralFilteringCalculation)
    (transfer : framework.FiniteVolumeThermodynamicTransfer)
    (clusteringCalculation : framework.BosonicClusteringCalculation) :
    framework.toSpectralGapClusteringContext
      |>.DirectSourceStructuralCorrectedClusteringExplanationAt
        framework.selectedSpectralGapClusteringModel
          .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer
            framework.hastingsKomaCorrectedClusteringDerivationObtains := by
  rcases finiteVolume with
    ⟨bosonicSetup, integral, optimization, selectedAdmissible,
      everyFinite, uniformEstimate, limitRelation⟩
  rcases bosonicSetup with
    ⟨propagation, filtering, bosonicPair, commute⟩
  rcases filtering with
    ⟨filterSetup, spectral, filterLemma, _negativeFrequency,
      _groundCorrection⟩
  have filteringResult :=
    framework.gaussian_filter_separates_excited_and_ground_sector_terms
      filterSetup spectral filterLemma filteringCalculation
  have reconstructedBosonicSetup : framework.BosonicClusteringSetup :=
    ⟨propagation, filteringResult, bosonicPair, commute⟩
  have reconstructedFiniteVolume :
      framework.FiniteVolumeThermodynamicSetup :=
    ⟨reconstructedBosonicSetup, integral, optimization, selectedAdmissible,
      everyFinite, uniformEstimate, limitRelation⟩
  have thermodynamic :=
    framework.uniform_finite_volume_bounds_transfer_bosonic_clustering
      reconstructedFiniteVolume transfer
  have clustering :=
    framework.gap_filter_and_real_time_bound_establish_bosonic_clustering
      reconstructedBosonicSetup integral optimization thermodynamic
        clusteringCalculation
  exact
    framework.toSpectralGapClusteringContext
      |>.source_derivation_and_applicable_route_realize_source_structural_corrected_clustering_explanation
        .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer
          framework.hastingsKomaCorrectedClusteringDerivationObtains
            ⟨reconstructedFiniteVolume, filteringCalculation, transfer,
              clusteringCalculation⟩
            (framework.bosonic_clustering_makes_shared_route_applicable
              clustering)

/--
The generic Hastings-Koma bosonic route permits either power-law or
exponential propagation. When the independently established exponential
branch is supplied, its shared commutator cone can be retained as direct
upstream content of the completed clustering route; the power-law branch is
not silently identified with this stronger endpoint.
-/
theorem
    exponential_propagation_and_bosonic_clustering_exhibit_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering
    (exponential : framework.EstablishedExponentialPropagation)
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
        framework.toFiniteVelocityCommutatorConeContext
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.compatible_cone_and_clustering_calculations_exhibit_nonvacuous_finite_velocity_supported_clustering
      framework.toFiniteVelocityCommutatorConeContext
      framework.spectral_gap_clustering_model_retains_paper_semantics
      (framework
        |>.exponential_propagation_establishes_shared_commutator_cone
          exponential)
      framework.exponential_cone_bound_is_admissible_for_shared_clustering
      (framework.bosonic_clustering_realizes_shared_setup clustering)
      (framework.bosonic_clustering_realizes_shared_filtering clustering)
      (framework
        |>.bosonic_clustering_realizes_shared_correlation_calculation
          clustering)

/--
The Hastings-Koma joining source keeps the independently established
exponential branch, Gaussian ground-sector filtering, finite-volume uniform
transfer, nontrivial bosonic correction, and literal corrected bound.
-/
def hastingsKomaConeClusteringHandoffDerivationObtains
    (framework : PaperFramework) :
    HastingsKomaConeClusteringHandoffDerivation -> Prop
  | .exponentialSupportChainGaussianGroundCorrectionAndFiniteVolumeTransfer =>
      framework.HastingsKomaFiniteVelocityDerivationObtains
          .exponentialTimeSlicingAndSupportChainIteration ∧
        framework.hastingsKomaCorrectedClusteringDerivationObtains
            .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer ∧
          framework.EstablishedExponentialPropagation ∧
            framework.FiniteVolumeThermodynamicSetup ∧
              framework.EstablishedFiniteVolumeThermodynamicClustering ∧
                framework.gaussianFrequencyFilterLemmaCalculated
                    framework.selectedGap ∧
                  framework.groundSectorContributionSeparated
                      framework.selectedGroundState
                        framework.selectedGroundProjection
                          framework.sourceObservable
                            framework.targetObservable ∧
                    framework.bosonicGroundSectorCorrectionSpecified
                        framework.selectedGroundState
                          framework.selectedGroundSector
                            framework.selectedGroundProjection
                              framework.sourceObservable
                                framework.targetObservable ∧
                      framework.CorrectedBosonicClusteringFormulaAt ∧
                        framework.BosonicCorrectedClusteringResult

/--
The stronger source-sensitive result requires the independent exponential
propagation source: Hastings-Koma's power-law clustering branch cannot be
silently reclassified as finite-velocity exponential clustering.
-/
theorem
    exponential_support_chain_gaussian_filter_and_finite_volume_transfer_realize_source_sensitive_clustering
    (framework : PaperFramework)
    (coneSource :
      framework.HastingsKomaFiniteVelocityDerivationObtains
        .exponentialTimeSlicingAndSupportChainIteration)
    (clusteringSource :
      framework.hastingsKomaCorrectedClusteringDerivationObtains
        .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer) :
    framework.toSpectralGapClusteringContext
      |>.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        framework.toFiniteVelocityCommutatorConeContext
          framework.finiteVelocityCommutatorModel
          framework.selectedSpectralGapClusteringModel
          .exponentialTimeSlicingAndSupportChainIteration
          framework.HastingsKomaFiniteVelocityDerivationObtains
          .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer
          framework.hastingsKomaCorrectedClusteringDerivationObtains
          .exponentialSupportChainGaussianGroundCorrectionAndFiniteVolumeTransfer
          framework.hastingsKomaConeClusteringHandoffDerivationObtains := by
  rcases coneSource with
    ⟨exponentialSetup, supportChain, exponentialCalculation,
      propagationInterpretation⟩
  have coneRealized :
      framework.HastingsKomaFiniteVelocityDerivationObtains
        .exponentialTimeSlicingAndSupportChainIteration :=
    ⟨exponentialSetup, supportChain, exponentialCalculation,
      propagationInterpretation⟩
  rcases clusteringSource with
    ⟨finiteVolume, filteringCalculation, transfer, clusteringCalculation⟩
  have clusteringRealized :
      framework.hastingsKomaCorrectedClusteringDerivationObtains
        .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer :=
    ⟨finiteVolume, filteringCalculation, transfer, clusteringCalculation⟩
  rcases finiteVolume with
    ⟨bosonicSetup, integral, optimization, selectedAdmissible,
      everyFinite, uniformEstimate, limitRelation⟩
  rcases bosonicSetup with
    ⟨propagation, filtering, bosonicPair, commute⟩
  rcases filtering with
    ⟨filterSetup, spectral, filterLemma,
      _negativeFrequency, _groundCorrection⟩
  have filteringResult :=
    framework.gaussian_filter_separates_excited_and_ground_sector_terms
      filterSetup spectral filterLemma filteringCalculation
  have reconstructedBosonicSetup : framework.BosonicClusteringSetup :=
    ⟨propagation, filteringResult, bosonicPair, commute⟩
  have reconstructedFiniteVolume : framework.FiniteVolumeThermodynamicSetup :=
    ⟨reconstructedBosonicSetup, integral, optimization,
      selectedAdmissible, everyFinite, uniformEstimate, limitRelation⟩
  have thermodynamic :=
    framework.uniform_finite_volume_bounds_transfer_bosonic_clustering
      reconstructedFiniteVolume transfer
  have clusteringResult :=
    framework.gap_filter_and_real_time_bound_establish_bosonic_clustering_with_formula
      reconstructedBosonicSetup integral optimization thermodynamic
        clusteringCalculation
  have exponential :=
    framework.support_chain_iteration_establishes_exponential_propagation
      exponentialSetup supportChain exponentialCalculation
        propagationInterpretation
  have coneExplanation :=
    framework
      |>.exponential_support_chain_source_inputs_realize_source_structural_information_propagation_explanation
        exponentialSetup supportChain exponentialCalculation
          propagationInterpretation
  have clusteringExplanation :=
    framework
      |>.gaussian_filter_and_finite_volume_inputs_realize_source_structural_corrected_clustering_explanation
        reconstructedFiniteVolume filteringCalculation transfer
          clusteringCalculation
  have supported :=
    framework
      |>.exponential_propagation_and_bosonic_clustering_exhibit_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering
        exponential clusteringResult.1
  have handoff :
      framework.hastingsKomaConeClusteringHandoffDerivationObtains
        .exponentialSupportChainGaussianGroundCorrectionAndFiniteVolumeTransfer :=
    ⟨coneRealized, clusteringRealized, exponential,
      reconstructedFiniteVolume, thermodynamic, filterLemma,
      filteringResult.2.2.2.2, clusteringResult.1.2.2.2.1,
      clusteringResult.2.1, clusteringResult⟩
  exact
    framework.toSpectralGapClusteringContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_finite_velocity_clustering
        framework.toFiniteVelocityCommutatorConeContext
          .exponentialTimeSlicingAndSupportChainIteration
          framework.HastingsKomaFiniteVelocityDerivationObtains
          .gaussianFilteringRealTimePropagationAndFiniteVolumeTransfer
          framework.hastingsKomaCorrectedClusteringDerivationObtains
          .exponentialSupportChainGaussianGroundCorrectionAndFiniteVolumeTransfer
          framework.hastingsKomaConeClusteringHandoffDerivationObtains
          framework.finite_velocity_commutator_model_retains_paper_semantics
          framework.spectral_gap_clustering_model_retains_paper_semantics
          rfl supported coneExplanation clusteringExplanation handoff

/--
Ground the Hastings-Koma gapped-system model from exact retained semantics and
its setup, before either propagation calculation, frequency filtering, or
corrected bosonic correlation decay is established.
-/
theorem bosonic_gapped_model_inputs_establish_grounding
    (setup :
      framework.toSpectralGapClusteringContext
        |>.GappedLocalSystemSetupAt
          framework.selectedSpectralGapClusteringModel) :
    framework.toSpectralGapClusteringContext
      |>.TheoryModelGroundingAt
        framework.toSpectralGapClusteringInterpretation
        .gappedQuantumLatticeSystems .selectedManyBodySystem
          framework.selectedSpectralGapClusteringModel := by
  apply
    framework.toSpectralGapClusteringContext
      |>.theory_model_inputs_establish_grounding
        framework.toSpectralGapClusteringInterpretation
          .gappedQuantumLatticeSystems .selectedManyBodySystem
            framework.selectedSpectralGapClusteringModel
  · exact framework.spectral_gap_clustering_model_retains_paper_semantics
  · exact setup
  · exact
      ⟨rfl, rfl,
        framework.spectral_gap_clustering_model_retains_paper_semantics,
        setup⟩
  · exact
      ⟨rfl, rfl,
        framework.spectral_gap_clustering_model_retains_paper_semantics,
        setup, setup.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem bosonic_clustering_establishes_grounded_shared_clustering
    (clustering : framework.EstablishedBosonicCorrectedClustering) :
    framework.toSpectralGapClusteringContext
      |>.TheoryModelGroundedSpectralGapClusteringAt
        framework.toSpectralGapClusteringInterpretation
        .gappedQuantumLatticeSystems .selectedManyBodySystem
          framework.selectedSpectralGapClusteringModel := by
  have established :=
    framework
      |>.bosonic_clustering_establishes_shared_spectral_gap_clustering
        clustering
  have setup :=
    framework.bosonic_clustering_realizes_shared_setup clustering
  exact
    framework.toSpectralGapClusteringContext
      |>.established_clustering_and_grounding_establish_grounded_clustering
        framework.toSpectralGapClusteringInterpretation established
        (framework
          |>.bosonic_gapped_model_inputs_establish_grounding setup)

theorem grounded_bosonic_clustering_transfers_every_shared_claim
    (grounded :
      framework.toSpectralGapClusteringContext
        |>.TheoryModelGroundedSpectralGapClusteringAt
          framework.toSpectralGapClusteringInterpretation
          .gappedQuantumLatticeSystems .selectedManyBodySystem
            framework.selectedSpectralGapClusteringModel) :
    ∀ claim,
      (framework.toSpectralGapClusteringContext
        |>.toTheoryModelContext framework.toSpectralGapClusteringInterpretation
        |>.theoryEntails
          (SpectralGapClusteringContext.theoryAt
            HastingsKomaTheory.gappedQuantumLatticeSystems
            framework.selectedSpectralGapClusteringModel)
          claim ()) ∧
        (framework.toSpectralGapClusteringContext
          |>.toTheoryModelContext
            framework.toSpectralGapClusteringInterpretation
          |>.trueIn
            (SpectralGapClusteringContext.worldAt
              HastingsKomaWorld.selectedManyBodySystem
              framework.selectedSpectralGapClusteringModel)
            claim ()) :=
  framework.toSpectralGapClusteringContext
    |>.grounded_clustering_transfers_all_claims_to_theory_and_world
      framework.toSpectralGapClusteringInterpretation grounded

namespace Countermodels

structure ReducedGapInteractionReadout where
  spectralGap : Real
  latticeDistance : Real
  interactionNormAtDistance : Real
  allowedInteractionNorm : Real
  weightedInteractionResidual : Real

def positiveSpectralGap
    (readout : ReducedGapInteractionReadout) : Prop :=
  0 < readout.spectralGap /\
    0 < readout.latticeDistance

def interactionDecayControlled
    (readout : ReducedGapInteractionReadout) : Prop :=
  0 <= readout.allowedInteractionNorm /\
    readout.interactionNormAtDistance <= readout.allowedInteractionNorm /\
      readout.weightedInteractionResidual = 0

def gappedSystemWithoutInteractionControl :
    ReducedGapInteractionReadout :=
  { spectralGap := 1
    latticeDistance := 10
    interactionNormAtDistance := 1
    allowedInteractionNorm := 0
    weightedInteractionResidual := 1 }

theorem spectral_gap_does_not_supply_interaction_decay :
    positiveSpectralGap gappedSystemWithoutInteractionControl /\
      ¬interactionDecayControlled
        gappedSystemWithoutInteractionControl := by
  norm_num [positiveSpectralGap, interactionDecayControlled,
    gappedSystemWithoutInteractionControl]

structure ReducedPropagationFilterReadout where
  separatedDistance : Real
  propagationNorm : Real
  propagationBound : Real
  gaussianFilterResidual : Real
  groundSectorSeparationResidual : Real

def propagationEstimate
    (readout : ReducedPropagationFilterReadout) : Prop :=
  0 < readout.separatedDistance /\
    0 <= readout.propagationNorm /\
      readout.propagationNorm <= readout.propagationBound

def spectralFilterAvailable
    (readout : ReducedPropagationFilterReadout) : Prop :=
  readout.gaussianFilterResidual = 0 /\
    readout.groundSectorSeparationResidual = 0

def propagationWithoutSpectralFilter :
    ReducedPropagationFilterReadout :=
  { separatedDistance := 1
    propagationNorm := 0
    propagationBound := 1
    gaussianFilterResidual := 1
    groundSectorSeparationResidual := 1 }

theorem propagation_bound_does_not_supply_spectral_filter :
    propagationEstimate propagationWithoutSpectralFilter /\
      ¬spectralFilterAvailable propagationWithoutSpectralFilter := by
  norm_num [propagationEstimate, spectralFilterAvailable,
    propagationWithoutSpectralFilter]

structure ReducedBosonicCorrectionReadout where
  separation : Real
  decayRate : Real
  decayPrefactor : Real
  rawCorrelation : Real
  forwardGroundSectorContribution : Real
  reverseGroundSectorContribution : Real

def correctedBosonicClustering
    (readout : ReducedBosonicCorrectionReadout) : Prop :=
  0 < readout.separation /\
    0 < readout.decayRate /\
      0 <= readout.decayPrefactor /\
        abs
            (readout.rawCorrelation -
              (readout.forwardGroundSectorContribution +
                readout.reverseGroundSectorContribution) / 2) <=
          readout.decayPrefactor *
            Real.exp (-readout.decayRate * readout.separation)

def rawBosonicCorrelationDecays
    (readout : ReducedBosonicCorrectionReadout) : Prop :=
  abs readout.rawCorrelation <=
    readout.decayPrefactor *
      Real.exp (-readout.decayRate * readout.separation)

def correctedClusteringWithNondecayingGroundSector :
    ReducedBosonicCorrectionReadout :=
  { separation := 1
    decayRate := 1
    decayPrefactor := 0
    rawCorrelation := 1
    forwardGroundSectorContribution := 1
    reverseGroundSectorContribution := 1 }

theorem corrected_bosonic_clustering_does_not_supply_raw_decay :
    correctedBosonicClustering
        correctedClusteringWithNondecayingGroundSector /\
      ¬rawBosonicCorrelationDecays
        correctedClusteringWithNondecayingGroundSector := by
  norm_num [correctedBosonicClustering, rawBosonicCorrelationDecays,
    correctedClusteringWithNondecayingGroundSector]

structure ReducedStretchedDecayReadout where
  separation : Real
  decayRate : Real
  correlationNorm : Real

def stretchedExponentialDecay
    (readout : ReducedStretchedDecayReadout) : Prop :=
  0 < readout.separation /\
    0 < readout.decayRate /\
      readout.correlationNorm =
        Real.exp (-readout.decayRate * Real.sqrt readout.separation)

def exponentialDecayUpgrade
    (readout : ReducedStretchedDecayReadout) : Prop :=
  readout.correlationNorm <=
    Real.exp (-readout.decayRate * readout.separation)

noncomputable def stretchedButNotExponential :
    ReducedStretchedDecayReadout :=
  { separation := 4
    decayRate := 1
    correlationNorm := Real.exp (-2) }

theorem stretched_exponential_decay_is_not_the_exponential_upgrade :
    stretchedExponentialDecay stretchedButNotExponential /\
      ¬exponentialDecayUpgrade stretchedButNotExponential := by
  constructor
  · have square : (Real.sqrt (4 : Real)) ^ 2 = 4 :=
      Real.sq_sqrt (by norm_num)
    have nonnegative : 0 <= Real.sqrt (4 : Real) := Real.sqrt_nonneg _
    have squareRoot : Real.sqrt (4 : Real) = 2 := by nlinarith
    norm_num [stretchedExponentialDecay, stretchedButNotExponential,
      squareRoot]
  · intro upgrade
    have strict : Real.exp (-4 : Real) < Real.exp (-2 : Real) :=
      Real.exp_lt_exp.mpr (by norm_num)
    norm_num [exponentialDecayUpgrade, stretchedButNotExponential] at upgrade

structure ReducedSelfSimilarityReadout where
  groundDegeneracy : Nat
  requiredDistantCopies : Nat
  suppliedDistantCopies : Nat
  requestedSeparation : Real
  achievedSeparation : Real
  symmetryResidual : Real

def finiteGroundDegeneracy
    (readout : ReducedSelfSimilarityReadout) : Prop :=
  0 < readout.groundDegeneracy /\
    readout.requiredDistantCopies = readout.groundDegeneracy ^ 2

def selfSimilarityAvailable
    (readout : ReducedSelfSimilarityReadout) : Prop :=
  readout.suppliedDistantCopies = readout.requiredDistantCopies /\
    0 < readout.requestedSeparation /\
      readout.requestedSeparation <= readout.achievedSeparation /\
        readout.symmetryResidual = 0

def finiteDegeneracyWithoutDistantCopies :
    ReducedSelfSimilarityReadout :=
  { groundDegeneracy := 2
    requiredDistantCopies := 4
    suppliedDistantCopies := 1
    requestedSeparation := 1
    achievedSeparation := 0
    symmetryResidual := 1 }

theorem finite_ground_degeneracy_does_not_supply_self_similarity :
    finiteGroundDegeneracy finiteDegeneracyWithoutDistantCopies /\
      ¬selfSimilarityAvailable finiteDegeneracyWithoutDistantCopies := by
  norm_num [finiteGroundDegeneracy, selfSimilarityAvailable,
    finiteDegeneracyWithoutDistantCopies]

structure ReducedDegeneracyGrowthReadout where
  finiteVolume : Nat
  groundDegeneracy : Nat
  requiredDistantCopies : Nat

def finiteVolumeGroundSector
    (readout : ReducedDegeneracyGrowthReadout) : Prop :=
  0 < readout.finiteVolume /\
    0 < readout.groundDegeneracy /\
      readout.requiredDistantCopies = readout.groundDegeneracy ^ 2

def degeneracyGrowthControlled
    (readout : ReducedDegeneracyGrowthReadout) : Prop :=
  readout.requiredDistantCopies < readout.finiteVolume

def finiteVolumeWithExcessiveDegeneracyGrowth :
    ReducedDegeneracyGrowthReadout :=
  { finiteVolume := 10
    groundDegeneracy := 4
    requiredDistantCopies := 16 }

theorem finite_volume_degeneracy_without_growth_control_does_not_extend :
    finiteVolumeGroundSector finiteVolumeWithExcessiveDegeneracyGrowth /\
      ¬degeneracyGrowthControlled
        finiteVolumeWithExcessiveDegeneracyGrowth := by
  norm_num [finiteVolumeGroundSector, degeneracyGrowthControlled,
    finiteVolumeWithExcessiveDegeneracyGrowth]

structure ReducedGaplessClusteringReadout where
  decayRatio : Real
  correlationNormAt : Nat -> Real
  spectralGap : Real

def exponentialClustering
    (readout : ReducedGaplessClusteringReadout) : Prop :=
  0 < readout.decayRatio /\
    readout.decayRatio < 1 /\
      ∀ distance : Nat,
        abs (readout.correlationNormAt distance) <=
          readout.decayRatio ^ distance

def hasSpectralGap
    (readout : ReducedGaplessClusteringReadout) : Prop :=
  0 < readout.spectralGap

noncomputable def exponentiallyClusteredGaplessSystem :
    ReducedGaplessClusteringReadout :=
  { decayRatio := 1 / 2
    correlationNormAt := fun distance => (1 / 2 : Real) ^ distance
    spectralGap := 0 }

theorem exponential_clustering_does_not_imply_a_gap :
    exponentialClustering exponentiallyClusteredGaplessSystem /\
      ¬hasSpectralGap exponentiallyClusteredGaplessSystem := by
  constructor
  · constructor
    · norm_num [exponentiallyClusteredGaplessSystem]
    constructor
    · norm_num [exponentiallyClusteredGaplessSystem]
    · intro distance
      have nonnegative : 0 <= (1 / 2 : Real) ^ distance := by positivity
      change abs ((1 / 2 : Real) ^ distance) <= (1 / 2 : Real) ^ distance
      exact le_of_eq (abs_of_nonneg nonnegative)
  · norm_num [hasSpectralGap, exponentiallyClusteredGaplessSystem]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.HastingsKoma2006
