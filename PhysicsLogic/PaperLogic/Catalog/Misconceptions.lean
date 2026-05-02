import PhysicsLogic.PaperLogic.Claim

/-!
# Misconception Catalog

Prospective misconception records for definitions and claims where common
physics slogans would otherwise distort the formal representation. Existing
modules should be audited against these records as separate work; adding a
record here is not itself a proof that an old module is wrong.

The human-language fields are navigation and review text, not the formal
payload. Each record must also carry a `MisconceptionFormalization`: either a
wrong/corrected proposition pair or a Lean declaration anchor whose type-level
or dependency structure implements the correction.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic.Catalog.Misconceptions

open PhysicsLogic.PaperLogic

namespace PropositionSchemas

theorem zeroIndexImpliesBreakingWrong_counterexample :
    ¬ (∀ (System IndexValue : Type) (zero : IndexValue)
      (index : System -> IndexValue) (broken : System -> Prop) (system : System),
      index system = zero -> broken system) := by
  intro h_wrong
  have h_breaks :
      (fun _system : Unit => False) () :=
    h_wrong Unit Unit () (fun _system => ()) (fun _system => False) () rfl
  exact h_breaks

theorem zeroIndexInconclusiveCorrection_witness :
    ∃ (System IndexValue : Type) (zero : IndexValue)
      (index : System -> IndexValue) (broken : System -> Prop) (system : System),
      index system = zero ∧ ¬ broken system := by
  exact
    ⟨Unit, Unit, (), (fun _system => ()), (fun _system => False), (),
      ⟨rfl, id⟩⟩

theorem finiteVolumeSSBWrong_counterexample :
    ¬ (∀ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
      finiteVolume system -> ssb system) := by
  intro h_wrong
  have h_ssb : (fun _system : Unit => False) () :=
    h_wrong Unit (fun system => system = ()) (fun _system => False) () rfl
  exact h_ssb

theorem ssbRequiresLimitCorrection_witness :
    ∃ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
      finiteVolume system ∧ ¬ ssb system := by
  exact
    ⟨Unit, (fun system => system = ()), (fun _system => False), (),
      ⟨rfl, id⟩⟩

theorem bellWithoutMeasurementIndependenceWrong_counterexample :
    ¬ (∀ (Model : Type)
      (locality definiteOutcomes bellBound : Model -> Prop) (model : Model),
      locality model -> definiteOutcomes model -> bellBound model) := by
  intro h_wrong
  have h_bound : (fun _model : Unit => False) () :=
    h_wrong Unit (fun model => model = ()) (fun model => model = ())
      (fun _model => False) () rfl rfl
  exact h_bound

theorem bellMeasurementIndependenceCorrection_witness :
    ∃ (Model : Type)
      (locality definiteOutcomes measurementIndependence bellBound : Model -> Prop)
      (model : Model),
      locality model ∧ definiteOutcomes model ∧
        ¬ measurementIndependence model ∧ ¬ bellBound model := by
  exact
    ⟨Unit, (fun model => model = ()), (fun model => model = ()),
      (fun _model => False), (fun _model => False), (),
      ⟨rfl, rfl, id, id⟩⟩

end PropositionSchemas

def gauge_symmetry_physical_action : MisconceptionRecord :=
  { id := "misconception.gauge.symmetry_physical_action"
    correctedClaim :=
      mkCanonicalClaimId .gaugeSymmetryRedundancyAndObservableStructure
    misconception :=
      "Gauge symmetry is an ordinary physical symmetry acting faithfully on distinct states."
    correction :=
      "Gauge symmetry primarily encodes redundancy in the description. Physical content lives in gauge-invariant or properly dressed observables, boundary data, global sectors, and anomaly structure."
    formalization :=
      .typeLevelCorrection
        ⟨`PhysicsLogic.ClassicalFieldTheory.GaugeTheory.GaugeGroupData, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.gaugeRepresentative, .frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .gaugeFlatTorusBundles,
        mkCanonicalFrameworkId .qftFourDN1SYM ]
    affectedParadigms :=
      [ mkCanonicalParadigmId .observablesOperator,
        mkCanonicalParadigmId .observablesAlgebraic,
        mkCanonicalParadigmId .gaugeRedundancy ] }

def witten_index_zero_implies_breaking : MisconceptionRecord :=
  { id := "misconception.susy.witten_index_zero_implies_breaking"
    correctedClaim := mkCanonicalClaimId .susyWittenIndexZeroIsInconclusive
    misconception :=
      "A zero Witten index means supersymmetry is spontaneously broken."
    correction :=
      "A nonzero Witten index obstructs supersymmetry breaking under the stated framework supports. A zero index is inconclusive without additional analysis."
    formalization :=
      .falseProposition
        (∀ (System IndexValue : Type) (zero : IndexValue)
          (index : System -> IndexValue) (broken : System -> Prop) (system : System),
          index system = zero -> broken system)
        (∃ (System IndexValue : Type) (zero : IndexValue)
          (index : System -> IndexValue) (broken : System -> Prop) (system : System),
          index system = zero ∧ ¬ broken system)
        ⟨`PhysicsLogic.PaperLogic.Catalog.Misconceptions.PropositionSchemas.zeroIndexImpliesBreakingWrong_counterexample,
          by decide⟩
    mistakenOntologicalStatuses := [.frameworkRelative]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .susyQuantumMechanics,
        mkCanonicalFrameworkId .qftFourDN1SYM ] }

def finite_volume_spontaneous_breaking : MisconceptionRecord :=
  { id := "misconception.ssb.finite_volume_breaking"
    correctedClaim := mkCanonicalClaimId .ssbRequiresLimitOrSectorStructure
    misconception :=
      "A finite-volume quantum system literally has spontaneous symmetry breaking in the same sense as the thermodynamic or infinite-volume theory."
    correction :=
      "Spontaneous symmetry breaking requires careful treatment of limits, sectors, order parameters, boundary conditions, or algebraic representations. Finite-volume regulators usually preserve tunneling between would-be vacua."
    formalization :=
      .falseProposition
        (∀ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
          finiteVolume system -> ssb system)
        (∃ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
          finiteVolume system ∧ ¬ ssb system)
        ⟨`PhysicsLogic.PaperLogic.Catalog.Misconceptions.PropositionSchemas.finiteVolumeSSBWrong_counterexample,
          by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.emergentObject, .frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .qftSymmetryBreaking,
        mkCanonicalFrameworkId .qftWilsonianRG ]
    affectedParadigms :=
      [ mkCanonicalParadigmId .emergenceEffective,
        mkCanonicalParadigmId .observablesAlgebraic,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .infiniteVolumeSSB ] }

def finite_volume_regulator_is_theory : MisconceptionRecord :=
  { id := "misconception.regulator.finite_volume_is_physical_theory"
    correctedClaim :=
      mkCanonicalClaimId .regulatorBridgeToTargetTheoryRequiresSupport
    misconception :=
      "A finite-volume or lattice regulator automatically computes the unregulated physical theory."
    correction :=
      "A regulator defines a controlled auxiliary framework. Its relation to the target theory is a bridge claim requiring limits, sector matching, observable matching, and error or universality assumptions."
    formalization :=
      .dependencyCorrection
        ⟨`PhysicsLogic.QFT.Supersymmetry.CompactifiedSYMRegulator, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.bookkeepingDevice, .frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .qftWilsonianRG,
        mkCanonicalFrameworkId .qftRenormalized,
        mkCanonicalFrameworkId .qftFourDN1SYM ]
    affectedParadigms :=
      [ mkCanonicalParadigmId .emergenceEffective,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit ] }

def measurement_independence_optional : MisconceptionRecord :=
  { id := "misconception.bell.measurement_independence_optional"
    correctedClaim :=
      mkCanonicalClaimId .bellMeasurementIndependenceIsPremise
    misconception :=
      "Bell-locality and definite outcomes alone are the full premise set of the finite CHSH no-go theorem."
    correction :=
      "A Bell/CHSH premise set also includes measurement independence: the hidden-variable distribution is not allowed to depend on the detector settings. Rejecting it is the superdeterministic escape route."
    formalization :=
      .falseProposition
        (∀ (Model : Type)
          (locality definiteOutcomes bellBound : Model -> Prop) (model : Model),
          locality model -> definiteOutcomes model -> bellBound model)
        (∃ (Model : Type)
          (locality definiteOutcomes measurementIndependence bellBound : Model -> Prop)
          (model : Model),
          locality model ∧ definiteOutcomes model ∧
            ¬ measurementIndependence model ∧ ¬ bellBound model)
        ⟨`PhysicsLogic.PaperLogic.Catalog.Misconceptions.PropositionSchemas.bellWithoutMeasurementIndependenceWrong_counterexample,
          by decide⟩
    mistakenOntologicalStatuses := [.frameworkRelative]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .probabilityFiniteHiddenVariable,
        mkCanonicalFrameworkId .probabilityDeterministicHiddenVariable ]
    affectedParadigms :=
      [ mkCanonicalParadigmId .localityBell,
        mkCanonicalParadigmId .realismValueDefiniteness,
        mkCanonicalParadigmId .measurementOutcomeDefinite,
        mkCanonicalParadigmId .measurementIndependence ] }

def qft_entanglement_entropy_finite : MisconceptionRecord :=
  { id := "misconception.qft.entanglement_entropy_finite_number"
    correctedClaim :=
      mkCanonicalClaimId .qftEntanglementEntropyRequiresRegulatorOrAlgebra
    misconception :=
      "Entanglement entropy of a spatial region in QFT is an ordinary finite number."
    correction :=
      "Continuum QFT entanglement entropy is typically UV-divergent or algebraically subtle. Finite quantities require regulator, subtraction, relative entropy, mutual information, or algebraic framing."
    formalization :=
      .dependencyCorrection ⟨`PhysicsLogic.QuantumInformation.Entropy, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .qftEntanglementEntropy,
        mkCanonicalFrameworkId .qftAQFT ]
    affectedParadigms :=
      [ mkCanonicalParadigmId .observablesAlgebraic,
        mkCanonicalParadigmId .emergenceEffective ] }

def smatrix_primary_observable_universal : MisconceptionRecord :=
  { id := "misconception.smatrix.universal_primary_observable"
    correctedClaim := mkCanonicalClaimId .smatrixIsFrameworkRelative
    misconception :=
      "The S-matrix is the primary observable of every QFT."
    correction :=
      "The S-matrix is central for scattering frameworks with suitable asymptotic states. It is not the right primary observable for finite-volume systems, CFT observables, thermal settings, confined phases, or many generally covariant contexts."
    formalization :=
      .dependencyCorrection ⟨`PhysicsLogic.QFT.Smatrix.LSZ.LSZData, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .qftSmatrix,
        mkCanonicalFrameworkId .qftAQFT,
        mkCanonicalFrameworkId .qftFourDN1SYM ]
    affectedParadigms := [mkCanonicalParadigmId .observablesOperator] }

def weinberg_witten_stress_tensor_hypothesis_optional : MisconceptionRecord :=
  { id := "misconception.weinberg_witten.stress_tensor_hypothesis_optional"
    correctedClaim :=
      mkCanonicalClaimId .weinbergWittenNoLocalStressTensorSpinGtOne
    misconception :=
      "The Weinberg-Witten stress-tensor branch rules out high-spin massless particles without needing the local Lorentz-covariant stress-tensor and forward-limit hypotheses."
    correction :=
      "The no-go branch is conditional on those operator and analytic assumptions. The theorem is evaded when the required local Lorentz-covariant stress tensor or forward-limit bridge is absent."
    formalization :=
      .dependencyCorrection
        ⟨`PhysicsLogic.QFT.Smatrix.StressForwardLimitBridge, by decide⟩
    mistakenOntologicalStatuses := [.bookkeepingDevice]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    affectedParadigms := [mkCanonicalParadigmId .localityMicrocausality] }

def all : List MisconceptionRecord :=
  [ gauge_symmetry_physical_action,
    witten_index_zero_implies_breaking,
    finite_volume_spontaneous_breaking,
    finite_volume_regulator_is_theory,
    measurement_independence_optional,
    qft_entanglement_entropy_finite,
    smatrix_primary_observable_universal,
    weinberg_witten_stress_tensor_hypothesis_optional ]

end PhysicsLogic.PaperLogic.Catalog.Misconceptions
