import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms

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

def ZeroIndexImpliesBreakingWrong : Prop :=
  ∀ (System IndexValue : Type) (zero : IndexValue)
    (index : System -> IndexValue) (broken : System -> Prop) (system : System),
    index system = zero -> broken system

def ZeroIndexInconclusiveCorrection : Prop :=
  ∃ (System IndexValue : Type) (zero : IndexValue)
    (index : System -> IndexValue) (broken : System -> Prop) (system : System),
    index system = zero ∧ ¬ broken system

def StateVectorUniquelyIsPhysicalStateWrong : Prop :=
  ∀ (Vector PhysicalState : Type) (represents : Vector -> PhysicalState -> Prop),
    ∀ (v₁ v₂ : Vector) (state : PhysicalState),
      represents v₁ state -> represents v₂ state -> v₁ = v₂

def StateVectorRepresentativeCorrection : Prop :=
  ∃ (Vector PhysicalState : Type) (represents : Vector -> PhysicalState -> Prop)
    (v₁ v₂ : Vector) (state : PhysicalState),
    v₁ ≠ v₂ ∧ represents v₁ state ∧ represents v₂ state

def ObservableFullySpecifiesMeasurementWrong : Prop :=
  ∀ (Measurement Observable : Type) (observableOf : Measurement -> Observable),
    ∀ m₁ m₂ : Measurement, observableOf m₁ = observableOf m₂ -> m₁ = m₂

def MeasurementSchemeCorrection : Prop :=
  ∃ (Measurement Observable : Type) (observableOf : Measurement -> Observable)
    (m₁ m₂ : Measurement),
    m₁ ≠ m₂ ∧ observableOf m₁ = observableOf m₂

def EuclideanPathIntegralAlwaysPositiveWrong : Prop :=
  ∀ (Theory Weight : Type) (weight : Theory -> Weight) (positive : Weight -> Prop)
    (theory : Theory),
    positive (weight theory)

def EuclideanPositivityConditionCorrection : Prop :=
  ∃ (Theory Weight : Type) (weight : Theory -> Weight) (positive : Weight -> Prop)
    (theory : Theory),
    ¬ positive (weight theory)

def FiniteVolumeSSBWrong : Prop :=
  ∀ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
    finiteVolume system -> ssb system

def SSBRequiresLimitCorrection : Prop :=
  ∃ (System : Type) (finiteVolume ssb : System -> Prop) (system : System),
    finiteVolume system ∧ ¬ ssb system

def NaturalnessForcesParametersWrong : Prop :=
  ∀ (Model Parameter : Type) (natural : Model -> Prop)
    (parameterValue : Model -> Parameter) (target : Parameter) (model : Model),
    natural model -> parameterValue model = target

def NaturalnessParadigmCorrection : Prop :=
  ∃ (Model : Type) (natural : Model -> Prop) (model : Model),
    natural model

def BellWithoutMeasurementIndependenceWrong : Prop :=
  ∀ (Model : Type)
    (locality definiteOutcomes bellBound : Model -> Prop) (model : Model),
    locality model -> definiteOutcomes model -> bellBound model

def BellMeasurementIndependenceCorrection : Prop :=
  ∀ (Model : Type)
    (locality definiteOutcomes measurementIndependence bellBound : Model -> Prop)
    (model : Model),
    locality model -> definiteOutcomes model -> measurementIndependence model ->
      bellBound model

def RGFlowSchemeIndependentWrong : Prop :=
  ∀ (Theory Scheme Trajectory : Type) (flow : Theory -> Scheme -> Trajectory)
    (theory : Theory) (scheme₁ scheme₂ : Scheme),
    flow theory scheme₁ = flow theory scheme₂

def RGFlowSchemeDependenceCorrection : Prop :=
  ∃ (Theory Scheme Trajectory : Type) (flow : Theory -> Scheme -> Trajectory)
    (theory : Theory) (scheme₁ scheme₂ : Scheme),
    flow theory scheme₁ ≠ flow theory scheme₂

end PropositionSchemas

def qft_counterterms_external_terms : MisconceptionRecord :=
  { id := "misconception.qft.counterterms_external_terms"
    correctedClaim :=
      mkCanonicalClaimId .qftRenormalizationCountertermsAreBareLagrangianTerms
    misconception :=
      "Counterterms are extra objects added after the real Lagrangian has been defined."
    correction :=
      "In a regularized path-integral presentation, counterterms are terms in the bare Lagrangian/action. Renormalization defines physical couplings and operators relative to bare parameters, insertions, regulator data, and scheme choices."
    formalization :=
      .typeLevelCorrection
        ⟨`PhysicsLogic.QFT.Renormalization.BareLagrangianPresentation, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.bookkeepingDevice, .frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_path_integral,
        Frameworks.qft_renormalized,
        Frameworks.qft_wilsonian_rg ]
    affectedParadigms := [Paradigms.observables_operator] }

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
      [ Frameworks.gauge_flat_torus_bundles,
        Frameworks.qft_four_d_n1_sym ]
    affectedParadigms :=
      [ Paradigms.observables_operator,
        Paradigms.observables_algebraic,
        Paradigms.gauge_redundancy ] }

def witten_index_zero_implies_breaking : MisconceptionRecord :=
  { id := "misconception.susy.witten_index_zero_implies_breaking"
    correctedClaim := mkCanonicalClaimId .susyWittenIndexZeroIsInconclusive
    misconception :=
      "A zero Witten index means supersymmetry is spontaneously broken."
    correction :=
      "A nonzero Witten index obstructs supersymmetry breaking under the stated framework supports. A zero index is inconclusive without additional analysis."
    formalization :=
      .falseProposition
        PropositionSchemas.ZeroIndexImpliesBreakingWrong
        PropositionSchemas.ZeroIndexInconclusiveCorrection
        ⟨`PhysicsLogic.QFT.Supersymmetry.IndexObstructsSUSYBreaking, by decide⟩
    mistakenOntologicalStatuses := [.frameworkRelative]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.susy_quantum_mechanics,
        Frameworks.qft_four_d_n1_sym ] }

def string_critical_dimension_slogan : MisconceptionRecord :=
  { id := "misconception.string.critical_dimension_slogan"
    correctedClaim :=
      mkCanonicalClaimId .stringCriticalDimensionRequiresFrameworkData
    misconception :=
      "The statement 'critical dimension equals 26 or 10' is a sufficient definition of a string theory."
    correction :=
      "Critical-dimension statements depend on worldsheet field content, ghost systems, anomaly cancellation, supersymmetry, background choice, and quantization framework. They should not be encoded as trivial constants."
    formalization :=
      .dependencyCorrection
        ⟨`PhysicsLogic.StringTheory.SuperstringQuantization.SuperWeylCriticalityData, by decide⟩
    mistakenOntologicalStatuses := [.bookkeepingDevice]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedParadigms := [Paradigms.observables_operator] }

def quantum_state_vector_is_physical_state : MisconceptionRecord :=
  { id := "misconception.quantum.state_vector_is_physical_state"
    correctedClaim := mkCanonicalClaimId .quantumPureStatesAreRays
    misconception :=
      "A normalized Hilbert-space vector is literally the physical pure state."
    correction :=
      "A normalized vector is a representative of a ray. Overall unit complex phases are representational redundancy unless a source explicitly tracks a phase convention."
    formalization :=
      .falseProposition
        PropositionSchemas.StateVectorUniquelyIsPhysicalStateWrong
        PropositionSchemas.StateVectorRepresentativeCorrection
        ⟨`PhysicsLogic.Quantum.PureStateRay, by decide⟩
    mistakenOntologicalStatuses := [.mathematicalRepresentative]
    correctedOntologicalStatuses := [.physicalObject, .frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.quantum_state_ray,
        Frameworks.quantum_finite_measurement ]
    affectedParadigms :=
      [ Paradigms.observables_operator,
        Paradigms.measurement_operational ] }

def measurement_equals_observable_only : MisconceptionRecord :=
  { id := "misconception.quantum.measurement_equals_observable_only"
    correctedClaim :=
      mkCanonicalClaimId .quantumMeasurementSchemeHasOutcomesAndUpdate
    misconception :=
      "Specifying an observable alone fully specifies a measurement."
    correction :=
      "A measurement formalization may also need the outcome space, probability rule, state-update convention, apparatus idealization, and operational support."
    formalization :=
      .falseProposition
        PropositionSchemas.ObservableFullySpecifiesMeasurementWrong
        PropositionSchemas.MeasurementSchemeCorrection
        ⟨`PhysicsLogic.Quantum.MeasurementScheme, by decide⟩
    mistakenOntologicalStatuses := [.mathematicalRepresentative]
    correctedOntologicalStatuses := [.operationalRecord, .frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.quantum_measurement_scheme,
        Frameworks.quantum_finite_measurement ]
    affectedParadigms :=
      [ Paradigms.measurement_projective,
        Paradigms.measurement_operational,
        Paradigms.observables_operator ] }

def wick_rotation_is_substitution : MisconceptionRecord :=
  { id := "misconception.qft.wick_rotation_is_substitution"
    correctedClaim := mkCanonicalClaimId .qftWickRotationRequiresOSBridge
    misconception :=
      "Euclidean QFT is obtained from Lorentzian QFT by the formal substitution t -> -i tau."
    correction :=
      "Wick rotation is a framework bridge requiring analyticity, spectrum, reflection positivity, and reconstruction hypotheses. A symbolic substitution is not a definition of equivalence."
    formalization :=
      .dependencyCorrection ⟨`PhysicsLogic.QFT.Euclidean.WickRotation, by decide⟩
    mistakenOntologicalStatuses := [.bookkeepingDevice]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_wightman,
        Frameworks.qft_euclidean_os,
        Frameworks.qft_path_integral ]
    affectedParadigms := [Paradigms.observables_operator] }

def euclidean_path_integral_positive : MisconceptionRecord :=
  { id := "misconception.qft.euclidean_path_integral_positive"
    correctedClaim :=
      mkCanonicalClaimId .qftEuclideanPositivityIsFrameworkCondition
    misconception :=
      "Every Euclidean path integral has a positive probability measure."
    correction :=
      "Euclidean positivity is a substantive condition. Fermions, theta terms, real-time remnants, gauge fixing, and sign problems can obstruct a naive probability interpretation."
    formalization :=
      .falseProposition
        PropositionSchemas.EuclideanPathIntegralAlwaysPositiveWrong
        PropositionSchemas.EuclideanPositivityConditionCorrection
        ⟨`PhysicsLogic.QFT.Euclidean.OSReflectionPositivity, by decide⟩
    mistakenOntologicalStatuses := [.operationalRecord]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_euclidean_os,
        Frameworks.qft_path_integral,
        Frameworks.gauge_yang_mills ]
    affectedParadigms :=
      [ Paradigms.observables_operator,
        Paradigms.measurement_operational ] }

def finite_volume_spontaneous_breaking : MisconceptionRecord :=
  { id := "misconception.ssb.finite_volume_breaking"
    correctedClaim := mkCanonicalClaimId .ssbRequiresLimitOrSectorStructure
    misconception :=
      "A finite-volume quantum system literally has spontaneous symmetry breaking in the same sense as the thermodynamic or infinite-volume theory."
    correction :=
      "Spontaneous symmetry breaking requires careful treatment of limits, sectors, order parameters, boundary conditions, or algebraic representations. Finite-volume regulators usually preserve tunneling between would-be vacua."
    formalization :=
      .falseProposition
        PropositionSchemas.FiniteVolumeSSBWrong
        PropositionSchemas.SSBRequiresLimitCorrection
        ⟨`PhysicsLogic.QFT.GaugeTheory.VectorLikeGaugeTheory, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.emergentObject, .frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_symmetry_breaking,
        Frameworks.qft_wilsonian_rg ]
    affectedParadigms :=
      [ Paradigms.emergence_effective,
        Paradigms.observables_algebraic,
        Paradigms.thermodynamic_limit,
        Paradigms.infinite_volume_ssb ] }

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
      [ Frameworks.qft_wilsonian_rg,
        Frameworks.qft_renormalized,
        Frameworks.qft_four_d_n1_sym ]
    affectedParadigms :=
      [ Paradigms.emergence_effective,
        Paradigms.effective_description,
        Paradigms.thermodynamic_limit ] }

def naturalness_is_theorem : MisconceptionRecord :=
  { id := "misconception.naturalness.is_theorem"
    correctedClaim := mkCanonicalClaimId .naturalnessIsParadigmNotTheorem
    misconception :=
      "Naturalness is a theorem forcing parameters to take particular values."
    correction :=
      "Naturalness is an explanatory or evidential paradigm, often implemented through Wilsonian sensitivity or symmetry arguments. It is not by itself a mathematical theorem about a model."
    formalization :=
      .falseProposition
        PropositionSchemas.NaturalnessForcesParametersWrong
        PropositionSchemas.NaturalnessParadigmCorrection
        ⟨`PhysicsLogic.Philosophy.ParadigmAxis.naturalness, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks := [Frameworks.qft_wilsonian_rg]
    affectedParadigms :=
      [ Paradigms.naturalness_wilsonian,
        Paradigms.naturalness_technical,
        Paradigms.naturalness_anthropic ] }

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
        PropositionSchemas.BellWithoutMeasurementIndependenceWrong
        PropositionSchemas.BellMeasurementIndependenceCorrection
        ⟨`Bell.LHVT, by decide⟩
    mistakenOntologicalStatuses := [.frameworkRelative]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.probability_finite_hidden_variable,
        Frameworks.probability_deterministic_hidden_variable ]
    affectedParadigms :=
      [ Paradigms.locality_bell,
        Paradigms.realism_value_definiteness,
        Paradigms.measurement_outcome_definite,
        Paradigms.measurement_independence ] }

def rg_flow_scheme_independent : MisconceptionRecord :=
  { id := "misconception.rg.scheme_independent_flow"
    correctedClaim := mkCanonicalClaimId .rgPhysicalContentModuloScheme
    misconception :=
      "The beta function or RG trajectory is a scheme-independent physical observable."
    correction :=
      "RG data depends on coordinates, subtraction conventions, cutoff choices, and operator bases. Universal quantities require explicit scheme-invariant formulation or controlled comparison maps."
    formalization :=
      .falseProposition
        PropositionSchemas.RGFlowSchemeIndependentWrong
        PropositionSchemas.RGFlowSchemeDependenceCorrection
        ⟨`PhysicsLogic.QFT.RG.RGFramework, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_wilsonian_rg,
        Frameworks.qft_renormalized ]
    affectedParadigms := [Paradigms.emergence_effective] }

def thermalization_chaos_eth_identified : MisconceptionRecord :=
  { id := "misconception.thermalization.chaos_eth_ergodicity_identified"
    correctedClaim := mkCanonicalClaimId .thermalizationConceptsAreDistinct
    misconception :=
      "Thermalization, chaos, ergodicity, mixing, and ETH are interchangeable names for the same property."
    correction :=
      "These are distinct technical notions with different hypotheses and observables. A paper must state which mechanism or diagnostic is being used."
    formalization :=
      .dependencyCorrection
        ⟨`PhysicsLogic.Philosophy.TechnicalConceptKind.thermalization, by decide⟩
    mistakenOntologicalStatuses := [.emergentObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks := [Frameworks.qft_thermalization]
    affectedParadigms :=
      [ Paradigms.thermal_typicality,
        Paradigms.emergence_effective ] }

def qg_locality_factorization : MisconceptionRecord :=
  { id := "misconception.qg.locality_factorization"
    correctedClaim :=
      mkCanonicalClaimId .qgLocalityRequiresGravitationalConstraints
    misconception :=
      "Locality and tensor-factorization in quantum gravity work exactly as in nongravitational QFT."
    correction :=
      "Gauge constraints, diffeomorphism invariance, gravitational dressing, boundary charges, and holographic encoding can obstruct naive local tensor-factorization."
    formalization :=
      .dependencyCorrection ⟨`PhysicsLogic.Philosophy.ParadigmAxis.locality, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.quantum_gravity_locality,
        Frameworks.qft_aqft ]
    affectedParadigms :=
      [ Paradigms.locality_quantum_gravity,
        Paradigms.observables_algebraic ] }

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
      [ Frameworks.qft_entanglement_entropy,
        Frameworks.qft_aqft ]
    affectedParadigms :=
      [ Paradigms.observables_algebraic,
        Paradigms.emergence_effective ] }

def anomaly_is_mistake : MisconceptionRecord :=
  { id := "misconception.anomaly.is_mistake"
    correctedClaim := mkCanonicalClaimId .anomaliesAreStructuralQuantumData
    misconception :=
      "An anomaly is always an inconsistency or calculation error."
    correction :=
      "Anomalies can be structural quantum data. Gauge anomalies obstruct consistency unless cancelled; global and mixed anomalies often encode real constraints and matching conditions."
    formalization :=
      .dependencyCorrection ⟨`PhysicsLogic.QFT.PathIntegral.Anomalies, by decide⟩
    mistakenOntologicalStatuses := [.bookkeepingDevice]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks :=
      [ Frameworks.qft_anomalies,
        Frameworks.gauge_yang_mills ]
    affectedParadigms := [Paradigms.observables_operator] }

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
      [ Frameworks.qft_smatrix,
        Frameworks.qft_aqft,
        Frameworks.qft_four_d_n1_sym ]
    affectedParadigms := [Paradigms.observables_operator] }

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
      [ Frameworks.qft_wightman,
        Frameworks.qft_smatrix ]
    affectedParadigms := [Paradigms.locality_microcausality] }

def duality_literal_identity : MisconceptionRecord :=
  { id := "misconception.duality.literal_identity"
    correctedClaim := mkCanonicalClaimId .dualityIsStructuredEquivalence
    misconception :=
      "Dual theories are literally identical descriptions with no translation data."
    correction :=
      "A duality is a structured equivalence or bridge specifying mapped objects, observables, regimes, parameters, and possible lost or emergent structures. It should not erase the translation layer."
    formalization :=
      .dependencyCorrection
        ⟨`PhysicsLogic.Philosophy.TechnicalConceptKind.duality, by decide⟩
    mistakenOntologicalStatuses := [.physicalObject]
    correctedOntologicalStatuses := [.frameworkRelative]
    affectedFrameworks := [Frameworks.duality_framework]
    affectedParadigms :=
      [ Paradigms.duality_physical_equivalence,
        Paradigms.emergence_effective ] }

def all : List MisconceptionRecord :=
  [ qft_counterterms_external_terms,
    gauge_symmetry_physical_action,
    witten_index_zero_implies_breaking,
    string_critical_dimension_slogan,
    quantum_state_vector_is_physical_state,
    measurement_equals_observable_only,
    wick_rotation_is_substitution,
    euclidean_path_integral_positive,
    finite_volume_spontaneous_breaking,
    finite_volume_regulator_is_theory,
    naturalness_is_theorem,
    measurement_independence_optional,
    rg_flow_scheme_independent,
    thermalization_chaos_eth_identified,
    qg_locality_factorization,
    qft_entanglement_entropy_finite,
    anomaly_is_mistake,
    smatrix_primary_observable_universal,
    weinberg_witten_stress_tensor_hypothesis_optional,
    duality_literal_identity ]

def recordsAll (p : MisconceptionRecord -> Prop) :
    List MisconceptionRecord -> Prop
  | [] => True
  | record :: records => p record ∧ recordsAll p records

def allCorrectedClaimsAudited : Prop :=
  recordsAll MisconceptionRecord.CorrectedClaimAudited all

theorem all_correctedClaims_audited : allCorrectedClaimsAudited := by
  simp [allCorrectedClaimsAudited, recordsAll,
    MisconceptionRecord.CorrectedClaimAudited, all,
    qft_counterterms_external_terms, gauge_symmetry_physical_action,
    witten_index_zero_implies_breaking, string_critical_dimension_slogan,
    quantum_state_vector_is_physical_state, measurement_equals_observable_only,
    wick_rotation_is_substitution, euclidean_path_integral_positive,
    finite_volume_spontaneous_breaking, finite_volume_regulator_is_theory,
    naturalness_is_theorem, measurement_independence_optional,
    rg_flow_scheme_independent, thermalization_chaos_eth_identified,
    qg_locality_factorization, qft_entanglement_entropy_finite,
    anomaly_is_mistake, smatrix_primary_observable_universal,
    weinberg_witten_stress_tensor_hypothesis_optional,
    duality_literal_identity, PhysicsLogic.Philosophy.ClaimId.IsAudited,
    PhysicsLogic.Philosophy.TaxonomyIdProvenance.IsAudited,
    PhysicsLogic.PaperLogic.mkCanonicalClaimId,
    PhysicsLogic.Philosophy.mkCanonicalClaimId,
    PhysicsLogic.Philosophy.TaxonomyIdProvenance.canonical]

end PhysicsLogic.PaperLogic.Catalog.Misconceptions
