import Std

/-!
# Philosophy-Level Architecture Basics

The top layer of PhysicsLogic is philosophical/paradigmatic: it records what a
framework counts as a physical state, observable, measurement, explanation, or
equivalence before technical notions such as phases, RG, universality, or
scattering are introduced.

This namespace is deliberately independent of `Papers/` and of the legacy-named
`PaperLogic/` source-tracing layer.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy

inductive CanonicalParadigmId where
  | bellLocalRealistVsQuantum
  | localityMicrocausality
  | localityNoSuperluminalSignaling
  | localityBell
  | observablesOperator
  | observablesAlgebraic
  | measurementProjective
  | measurementOperational
  | measurementOutcomeDefinite
  | measurementIndependence
  | experimenterFreeChoice
  | realismHiddenVariable
  | realismValueDefiniteness
  | realismCounterfactualDefiniteness
  | naturalnessWilsonian
  | naturalnessTechnical
  | naturalnessAnthropic
  | emergenceEffective
  | effectiveDescription
  | thermodynamicLimit
  | infiniteVolumeSSB
  | gaugeRedundancy
  | localityQuantumGravity
  | thermalTypicality
  | dualityPhysicalEquivalence
deriving DecidableEq, Repr

def CanonicalParadigmId.value : CanonicalParadigmId -> String
  | .bellLocalRealistVsQuantum => "paradigm.stack.bell.local_realist_vs_quantum"
  | .localityMicrocausality => "paradigm.locality.microcausality"
  | .localityNoSuperluminalSignaling => "paradigm.locality.no_superluminal_signaling"
  | .localityBell => "paradigm.locality.bell"
  | .observablesOperator => "paradigm.observables.operator"
  | .observablesAlgebraic => "paradigm.observables.algebraic"
  | .measurementProjective => "paradigm.measurement.projective"
  | .measurementOperational => "paradigm.measurement.operational"
  | .measurementOutcomeDefinite => "paradigm.measurement.outcome_definite"
  | .measurementIndependence => "paradigm.measurement.independence"
  | .experimenterFreeChoice => "paradigm.experimenter.free_choice"
  | .realismHiddenVariable => "paradigm.realism.hidden_variable"
  | .realismValueDefiniteness => "paradigm.realism.value_definiteness"
  | .realismCounterfactualDefiniteness => "paradigm.realism.counterfactual_definiteness"
  | .naturalnessWilsonian => "paradigm.naturalness.wilsonian"
  | .naturalnessTechnical => "paradigm.naturalness.technical"
  | .naturalnessAnthropic => "paradigm.naturalness.anthropic"
  | .emergenceEffective => "paradigm.emergence.effective"
  | .effectiveDescription => "paradigm.effective_description"
  | .thermodynamicLimit => "paradigm.thermodynamic_limit"
  | .infiniteVolumeSSB => "paradigm.infinite_volume.ssb"
  | .gaugeRedundancy => "paradigm.gauge.redundancy"
  | .localityQuantumGravity => "paradigm.locality.quantum_gravity"
  | .thermalTypicality => "paradigm.thermal.typicality"
  | .dualityPhysicalEquivalence => "paradigm.duality.physical_equivalence"

inductive CanonicalConceptId where
  | bellLocality
  | bellHiddenVariable
  | bellOutcomeDefiniteness
  | bellMeasurementIndependence
  | quantumOperatorObservable
  | bellFiniteLHVTCorrelation
  | quantumSingletSpinCorrelation
deriving DecidableEq, Repr

def CanonicalConceptId.value : CanonicalConceptId -> String
  | .bellLocality => "concept.bell.locality"
  | .bellHiddenVariable => "concept.bell.hidden_variable"
  | .bellOutcomeDefiniteness => "concept.bell.outcome_definiteness"
  | .bellMeasurementIndependence => "concept.bell.measurement_independence"
  | .quantumOperatorObservable => "concept.quantum.operator_observable"
  | .bellFiniteLHVTCorrelation => "concept.bell.finite_lhvt_correlation"
  | .quantumSingletSpinCorrelation => "concept.quantum.singlet_spin_correlation"

inductive CanonicalFrameworkId where
  | bellFiniteCHSH
  | qftWightman
  | qftAQFT
  | qftEuclideanOS
  | qftPathIntegral
  | qftWilsonianRG
  | qftRenormalized
  | qftSmatrix
  | qftAnomalies
  | qftSymmetryBreaking
  | qftThermalization
  | qftEntanglementEntropy
  | qftFourDN1SYM
  | susyQuantumMechanics
  | gaugeFlatTorusBundles
  | gaugeYangMills
  | gaugeVectorLike
  | gaugeGlobalForm
  | gaugeInstantonSectors
  | gaugeThetaVacua
  | quantumFiniteMeasurement
  | quantumStateRay
  | quantumMeasurementScheme
  | quantumSingletSpin
  | probabilityFiniteHiddenVariable
  | probabilityDeterministicHiddenVariable
  | probabilityStochasticHiddenVariable
  | quantumGravityLocality
  | dualityFramework
deriving DecidableEq, Repr

def CanonicalFrameworkId.value : CanonicalFrameworkId -> String
  | .bellFiniteCHSH => "framework.stack.bell.finite_chsh"
  | .qftWightman => "framework.qft.wightman"
  | .qftAQFT => "framework.qft.aqft"
  | .qftEuclideanOS => "framework.qft.euclidean.os"
  | .qftPathIntegral => "framework.qft.path_integral"
  | .qftWilsonianRG => "framework.qft.wilsonian_rg"
  | .qftRenormalized => "framework.qft.renormalized"
  | .qftSmatrix => "framework.qft.smatrix"
  | .qftAnomalies => "framework.qft.anomalies"
  | .qftSymmetryBreaking => "framework.qft.symmetry_breaking"
  | .qftThermalization => "framework.qft.thermalization"
  | .qftEntanglementEntropy => "framework.qft.entanglement_entropy"
  | .qftFourDN1SYM => "framework.qft.4d_n1_sym"
  | .susyQuantumMechanics => "framework.susy.quantum_mechanics"
  | .gaugeFlatTorusBundles => "framework.gauge.flat_torus_bundles"
  | .gaugeYangMills => "framework.gauge.yang_mills"
  | .gaugeVectorLike => "framework.gauge.vector_like"
  | .gaugeGlobalForm => "framework.gauge.global_form"
  | .gaugeInstantonSectors => "framework.gauge.instanton_sectors"
  | .gaugeThetaVacua => "framework.gauge.theta_vacua"
  | .quantumFiniteMeasurement => "framework.quantum.finite_measurement"
  | .quantumStateRay => "framework.quantum.state_ray"
  | .quantumMeasurementScheme => "framework.quantum.measurement_scheme"
  | .quantumSingletSpin => "framework.quantum.singlet_spin"
  | .probabilityFiniteHiddenVariable => "framework.probability.finite_hidden_variable"
  | .probabilityDeterministicHiddenVariable => "framework.probability.deterministic_hidden_variable"
  | .probabilityStochasticHiddenVariable => "framework.probability.stochastic_hidden_variable"
  | .quantumGravityLocality => "framework.quantum_gravity.locality"
  | .dualityFramework => "framework.duality"

inductive CanonicalBridgeId where
  | witten1982RegulatorToSym
deriving DecidableEq, Repr

def CanonicalBridgeId.value : CanonicalBridgeId -> String
  | .witten1982RegulatorToSym => "bridge.witten1982.regulator_to_sym"

inductive CanonicalClaimId where
  | qftRenormalizationCountertermsAreBareLagrangianTerms
  | gaugeSymmetryRedundancyAndObservableStructure
  | susyWittenIndexZeroIsInconclusive
  | stringCriticalDimensionRequiresFrameworkData
  | quantumPureStatesAreRays
  | quantumMeasurementSchemeHasOutcomesAndUpdate
  | qftWickRotationRequiresOSBridge
  | qftEuclideanPositivityIsFrameworkCondition
  | ssbRequiresLimitOrSectorStructure
  | regulatorBridgeToTargetTheoryRequiresSupport
  | naturalnessIsParadigmNotTheorem
  | bellMeasurementIndependenceIsPremise
  | rgPhysicalContentModuloScheme
  | thermalizationConceptsAreDistinct
  | qgLocalityRequiresGravitationalConstraints
  | qftEntanglementEntropyRequiresRegulatorOrAlgebra
  | anomaliesAreStructuralQuantumData
  | smatrixIsFrameworkRelative
  | dualityIsStructuredEquivalence
  | bellChshInequalityFiniteLHVT
  | bellQuantumChshViolation
  | bellNoFiniteLHVTReproducesSinglet
  | stackBellChshInequality
  | stackBellQuantumChshValue
  | stackBellNoFiniteLHVT
  | witten1982IndexDefinition
  | witten1982IndexBetaIndependence
  | witten1982NonzeroIndexObstructsSUSYBreaking
  | ampsFirewallEntropyContradiction
  | colemanNoContinuousSSB2D
  | zamolodchikovCFunctionMonotone
  | zamolodchikovRGIrreversibility
  | weinbergWittenNoCurrentChargeSpinGtHalf
  | weinbergWittenSpinOneNoCurrentCharge
  | weinbergWittenNoLocalStressTensorSpinGtOne
  | weinbergWittenSpinTwoNoLocalStressTensor
deriving DecidableEq, Repr

def CanonicalClaimId.value : CanonicalClaimId -> String
  | .qftRenormalizationCountertermsAreBareLagrangianTerms =>
      "claim.qft.renormalization.counterterms_are_bare_lagrangian_terms"
  | .gaugeSymmetryRedundancyAndObservableStructure =>
      "claim.gauge.symmetry_redundancy_and_observable_structure"
  | .susyWittenIndexZeroIsInconclusive =>
      "claim.susy.witten_index_zero_is_inconclusive"
  | .stringCriticalDimensionRequiresFrameworkData =>
      "claim.string.critical_dimension_requires_framework_data"
  | .quantumPureStatesAreRays => "claim.quantum.pure_states_are_rays"
  | .quantumMeasurementSchemeHasOutcomesAndUpdate =>
      "claim.quantum.measurement_scheme_has_outcomes_and_update"
  | .qftWickRotationRequiresOSBridge =>
      "claim.qft.wick_rotation_requires_os_bridge"
  | .qftEuclideanPositivityIsFrameworkCondition =>
      "claim.qft.euclidean_positivity_is_framework_condition"
  | .ssbRequiresLimitOrSectorStructure =>
      "claim.ssb.requires_limit_or_sector_structure"
  | .regulatorBridgeToTargetTheoryRequiresSupport =>
      "claim.regulator.bridge_to_target_theory_requires_support"
  | .naturalnessIsParadigmNotTheorem =>
      "claim.naturalness_is_paradigm_not_theorem"
  | .bellMeasurementIndependenceIsPremise =>
      "claim.bell.measurement_independence_is_premise"
  | .rgPhysicalContentModuloScheme =>
      "claim.rg_physical_content_modulo_scheme"
  | .thermalizationConceptsAreDistinct =>
      "claim.thermalization_concepts_are_distinct"
  | .qgLocalityRequiresGravitationalConstraints =>
      "claim.qg_locality_requires_gravitational_constraints"
  | .qftEntanglementEntropyRequiresRegulatorOrAlgebra =>
      "claim.qft_entanglement_entropy_requires_regulator_or_algebra"
  | .anomaliesAreStructuralQuantumData =>
      "claim.anomalies_are_structural_quantum_data"
  | .smatrixIsFrameworkRelative => "claim.smatrix_is_framework_relative"
  | .dualityIsStructuredEquivalence =>
      "claim.duality_is_structured_equivalence"
  | .bellChshInequalityFiniteLHVT =>
      "claim.bell.chsh_inequality.finite_lhvt"
  | .bellQuantumChshViolation => "claim.bell.quantum_chsh_violation"
  | .bellNoFiniteLHVTReproducesSinglet =>
      "claim.bell.no_finite_lhvt_reproduces_singlet"
  | .stackBellChshInequality => "claim.stack.bell.chsh_inequality"
  | .stackBellQuantumChshValue => "claim.stack.bell.quantum_chsh_value"
  | .stackBellNoFiniteLHVT => "claim.stack.bell.no_finite_lhvt"
  | .witten1982IndexDefinition => "claim.witten1982.index_definition"
  | .witten1982IndexBetaIndependence =>
      "claim.witten1982.index_beta_independence"
  | .witten1982NonzeroIndexObstructsSUSYBreaking =>
      "claim.witten1982.nonzero_index_obstructs_susy_breaking"
  | .ampsFirewallEntropyContradiction =>
      "claim.amps_2012.firewall_entropy_contradiction"
  | .colemanNoContinuousSSB2D =>
      "claim.coleman_1973.no_continuous_ssb_2d"
  | .zamolodchikovCFunctionMonotone =>
      "claim.zamolodchikov_1986.c_function_monotone"
  | .zamolodchikovRGIrreversibility =>
      "claim.zamolodchikov_1986.rg_irreversibility"
  | .weinbergWittenNoCurrentChargeSpinGtHalf =>
      "claim.weinberg_witten.no_current_charge_spin_gt_half"
  | .weinbergWittenSpinOneNoCurrentCharge =>
      "claim.weinberg_witten.spin_one_no_current_charge"
  | .weinbergWittenNoLocalStressTensorSpinGtOne =>
      "claim.weinberg_witten.no_local_stress_tensor_spin_gt_one"
  | .weinbergWittenSpinTwoNoLocalStressTensor =>
      "claim.weinberg_witten.spin_two_no_local_stress_tensor"

inductive CanonicalArgumentId where
  | stackBellChsh
  | stackBellQuantumChsh
  | stackBellNoGo
deriving DecidableEq, Repr

def CanonicalArgumentId.value : CanonicalArgumentId -> String
  | .stackBellChsh => "argument.stack.bell.chsh"
  | .stackBellQuantumChsh => "argument.stack.bell.quantum_chsh"
  | .stackBellNoGo => "argument.stack.bell.no_go"

inductive CanonicalPremiseId where
  | bellLocalityStructural
  | bellHiddenVariableRealism
  | bellMeasurementOutcomeDefinite
  | bellMeasurementIndependence
  | quantumObservablesOperator
deriving DecidableEq, Repr

def CanonicalPremiseId.value : CanonicalPremiseId -> String
  | .bellLocalityStructural => "premise.bell.locality.structural"
  | .bellHiddenVariableRealism => "premise.bell.hidden_variable.realism"
  | .bellMeasurementOutcomeDefinite =>
      "premise.bell.measurement.outcome_definite"
  | .bellMeasurementIndependence =>
      "premise.bell.measurement.independence"
  | .quantumObservablesOperator => "premise.quantum.observables.operator"

/-- Status of an identifier relative to the canonical philosophy taxonomy.

`legacyString` is a compatibility marker for pre-audit open string identifiers;
new non-canonical identifiers should use `adhocAudited` with a rationale and
source tag. -/
inductive TaxonomyIdStatus where
  | canonical
  | adhocAudited
  | legacyString
deriving DecidableEq, Repr, Inhabited

/-- Audit metadata for canonical/open taxonomy identifiers.  This makes
non-canonical IDs visible to Lean queries instead of letting arbitrary strings
silently masquerade as canonical paradigms, concepts, or frameworks. -/
structure TaxonomyIdProvenance where
  status : TaxonomyIdStatus
  rationale : String := ""
  sourceTag : String := ""
deriving DecidableEq, Repr, Inhabited

namespace TaxonomyIdProvenance

def canonical : TaxonomyIdProvenance :=
  { status := TaxonomyIdStatus.canonical
    rationale := "canonical taxonomy id"
    sourceTag := "PhysicsLogic.Philosophy.Canonical" }

def legacyString : TaxonomyIdProvenance :=
  { status := TaxonomyIdStatus.legacyString
    rationale := "legacy open string id; audit and upgrade to canonical or adhocAudited"
    sourceTag := "legacy" }

def adhocAudited (rationale sourceTag : String) : TaxonomyIdProvenance :=
  { status := TaxonomyIdStatus.adhocAudited
    rationale := rationale
    sourceTag := sourceTag }

def IsCanonical (p : TaxonomyIdProvenance) : Prop :=
  p.status = TaxonomyIdStatus.canonical

def IsAudited (p : TaxonomyIdProvenance) : Prop :=
  p.status = TaxonomyIdStatus.canonical ∨
    (p.status = TaxonomyIdStatus.adhocAudited ∧
      p.rationale ≠ "" ∧ p.sourceTag ≠ "")

def IsLegacyString (p : TaxonomyIdProvenance) : Prop :=
  p.status = TaxonomyIdStatus.legacyString

end TaxonomyIdProvenance

structure ParadigmId where
  value : String
  canonical : Option CanonicalParadigmId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ConceptId where
  value : String
  canonical : Option CanonicalConceptId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure FrameworkId where
  value : String
  canonical : Option CanonicalFrameworkId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure BridgeId where
  value : String
  canonical : Option CanonicalBridgeId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ClaimId where
  value : String
  canonical : Option CanonicalClaimId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ArgumentId where
  value : String
  canonical : Option CanonicalArgumentId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure PremiseId where
  value : String
  canonical : Option CanonicalPremiseId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure HumanName where
  short : String
  full : String
deriving Repr, Inhabited

/-- Legacy open-string constructor. Prefer `mkCanonicalParadigmId` or
`mkAdhocParadigmId` so taxonomy status is explicit. -/
def mkParadigmId (s : String) : ParadigmId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalConceptId` or
`mkAdhocConceptId` so taxonomy status is explicit. -/
def mkConceptId (s : String) : ConceptId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalFrameworkId` or
`mkAdhocFrameworkId` so taxonomy status is explicit. -/
def mkFrameworkId (s : String) : FrameworkId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalBridgeId` or
`mkAdhocBridgeId` so taxonomy status is explicit. -/
def mkBridgeId (s : String) : BridgeId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalClaimId` or
`mkAdhocClaimId` so taxonomy status is explicit. -/
def mkClaimId (s : String) : ClaimId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalArgumentId` or
`mkAdhocArgumentId` so taxonomy status is explicit. -/
def mkArgumentId (s : String) : ArgumentId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

/-- Legacy open-string constructor. Prefer `mkCanonicalPremiseId` or
`mkAdhocPremiseId` so taxonomy status is explicit. -/
def mkPremiseId (s : String) : PremiseId :=
  { value := s, provenance := TaxonomyIdProvenance.legacyString }

def mkCanonicalParadigmId (id : CanonicalParadigmId) : ParadigmId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalConceptId (id : CanonicalConceptId) : ConceptId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalFrameworkId (id : CanonicalFrameworkId) : FrameworkId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalBridgeId (id : CanonicalBridgeId) : BridgeId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalClaimId (id : CanonicalClaimId) : ClaimId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalArgumentId (id : CanonicalArgumentId) : ArgumentId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkCanonicalPremiseId (id : CanonicalPremiseId) : PremiseId :=
  { value := id.value
    canonical := some id
    provenance := TaxonomyIdProvenance.canonical }

def mkAdhocParadigmId (s rationale sourceTag : String) : ParadigmId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocConceptId (s rationale sourceTag : String) : ConceptId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocFrameworkId (s rationale sourceTag : String) : FrameworkId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocBridgeId (s rationale sourceTag : String) : BridgeId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocClaimId (s rationale sourceTag : String) : ClaimId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocArgumentId (s rationale sourceTag : String) : ArgumentId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def mkAdhocPremiseId (s rationale sourceTag : String) : PremiseId :=
  { value := s
    canonical := none
    provenance := TaxonomyIdProvenance.adhocAudited rationale sourceTag }

def ParadigmId.IsAudited (id : ParadigmId) : Prop :=
  id.provenance.IsAudited

def ConceptId.IsAudited (id : ConceptId) : Prop :=
  id.provenance.IsAudited

def FrameworkId.IsAudited (id : FrameworkId) : Prop :=
  id.provenance.IsAudited

def BridgeId.IsAudited (id : BridgeId) : Prop :=
  id.provenance.IsAudited

def ClaimId.IsAudited (id : ClaimId) : Prop :=
  id.provenance.IsAudited

def ArgumentId.IsAudited (id : ArgumentId) : Prop :=
  id.provenance.IsAudited

def PremiseId.IsAudited (id : PremiseId) : Prop :=
  id.provenance.IsAudited

def ParadigmId.IsLegacyString (id : ParadigmId) : Prop :=
  id.provenance.IsLegacyString

def ConceptId.IsLegacyString (id : ConceptId) : Prop :=
  id.provenance.IsLegacyString

def FrameworkId.IsLegacyString (id : FrameworkId) : Prop :=
  id.provenance.IsLegacyString

def BridgeId.IsLegacyString (id : BridgeId) : Prop :=
  id.provenance.IsLegacyString

def ClaimId.IsLegacyString (id : ClaimId) : Prop :=
  id.provenance.IsLegacyString

def ArgumentId.IsLegacyString (id : ArgumentId) : Prop :=
  id.provenance.IsLegacyString

def PremiseId.IsLegacyString (id : PremiseId) : Prop :=
  id.provenance.IsLegacyString

theorem mkParadigmId_isLegacyString (s : String) :
    (mkParadigmId s).IsLegacyString :=
  rfl

theorem mkConceptId_isLegacyString (s : String) :
    (mkConceptId s).IsLegacyString :=
  rfl

theorem mkFrameworkId_isLegacyString (s : String) :
    (mkFrameworkId s).IsLegacyString :=
  rfl

theorem mkBridgeId_isLegacyString (s : String) :
    (mkBridgeId s).IsLegacyString :=
  rfl

theorem mkClaimId_isLegacyString (s : String) :
    (mkClaimId s).IsLegacyString :=
  rfl

theorem mkArgumentId_isLegacyString (s : String) :
    (mkArgumentId s).IsLegacyString :=
  rfl

theorem mkPremiseId_isLegacyString (s : String) :
    (mkPremiseId s).IsLegacyString :=
  rfl

theorem mkCanonicalParadigmId_isAudited (id : CanonicalParadigmId) :
    (mkCanonicalParadigmId id).IsAudited := by
  left
  rfl

theorem mkCanonicalConceptId_isAudited (id : CanonicalConceptId) :
    (mkCanonicalConceptId id).IsAudited := by
  left
  rfl

theorem mkCanonicalFrameworkId_isAudited (id : CanonicalFrameworkId) :
    (mkCanonicalFrameworkId id).IsAudited := by
  left
  rfl

theorem mkCanonicalBridgeId_isAudited (id : CanonicalBridgeId) :
    (mkCanonicalBridgeId id).IsAudited := by
  left
  rfl

theorem mkCanonicalClaimId_isAudited (id : CanonicalClaimId) :
    (mkCanonicalClaimId id).IsAudited := by
  left
  rfl

theorem mkCanonicalArgumentId_isAudited (id : CanonicalArgumentId) :
    (mkCanonicalArgumentId id).IsAudited := by
  left
  rfl

theorem mkCanonicalPremiseId_isAudited (id : CanonicalPremiseId) :
    (mkCanonicalPremiseId id).IsAudited := by
  left
  rfl

theorem mkAdhocParadigmId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocParadigmId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocConceptId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocConceptId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocFrameworkId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocFrameworkId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocBridgeId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocBridgeId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocClaimId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocClaimId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocArgumentId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocArgumentId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

theorem mkAdhocPremiseId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocPremiseId s rationale sourceTag).IsAudited := by
  right
  exact ⟨rfl, hRationale, hSourceTag⟩

inductive FormalizationLayer where
  | philosophicalParadigm
  | technicalFramework
  | mathematicalSupport
  | benchmarkAudit
deriving DecidableEq, Repr

inductive SemanticStatus where
  | primitive
  | defined
  | assumed
  | imported
  | rejected
  | provisional
deriving DecidableEq, Repr

inductive OntologicalStatus where
  | physicalObject
  | operationalRecord
  | gaugeRepresentative
  | mathematicalRepresentative
  | effectiveObject
  | emergentObject
  | bookkeepingDevice
  | frameworkRelative
deriving DecidableEq, Repr

end PhysicsLogic.Philosophy
