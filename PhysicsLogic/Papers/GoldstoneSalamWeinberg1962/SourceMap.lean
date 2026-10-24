import PhysicsLogic.Logic.Route

/-!
# Goldstone-Salam-Weinberg 1962 Source Map

This auxiliary module records the order, provenance, and epistemic status of
the routes in the original paper. The physical semantics are defined in
`PhysicsLogic.Papers.GoldstoneSalamWeinberg1962`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GoldstoneSalamWeinberg1962

open PhysicsLogic.Logic

inductive Atom where
  | selectedBrokenVacuumSetup
  | perturbativeScalarLocalSetup
  | perturbativeScalarSetup
  | perturbativeProperGraphCalculation
  | inversePropagatorSingularAtZero
  | perturbativePoleInterpretation
  | perturbativeMasslessParticle

  | generalCurrentAssumptions
  | generalCurrentSpectralCalculation
  | sharedSpectralBridge
  | gaplessParticleInPhysicalSpectrum

  | brokenVacuumChargeAssumptions
  | brokenVacuumChargeCalculation
  | nonannihilatingVacuumCharge
  | chargeLorentzAssumptions
  | chargeLorentzCalculation
  | fullyMassiveSpectrumExcluded
  | masslessVacuumRoleInterpretation
  | masslessModesRepresentVacuumFamily
  | generalProofControlAssessment

  | compositeNambuAssessment
  | approximateCompositePole
  | exactCompositePoleUnestablished
  | vacuumExpectationPoleConjecture
  | fermionMassPoleConjecture
  | noninvariantBosonMassPoleConjecture
  | sectionThreeConditionalPromotion
  | compositePerturbativeExtension
  | qualifiedMechanismProspects

  | paperProspects
  | alternativeResolutionsRemain
  | paperProspectsQualifications
deriving DecidableEq, Repr

inductive ClaimId where
  | brokenSetup
  | perturbativeLocalSetup
  | perturbativeSetup
  | graphCalculation
  | singularInverse
  | poleInterpretation
  | perturbativeConclusion

  | currentAssumptions
  | spectralCalculation
  | spectrumBridge
  | generalConclusion

  | brokenChargeAssumptions
  | brokenChargeCalculation
  | nonannihilatingCharge
  | chargeAssumptions
  | chargeCalculation
  | chargeConclusion
  | vacuumRoleInterpretation
  | vacuumFamilyRole
  | generalProofScope

  | compositeAssessment
  | approximatePole
  | exactPoleScope
  | vacuumPoleConjecture
  | fermionPoleConjecture
  | bosonMassPoleConjecture
  | conditionalPromotion
  | compositeExtension
  | mechanismProspects

  | prospects
  | alternatives
  | prospectsQualifications
deriving DecidableEq, Repr

inductive StepId where
  | stateBrokenSetup
  | statePerturbativeLocalSetup
  | assemblePerturbativeSetup
  | supplyGraphCalculation
  | deriveSingularInverse
  | statePoleInterpretation
  | inferPerturbativeMasslessParticle

  | stateCurrentAssumptions
  | supplySpectralCalculation
  | realizeSpectrumBridge
  | deriveGeneralMasslessParticle

  | stateBrokenChargeAssumptions
  | supplyBrokenChargeCalculation
  | deriveNonannihilatingCharge
  | stateChargeAssumptions
  | supplyChargeCalculation
  | excludeFullyMassiveSpectrum
  | stateVacuumRoleInterpretation
  | inferVacuumFamilyRole
  | stateGeneralProofScope

  | stateCompositeAssessment
  | retainApproximatePole
  | retainExactPoleScope
  | stateVacuumPoleConjecture
  | stateFermionPoleConjecture
  | stateBosonMassPoleConjecture
  | stateConditionalPromotion
  | stateCompositeExtension
  | assembleMechanismProspects

  | statePaperProspects
  | retainAlternativeResolutions
  | stateProspectsQualifications
deriving DecidableEq, Repr

inductive RouteId where
  | brokenVacuumSetup
  | perturbativeScalarProof
  | generalCurrentProof
  | chargeLorentzArgument
  | generalProofScope
  | compositeOrderParameterScope
  | qualifiedMechanismProspects
  | prospects
deriving DecidableEq, Repr

inductive RouteKind where
  | sharedPhysicalPremise
  | perturbativeEffectiveAction
  | currentSpectralDerivation
  | chargeContradiction
  | formalControlQualification
  | approximateCompositeExtension
  | conditionalMechanismProspects
  | interpretiveOutlook
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "J. Goldstone, A. Salam, and S. Weinberg, Broken Symmetries, Physical Review 127 (1962) 965-970"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ toString page ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .brokenSetup .selectedBrokenVacuumSetup .setupPremise
      [journalPage 966
        "continuous Lagrangian symmetry and a vacuum not invariant under it",
       journalPage 967
        "the selected vacuum data are determined only up to the symmetry transformation, so the transformed vacuum remains in the same vacuum family"
        .reconstructedStep],
    paperClaim .perturbativeLocalSetup .perturbativeScalarLocalSetup
      .setupPremise
      [journalPage 966
        "shifted scalar fields, zero one-point function, and omitted tadpoles"],
    paperClaim .perturbativeSetup .perturbativeScalarSetup .intermediate
      [journalPage 966
        "apply the shifted-scalar setup to the selected broken vacuum"
        .reconstructedStep],
    paperClaim .graphCalculation .perturbativeProperGraphCalculation
      .intermediate
      [journalPage 966
        "proper vacuum graphs with equations (16)-(19) retained at value level"
        .reconstructedStep],
    paperClaim .singularInverse .inversePropagatorSingularAtZero
      .intermediate
      [journalPage 966
        "equations (16)-(18), the nonzero broken direction is a zero-momentum inverse-propagator null vector",
       journalPage 967
        "equation (19), the selected Goldstone field has the broken-direction coefficients"],
    paperClaim .poleInterpretation .perturbativePoleInterpretation
      .intermediate
      [journalPage 967
        "authors expect the zero-momentum divergence only from zero-mass particles"],
    paperClaim .perturbativeConclusion .perturbativeMasslessParticle
      .mainConclusion
      [journalPage 967
        "broken scalar symmetry necessitates zero-mass bosons in perturbation theory"],

    paperClaim .currentAssumptions .generalCurrentAssumptions .setupPremise
      [journalPage 968
        "conserved current, charge commutator, noninvariant vacuum, and scalar field"],
    paperClaim .spectralCalculation .generalCurrentSpectralCalculation
      .intermediate
      [journalPage 968
        "Lehmann-Kallen representation, causal Green equation, momentum-state sum, and equations (40)-(46) retained at value level"
        .reconstructedStep],
    paperClaim .spectrumBridge .sharedSpectralBridge .intermediate
      [journalPage 968
        "equations (43)-(46), the nonzero equal-time-integral, charge-commutator, and broken-direction chain forces delta-supported spectral weight at zero mass"
        .reconstructedStep],
    paperClaim .generalConclusion .gaplessParticleInPhysicalSpectrum
      .mainConclusion
      [journalPage 968
        "the sum over physical states must include states of zero mass"],

    paperClaim .brokenChargeAssumptions
      .brokenVacuumChargeAssumptions .setupPremise
      [journalPage 968
        "equation (36) and the vacuum commutator input behind equation (39)"],
    paperClaim .brokenChargeCalculation
      .brokenVacuumChargeCalculation .intermediate
      [journalPage 968
        "use the broken vacuum and charge action to obtain a charge that does not annihilate the vacuum"
        .reconstructedStep],
    paperClaim .nonannihilatingCharge
      .nonannihilatingVacuumCharge .intermediate
      [journalPage 968
        "equation (39): the selected vacuum is not annihilated by the charge"
        .reconstructedStep],
    paperClaim .chargeAssumptions .chargeLorentzAssumptions .setupPremise
      [journalPage 968
        "conserved current charge and inhomogeneous Lorentz invariance"],
    paperClaim .chargeCalculation .chargeLorentzCalculation .intermediate
      [journalPage 968
        "if no massless particles exist, the charge is Lorentz invariant and annihilates the vacuum"
        .reconstructedStep],
    paperClaim .chargeConclusion .fullyMassiveSpectrumExcluded
      .mainConclusion
      [journalPage 969
        "a noninvariant vacuum is incompatible with a spectrum containing no massless particles"],
    paperClaim .vacuumRoleInterpretation
      .masslessVacuumRoleInterpretation .intermediate
      [journalPage 969
        "interpret low-momentum massless components as giving meaning to the family of degenerate vacua"],
    paperClaim .vacuumFamilyRole
      .masslessModesRepresentVacuumFamily .interpretation
      [journalPage 969
        "the apparent role of the massless particles is to give meaning to the possible vacua"],
    paperClaim .generalProofScope .generalProofControlAssessment
      .intermediate
      [journalPage 969
        "operator products in the current and convergence of the integrated charge are not controlled, making the general arguments essentially nonrigorous"],

    paperClaim .compositeAssessment .compositeNambuAssessment .setupPremise
      [journalPage 969
        "Nambu composite two-vector order parameter and chirality breaking"],
    paperClaim .approximatePole .approximateCompositePole .evidence
      [journalPage 969
        "Nambu found the predicted zero-mass bound-state pole approximately"],
    paperClaim .exactPoleScope .exactCompositePoleUnestablished
      .intermediate
      [journalPage 969
        "persistence under more complicated diagrams requires further understanding"],
    paperClaim .vacuumPoleConjecture
      .vacuumExpectationPoleConjecture .intermediate
      [journalPage 970
        "if symmetry loss comes from a two-vector vacuum expectation, expect a zero-mass pole perpendicular to it"],
    paperClaim .fermionPoleConjecture
      .fermionMassPoleConjecture .intermediate
      [journalPage 970
        "if symmetry loss comes from a nonzero fermion mass choice, expect a zero-mass pole in the composite propagator"],
    paperClaim .bosonMassPoleConjecture
      .noninvariantBosonMassPoleConjecture .intermediate
      [journalPage 970
        "if symmetry loss comes from a noninvariant boson mass, expect a two-boson zero-mass pole"],
    paperClaim .conditionalPromotion
      .sectionThreeConditionalPromotion .intermediate
      [journalPage 970
        "the three conjectures may be taken as proved only if section III is accepted"],
    paperClaim .compositeExtension
      .compositePerturbativeExtension .intermediate
      [journalPage 970
        "note added in proof extends the perturbative argument to scalar functions of elementary fields"],
    paperClaim .mechanismProspects
      .qualifiedMechanismProspects .mainConclusion
      [journalPage 969
        "retain the Nambu composite discussion separately from its unresolved all-diagram calculation",
       journalPage 970
        "assemble the three conditional mechanism conjectures, their section-III status, and the later composite-field extension"
        .reconstructedStep],

    paperClaim .prospects .paperProspects .setupPremise
      [journalPage 970
        "three possible roads for theories with nonsymmetric vacua"],
    paperClaim .alternatives .alternativeResolutionsRemain .intermediate
      [journalPage 970
        "revised particle interpretation, physical massless particles, or combined gauge-spacetime symmetry"],
    paperClaim .prospectsQualifications .paperProspectsQualifications
      .intermediate
      [journalPage 970
        "failed interpretation-revision attempts, the quantum-number loophole in the Eotvos objection, expected exotic decays, and the discrete-symmetry exception"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateBrokenSetup, premises := [], conclusion := .brokenSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .statePerturbativeLocalSetup, premises := [],
      conclusion := .perturbativeLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assemblePerturbativeSetup,
      premises := [.brokenSetup, .perturbativeLocalSetup],
      conclusion := .perturbativeSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .supplyGraphCalculation, premises := [],
      conclusion := .graphCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSingularInverse,
      premises := [.perturbativeSetup, .graphCalculation],
      conclusion := .singularInverse, inference := .computation,
      justification := .paperDerivation },
    { id := .statePoleInterpretation, premises := [],
      conclusion := .poleInterpretation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .inferPerturbativeMasslessParticle,
      premises := [.singularInverse, .poleInterpretation],
      conclusion := .perturbativeConclusion,
      inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateCurrentAssumptions, premises := [],
      conclusion := .currentAssumptions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpectralCalculation, premises := [],
      conclusion := .spectralCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizeSpectrumBridge,
      premises := [.currentAssumptions, .spectralCalculation],
      conclusion := .spectrumBridge, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveGeneralMasslessParticle,
      premises := [.brokenSetup, .spectrumBridge],
      conclusion := .generalConclusion,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBrokenChargeAssumptions, premises := [],
      conclusion := .brokenChargeAssumptions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBrokenChargeCalculation, premises := [],
      conclusion := .brokenChargeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNonannihilatingCharge,
      premises := [.brokenSetup, .brokenChargeAssumptions,
        .brokenChargeCalculation],
      conclusion := .nonannihilatingCharge,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateChargeAssumptions, premises := [],
      conclusion := .chargeAssumptions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyChargeCalculation, premises := [],
      conclusion := .chargeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .excludeFullyMassiveSpectrum,
      premises := [.nonannihilatingCharge, .chargeAssumptions,
        .chargeCalculation],
      conclusion := .chargeConclusion, inference := .obstruction,
      justification := .paperDerivation },
    { id := .stateVacuumRoleInterpretation, premises := [],
      conclusion := .vacuumRoleInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .inferVacuumFamilyRole,
      premises := [.chargeConclusion, .vacuumRoleInterpretation],
      conclusion := .vacuumFamilyRole,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateGeneralProofScope, premises := [],
      conclusion := .generalProofScope, inference := .introduce,
      justification := .openObligation },

    { id := .stateCompositeAssessment, premises := [],
      conclusion := .compositeAssessment, inference := .introduce,
      justification := .controlledApproximation },
    { id := .retainApproximatePole, premises := [.compositeAssessment],
      conclusion := .approximatePole, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .retainExactPoleScope, premises := [.compositeAssessment],
      conclusion := .exactPoleScope, inference := .obstruction,
      justification := .openObligation },
    { id := .stateVacuumPoleConjecture, premises := [],
      conclusion := .vacuumPoleConjecture, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateFermionPoleConjecture, premises := [],
      conclusion := .fermionPoleConjecture, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateBosonMassPoleConjecture, premises := [],
      conclusion := .bosonMassPoleConjecture, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateConditionalPromotion, premises := [],
      conclusion := .conditionalPromotion, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateCompositeExtension, premises := [],
      conclusion := .compositeExtension, inference := .introduce,
      justification := .paperDerivation },
    { id := .assembleMechanismProspects,
      premises := [.vacuumPoleConjecture, .fermionPoleConjecture,
        .bosonMassPoleConjecture, .conditionalPromotion,
        .compositeExtension],
      conclusion := .mechanismProspects,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .statePaperProspects, premises := [],
      conclusion := .prospects, inference := .introduce,
      justification := .interpretiveInference },
    { id := .retainAlternativeResolutions, premises := [.prospects],
      conclusion := .alternatives, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .stateProspectsQualifications, premises := [],
      conclusion := .prospectsQualifications, inference := .introduce,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .stateBrokenSetup =>
      [journalPage 966 "state the broken-vacuum premise",
       journalPage 967
        "retain both symmetry-related vacua in the selected vacuum family"
        .reconstructedStep]
  | .statePerturbativeLocalSetup =>
      [journalPage 966 "shift fields and impose tadpole condition"
        .reconstructedStep]
  | .assemblePerturbativeSetup =>
      [journalPage 966
        "combine the broken vacuum with the shifted scalar data"
        .reconstructedStep]
  | .supplyGraphCalculation =>
      [journalPage 966 "differentiate the proper vacuum functional"
        .reconstructedStep]
  | .deriveSingularInverse =>
      [journalPage 967 "derive equations (17)-(18)" .reconstructedStep]
  | .statePoleInterpretation =>
      [journalPage 967 "interpret the zero-momentum singularity"
        .reconstructedStep]
  | .inferPerturbativeMasslessParticle =>
      [journalPage 967 "infer the perturbative zero-mass boson"
        .reconstructedStep]
  | .stateCurrentAssumptions =>
      [journalPage 968 "state conserved-current assumptions"
        .reconstructedStep]
  | .supplySpectralCalculation =>
      [journalPage 968 "apply equations (40)-(46)" .reconstructedStep]
  | .realizeSpectrumBridge =>
      [journalPage 968 "turn zero-mass spectral weight into a scoped mode"
        .reconstructedStep]
  | .deriveGeneralMasslessParticle =>
      [journalPage 968 "conclude zero-mass physical states"
        .reconstructedStep]
  | .stateBrokenChargeAssumptions =>
      [journalPage 968 "retain equations (36) and (39)"
        .reconstructedStep]
  | .supplyBrokenChargeCalculation =>
      [journalPage 968
        "derive nonannihilation from the broken vacuum and charge action"
        .reconstructedStep]
  | .deriveNonannihilatingCharge =>
      [journalPage 968 "retain the nonannihilating charge conclusion"
        .reconstructedStep]
  | .stateChargeAssumptions =>
      [journalPage 968 "state charge and Lorentz assumptions"
        .reconstructedStep]
  | .supplyChargeCalculation =>
      [journalPage 968 "derive equations (47)-(49)" .reconstructedStep]
  | .excludeFullyMassiveSpectrum =>
      [journalPage 969 "use noninvariant vacuum to exclude the massive-only case"
        .reconstructedStep]
  | .stateVacuumRoleInterpretation =>
      [journalPage 969 "state the low-momentum vacuum-family interpretation"]
  | .inferVacuumFamilyRole =>
      [journalPage 969
        "apply the interpretation to the massless spectrum conclusion"
        .reconstructedStep]
  | .stateGeneralProofScope =>
      [journalPage 969
        "retain the uncontrolled operator products and charge-integral convergence as limitations"]
  | .stateCompositeAssessment =>
      [journalPage 969 "construct Nambu's composite order parameter"
        .reconstructedStep]
  | .retainApproximatePole =>
      [journalPage 969 "record the approximate bound-state pole"
        .reconstructedStep]
  | .retainExactPoleScope =>
      [journalPage 969 "retain the unresolved all-diagram extension"
        .reconstructedStep]
  | .stateVacuumPoleConjecture =>
      [journalPage 970
        "state the vacuum-expectation perpendicular-pole conjecture"]
  | .stateFermionPoleConjecture =>
      [journalPage 970 "state the fermion-mass composite-pole conjecture"]
  | .stateBosonMassPoleConjecture =>
      [journalPage 970 "state the noninvariant-boson-mass two-boson-pole conjecture"]
  | .stateConditionalPromotion =>
      [journalPage 970
        "retain section III acceptance as the condition for treating the conjectures as proved"]
  | .stateCompositeExtension =>
      [journalPage 970
        "retain the note-added composite-scalar perturbative extension"]
  | .assembleMechanismProspects =>
      [journalPage 969 "retain the approximate composite example",
       journalPage 970 "assemble the qualified mechanism prospects"
        .reconstructedStep]
  | .statePaperProspects =>
      [journalPage 970 "state the three proposed roads" .reconstructedStep]
  | .retainAlternativeResolutions =>
      [journalPage 970 "retain the alternatives without selecting one"
        .reconstructedStep]
  | .stateProspectsQualifications =>
      [journalPage 970
        "retain the failed attempts, phenomenological pressures, and discrete-symmetry exception"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def brokenVacuumSetupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .brokenVacuumSetup
    kind := .sharedPhysicalPremise
    dependsOn := []
    steps := [.stateBrokenSetup]
    outputs := [.brokenSetup] }

def perturbativeScalarRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeScalarProof
    kind := .perturbativeEffectiveAction
    dependsOn := [.brokenVacuumSetup]
    steps :=
      [.statePerturbativeLocalSetup, .assemblePerturbativeSetup,
        .supplyGraphCalculation,
        .deriveSingularInverse, .statePoleInterpretation,
        .inferPerturbativeMasslessParticle]
    outputs := [.singularInverse, .perturbativeConclusion] }

def generalCurrentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalCurrentProof
    kind := .currentSpectralDerivation
    dependsOn := [.brokenVacuumSetup]
    steps :=
      [.stateCurrentAssumptions, .supplySpectralCalculation,
        .realizeSpectrumBridge,
        .deriveGeneralMasslessParticle]
    outputs := [.spectrumBridge, .generalConclusion] }

def chargeLorentzRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chargeLorentzArgument
    kind := .chargeContradiction
    dependsOn := [.brokenVacuumSetup]
    steps :=
      [.stateBrokenChargeAssumptions, .supplyBrokenChargeCalculation,
        .deriveNonannihilatingCharge, .stateChargeAssumptions,
        .supplyChargeCalculation,
        .excludeFullyMassiveSpectrum, .stateVacuumRoleInterpretation,
        .inferVacuumFamilyRole]
    outputs :=
      [.nonannihilatingCharge, .chargeConclusion, .vacuumFamilyRole] }

def compositeScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .compositeOrderParameterScope
    kind := .approximateCompositeExtension
    dependsOn := []
    steps :=
      [.stateCompositeAssessment, .retainApproximatePole,
        .retainExactPoleScope]
    outputs := [.approximatePole, .exactPoleScope] }

def generalProofScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalProofScope
    kind := .formalControlQualification
    dependsOn := []
    steps := [.stateGeneralProofScope]
    outputs := [.generalProofScope] }

def mechanismProspectsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedMechanismProspects
    kind := .conditionalMechanismProspects
    dependsOn := []
    steps :=
      [.stateVacuumPoleConjecture, .stateFermionPoleConjecture,
        .stateBosonMassPoleConjecture, .stateConditionalPromotion,
        .stateCompositeExtension, .assembleMechanismProspects]
    outputs := [.mechanismProspects] }

def prospectsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .prospects
    kind := .interpretiveOutlook
    dependsOn := []
    steps :=
      [.statePaperProspects, .retainAlternativeResolutions,
        .stateProspectsQualifications]
    outputs := [.alternatives, .prospectsQualifications] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [brokenVacuumSetupRoute, perturbativeScalarRoute, generalCurrentRoute,
    chargeLorentzRoute, generalProofScopeRoute, compositeScopeRoute,
    mechanismProspectsRoute, prospectsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Goldstone, Salam, and Weinberg's 1962 broken-symmetry arguments"
    sources :=
      [originalPaper "complete original article, pp. 965-970"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .generalConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    brokenVacuumSetupRoute.dependsOn = [] ∧
      perturbativeScalarRoute.dependsOn = [.brokenVacuumSetup] ∧
      generalCurrentRoute.dependsOn = [.brokenVacuumSetup] ∧
      chargeLorentzRoute.dependsOn = [.brokenVacuumSetup] ∧
      generalProofScopeRoute.dependsOn = [] ∧
      compositeScopeRoute.dependsOn = [] ∧
      mechanismProspectsRoute.dependsOn = [] ∧
      prospectsRoute.dependsOn = [] := by
  decide

-- The implication-shaped calculations and interpretation are applied by
-- result steps. Their declarations are not consequences of their antecedents.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGraphCalculation =
        some ([], .graphCalculation) ∧
      argument.stepRule? .statePoleInterpretation =
        some ([], .poleInterpretation) ∧
      argument.stepRule? .supplySpectralCalculation =
        some ([], .spectralCalculation) ∧
      argument.stepRule? .supplyBrokenChargeCalculation =
        some ([], .brokenChargeCalculation) ∧
      argument.stepRule? .supplyChargeCalculation =
        some ([], .chargeCalculation) ∧
      argument.stepRule? .stateVacuumRoleInterpretation =
        some ([], .vacuumRoleInterpretation) ∧
      argument.stepRule? .stateVacuumPoleConjecture =
        some ([], .vacuumPoleConjecture) ∧
      argument.stepRule? .stateFermionPoleConjecture =
        some ([], .fermionPoleConjecture) ∧
      argument.stepRule? .stateBosonMassPoleConjecture =
        some ([], .bosonMassPoleConjecture) ∧
      argument.stepRule? .stateConditionalPromotion =
        some ([], .conditionalPromotion) := by
  decide

theorem root_and_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateBrokenSetup =
        some ([], .brokenSetup) ∧
      argument.stepRule? .statePerturbativeLocalSetup =
        some ([], .perturbativeLocalSetup) ∧
      argument.stepRule? .stateCurrentAssumptions =
        some ([], .currentAssumptions) ∧
      argument.stepRule? .stateBrokenChargeAssumptions =
        some ([], .brokenChargeAssumptions) ∧
      argument.stepRule? .stateChargeAssumptions =
        some ([], .chargeAssumptions) ∧
      argument.stepRule? .stateGeneralProofScope =
        some ([], .generalProofScope) ∧
      argument.stepRule? .stateCompositeAssessment =
        some ([], .compositeAssessment) ∧
      argument.stepRule? .stateCompositeExtension =
        some ([], .compositeExtension) ∧
      argument.stepRule? .statePaperProspects =
        some ([], .prospects) ∧
      argument.stepRule? .stateProspectsQualifications =
        some ([], .prospectsQualifications) := by
  decide

theorem perturbative_setup_assembly_names_selected_inputs :
    argument.stepRule? .assemblePerturbativeSetup =
      some ([.brokenSetup, .perturbativeLocalSetup],
        .perturbativeSetup) := by
  decide

theorem result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .deriveSingularInverse =
        some ([.perturbativeSetup, .graphCalculation], .singularInverse) ∧
      argument.stepRule? .inferPerturbativeMasslessParticle =
        some ([.singularInverse, .poleInterpretation],
          .perturbativeConclusion) ∧
      argument.stepRule? .realizeSpectrumBridge =
        some ([.currentAssumptions, .spectralCalculation],
          .spectrumBridge) ∧
      argument.stepRule? .deriveGeneralMasslessParticle =
        some ([.brokenSetup, .spectrumBridge], .generalConclusion) ∧
      argument.stepRule? .deriveNonannihilatingCharge =
        some ([.brokenSetup, .brokenChargeAssumptions,
          .brokenChargeCalculation], .nonannihilatingCharge) ∧
      argument.stepRule? .excludeFullyMassiveSpectrum =
        some ([.nonannihilatingCharge, .chargeAssumptions,
          .chargeCalculation], .chargeConclusion) ∧
      argument.stepRule? .inferVacuumFamilyRole =
        some ([.chargeConclusion, .vacuumRoleInterpretation],
          .vacuumFamilyRole) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .perturbativeSetup .stateBrokenSetup ∧
      argument.ClaimReliesOnStep
        .perturbativeConclusion .stateBrokenSetup ∧
      argument.ClaimReliesOnStep
        .generalConclusion .stateBrokenSetup ∧
      argument.ClaimReliesOnStep
        .nonannihilatingCharge .stateBrokenSetup ∧
      argument.ClaimReliesOnStep
        .chargeConclusion .stateBrokenSetup ∧
      argument.ClaimReliesOnStep
        .vacuumFamilyRole .stateBrokenSetup := by
  native_decide

theorem perturbative_conclusion_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .perturbativeConclusion .authorExpectation := by
  decide

theorem composite_exact_extension_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .exactPoleScope .openObligation := by
  decide

theorem general_proof_scope_retains_open_control_obligations :
    argument.ClaimReliesOnJustification
      .generalProofScope .openObligation := by
  decide

theorem vacuum_family_role_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .vacuumFamilyRole .interpretiveInference := by
  decide

theorem prospects_qualifications_retain_author_expectation :
    argument.ClaimReliesOnJustification
      .prospectsQualifications .authorExpectation := by
  decide

theorem qualified_mechanism_prospects_retain_conjectural_and_note_added_status :
    argument.ClaimReliesOnJustification
        .mechanismProspects .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .mechanismProspects .paperDerivation := by
  decide

end PhysicsLogic.Papers.GoldstoneSalamWeinberg1962
