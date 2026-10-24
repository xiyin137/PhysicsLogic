import PhysicsLogic.Logic.Route

/-!
# Mermin-Wagner 1966 Source Map

This module records the provenance and dependency order of the original
magnetic no-order proof. The Bogoliubov/operator step, finite mode estimate,
thermodynamic passage, infrared evaluation, and spontaneous-limit inference
are separate. The source's exchange, anisotropy, susceptibility, crystalline,
and classical-spin qualifications form an independent route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Logic

inductive Atom where
  | sourceScopeHolds
  | orderingChannelsAreSelected
  | operatorAveragesExist
  | bogoliubovCalculationHolds
  | bogoliubovInequalityHolds
  | finiteModeInputsHold
  | finiteEstimateCalculationHolds
  | finiteBogoliubovPackageHolds
  | thermodynamicTransferHolds
  | infiniteVolumeEquationHolds
  | infraredCalculationHolds
  | dimensionSpecificBoundsHold
  | magneticOrderExpectationIsSuppressed
  | spontaneousLimitHolds
  | ferromagneticOrderIsAbsent
  | antiferromagneticOrderIsAbsent
  | bothMagneticOrdersAreAbsent
  | secondMomentQualificationHolds
  | axialAnisotropicScopeHolds
  | axialAnisotropicCalculationHolds
  | axialMagneticOrderIsAbsent
  | otherOrderAndSusceptibilityRemainPossible
  | crystallineComparisonCalculationHolds
  | classicalSpinComparisonCalculationHolds
  | qualifiedScopeConclusionHolds
deriving DecidableEq, Repr

inductive ClaimId where
  | sourceScope
  | orderingChannels
  | operatorAverages
  | bogoliubovCalculation
  | bogoliubovInequality
  | finiteModeInputs
  | finiteEstimateCalculation
  | finiteBogoliubovPackage
  | thermodynamicTransfer
  | infiniteVolumeEquation
  | infraredCalculation
  | dimensionSpecificBounds
  | magneticOrderSuppression
  | spontaneousLimit
  | ferromagneticAbsence
  | antiferromagneticAbsence
  | bothMagneticOrdersAbsent
  | secondMomentQualification
  | axialAnisotropicScope
  | axialAnisotropicCalculation
  | axialMagneticOrderAbsent
  | otherOrderAndSusceptibilityCaveat
  | crystallineComparisonCalculation
  | classicalSpinComparisonCalculation
  | qualifiedScopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateSourceScope
  | selectOrderingChannels
  | stateOperatorAverages
  | supplyBogoliubovCalculation
  | deriveBogoliubovInequality
  | supplyFiniteModeInputs
  | supplyFiniteEstimateCalculation
  | deriveFiniteBogoliubovPackage
  | supplyThermodynamicTransfer
  | deriveInfiniteVolumeEquation
  | supplyInfraredCalculation
  | deriveDimensionSpecificBounds
  | deriveMagneticOrderSuppression
  | stateSpontaneousLimit
  | deriveFerromagneticAbsence
  | deriveAntiferromagneticAbsence
  | deriveBothMagneticOrdersAbsent
  | stateSecondMomentQualification
  | stateAxialAnisotropicScope
  | supplyAxialAnisotropicCalculation
  | deriveAxialMagneticOrderAbsence
  | stateOtherOrderAndSusceptibilityCaveat
  | supplyCrystallineComparisonCalculation
  | supplyClassicalSpinComparisonCalculation
  | retainQualifiedScopeConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | magneticNoOrder
  | scopeQualifications
deriving DecidableEq, Repr

inductive RouteKind where
  | bogoliubovInfraredSuppression
  | sourceScopeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "N. D. Mermin and H. Wagner, Absence of Ferromagnetism or Antiferromagnetism in One- or Two-Dimensional Isotropic Heisenberg Models, Physical Review Letters 17, 1133-1136 (1966)"
    locator := locator
    relation := relation }

def journalPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description) relation

def authorErratum (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work := "N. D. Mermin and H. Wagner, Erratum, Physical Review Letters 17, 1307 (1966), DOI 10.1103/PhysRevLett.17.1307"
    locator := "journal p. 1307: " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .sourceScope .sourceScopeHolds .setupPremise
      [journalPage 1133
        "select positive temperature, dimension one or two, isotropic spin-S exchange, and either actual vanishing of J(R) beyond the finite interaction radius or the convergent weighted lattice sum of R^2 |J(R)|; in both cases the reported moment denotes that actual sum"],
    paperClaim .orderingChannels .orderingChannelsAreSelected .setupPremise
      [journalPage 1134
        "select compatible even periodic Bravais spin boxes, the dimension-correct J(0) = 0, J(-R) = J(R), noncommuting spin-S matrices and Casimir, the complete exchange-plus-field Heisenberg Hamiltonian (7), both forward and inverse spin/exchange Fourier transforms, K = 0 for uniform magnetization, and the alternating two-sublattice phase for antiferromagnetism"],
    paperClaim .operatorAverages .operatorAveragesExist .setupPremise
      [journalPage 1134
        "construct beta = 1/(k_B T), the finite Gibbs partition function, Boltzmann eigenstate weights and thermal trace, the spectral inner product excluding equal-energy pairs, the identities (4)-(6), the selected C = S_+(k) and A = S_-(-k-K), and the actual scalar thermal operator readouts"],
    paperClaim .bogoliubovCalculation .bogoliubovCalculationHolds .intermediate
      [journalPage 1134
        "use the thermal inner product, its bound, Schwarz inequality, and B = [C dagger,H] to obtain equation (3), equations (4)-(6)"
        .reconstructedStep],
    paperClaim .bogoliubovInequality .bogoliubovInequalityHolds .intermediate
      [journalPage 1134
        "obtain one-half the anticommutator times the double commutator bounded below by k_B T times the squared commutator mean, equation (3)"],
    paperClaim .finiteModeInputs .finiteModeInputsHold .intermediate
      [journalPage 1135
        "retain the first-Brillouin-zone mode estimate, positive denominator, domain-inclusive nonstrict upper estimate including its zero-mode equality, and spin sum rule, equations (8)-(10)"
        .reconstructedStep,
       authorErratum "square s_z in (8), use J(k')-J(k'-k), pair Sz(-k') with Sz(k'), and correct the two signs in (9)"],
    paperClaim .finiteEstimateCalculation .finiteEstimateCalculationHolds
      .intermediate
      [journalPage 1135
        "replace the denominator by its upper bound and sum over the first Brillouin zone to obtain the uniform finite estimate, equation (11)"
        .reconstructedStep],
    paperClaim .finiteBogoliubovPackage .finiteBogoliubovPackageHolds
      .intermediate
      [journalPage 1135
        "establish equation (11) together with the finite-volume inputs needed for the thermodynamic passage"],
    paperClaim .thermodynamicTransfer .thermodynamicTransferHolds .intermediate
      [journalPage 1135
        "pass from the finite Brillouin-zone sum to the infinite-volume integral at fixed field"
        .reconstructedStep],
    paperClaim .infiniteVolumeEquation .infiniteVolumeEquationHolds
      .intermediate
      [journalPage 1135
        "obtain the infinite-volume infrared inequality with the spin-density factor, equation (12)"],
    paperClaim .infraredCalculation .infraredCalculationHolds .intermediate
      [journalPage 1135
        "restrict the integral to a sphere inside the first Brillouin zone and evaluate the d = 2 logarithm and d = 1 arctangent on their positive-omega, nonzero-field domain; extract small-field estimates with a common coefficient on a positive neighborhood, equations (13)-(14) and (1)-(2)"
        .reconstructedStep,
       authorErratum "remove the extra field factor from (2), sum omega over R, and use the positive one-half power in the arctangent of (14)"],
    paperClaim .dimensionSpecificBounds .dimensionSpecificBoundsHold
      .mainConclusion
      [journalPage 1135
        "retain the logarithmic two-dimensional and arctangent one-dimensional bounds and their distinct small-field scalings",
       authorErratum "use corrected (2) and (14), not the original typographical expressions"],
    paperClaim .magneticOrderSuppression
      .magneticOrderExpectationIsSuppressed .intermediate
      [journalPage 1134
        "derive the zero-field limit from the fixed-positive-temperature estimates (1)-(2)",
       authorErratum "the corrected (2) bounds magnetization itself without an extra field factor"],
    paperClaim .spontaneousLimit .spontaneousLimitHolds .setupPremise
      [journalPage 1134
        "identify spontaneous magnetization or sublattice magnetization with the small-field limit after the infinite-volume limit"],
    paperClaim .ferromagneticAbsence .ferromagneticOrderIsAbsent
      .mainConclusion
      [journalPage 1133
        "exclude spontaneous ferromagnetic order at nonzero temperature in one or two dimensions"],
    paperClaim .antiferromagneticAbsence .antiferromagneticOrderIsAbsent
      .mainConclusion
      [journalPage 1133
        "exclude spontaneous antiferromagnetic order at nonzero temperature in one or two dimensions"],
    paperClaim .bothMagneticOrdersAbsent .bothMagneticOrdersAreAbsent
      .mainConclusion
      [journalPage 1133
        "conclude that the selected isotropic Heisenberg model is neither ferromagnetic nor antiferromagnetic"],
    paperClaim .secondMomentQualification .secondMomentQualificationHolds
      .intermediate
      [journalPage 1136
        "weaken actual finite-range exchange support to convergence of the weighted lattice sum sum_R R^2 |J(R)| to its reported value, footnote 7"],
    paperClaim .axialAnisotropicScope .axialAnisotropicScopeHolds .setupPremise
      [journalPage 1135
        "separate the stated exception J_y = J_z not equal J_x with fields aligned in the z direction from generic anisotropy"],
    paperClaim .axialAnisotropicCalculation
      .axialAnisotropicCalculationHolds .intermediate
      [journalPage 1135
        "supply the separate aligning-field argument asserted for the axial anisotropic exception"
        .reconstructedStep],
    paperClaim .axialMagneticOrderAbsent .axialMagneticOrderIsAbsent
      .mainConclusion
      [journalPage 1135
        "retain the source's qualified no-magnetic-order conclusion for the axial exception"],
    paperClaim .otherOrderAndSusceptibilityCaveat
      .otherOrderAndSusceptibilityRemainPossible .intermediate
      [journalPage 1135
        "do not exclude other transitions or a state with zero magnetization and divergent zero-field susceptibility"],
    paperClaim .crystallineComparisonCalculation
      .crystallineComparisonCalculationHolds .intermediate
      [journalPage 1135
        "state the separate similar argument excluding long-range crystalline order without the harmonic approximation"],
    paperClaim .classicalSpinComparisonCalculation
      .classicalSpinComparisonCalculationHolds .intermediate
      [journalPage 1135
        "state the separate purely classical-spin argument rather than inferring it only from arbitrary S"],
    paperClaim .qualifiedScopeConclusion .qualifiedScopeConclusionHolds
      .mainConclusion
      [journalPage 1135
        "retain the exchange weakening, qualified anisotropic result, open nonmagnetic transitions and susceptibility, and distinct crystalline and classical comparisons"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSourceScope, premises := [], conclusion := .sourceScope,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .selectOrderingChannels, premises := [],
      conclusion := .orderingChannels, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateOperatorAverages, premises := [],
      conclusion := .operatorAverages, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBogoliubovCalculation, premises := [],
      conclusion := .bogoliubovCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveBogoliubovInequality,
      premises := [.operatorAverages, .bogoliubovCalculation],
      conclusion := .bogoliubovInequality, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyFiniteModeInputs, premises := [],
      conclusion := .finiteModeInputs, inference := .computation,
      justification := .deferredCalculation },
    { id := .supplyFiniteEstimateCalculation, premises := [],
      conclusion := .finiteEstimateCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFiniteBogoliubovPackage,
      premises := [.sourceScope, .orderingChannels, .bogoliubovInequality,
        .finiteModeInputs, .finiteEstimateCalculation],
      conclusion := .finiteBogoliubovPackage,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyThermodynamicTransfer, premises := [],
      conclusion := .thermodynamicTransfer, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveInfiniteVolumeEquation,
      premises := [.finiteBogoliubovPackage, .thermodynamicTransfer],
      conclusion := .infiniteVolumeEquation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyInfraredCalculation, premises := [],
      conclusion := .infraredCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveDimensionSpecificBounds,
      premises := [.sourceScope, .infiniteVolumeEquation,
        .infraredCalculation], conclusion := .dimensionSpecificBounds,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveMagneticOrderSuppression,
      premises := [.sourceScope, .dimensionSpecificBounds],
      conclusion := .magneticOrderSuppression,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateSpontaneousLimit, premises := [],
      conclusion := .spontaneousLimit, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveFerromagneticAbsence,
      premises := [.magneticOrderSuppression, .spontaneousLimit],
      conclusion := .ferromagneticAbsence, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveAntiferromagneticAbsence,
      premises := [.magneticOrderSuppression, .spontaneousLimit],
      conclusion := .antiferromagneticAbsence,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveBothMagneticOrdersAbsent,
      premises := [.ferromagneticAbsence, .antiferromagneticAbsence],
      conclusion := .bothMagneticOrdersAbsent,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateSecondMomentQualification, premises := [],
      conclusion := .secondMomentQualification, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateAxialAnisotropicScope, premises := [],
      conclusion := .axialAnisotropicScope, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAxialAnisotropicCalculation, premises := [],
      conclusion := .axialAnisotropicCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveAxialMagneticOrderAbsence,
      premises := [.axialAnisotropicScope, .axialAnisotropicCalculation],
      conclusion := .axialMagneticOrderAbsent,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateOtherOrderAndSusceptibilityCaveat, premises := [],
      conclusion := .otherOrderAndSusceptibilityCaveat,
      inference := .obstruction, justification := .openObligation },
    { id := .supplyCrystallineComparisonCalculation, premises := [],
      conclusion := .crystallineComparisonCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .supplyClassicalSpinComparisonCalculation, premises := [],
      conclusion := .classicalSpinComparisonCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .retainQualifiedScopeConclusion,
      premises := [.secondMomentQualification, .axialMagneticOrderAbsent,
        .otherOrderAndSusceptibilityCaveat,
        .crystallineComparisonCalculation,
        .classicalSpinComparisonCalculation],
      conclusion := .qualifiedScopeConclusion,
      inference := .logicalComposition, justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSourceScope =>
      [journalPage 1133 "state the positive-temperature isotropic low-dimensional scope with actual finite exchange support or a convergent weighted lattice sum"]
  | .selectOrderingChannels =>
      [journalPage 1134 "select compatible even periodic Bravais boxes, dimension-correct zero on-site exchange, the noncommuting spin-S algebra, complete exchange-plus-field Hamiltonian (7), forward/inverse spin and exchange Fourier transforms, and uniform versus two-sublattice ordering fields"]
  | .stateOperatorAverages =>
      [journalPage 1134 "supply the actual Gibbs partition function and normalized Boltzmann weights, omit degenerate pairs in the spectral inner product, retain identities (4)-(6), select C = S_+(k) and A = S_-(-k-K), and evaluate the thermal operator readouts"]
  | .supplyBogoliubovCalculation =>
      [journalPage 1134 "derive the Bogoliubov inequality from equations (4)-(6)"
        .reconstructedStep]
  | .deriveBogoliubovInequality =>
      [journalPage 1134 "obtain the operator inequality (3)"]
  | .supplyFiniteModeInputs =>
      [journalPage 1135 "supply the first-Brillouin-zone mode inequality, denominator bound, and spin sum rule, equations (8)-(10)"
        .reconstructedStep,
       authorErratum "corrected squared numerator, exchange Fourier argument, spin-pair arguments, and comparison signs"]
  | .supplyFiniteEstimateCalculation =>
      [journalPage 1135 "replace the denominator and sum over momenta to obtain equation (11)"
        .reconstructedStep]
  | .deriveFiniteBogoliubovPackage =>
      [journalPage 1135 "collect the uniform finite-volume estimate and its physical inputs"]
  | .supplyThermodynamicTransfer =>
      [journalPage 1135 "supply the finite-sum to infinite-integral passage"
        .reconstructedStep]
  | .deriveInfiniteVolumeEquation =>
      [journalPage 1135 "obtain equation (12) at fixed field"]
  | .supplyInfraredCalculation =>
      [journalPage 1135 "evaluate the restricted infrared integral in one and two dimensions, equations (13)-(14)"
        .reconstructedStep,
       authorErratum "real-space omega sum and positive square-root arctangent argument"]
  | .deriveDimensionSpecificBounds =>
      [journalPage 1135 "retain the distinct logarithmic and arctangent bounds and small-field scalings",
       authorErratum "corrected (2) and (14)"]
  | .deriveMagneticOrderSuppression =>
      [journalPage 1134 "derive the vanishing limit from the dimension-specific estimates at fixed positive temperature" .reconstructedStep,
       authorErratum "corrected magnetization bound (2)"]
  | .stateSpontaneousLimit =>
      [journalPage 1134 "state the post-thermodynamic definition of spontaneous magnetization"]
  | .deriveFerromagneticAbsence =>
      [journalPage 1133 "exclude spontaneous uniform magnetization"]
  | .deriveAntiferromagneticAbsence =>
      [journalPage 1133 "exclude spontaneous sublattice magnetization"]
  | .deriveBothMagneticOrdersAbsent =>
      [journalPage 1133 "conclude neither ferromagnetism nor antiferromagnetism"]
  | .stateSecondMomentQualification =>
      [journalPage 1136 "retain the actual convergent sum_R R^2 |J(R)| exchange-second-moment qualification, footnote 7"]
  | .stateAxialAnisotropicScope =>
      [journalPage 1135 "state the qualified J_y = J_z not equal J_x aligning-field scope"]
  | .supplyAxialAnisotropicCalculation =>
      [journalPage 1135 "supply the separate axial-exception argument"
        .reconstructedStep]
  | .deriveAxialMagneticOrderAbsence =>
      [journalPage 1135 "retain the qualified axial no-order result"]
  | .stateOtherOrderAndSusceptibilityCaveat =>
      [journalPage 1135 "keep other transitions and divergent susceptibility open"]
  | .supplyCrystallineComparisonCalculation =>
      [journalPage 1135 "state the separate crystalline no-order comparison"]
  | .supplyClassicalSpinComparisonCalculation =>
      [journalPage 1135 "state the separate purely classical-spin comparison"]
  | .retainQualifiedScopeConclusion =>
      [journalPage 1135 "collect the qualifications without extending the magnetic theorem beyond its scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def magneticNoOrderRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticNoOrder
    kind := .bogoliubovInfraredSuppression
    dependsOn := []
    steps := [.stateSourceScope, .selectOrderingChannels,
      .stateOperatorAverages, .supplyBogoliubovCalculation,
      .deriveBogoliubovInequality, .supplyFiniteModeInputs,
      .supplyFiniteEstimateCalculation, .deriveFiniteBogoliubovPackage,
      .supplyThermodynamicTransfer, .deriveInfiniteVolumeEquation,
      .supplyInfraredCalculation, .deriveDimensionSpecificBounds,
      .deriveMagneticOrderSuppression, .stateSpontaneousLimit,
      .deriveFerromagneticAbsence, .deriveAntiferromagneticAbsence,
      .deriveBothMagneticOrdersAbsent]
    outputs := [.dimensionSpecificBounds, .ferromagneticAbsence,
      .antiferromagneticAbsence, .bothMagneticOrdersAbsent] }

def scopeQualificationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeQualifications
    kind := .sourceScopeAssessment
    dependsOn := []
    steps := [.stateSecondMomentQualification, .stateAxialAnisotropicScope,
      .supplyAxialAnisotropicCalculation, .deriveAxialMagneticOrderAbsence,
      .stateOtherOrderAndSusceptibilityCaveat,
      .supplyCrystallineComparisonCalculation,
      .supplyClassicalSpinComparisonCalculation,
      .retainQualifiedScopeConclusion]
    outputs := [.secondMomentQualification, .axialMagneticOrderAbsent,
      .otherOrderAndSusceptibilityCaveat,
      .crystallineComparisonCalculation,
      .classicalSpinComparisonCalculation, .qualifiedScopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [magneticNoOrderRoute, scopeQualificationsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Mermin-Wagner magnetic no-order argument (1966)"
    sources :=
      [originalPaper "complete original article, journal pp. 1133-1136"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .bothMagneticOrdersAbsent }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    magneticNoOrderRoute.dependsOn = [] /\
      scopeQualificationsRoute.dependsOn = [] := by
  native_decide

theorem source_calculations_and_scope_inputs_are_premise_free :
    argument.stepRule? .stateSourceScope = some ([], .sourceScope) /\
      argument.stepRule? .selectOrderingChannels =
          some ([], .orderingChannels) /\
        argument.stepRule? .stateOperatorAverages =
            some ([], .operatorAverages) /\
          argument.stepRule? .supplyBogoliubovCalculation =
              some ([], .bogoliubovCalculation) /\
            argument.stepRule? .supplyFiniteModeInputs =
                some ([], .finiteModeInputs) /\
              argument.stepRule? .supplyFiniteEstimateCalculation =
                  some ([], .finiteEstimateCalculation) /\
                argument.stepRule? .supplyThermodynamicTransfer =
                    some ([], .thermodynamicTransfer) /\
                  argument.stepRule? .supplyInfraredCalculation =
                      some ([], .infraredCalculation) /\
                    argument.stepRule? .stateSpontaneousLimit =
                        some ([], .spontaneousLimit) := by
  native_decide

theorem source_qualification_inputs_are_premise_free :
    argument.stepRule? .stateSecondMomentQualification =
        some ([], .secondMomentQualification) /\
      argument.stepRule? .stateAxialAnisotropicScope =
          some ([], .axialAnisotropicScope) /\
        argument.stepRule? .supplyAxialAnisotropicCalculation =
            some ([], .axialAnisotropicCalculation) /\
          argument.stepRule? .stateOtherOrderAndSusceptibilityCaveat =
              some ([], .otherOrderAndSusceptibilityCaveat) /\
            argument.stepRule? .supplyCrystallineComparisonCalculation =
                some ([], .crystallineComparisonCalculation) /\
              argument.stepRule? .supplyClassicalSpinComparisonCalculation =
                  some ([], .classicalSpinComparisonCalculation) := by
  native_decide

theorem result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .deriveBogoliubovInequality =
        some ([.operatorAverages, .bogoliubovCalculation],
          .bogoliubovInequality) /\
      argument.stepRule? .deriveFiniteBogoliubovPackage =
          some ([.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation],
              .finiteBogoliubovPackage) /\
        argument.stepRule? .deriveInfiniteVolumeEquation =
            some ([.finiteBogoliubovPackage, .thermodynamicTransfer],
              .infiniteVolumeEquation) /\
          argument.stepRule? .deriveDimensionSpecificBounds =
              some ([.sourceScope, .infiniteVolumeEquation,
                .infraredCalculation], .dimensionSpecificBounds) /\
            argument.stepRule? .deriveMagneticOrderSuppression =
                some ([.sourceScope, .dimensionSpecificBounds],
                  .magneticOrderSuppression) /\
              argument.stepRule? .deriveFerromagneticAbsence =
                  some ([.magneticOrderSuppression, .spontaneousLimit],
                    .ferromagneticAbsence) /\
                argument.stepRule? .deriveAntiferromagneticAbsence =
                    some ([.magneticOrderSuppression, .spontaneousLimit],
                      .antiferromagneticAbsence) /\
                  argument.stepRule? .deriveBothMagneticOrdersAbsent =
                      some ([.ferromagneticAbsence,
                        .antiferromagneticAbsence],
                          .bothMagneticOrdersAbsent) /\
                    argument.stepRule? .deriveAxialMagneticOrderAbsence =
                        some ([.axialAnisotropicScope,
                          .axialAnisotropicCalculation],
                            .axialMagneticOrderAbsent) /\
                      argument.stepRule?
                          .retainQualifiedScopeConclusion =
                            some ([.secondMomentQualification,
                              .axialMagneticOrderAbsent,
                              .otherOrderAndSusceptibilityCaveat,
                              .crystallineComparisonCalculation,
                              .classicalSpinComparisonCalculation],
                                .qualifiedScopeConclusion) := by
  native_decide

theorem scope_qualifications_form_an_independent_route :
    scopeQualificationsRoute.dependsOn = [] := by
  rfl

end PhysicsLogic.Papers.MerminWagner1966
