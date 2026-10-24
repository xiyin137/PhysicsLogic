import PhysicsLogic.Logic.Route

/-!
# Kubo 1957 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for Kubo's original 1957 article. Physical semantics and checked deductions
remain in `PhysicsLogic.Papers.Kubo1957`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kubo1957

open PhysicsLogic.Logic

inductive Atom where
  | linearResponseSetup
  | densityResponseCalculation
  | firstOrderEnsembleResponse
  | linearResponseCalculation
  | afterEffectFormula
  | establishedLinearResponse
  | operationalAssessment
  | operationalScopeConclusion
  | relaxationSetup
  | relaxationCalculation
  | canonicalRelaxationConclusion
  | staticResponseCalculation
  | staticEqualityBridge
  | staticResponseConclusion
  | correlationSetup
  | correlationCalculation
  | classicalCorrelationLimitBridge
  | correlationResponseConclusion
  | applicationSetup
  | applicationCalculation
  | exactApplicationConclusion
  | reciprocitySetup
  | reciprocityCalculation
  | reciprocityConclusion
  | conductivityFDTSetup
  | conductivityFDTCalculation
  | conductivityFDTConclusion
  | sharedNoiseDissipation
  | sumRuleCalculation
  | sumRuleConclusion
  | einsteinSetup
  | einsteinCalculation
  | einsteinConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | responseSetup
  | densityResponseCalculation
  | firstOrderResponseResult
  | responseCalculation
  | afterEffectFormula
  | responseResult
  | operationalAssessment
  | operationalResult
  | relaxationSetup
  | relaxationCalculation
  | relaxationResult
  | staticCalculation
  | staticEqualityBridge
  | staticResult
  | correlationSetup
  | correlationCalculation
  | classicalLimitBridge
  | correlationResult
  | applicationSetup
  | applicationCalculation
  | applicationResult
  | reciprocitySetup
  | reciprocityCalculation
  | reciprocityResult
  | fdtSetup
  | fdtCalculation
  | fdtResult
  | sharedFDTResult
  | sumRuleCalculation
  | sumRuleResult
  | einsteinSetup
  | einsteinCalculation
  | einsteinResult
deriving DecidableEq, Repr

inductive StepId where
  | stateResponseSetup
  | supplyDensityResponseCalculation
  | deriveFirstOrderResponse
  | supplyResponseCalculation
  | retainAfterEffectFormula
  | deriveResponseResult
  | stateOperationalAssessment
  | deriveOperationalResult
  | stateRelaxationSetup
  | supplyRelaxationCalculation
  | deriveRelaxationResult
  | supplyStaticCalculation
  | supplyStaticEqualityBridge
  | deriveStaticResult
  | stateCorrelationSetup
  | supplyCorrelationCalculation
  | supplyClassicalLimitBridge
  | deriveCorrelationResult
  | stateApplicationSetup
  | supplyApplicationCalculation
  | deriveApplicationResult
  | stateReciprocitySetup
  | supplyReciprocityCalculation
  | deriveReciprocityResult
  | stateFDTSetup
  | supplyFDTCalculation
  | deriveFDTResult
  | realizeSharedFDT
  | supplySumRuleCalculation
  | deriveSumRuleResult
  | stateEinsteinSetup
  | supplyEinsteinCalculation
  | deriveEinsteinResult
deriving DecidableEq, Repr

inductive RouteId where
  | firstOrderTimeDomain
  | linearResponse
  | operationalScope
  | canonicalRelaxation
  | relaxationAndStaticLimits
  | correlationResponse
  | magneticAndConduction
  | fieldReversedReciprocity
  | fluctuationDissipation
  | sumRules
  | einsteinRelations
deriving DecidableEq, Repr

inductive RouteKind where
  | retardedDensityEvolution
  | weakHamiltonianPerturbation
  | ensembleOperationalQualification
  | canonicalRelaxationFunction
  | staticBathLimit
  | equilibriumCorrelationRepresentation
  | exactMagneticAndElectricalApplication
  | timeReversalAndFieldReversal
  | currentCorrelationFluctuationDissipation
  | fullFrequencyMomentRelations
  | diffusionConductivityRelations
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I, Journal of the Physical Society of Japan 12 (1957) 570-586"
    locator := "journal " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .responseSetup .linearResponseSetup .setupPremise
      [originalPaper "pp. 570-572, §§1-2"
        "an isolated equilibrium system is subjected adiabatically to a weak Hamiltonian perturbation coupling an external force to its conjugate observable"],
    paperClaim .densityResponseCalculation .densityResponseCalculation .intermediate
      [originalPaper "pp. 572-573, equations (2.5)-(2.6) and (2.11)-(2.12)"
        "the same Hamiltonian, stationary density, conjugate coupling, observable and real force have retarded first-order density solutions, with actual integral and trace domains; weak evolution uses separating probes admitted for both U C and H U C, separately from the density tests; this input does not supply a finished response formula or a finite periodic admittance"
        .reconstructedStep],
    paperClaim .firstOrderResponseResult .firstOrderEnsembleResponse .mainConclusion
      [originalPaper "pp. 572-573, equations (2.8)-(2.19), Theorem 1"
        "phase-volume conservation and admitted trace cyclicity derive the classical and quantum first-order ensemble response, including the remote-past boundary, finite integrals, real quantum mean and first-order normalization; this time-domain result needs no finite Abel gain or observed-trajectory identification"
        .normalizedStatement],
    paperClaim .responseCalculation .linearResponseCalculation .intermediate
      [originalPaper "pp. 572-573, equations (2.6), (2.12), and (2.20)-(2.23), Theorem 1"
        "the source density calculation is supplemented by an ensemble mean readout, a nonzero switched harmonic probe with a finite steady gain, and an actual nonzero response for the selected nonvacuous causal specialization"
        .reconstructedStep],
    paperClaim .afterEffectFormula .afterEffectFormula .intermediate
      [originalPaper "p. 572, equations (2.8)-(2.10)"
        "the classical response is the past-time integral of the phase-space Poisson-bracket integrand times the force, the after-effect function is the negative phase-space integral, and substitution gives the pulse-superposition convolution with t-t' as an explicit elapsed-time difference"],
    paperClaim .responseResult .establishedLinearResponse .mainConclusion
      [originalPaper "p. 573, Theorem 1, equations (2.20)-(2.23)"
        "the first-order response yields a witnessed past-supported kernel connection and the finite Abel admittance selected by the switched ensemble gain; no ordinary unregulated Fourier integral or finite-amplitude exactness is inferred"
        .normalizedStatement],

    paperClaim .operationalAssessment .operationalAssessment .intermediate
      [originalPaper "pp. 574-575, end of §2"
        "continuous observation of one particular macroscopic system is kept separate from ensemble sampling; identification of the quantum ensemble change with that observed variation is introduced without a general proof, optical readout needs a further relation, and higher orders are only formally available",
       originalPaper "p. 571, §1"
        "heat and mass flow driven by temperature or chemical-potential gradients are excluded and deferred to a continuation"],
    paperClaim .operationalResult .operationalScopeConclusion .interpretation
      [originalPaper "pp. 574-575"
        "the exact ensemble formula is retained separately from the unresolved operational bridge and the paper's explicit scope limitation"
        .normalizedStatement],

    paperClaim .relaxationSetup .relaxationSetup .setupPremise
      [originalPaper "pp. 575-576, §3"
        "a canonical system relaxes after the external perturbation is removed"],
    paperClaim .relaxationCalculation .relaxationCalculation .intermediate
      [originalPaper "pp. 575-576, equations (3.1)-(3.14), Theorem 2"
        "the relaxation function and admittance are calculated from the removed perturbation before the later static-limit discussion"
        .reconstructedStep],
    paperClaim .relaxationResult .canonicalRelaxationConclusion
      .mainConclusion
      [originalPaper "pp. 575-576, Theorem 2"
        "canonical relaxation supplies the relaxation function, its represented value, and the admittance relation used by the later correlation theorem"],
    paperClaim .staticCalculation .staticResponseCalculation .intermediate
      [originalPaper "pp. 576-578, equations (3.15)-(3.26)"
        "the two canonical static susceptibilities are calculated separately; invariant covariance controls their difference, while bath and Markov statements remain qualified"
        .reconstructedStep],
    paperClaim .staticEqualityBridge .staticEqualityBridge .intermediate
      [originalPaper "pp. 576-578, equations (3.17), (3.24)-(3.26)"
        "the separate ergodic-and-bath interpretation supplies exact invariant factorization; the large-bath discussion alone does not prove exact equality for a finite system"
        .reconstructedStep],
    paperClaim .staticResult .staticResponseConclusion .mainConclusion
      [originalPaper "pp. 576-578"
        "isolated static response can differ from isothermal response; ideal magnetic isolation illustrates the difference, while the Markov bath reduction is qualified and a combined-system treatment may be required"],

    paperClaim .correlationSetup .correlationSetup .setupPremise
      [originalPaper "pp. 578-579, §4"
        "centered observables, a Fourier frequency, and the canonical symmetrized equilibrium correlation are selected"],
    paperClaim .correlationCalculation .correlationCalculation .intermediate
      [originalPaper "pp. 575-579, equations (3.6)-(3.12), (4.1)-(4.16), Theorem 3"
        "one faithful ordinary energy representation identifies the actual selected Hamiltonian, canonical density, propagator and observable matrices; admitted trace-product double sums derive the same operator response, with full invariant energy blocks removed; Fourier analysis at the selected frequency then retains the quantum oscillator factor and the separately calculated hbar-to-zero limit"
        .reconstructedStep],
    paperClaim .classicalLimitBridge .classicalCorrelationLimitBridge
      .intermediate
      [originalPaper "p. 579, equation (4.16)"
        "use the limiting kernel Gamma(t) = beta delta(t) to recover the classical correlation relation"
        .reconstructedStep],
    paperClaim .correlationResult .correlationResponseConclusion
      .mainConclusion
      [originalPaper "p. 579, Theorem 3"
        "the correlation conclusion retains the derived response of the same operators; the canonical time derivative additionally needs its explicit derivative-integral interchange, and the equilibrium correlation represents stationary fluctuation only with the operational qualification already stated"
        .normalizedStatement],

    paperClaim .applicationSetup .applicationSetup .setupPremise
      [originalPaper "pp. 579-580, §5"
        "magnetic moment responds to magnetic field and electric current responds to the electric perturbation"],
    paperClaim .applicationCalculation .applicationCalculation .intermediate
      [originalPaper "pp. 579-580, equations (5.1)-(5.16)"
        "the general response-correlation formulas are specialized to exact magnetic susceptibility and electrical conductivity tensors"
        .reconstructedStep],
    paperClaim .applicationResult .exactApplicationConclusion .mainConclusion
      [originalPaper "p. 580"
        "the formulas are exact but abstract; Boltzmann-Bloch transport equations are approximations whose use can be unjustified, and the strong-field application is deferred"],

    paperClaim .reciprocitySetup .reciprocitySetup .setupPremise
      [originalPaper "pp. 580-581, §6"
        "time reversal, involutive frequency and external-field reversals, and epsilon_A, epsilon_B in {+1,-1} are admissible for the selected response components"],
    paperClaim .reciprocityCalculation .reciprocityCalculation .intermediate
      [originalPaper "pp. 580-581, equations (6.1)-(6.14), Theorem 4"
        "real admittance is even in frequency, imaginary admittance is odd, and field reversal swaps components with the epsilon_A epsilon_B factor"
        .reconstructedStep],
    paperClaim .reciprocityResult .reciprocityConclusion .mainConclusion
      [originalPaper "p. 581, Theorem 4"
        "the explicit reciprocity formulas imply field-even symmetric tensor parts and field-odd antisymmetric tensor parts for the selected conductivity components"],

    paperClaim .fdtSetup .conductivityFDTSetup .setupPremise
      [originalPaper "pp. 581-582, §7"
        "the exact conductivity formula is considered at positive inverse temperature and a selected frequency in the declared sector, in equilibrium together with spontaneous current fluctuations"],
    paperClaim .fdtCalculation .conductivityFDTCalculation .intermediate
      [originalPaper "pp. 581-583, equations (7.1)-(7.14), Theorem 5"
        "equation (7.6) defines the time-domain correlator as the ordered equilibrium trace Tr ρ {jν(0)jμ(t)}, its symmetric and antisymmetric cosine/sine transforms supply the spectra in equations (7.7a)-(7.7b), and the oscillator factor Eβ(ω)=(ℏω/2)coth(βℏω/2) multiplies the corresponding conductivity parts"
        .reconstructedStep],
    paperClaim .fdtResult .conductivityFDTConclusion .mainConclusion
      [originalPaper "pp. 582-583, Theorem 5"
        "electrical conductivity retains equation (7.6)'s ordered equilibrium trace, its cosine/sine spectral transform relations, and the explicit symmetric and antisymmetric Theorem 5 relations to spontaneous current fluctuation, with Nyquist's result as a specialization"],
    paperClaim .sharedFDTResult .sharedNoiseDissipation .mainConclusion
      [originalPaper "pp. 581-583"
        "represented dissipation and the represented symmetrized current-correlation spectrum obey a frequency-scoped quantitative equality"
        .normalizedStatement],

    paperClaim .sumRuleCalculation .sumRuleCalculation .intermediate
      [originalPaper "pp. 583-585, equations (8.1)-(8.20)"
        "full-frequency moments, band projection, antisymmetric response, magnetic absorption, and circular-polarization integrals are calculated"
        .reconstructedStep],
    paperClaim .sumRuleResult .sumRuleConclusion .mainConclusion
      [originalPaper "pp. 583-585"
        "the full sum rule is independent of interaction, temperature, statistics, and magnetic field, while a one-band projection requires modification and antisymmetric rules require field or rotation"],

    paperClaim .einsteinSetup .einsteinSetup .setupPremise
      [originalPaper "p. 585, §9"
        "the independent-particle classical limit and decaying velocity correlation are selected for the diffusion specialization"],
    paperClaim .einsteinCalculation .einsteinCalculation .intermediate
      [originalPaper "pp. 585-586, equations (9.1)-(9.12)"
        "velocity and density correlation formulas are converted into simple and interacting diffusion-conductivity relations"
        .reconstructedStep],
    paperClaim .einsteinResult .einsteinConclusion .mainConclusion
      [originalPaper "pp. 585-586"
        "the simple Einstein relation and its interacting density-fluctuation form follow; the degenerate-Fermi temperature factor cancels, while gas and condensed-phase applications are deferred"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateResponseSetup, premises := [],
      conclusion := .responseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDensityResponseCalculation, premises := [],
      conclusion := .densityResponseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFirstOrderResponse,
      premises := [.responseSetup, .densityResponseCalculation],
      conclusion := .firstOrderResponseResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyResponseCalculation, premises := [],
      conclusion := .responseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainAfterEffectFormula,
      premises := [.firstOrderResponseResult],
      conclusion := .afterEffectFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveResponseResult,
      premises := [.responseCalculation, .firstOrderResponseResult],
      conclusion := .responseResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOperationalAssessment, premises := [],
      conclusion := .operationalAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveOperationalResult,
      premises := [.responseResult, .operationalAssessment],
      conclusion := .operationalResult, inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateRelaxationSetup, premises := [],
      conclusion := .relaxationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRelaxationCalculation,
      premises := [],
      conclusion := .relaxationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRelaxationResult,
      premises := [.responseResult, .relaxationSetup, .relaxationCalculation],
      conclusion := .relaxationResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyStaticCalculation,
      premises := [],
      conclusion := .staticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyStaticEqualityBridge,
      premises := [],
      conclusion := .staticEqualityBridge, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStaticResult,
      premises := [.relaxationResult, .staticCalculation,
        .staticEqualityBridge],
      conclusion := .staticResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateCorrelationSetup, premises := [],
      conclusion := .correlationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCorrelationCalculation,
      premises := [],
      conclusion := .correlationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyClassicalLimitBridge,
      premises := [],
      conclusion := .classicalLimitBridge, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCorrelationResult,
      premises := [.relaxationResult, .correlationSetup,
        .correlationCalculation, .classicalLimitBridge],
      conclusion := .correlationResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateApplicationSetup, premises := [],
      conclusion := .applicationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyApplicationCalculation,
      premises := [],
      conclusion := .applicationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveApplicationResult,
      premises := [.correlationResult, .applicationSetup,
        .applicationCalculation],
      conclusion := .applicationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateReciprocitySetup, premises := [],
      conclusion := .reciprocitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyReciprocityCalculation,
      premises := [],
      conclusion := .reciprocityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveReciprocityResult,
      premises := [.applicationResult, .reciprocitySetup,
        .reciprocityCalculation],
      conclusion := .reciprocityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFDTSetup, premises := [],
      conclusion := .fdtSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFDTCalculation,
      premises := [],
      conclusion := .fdtCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFDTResult,
      premises := [.applicationResult, .fdtSetup, .fdtCalculation],
      conclusion := .fdtResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedFDT, premises := [.fdtResult],
      conclusion := .sharedFDTResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplySumRuleCalculation,
      premises := [],
      conclusion := .sumRuleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSumRuleResult,
      premises := [.applicationResult, .fdtResult, .sumRuleCalculation],
      conclusion := .sumRuleResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEinsteinSetup, premises := [],
      conclusion := .einsteinSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyEinsteinCalculation,
      premises := [],
      conclusion := .einsteinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEinsteinResult,
      premises := [.fdtResult, .einsteinSetup, .einsteinCalculation],
      conclusion := .einsteinResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateResponseSetup =>
      [originalPaper "pp. 570-572" "state the weak near-equilibrium perturbation setup" .reconstructedStep]
  | .supplyDensityResponseCalculation =>
      [originalPaper "pp. 572-573, equations (2.5)-(2.6) and (2.11)-(2.12)"
        "supply the retarded density solutions, actual integral domains and admitted trace operations, not the mean-response conclusion"
        .reconstructedStep]
  | .deriveFirstOrderResponse =>
      [originalPaper "pp. 572-573, equations (2.8)-(2.19)"
        "derive the first-order mean and after-effect kernel from conserved phase volume and admitted trace cyclicity, without a periodic convergence premise"
        .normalizedStatement]
  | .supplyResponseCalculation =>
      [originalPaper "pp. 572-573" "supply the density inputs, raw ensemble readout, nonzero switched-probe steady gain and selected response activity" .reconstructedStep]
  | .retainAfterEffectFormula =>
      [originalPaper "p. 572, equations (2.8)-(2.10)"
        "retain the actual phase-space and time-integral formulas from the derived first-order density response"]
  | .deriveResponseResult =>
      [originalPaper "p. 573, equations (2.20)-(2.23)" "extend the first-order result by deriving finite Abel gains and an actual past-support witness" .normalizedStatement]
  | .stateOperationalAssessment =>
      [originalPaper "pp. 571 and 574-575" "retain the operational and subject-matter limitations"]
  | .deriveOperationalResult =>
      [originalPaper "pp. 574-575" "separate ensemble derivation from observational interpretation" .reconstructedStep]
  | .stateRelaxationSetup =>
      [originalPaper "pp. 575-576, equations (3.3)-(3.6)"
        "identify the canonical density and a force that vanishes after the zero-time cutoff"]
  | .supplyRelaxationCalculation =>
      [originalPaper "pp. 575-576, equations (3.3)-(3.14)"
        "supply common operator coefficients, derivative and integral domains, isolated removed-force density preparation, and a nonzero density-limit readout" .reconstructedStep]
  | .deriveRelaxationResult =>
      [originalPaper "pp. 575-576, Theorem 2"
        "derive the actual Abel tail, full invariant subtraction, both regulated admittance identities, and the static origin without ordinary settling" .reconstructedStep]
  | .supplyStaticCalculation =>
      [originalPaper "pp. 576-578"
        "supply equations (3.15)-(3.26) and the bath qualifications"
        .reconstructedStep]
  | .supplyStaticEqualityBridge =>
      [originalPaper "pp. 576-578, equations (3.17), (3.24)-(3.26)"
        "supply invariant factorization under the separate ergodic-and-bath interpretation, then derive static equality from the canonical readouts"
        .reconstructedStep]
  | .deriveStaticResult =>
      [originalPaper "pp. 576-578" "retain the ergodic, bath, magnetic-isolation, and Markov qualifications"]
  | .stateCorrelationSetup =>
      [originalPaper "p. 578" "center the observables and define the canonical correlation"]
  | .supplyCorrelationCalculation =>
      [originalPaper "pp. 575-579, equations (3.6)-(3.12) and (4.1)-(4.16)"
        "supply the common operator energy representation, admitted trace-product double sums and spectral reconstruction, including the quantum factor and hbar-to-zero kernel limit"
        .reconstructedStep]
  | .supplyClassicalLimitBridge =>
      [originalPaper "p. 579, equation (4.16)"
        "derive the classical correlation relation from the limiting kernel"
        .reconstructedStep]
  | .deriveCorrelationResult =>
      [originalPaper "p. 579" "compose Theorem 3 with the stationary-fluctuation qualification"]
  | .stateApplicationSetup =>
      [originalPaper "pp. 579-580" "specialize forces and observables to magnetism and conduction"]
  | .supplyApplicationCalculation =>
      [originalPaper "pp. 579-580" "supply equations (5.1)-(5.16)" .reconstructedStep]
  | .deriveApplicationResult =>
      [originalPaper "p. 580" "separate exact abstract formulas from approximate transport equations"]
  | .stateReciprocitySetup =>
      [originalPaper "p. 580" "state time reversal and field reversal"]
  | .supplyReciprocityCalculation =>
      [originalPaper "pp. 580-581" "supply equations (6.1)-(6.14)" .reconstructedStep]
  | .deriveReciprocityResult =>
      [originalPaper "p. 581" "compose Theorem 4"]
  | .stateFDTSetup =>
      [originalPaper "p. 581"
        "select a frequency-sector member, equilibrium current fluctuation, and conductivity"]
  | .supplyFDTCalculation =>
      [originalPaper "pp. 581-583"
        "supply equations (7.1)-(7.14), including equation (7.6)'s ordered trace, its cosine/sine transforms, and the value-level Theorem 5 tensor relations"
        .reconstructedStep]
  | .deriveFDTResult =>
      [originalPaper "pp. 582-583"
        "compose Theorem 5, retain equation (7.6), its spectral transforms and symmetric and antisymmetric formulas, and append its qualifications"]
  | .realizeSharedFDT =>
      [originalPaper "pp. 581-583" "normalize Theorem 5 to represented dissipation and noise values" .normalizedStatement]
  | .supplySumRuleCalculation =>
      [originalPaper "pp. 583-585" "supply equations (8.1)-(8.20)" .reconstructedStep]
  | .deriveSumRuleResult =>
      [originalPaper "pp. 583-585" "retain the full-spectrum, band, antisymmetric, and magnetic scopes"]
  | .stateEinsteinSetup =>
      [originalPaper "p. 585" "state the independent-particle classical limit"]
  | .supplyEinsteinCalculation =>
      [originalPaper "pp. 585-586" "supply equations (9.1)-(9.12)" .reconstructedStep]
  | .deriveEinsteinResult =>
      [originalPaper "pp. 585-586" "compose the simple and interacting Einstein relations with deferred applications"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def firstOrderTimeDomainRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .firstOrderTimeDomain, kind := .retardedDensityEvolution,
    dependsOn := [],
    steps := [.stateResponseSetup, .supplyDensityResponseCalculation,
      .deriveFirstOrderResponse, .retainAfterEffectFormula],
    outputs := [.firstOrderResponseResult, .afterEffectFormula] }

def linearResponseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearResponse, kind := .weakHamiltonianPerturbation,
    dependsOn := [.firstOrderTimeDomain],
    steps := [.supplyResponseCalculation, .deriveResponseResult],
    outputs := [.responseResult] }

def operationalScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalScope, kind := .ensembleOperationalQualification,
    dependsOn := [.linearResponse],
    steps := [.stateOperationalAssessment, .deriveOperationalResult],
    outputs := [.operationalResult] }

def canonicalRelaxationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalRelaxation,
    kind := .canonicalRelaxationFunction,
    dependsOn := [.linearResponse],
    steps := [.stateRelaxationSetup, .supplyRelaxationCalculation,
      .deriveRelaxationResult],
    outputs := [.relaxationResult] }

def staticLimitsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relaxationAndStaticLimits,
    kind := .staticBathLimit,
    dependsOn := [.canonicalRelaxation],
    steps := [.supplyStaticCalculation, .supplyStaticEqualityBridge,
      .deriveStaticResult],
    outputs := [.staticResult] }

def correlationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationResponse,
    kind := .equilibriumCorrelationRepresentation,
    dependsOn := [.canonicalRelaxation],
    steps := [.stateCorrelationSetup, .supplyCorrelationCalculation,
      .supplyClassicalLimitBridge, .deriveCorrelationResult],
    outputs := [.correlationResult] }

def applicationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticAndConduction,
    kind := .exactMagneticAndElectricalApplication,
    dependsOn := [.correlationResponse],
    steps := [.stateApplicationSetup, .supplyApplicationCalculation,
      .deriveApplicationResult],
    outputs := [.applicationResult] }

def reciprocityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fieldReversedReciprocity,
    kind := .timeReversalAndFieldReversal,
    dependsOn := [.magneticAndConduction],
    steps := [.stateReciprocitySetup, .supplyReciprocityCalculation,
      .deriveReciprocityResult],
    outputs := [.reciprocityResult] }

def fdtRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fluctuationDissipation,
    kind := .currentCorrelationFluctuationDissipation,
    dependsOn := [.magneticAndConduction],
    steps := [.stateFDTSetup, .supplyFDTCalculation, .deriveFDTResult,
      .realizeSharedFDT],
    outputs := [.fdtResult, .sharedFDTResult] }

def sumRuleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sumRules, kind := .fullFrequencyMomentRelations,
    dependsOn := [.magneticAndConduction, .fluctuationDissipation],
    steps := [.supplySumRuleCalculation, .deriveSumRuleResult],
    outputs := [.sumRuleResult] }

def einsteinRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .einsteinRelations, kind := .diffusionConductivityRelations,
    dependsOn := [.fluctuationDissipation],
    steps := [.stateEinsteinSetup, .supplyEinsteinCalculation,
      .deriveEinsteinResult],
    outputs := [.einsteinResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [firstOrderTimeDomainRoute, linearResponseRoute, operationalScopeRoute, canonicalRelaxationRoute,
    staticLimitsRoute, correlationRoute, applicationRoute, reciprocityRoute,
    fdtRoute, sumRuleRoute, einsteinRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kubo linear response and fluctuation-dissipation (1957)"
    sources :=
      [originalPaper "pp. 570-586" "complete original journal article"]
    claims := claims
    steps := steps
    mainConclusion := .fdtResult }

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
    firstOrderTimeDomainRoute.dependsOn = [] ∧
      linearResponseRoute.dependsOn = [.firstOrderTimeDomain] ∧
      operationalScopeRoute.dependsOn = [.linearResponse] ∧
      canonicalRelaxationRoute.dependsOn = [.linearResponse] ∧
      staticLimitsRoute.dependsOn = [.canonicalRelaxation] ∧
      correlationRoute.dependsOn = [.canonicalRelaxation] ∧
      applicationRoute.dependsOn = [.correlationResponse] ∧
      reciprocityRoute.dependsOn = [.magneticAndConduction] ∧
      fdtRoute.dependsOn = [.magneticAndConduction] ∧
      sumRuleRoute.dependsOn =
        [.magneticAndConduction, .fluctuationDissipation] ∧
      einsteinRoute.dependsOn = [.fluctuationDissipation] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateResponseSetup =
        some ([], .responseSetup) ∧
      argument.stepRule? .stateOperationalAssessment =
        some ([], .operationalAssessment) ∧
      argument.stepRule? .stateRelaxationSetup =
        some ([], .relaxationSetup) ∧
      argument.stepRule? .stateCorrelationSetup =
        some ([], .correlationSetup) ∧
      argument.stepRule? .stateApplicationSetup =
        some ([], .applicationSetup) ∧
      argument.stepRule? .stateReciprocitySetup =
        some ([], .reciprocitySetup) ∧
      argument.stepRule? .stateFDTSetup =
        some ([], .fdtSetup) ∧
      argument.stepRule? .stateEinsteinSetup =
        some ([], .einsteinSetup) := by
  decide

-- Kubo's calculations and the classical-limit bridge are implication-shaped
-- paper contracts. Later result steps apply them to certified outputs.
theorem response_relaxation_and_correlation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyResponseCalculation =
        some ([], .responseCalculation) ∧
      argument.stepRule? .supplyRelaxationCalculation =
        some ([], .relaxationCalculation) ∧
      argument.stepRule? .supplyStaticCalculation =
        some ([], .staticCalculation) ∧
      argument.stepRule? .supplyStaticEqualityBridge =
        some ([], .staticEqualityBridge) ∧
      argument.stepRule? .supplyCorrelationCalculation =
        some ([], .correlationCalculation) ∧
      argument.stepRule? .supplyClassicalLimitBridge =
        some ([], .classicalLimitBridge) := by
  decide

/-- The printed equations (2.8)-(2.10) are a checked output of the response
setup and source calculation, not a free-standing after-effect label. -/
theorem after_effect_formula_claim_depends_on_source_calculation :
    argument.stepRule? .retainAfterEffectFormula =
        some ([.firstOrderResponseResult], .afterEffectFormula) ∧
      argument.ClaimReliesOnStep
        .afterEffectFormula .supplyDensityResponseCalculation := by
  decide

theorem the_time_domain_response_does_not_inherit_the_finite_periodic_calibration :
    ¬argument.ClaimReliesOnStep .firstOrderResponseResult .supplyResponseCalculation ∧
      ¬argument.ClaimReliesOnStep .afterEffectFormula .supplyResponseCalculation := by
  decide

theorem application_reciprocity_and_fdt_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyApplicationCalculation =
        some ([], .applicationCalculation) ∧
      argument.stepRule? .supplyReciprocityCalculation =
        some ([], .reciprocityCalculation) ∧
      argument.stepRule? .supplyFDTCalculation =
        some ([], .fdtCalculation) := by
  decide

theorem sum_rule_and_einstein_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySumRuleCalculation =
        some ([], .sumRuleCalculation) ∧
      argument.stepRule? .supplyEinsteinCalculation =
        some ([], .einsteinCalculation) := by
  decide

def response_to_correlation_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveOperationalResult =
      some ([.responseResult, .operationalAssessment],
        .operationalResult) ∧
    argument.stepRule? .deriveRelaxationResult =
      some ([.responseResult, .relaxationSetup, .relaxationCalculation],
        .relaxationResult) ∧
    argument.stepRule? .deriveStaticResult =
      some ([.relaxationResult, .staticCalculation, .staticEqualityBridge],
        .staticResult) ∧
    argument.stepRule? .deriveCorrelationResult =
      some ([.relaxationResult, .correlationSetup,
        .correlationCalculation, .classicalLimitBridge],
        .correlationResult)

def application_to_fdt_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveApplicationResult =
      some ([.correlationResult, .applicationSetup,
        .applicationCalculation], .applicationResult) ∧
    argument.stepRule? .deriveReciprocityResult =
      some ([.applicationResult, .reciprocitySetup,
        .reciprocityCalculation], .reciprocityResult) ∧
    argument.stepRule? .deriveFDTResult =
      some ([.applicationResult, .fdtSetup, .fdtCalculation],
        .fdtResult) ∧
    argument.stepRule? .realizeSharedFDT =
      some ([.fdtResult], .sharedFDTResult)

def sum_rule_and_einstein_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveSumRuleResult =
      some ([.applicationResult, .fdtResult, .sumRuleCalculation],
        .sumRuleResult) ∧
    argument.stepRule? .deriveEinsteinResult =
      some ([.fdtResult, .einsteinSetup, .einsteinCalculation],
        .einsteinResult)

private theorem response_to_correlation_steps_name_inherited_outputs_hold :
    response_to_correlation_steps_name_inherited_outputs := by
  unfold response_to_correlation_steps_name_inherited_outputs
  decide

private theorem application_to_fdt_steps_name_inherited_outputs_hold :
    application_to_fdt_steps_name_inherited_outputs := by
  unfold application_to_fdt_steps_name_inherited_outputs
  decide

private theorem sum_rule_and_einstein_steps_name_inherited_outputs_hold :
    sum_rule_and_einstein_steps_name_inherited_outputs := by
  unfold sum_rule_and_einstein_steps_name_inherited_outputs
  decide

theorem dependent_steps_name_inherited_outputs :
    response_to_correlation_steps_name_inherited_outputs ∧
      application_to_fdt_steps_name_inherited_outputs ∧
      sum_rule_and_einstein_steps_name_inherited_outputs := by
  exact
    ⟨response_to_correlation_steps_name_inherited_outputs_hold,
      application_to_fdt_steps_name_inherited_outputs_hold,
      sum_rule_and_einstein_steps_name_inherited_outputs_hold⟩

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveResponseResult =
        some ([.responseCalculation, .firstOrderResponseResult], .responseResult) ∧
      response_to_correlation_steps_name_inherited_outputs ∧
      application_to_fdt_steps_name_inherited_outputs ∧
      sum_rule_and_einstein_steps_name_inherited_outputs := by
  exact
    ⟨by decide,
      response_to_correlation_steps_name_inherited_outputs_hold,
      application_to_fdt_steps_name_inherited_outputs_hold,
      sum_rule_and_einstein_steps_name_inherited_outputs_hold⟩

def response_to_correlation_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .operationalResult .deriveResponseResult ∧
    argument.ClaimReliesOnStep
      .relaxationResult .deriveResponseResult ∧
    argument.ClaimReliesOnStep
      .staticResult .deriveRelaxationResult ∧
    argument.ClaimReliesOnStep
      .correlationResult .deriveRelaxationResult

def application_to_fdt_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .applicationResult .deriveCorrelationResult ∧
    argument.ClaimReliesOnStep
      .reciprocityResult .deriveApplicationResult ∧
    argument.ClaimReliesOnStep
      .fdtResult .deriveApplicationResult ∧
    argument.ClaimReliesOnStep
      .sharedFDTResult .deriveApplicationResult ∧
    argument.ClaimReliesOnStep
      .sharedFDTResult .deriveFDTResult

def sum_rule_and_einstein_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .sumRuleResult .deriveApplicationResult ∧
    argument.ClaimReliesOnStep
      .sumRuleResult .deriveFDTResult ∧
    argument.ClaimReliesOnStep
      .einsteinResult .deriveFDTResult

private theorem response_to_correlation_routes_consume_certified_outputs_hold :
    response_to_correlation_routes_consume_certified_outputs := by
  unfold response_to_correlation_routes_consume_certified_outputs
  decide

private theorem application_to_fdt_routes_consume_certified_outputs_hold :
    application_to_fdt_routes_consume_certified_outputs := by
  unfold application_to_fdt_routes_consume_certified_outputs
  decide

private theorem sum_rule_and_einstein_routes_consume_certified_outputs_hold :
    sum_rule_and_einstein_routes_consume_certified_outputs := by
  unfold sum_rule_and_einstein_routes_consume_certified_outputs
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    response_to_correlation_routes_consume_certified_outputs ∧
      application_to_fdt_routes_consume_certified_outputs ∧
      sum_rule_and_einstein_routes_consume_certified_outputs := by
  exact
    ⟨response_to_correlation_routes_consume_certified_outputs_hold,
      application_to_fdt_routes_consume_certified_outputs_hold,
      sum_rule_and_einstein_routes_consume_certified_outputs_hold⟩

theorem operational_result_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .operationalResult .openObligation := by
  decide

theorem static_result_retains_controlled_bath_qualification :
    argument.ClaimReliesOnJustification
      .staticResult .controlledApproximation := by
  decide

theorem correlation_route_uses_canonical_relaxation_without_static_limit_branch :
    correlationRoute.dependsOn = [.canonicalRelaxation] ∧
      .relaxationAndStaticLimits ∉ correlationRoute.dependsOn := by
  decide

theorem correlation_result_retains_operational_qualification :
    argument.ClaimReliesOnJustification
      .correlationResult .controlledApproximation := by
  decide

theorem correlation_result_retains_limit_calculation_and_bridge :
    argument.ClaimReliesOnJustification
        .correlationResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .correlationResult .controlledApproximation := by
  decide

theorem einstein_result_retains_classical_limit_scope :
    argument.ClaimReliesOnJustification
      .einsteinResult .controlledApproximation := by
  decide

end PhysicsLogic.Papers.Kubo1957
