import PhysicsLogic.Logic.Route

/-!
# Hawking 1975 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local semantics in `PhysicsLogic.Papers.Hawking1975`. This graph records
no physical premise by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hawking1975

open PhysicsLogic.Logic

inductive Atom where
  | semiclassicalSetup
  | semiclassicalCalculation
  | semiclassicalResult
  | collapseSetup
  | bogoliubovCalculation
  | particleInterpretation
  | particleCreationResult
  | particleContentInterpretation
  | particleContentRelativity
  | thermalSetup
  | thermalCalculation
  | thermalFormula
  | thermalResult
  | speciesSetup
  | speciesCalculation
  | speciesResult
  | rotationChargeSetup
  | rotationChargeCalculation
  | rotationChargeResult
  | heuristicPictureSetup
  | heuristicQualification
  | heuristicPictureResult
  | backreactionSetup
  | backreactionCalculation
  | backreactionResult
  | evaporationSetup
  | evaporationCalculation
  | evaporationResult
  | thermodynamicSetup
  | thermodynamicInterpretation
  | thermalEntropyCompensationBridge
  | sharedGeneralizedEntropyConclusionBridge
  | thermodynamicResult
  | endpointSetup
  | endpointExpectation
  | endpointAssessment
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | semiclassicalSetup
  | semiclassicalCalculation
  | semiclassicalResult
  | collapseSetup
  | bogoliubovCalculation
  | particleInterpretation
  | creationResult
  | particleContentInterpretation
  | particleContentRelativity
  | thermalSetup
  | thermalCalculation
  | thermalFormula
  | thermalResult
  | speciesSetup
  | speciesCalculation
  | speciesResult
  | rotationSetup
  | rotationCalculation
  | rotationResult
  | heuristicSetup
  | heuristicQualification
  | heuristicResult
  | backreactionSetup
  | backreactionCalculation
  | backreactionResult
  | evaporationSetup
  | evaporationCalculation
  | evaporationResult
  | thermodynamicSetup
  | thermodynamicInterpretation
  | thermodynamicCompensationBridge
  | thermodynamicConclusionBridge
  | thermodynamicResult
  | endpointSetup
  | endpointExpectation
  | endpointAssessment
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSemiclassicalSetup
  | supplySemiclassicalCalculation
  | deriveSemiclassicalResult
  | stateCollapseSetup
  | supplyBogoliubovCalculation
  | stateParticleInterpretation
  | interpretParticleCreation
  | stateParticleContentInterpretation
  | deriveParticleContentRelativity
  | stateThermalSetup
  | supplyThermalCalculation
  | deriveThermalFormula
  | deriveThermalResult
  | stateSpeciesSetup
  | supplySpeciesCalculation
  | deriveSpeciesResult
  | stateRotationSetup
  | supplyRotationCalculation
  | deriveRotationResult
  | stateHeuristicPicture
  | stateHeuristicQualification
  | qualifyHeuristicPicture
  | stateBackreactionSetup
  | supplyBackreactionCalculation
  | deriveBackreactionResult
  | stateEvaporationSetup
  | supplyEvaporationCalculation
  | deriveEvaporationResult
  | stateThermodynamicSetup
  | interpretThermodynamics
  | supplyThermodynamicCompensationBridge
  | supplyThermodynamicConclusionBridge
  | deriveThermodynamicResult
  | stateEndpointSetup
  | stateEndpointExpectation
  | deriveEndpointAssessment
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | semiclassicalValidity
  | collapseBogoliubovCreation
  | lateTimeThermality
  | spinMassExtensions
  | angularMomentumAndCharge
  | heuristicPairPicture
  | renormalizedBackreaction
  | quasiStationaryEvaporation
  | blackHoleThermodynamics
  | qualifiedEndpoint
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | curvatureScaleSemiclassicalControl
  | collapseInOutModeMixing
  | horizonRayTracingAndWavePackets
  | statisticsAndMassExtension
  | kerrNewmanFrequencyShift
  | explicitlyHeuristicMechanism
  | conservedIntegratedFlux
  | quasiStationaryMassLoss
  | thermodynamicInterpretation
  | planckScaleOpenEndpoint
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. W. Hawking, Particle Creation by Black Holes, Communications in Mathematical Physics 43, 199-220 (1975)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def equation
    (label page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("equation " ++ label ++ ", journal page " ++ page) description relation

def sectionRef
    (sectionName pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("section " ++ sectionName ++ ", journal pages " ++ pages)
      description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .semiclassicalSetup .semiclassicalSetup .setupPremise
      [sectionRef "1" "199-201"
        "treat the metric classically, matter quantum mechanically, and restrict reliability by the local curvature scale"],
    paperClaim .semiclassicalCalculation .semiclassicalCalculation .intermediate
      [journalPage "201"
        "estimate frequency-splitting and local energy-density ambiguities relative to curvature"
        .reconstructedStep],
    paperClaim .semiclassicalResult .semiclassicalResult .mainConclusion
      [journalPage "201"
        "the classical-geometry quantum-matter approximation is good outside Planck-curvature regions"],

    paperClaim .collapseSetup .collapseSetup .setupPremise
      [sectionRef "2" "204-207"
        "retain the formation phase, define positive-frequency incoming and outgoing modes, and choose the incoming vacuum"],
    paperClaim .bogoliubovCalculation .bogoliubovCalculation .intermediate
      [equation "(2.3)-(2.10)" "206-207"
        "expand the selected outgoing mode in the incoming basis, retain its negative-frequency beta row, and represent the outgoing occupation by the equation (2.10) sum of squared beta coefficients"
        .reconstructedStep],
    paperClaim .particleInterpretation .particleInterpretation .intermediate
      [equation "(2.10)" "207"
        "interpret positive represented outgoing occupation as particles emitted to future null infinity"
        .reconstructedStep],
    paperClaim .creationResult .particleCreationResult .mainConclusion
      [equation "(2.10)" "207"
        "a nonzero beta row makes the represented outgoing occupation positive, which is interpreted as particles emitted to future null infinity"],

    paperClaim .particleContentInterpretation .particleContentInterpretation
      .intermediate
      [journalPage "207"
        "the incoming vacuum is not a vacuum relative to the outgoing particle description when the outgoing beta coefficients give emitted quanta"],
    paperClaim .particleContentRelativity .particleContentRelativity
      .mainConclusion
      [journalPage "200, 206-207"
        "the same quantum-field state is an incoming vacuum but has positive nonvacuum content in the asymptotic outgoing description; the positive-frequency split is not unique in curved spacetime"
        .reconstructedStep],

    paperClaim .thermalSetup .thermalSetup .setupPremise
      [sectionRef "2" "207-210"
        "select one backward ray trace with last escaping advanced time and logarithmic near-horizon phase from the exponential affine-retarded relation, then build a late-time wave packet dominated by high incoming frequencies"],
    paperClaim .thermalCalculation .thermalCalculation .intermediate
      [equation "(2.16)-(2.28)" "208-210"
        "Fourier-continue the same selected ray trace, relate its positive and negative parts, and combine the selected late packet with greybody absorption"
        .reconstructedStep],
    paperClaim .thermalFormula .thermalFormula .intermediate
      [equation "(2.16)-(2.29)" "208-211"
        "retain the exponential affine-retarded relation, logarithmic pre-escape phase, support cutoff, coefficient-norm ratio, greybody-weighted Bose occupation, and temperature kappa over two pi"],
    paperClaim .thermalResult .thermalResult .mainConclusion
      [equation "(2.29)" "211-213"
        "late-time emission has the thermal factor at surface gravity over two pi, multiplied by the absorption fraction, and is collapse-detail independent"],

    paperClaim .speciesSetup .speciesSetup .setupPremise
      [sectionRef "2" "211-212"
        "consider electromagnetic, gravitational, massless fermion, and massive fields"],
    paperClaim .speciesCalculation .speciesCalculation .intermediate
      [sectionRef "2" "211-212"
        "repeat the asymptotic coefficient and flux calculations with statistics and mass changes"
        .reconstructedStep],
    paperClaim .speciesResult .speciesResult .mainConclusion
      [journalPage "211"
        "photons and gravitons have Bose thermal emission, neutrinos Fermi thermal emission, and massive emission is suppressed below rest mass"],

    paperClaim .rotationSetup .rotationChargeSetup .setupPremise
      [sectionRef "3" "213-215"
        "replace the final Schwarzschild state by a charged Kerr state and use the classical first law"],
    paperClaim .rotationCalculation .rotationChargeCalculation .intermediate
      [equation "(3.1)-(3.8)" "213-215"
        "derive superradiance and replace frequency by the angular-velocity and electrostatic-potential shifted horizon frequency"
        .reconstructedStep],
    paperClaim .rotationResult .rotationChargeResult .mainConclusion
      [equation "(3.4), (3.8)" "214-215"
        "the shifted spectrum carries away angular momentum or charge; bosons superradiate while fermions do not"],

    paperClaim .heuristicSetup .heuristicPictureSetup .setupPremise
      [journalPage "202"
        "offer a virtual positive-negative energy pair and tunnelling picture"],
    paperClaim .heuristicQualification .heuristicQualification .intermediate
      [journalPage "202"
        "explicitly distinguish the virtual-pair picture from the Section 2 derivation"
        .reconstructedStep],
    paperClaim .heuristicResult .heuristicPictureResult .mainConclusion
      [journalPage "202"
        "explicitly warn that the pictures are heuristic and that Section 2 supplies the real justification"],

    paperClaim .backreactionSetup .backreactionSetup .setupPremise
      [sectionRef "4" "215-217"
        "use a freely falling local frame and admissible conserved, stationary renormalizations agreeing near future infinity"],
    paperClaim .backreactionCalculation .backreactionCalculation .intermediate
      [equation "(4.1)-(4.10)" "216-218"
        "compare wave-packet fluxes and transport the integrated flux by stress-energy conservation"
        .reconstructedStep],
    paperClaim .backreactionResult .backreactionResult .mainConclusion
      [journalPage "219"
        "particle creation is global; positive outward thermal flux is balanced by negative inward horizon flux and decreasing area"],

    paperClaim .evaporationSetup .evaporationSetup .setupPremise
      [journalPage "219"
        "restrict to mass large compared with Planck mass so that evolution is slow"],
    paperClaim .evaporationCalculation .evaporationCalculation .intermediate
      [journalPage "201-203, 219"
        "combine mass loss, inverse mass temperature, emission-rate feedback, lifetime estimate, and Planck breakdown"
        .reconstructedStep],
    paperClaim .evaporationResult .evaporationResult .mainConclusion
      [journalPage "219"
        "a large hole is approximated by a sequence of stationary states while it evaporates, until the classical metric description fails near Planck mass"],

    paperClaim .thermodynamicSetup .thermodynamicSetup .setupPremise
      [journalPage "203"
        "compare black-hole mechanics and area increase with the thermodynamic laws"],
    paperClaim .thermodynamicInterpretation .thermodynamicInterpretation .intermediate
      [journalPage "203"
        "interpret steady emission as fixing temperature and one-quarter area entropy and calculate the compensating entropy balance"
        .reconstructedStep],
    paperClaim .thermodynamicCompensationBridge
      .thermalEntropyCompensationBridge .intermediate
      [journalPage "203"
        "retain the entropy-compensation bridge from steady thermal emission to the generalized balance"
        .reconstructedStep],
    paperClaim .thermodynamicConclusionBridge
      .sharedGeneralizedEntropyConclusionBridge .intermediate
      [journalPage "203"
        "retain the bridge from the established balance to generalized entropy nondecrease"
        .reconstructedStep],
    paperClaim .thermodynamicResult .thermodynamicResult .mainConclusion
      [journalPage "203"
        "thermal emission supplies the compensation route from which generalized entropy nondecrease is derived"],

    paperClaim .endpointSetup .endpointSetup .setupPremise
      [journalPage "219"
        "enter the Planck regime and condition on avoiding a negative-mass naked singularity"],
    paperClaim .endpointExpectation .endpointExpectation .intermediate
      [journalPage "219"
        "expect disappearance and speculate about conversion of primordial baryon rest energy into radiation"],
    paperClaim .endpointAssessment .endpointAssessment .mainConclusion
      [journalPage "219"
        "retain disappearance and baryon-to-photon claims only as qualified endpoint assessments"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete journal article"
        "assemble the semiclassical, collapse, thermality, species, Kerr-Newman, heuristic, back-reaction, evaporation, thermodynamic, and endpoint routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSemiclassicalSetup, premises := [],
      conclusion := .semiclassicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySemiclassicalCalculation,
      premises := [],
      conclusion := .semiclassicalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSemiclassicalResult,
      premises := [.semiclassicalSetup, .semiclassicalCalculation],
      conclusion := .semiclassicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCollapseSetup, premises := [],
      conclusion := .collapseSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyBogoliubovCalculation,
      premises := [],
      conclusion := .bogoliubovCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateParticleInterpretation, premises := [],
      conclusion := .particleInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .interpretParticleCreation,
      premises :=
        [.semiclassicalResult, .collapseSetup, .bogoliubovCalculation,
          .particleInterpretation],
      conclusion := .creationResult, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateParticleContentInterpretation,
      premises := [],
      conclusion := .particleContentInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveParticleContentRelativity,
      premises := [.collapseSetup, .creationResult,
        .particleContentInterpretation],
      conclusion := .particleContentRelativity,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateThermalSetup, premises := [],
      conclusion := .thermalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyThermalCalculation,
      premises := [],
      conclusion := .thermalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveThermalFormula,
      premises := [.creationResult, .thermalSetup, .thermalCalculation],
      conclusion := .thermalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveThermalResult,
      premises := [.creationResult, .thermalSetup, .thermalCalculation,
        .thermalFormula],
      conclusion := .thermalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSpeciesSetup, premises := [],
      conclusion := .speciesSetup, inference := .introduce,
      justification := .definition },
    { id := .supplySpeciesCalculation,
      premises := [],
      conclusion := .speciesCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSpeciesResult,
      premises := [.thermalResult, .speciesSetup, .speciesCalculation],
      conclusion := .speciesResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRotationSetup, premises := [],
      conclusion := .rotationSetup, inference := .transport,
      justification := .importedResult },
    { id := .supplyRotationCalculation,
      premises := [],
      conclusion := .rotationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRotationResult,
      premises := [.thermalResult, .rotationSetup, .rotationCalculation],
      conclusion := .rotationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHeuristicPicture, premises := [],
      conclusion := .heuristicSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateHeuristicQualification, premises := [],
      conclusion := .heuristicQualification, inference := .introduce,
      justification := .interpretiveInference },
    { id := .qualifyHeuristicPicture,
      premises := [.heuristicSetup, .heuristicQualification],
      conclusion := .heuristicResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateBackreactionSetup, premises := [],
      conclusion := .backreactionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBackreactionCalculation,
      premises := [],
      conclusion := .backreactionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveBackreactionResult,
      premises :=
        [.thermalResult, .backreactionSetup, .backreactionCalculation],
      conclusion := .backreactionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEvaporationSetup, premises := [],
      conclusion := .evaporationSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyEvaporationCalculation,
      premises := [],
      conclusion := .evaporationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEvaporationResult,
      premises :=
        [.backreactionResult, .evaporationSetup, .evaporationCalculation],
      conclusion := .evaporationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateThermodynamicSetup,
      premises := [],
      conclusion := .thermodynamicSetup, inference := .transport,
      justification := .importedResult },
    { id := .interpretThermodynamics,
      premises := [],
      conclusion := .thermodynamicInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyThermodynamicCompensationBridge, premises := [],
      conclusion := .thermodynamicCompensationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyThermodynamicConclusionBridge, premises := [],
      conclusion := .thermodynamicConclusionBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveThermodynamicResult,
      premises :=
        [.thermalResult, .thermodynamicSetup, .thermodynamicInterpretation,
          .thermodynamicCompensationBridge,
          .thermodynamicConclusionBridge],
      conclusion := .thermodynamicResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEndpointSetup, premises := [],
      conclusion := .endpointSetup, inference := .introduce,
      justification := .openObligation },
    { id := .stateEndpointExpectation,
      premises := [],
      conclusion := .endpointExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveEndpointAssessment,
      premises :=
        [.evaporationResult, .endpointSetup, .endpointExpectation],
      conclusion := .endpointAssessment, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .assembleCompleteResult,
      premises := [.semiclassicalResult, .creationResult,
        .particleContentRelativity, .thermalResult,
        .speciesResult, .rotationResult, .heuristicResult,
        .backreactionResult, .evaporationResult, .thermodynamicResult,
        .endpointAssessment],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateSemiclassicalSetup =>
      [sectionRef "1" "199-201" "state the semiclassical approximation"]
  | .supplySemiclassicalCalculation =>
      [journalPage "201" "estimate local ambiguities" .reconstructedStep]
  | .deriveSemiclassicalResult =>
      [journalPage "201" "retain curvature-scale validity"]
  | .stateCollapseSetup =>
      [sectionRef "2" "204-207" "define collapse in/out data"]
  | .supplyBogoliubovCalculation =>
      [equation "(2.3)-(2.10)" "206-207"
        "calculate the beta row, outgoing occupation representation, norm-squared sum, and positivity"
        .reconstructedStep]
  | .stateParticleInterpretation =>
      [equation "(2.10)" "207"
        "interpret positive represented occupation as outgoing particles"
        .reconstructedStep]
  | .interpretParticleCreation =>
      [equation "(2.10)" "207"
        "interpret positive represented outgoing occupation as emitted particles"]
  | .stateParticleContentInterpretation =>
      [journalPage "207"
        "identify the incoming vacuum as nonvacuum for the future-outgoing particle description"]
  | .deriveParticleContentRelativity =>
      [journalPage "200, 206-207"
        "derive different vacuum status for the same field state under the asymptotic incoming and outgoing descriptions"
        .reconstructedStep]
  | .stateThermalSetup =>
      [sectionRef "2" "207-210"
        "state the selected last-escaping ray trace, logarithmic phase, and late high-frequency wave-packet setup"]
  | .supplyThermalCalculation =>
      [equation "(2.16)-(2.28)" "208-210"
        "Fourier-continue the selected logarithmic ray trace and calculate asymptotic coefficients"
        .reconstructedStep]
  | .deriveThermalFormula =>
      [equation "(2.16)-(2.29)" "208-211"
        "retain the exponential ray trace, logarithmic phase, coefficient ratio, Bose factor, and Hawking temperature"
        .reconstructedStep]
  | .deriveThermalResult =>
      [equation "(2.29)" "211-213" "retain thermal greybody emission"]
  | .stateSpeciesSetup =>
      [sectionRef "2" "211-212" "state field-species extensions"]
  | .supplySpeciesCalculation =>
      [sectionRef "2" "211-212" "calculate statistics and mass changes"
        .reconstructedStep]
  | .deriveSpeciesResult =>
      [journalPage "211" "retain Bose, Fermi, and massive-field results"]
  | .stateRotationSetup =>
      [sectionRef "3" "213-215" "state charged Kerr and first-law setup"]
  | .supplyRotationCalculation =>
      [equation "(3.1)-(3.8)" "213-215" "calculate shifted frequencies"
        .reconstructedStep]
  | .deriveRotationResult =>
      [journalPage "214-215" "retain superradiance and charge or spin loss"]
  | .stateHeuristicPicture =>
      [journalPage "202" "offer the virtual-pair tunnelling picture"]
  | .stateHeuristicQualification =>
      [journalPage "202"
        "distinguish the heuristic picture from the Section 2 derivation"
        .reconstructedStep]
  | .qualifyHeuristicPicture =>
      [journalPage "202" "state that the picture is heuristic only"]
  | .stateBackreactionSetup =>
      [sectionRef "4" "215-217" "state local-observer and renormalization setup"]
  | .supplyBackreactionCalculation =>
      [equation "(4.1)-(4.10)" "216-218" "calculate integrated flux"
        .reconstructedStep]
  | .deriveBackreactionResult =>
      [journalPage "219" "retain negative horizon energy and area decrease"]
  | .stateEvaporationSetup =>
      [journalPage "219" "state the large-mass quasi-stationary regime"]
  | .supplyEvaporationCalculation =>
      [journalPage "201-203, 219" "calculate mass-loss consequences"
        .reconstructedStep]
  | .deriveEvaporationResult =>
      [journalPage "219" "retain evaporation through Planck breakdown"]
  | .stateThermodynamicSetup =>
      [journalPage "203" "state black-hole mechanics analogies"]
  | .interpretThermodynamics =>
      [journalPage "203" "identify temperature and entropy"
        .reconstructedStep]
  | .supplyThermodynamicCompensationBridge =>
      [journalPage "203"
        "retain the thermal entropy-compensation bridge"
        .reconstructedStep]
  | .supplyThermodynamicConclusionBridge =>
      [journalPage "203"
        "retain the generalized entropy conclusion bridge"
        .reconstructedStep]
  | .deriveThermodynamicResult =>
      [journalPage "203" "retain the generalized second-law interpretation"]
  | .stateEndpointSetup =>
      [journalPage "219" "state the unresolved Planck endpoint condition"]
  | .stateEndpointExpectation =>
      [journalPage "219" "state disappearance and baryon speculation"]
  | .deriveEndpointAssessment =>
      [journalPage "219" "retain endpoint claims as qualified assessments"]
  | .assembleCompleteResult =>
      [originalPaper "complete journal article"
        "assemble all ten scoped physical routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def semiclassicalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .semiclassicalValidity,
    kind := .curvatureScaleSemiclassicalControl,
    dependsOn := [],
    steps := [.stateSemiclassicalSetup, .supplySemiclassicalCalculation,
      .deriveSemiclassicalResult],
    outputs := [.semiclassicalResult] }

def collapseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .collapseBogoliubovCreation, kind := .collapseInOutModeMixing,
    dependsOn := [.semiclassicalValidity],
    steps := [.stateCollapseSetup, .supplyBogoliubovCalculation,
      .stateParticleInterpretation, .interpretParticleCreation,
      .stateParticleContentInterpretation, .deriveParticleContentRelativity],
    outputs := [.creationResult, .particleContentInterpretation,
      .particleContentRelativity] }

def thermalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lateTimeThermality, kind := .horizonRayTracingAndWavePackets,
    dependsOn := [.collapseBogoliubovCreation],
    steps := [.stateThermalSetup, .supplyThermalCalculation,
      .deriveThermalFormula, .deriveThermalResult],
    outputs := [.thermalResult, .thermalFormula] }

def speciesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinMassExtensions, kind := .statisticsAndMassExtension,
    dependsOn := [.lateTimeThermality],
    steps := [.stateSpeciesSetup, .supplySpeciesCalculation,
      .deriveSpeciesResult],
    outputs := [.speciesResult] }

def rotationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angularMomentumAndCharge, kind := .kerrNewmanFrequencyShift,
    dependsOn := [.lateTimeThermality],
    steps := [.stateRotationSetup, .supplyRotationCalculation,
      .deriveRotationResult],
    outputs := [.rotationResult] }

def heuristicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .heuristicPairPicture, kind := .explicitlyHeuristicMechanism,
    dependsOn := [],
    steps := [.stateHeuristicPicture, .stateHeuristicQualification,
      .qualifyHeuristicPicture],
    outputs := [.heuristicResult] }

def backreactionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .renormalizedBackreaction, kind := .conservedIntegratedFlux,
    dependsOn := [.lateTimeThermality],
    steps := [.stateBackreactionSetup, .supplyBackreactionCalculation,
      .deriveBackreactionResult],
    outputs := [.backreactionResult] }

def evaporationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiStationaryEvaporation, kind := .quasiStationaryMassLoss,
    dependsOn := [.renormalizedBackreaction],
    steps := [.stateEvaporationSetup, .supplyEvaporationCalculation,
      .deriveEvaporationResult],
    outputs := [.evaporationResult] }

def thermodynamicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .blackHoleThermodynamics, kind := .thermodynamicInterpretation,
    dependsOn := [.lateTimeThermality],
    steps := [.stateThermodynamicSetup, .interpretThermodynamics,
      .supplyThermodynamicCompensationBridge,
      .supplyThermodynamicConclusionBridge, .deriveThermodynamicResult],
    outputs := [.thermodynamicResult] }

def endpointRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedEndpoint, kind := .planckScaleOpenEndpoint,
    dependsOn := [.quasiStationaryEvaporation],
    steps := [.stateEndpointSetup, .stateEndpointExpectation,
      .deriveEndpointAssessment],
    outputs := [.endpointAssessment] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.semiclassicalValidity, .collapseBogoliubovCreation,
      .lateTimeThermality, .spinMassExtensions,
      .angularMomentumAndCharge, .heuristicPairPicture,
      .renormalizedBackreaction, .quasiStationaryEvaporation,
      .blackHoleThermodynamics, .qualifiedEndpoint],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [semiclassicalRoute, collapseRoute, thermalRoute, speciesRoute,
    rotationRoute, heuristicRoute, backreactionRoute, evaporationRoute,
    thermodynamicRoute, endpointRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hawking particle creation by black holes"
    sources :=
      [originalPaper "complete journal PDF"
        "original 22-page article archived with stable journal pagination"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    semiclassicalRoute.dependsOn = [] ∧
      collapseRoute.dependsOn = [.semiclassicalValidity] ∧
      thermalRoute.dependsOn = [.collapseBogoliubovCreation] ∧
      speciesRoute.dependsOn = [.lateTimeThermality] ∧
      rotationRoute.dependsOn = [.lateTimeThermality] ∧
      heuristicRoute.dependsOn = [] ∧
      backreactionRoute.dependsOn = [.lateTimeThermality] ∧
      evaporationRoute.dependsOn = [.renormalizedBackreaction] ∧
      thermodynamicRoute.dependsOn = [.lateTimeThermality] ∧
      endpointRoute.dependsOn = [.quasiStationaryEvaporation] ∧
      completeRoute.dependsOn =
        [.semiclassicalValidity, .collapseBogoliubovCreation,
          .lateTimeThermality, .spinMassExtensions,
          .angularMomentumAndCharge, .heuristicPairPicture,
          .renormalizedBackreaction, .quasiStationaryEvaporation,
          .blackHoleThermodynamics, .qualifiedEndpoint] := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateSemiclassicalSetup =
        some ([], .semiclassicalSetup) ∧
      argument.stepRule? .stateCollapseSetup =
        some ([], .collapseSetup) ∧
      argument.stepRule? .stateParticleContentInterpretation =
        some ([], .particleContentInterpretation) ∧
      argument.stepRule? .stateThermalSetup =
        some ([], .thermalSetup) ∧
      argument.stepRule? .stateSpeciesSetup =
        some ([], .speciesSetup) ∧
      argument.stepRule? .stateRotationSetup =
        some ([], .rotationSetup) ∧
      argument.stepRule? .stateHeuristicPicture =
        some ([], .heuristicSetup) ∧
      argument.stepRule? .stateBackreactionSetup =
        some ([], .backreactionSetup) ∧
      argument.stepRule? .stateEvaporationSetup =
        some ([], .evaporationSetup) ∧
      argument.stepRule? .stateThermodynamicSetup =
        some ([], .thermodynamicSetup) ∧
      argument.stepRule? .stateEndpointSetup =
        some ([], .endpointSetup) := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySemiclassicalCalculation =
        some ([], .semiclassicalCalculation) ∧
      argument.stepRule? .supplyBogoliubovCalculation =
        some ([], .bogoliubovCalculation) ∧
      argument.stepRule? .stateParticleInterpretation =
        some ([], .particleInterpretation) ∧
      argument.stepRule? .stateParticleContentInterpretation =
        some ([], .particleContentInterpretation) ∧
      argument.stepRule? .supplyThermalCalculation =
        some ([], .thermalCalculation) ∧
      argument.stepRule? .supplySpeciesCalculation =
        some ([], .speciesCalculation) ∧
      argument.stepRule? .supplyRotationCalculation =
        some ([], .rotationCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateHeuristicQualification =
        some ([], .heuristicQualification) ∧
      argument.stepRule? .supplyBackreactionCalculation =
        some ([], .backreactionCalculation) ∧
      argument.stepRule? .supplyEvaporationCalculation =
        some ([], .evaporationCalculation) ∧
      argument.stepRule? .interpretThermodynamics =
        some ([], .thermodynamicInterpretation) ∧
      argument.stepRule? .supplyThermodynamicCompensationBridge =
        some ([], .thermodynamicCompensationBridge) ∧
      argument.stepRule? .supplyThermodynamicConclusionBridge =
        some ([], .thermodynamicConclusionBridge) ∧
      argument.stepRule? .stateEndpointExpectation =
        some ([], .endpointExpectation) := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    (argument.stepRule? .supplySemiclassicalCalculation =
        some ([], .semiclassicalCalculation) ∧
      argument.stepRule? .supplyBogoliubovCalculation =
        some ([], .bogoliubovCalculation) ∧
      argument.stepRule? .stateParticleInterpretation =
        some ([], .particleInterpretation) ∧
      argument.stepRule? .stateParticleContentInterpretation =
        some ([], .particleContentInterpretation) ∧
      argument.stepRule? .supplyThermalCalculation =
        some ([], .thermalCalculation) ∧
      argument.stepRule? .supplySpeciesCalculation =
        some ([], .speciesCalculation) ∧
      argument.stepRule? .supplyRotationCalculation =
        some ([], .rotationCalculation)) ∧
      (argument.stepRule? .stateHeuristicQualification =
          some ([], .heuristicQualification) ∧
        argument.stepRule? .supplyBackreactionCalculation =
          some ([], .backreactionCalculation) ∧
        argument.stepRule? .supplyEvaporationCalculation =
          some ([], .evaporationCalculation) ∧
        argument.stepRule? .interpretThermodynamics =
          some ([], .thermodynamicInterpretation) ∧
        argument.stepRule? .supplyThermodynamicCompensationBridge =
          some ([], .thermodynamicCompensationBridge) ∧
        argument.stepRule? .supplyThermodynamicConclusionBridge =
          some ([], .thermodynamicConclusionBridge) ∧
        argument.stepRule? .stateEndpointExpectation =
          some ([], .endpointExpectation)) := by
  exact
    ⟨early_source_contracts_are_independent_hypotheses,
      late_source_contracts_are_independent_hypotheses⟩

def collapse_and_thermal_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .interpretParticleCreation =
        some ([.semiclassicalResult, .collapseSetup,
          .bogoliubovCalculation, .particleInterpretation],
          .creationResult) ∧
    argument.stepRule? .deriveParticleContentRelativity =
        some ([.collapseSetup, .creationResult,
          .particleContentInterpretation],
          .particleContentRelativity) ∧
    argument.stepRule? .deriveThermalFormula =
        some ([.creationResult, .thermalSetup, .thermalCalculation],
          .thermalFormula) ∧
    argument.stepRule? .deriveThermalResult =
        some ([.creationResult, .thermalSetup, .thermalCalculation,
          .thermalFormula],
          .thermalResult)

def thermal_descendant_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveSpeciesResult =
        some ([.thermalResult, .speciesSetup, .speciesCalculation],
          .speciesResult) ∧
    argument.stepRule? .deriveRotationResult =
        some ([.thermalResult, .rotationSetup, .rotationCalculation],
          .rotationResult) ∧
    argument.stepRule? .deriveBackreactionResult =
        some ([.thermalResult, .backreactionSetup,
          .backreactionCalculation], .backreactionResult) ∧
    argument.stepRule? .deriveThermodynamicResult =
        some ([.thermalResult, .thermodynamicSetup,
          .thermodynamicInterpretation, .thermodynamicCompensationBridge,
          .thermodynamicConclusionBridge], .thermodynamicResult)

def evaporation_and_endpoint_steps_name_inherited_outputs : Prop :=
  argument.stepRule? .deriveEvaporationResult =
        some ([.backreactionResult, .evaporationSetup,
          .evaporationCalculation], .evaporationResult) ∧
    argument.stepRule? .deriveEndpointAssessment =
        some ([.evaporationResult, .endpointSetup,
          .endpointExpectation], .endpointAssessment)

private theorem collapse_and_thermal_steps_name_inherited_outputs_hold :
    collapse_and_thermal_steps_name_inherited_outputs := by
  unfold collapse_and_thermal_steps_name_inherited_outputs
  native_decide

private theorem thermal_descendant_steps_name_inherited_outputs_hold :
    thermal_descendant_steps_name_inherited_outputs := by
  unfold thermal_descendant_steps_name_inherited_outputs
  native_decide

private theorem
    evaporation_and_endpoint_steps_name_inherited_outputs_hold :
    evaporation_and_endpoint_steps_name_inherited_outputs := by
  unfold evaporation_and_endpoint_steps_name_inherited_outputs
  native_decide

theorem dependent_steps_name_inherited_outputs :
    collapse_and_thermal_steps_name_inherited_outputs ∧
      thermal_descendant_steps_name_inherited_outputs ∧
      evaporation_and_endpoint_steps_name_inherited_outputs := by
  exact
    ⟨collapse_and_thermal_steps_name_inherited_outputs_hold,
      thermal_descendant_steps_name_inherited_outputs_hold,
      evaporation_and_endpoint_steps_name_inherited_outputs_hold⟩

def collapse_and_thermal_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .creationResult .deriveSemiclassicalResult ∧
    argument.ClaimReliesOnStep
        .particleContentRelativity .deriveSemiclassicalResult ∧
    argument.ClaimReliesOnStep
        .thermalResult .interpretParticleCreation

def thermal_descendant_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .speciesResult .deriveThermalResult ∧
    argument.ClaimReliesOnStep
        .rotationResult .deriveThermalResult ∧
    argument.ClaimReliesOnStep
        .backreactionResult .deriveThermalResult ∧
    argument.ClaimReliesOnStep
        .thermodynamicResult .deriveThermalResult

def evaporation_and_endpoint_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
        .evaporationResult .deriveBackreactionResult ∧
    argument.ClaimReliesOnStep
        .endpointAssessment .deriveEvaporationResult

private theorem collapse_and_thermal_routes_consume_certified_outputs_hold :
    collapse_and_thermal_routes_consume_certified_outputs := by
  unfold collapse_and_thermal_routes_consume_certified_outputs
  native_decide

private theorem thermal_descendant_routes_consume_certified_outputs_hold :
    thermal_descendant_routes_consume_certified_outputs := by
  unfold thermal_descendant_routes_consume_certified_outputs
  native_decide

private theorem
    evaporation_and_endpoint_routes_consume_certified_outputs_hold :
    evaporation_and_endpoint_routes_consume_certified_outputs := by
  unfold evaporation_and_endpoint_routes_consume_certified_outputs
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    collapse_and_thermal_routes_consume_certified_outputs ∧
      thermal_descendant_routes_consume_certified_outputs ∧
      evaporation_and_endpoint_routes_consume_certified_outputs := by
  exact
    ⟨collapse_and_thermal_routes_consume_certified_outputs_hold,
      thermal_descendant_routes_consume_certified_outputs_hold,
      evaporation_and_endpoint_routes_consume_certified_outputs_hold⟩

theorem creation_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .creationResult .interpretiveInference := by
  native_decide

theorem thermal_route_exposes_equations_two_twenty_eight_and_twenty_nine :
    argument.stepRule? .deriveThermalFormula =
        some ([.creationResult, .thermalSetup, .thermalCalculation],
          .thermalFormula) ∧
      thermalRoute.outputs.contains .thermalFormula = true := by
  native_decide

theorem thermal_route_exposes_complete_ray_trace_and_thermal_formula :
    argument.stepRule? .deriveThermalFormula =
        some ([.creationResult, .thermalSetup, .thermalCalculation],
          .thermalFormula) ∧
      thermalRoute.outputs.contains .thermalFormula = true := by
  native_decide

theorem particle_content_relativity_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .particleContentRelativity .interpretiveInference := by
  native_decide

theorem heuristic_result_retains_expected_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .heuristicResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .heuristicResult .interpretiveInference := by
  native_decide

theorem evaporation_result_retains_approximate_and_deferred_status :
    argument.ClaimReliesOnJustification
        .evaporationResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .evaporationResult .deferredCalculation := by
  native_decide

theorem thermodynamic_result_retains_imported_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .thermodynamicResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .thermodynamicResult .interpretiveInference := by
  native_decide

theorem thermodynamic_route_keeps_later_backreaction_separate :
    argument.stepRule? .interpretThermodynamics =
        some ([], .thermodynamicInterpretation) ∧
      argument.stepRule? .deriveThermodynamicResult =
        some ([.thermalResult, .thermodynamicSetup,
          .thermodynamicInterpretation, .thermodynamicCompensationBridge,
          .thermodynamicConclusionBridge], .thermodynamicResult) ∧
      thermodynamicRoute.dependsOn = [.lateTimeThermality] ∧
      evaporationRoute.dependsOn = [.renormalizedBackreaction] := by
  native_decide

theorem causal_thermal_chain_depends_on_certified_predecessors :
    argument.ClaimReliesOnStep
        .creationResult .deriveSemiclassicalResult ∧
      argument.ClaimReliesOnStep
        .thermalResult .interpretParticleCreation ∧
      argument.ClaimReliesOnStep
        .evaporationResult .deriveBackreactionResult ∧
      argument.ClaimReliesOnStep
        .endpointAssessment .deriveEvaporationResult := by
  native_decide

theorem thermal_descendants_depend_on_the_thermal_route :
    argument.ClaimReliesOnStep
        .speciesResult .deriveThermalResult ∧
      argument.ClaimReliesOnStep
        .rotationResult .deriveThermalResult ∧
      argument.ClaimReliesOnStep
        .backreactionResult .deriveThermalResult ∧
      argument.ClaimReliesOnStep
        .thermodynamicResult .deriveThermalResult := by
  native_decide

theorem endpoint_assessment_retains_open_expected_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .endpointAssessment .openObligation ∧
      argument.ClaimReliesOnJustification
        .endpointAssessment .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .endpointAssessment .interpretiveInference := by
  native_decide

theorem complete_result_depends_on_every_scoped_branch :
    argument.ClaimReliesOnStep
        .completeResult .deriveSemiclassicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .interpretParticleCreation ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveParticleContentRelativity ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveThermalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSpeciesResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveRotationResult ∧
      argument.ClaimReliesOnStep
        .completeResult .qualifyHeuristicPicture ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveBackreactionResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEvaporationResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveThermodynamicResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEndpointAssessment := by
  native_decide

end PhysicsLogic.Papers.Hawking1975
