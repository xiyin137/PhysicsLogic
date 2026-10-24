import PhysicsLogic.Logic.Route

/-!
# Ozawa 2003 Source Map

Auxiliary provenance and route order for Ozawa's error-disturbance paper.
The proposition-valued semantics live in `PhysicsLogic.Papers.Ozawa2003`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ozawa2003

open PhysicsLogic.Logic

inductive Atom where
  | uncertaintyFormulationSetup
  | sequentialJointMeasurementAssessment
  | uncertaintyFormulationDistinction
  | generalMeasurementModelSetup
  | operationalDefinitionsCalculation
  | operationalDefinitions
  | universalCorrelationTradeoffLocalSetup
  | universalCorrelationTradeoffSetup
  | universalCorrelationTradeoffCalculation
  | universalCorrelationTradeoffFormula
  | universalCorrelationTradeoff
  | generalizedTradeoffLocalSetup
  | generalizedTradeoffSetup
  | generalizedTradeoffCalculation
  | generalizedTradeoffFormula
  | generalizedTradeoff
  | independentInterventionLocalSetup
  | independentInterventionSetup
  | independentInterventionCalculation
  | independentInterventionProductFormula
  | independentInterventionProductLaw
  | baeAmplifierLocalSetup
  | baeAmplifierSetup
  | baeAmplifierCalculation
  | baeProductBenchmark
  | noiselessTransducerLocalSetup
  | noiselessTransducerSetup
  | noiselessTransducerCalculation
  | dependentInterventionViolation
  | opticalImplementationLocalSetup
  | opticalImplementationSetup
  | opticalImplementationCalculation
  | opticalImplementationProposal
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | formulationSetup
  | sequentialAssessment
  | formulationDistinction
  | measurementSetup
  | definitionsCalculation
  | operationalDefinitions
  | universalLocalSetup
  | universalSetup
  | universalCalculation
  | universalFormula
  | universalTradeoff
  | generalizedLocalSetup
  | generalizedSetup
  | generalizedCalculation
  | generalizedFormula
  | generalizedTradeoff
  | independentLocalSetup
  | independentSetup
  | independentCalculation
  | independentProductFormula
  | independentProductLaw
  | baeLocalSetup
  | baeSetup
  | baeCalculation
  | baeBenchmark
  | transducerLocalSetup
  | transducerSetup
  | transducerCalculation
  | dependentViolation
  | opticalLocalSetup
  | opticalSetup
  | opticalCalculation
  | opticalProposal
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateFormulationSetup
  | supplySequentialAssessment
  | deriveFormulationDistinction
  | stateMeasurementSetup
  | supplyDefinitionsCalculation
  | deriveOperationalDefinitions
  | stateUniversalLocalSetup
  | deriveUniversalSetup
  | supplyUniversalCalculation
  | retainUniversalFormula
  | deriveUniversalTradeoff
  | stateGeneralizedLocalSetup
  | deriveGeneralizedSetup
  | supplyGeneralizedCalculation
  | retainGeneralizedFormula
  | deriveGeneralizedTradeoff
  | stateIndependentLocalSetup
  | deriveIndependentSetup
  | supplyIndependentCalculation
  | retainIndependentProductFormula
  | deriveIndependentProductLaw
  | stateBaeLocalSetup
  | deriveBaeSetup
  | supplyBaeCalculation
  | deriveBaeBenchmark
  | stateTransducerLocalSetup
  | deriveTransducerSetup
  | supplyTransducerCalculation
  | deriveDependentViolation
  | stateOpticalLocalSetup
  | deriveOpticalSetup
  | supplyOpticalCalculation
  | deriveOpticalProposal
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | uncertaintyFormulations
  | operationalDefinitions
  | universalCorrelationTradeoff
  | generalizedTradeoff
  | independentIntervention
  | baeBenchmark
  | dependentTransducer
  | opticalImplementation
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | conceptualSeparation
  | operationalDefinition
  | operatorCommutatorDerivation
  | universalBoundDerivation
  | sufficientConditionRecovery
  | independentInterventionExample
  | dependentInterventionCounterexample
  | experimentalProposal
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "M. Ozawa, Universally valid reformulation of the Heisenberg uncertainty principle on noise and disturbance in measurement, Physical Review A 67 (2003) 042105"
    locator := "arXiv v1 PDF p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .formulationSetup .uncertaintyFormulationSetup .setupPremise
      [originalPaper 1
        "separate Robertson state dispersion, Heisenberg noise-disturbance, and joint-measurement noise relations"],
    paperClaim .sequentialAssessment .sequentialJointMeasurementAssessment
      .intermediate
      [originalPaper 1
        "compose the first apparatus with a noiseless B measurement and identify both joint-output noises with the original noise and disturbance"
        .reconstructedStep,
       originalPaper 2
        "state the two failures preventing this construction from becoming a universal reduction"],
    paperClaim .formulationDistinction .uncertaintyFormulationDistinction
      .mainConclusion
      [originalPaper 1
        "Robertson dispersion constrains preparation rather than measuring-device accuracy",
       originalPaper 2
        "noise-disturbance validity cannot be reduced to the current joint-measurement formulation"],

    paperClaim .measurementSetup .generalMeasurementModelSetup .setupPremise
      [originalPaper 2
        "select an object, probe, product input, finite measuring interaction, probe meter, and recorded output"],
    paperClaim .definitionsCalculation .operationalDefinitionsCalculation
      .intermediate
      [originalPaper 2
        "define rms measurement noise and rms observable disturbance and state their zero-value equivalences"],
    paperClaim .operationalDefinitions .operationalDefinitions
      .mainConclusion
      [originalPaper 2
        "retain the general operational meanings of measurement error and disturbance"],

    paperClaim .universalLocalSetup
      .universalCorrelationTradeoffLocalSetup .setupPremise
      [originalPaper 2
        "define noise and disturbance operators and use commutation of the output meter with the output system observable"],
    paperClaim .universalSetup .universalCorrelationTradeoffSetup
      .intermediate
      [originalPaper 2
        "combine the operational definitions with the selected noise, disturbance, and output-commutation assumptions"
        .reconstructedStep],
    paperClaim .universalCalculation .universalCorrelationTradeoffCalculation
      .intermediate
      [originalPaper 3
        "calculate the operator commutator identity, apply the triangle inequality, and bound the noise-disturbance operator term"
        .reconstructedStep],
    paperClaim .universalFormula .universalCorrelationTradeoffFormula
      .intermediate
      [originalPaper 3
        "equation (14): epsilon(A) eta(B) plus one half of the correlation magnitude is at least the commutator half-bound"
        .reconstructedStep],
    paperClaim .universalTradeoff .universalCorrelationTradeoff
      .mainConclusion
      [originalPaper 3
        "derive the universally valid noise-disturbance relation with its additional correlation term"],

    paperClaim .independentLocalSetup
      .independentInterventionLocalSetup .setupPremise
      [originalPaper 3
        "define independent intervention by probe-only noise and disturbance operators"],
    paperClaim .independentSetup .independentInterventionSetup .intermediate
      [originalPaper 3
        "combine the universal correlation tradeoff with the independent-intervention condition"
        .reconstructedStep],
    paperClaim .independentCalculation .independentInterventionCalculation
      .intermediate
      [originalPaper 3
        "show that independent intervention makes the additional correlation term vanish"
        .reconstructedStep],
    paperClaim .independentProductFormula
      .independentInterventionProductFormula .intermediate
      [originalPaper 3
        "recover equation (2): epsilon(A) eta(B) is at least the commutator half-bound when the correlation term vanishes"
        .reconstructedStep],
    paperClaim .independentProductLaw .independentInterventionProductLaw
      .mainConclusion
      [originalPaper 3
        "recover the product-only Heisenberg relation as a sufficient-condition result"],

    paperClaim .generalizedLocalSetup .generalizedTradeoffLocalSetup
      .setupPremise
      [originalPaper 3
        "combine the universal relation with represented input-state dispersions"],
    paperClaim .generalizedSetup .generalizedTradeoffSetup .intermediate
      [originalPaper 3
        "combine the universal correlation tradeoff with the represented input-state dispersions"
        .reconstructedStep],
    paperClaim .generalizedCalculation .generalizedTradeoffCalculation
      .intermediate
      [originalPaper 3
        "bound both cross terms by measurement error, disturbance, and input dispersions"
        .reconstructedStep],
    paperClaim .generalizedFormula .generalizedTradeoffFormula .intermediate
      [originalPaper 3
        "equation (15): epsilon(A) eta(B) plus epsilon(A) sigma(B) plus sigma(A) eta(B) is at least the commutator half-bound"
        .reconstructedStep],
    paperClaim .generalizedTradeoff .generalizedTradeoff .mainConclusion
      [originalPaper 3
        "derive the generalized relation valid for arbitrary apparatus, observables, and input state"],

    paperClaim .baeLocalSetup .baeAmplifierLocalSetup .setupPremise
      [originalPaper 4
        "select the back-action-evading quadrature amplifier, scaled probe meter, input-output relations, and vacuum probe"],
    paperClaim .baeSetup .baeAmplifierSetup .intermediate
      [originalPaper 4
        "combine the independent-intervention product law with the selected BAE amplifier model"
        .reconstructedStep],
    paperClaim .baeCalculation .baeAmplifierCalculation .intermediate
      [originalPaper 4
        "calculate its noise and conjugate disturbance for the chosen meter and probe state"],
    paperClaim .baeBenchmark .baeProductBenchmark .mainConclusion
      [originalPaper 4
        "the independent-intervention BAE example attains the minimum product bound"],

    paperClaim .transducerLocalSetup .noiselessTransducerLocalSetup
      .setupPremise
      [originalPaper 4
        "select the noiseless quadrature transducer, probe-quadrature meter, nearly sharp probe preparation, and dependent intervention"],
    paperClaim .transducerSetup .noiselessTransducerSetup .intermediate
      [originalPaper 4
        "combine the generalized tradeoff with the selected dependent-intervention transducer model"
        .reconstructedStep],
    paperClaim .transducerCalculation .noiselessTransducerCalculation
      .intermediate
      [originalPaper 4
        "calculate zero measured-quadrature noise, small measured-quadrature disturbance, and zero error-conjugate-disturbance product"],
    paperClaim .dependentViolation .dependentInterventionViolation
      .mainConclusion
      [originalPaper 4
        "dependent intervention violates the product-only bound while remaining compatible with the generalized relation and refutes linearity as a sufficient condition"],

    paperClaim .opticalLocalSetup .opticalImplementationLocalSetup
      .setupPremise
      [originalPaper 5
        "specify three polarization rotations and two opposite parametric amplifications with selected parameters"],
    paperClaim .opticalSetup .opticalImplementationSetup .intermediate
      [originalPaper 5
        "combine the dependent-intervention violation with the selected five-step optical sequence"
        .reconstructedStep],
    paperClaim .opticalCalculation .opticalImplementationCalculation
      .intermediate
      [originalPaper 5
        "factor the sequence into conjugate BAE amplifiers and calculate the transducer input-output relations",
       originalPaper 6
        "combine the transducer with homodyne readout"],
    paperClaim .opticalProposal .opticalImplementationProposal .mainConclusion
      [originalPaper 6
        "propose an experimentally implementable confirmation using available linear optical devices"
        .normalizedStatement],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 6
        "conclude that independent intervention guarantees the product-only law, the corrected relations are universal, and a dependent-intervention violation is experimentally proposed"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFormulationSetup, premises := [],
      conclusion := .formulationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySequentialAssessment, premises := [],
      conclusion := .sequentialAssessment, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveFormulationDistinction,
      premises := [.formulationSetup, .sequentialAssessment],
      conclusion := .formulationDistinction,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateMeasurementSetup, premises := [],
      conclusion := .measurementSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDefinitionsCalculation, premises := [],
      conclusion := .definitionsCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOperationalDefinitions,
      premises := [.measurementSetup, .definitionsCalculation],
      conclusion := .operationalDefinitions,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateUniversalLocalSetup, premises := [],
      conclusion := .universalLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveUniversalSetup,
      premises := [.operationalDefinitions, .universalLocalSetup],
      conclusion := .universalSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyUniversalCalculation, premises := [],
      conclusion := .universalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainUniversalFormula,
      premises := [.universalSetup, .universalCalculation],
      conclusion := .universalFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUniversalTradeoff,
      premises := [.universalSetup, .universalCalculation],
      conclusion := .universalTradeoff,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateIndependentLocalSetup, premises := [],
      conclusion := .independentLocalSetup, inference := .introduce,
      justification := .definition },
    { id := .deriveIndependentSetup,
      premises := [.universalTradeoff, .independentLocalSetup],
      conclusion := .independentSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyIndependentCalculation, premises := [],
      conclusion := .independentCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainIndependentProductFormula,
      premises := [.independentSetup, .independentCalculation],
      conclusion := .independentProductFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIndependentProductLaw,
      premises := [.independentSetup, .independentCalculation],
      conclusion := .independentProductLaw,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateGeneralizedLocalSetup, premises := [],
      conclusion := .generalizedLocalSetup, inference := .introduce,
      justification := .importedResult },
    { id := .deriveGeneralizedSetup,
      premises := [.universalTradeoff, .generalizedLocalSetup],
      conclusion := .generalizedSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyGeneralizedCalculation, premises := [],
      conclusion := .generalizedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainGeneralizedFormula,
      premises := [.generalizedSetup, .generalizedCalculation],
      conclusion := .generalizedFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneralizedTradeoff,
      premises := [.generalizedSetup, .generalizedCalculation],
      conclusion := .generalizedTradeoff,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateBaeLocalSetup, premises := [],
      conclusion := .baeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveBaeSetup,
      premises := [.independentProductLaw, .baeLocalSetup],
      conclusion := .baeSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyBaeCalculation, premises := [],
      conclusion := .baeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBaeBenchmark,
      premises := [.baeSetup, .baeCalculation],
      conclusion := .baeBenchmark,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateTransducerLocalSetup, premises := [],
      conclusion := .transducerLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveTransducerSetup,
      premises := [.generalizedTradeoff, .transducerLocalSetup],
      conclusion := .transducerSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyTransducerCalculation, premises := [],
      conclusion := .transducerCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDependentViolation,
      premises := [.transducerSetup, .transducerCalculation],
      conclusion := .dependentViolation,
      inference := .obstruction, justification := .paperDerivation },

    { id := .stateOpticalLocalSetup, premises := [],
      conclusion := .opticalLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveOpticalSetup,
      premises := [.dependentViolation, .opticalLocalSetup],
      conclusion := .opticalSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyOpticalCalculation, premises := [],
      conclusion := .opticalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOpticalProposal,
      premises := [.opticalSetup, .opticalCalculation],
      conclusion := .opticalProposal,
      inference := .logicalComposition, justification := .authorExpectation },

    { id := .combineCompleteResult,
      premises := [.formulationDistinction, .operationalDefinitions,
        .universalTradeoff, .independentProductLaw, .generalizedTradeoff,
        .baeBenchmark, .dependentViolation, .opticalProposal],
      conclusion := .completeResult,
      inference := .logicalComposition, justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateFormulationSetup => [originalPaper 1 "three formulations"]
  | .supplySequentialAssessment =>
      [originalPaper 1 "equations (4a-b)",
       originalPaper 2 "two deficiencies of the reduction"]
  | .deriveFormulationDistinction =>
      [originalPaper 2 "non-reducibility conclusion"]
  | .stateMeasurementSetup => [originalPaper 2 "indirect measurement model"]
  | .supplyDefinitionsCalculation =>
      [originalPaper 2 "equations (7) and (8) and their zero-value criteria"]
  | .deriveOperationalDefinitions =>
      [originalPaper 2 "noise and disturbance are standard operational notions"]
  | .stateUniversalLocalSetup =>
      [originalPaper 2 "noise and disturbance operators"]
  | .deriveUniversalSetup =>
      [originalPaper 2
        "combine operational definitions with the selected operator setup"
        .reconstructedStep]
  | .supplyUniversalCalculation =>
      [originalPaper 3 "commutator identity and inequalities"]
  | .retainUniversalFormula => [originalPaper 3 "equation (14)"]
  | .deriveUniversalTradeoff => [originalPaper 3 "equation (14)"]
  | .stateGeneralizedLocalSetup =>
      [originalPaper 3 "apply state-dispersion uncertainty to all cross terms"]
  | .deriveGeneralizedSetup =>
      [originalPaper 3
        "combine the universal relation with represented input dispersions"
        .reconstructedStep]
  | .supplyGeneralizedCalculation =>
      [originalPaper 3 "cross-term estimate"]
  | .retainGeneralizedFormula => [originalPaper 3 "equation (15)"]
  | .deriveGeneralizedTradeoff => [originalPaper 3 "equation (15)"]
  | .stateIndependentLocalSetup =>
      [originalPaper 3 "definition of independent intervention"]
  | .deriveIndependentSetup =>
      [originalPaper 3
        "combine the universal relation with independent intervention"
        .reconstructedStep]
  | .supplyIndependentCalculation =>
      [originalPaper 3 "probe-only operators annihilate the correlation term"]
  | .retainIndependentProductFormula =>
      [originalPaper 3 "conditional recovery of equation (2)"]
  | .deriveIndependentProductLaw =>
      [originalPaper 3 "conditional recovery of equation (2)"]
  | .stateBaeLocalSetup => [originalPaper 4 "equations (17a-d)"]
  | .deriveBaeSetup =>
      [originalPaper 4
        "combine the independent product law with the selected BAE model"
        .reconstructedStep]
  | .supplyBaeCalculation => [originalPaper 4 "BAE noise and disturbance"]
  | .deriveBaeBenchmark => [originalPaper 4 "minimum product 1/4"]
  | .stateTransducerLocalSetup => [originalPaper 4 "equations (22a-d)"]
  | .deriveTransducerSetup =>
      [originalPaper 4
        "combine the generalized relation with the selected transducer"
        .reconstructedStep]
  | .supplyTransducerCalculation =>
      [originalPaper 4 "equations (23a-c) and zero product"]
  | .deriveDependentViolation =>
      [originalPaper 4 "violation and linearity qualification"]
  | .stateOpticalLocalSetup => [originalPaper 5 "five optical steps"]
  | .deriveOpticalSetup =>
      [originalPaper 5
        "combine the dependent-intervention violation with the optical sequence"
        .reconstructedStep]
  | .supplyOpticalCalculation =>
      [originalPaper 5 "factorization and parameter calculation",
       originalPaper 6 "homodyne implementation"]
  | .deriveOpticalProposal =>
      [originalPaper 6 "proposed experimental confirmation"]
  | .combineCompleteResult => [originalPaper 6 "conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Ozawa operational error-disturbance argument (2003)"
    sources := [originalPaper 1 "complete original article, pp. 1-6"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def formulationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uncertaintyFormulations, kind := .conceptualSeparation,
    dependsOn := [],
    steps := [.stateFormulationSetup, .supplySequentialAssessment,
      .deriveFormulationDistinction],
    outputs := [.formulationDistinction] }

def definitionsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalDefinitions, kind := .operationalDefinition,
    dependsOn := [],
    steps := [.stateMeasurementSetup, .supplyDefinitionsCalculation,
      .deriveOperationalDefinitions],
    outputs := [.operationalDefinitions] }

def universalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .universalCorrelationTradeoff, kind := .operatorCommutatorDerivation,
    dependsOn := [.operationalDefinitions],
    steps := [.stateUniversalLocalSetup, .deriveUniversalSetup,
      .supplyUniversalCalculation, .retainUniversalFormula,
      .deriveUniversalTradeoff],
    outputs := [.universalFormula, .universalTradeoff] }

def generalizedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedTradeoff, kind := .universalBoundDerivation,
    dependsOn := [.universalCorrelationTradeoff],
    steps := [.stateGeneralizedLocalSetup, .deriveGeneralizedSetup,
      .supplyGeneralizedCalculation, .retainGeneralizedFormula,
      .deriveGeneralizedTradeoff],
    outputs := [.generalizedFormula, .generalizedTradeoff] }

def independentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .independentIntervention, kind := .sufficientConditionRecovery,
    dependsOn := [.universalCorrelationTradeoff],
    steps := [.stateIndependentLocalSetup, .deriveIndependentSetup,
      .supplyIndependentCalculation, .retainIndependentProductFormula,
      .deriveIndependentProductLaw],
    outputs := [.independentProductFormula, .independentProductLaw] }

def baeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .baeBenchmark, kind := .independentInterventionExample,
    dependsOn := [.independentIntervention],
    steps := [.stateBaeLocalSetup, .deriveBaeSetup,
      .supplyBaeCalculation, .deriveBaeBenchmark],
    outputs := [.baeBenchmark] }

def transducerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dependentTransducer, kind := .dependentInterventionCounterexample,
    dependsOn := [.generalizedTradeoff],
    steps := [.stateTransducerLocalSetup, .deriveTransducerSetup,
      .supplyTransducerCalculation, .deriveDependentViolation],
    outputs := [.dependentViolation] }

def opticalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .opticalImplementation, kind := .experimentalProposal,
    dependsOn := [.dependentTransducer],
    steps := [.stateOpticalLocalSetup, .deriveOpticalSetup,
      .supplyOpticalCalculation, .deriveOpticalProposal],
    outputs := [.opticalProposal] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.uncertaintyFormulations, .operationalDefinitions,
      .universalCorrelationTradeoff, .independentIntervention,
      .generalizedTradeoff, .baeBenchmark, .dependentTransducer,
      .opticalImplementation],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [formulationRoute, definitionsRoute, universalRoute, independentRoute,
    generalizedRoute, baeRoute, transducerRoute, opticalRoute, completeRoute]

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
    formulationRoute.dependsOn = [] ∧
      definitionsRoute.dependsOn = [] ∧
      universalRoute.dependsOn = [.operationalDefinitions] ∧
      generalizedRoute.dependsOn = [.universalCorrelationTradeoff] ∧
      independentRoute.dependsOn = [.universalCorrelationTradeoff] ∧
      baeRoute.dependsOn = [.independentIntervention] ∧
      transducerRoute.dependsOn = [.generalizedTradeoff] ∧
      opticalRoute.dependsOn = [.dependentTransducer] ∧
      completeRoute.dependsOn =
        [.uncertaintyFormulations, .operationalDefinitions,
          .universalCorrelationTradeoff, .independentIntervention,
          .generalizedTradeoff, .baeBenchmark, .dependentTransducer,
          .opticalImplementation] := by
  native_decide

theorem early_source_contracts_and_local_setups_are_independent_hypotheses :
    argument.stepRule? .stateFormulationSetup =
        some ([], .formulationSetup) ∧
      argument.stepRule? .supplySequentialAssessment =
        some ([], .sequentialAssessment) ∧
      argument.stepRule? .stateMeasurementSetup =
        some ([], .measurementSetup) ∧
      argument.stepRule? .supplyDefinitionsCalculation =
        some ([], .definitionsCalculation) ∧
      argument.stepRule? .stateUniversalLocalSetup =
        some ([], .universalLocalSetup) ∧
      argument.stepRule? .supplyUniversalCalculation =
        some ([], .universalCalculation) ∧
      argument.stepRule? .stateGeneralizedLocalSetup =
        some ([], .generalizedLocalSetup) ∧
      argument.stepRule? .supplyGeneralizedCalculation =
        some ([], .generalizedCalculation) := by
  native_decide

theorem late_source_contracts_and_local_setups_are_independent_hypotheses :
    argument.stepRule? .stateIndependentLocalSetup =
        some ([], .independentLocalSetup) ∧
      argument.stepRule? .supplyIndependentCalculation =
        some ([], .independentCalculation) ∧
      argument.stepRule? .stateBaeLocalSetup =
        some ([], .baeLocalSetup) ∧
      argument.stepRule? .supplyBaeCalculation =
        some ([], .baeCalculation) ∧
      argument.stepRule? .stateTransducerLocalSetup =
        some ([], .transducerLocalSetup) ∧
      argument.stepRule? .supplyTransducerCalculation =
        some ([], .transducerCalculation) ∧
      argument.stepRule? .stateOpticalLocalSetup =
        some ([], .opticalLocalSetup) ∧
      argument.stepRule? .supplyOpticalCalculation =
        some ([], .opticalCalculation) := by
  native_decide

theorem early_setup_and_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFormulationDistinction =
        some ([.formulationSetup, .sequentialAssessment],
          .formulationDistinction) ∧
      argument.stepRule? .deriveOperationalDefinitions =
        some ([.measurementSetup, .definitionsCalculation],
          .operationalDefinitions) ∧
      argument.stepRule? .deriveUniversalSetup =
        some ([.operationalDefinitions, .universalLocalSetup],
          .universalSetup) ∧
      argument.stepRule? .retainUniversalFormula =
        some ([.universalSetup, .universalCalculation],
          .universalFormula) ∧
      argument.stepRule? .deriveUniversalTradeoff =
        some ([.universalSetup, .universalCalculation],
          .universalTradeoff) ∧
      argument.stepRule? .deriveGeneralizedSetup =
        some ([.universalTradeoff, .generalizedLocalSetup],
          .generalizedSetup) ∧
      argument.stepRule? .retainGeneralizedFormula =
        some ([.generalizedSetup, .generalizedCalculation],
          .generalizedFormula) ∧
      argument.stepRule? .deriveGeneralizedTradeoff =
        some ([.generalizedSetup, .generalizedCalculation],
          .generalizedTradeoff) := by
  native_decide

theorem middle_setup_and_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveIndependentSetup =
        some ([.universalTradeoff, .independentLocalSetup],
          .independentSetup) ∧
      argument.stepRule? .retainIndependentProductFormula =
        some ([.independentSetup, .independentCalculation],
          .independentProductFormula) ∧
      argument.stepRule? .deriveIndependentProductLaw =
        some ([.independentSetup, .independentCalculation],
          .independentProductLaw) ∧
      argument.stepRule? .deriveBaeSetup =
        some ([.independentProductLaw, .baeLocalSetup],
          .baeSetup) ∧
      argument.stepRule? .deriveBaeBenchmark =
        some ([.baeSetup, .baeCalculation], .baeBenchmark) ∧
      argument.stepRule? .deriveTransducerSetup =
        some ([.generalizedTradeoff, .transducerLocalSetup],
          .transducerSetup) ∧
      argument.stepRule? .deriveDependentViolation =
        some ([.transducerSetup, .transducerCalculation],
          .dependentViolation) := by
  native_decide

theorem late_setup_and_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveOpticalSetup =
        some ([.dependentViolation, .opticalLocalSetup],
          .opticalSetup) ∧
      argument.stepRule? .deriveOpticalProposal =
        some ([.opticalSetup, .opticalCalculation],
          .opticalProposal) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.formulationDistinction, .operationalDefinitions,
          .universalTradeoff, .independentProductLaw, .generalizedTradeoff,
          .baeBenchmark, .dependentViolation, .opticalProposal],
          .completeResult) := by
  native_decide

theorem tradeoff_routes_expose_equations_two_fourteen_and_fifteen :
    argument.stepRule? .retainUniversalFormula =
        some ([.universalSetup, .universalCalculation],
          .universalFormula) ∧
      universalRoute.outputs.contains .universalFormula = true ∧
        argument.stepRule? .retainGeneralizedFormula =
          some ([.generalizedSetup, .generalizedCalculation],
            .generalizedFormula) ∧
          generalizedRoute.outputs.contains .generalizedFormula = true ∧
            argument.stepRule? .retainIndependentProductFormula =
              some ([.independentSetup, .independentCalculation],
                .independentProductFormula) ∧
              independentRoute.outputs.contains
                .independentProductFormula = true := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .universalTradeoff .deriveOperationalDefinitions ∧
      argument.ClaimReliesOnStep
        .generalizedTradeoff .deriveUniversalTradeoff ∧
        argument.ClaimReliesOnStep
          .independentProductLaw .deriveUniversalTradeoff ∧
          argument.ClaimReliesOnStep
            .baeBenchmark .deriveIndependentProductLaw ∧
            argument.ClaimReliesOnStep
              .dependentViolation .deriveGeneralizedTradeoff ∧
              argument.ClaimReliesOnStep
                .opticalProposal .deriveDependentViolation ∧
                argument.ClaimReliesOnStep
                  .completeResult .deriveFormulationDistinction ∧
                  argument.ClaimReliesOnStep
                    .completeResult .deriveOperationalDefinitions ∧
                    argument.ClaimReliesOnStep
                      .completeResult .deriveUniversalTradeoff ∧
                      argument.ClaimReliesOnStep
                        .completeResult .deriveIndependentProductLaw ∧
                        argument.ClaimReliesOnStep
                          .completeResult .deriveGeneralizedTradeoff ∧
                          argument.ClaimReliesOnStep
                            .completeResult .deriveBaeBenchmark ∧
                            argument.ClaimReliesOnStep
                              .completeResult .deriveDependentViolation ∧
                              argument.ClaimReliesOnStep
                                .completeResult .deriveOpticalProposal := by
  native_decide

theorem generalized_tradeoff_retains_imported_dispersion_input :
    argument.ClaimReliesOnJustification
      .generalizedTradeoff .importedResult := by
  decide

theorem optical_proposal_retains_expectational_status :
    argument.ClaimReliesOnJustification
      .opticalProposal .authorExpectation := by
  decide

end PhysicsLogic.Papers.Ozawa2003
