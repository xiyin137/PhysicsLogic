import PhysicsLogic.Logic.Route

/-!
# Wetterich 1993 Source Map

This module records provenance and paper order for the original 1993 article
as preserved in the author-uploaded arXiv source.  The physical semantics and
checked deductions remain in `PhysicsLogic.Papers.Wetterich1993`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wetterich1993

open PhysicsLogic.Logic

inductive Atom where
  | regulatedQuadraticTerm
  | generatingFunctional
  | averageFieldDefinition
  | connectedTwoPointFunction
  | modifiedLegendreTransform
  | inverseHessianIdentity
  | fixedFieldScaleDerivative
  | exactFlowCalculation
  | exactFlowFormula
  | exactEffectiveActionFlow

  | positiveRegulator
  | infraredRegulatorLimit
  | infraredEffectiveActionLimit
  | ultravioletRegulatorLimit
  | ultravioletClassicalActionLimit
  | ultravioletInitialValueAdequacy
  | shellLocalization
  | infraredEndpointCalculation
  | ultravioletEndpointCalculation
  | interpolationBridge
  | completeSolutionBridge
  | endpointResult
  | endpointInterpolation
  | completeFlowSolution

  | derivativeExpansionAnsatz
  | constantFieldExpansion
  | potentialHessian
  | potentialProjectionCalculation
  | exactPotentialFlow

  | usefulTruncationSetup
  | approximateReductionCalculation
  | approximatePotentialFlow
  | zeroAnomalousDimensionExpectation
  | priorApplicationEvidence
  | systematicCorrectionBridge
  | systematicCorrections
  | quantitativeControlOpen
  | qualifiedUsefulTruncation

  | sharperRegulatorZeroModeProblem
  | softerRegulatorZeroModeProblem
  | naturalRegulatorChoice
  | constrainedActionCorrespondenceOpen
  | modelRealizationBridge
  | theoryModelGrounding
  | groundedScopedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | cutoffTerm
  | generatingFunctional
  | averageField
  | connectedPropagator
  | legendreTransform
  | inverseIdentity
  | scaleDerivative
  | exactFlowCalculation
  | exactFlowFormula
  | exactFlow

  | regulatorPositivity
  | infraredCondition
  | infraredLimit
  | ultravioletCondition
  | ultravioletLimit
  | ultravioletInitial
  | shellSupport
  | infraredEndpointCalculation
  | ultravioletEndpointCalculation
  | interpolationBridge
  | completeSolutionBridge
  | endpointResult
  | interpolation
  | completeSolution

  | derivativeAnsatz
  | constantExpansion
  | hessian
  | potentialProjectionCalculation
  | potentialFlow

  | truncationSetup
  | approximateReductionCalculation
  | approximateFlow
  | anomalousExpectation
  | priorEvidence
  | systematicCorrectionBridge
  | corrections
  | errorControlScope
  | truncationAssessment

  | sharperScope
  | softerScope
  | naturalChoice
  | correspondenceScope
  | realization
  | grounding
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | addCutoffTerm
  | defineGeneratingFunctional
  | defineAverageField
  | defineConnectedPropagator
  | defineModifiedLegendreTransform
  | deriveInverseIdentity
  | calculateScaleDerivative
  | supplyExactFlowCalculation
  | retainExactFlowFormula
  | deriveExactFlow

  | stateRegulatorPositivity
  | imposeInfraredCondition
  | deriveInfraredLimit
  | imposeUltravioletCondition
  | deriveUltravioletLimit
  | retainUltravioletInitialValue
  | establishShellLocalization
  | supplyInfraredEndpointCalculation
  | supplyUltravioletEndpointCalculation
  | supplyInterpolationBridge
  | supplyCompleteSolutionBridge
  | deriveEndpointResult
  | establishInterpolation
  | interpretCompleteSolution

  | selectDerivativeAnsatz
  | expandAroundConstantField
  | calculatePotentialHessian
  | supplyPotentialProjectionCalculation
  | deriveExactPotentialFlow

  | selectUsefulTruncation
  | supplyApproximateReductionCalculation
  | reduceToApproximateFlow
  | stateZeroAnomalousExpectation
  | retainPriorEvidence
  | supplySystematicCorrectionBridge
  | retainSystematicCorrections
  | retainOpenErrorControl
  | deriveQualifiedTruncation

  | retainSharperZeroModeScope
  | retainSofterZeroModeScope
  | selectNaturalRegulator
  | retainCorrespondenceScope
  | stateModelRealizationBridge
  | stateGrounding
  | deriveGroundedScopedConclusion
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. Wetterich, Exact evolution equation for the effective potential, Physics Letters B 301 (1993) 90-94"
    locator := locator
    relation := relation }

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("author-uploaded original article TeX lines " ++ lines ++ ": " ++
      description)
    relation

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .cutoffTerm, formula := .atom .regulatedQuadraticTerm,
      role := .setupPremise,
      sources :=
        [source "168-177"
          "add the scale-dependent quadratic infrared regulator to the action"
          .directStatement] },
    { id := .generatingFunctional, formula := .atom .generatingFunctional,
      role := .termDefinition,
      sources :=
        [source "178-184"
          "define the regulated scale-dependent generating functional"
          .directStatement] },
    { id := .averageField, formula := .atom .averageFieldDefinition,
      role := .termDefinition,
      sources :=
        [source "184-190"
          "define the average field as the source derivative of W_k"
          .directStatement] },
    { id := .connectedPropagator,
      formula := .atom .connectedTwoPointFunction,
      role := .termDefinition,
      sources :=
        [source "190-197"
          "define the connected scale-dependent two-point function"
          .directStatement] },
    { id := .legendreTransform, formula := .atom .modifiedLegendreTransform,
      role := .setupPremise,
      sources :=
        [source "198-207, 221-225"
          "perform the Legendre transform and subtract the regulator term"
          .directStatement] },
    { id := .inverseIdentity, formula := .atom .inverseHessianIdentity,
      role := .intermediate,
      sources :=
        [source "198-212, 221-231"
          "derive the connected-propagator inverse identities and identify the subtracted regulated Hessian"
          .directStatement] },
    { id := .scaleDerivative, formula := .atom .fixedFieldScaleDerivative,
      role := .intermediate,
      sources :=
        [source "213-230"
          "differentiate at fixed average field and absorb the explicit field term"
          .directStatement] },
    { id := .exactFlowCalculation, formula := .atom .exactFlowCalculation,
      role := .intermediate,
      sources :=
        [source "213-231"
          "supply the fixed-field connected-propagator trace calculation after cutoff subtraction, before inverse substitution"
          .reconstructedStep] },
    { id := .exactFlowFormula, formula := .atom .exactFlowFormula,
      role := .intermediate,
      sources :=
        [source "78-82, 226-231"
          "retain equation (2) as the literal full-propagator trace relation"
          .directStatement] },
    { id := .exactFlow, formula := .atom .exactEffectiveActionFlow,
      role := .mainConclusion,
      sources :=
        [source "78-82, 226-231"
          "obtain the exact one-loop-form flow with the full propagator"
          .directStatement] },

    { id := .regulatorPositivity, formula := .atom .positiveRegulator,
      role := .setupPremise,
      sources :=
        [source "109-114" "require a positive invariant regulator"
          .directStatement] },
    { id := .infraredCondition, formula := .atom .infraredRegulatorLimit,
      role := .setupPremise,
      sources :=
        [source "140-149" "require R_k to vanish as k tends to zero"
          .directStatement] },
    { id := .infraredLimit,
      formula := .atom .infraredEffectiveActionLimit,
      role := .intermediate,
      sources :=
        [source "145-150, 233-234"
          "derive convergence to the ordinary full effective action"
          .directStatement] },
    { id := .ultravioletCondition,
      formula := .atom .ultravioletRegulatorLimit,
      role := .setupPremise,
      sources :=
        [source "150-155" "require regulator divergence at fixed momentum"
          .directStatement] },
    { id := .ultravioletLimit,
      formula := .atom .ultravioletClassicalActionLimit,
      role := .intermediate,
      sources :=
        [source "150-155, 234-248"
          "derive ultraviolet convergence to the classical action"
          .directStatement] },
    { id := .ultravioletInitial,
      formula := .atom .ultravioletInitialValueAdequacy,
      role := .setupPremise,
      sources :=
        [source "150-155"
          "at a finite effective cutoff use the approximate relation Gamma_Lambda equals S to supply ultraviolet initial data"
          .directStatement] },
    { id := .shellSupport, formula := .atom .shellLocalization,
      role := .setupPremise,
      sources :=
        [source "155-165, 316"
          "make the flow ultraviolet and infrared finite and localize contributions near q squared equals k squared"
          .directStatement] },
    { id := .infraredEndpointCalculation,
      formula := .atom .infraredEndpointCalculation,
      role := .intermediate,
      sources :=
        [source "145-150, 233-234"
          "supply the endpoint calculation from exact flow and vanishing regulator to the full effective action"
          .reconstructedStep] },
    { id := .ultravioletEndpointCalculation,
      formula := .atom .ultravioletEndpointCalculation,
      role := .intermediate,
      sources :=
        [source "150-155, 234-248"
          "supply the endpoint calculation from exact flow and divergent regulator to the classical action"
          .reconstructedStep] },
    { id := .interpolationBridge, formula := .atom .interpolationBridge,
      role := .intermediate,
      sources :=
        [source "145-165, 233-248"
          "bridge the two endpoint limits to the interpolation interpretation"
          .reconstructedStep] },
    { id := .completeSolutionBridge,
      formula := .atom .completeSolutionBridge,
      role := .intermediate,
      sources :=
        [source "150-155"
          "bridge exact flow, the infrared endpoint, and finite-cutoff initial data to a complete solution"
          .reconstructedStep] },
    { id := .endpointResult, formula := .atom .endpointResult,
      role := .intermediate,
      sources :=
        [source "145-165, 233-248"
          "assemble the endpoint route before projecting its interpolation and complete-solution outputs"
          .reconstructedStep] },
    { id := .interpolation, formula := .atom .endpointInterpolation,
      role := .mainConclusion,
      sources :=
        [source "145-165, 233-248"
          "interpret Gamma_k as interpolating between S and Gamma"
          .directStatement] },
    { id := .completeSolution, formula := .atom .completeFlowSolution,
      role := .intermediate,
      sources :=
        [source "150-155"
          "interpret solving the flow from ultraviolet data to k equals zero as a complete solution"
          .directStatement] },

    { id := .derivativeAnsatz, formula := .atom .derivativeExpansionAnsatz,
      role := .setupPremise,
      sources :=
        [source "250-261"
          "select the derivative expansion containing U_k, Z_k, and Y_k"
          .directStatement] },
    { id := .constantExpansion, formula := .atom .constantFieldExpansion,
      role := .setupPremise,
      sources :=
        [source "262-270"
          "expand the effective action around a constant field"
          .directStatement] },
    { id := .hessian, formula := .atom .potentialHessian,
      role := .intermediate,
      sources :=
        [source "271-283"
          "calculate the transverse and radial quadratic fluctuation operators"
          .directStatement] },
    { id := .potentialProjectionCalculation,
      formula := .atom .potentialProjectionCalculation,
      role := .intermediate,
      sources :=
        [source "284-302"
          "supply the projection calculation from exact flow and derivative-expansion data to the exact potential equation"
          .reconstructedStep] },
    { id := .potentialFlow, formula := .atom .exactPotentialFlow,
      role := .mainConclusion,
      sources :=
        [source "284-302"
          "derive the exact potential equation while retaining full Z and Y dependence"
          .directStatement] },

    { id := .truncationSetup, formula := .atom .usefulTruncationSetup,
      role := .setupPremise,
      sources :=
        [source "304-314"
          "choose the regulator form and neglect Y and derivatives of Z"
          .directStatement] },
    { id := .approximateReductionCalculation,
      formula := .atom .approximateReductionCalculation,
      role := .intermediate,
      sources :=
        [source "304-314"
          "supply the reduction calculation from exact potential flow and truncation setup to the approximate equation"
          .reconstructedStep] },
    { id := .approximateFlow, formula := .atom .approximatePotentialFlow,
      role := .mainConclusion,
      sources :=
        [source "304-314"
          "reduce the exact potential flow to the earlier approximate equation"
          .directStatement] },
    { id := .anomalousExpectation,
      formula := .atom .zeroAnomalousDimensionExpectation,
      role := .intermediate,
      sources :=
        [source "314"
          "expect neglected kinetic-scale terms to vanish at zero anomalous dimension"
          .directStatement] },
    { id := .priorEvidence, formula := .atom .priorApplicationEvidence,
      role := .evidence,
      sources :=
        [source "72-76, 314"
          "cite accurate earlier phase-transition and critical-exponent applications"
          .directStatement] },
    { id := .systematicCorrectionBridge,
      formula := .atom .systematicCorrectionBridge,
      role := .intermediate,
      sources :=
        [source "314"
          "bridge exact and approximate potential equations to systematic corrections"
          .reconstructedStep] },
    { id := .corrections, formula := .atom .systematicCorrections,
      role := .mainConclusion,
      sources :=
        [source "314"
          "use the exact equation as the basis for systematic corrections"
          .directStatement] },
    { id := .errorControlScope, formula := .atom .quantitativeControlOpen,
      role := .setupPremise,
      sources :=
        [source "250, 304-316"
          "retain truncation as approximate without a quantitative remainder bound"
          .reconstructedStep] },
    { id := .truncationAssessment,
      formula := .atom .qualifiedUsefulTruncation,
      role := .mainConclusion,
      sources :=
        [source "51-53, 304-316"
          "conclude that the exact system permits a useful but qualified truncation"
          .directStatement] },

    { id := .sharperScope,
      formula := .atom .sharperRegulatorZeroModeProblem,
      role := .setupPremise,
      sources :=
        [source "314"
          "for beta greater than one retain failure of the k to zero condition at q equals zero, distinct divergent and finite ordered outcomes, and noncommuting zero-momentum and infrared limits"
          .directStatement] },
    { id := .softerScope,
      formula := .atom .softerRegulatorZeroModeProblem,
      role := .setupPremise,
      sources :=
        [source "314"
          "for beta less than one retain failure of ultraviolet divergence at q equals zero"
          .directStatement] },
    { id := .naturalChoice, formula := .atom .naturalRegulatorChoice,
      role := .intermediate,
      sources :=
        [source "314"
          "select beta equals one and a equals one half as a natural masslike regulator with P approximately k squared plus q squared over two and commuting zero-momentum and infrared limits"
          .directStatement] },
    { id := .correspondenceScope,
      formula := .atom .constrainedActionCorrespondenceOpen,
      role := .setupPremise,
      sources :=
        [source "316"
          "leave exact correspondence with the constrained average action open"
          .directStatement] },
    { id := .realization, formula := .atom .modelRealizationBridge,
      role := .intermediate,
      sources :=
        [source "51-76, 233-250, 316"
          "supply the paper-local bridge from the completed technical flow to selected model claims"
          .reconstructedStep] },
    { id := .grounding, formula := .atom .theoryModelGrounding,
      role := .setupPremise,
      sources :=
        [source "51-76, 233-250, 316"
          "interpret the flow as a scalar-field effective-action model for phase-transition and critical systems"
          .reconstructedStep] },
    { id := .scopedConclusion, formula := .atom .groundedScopedConclusion,
      role := .mainConclusion,
      sources :=
        [source "78-165, 168-316"
          "combine exact flow, endpoint meaning, potential projection, qualified truncation, and regulator scope"
          .reconstructedStep] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .addCutoffTerm, premises := [], conclusion := .cutoffTerm,
      inference := .introduce, justification := .definition },
    { id := .defineGeneratingFunctional, premises := [],
      conclusion := .generatingFunctional, inference := .introduce,
      justification := .definition },
    { id := .defineAverageField, premises := [],
      conclusion := .averageField, inference := .introduce,
      justification := .definition },
    { id := .defineConnectedPropagator, premises := [],
      conclusion := .connectedPropagator, inference := .introduce,
      justification := .definition },
    { id := .defineModifiedLegendreTransform, premises := [],
      conclusion := .legendreTransform, inference := .introduce,
      justification := .definition },
    { id := .deriveInverseIdentity, premises := [],
      conclusion := .inverseIdentity, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateScaleDerivative, premises := [],
      conclusion := .scaleDerivative, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyExactFlowCalculation, premises := [],
      conclusion := .exactFlowCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainExactFlowFormula,
      premises := [.cutoffTerm, .generatingFunctional, .averageField,
        .connectedPropagator, .legendreTransform, .inverseIdentity,
        .scaleDerivative, .exactFlowCalculation],
      conclusion := .exactFlowFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveExactFlow,
      premises := [.cutoffTerm, .generatingFunctional, .averageField,
        .connectedPropagator, .legendreTransform, .inverseIdentity,
        .scaleDerivative, .exactFlowCalculation],
      conclusion := .exactFlow, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRegulatorPositivity, premises := [],
      conclusion := .regulatorPositivity, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .imposeInfraredCondition, premises := [],
      conclusion := .infraredCondition, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .imposeUltravioletCondition, premises := [],
      conclusion := .ultravioletCondition, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainUltravioletInitialValue, premises := [],
      conclusion := .ultravioletInitial, inference := .approximation,
      justification := .paperDerivation },
    { id := .establishShellLocalization, premises := [],
      conclusion := .shellSupport, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyInfraredEndpointCalculation, premises := [],
      conclusion := .infraredEndpointCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyUltravioletEndpointCalculation, premises := [],
      conclusion := .ultravioletEndpointCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyInterpolationBridge, premises := [],
      conclusion := .interpolationBridge, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCompleteSolutionBridge, premises := [],
      conclusion := .completeSolutionBridge,
      inference := .logicalComposition, justification := .interpretiveInference },
    { id := .deriveEndpointResult,
      premises := [.exactFlow, .regulatorPositivity, .infraredCondition,
        .ultravioletCondition, .ultravioletInitial, .shellSupport,
        .infraredEndpointCalculation, .ultravioletEndpointCalculation,
        .interpolationBridge, .completeSolutionBridge],
      conclusion := .endpointResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveInfraredLimit, premises := [.endpointResult],
      conclusion := .infraredLimit, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUltravioletLimit, premises := [.endpointResult],
      conclusion := .ultravioletLimit, inference := .computation,
      justification := .paperDerivation },
    { id := .establishInterpolation,
      premises := [.endpointResult],
      conclusion := .interpolation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .interpretCompleteSolution,
      premises := [.endpointResult],
      conclusion := .completeSolution, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .selectDerivativeAnsatz, premises := [],
      conclusion := .derivativeAnsatz, inference := .introduce,
      justification := .definition },
    { id := .expandAroundConstantField, premises := [],
      conclusion := .constantExpansion, inference := .computation,
      justification := .paperDerivation },
    { id := .calculatePotentialHessian, premises := [],
      conclusion := .hessian, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPotentialProjectionCalculation, premises := [],
      conclusion := .potentialProjectionCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveExactPotentialFlow,
      premises := [.exactFlow, .derivativeAnsatz, .constantExpansion,
        .hessian, .potentialProjectionCalculation],
      conclusion := .potentialFlow, inference := .computation,
      justification := .paperDerivation },

    { id := .selectUsefulTruncation, premises := [],
      conclusion := .truncationSetup, inference := .approximation,
      justification := .paperDerivation },
    { id := .supplyApproximateReductionCalculation, premises := [],
      conclusion := .approximateReductionCalculation,
      inference := .reduction, justification := .paperDerivation },
    { id := .reduceToApproximateFlow,
      premises := [.potentialFlow, .truncationSetup,
        .approximateReductionCalculation],
      conclusion := .approximateFlow, inference := .reduction,
      justification := .paperDerivation },
    { id := .stateZeroAnomalousExpectation, premises := [],
      conclusion := .anomalousExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainPriorEvidence, premises := [],
      conclusion := .priorEvidence, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .supplySystematicCorrectionBridge, premises := [],
      conclusion := .systematicCorrectionBridge,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainSystematicCorrections,
      premises := [.potentialFlow, .approximateFlow,
        .systematicCorrectionBridge],
      conclusion := .corrections, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainOpenErrorControl, premises := [],
      conclusion := .errorControlScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveQualifiedTruncation,
      premises :=
        [.potentialFlow, .truncationSetup,
          .approximateReductionCalculation, .approximateFlow,
          .anomalousExpectation, .priorEvidence,
          .systematicCorrectionBridge, .corrections,
          .errorControlScope],
      conclusion := .truncationAssessment,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainSharperZeroModeScope, premises := [],
      conclusion := .sharperScope, inference := .obstruction,
      justification := .paperDerivation },
    { id := .retainSofterZeroModeScope, premises := [],
      conclusion := .softerScope, inference := .obstruction,
      justification := .paperDerivation },
    { id := .selectNaturalRegulator, premises := [],
      conclusion := .naturalChoice, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainCorrespondenceScope, premises := [],
      conclusion := .correspondenceScope, inference := .introduce,
      justification := .openObligation },
    { id := .stateModelRealizationBridge, premises := [],
      conclusion := .realization, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateGrounding, premises := [],
      conclusion := .grounding, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveGroundedScopedConclusion,
      premises :=
        [.exactFlow, .endpointResult, .potentialFlow,
          .truncationAssessment, .sharperScope, .softerScope,
          .naturalChoice, .correspondenceScope, .realization,
          .grounding],
      conclusion := .scopedConclusion,
      inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .addCutoffTerm =>
      [source "168-177" "add the regulator term" .reconstructedStep]
  | .defineGeneratingFunctional =>
      [source "178-184" "define W_k" .reconstructedStep]
  | .defineAverageField =>
      [source "184-190" "differentiate W_k with respect to the source"
        .reconstructedStep]
  | .defineConnectedPropagator =>
      [source "190-197" "define G_k" .reconstructedStep]
  | .defineModifiedLegendreTransform =>
      [source "198-207, 221-225"
        "Legendre transform and subtract Delta S" .reconstructedStep]
  | .deriveInverseIdentity =>
      [source "208-212" "derive the inverse matrix identity"
        .reconstructedStep]
  | .calculateScaleDerivative =>
      [source "213-230" "differentiate at fixed average field"
        .reconstructedStep]
  | .supplyExactFlowCalculation =>
      [source "208-231" "supply the complete regulated-Legendre flow calculation"
        .reconstructedStep]
  | .retainExactFlowFormula =>
      [source "78-82, 226-231"
        "project equation (2) from the retained regulated-Legendre calculation"
        .reconstructedStep]
  | .deriveExactFlow =>
      [source "226-231" "insert the inverse identity into the derivative"
        .reconstructedStep]
  | .stateRegulatorPositivity =>
      [source "109-114" "require positivity" .reconstructedStep]
  | .imposeInfraredCondition =>
      [source "140-149" "impose the infrared regulator limit"
        .reconstructedStep]
  | .deriveInfraredLimit =>
      [source "145-150, 233-234" "derive Gamma_k to Gamma"
        .reconstructedStep]
  | .imposeUltravioletCondition =>
      [source "150-155" "impose regulator divergence"
        .reconstructedStep]
  | .deriveUltravioletLimit =>
      [source "234-248" "derive Gamma_k to S" .reconstructedStep]
  | .retainUltravioletInitialValue =>
      [source "150-155"
        "retain the finite-cutoff approximation Gamma_Lambda approximately equals S as initial data"
        .reconstructedStep]
  | .establishShellLocalization =>
      [source "155-165, 316" "localize the momentum contribution"
        .reconstructedStep]
  | .supplyInfraredEndpointCalculation =>
      [source "145-150, 233-234" "supply the infrared endpoint calculation"
        .reconstructedStep]
  | .supplyUltravioletEndpointCalculation =>
      [source "150-155, 234-248" "supply the ultraviolet endpoint calculation"
        .reconstructedStep]
  | .supplyInterpolationBridge =>
      [source "145-165, 233-248" "supply the endpoint interpolation bridge"
        .reconstructedStep]
  | .supplyCompleteSolutionBridge =>
      [source "150-155" "supply the complete-solution interpretation bridge"
        .reconstructedStep]
  | .deriveEndpointResult =>
      [source "145-165, 233-248" "assemble the complete endpoint route"
        .reconstructedStep]
  | .establishInterpolation =>
      [source "145-165" "combine the two endpoints"
        .reconstructedStep]
  | .interpretCompleteSolution =>
      [source "150-155" "interpret ultraviolet-to-infrared integration"
        .reconstructedStep]
  | .selectDerivativeAnsatz =>
      [source "250-261" "select the derivative expansion"
        .reconstructedStep]
  | .expandAroundConstantField =>
      [source "262-270" "expand about a constant field"
        .reconstructedStep]
  | .calculatePotentialHessian =>
      [source "271-283" "calculate the quadratic fluctuation operator"
        .reconstructedStep]
  | .supplyPotentialProjectionCalculation =>
      [source "284-302" "supply the exact potential projection calculation"
        .reconstructedStep]
  | .deriveExactPotentialFlow =>
      [source "284-302" "project the exact flow onto U_k"
        .reconstructedStep]
  | .selectUsefulTruncation =>
      [source "304-314" "neglect Y and derivatives of Z"
        .reconstructedStep]
  | .supplyApproximateReductionCalculation =>
      [source "304-314" "supply the approximate potential reduction"
        .reconstructedStep]
  | .reduceToApproximateFlow =>
      [source "304-314" "recover the approximate potential equation"
        .reconstructedStep]
  | .stateZeroAnomalousExpectation =>
      [source "314" "state the zero-anomalous-dimension expectation"
        .reconstructedStep]
  | .retainPriorEvidence =>
      [source "72-76, 314" "retain earlier application evidence"
        .reconstructedStep]
  | .supplySystematicCorrectionBridge =>
      [source "314" "supply the systematic-correction bridge"
        .reconstructedStep]
  | .retainSystematicCorrections =>
      [source "314" "make corrections calculable from the exact equation"
        .reconstructedStep]
  | .retainOpenErrorControl =>
      [source "250, 304-316" "retain absent quantitative error control"
        .reconstructedStep]
  | .deriveQualifiedTruncation =>
      [source "304-316" "combine reduction, expectation, evidence, and scope"
        .reconstructedStep]
  | .retainSharperZeroModeScope =>
      [source "314" "retain the beta greater than one divergent zero-mode order and distinct noncommuting infrared limit"
        .reconstructedStep]
  | .retainSofterZeroModeScope =>
      [source "314" "retain the beta less than one zero-mode issue"
        .reconstructedStep]
  | .selectNaturalRegulator =>
      [source "314" "select the masslike beta equals one regulator and its commuting zero-mode limits"
        .reconstructedStep]
  | .retainCorrespondenceScope =>
      [source "316" "retain the open exact correspondence"
        .reconstructedStep]
  | .stateModelRealizationBridge =>
      [source "51-76, 233-250, 316"
        "state the technical-result-to-model realization bridge"
        .reconstructedStep]
  | .stateGrounding =>
      [source "51-76, 233-250, 316"
        "ground the calculation in scalar-field critical systems"
        .reconstructedStep]
  | .deriveGroundedScopedConclusion =>
      [source "78-316" "assemble all exact, approximate, and open routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | exactFlow
  | endpointInterpolation
  | exactPotentialFlow
  | qualifiedTruncation
  | groundedScopedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | exactFunctionalDerivation
  | regulatorEndpointInterpretation
  | exactConstantFieldProjection
  | qualifiedApproximation
  | groundedScopedAssessment
deriving DecidableEq, Repr

def exactFlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactFlow
    kind := .exactFunctionalDerivation
    dependsOn := []
    steps :=
      [.addCutoffTerm, .defineGeneratingFunctional, .defineAverageField,
        .defineConnectedPropagator, .defineModifiedLegendreTransform,
        .deriveInverseIdentity, .calculateScaleDerivative,
        .supplyExactFlowCalculation, .retainExactFlowFormula,
        .deriveExactFlow]
    outputs := [.exactFlowFormula, .exactFlow] }

def endpointInterpolationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .endpointInterpolation
    kind := .regulatorEndpointInterpretation
    dependsOn := [.exactFlow]
    steps :=
      [.stateRegulatorPositivity, .imposeInfraredCondition,
        .imposeUltravioletCondition, .retainUltravioletInitialValue,
        .establishShellLocalization, .supplyInfraredEndpointCalculation,
        .supplyUltravioletEndpointCalculation, .supplyInterpolationBridge,
        .supplyCompleteSolutionBridge, .deriveEndpointResult,
        .deriveInfraredLimit, .deriveUltravioletLimit,
        .establishInterpolation,
        .interpretCompleteSolution]
    outputs := [.endpointResult, .interpolation, .completeSolution] }

def exactPotentialFlowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactPotentialFlow
    kind := .exactConstantFieldProjection
    dependsOn := [.exactFlow]
    steps :=
      [.selectDerivativeAnsatz, .expandAroundConstantField,
        .calculatePotentialHessian, .supplyPotentialProjectionCalculation,
        .deriveExactPotentialFlow]
    outputs := [.potentialFlow] }

def qualifiedTruncationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedTruncation
    kind := .qualifiedApproximation
    dependsOn := [.exactPotentialFlow]
    steps :=
      [.selectUsefulTruncation, .supplyApproximateReductionCalculation,
        .reduceToApproximateFlow,
        .stateZeroAnomalousExpectation, .retainPriorEvidence,
        .supplySystematicCorrectionBridge, .retainSystematicCorrections,
        .retainOpenErrorControl,
        .deriveQualifiedTruncation]
    outputs := [.truncationAssessment] }

def groundedScopedConclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .groundedScopedConclusion
    kind := .groundedScopedAssessment
    dependsOn :=
      [.exactFlow, .endpointInterpolation, .exactPotentialFlow,
        .qualifiedTruncation]
    steps :=
      [.retainSharperZeroModeScope, .retainSofterZeroModeScope,
        .selectNaturalRegulator, .retainCorrespondenceScope,
        .stateModelRealizationBridge, .stateGrounding,
        .deriveGroundedScopedConclusion]
    outputs := [.scopedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [exactFlowRoute, endpointInterpolationRoute, exactPotentialFlowRoute,
    qualifiedTruncationRoute, groundedScopedConclusionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Wetterich's 1993 exact effective-action flow and qualified truncation"
    sources :=
      [originalPaper
        "complete original 1993 article, author-uploaded as arXiv:1710.05815"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    exactFlowRoute.dependsOn = [] ∧
      endpointInterpolationRoute.dependsOn = [.exactFlow] ∧
      exactPotentialFlowRoute.dependsOn = [.exactFlow] ∧
      qualifiedTruncationRoute.dependsOn = [.exactPotentialFlow] ∧
      groundedScopedConclusionRoute.dependsOn =
        [.exactFlow, .endpointInterpolation, .exactPotentialFlow,
          .qualifiedTruncation] := by
  native_decide

theorem exact_flow_source_inputs_are_independent_hypotheses :
    argument.stepRule? .addCutoffTerm =
        some ([], .cutoffTerm) ∧
      argument.stepRule? .defineGeneratingFunctional =
        some ([], .generatingFunctional) ∧
      argument.stepRule? .defineAverageField =
        some ([], .averageField) ∧
      argument.stepRule? .defineConnectedPropagator =
        some ([], .connectedPropagator) ∧
      argument.stepRule? .defineModifiedLegendreTransform =
        some ([], .legendreTransform) ∧
      argument.stepRule? .deriveInverseIdentity =
        some ([], .inverseIdentity) ∧
      argument.stepRule? .calculateScaleDerivative =
        some ([], .scaleDerivative) ∧
      argument.stepRule? .supplyExactFlowCalculation =
        some ([], .exactFlowCalculation) := by
  native_decide

theorem endpoint_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateRegulatorPositivity =
        some ([], .regulatorPositivity) ∧
      argument.stepRule? .imposeInfraredCondition =
        some ([], .infraredCondition) ∧
      argument.stepRule? .imposeUltravioletCondition =
        some ([], .ultravioletCondition) ∧
      argument.stepRule? .retainUltravioletInitialValue =
        some ([], .ultravioletInitial) ∧
      argument.stepRule? .establishShellLocalization =
        some ([], .shellSupport) ∧
      argument.stepRule? .supplyInfraredEndpointCalculation =
        some ([], .infraredEndpointCalculation) ∧
      argument.stepRule? .supplyUltravioletEndpointCalculation =
        some ([], .ultravioletEndpointCalculation) ∧
      argument.stepRule? .supplyInterpolationBridge =
        some ([], .interpolationBridge) ∧
      argument.stepRule? .supplyCompleteSolutionBridge =
        some ([], .completeSolutionBridge) := by
  native_decide

theorem potential_and_truncation_source_inputs_are_independent_hypotheses :
    argument.stepRule? .selectDerivativeAnsatz =
        some ([], .derivativeAnsatz) ∧
      argument.stepRule? .expandAroundConstantField =
        some ([], .constantExpansion) ∧
      argument.stepRule? .calculatePotentialHessian =
        some ([], .hessian) ∧
      argument.stepRule? .supplyPotentialProjectionCalculation =
        some ([], .potentialProjectionCalculation) ∧
      argument.stepRule? .selectUsefulTruncation =
        some ([], .truncationSetup) ∧
      argument.stepRule? .supplyApproximateReductionCalculation =
        some ([], .approximateReductionCalculation) ∧
      argument.stepRule? .stateZeroAnomalousExpectation =
        some ([], .anomalousExpectation) ∧
      argument.stepRule? .retainPriorEvidence =
        some ([], .priorEvidence) ∧
      argument.stepRule? .supplySystematicCorrectionBridge =
        some ([], .systematicCorrectionBridge) ∧
      argument.stepRule? .retainOpenErrorControl =
        some ([], .errorControlScope) := by
  native_decide

theorem scope_and_grounding_source_inputs_are_independent_hypotheses :
    argument.stepRule? .retainSharperZeroModeScope =
        some ([], .sharperScope) ∧
      argument.stepRule? .retainSofterZeroModeScope =
        some ([], .softerScope) ∧
      argument.stepRule? .selectNaturalRegulator =
        some ([], .naturalChoice) ∧
      argument.stepRule? .retainCorrespondenceScope =
        some ([], .correspondenceScope) ∧
      argument.stepRule? .stateModelRealizationBridge =
        some ([], .realization) ∧
      argument.stepRule? .stateGrounding =
        some ([], .grounding) := by
  native_decide

theorem exact_and_endpoint_result_steps_apply_exact_inputs :
    argument.stepRule? .retainExactFlowFormula =
        some ([.cutoffTerm, .generatingFunctional, .averageField,
          .connectedPropagator, .legendreTransform, .inverseIdentity,
          .scaleDerivative, .exactFlowCalculation], .exactFlowFormula) ∧
      argument.stepRule? .deriveExactFlow =
        some ([.cutoffTerm, .generatingFunctional, .averageField,
          .connectedPropagator, .legendreTransform, .inverseIdentity,
          .scaleDerivative, .exactFlowCalculation], .exactFlow) ∧
      argument.stepRule? .deriveEndpointResult =
        some ([.exactFlow, .regulatorPositivity, .infraredCondition,
          .ultravioletCondition, .ultravioletInitial, .shellSupport,
          .infraredEndpointCalculation, .ultravioletEndpointCalculation,
          .interpolationBridge, .completeSolutionBridge],
          .endpointResult) := by
  native_decide

theorem exact_flow_route_exposes_equation_two_formula :
    argument.stepRule? .retainExactFlowFormula =
        some ([.cutoffTerm, .generatingFunctional, .averageField,
          .connectedPropagator, .legendreTransform, .inverseIdentity,
          .scaleDerivative, .exactFlowCalculation], .exactFlowFormula) ∧
      exactFlowRoute.outputs = [.exactFlowFormula, .exactFlow] := by
  decide

theorem endpoint_output_steps_project_exact_endpoint_result :
    argument.stepRule? .deriveInfraredLimit =
        some ([.endpointResult], .infraredLimit) ∧
      argument.stepRule? .deriveUltravioletLimit =
        some ([.endpointResult], .ultravioletLimit) ∧
      argument.stepRule? .establishInterpolation =
        some ([.endpointResult], .interpolation) ∧
      argument.stepRule? .interpretCompleteSolution =
        some ([.endpointResult], .completeSolution) := by
  native_decide

theorem potential_and_truncation_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveExactPotentialFlow =
        some ([.exactFlow, .derivativeAnsatz, .constantExpansion,
          .hessian, .potentialProjectionCalculation],
          .potentialFlow) ∧
      argument.stepRule? .reduceToApproximateFlow =
        some ([.potentialFlow, .truncationSetup,
          .approximateReductionCalculation], .approximateFlow) ∧
      argument.stepRule? .retainSystematicCorrections =
        some ([.potentialFlow, .approximateFlow,
          .systematicCorrectionBridge], .corrections) ∧
      argument.stepRule? .deriveQualifiedTruncation =
        some ([.potentialFlow, .truncationSetup,
          .approximateReductionCalculation, .approximateFlow,
          .anomalousExpectation, .priorEvidence,
          .systematicCorrectionBridge, .corrections,
          .errorControlScope], .truncationAssessment) := by
  native_decide

theorem grounded_result_applies_exact_technical_scope_and_grounding_inputs :
    argument.stepRule? .deriveGroundedScopedConclusion =
      some ([.exactFlow, .endpointResult, .potentialFlow,
        .truncationAssessment, .sharperScope, .softerScope,
        .naturalChoice, .correspondenceScope, .realization,
        .grounding], .scopedConclusion) := by
  native_decide

theorem exact_flow_retains_paper_derivation :
    argument.ClaimReliesOnJustification
      .exactFlow .paperDerivation := by
  native_decide

theorem qualified_truncation_retains_expectation_and_open_control :
    argument.ClaimReliesOnJustification
        .truncationAssessment .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .truncationAssessment .openObligation := by
  native_decide

theorem scoped_conclusion_retains_approximation_and_open_scope :
    argument.ClaimReliesOnJustification
        .scopedConclusion .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .scopedConclusion .openObligation := by
  native_decide

end PhysicsLogic.Papers.Wetterich1993
