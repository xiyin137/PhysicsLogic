import PhysicsLogic.Logic.Route

/-!
# Noether 1918 Source Map

This auxiliary module records provenance and paper order for the original
article. It does not replace the proposition-valued formalization in
`PhysicsLogic.Papers.Noether1918`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918

open PhysicsLogic.Logic

inductive Atom where
  | finiteForwardConditions
  | invarianceVariationCalculation
  | finiteCoefficientCalculation
  | finiteDivergenceRelations

  | infiniteParameterForwardConditions
  | infiniteParameterVariationCalculation
  | infiniteParameterCoefficientCalculation
  | infiniteParameterDivergenceRelationFamily

  | infiniteParameterConverseRelations
  | infiniteParameterRelationsIntegrate
  | infiniteParameterReconstructionAdmissible
  | infiniteParameterConverseCalculation
  | infiniteParameterInvariantGroupReconstructed

  | finiteConverseRelations
  | finiteRelationsIntegrate
  | finiteReconstructionAdmissible
  | finiteConverseCalculation
  | finiteInvariantGroupReconstructed

  | infiniteForwardConditions
  | infiniteVariationCalculation
  | arbitraryFunctionCalculation
  | eulerLagrangeIdentities

  | converseEulerLagrangeIdentities
  | infiniteIdentitiesIntegrate
  | infiniteReconstructionAdmissible
  | infiniteConverseCalculation
  | infiniteInvariantGroupReconstructed

  | finiteOnShellReduction
  | selectedHistoryOnShell
  | onShellDivergenceEquations
  | fieldEquationIdentification
  | finiteFieldEquationBalanceReduction
  | fieldEquationCurrentBalance
  | multidimensionalProblem
  | multidimensionalConservationInterpretation
  | finiteConservationLaws
  | oneDimensionalProblem
  | oneDimensionalReduction
  | firstIntegrals
  | remainingEulerLagrangeEquationsForInfinite
  | infiniteDependentEquationReduction
  | dependentEulerLagrangeEquations

  | mixedGroupSetup
  | mixedSeparationCalculation
  | mixedRelationsIdentitiesAndIndependence

  | finiteImproperCriterionSetup
  | infiniteExtensionImproperCalculation
  | improperReconstructionCalculation
  | improperIffInfiniteExtension
  | translationSetup
  | translationEnergyIdentification
  | energyImproperIffInfiniteExtension
  | noInfiniteExtension
  | properEnergyRelations

  | philosophyMultidimensionalScope
  | philosophyOnShellReduction
  | philosophyConservationInterpretation
  | selectedPhilosophyNoetherBridge
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteConditions
  | finiteVariation
  | finiteCoefficient
  | finiteRelations

  | infiniteParameterConditions
  | infiniteParameterVariation
  | infiniteParameterCoefficient
  | infiniteParameterRelations

  | converseInfiniteParameterRelations
  | infiniteParameterIntegration
  | infiniteParameterAdmissibility
  | infiniteParameterConverse
  | reconstructedInfiniteParameterGroup

  | converseFiniteRelations
  | finiteIntegration
  | finiteAdmissibility
  | finiteConverse
  | reconstructedFiniteGroup

  | infiniteConditions
  | infiniteVariation
  | arbitraryFunctionCalculation
  | differentialIdentities

  | converseDifferentialIdentities
  | infiniteIntegration
  | infiniteAdmissibility
  | infiniteConverse
  | reconstructedInfiniteGroup

  | finiteOnShellBridge
  | selectedOnShellHistory
  | divergenceEquations
  | selectedFieldEquationIdentification
  | finiteFieldEquationBalanceBridge
  | fieldEquationBalance
  | multidimensional
  | multidimensionalInterpretation
  | conservationLaws
  | oneDimensional
  | firstIntegralBridge
  | firstIntegrals
  | selectedRemainingEquationsForInfinite
  | infiniteDependentEquationBridge
  | dependentEquations

  | mixedSetup
  | mixedCalculation
  | mixedIndependentConsequences

  | improperCriterionSetup
  | extensionToImproper
  | improperToExtension
  | improperCriterion
  | translationPremises
  | energyIdentification
  | energyCriterion
  | absenceOfExtension
  | properEnergy

  | bridgeMultidimensional
  | bridgeOnShell
  | bridgeConservationInterpretation
  | philosophyBridge
deriving DecidableEq, Repr

inductive StepId where
  | stateFiniteConditions
  | stateFiniteVariationCalculation
  | stateFiniteCoefficientCalculation
  | deriveFiniteRelations

  | stateInfiniteParameterConditions
  | stateInfiniteParameterVariationCalculation
  | stateInfiniteParameterCoefficientCalculation
  | deriveInfiniteParameterRelations

  | assumeInfiniteParameterRelationsForConverse
  | stateInfiniteParameterIntegration
  | stateInfiniteParameterAdmissibility
  | stateInfiniteParameterConverseCalculation
  | reconstructInfiniteParameterGroup

  | assumeFiniteRelationsForConverse
  | stateFiniteIntegration
  | stateFiniteAdmissibility
  | stateFiniteConverseCalculation
  | reconstructFiniteGroup

  | stateInfiniteConditions
  | stateInfiniteVariationCalculation
  | stateArbitraryFunctionCalculation
  | deriveDifferentialIdentities

  | assumeIdentitiesForConverse
  | stateInfiniteIntegration
  | stateInfiniteAdmissibility
  | stateInfiniteConverseCalculation
  | reconstructInfiniteGroup

  | stateFiniteOnShellReduction
  | putHistoryOnShell
  | deriveDivergenceEquations
  | identifyEulerExpressionsWithFieldEquations
  | stateFiniteFieldEquationBalanceReduction
  | deriveFieldEquationBalance
  | specializeMultipleDimensions
  | stateMultidimensionalInterpretation
  | deriveConservationLaws
  | specializeOneDimension
  | stateFirstIntegralReduction
  | deriveFirstIntegrals
  | stateRemainingEquationsForInfinite
  | stateInfiniteDependentEquationReduction
  | deriveDependentEquations

  | stateMixedSetup
  | stateMixedCalculation
  | separateMixedIndependentConsequences

  | stateImproperCriterionSetup
  | stateExtensionImproperCalculation
  | stateImproperReconstructionCalculation
  | deriveImproperCriterion
  | stateTranslationPremises
  | identifyEnergyRelations
  | deriveEnergyCriterion
  | excludeInfiniteExtension
  | deriveProperEnergyRelations

  | stateBridgeMultidimensionalScope
  | stateBridgeOnShellReduction
  | stateBridgeConservationInterpretation
  | realizePhilosophyBridge
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work := "E. Noether, Invariante Variationsprobleme (1918)"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (locator : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString page ++ ", " ++ locator)
    relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .finiteConditions
      formula := .atom .finiteForwardConditions
      role := .setupPremise
      sources :=
        [journalPage 236 "regularity and finite continuous group definitions"
          .directStatement,
         journalPage 237 "invariant integral, equation (1)"
          .directStatement] },
    { id := .finiteVariation
      formula := .atom .invarianceVariationCalculation
      role := .intermediate
      sources :=
        [journalPage 237 "first variation, equations (2)-(3)"
          .directStatement,
         journalPage 241 "invariance identity, equations (7)-(12)"
          .directStatement] },
    { id := .finiteCoefficient
      formula := .atom .finiteCoefficientCalculation
      role := .intermediate
      sources :=
        [journalPage 242
          "coefficient separation retaining Sigma psi_i delta u_i^(lambda) = Div B^(lambda), equation (13)"
          .directStatement] },
    { id := .finiteRelations
      formula := .atom .finiteDivergenceRelations
      role := .mainConclusion
      sources :=
        [journalPage 238 "statement of theorem I" .directStatement,
         journalPage 241 "corrected field variation (9) and the same current B = A - f delta x in (12)"
          .directStatement,
         journalPage 242 "rho independent divergence relations, equation (13)"
          .directStatement] },

    { id := .infiniteParameterConditions
      formula := .atom .infiniteParameterForwardConditions
      role := .setupPremise
      sources :=
        [journalPage 236
          "intermediate group with infinitely many parameters but no arbitrary functions"
          .directStatement] },
    { id := .infiniteParameterVariation
      formula := .atom .infiniteParameterVariationCalculation
      role := .intermediate
      sources :=
        [journalPage 241 "invariance identity, equations (7)-(12)"
          .directStatement] },
    { id := .infiniteParameterCoefficient
      formula := .atom .infiniteParameterCoefficientCalculation
      role := .intermediate
      sources :=
        [journalPage 242
          "coefficient extraction extended to the infinitely-many-parameter limit"
          .directStatement] },
    { id := .infiniteParameterRelations
      formula := .atom .infiniteParameterDivergenceRelationFamily
      role := .mainConclusion
      sources :=
        [journalPage 239
          "theorem I remains valid in the limit of infinitely many parameters"
          .directStatement,
         journalPage 242
          "the coefficient argument remains valid in that limit"
          .directStatement] },

    { id := .converseInfiniteParameterRelations
      formula := .atom .infiniteParameterConverseRelations
      role := .setupPremise
      sources :=
        [journalPage 239
          "theorem I, including its converse, remains valid in the infinite-parameter limit"
          .directStatement] },
    { id := .infiniteParameterIntegration
      formula := .atom .infiniteParameterRelationsIntegrate
      role := .setupPremise
      sources :=
        [journalPage 244
          "integration of theorem-I infinitesimal transformations"
          .directStatement] },
    { id := .infiniteParameterAdmissibility
      formula := .atom .infiniteParameterReconstructionAdmissible
      role := .setupPremise
      sources :=
        [journalPage 244
          "theorem-I reconstruction qualifications"
          .directStatement] },
    { id := .infiniteParameterConverse
      formula := .atom .infiniteParameterConverseCalculation
      role := .intermediate
      sources :=
        [journalPage 239
          "converse retained in the infinite-parameter limiting clause"
          .directStatement,
         journalPage 244 "reverse theorem-I variational identities"
          .directStatement] },
    { id := .reconstructedInfiniteParameterGroup
      formula := .atom .infiniteParameterInvariantGroupReconstructed
      role := .mainConclusion
      sources :=
        [journalPage 239
          "theorem I remains valid in the limit of infinitely many parameters"
          .directStatement] },

    { id := .converseFiniteRelations
      formula := .atom .finiteConverseRelations
      role := .setupPremise
      sources :=
        [journalPage 244 "start from the divergence relations (13)"
          .directStatement] },
    { id := .finiteIntegration
      formula := .atom .finiteRelationsIntegrate
      role := .setupPremise
      sources :=
        [journalPage 244 "integration of the simultaneous system (17)"
          .directStatement] },
    { id := .finiteAdmissibility
      formula := .atom .finiteReconstructionAdmissible
      role := .setupPremise
      sources :=
        [journalPage 244
          "qualification concerning derivatives and trivial transformations"
          .directStatement] },
    { id := .finiteConverse
      formula := .atom .finiteConverseCalculation
      role := .intermediate
      sources :=
        [journalPage 244 "reverse equations (13), (12), and (11)"
          .directStatement] },
    { id := .reconstructedFiniteGroup
      formula := .atom .finiteInvariantGroupReconstructed
      role := .mainConclusion
      sources :=
        [journalPage 238 "converse clause of theorem I" .directStatement,
         journalPage 244 "completion of the finite-group converse"
          .directStatement] },

    { id := .infiniteConditions
      formula := .atom .infiniteForwardConditions
      role := .setupPremise
      sources :=
        [journalPage 236
          "group depending on arbitrary functions and their derivatives"
          .directStatement,
         journalPage 239 "statement of theorem II" .directStatement] },
    { id := .infiniteVariation
      formula := .atom .infiniteVariationCalculation
      role := .intermediate
      sources :=
        [journalPage 241 "infinitesimal invariance identity (12)"
          .directStatement] },
    { id := .arbitraryFunctionCalculation
      formula := .atom .arbitraryFunctionCalculation
      role := .intermediate
      sources :=
        [journalPage 243
          "integration by parts retaining the alternating arbitrary-function weighting and Div(B-Gamma), equation (15)"
          .directStatement,
         journalPage 243 "fundamental-lemma argument" .directStatement] },
    { id := .differentialIdentities
      formula := .atom .eulerLagrangeIdentities
      role := .mainConclusion
      sources :=
        [journalPage 239 "statement of theorem II" .directStatement,
         journalPage 243
          "rho vanishing alternating identities through derivative order sigma, equation (16)"
          .directStatement] },

    { id := .converseDifferentialIdentities
      formula := .atom .converseEulerLagrangeIdentities
      role := .setupPremise
      sources :=
        [journalPage 247 "start from identities (16)" .directStatement] },
    { id := .infiniteIntegration
      formula := .atom .infiniteIdentitiesIntegrate
      role := .setupPremise
      sources :=
        [journalPage 247
          "reconstruct arbitrary-function infinitesimal transformations"
          .directStatement] },
    { id := .infiniteAdmissibility
      formula := .atom .infiniteReconstructionAdmissible
      role := .setupPremise
      sources :=
        [journalPage 247
          "qualification concerning derivative-dependent transformations"
          .directStatement] },
    { id := .infiniteConverse
      formula := .atom .infiniteConverseCalculation
      role := .intermediate
      sources :=
        [journalPage 247 "reverse equation (14) and finite-converse steps"
          .directStatement] },
    { id := .reconstructedInfiniteGroup
      formula := .atom .infiniteInvariantGroupReconstructed
      role := .mainConclusion
      sources :=
        [journalPage 239 "converse clause of theorem II" .directStatement,
         journalPage 247 "infinite-group reconstruction"
          .directStatement] },

    { id := .finiteOnShellBridge
      formula := .atom .finiteOnShellReduction
      role := .intermediate
      sources :=
        [journalPage 236 "regularity of the selected variational functions" .directStatement,
         journalPage 245 "regular specialization to zero Euler expressions; current cancellation is derived"
          .directStatement] },
    { id := .selectedOnShellHistory
      formula := .atom .selectedHistoryOnShell
      role := .setupPremise
      sources :=
        [journalPage 239 "pass to the associated variational problem"
          .directStatement] },
    { id := .divergenceEquations
      formula := .atom .onShellDivergenceEquations
      role := .mainConclusion
      sources :=
        [journalPage 245 "equations Div B^(i) = 0 after imposing psi_i = 0"
          .directStatement] },
    { id := .selectedFieldEquationIdentification
      formula := .atom .fieldEquationIdentification
      role := .setupPremise
      sources :=
        [journalPage 245
          "footnote 1 identifies the Euler expressions with field equations T_i"
          .directStatement] },
    { id := .finiteFieldEquationBalanceBridge
      formula := .atom .finiteFieldEquationBalanceReduction
      role := .intermediate
      sources :=
        [journalPage 245
          "regular specialization of the same current before the field-equation substitution"
          .directStatement] },
    { id := .fieldEquationBalance
      formula := .atom .fieldEquationCurrentBalance
      role := .mainConclusion
      sources :=
        [journalPage 245
          "footnote 1 gives Div B = sum T_i delta u_i before the on-shell specialization"
          .directStatement] },
    { id := .multidimensional
      formula := .atom .multidimensionalProblem
      role := .setupPremise
      sources :=
        [journalPage 239 "specialization to several independent variables"
          .directStatement] },
    { id := .multidimensionalInterpretation
      formula := .atom .multidimensionalConservationInterpretation
      role := .intermediate
      sources :=
        [journalPage 239
          "multidimensional divergence equations are called conservation laws"
          .directStatement] },
    { id := .conservationLaws
      formula := .atom .finiteConservationLaws
      role := .mainConclusion
      sources :=
        [journalPage 239
          "multidimensional divergence equations as conservation laws"
          .directStatement] },
    { id := .oneDimensional
      formula := .atom .oneDimensionalProblem
      role := .setupPremise
      sources :=
        [journalPage 239 "one-dimensional specialization"
          .directStatement] },
    { id := .firstIntegralBridge
      formula := .atom .oneDimensionalReduction
      role := .intermediate
      sources :=
        [journalPage 245
          "connected open history domain for passage from zero total derivative to a single constant"
          .reconstructedStep] },
    { id := .firstIntegrals
      formula := .atom .firstIntegrals
      role := .mainConclusion
      sources :=
        [journalPage 239
          "rho first integrals whose nonlinear dependencies may remain"
          .directStatement,
         journalPage 245 "B equals constants" .directStatement] },
    { id := .selectedRemainingEquationsForInfinite
      formula := .atom .remainingEulerLagrangeEquationsForInfinite
      role := .setupPremise
      sources :=
        [journalPage 239
          "assume the remaining Euler-Lagrange equations"
          .directStatement] },
    { id := .infiniteDependentEquationBridge
      formula := .atom .infiniteDependentEquationReduction
      role := .intermediate
      sources :=
        [journalPage 239
          "explicit reconstruction and kernel-removal conditions for selected equation dependence"
          .reconstructedStep] },
    { id := .dependentEquations
      formula := .atom .dependentEulerLagrangeEquations
      role := .mainConclusion
      sources :=
        [journalPage 239
          "rho Euler-Lagrange equations follow from the others"
          .directStatement] },

    { id := .mixedSetup
      formula := .atom .mixedGroupSetup
      role := .setupPremise
      sources :=
        [journalPage 236 "definition of mixed group" .directStatement] },
    { id := .mixedCalculation
      formula := .atom .mixedSeparationCalculation
      role := .intermediate
      sources :=
        [journalPage 243
          "set parameters and arbitrary functions separately to zero"
          .directStatement] },
    { id := .mixedIndependentConsequences
      formula := .atom .mixedRelationsIdentitiesAndIndependence
      role := .mainConclusion
      sources :=
        [journalPage 239
          "mixed groups give identities and divergence relations independent of them"
          .directStatement,
         journalPage 250 "converse mixed-group correspondence"
          .directStatement] },

    { id := .improperCriterionSetup
      formula := .atom .finiteImproperCriterionSetup
      role := .setupPremise
      sources :=
        [journalPage 254
          "finite invariant subgroup with rho divergence relations"
          .directStatement] },
    { id := .extensionToImproper
      formula := .atom .infiniteExtensionImproperCalculation
      role := .intermediate
      sources :=
        [journalPage 254
          "currents are built from Euler expressions and derivatives plus identically divergence-free terms"
          .directStatement] },
    { id := .improperToExtension
      formula := .atom .improperReconstructionCalculation
      role := .intermediate
      sources :=
        [journalPage 254
          "improper relations reconstruct an infinite invariant group"
          .directStatement] },
    { id := .improperCriterion
      formula := .atom .improperIffInfiniteExtension
      role := .mainConclusion
      sources :=
        [journalPage 254
          "improper iff finite group is subgroup of an infinite invariant group"
          .directStatement] },
    { id := .translationPremises
      formula := .atom .translationSetup
      role := .setupPremise
      sources :=
        [journalPage 255 "translation group and x-independent integrand"
          .directStatement] },
    { id := .energyIdentification
      formula := .atom .translationEnergyIdentification
      role := .intermediate
      sources :=
        [journalPage 255
          "translation divergence relations identified as energy relations"
          .directStatement] },
    { id := .energyCriterion
      formula := .atom .energyImproperIffInfiniteExtension
      role := .mainConclusion
      sources :=
        [journalPage 255 "specialized Hilbert energy criterion"
          .directStatement] },
    { id := .absenceOfExtension
      formula := .atom .noInfiniteExtension
      role := .setupPremise
      sources :=
        [journalPage 255
          "classical mechanics and old relativity have no such infinite groups"
          .directStatement] },
    { id := .properEnergy
      formula := .atom .properEnergyRelations
      role := .mainConclusion
      sources :=
        [journalPage 255
          "classical-mechanical and old-relativity energy laws are proper"
          .directStatement] },

    { id := .bridgeMultidimensional
      formula := .atom .philosophyMultidimensionalScope
      role := .setupPremise
      sources :=
        [journalPage 239 "multidimensional conservation-law scope"
          .normalizedStatement] },
    { id := .bridgeOnShell
      formula := .atom .philosophyOnShellReduction
      role := .intermediate
      sources :=
        [journalPage 245 "on-shell divergence equations"
          .normalizedStatement] },
    { id := .bridgeConservationInterpretation
      formula := .atom .philosophyConservationInterpretation
      role := .intermediate
      sources :=
        [journalPage 239 "multidimensional conservation-law interpretation"
          .normalizedStatement] },
    { id := .philosophyBridge
      formula := .atom .selectedPhilosophyNoetherBridge
      role := .mainConclusion
      sources :=
        [journalPage 238 "theorem I" .normalizedStatement,
         journalPage 239 "conservation-law interpretation"
          .normalizedStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateFiniteConditions, premises := [],
      conclusion := .finiteConditions, inference := .introduce,
      justification := .definition },
    { id := .stateFiniteVariationCalculation, premises := [],
      conclusion := .finiteVariation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateFiniteCoefficientCalculation, premises := [],
      conclusion := .finiteCoefficient, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFiniteRelations,
      premises := [.finiteConditions, .finiteVariation, .finiteCoefficient],
      conclusion := .finiteRelations, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInfiniteParameterConditions, premises := [],
      conclusion := .infiniteParameterConditions, inference := .introduce,
      justification := .definition },
    { id := .stateInfiniteParameterVariationCalculation, premises := [],
      conclusion := .infiniteParameterVariation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateInfiniteParameterCoefficientCalculation, premises := [],
      conclusion := .infiniteParameterCoefficient, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveInfiniteParameterRelations,
      premises :=
        [.infiniteParameterConditions, .infiniteParameterVariation,
          .infiniteParameterCoefficient],
      conclusion := .infiniteParameterRelations,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assumeInfiniteParameterRelationsForConverse, premises := [],
      conclusion := .converseInfiniteParameterRelations,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateInfiniteParameterIntegration, premises := [],
      conclusion := .infiniteParameterIntegration,
      inference := .introduce,
      justification := .importedResult },
    { id := .stateInfiniteParameterAdmissibility, premises := [],
      conclusion := .infiniteParameterAdmissibility,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateInfiniteParameterConverseCalculation, premises := [],
      conclusion := .infiniteParameterConverse,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .reconstructInfiniteParameterGroup,
      premises :=
        [.converseInfiniteParameterRelations,
          .infiniteParameterIntegration,
          .infiniteParameterAdmissibility,
          .infiniteParameterConverse],
      conclusion := .reconstructedInfiniteParameterGroup,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assumeFiniteRelationsForConverse, premises := [],
      conclusion := .converseFiniteRelations, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateFiniteIntegration, premises := [],
      conclusion := .finiteIntegration, inference := .introduce,
      justification := .importedResult },
    { id := .stateFiniteAdmissibility, premises := [],
      conclusion := .finiteAdmissibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateFiniteConverseCalculation, premises := [],
      conclusion := .finiteConverse, inference := .computation,
      justification := .deferredCalculation },
    { id := .reconstructFiniteGroup,
      premises :=
        [.converseFiniteRelations, .finiteIntegration,
          .finiteAdmissibility, .finiteConverse],
      conclusion := .reconstructedFiniteGroup,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInfiniteConditions, premises := [],
      conclusion := .infiniteConditions, inference := .introduce,
      justification := .definition },
    { id := .stateInfiniteVariationCalculation, premises := [],
      conclusion := .infiniteVariation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateArbitraryFunctionCalculation, premises := [],
      conclusion := .arbitraryFunctionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveDifferentialIdentities,
      premises :=
        [.infiniteConditions, .infiniteVariation,
          .arbitraryFunctionCalculation],
      conclusion := .differentialIdentities,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assumeIdentitiesForConverse, premises := [],
      conclusion := .converseDifferentialIdentities,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateInfiniteIntegration, premises := [],
      conclusion := .infiniteIntegration, inference := .introduce,
      justification := .importedResult },
    { id := .stateInfiniteAdmissibility, premises := [],
      conclusion := .infiniteAdmissibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateInfiniteConverseCalculation, premises := [],
      conclusion := .infiniteConverse, inference := .computation,
      justification := .deferredCalculation },
    { id := .reconstructInfiniteGroup,
      premises :=
        [.converseDifferentialIdentities, .infiniteIntegration,
          .infiniteAdmissibility, .infiniteConverse],
      conclusion := .reconstructedInfiniteGroup,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiniteOnShellReduction, premises := [],
      conclusion := .finiteOnShellBridge, inference := .computation,
      justification := .deferredCalculation },
    { id := .putHistoryOnShell, premises := [],
      conclusion := .selectedOnShellHistory, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveDivergenceEquations,
      premises :=
        [.finiteRelations, .finiteOnShellBridge,
          .selectedOnShellHistory],
      conclusion := .divergenceEquations,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .identifyEulerExpressionsWithFieldEquations, premises := [],
      conclusion := .selectedFieldEquationIdentification,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateFiniteFieldEquationBalanceReduction, premises := [],
      conclusion := .finiteFieldEquationBalanceBridge,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFieldEquationBalance,
      premises :=
        [.finiteRelations, .finiteFieldEquationBalanceBridge,
          .selectedFieldEquationIdentification],
      conclusion := .fieldEquationBalance,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .specializeMultipleDimensions, premises := [],
      conclusion := .multidimensional, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .stateMultidimensionalInterpretation, premises := [],
      conclusion := .multidimensionalInterpretation,
      inference := .transport,
      justification := .physicalPrinciple },
    { id := .deriveConservationLaws,
      premises :=
        [.divergenceEquations, .multidimensional,
          .multidimensionalInterpretation],
      conclusion := .conservationLaws,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .specializeOneDimension, premises := [],
      conclusion := .oneDimensional, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .stateFirstIntegralReduction, premises := [],
      conclusion := .firstIntegralBridge, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFirstIntegrals,
      premises :=
        [.divergenceEquations, .oneDimensional, .firstIntegralBridge],
      conclusion := .firstIntegrals,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRemainingEquationsForInfinite, premises := [],
      conclusion := .selectedRemainingEquationsForInfinite,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateInfiniteDependentEquationReduction, premises := [],
      conclusion := .infiniteDependentEquationBridge,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveDependentEquations,
      premises :=
        [.differentialIdentities, .selectedRemainingEquationsForInfinite,
          .infiniteDependentEquationBridge],
      conclusion := .dependentEquations,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMixedSetup, premises := [],
      conclusion := .mixedSetup, inference := .introduce,
      justification := .definition },
    { id := .stateMixedCalculation, premises := [],
      conclusion := .mixedCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .separateMixedIndependentConsequences,
      premises := [.mixedSetup, .mixedCalculation],
      conclusion := .mixedIndependentConsequences,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateImproperCriterionSetup, premises := [],
      conclusion := .improperCriterionSetup, inference := .introduce,
      justification := .definition },
    { id := .stateExtensionImproperCalculation, premises := [],
      conclusion := .extensionToImproper, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateImproperReconstructionCalculation, premises := [],
      conclusion := .improperToExtension, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveImproperCriterion,
      premises :=
        [.improperCriterionSetup, .extensionToImproper,
          .improperToExtension],
      conclusion := .improperCriterion,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateTranslationPremises, premises := [],
      conclusion := .translationPremises, inference := .introduce,
      justification := .definition },
    { id := .identifyEnergyRelations, premises := [],
      conclusion := .energyIdentification, inference := .transport,
      justification := .deferredCalculation },
    { id := .deriveEnergyCriterion,
      premises :=
        [.translationPremises, .energyIdentification,
          .extensionToImproper, .improperToExtension],
      conclusion := .energyCriterion,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .excludeInfiniteExtension, premises := [],
      conclusion := .absenceOfExtension, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveProperEnergyRelations,
      premises := [.energyCriterion, .absenceOfExtension],
      conclusion := .properEnergy,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBridgeMultidimensionalScope, premises := [],
      conclusion := .bridgeMultidimensional, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateBridgeOnShellReduction, premises := [],
      conclusion := .bridgeOnShell, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateBridgeConservationInterpretation, premises := [],
      conclusion := .bridgeConservationInterpretation,
      inference := .transport,
      justification := .physicalPrinciple },
    { id := .realizePhilosophyBridge,
      premises :=
        [.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
          .bridgeConservationInterpretation],
      conclusion := .philosophyBridge,
      inference := .logicalComposition,
      justification := .paperDerivation } ]

def stepSources : StepId → List SourceRef
  | .stateFiniteConditions =>
      [journalPage 236 "specialize to a finite continuous group"
        .reconstructedStep]
  | .stateFiniteVariationCalculation =>
      [journalPage 241 "derive equation (12)" .reconstructedStep]
  | .stateFiniteCoefficientCalculation =>
      [journalPage 242
        "separate essential parameters and retain the equation (13) pairing"
        .reconstructedStep]
  | .deriveFiniteRelations =>
      [journalPage 242 "obtain equation (13)" .reconstructedStep]
  | .stateInfiniteParameterConditions =>
      [journalPage 236
        "select the infinitely-many-parameter non-arbitrary-function case"
        .reconstructedStep]
  | .stateInfiniteParameterVariationCalculation =>
      [journalPage 241 "derive equation (12)" .reconstructedStep]
  | .stateInfiniteParameterCoefficientCalculation =>
      [journalPage 242
        "extend coefficient separation to infinitely many parameters"
        .reconstructedStep]
  | .deriveInfiniteParameterRelations =>
      [journalPage 242
        "obtain the infinite independent divergence-relation family"
        .reconstructedStep]
  | .assumeInfiniteParameterRelationsForConverse =>
      [journalPage 239
        "begin from theorem I's infinite-parameter divergence relations"
        .reconstructedStep]
  | .stateInfiniteParameterIntegration =>
      [journalPage 244
        "integrate the theorem-I infinitesimal transformations"
        .reconstructedStep]
  | .stateInfiniteParameterAdmissibility =>
      [journalPage 244
        "retain theorem-I reconstruction qualifications"
        .reconstructedStep]
  | .stateInfiniteParameterConverseCalculation =>
      [journalPage 244
        "reverse the theorem-I variational identities"
        .reconstructedStep]
  | .reconstructInfiniteParameterGroup =>
      [journalPage 239
        "retain the converse in the infinitely-many-parameter limit"
        .reconstructedStep]
  | .assumeFiniteRelationsForConverse =>
      [journalPage 244 "begin from equation (13)" .reconstructedStep]
  | .stateFiniteIntegration =>
      [journalPage 244 "integrate equation (17)" .reconstructedStep]
  | .stateFiniteAdmissibility =>
      [journalPage 244 "retain the stated reconstruction qualifications"
        .reconstructedStep]
  | .stateFiniteConverseCalculation =>
      [journalPage 244 "reverse the variational identities"
        .reconstructedStep]
  | .reconstructFiniteGroup =>
      [journalPage 244 "conclude finite-group invariance"
        .reconstructedStep]
  | .stateInfiniteConditions =>
      [journalPage 236 "specialize to arbitrary-function transformations"
        .reconstructedStep]
  | .stateInfiniteVariationCalculation =>
      [journalPage 241 "derive equation (12)" .reconstructedStep]
  | .stateArbitraryFunctionCalculation =>
      [journalPage 243
        "retain equations (15)-(16) through integration by parts and the fundamental lemma"
        .reconstructedStep]
  | .deriveDifferentialIdentities =>
      [journalPage 243
        "conclude rho vanishing alternating differential identities"
        .reconstructedStep]
  | .assumeIdentitiesForConverse =>
      [journalPage 247 "begin from equation (16)" .reconstructedStep]
  | .stateInfiniteIntegration =>
      [journalPage 247 "integrate infinitesimal transformations"
        .reconstructedStep]
  | .stateInfiniteAdmissibility =>
      [journalPage 247 "retain derivative qualifications"
        .reconstructedStep]
  | .stateInfiniteConverseCalculation =>
      [journalPage 247 "reverse equation (14)" .reconstructedStep]
  | .reconstructInfiniteGroup =>
      [journalPage 247 "conclude infinite-group invariance"
        .reconstructedStep]
  | .stateFiniteOnShellReduction =>
      [journalPage 245 "retain current regularity before substituting zero Euler expressions"
        .reconstructedStep]
  | .putHistoryOnShell =>
      [journalPage 239 "impose the variational equations"
        .reconstructedStep]
  | .deriveDivergenceEquations =>
      [journalPage 245 "obtain Div B^(i) = 0"
        .reconstructedStep]
  | .identifyEulerExpressionsWithFieldEquations =>
      [journalPage 245
        "footnote 1 identify Euler expressions with field equations"
        .reconstructedStep]
  | .stateFiniteFieldEquationBalanceReduction =>
      [journalPage 245
        "retain regularity for the sourceful specialization of equation (13)"
        .reconstructedStep]
  | .deriveFieldEquationBalance =>
      [journalPage 245
        "obtain Div B = sum T_i delta u_i before setting T_i to zero"
        .reconstructedStep]
  | .specializeMultipleDimensions =>
      [journalPage 239 "take several independent variables"
        .reconstructedStep]
  | .stateMultidimensionalInterpretation =>
      [journalPage 239
        "interpret multidimensional divergence equations as conservation laws"
        .reconstructedStep]
  | .deriveConservationLaws =>
      [journalPage 239 "conclude conservation laws" .reconstructedStep]
  | .specializeOneDimension =>
      [journalPage 239 "take one independent variable"
        .reconstructedStep]
  | .stateFirstIntegralReduction =>
      [journalPage 245 "specify a connected open one-dimensional history domain"
        .reconstructedStep]
  | .deriveFirstIntegrals =>
      [journalPage 245 "obtain B equals constants" .reconstructedStep]
  | .stateRemainingEquationsForInfinite =>
      [journalPage 239 "impose the remaining variational equations"
        .reconstructedStep]
  | .stateInfiniteDependentEquationReduction =>
      [journalPage 239 "reconstruct selected Euler expressions with explicit initial-data conditions"
        .reconstructedStep]
  | .deriveDependentEquations =>
      [journalPage 239 "infer dependent Euler-Lagrange equations"
        .reconstructedStep]
  | .stateMixedSetup =>
      [journalPage 236 "introduce a mixed group" .reconstructedStep]
  | .stateMixedCalculation =>
      [journalPage 243 "separate parameter and function parts"
        .reconstructedStep]
  | .separateMixedIndependentConsequences =>
      [journalPage 239
        "retain identities and divergence relations independent of them"
        .reconstructedStep]
  | .stateImproperCriterionSetup =>
      [journalPage 254 "fix the finite invariant subgroup and parameter count"
        .reconstructedStep]
  | .stateExtensionImproperCalculation =>
      [journalPage 254
        "derive the Euler-expression plus identically divergence-free current decomposition"
        .reconstructedStep]
  | .stateImproperReconstructionCalculation =>
      [journalPage 254 "reconstruct an infinite extension"
        .reconstructedStep]
  | .deriveImproperCriterion =>
      [journalPage 254 "combine the two directions" .reconstructedStep]
  | .stateTranslationPremises =>
      [journalPage 255 "specialize to translations" .reconstructedStep]
  | .identifyEnergyRelations =>
      [journalPage 255 "identify energy relations" .reconstructedStep]
  | .deriveEnergyCriterion =>
      [journalPage 255 "specialize the improper-relation criterion"
        .reconstructedStep]
  | .excludeInfiniteExtension =>
      [journalPage 255 "use absence of infinite groups"
        .reconstructedStep]
  | .deriveProperEnergyRelations =>
      [journalPage 255 "conclude proper energy laws"
        .reconstructedStep]
  | .stateBridgeMultidimensionalScope =>
      [journalPage 239 "retain the multidimensional scope"
        .reconstructedStep]
  | .stateBridgeOnShellReduction =>
      [journalPage 245 "supply the on-shell reduction"
        .reconstructedStep]
  | .stateBridgeConservationInterpretation =>
      [journalPage 239 "supply the multidimensional interpretation"
        .reconstructedStep]
  | .realizePhilosophyBridge =>
      [journalPage 239 "compose symmetry with conservation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | finiteForward
  | infiniteParameterForward
  | infiniteParameterConverse
  | finiteConverse
  | infiniteForward
  | infiniteConverse
  | finiteOnShellDivergence
  | finiteFieldEquationBalance
  | multidimensionalConservation
  | oneDimensionalFirstIntegrals
  | infiniteEquationDependence
  | mixedGroup
  | hilbertEnergy
  | philosophyBridge
deriving DecidableEq, Repr

inductive RouteKind where
  | theoremForward
  | theoremConverse
  | equationOfMotionConsequence
  | fieldEquationBalanceConsequence
  | mixedGroupSeparation
  | groupTheoreticEnergyCriterion
  | foundationAdapter
deriving DecidableEq, Repr

def finiteForwardRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteForward
    kind := .theoremForward
    dependsOn := []
    steps :=
      [.stateFiniteConditions, .stateFiniteVariationCalculation,
        .stateFiniteCoefficientCalculation, .deriveFiniteRelations]
    outputs := [.finiteRelations] }

def infiniteParameterForwardRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteParameterForward
    kind := .theoremForward
    dependsOn := []
    steps :=
      [.stateInfiniteParameterConditions,
        .stateInfiniteParameterVariationCalculation,
        .stateInfiniteParameterCoefficientCalculation,
        .deriveInfiniteParameterRelations]
    outputs := [.infiniteParameterRelations] }

def infiniteParameterConverseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteParameterConverse
    kind := .theoremConverse
    dependsOn := []
    steps :=
      [.assumeInfiniteParameterRelationsForConverse,
        .stateInfiniteParameterIntegration,
        .stateInfiniteParameterAdmissibility,
        .stateInfiniteParameterConverseCalculation,
        .reconstructInfiniteParameterGroup]
    outputs := [.reconstructedInfiniteParameterGroup] }

def finiteConverseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteConverse
    kind := .theoremConverse
    dependsOn := []
    steps :=
      [.assumeFiniteRelationsForConverse, .stateFiniteIntegration,
        .stateFiniteAdmissibility, .stateFiniteConverseCalculation,
        .reconstructFiniteGroup]
    outputs := [.reconstructedFiniteGroup] }

def infiniteForwardRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteForward
    kind := .theoremForward
    dependsOn := []
    steps :=
      [.stateInfiniteConditions, .stateInfiniteVariationCalculation,
        .stateArbitraryFunctionCalculation, .deriveDifferentialIdentities]
    outputs := [.differentialIdentities] }

def infiniteConverseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteConverse
    kind := .theoremConverse
    dependsOn := []
    steps :=
      [.assumeIdentitiesForConverse, .stateInfiniteIntegration,
        .stateInfiniteAdmissibility, .stateInfiniteConverseCalculation,
        .reconstructInfiniteGroup]
    outputs := [.reconstructedInfiniteGroup] }

def finiteOnShellDivergenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteOnShellDivergence
    kind := .equationOfMotionConsequence
    dependsOn := [.finiteForward]
    steps :=
      [.stateFiniteOnShellReduction, .putHistoryOnShell,
        .deriveDivergenceEquations]
    outputs := [.divergenceEquations] }

def finiteFieldEquationBalanceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteFieldEquationBalance
    kind := .fieldEquationBalanceConsequence
    dependsOn := [.finiteForward]
    steps :=
      [.identifyEulerExpressionsWithFieldEquations,
        .stateFiniteFieldEquationBalanceReduction,
        .deriveFieldEquationBalance]
    outputs := [.fieldEquationBalance] }

def multidimensionalConservationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .multidimensionalConservation
    kind := .equationOfMotionConsequence
    dependsOn := [.finiteOnShellDivergence]
    steps :=
      [.specializeMultipleDimensions,
        .stateMultidimensionalInterpretation, .deriveConservationLaws]
    outputs := [.conservationLaws] }

def oneDimensionalFirstIntegralsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneDimensionalFirstIntegrals
    kind := .equationOfMotionConsequence
    dependsOn := [.finiteOnShellDivergence]
    steps :=
      [.specializeOneDimension, .stateFirstIntegralReduction,
        .deriveFirstIntegrals]
    outputs := [.firstIntegrals] }

def infiniteEquationDependenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infiniteEquationDependence
    kind := .equationOfMotionConsequence
    dependsOn := [.infiniteForward]
    steps :=
      [.stateRemainingEquationsForInfinite,
        .stateInfiniteDependentEquationReduction, .deriveDependentEquations]
    outputs := [.dependentEquations] }

def mixedGroupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mixedGroup
    kind := .mixedGroupSeparation
    dependsOn := []
    steps :=
      [.stateMixedSetup, .stateMixedCalculation,
        .separateMixedIndependentConsequences]
    outputs := [.mixedIndependentConsequences] }

def hilbertEnergyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hilbertEnergy
    kind := .groupTheoreticEnergyCriterion
    dependsOn := []
    steps :=
      [.stateImproperCriterionSetup,
        .stateExtensionImproperCalculation,
        .stateImproperReconstructionCalculation,
        .deriveImproperCriterion, .stateTranslationPremises,
        .identifyEnergyRelations, .deriveEnergyCriterion,
        .excludeInfiniteExtension, .deriveProperEnergyRelations]
    outputs := [.improperCriterion, .energyCriterion, .properEnergy] }

def philosophyBridgeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .philosophyBridge
    kind := .foundationAdapter
    dependsOn := [.finiteForward]
    steps :=
      [.stateBridgeMultidimensionalScope, .stateBridgeOnShellReduction,
        .stateBridgeConservationInterpretation,
        .realizePhilosophyBridge]
    outputs := [.philosophyBridge] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteForwardRoute, infiniteParameterForwardRoute,
    infiniteParameterConverseRoute, finiteConverseRoute,
    infiniteForwardRoute, infiniteConverseRoute,
    finiteOnShellDivergenceRoute, finiteFieldEquationBalanceRoute,
    multidimensionalConservationRoute,
    oneDimensionalFirstIntegralsRoute, infiniteEquationDependenceRoute,
    mixedGroupRoute,
    hilbertEnergyRoute, philosophyBridgeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Noether's invariant variational problems (1918)"
    sources :=
      [originalPaper "complete original article, journal pp. 235-257"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .finiteRelations }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    finiteForwardRoute.dependsOn = [] ∧
      infiniteParameterForwardRoute.dependsOn = [] ∧
      infiniteParameterConverseRoute.dependsOn = [] ∧
      finiteConverseRoute.dependsOn = [] ∧
      infiniteForwardRoute.dependsOn = [] ∧
      infiniteConverseRoute.dependsOn = [] ∧
      finiteOnShellDivergenceRoute.dependsOn = [.finiteForward] ∧
      finiteFieldEquationBalanceRoute.dependsOn = [.finiteForward] ∧
      multidimensionalConservationRoute.dependsOn =
        [.finiteOnShellDivergence] ∧
      oneDimensionalFirstIntegralsRoute.dependsOn =
        [.finiteOnShellDivergence] ∧
      infiniteEquationDependenceRoute.dependsOn = [.infiniteForward] ∧
      mixedGroupRoute.dependsOn = [] ∧
      hilbertEnergyRoute.dependsOn = [] ∧
      philosophyBridgeRoute.dependsOn = [.finiteForward] := by
  decide

theorem forward_and_converse_inputs_are_premise_free :
    argument.stepRule? .stateFiniteConditions =
        some ([], .finiteConditions) ∧
      argument.stepRule? .stateFiniteVariationCalculation =
        some ([], .finiteVariation) ∧
      argument.stepRule? .stateFiniteCoefficientCalculation =
        some ([], .finiteCoefficient) ∧
      argument.stepRule? .stateInfiniteParameterConditions =
        some ([], .infiniteParameterConditions) ∧
      argument.stepRule? .stateInfiniteParameterVariationCalculation =
        some ([], .infiniteParameterVariation) ∧
      argument.stepRule? .stateInfiniteParameterCoefficientCalculation =
        some ([], .infiniteParameterCoefficient) ∧
      argument.stepRule? .assumeInfiniteParameterRelationsForConverse =
        some ([], .converseInfiniteParameterRelations) ∧
      argument.stepRule? .stateInfiniteParameterIntegration =
        some ([], .infiniteParameterIntegration) ∧
      argument.stepRule? .stateInfiniteParameterAdmissibility =
        some ([], .infiniteParameterAdmissibility) ∧
      argument.stepRule? .stateInfiniteParameterConverseCalculation =
        some ([], .infiniteParameterConverse) ∧
      argument.stepRule? .assumeFiniteRelationsForConverse =
        some ([], .converseFiniteRelations) ∧
      argument.stepRule? .stateFiniteIntegration =
        some ([], .finiteIntegration) ∧
      argument.stepRule? .stateFiniteAdmissibility =
        some ([], .finiteAdmissibility) ∧
      argument.stepRule? .stateFiniteConverseCalculation =
        some ([], .finiteConverse) ∧
      argument.stepRule? .stateInfiniteConditions =
        some ([], .infiniteConditions) ∧
      argument.stepRule? .stateInfiniteVariationCalculation =
        some ([], .infiniteVariation) ∧
      argument.stepRule? .stateArbitraryFunctionCalculation =
        some ([], .arbitraryFunctionCalculation) ∧
      argument.stepRule? .assumeIdentitiesForConverse =
        some ([], .converseDifferentialIdentities) ∧
      argument.stepRule? .stateInfiniteIntegration =
        some ([], .infiniteIntegration) ∧
      argument.stepRule? .stateInfiniteAdmissibility =
        some ([], .infiniteAdmissibility) ∧
      argument.stepRule? .stateInfiniteConverseCalculation =
        some ([], .infiniteConverse) := by
  repeat' constructor

theorem consequence_mixed_hilbert_and_bridge_inputs_are_premise_free :
    argument.stepRule? .stateFiniteOnShellReduction =
        some ([], .finiteOnShellBridge) ∧
      argument.stepRule? .putHistoryOnShell =
        some ([], .selectedOnShellHistory) ∧
      argument.stepRule? .identifyEulerExpressionsWithFieldEquations =
        some ([], .selectedFieldEquationIdentification) ∧
      argument.stepRule? .stateFiniteFieldEquationBalanceReduction =
        some ([], .finiteFieldEquationBalanceBridge) ∧
      argument.stepRule? .specializeMultipleDimensions =
        some ([], .multidimensional) ∧
      argument.stepRule? .stateMultidimensionalInterpretation =
        some ([], .multidimensionalInterpretation) ∧
      argument.stepRule? .specializeOneDimension =
        some ([], .oneDimensional) ∧
      argument.stepRule? .stateFirstIntegralReduction =
        some ([], .firstIntegralBridge) ∧
      argument.stepRule? .stateRemainingEquationsForInfinite =
        some ([], .selectedRemainingEquationsForInfinite) ∧
      argument.stepRule? .stateInfiniteDependentEquationReduction =
        some ([], .infiniteDependentEquationBridge) ∧
      argument.stepRule? .stateMixedSetup =
        some ([], .mixedSetup) ∧
      argument.stepRule? .stateMixedCalculation =
        some ([], .mixedCalculation) ∧
      argument.stepRule? .stateImproperCriterionSetup =
        some ([], .improperCriterionSetup) ∧
      argument.stepRule? .stateExtensionImproperCalculation =
        some ([], .extensionToImproper) ∧
      argument.stepRule? .stateImproperReconstructionCalculation =
        some ([], .improperToExtension) ∧
      argument.stepRule? .stateTranslationPremises =
        some ([], .translationPremises) ∧
      argument.stepRule? .identifyEnergyRelations =
        some ([], .energyIdentification) ∧
      argument.stepRule? .excludeInfiniteExtension =
        some ([], .absenceOfExtension) ∧
      argument.stepRule? .stateBridgeMultidimensionalScope =
        some ([], .bridgeMultidimensional) ∧
      argument.stepRule? .stateBridgeOnShellReduction =
        some ([], .bridgeOnShell) ∧
      argument.stepRule? .stateBridgeConservationInterpretation =
        some ([], .bridgeConservationInterpretation) := by
  repeat' constructor

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFiniteRelations =
        some
          ([.finiteConditions, .finiteVariation, .finiteCoefficient],
            .finiteRelations) ∧
      argument.stepRule? .deriveInfiniteParameterRelations =
        some
          ([.infiniteParameterConditions, .infiniteParameterVariation,
            .infiniteParameterCoefficient], .infiniteParameterRelations) ∧
      argument.stepRule? .reconstructInfiniteParameterGroup =
        some
          ([.converseInfiniteParameterRelations,
            .infiniteParameterIntegration,
            .infiniteParameterAdmissibility,
            .infiniteParameterConverse],
            .reconstructedInfiniteParameterGroup) ∧
      argument.stepRule? .reconstructFiniteGroup =
        some
          ([.converseFiniteRelations, .finiteIntegration,
            .finiteAdmissibility, .finiteConverse],
            .reconstructedFiniteGroup) ∧
      argument.stepRule? .deriveDifferentialIdentities =
        some
          ([.infiniteConditions, .infiniteVariation,
            .arbitraryFunctionCalculation], .differentialIdentities) ∧
      argument.stepRule? .reconstructInfiniteGroup =
        some
          ([.converseDifferentialIdentities, .infiniteIntegration,
            .infiniteAdmissibility, .infiniteConverse],
            .reconstructedInfiniteGroup) ∧
      argument.stepRule? .deriveDivergenceEquations =
        some
          ([.finiteRelations, .finiteOnShellBridge,
            .selectedOnShellHistory], .divergenceEquations) ∧
      argument.stepRule? .deriveFieldEquationBalance =
        some
          ([.finiteRelations, .finiteFieldEquationBalanceBridge,
            .selectedFieldEquationIdentification], .fieldEquationBalance) ∧
      argument.stepRule? .deriveConservationLaws =
        some
          ([.divergenceEquations, .multidimensional,
            .multidimensionalInterpretation], .conservationLaws) ∧
      argument.stepRule? .deriveFirstIntegrals =
        some
          ([.divergenceEquations, .oneDimensional,
            .firstIntegralBridge], .firstIntegrals) ∧
      argument.stepRule? .deriveDependentEquations =
        some
          ([.differentialIdentities,
            .selectedRemainingEquationsForInfinite,
            .infiniteDependentEquationBridge], .dependentEquations) ∧
      argument.stepRule? .separateMixedIndependentConsequences =
        some
          ([.mixedSetup, .mixedCalculation],
            .mixedIndependentConsequences) ∧
      argument.stepRule? .deriveImproperCriterion =
        some
          ([.improperCriterionSetup, .extensionToImproper,
            .improperToExtension], .improperCriterion) ∧
      argument.stepRule? .deriveEnergyCriterion =
        some
          ([.translationPremises, .energyIdentification,
            .extensionToImproper, .improperToExtension],
            .energyCriterion) ∧
      argument.stepRule? .deriveProperEnergyRelations =
        some
          ([.energyCriterion, .absenceOfExtension], .properEnergy) ∧
      argument.stepRule? .realizePhilosophyBridge =
        some
          ([.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
            .bridgeConservationInterpretation], .philosophyBridge) := by
  repeat' constructor

theorem forward_theorems_retain_deferred_variational_calculations :
    argument.ClaimReliesOnJustification
        .finiteRelations .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .infiniteParameterRelations .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .differentialIdentities .deferredCalculation := by
  decide

theorem theorem_i_infinite_parameter_limit_is_separate_from_theorem_ii :
    (infiniteParameterForwardRoute.dependsOn = []) ∧
      (infiniteParameterConverseRoute.dependsOn = []) ∧
      (infiniteForwardRoute.dependsOn = []) ∧
      argument.ClaimReliesOnStep
        .infiniteParameterRelations .deriveInfiniteParameterRelations ∧
      argument.ClaimReliesOnStep
        .reconstructedInfiniteParameterGroup
          .reconstructInfiniteParameterGroup ∧
      argument.ClaimReliesOnStep
        .differentialIdentities .deriveDifferentialIdentities := by
  decide

theorem mixed_group_output_retains_independence_claim :
    argument.ClaimReliesOnStep
      .mixedIndependentConsequences
        .separateMixedIndependentConsequences := by
  decide

theorem converses_retain_reconstruction_inputs :
    argument.ClaimReliesOnJustification
        .reconstructedFiniteGroup .importedResult ∧
      argument.ClaimReliesOnJustification
        .reconstructedInfiniteParameterGroup .importedResult ∧
      argument.ClaimReliesOnJustification
        .reconstructedInfiniteGroup .importedResult := by
  decide

theorem dimensional_consequences_depend_on_on_shell_divergence :
    argument.ClaimReliesOnStep
        .conservationLaws .deriveDivergenceEquations ∧
      argument.ClaimReliesOnStep
        .firstIntegrals .deriveDivergenceEquations := by
  decide

theorem equation_consequences_depend_on_forward_theorems :
    (finiteOnShellDivergenceRoute.dependsOn = [.finiteForward]) ∧
      (finiteFieldEquationBalanceRoute.dependsOn = [.finiteForward]) ∧
      (infiniteEquationDependenceRoute.dependsOn = [.infiniteForward]) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    finiteOnShellDivergenceRoute.dependsOn = [.finiteForward] ∧
      finiteFieldEquationBalanceRoute.dependsOn = [.finiteForward] ∧
      multidimensionalConservationRoute.dependsOn =
        [.finiteOnShellDivergence] ∧
      oneDimensionalFirstIntegralsRoute.dependsOn =
        [.finiteOnShellDivergence] ∧
      infiniteEquationDependenceRoute.dependsOn = [.infiniteForward] ∧
      philosophyBridgeRoute.dependsOn = [.finiteForward] := by
  decide

theorem dependent_route_steps_name_inherited_outputs :
    argument.stepRule? .deriveDivergenceEquations =
        some
          ([.finiteRelations, .finiteOnShellBridge,
            .selectedOnShellHistory], .divergenceEquations) ∧
      argument.stepRule? .deriveFieldEquationBalance =
        some
          ([.finiteRelations, .finiteFieldEquationBalanceBridge,
            .selectedFieldEquationIdentification], .fieldEquationBalance) ∧
      argument.stepRule? .deriveConservationLaws =
        some
          ([.divergenceEquations, .multidimensional,
            .multidimensionalInterpretation], .conservationLaws) ∧
      argument.stepRule? .deriveFirstIntegrals =
        some
          ([.divergenceEquations, .oneDimensional,
            .firstIntegralBridge], .firstIntegrals) ∧
      argument.stepRule? .deriveDependentEquations =
        some
          ([.differentialIdentities,
            .selectedRemainingEquationsForInfinite,
            .infiniteDependentEquationBridge], .dependentEquations) ∧
      argument.stepRule? .realizePhilosophyBridge =
        some
          ([.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
            .bridgeConservationInterpretation], .philosophyBridge) := by
  decide

theorem field_equation_balance_does_not_inherit_on_shell_divergence :
    finiteFieldEquationBalanceRoute.dependsOn = [.finiteForward] ∧
      argument.ClaimReliesOnStep
        .fieldEquationBalance .deriveFiniteRelations ∧
        ¬argument.ClaimReliesOnStep
          .fieldEquationBalance .deriveDivergenceEquations := by
  decide

theorem philosophy_bridge_consumes_finite_forward_relations :
    philosophyBridgeRoute.dependsOn = [.finiteForward] ∧
      argument.stepRule? .realizePhilosophyBridge =
        some
          ([.finiteRelations, .bridgeMultidimensional, .bridgeOnShell,
            .bridgeConservationInterpretation], .philosophyBridge) := by
  decide

theorem improper_criterion_depends_on_finite_group_setup :
    argument.ClaimReliesOnStep
      .improperCriterion .stateImproperCriterionSetup := by
  decide

theorem proper_energy_conclusion_depends_on_absence_of_extension :
    argument.ClaimReliesOnStep
      .properEnergy .excludeInfiniteExtension := by
  decide

end PhysicsLogic.Papers.Noether1918
