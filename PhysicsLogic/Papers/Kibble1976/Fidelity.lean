import PhysicsLogic.Papers.Kibble1976.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kibble's 1976 Cosmic-Defect Argument

Broken symmetry, independently selected protodomains, and selected
noncontractible wall/string/monopole configurations are separate inputs.
The initial production estimates neither determine subsequent monopole
abundance nor supply a detailed cosmological string mechanism.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kibble1976

open PhysicsLogic.Logic

namespace Fidelity

def protodomainDependencySteps : List StepId :=
  [.deriveProtodomains, .stateSymmetrySetup,
    .retainThermalPhaseFormula, .calculateProtodomains]

def wallDependencySteps : List StepId :=
  [.deriveWall, .deriveProtodomains, .stateSymmetrySetup,
    .retainThermalPhaseFormula, .calculateProtodomains,
    .stateWallSetup, .calculateWallTopology]

def stringDependencySteps : List StepId :=
  [.deriveString, .deriveProtodomains, .stateSymmetrySetup,
    .retainThermalPhaseFormula, .calculateProtodomains,
    .stateStringSetup, .calculateStringTopology]

def monopoleDependencySteps : List StepId :=
  [.deriveMonopole, .deriveProtodomains, .stateSymmetrySetup,
    .retainThermalPhaseFormula, .calculateProtodomains,
    .stateMonopoleSetup, .calculateMonopoleTopology]

def initialProductionDependencySteps : List StepId :=
  [.deriveProductionEstimates, .deriveString, .deriveProtodomains,
    .stateSymmetrySetup, .retainThermalPhaseFormula,
    .calculateProtodomains, .stateStringSetup,
    .calculateStringTopology, .deriveMonopole, .stateMonopoleSetup,
    .calculateMonopoleTopology, .stateProductionAssumptions,
    .calculateProductionEstimates]

def wallAndStringEvolutionDependencySteps : List StepId :=
  [.deriveEvolution, .deriveWall, .deriveProtodomains,
    .stateSymmetrySetup, .retainThermalPhaseFormula,
    .calculateProtodomains, .stateWallSetup,
    .calculateWallTopology, .deriveString, .stateStringSetup,
    .calculateStringTopology, .calculateEvolution]

def unresolvedDefectScopeDependencySteps : List StepId :=
  [.deriveScope, .deriveProductionEstimates, .deriveString,
    .deriveProtodomains, .stateSymmetrySetup,
    .retainThermalPhaseFormula, .calculateProtodomains,
    .stateStringSetup, .calculateStringTopology, .deriveMonopole,
    .stateMonopoleSetup, .calculateMonopoleTopology,
    .stateProductionAssumptions, .calculateProductionEstimates,
    .deriveEvolution, .deriveWall, .stateWallSetup,
    .calculateWallTopology, .calculateEvolution, .calculateScope]

def completeQualifiedArgumentDependencySteps : List StepId :=
  [.assembleCompleteResult, .stateSymmetrySetup, .deriveProtodomains,
    .retainThermalPhaseFormula, .calculateProtodomains,
    .deriveWall, .stateWallSetup,
    .calculateWallTopology, .deriveString, .stateStringSetup,
    .calculateStringTopology, .deriveMonopole, .stateMonopoleSetup,
    .calculateMonopoleTopology, .deriveProductionEstimates,
    .stateProductionAssumptions, .calculateProductionEstimates,
    .deriveEvolution, .calculateEvolution, .deriveScope, .calculateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .symmetrySetup,
     expectedSteps := [.stateSymmetrySetup] },
   { claim := .thermalPhaseFormula,
     expectedSteps := [.retainThermalPhaseFormula, .stateSymmetrySetup] },
   { claim := .protodomainCalculation,
     expectedSteps := [.calculateProtodomains] },
   { claim := .protodomainResult,
     expectedSteps := protodomainDependencySteps },
   { claim := .wallSetup, expectedSteps := [.stateWallSetup] },
   { claim := .wallCalculation, expectedSteps := [.calculateWallTopology] },
   { claim := .wallResult, expectedSteps := wallDependencySteps },
   { claim := .stringSetup, expectedSteps := [.stateStringSetup] },
   { claim := .stringCalculation,
     expectedSteps := [.calculateStringTopology] },
   { claim := .stringResult, expectedSteps := stringDependencySteps },
   { claim := .monopoleSetup, expectedSteps := [.stateMonopoleSetup] },
   { claim := .monopoleCalculation,
     expectedSteps := [.calculateMonopoleTopology] },
   { claim := .monopoleResult, expectedSteps := monopoleDependencySteps },
   { claim := .productionAssumptions,
     expectedSteps := [.stateProductionAssumptions] },
   { claim := .productionCalculation,
     expectedSteps := [.calculateProductionEstimates] },
   { claim := .productionResult,
     expectedSteps := initialProductionDependencySteps },
   { claim := .evolutionCalculation,
     expectedSteps := [.calculateEvolution] },
   { claim := .evolutionResult,
     expectedSteps := wallAndStringEvolutionDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.calculateScope] },
   { claim := .scopeResult,
     expectedSteps := unresolvedDefectScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedArgumentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .symmetrySetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .thermalPhaseFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .protodomainCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .protodomainResult,
     expectedStatuses := [.authorExpectation, .physicalPrinciple,
       .paperDerivation] },
   { claim := .wallSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .wallCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .wallResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .physicalPrinciple] },
   { claim := .stringSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .stringCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .stringResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .physicalPrinciple] },
   { claim := .monopoleSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .monopoleCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .monopoleResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .physicalPrinciple] },
   { claim := .productionAssumptions,
     expectedStatuses := [.controlledApproximation] },
   { claim := .productionCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .productionResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .authorExpectation, .physicalPrinciple] },
   { claim := .evolutionCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .evolutionResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .physicalPrinciple, .importedResult] },
   { claim := .scopeCalculation, expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.logicalRule, .controlledApproximation,
       .paperDerivation, .authorExpectation, .physicalPrinciple,
       .importedResult, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .authorExpectation, .paperDerivation, .controlledApproximation,
       .importedResult, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .symmetryBreaking, expectedRoutes := [] },
   { route := .protodomainFormation,
     expectedRoutes := [.symmetryBreaking] },
   { route := .wallFormation,
     expectedRoutes := [.protodomainFormation] },
   { route := .stringFormation,
     expectedRoutes := [.protodomainFormation] },
   { route := .monopoleFormation,
     expectedRoutes := [.protodomainFormation] },
   { route := .productionEstimates,
     expectedRoutes := [.stringFormation, .monopoleFormation] },
   { route := .evolutionAssessment,
     expectedRoutes := [.wallFormation, .stringFormation] },
   { route := .scopeAssessment,
     expectedRoutes := [.productionEstimates, .evolutionAssessment] },
   { route := .completeScopedResult,
     expectedRoutes := [.scopeAssessment] }]

inductive BoundaryId where
  | namedBrokenPhaseNotThermalSourceFormula
  | gaugeBlindPotentialNotGaugeThermalPotential
  | brokenSymmetryNotIndependentDomainFormation
  | nontrivialPiOneNotSelectedString
  | nontrivialPiTwoNotSelectedMonopole
  | biasedIndependentCircleNotUnbiasedStringFraction
  | biasedIndependentSphereNotUnbiasedMonopoleFraction
  | unbiasedCorrelatedChoicesNotIndependentStringFraction
  | independentUnbiasedChoicesNotShortestPathStringFraction
  | threeDomainStringFractionNotFourDomainMonopoleFraction
  | rawFavorableWeightNotNormalizedProbability
  | unitCircleVacuaNotStringObstruction
  | unitSphereVacuaNotMonopoleObstruction
  | initialMonopoleFractionNotPresentDensity
  | possibleStringInfluenceNotEstablishedMechanism
deriving DecidableEq, Repr

open CosmicDomainFramework.Countermodels
open FiniteTemperatureSymmetryBreakingReadout.Countermodels
open VacuumOrientationChamberEnsemble
open VacuumOrientationChamberEnsemble.RationalVacuumSimplex

def matchingInitialMonopoleHistories : Prop :=
  monopolesWithoutAnnihilation.HasOneInEightInitialEstimate ∧
    monopolesAfterCompleteAnnihilation.HasOneInEightInitialEstimate ∧
    monopolesWithoutAnnihilation.ConservesMonopoleCount ∧
    monopolesAfterCompleteAnnihilation.ConservesMonopoleCount

def presentMonopoleDensitiesAgree : Prop :=
  monopolesWithoutAnnihilation.presentMonopoleCount =
    monopolesAfterCompleteAnnihilation.presentMonopoleCount

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedBrokenPhaseNotThermalSourceFormula =>
      PaperFidelity.Separates
        (NamedBrokenPhaseAt namedBrokenPhaseWithoutThermalPotential)
        (namedBrokenPhaseWithoutThermalPotential.SourceFormulaAt)
  | .gaugeBlindPotentialNotGaugeThermalPotential =>
      PaperFidelity.Separates
        (gaugeBlindThermalPotentialReadout.FormulaDomainAt ∧
          GaugeBlindThermalPotentialAt gaugeBlindThermalPotentialReadout)
        (gaugeBlindThermalPotentialReadout.EquationThreeThermalEffectivePotentialAt)
  | .brokenSymmetryNotIndependentDomainFormation =>
      PaperFidelity.Separates uniformlySelectedVacuum.HasBrokenSymmetry
        uniformlySelectedVacuum.FormsProtodomains
  | .nontrivialPiOneNotSelectedString =>
      PaperFidelity.Separates
        (0 < trivialSelectedLoop.vacuumPiOneGenerators)
        trivialSelectedLoop.FormsString
  | .nontrivialPiTwoNotSelectedMonopole =>
      PaperFidelity.Separates
        (0 < noCollectiveVertex.vacuumPiTwoGenerators)
        noCollectiveVertex.FormsMonopole
  | .biasedIndependentCircleNotUnbiasedStringFraction =>
      PaperFidelity.Separates
        ((biasedIndependentShortestPathEnsemble 3).IndependentVacuumChoicesAt /\
          ShortestPathOrientationObstructionAt
            (biasedIndependentShortestPathEnsemble 3))
        ((biasedIndependentShortestPathEnsemble 3).initialDefectProbability =
          1 / 4)
  | .biasedIndependentSphereNotUnbiasedMonopoleFraction =>
      PaperFidelity.Separates
        ((biasedIndependentShortestPathEnsemble 4).IndependentVacuumChoicesAt /\
          ShortestPathOrientationObstructionAt
            (biasedIndependentShortestPathEnsemble 4))
        ((biasedIndependentShortestPathEnsemble 4).initialDefectProbability =
          1 / 8)
  | .unbiasedCorrelatedChoicesNotIndependentStringFraction =>
      PaperFidelity.Separates
        ((correlatedUnbiasedShortestPathEnsemble 3).UnbiasedVacuumChoicesAt /\
          ShortestPathOrientationObstructionAt
            (correlatedUnbiasedShortestPathEnsemble 3))
        ((correlatedUnbiasedShortestPathEnsemble 3).initialDefectProbability =
          1 / 4)
  | .independentUnbiasedChoicesNotShortestPathStringFraction =>
      PaperFidelity.Separates
        (IndependentVacuumChoicesAt
            (unbiasedEnsembleWithoutShortestPathObstruction 3) /\
          UnbiasedVacuumChoicesAt
            (unbiasedEnsembleWithoutShortestPathObstruction 3))
        (initialDefectProbability
          (unbiasedEnsembleWithoutShortestPathObstruction 3) = 1 / 4)
  | .threeDomainStringFractionNotFourDomainMonopoleFraction =>
      PaperFidelity.Separates
        ((unbiasedShortestPathEnsemble 3).initialDefectProbability = 1 / 4)
        ((unbiasedShortestPathEnsemble 4).initialDefectProbability = 1 / 4)
  | .rawFavorableWeightNotNormalizedProbability =>
      PaperFidelity.Separates
        ((equallyCountedShortestPathEnsemble 3).initialDefectProbability =
          1 / 4)
        ((equallyCountedShortestPathEnsemble 3).trappedConfigurationWeight =
          (equallyCountedShortestPathEnsemble 3).initialDefectProbability)
  | .unitCircleVacuaNotStringObstruction =>
      PaperFidelity.Separates
        (circularVacuaWithinSemicircle.vacuaOnUnitManifold = true)
        (circularVacuaWithinSemicircle.circularVacuumTrapsString = true)
  | .unitSphereVacuaNotMonopoleObstruction =>
      PaperFidelity.Separates
        (sphericalVacuaWithinHemisphere.vacuaOnUnitManifold = true)
        (sphericalVacuaWithinHemisphere.sphericalVacuumTrapsMonopole = true)
  | .initialMonopoleFractionNotPresentDensity =>
      PaperFidelity.Separates matchingInitialMonopoleHistories
        presentMonopoleDensitiesAgree
  | .possibleStringInfluenceNotEstablishedMechanism =>
      PaperFidelity.Separates
        interactingButUnanalyzedStringNetwork.MayAffectEarlyUniverse
        interactingButUnanalyzedStringNetwork.HasDetailedEffectiveMechanism

set_option maxRecDepth 200000 in
set_option maxHeartbeats 18000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedBrokenPhaseNotThermalSourceFormula =>
      exact named_broken_phase_does_not_supply_printed_thermal_potential
  | gaugeBlindPotentialNotGaugeThermalPotential =>
      obtain ⟨domain, gaugeBlind, notOriginal⟩ :=
        gauge_blind_potential_does_not_supply_original_gauge_thermal_term
      exact ⟨⟨domain, gaugeBlind⟩, notOriginal⟩
  | brokenSymmetryNotIndependentDomainFormation =>
      exact symmetry_breaking_alone_does_not_form_protodomains
  | nontrivialPiOneNotSelectedString =>
      exact
        nontrivial_pi_one_without_selected_noncontractible_loop_does_not_form_string
  | nontrivialPiTwoNotSelectedMonopole =>
      exact
        nontrivial_pi_two_without_collective_vertex_does_not_form_monopole
  | biasedIndependentCircleNotUnbiasedStringFraction =>
      obtain ⟨independent, shortestPath, probability, _⟩ :=
        biased_independent_three_domain_choices_change_string_fraction
      refine ⟨⟨independent, shortestPath⟩, ?_⟩
      intro sourceFraction
      rw [probability] at sourceFraction
      norm_num at sourceFraction
  | biasedIndependentSphereNotUnbiasedMonopoleFraction =>
      obtain ⟨independent, shortestPath, probability, _⟩ :=
        biased_independent_four_domain_choices_change_monopole_fraction
      refine ⟨⟨independent, shortestPath⟩, ?_⟩
      intro sourceFraction
      rw [probability] at sourceFraction
      norm_num at sourceFraction
  | unbiasedCorrelatedChoicesNotIndependentStringFraction =>
      obtain ⟨unbiased, shortestPath, probability, _⟩ :=
        unbiased_correlated_choices_do_not_give_source_string_fraction
      refine ⟨⟨unbiased, shortestPath⟩, ?_⟩
      intro sourceFraction
      rw [probability] at sourceFraction
      norm_num at sourceFraction
  | independentUnbiasedChoicesNotShortestPathStringFraction =>
      obtain ⟨independent, unbiased, probability, _⟩ :=
        independent_unbiased_choices_without_shortest_path_form_no_string
      refine ⟨⟨independent, unbiased⟩, ?_⟩
      intro sourceFraction
      rw [probability] at sourceFraction
      norm_num at sourceFraction
  | threeDomainStringFractionNotFourDomainMonopoleFraction =>
      obtain ⟨stringFraction, monopoleFraction, _⟩ :=
        string_and_monopole_chamber_arities_produce_distinct_fractions
      refine ⟨stringFraction, ?_⟩
      intro incorrectMonopoleFraction
      rw [monopoleFraction] at incorrectMonopoleFraction
      norm_num at incorrectMonopoleFraction
  | rawFavorableWeightNotNormalizedProbability =>
      obtain ⟨_, probability, distinct⟩ :=
        favorable_configuration_weight_is_not_normalized_probability
      exact ⟨probability, distinct⟩
  | unitCircleVacuaNotStringObstruction =>
      obtain ⟨_, onCircle, _, noString⟩ :=
        actual_circle_vacuum_vectors_distinguish_string_obstruction
      refine ⟨onCircle, ?_⟩
      intro trapped
      rw [noString] at trapped
      contradiction
  | unitSphereVacuaNotMonopoleObstruction =>
      obtain ⟨_, onSphere, _, noMonopole⟩ :=
        actual_sphere_vacuum_vectors_distinguish_monopole_obstruction
      refine ⟨onSphere, ?_⟩
      intro trapped
      rw [noMonopole] at trapped
      contradiction
  | initialMonopoleFractionNotPresentDensity =>
      obtain ⟨firstInitial, secondInitial, firstConserved,
        secondConserved, distinct⟩ :=
        initial_monopole_estimate_does_not_determine_present_density
      exact ⟨⟨firstInitial, secondInitial, firstConserved,
        secondConserved⟩, distinct⟩
  | possibleStringInfluenceNotEstablishedMechanism =>
      exact possible_early_string_effect_does_not_establish_its_mechanism

theorem fidelity_certificate
    {T : Kibble1976Types}
    (context : SemanticContext T)
    (symmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .symmetryBreaking)
    (protodomains : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protodomainFormation)
    (walls : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .wallFormation)
    (strings : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stringFormation)
    (monopoles : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleFormation)
    (production : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .productionEstimates)
    (evolution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evolutionAssessment)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | symmetryBreaking => exact symmetry
  | protodomainFormation => exact protodomains
  | wallFormation => exact walls
  | stringFormation => exact strings
  | monopoleFormation => exact monopoles
  | productionEstimates => exact production
  | evolutionAssessment => exact evolution
  | scopeAssessment => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Kibble1976
