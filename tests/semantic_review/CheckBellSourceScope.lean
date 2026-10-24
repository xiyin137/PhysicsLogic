import PhysicsLogic.Papers.Bell1964.Fidelity

set_option autoImplicit false

open PhysicsLogic.Logic PhysicsLogic.Papers.Bell1964

universe u v w x y p q
variable {S : Type u} {H : Type v} {M : Type w} {V : Type x} {E : Type y}
  {HS : Type p} {HO : Type q}

-- These are implications about a proposed supplement, not actual nonlocality claims.
example : argument.claimFormula? .remoteInfluenceRequired =
    some (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
      (.atom .distantSettingCanInfluenceRemoteReading)) := rfl

example : argument.claimFormula? .lorentzIncompatibility =
    some (.impl (.atom .deterministicSupplementReproducesQuantumCorrelations)
      (.neg (.atom .supplementedTheoryIsLorentzInvariant))) := rfl

example (context : SemanticContext S H M V E HS HO) :
    context.interpretAtom .localityIsEssentialDifficulty ↔
      context.framework.HasNonlocalSingletCorrelationAccount ∧
        ¬context.framework.HasExactLocalRepresentation := Iff.rfl

-- No actual EPR candidate, redundant equality-transfer premise, or duplicate order law.
example [Ring V] [LinearOrder V] [IsStrictOrderedRing V] :
    ∀ (context : SemanticContext S H M V E HS HO),
    context.framework.QuantumSingletCorrelationFormula →
    context.framework.order = orderedRingCorrelationOrder V →
    context.framework.SingletFormulaGivesPerfectAnticorrelation →
    context.framework.PerfectAnticorrelationForcesOppositeResponses →
    context.framework.OppositeResponsesGiveSingleResponseForm →
    context.framework.SingleResponseFormHasAverageRepresentation →
    context.framework.QuantumSingletViolationCalculation →
      routedArgument.RouteSemanticallyCertified context.interpretAtom .exactContradiction :=
  SemanticContext.exact_contradiction_route_is_semantically_realized

example : ∀ (context : SemanticContext S H M V E HS HO),
    routedArgument.RouteSemanticallyCertified context.interpretAtom .exactContradiction →
    context.separatedSingletExperiment →
    context.framework.BipartiteCorrelationDefinitionPrinciple context.candidateModel →
    context.framework.FactorizedBipartiteAverageGivesLocalCorrelation →
    context.framework.SeparatedInfluenceIsInstantaneous context.separatedSingletExperiment →
    context.framework.LorentzInvariantInfluencePreservesCausalDirection →
      routedArgument.RouteSemanticallyCertified context.interpretAtom .physicalConclusion :=
  SemanticContext.physical_conclusion_route_is_semantically_realized

example : ∀ (context : SemanticContext S H M V E HS HO),
    context.higherScenario.CompleteHermitianOperatorsAreObservable →
    routedArgument.RouteSemanticallyCertified context.interpretAtom .exactContradiction →
    context.higherScenario.ObservabilitySupportsBellSubscenario →
    context.higherScenario.BellSubscenarioTransportsNoGo
      (¬context.framework.HasExactLocalRepresentation) →
      routedArgument.RouteSemanticallyCertified context.interpretAtom .higherDimensionalGeneralization :=
  SemanticContext.higher_dimensional_route_is_semantically_realized

-- This contradiction is expected: the local candidate belongs inside a reductio,
-- never in the unconditional premise list of a post-no-go source route.
theorem actual_epr_candidate_and_exact_exclusion_are_incompatible
    (context : SemanticContext S H M V E HS HO)
    (epr : routedArgument.RouteSemanticallyCertified context.interpretAtom .eprFormulation)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified context.interpretAtom .exactContradiction) :
    False := by
  have normalized := RoutedArgument.formula_eval_of_route_certificate
    routedArgument context.interpretAtom .eprFormulation .normalizedDistribution
    (.atom .hiddenStateDistributionNormalized) epr
      (by change ClaimId.normalizedDistribution ∈ eprFormulationRoute.outputs; decide) (by rfl)
  have localForm := RoutedArgument.formula_eval_of_route_certificate
    routedArgument context.interpretAtom .eprFormulation .localCorrelationForm
    (.atom .correlationHasLocalHiddenVariableFormEq2) epr
      (by change ClaimId.localCorrelationForm ∈ eprFormulationRoute.outputs; decide) (by rfl)
  have agreement := RoutedArgument.formula_eval_of_route_certificate
    routedArgument context.interpretAtom .eprFormulation .statisticalAgreementRequirement
    (.atom .completionRetainsQuantumCorrelationPrediction) epr
      (by change ClaimId.statisticalAgreementRequirement ∈ eprFormulationRoute.outputs; decide) (by rfl)
  have noRepresentation := RoutedArgument.formula_eval_of_route_certificate
    routedArgument context.interpretAtom .exactContradiction .exactIncompatibility
    (.neg (.atom .exactLocalHiddenVariableRepresentationExists)) exactCertificate
      (by change ClaimId.exactIncompatibility ∈ exactContradictionRoute.outputs; decide) (by rfl)
  exact noRepresentation ⟨context.candidateModel, ⟨normalized, localForm⟩, agreement⟩

#print axioms SemanticContext.exact_contradiction_route_is_semantically_realized
#print axioms SemanticContext.physical_conclusion_route_is_semantically_realized
#print axioms Fidelity.fidelity_certificate
#print axioms actual_epr_candidate_and_exact_exclusion_are_incompatible

example (framework : BellFramework S H M V E) (model : M)
    (agreement : ∀ a b, framework.modelCorrelation model a b = framework.quantumCorrelation a b)
    (perfect : framework.correlationIsPerfectlyAnticorrelatedAtEqualSettings
      framework.quantumCorrelation) :
    framework.correlationIsPerfectlyAnticorrelatedAtEqualSettings
      (framework.modelCorrelation model) :=
  framework.agreement_transfers_perfect_anticorrelation model agreement perfect

#print axioms BellFramework.agreement_transfers_perfect_anticorrelation

open MeasureTheory BellFramework

variable [MeasurableSpace H]

-- The concrete adapter has one setting-independent law and actual spin products.
example (template : BellFramework CommonProbabilityLaw.UnitSetting H M Real E)
    (distribution : Measure H) (model : M) :
    (template.withCommonProbabilityLaw distribution).hiddenStateDistributionIsNormalized model ↔
      distribution Set.univ = 1 := Iff.rfl

example (template : BellFramework CommonProbabilityLaw.UnitSetting H M Real E)
    (distribution : Measure H) (model : M) (a b : CommonProbabilityLaw.UnitSetting) :
    (template.withCommonProbabilityLaw distribution).modelCorrelation model a b =
      ∫ state, singleSpinOutcomeValue ((template.bipartiteResponses model).left a b state) *
        singleSpinOutcomeValue ((template.bipartiteResponses model).right a b state) ∂distribution := rfl

example (template : BellFramework CommonProbabilityLaw.UnitSetting H M Real E)
    (distribution : Measure H) (a b : CommonProbabilityLaw.UnitSetting) :
    (template.withCommonProbabilityLaw distribution).quantumCorrelation a b = -(a.val.dot b.val) := rfl

example (template : BellFramework CommonProbabilityLaw.UnitSetting H M Real E)
    (distribution : Measure H) (responses : LocalResponses CommonProbabilityLaw.UnitSetting H)
    (correlation : CommonProbabilityLaw.UnitSetting → CommonProbabilityLaw.UnitSetting → Real) :
    (template.withCommonProbabilityLaw distribution).correlationHasSingleResponseForm responses correlation ↔
      (∀ setting, AEStronglyMeasurable
        (fun state => singleSpinOutcomeValue (responses.left setting state)) distribution) ∧
      ∀ a b, correlation a b = -(∫ state, singleSpinOutcomeValue (responses.left a state) *
        singleSpinOutcomeValue (responses.left b state) ∂distribution) := Iff.rfl

-- The adapter does not invent the spacetime or angular-averaging interpretation.
example (template : BellFramework CommonProbabilityLaw.UnitSetting H M Real E)
    (distribution : Measure H) :
    (template.withCommonProbabilityLaw distribution).influenceSeparation = template.influenceSeparation ∧
    (template.withCommonProbabilityLaw distribution).lorentzInvariant = template.lorentzInvariant ∧
    (template.withCommonProbabilityLaw distribution).angularAverageAt = template.angularAverageAt :=
  ⟨rfl, rfl, rfl⟩

-- No all-function linearity, anticorrelation/opposition bridge or assumed no-go endpoint.
example : ∀ (context : SemanticContext CommonProbabilityLaw.UnitSetting H M Real E HS HO)
    (distribution : Measure H), distribution Set.univ = 1 →
      routedArgument.RouteSemanticallyCertified
        (context.withCommonProbabilityLaw distribution).interpretAtom .exactContradiction :=
  SemanticContext.common_probability_law_certifies_exact_source_route

-- The corrected domain still admits a genuine continuous probability space.
example (distribution : Measure H) (normalized : distribution Set.univ = 1)
    (responses : LocalResponses S H)
    (measurableLeft : ∀ setting, AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (responses.left setting state)) distribution) :
    BellResponseAverageLaws realCorrelationOrder (HiddenAverage.probabilityIntegral distribution) responses :=
  CommonProbabilityLaw.integral_average_laws distribution normalized responses measurableLeft

example (distribution : Measure H) (normalized : distribution Set.univ = 1)
    (integrand : H → Real) (nonintegrable : ¬Integrable integrand distribution) :
    ¬(HiddenAverage.probabilityIntegral distribution).PreservesSubtraction (· - ·) :=
  probability_integral_is_not_globally_subtractive distribution normalized integrand nonintegrable

#print axioms CommonProbabilityLaw.integral_average_laws
#print axioms probability_integral_is_not_globally_subtractive
#print axioms SemanticContext.common_probability_law_certifies_exact_source_route
#print axioms SemanticContext.common_probability_law_certifies_physical_source_route
