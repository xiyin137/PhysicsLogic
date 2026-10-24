import PhysicsLogic.Papers.WoottersZurek1982
import PhysicsLogic.Papers.WoottersZurek1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Wootters-Zurek 1982

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WoottersZurek1982

open PhysicsLogic.Logic

structure SemanticContext (T : WoottersZurekTypes) where
  framework : WoottersZurekFramework T

namespace SemanticContext

variable {T : WoottersZurekTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .stokesReadoutCalculation =>
      context.framework.StokesReadoutCalculation
  | .amplificationReadoutConsequence =>
      context.framework.EstablishedAmplificationReadoutConsequence
  | .eprProtocolSetup =>
      context.framework.EPRCloningProtocolSetup
  | .cloningConditionalReadout =>
      context.framework.CloningWouldEnableRemoteChoiceReadout
  | .readoutConditionalSignal =>
      context.framework.RemoteChoiceReadoutWouldEnableSignalling
  | .conditionalEprThreat =>
      context.framework.EPRCloningProtocolSetup ∧
        context.framework.CloningWouldEnableRemoteChoiceReadout ∧
          context.framework.RemoteChoiceReadoutWouldEnableSignalling ∧
            (context.framework.toLinearStateReplicationContext
                |>.ArbitraryStateReplicatorAt
                  context.framework.sharedReplicationModel →
              context.framework.superluminalCommunicationByProtocolAt
                context.framework.eprProtocol context.framework.selectedRegime)
  | .protocolReadoutRequirement =>
      context.framework.ProtocolReadoutRequiresArbitraryReplication
  | .protocolSignallingRequirement =>
      context.framework.ProtocolSignallingRequiresRemoteReadout
  | .polarizationAmplifierSetup =>
      context.framework.PolarizationAmplifierSetup
  | .unitaryOutputUniqueness =>
      context.framework.UnitaryOutputUniqueness
  | .linearSuperpositionCalculation =>
      context.framework.LinearSuperpositionOutputCalculation
  | .apparatusRecordCaseCalculation =>
      context.framework.ApparatusRecordCaseCalculation
  | .requiredCloneOutputCalculation =>
      context.framework.RequiredCloneOutputCalculation
  | .outputMismatchCalculation =>
      context.framework.OutputMismatchCalculation
  | .arbitraryAmplifierExcluded =>
      ¬(context.framework.toLinearStateReplicationContext
        |>.ArbitraryStateReplicatorAt context.framework.sharedReplicationModel)
  | .sharedLinearReplicationObstruction =>
      context.framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          context.framework.sharedReplicationModel
  | .eprCloningSchemeFailure =>
      context.framework.EstablishedEPRCloningSchemeFailure
  | .specialStateScope =>
      context.framework.SpecialStateScope
  | .allQuantumSystemsGeneralization =>
      context.framework.AllQuantumSystemsGeneralization
  | .scopeAssessment =>
      context.framework.EstablishedScopeAssessment
  | .stimulatedEmissionSetup =>
      context.framework.StimulatedEmissionSetup
  | .stimulatedEmissionNoiseCalculation =>
      context.framework.StimulatedEmissionNoiseCalculation
  | .randomEmissionPreclusion =>
      context.framework.RandomEmissionPrecludesPerfectAmplification
  | .randomCompanionCalculation =>
      context.framework.RandomCompanionPrediction
  | .stimulatedEmissionNotPerfectAmplifier =>
      ¬context.framework.perfectQuantumAmplifierAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime
  | .randomCompanionPrediction =>
      context.framework.eachPerfectCloneHasRandomCompanionAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime
  | .replicationExperimentStatus =>
      context.framework.replicationExperimentUnderwayAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime
  | .stimulatedEmissionAssessment =>
      context.framework.EstablishedStimulatedEmissionAssessment
  | .completePaperResult =>
      context.framework.CompletePaperResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- The apparatus source atom carries actual overlap, density, and purity. -/
theorem apparatus_case_atom_retains_actual_reduced_photon_density
    (context : SemanticContext T)
    (setup : context.interpretAtom .polarizationAmplifierSetup)
    (cases : context.interpretAtom .apparatusRecordCaseCalculation) :
    context.framework.SourceApparatusRecordDensityCalculationAt ∧
      context.framework.apparatusRecordDensity.SourceRecordOverlapAt ∧
        context.framework.apparatusRecordDensity.SourceReducedPhotonDensityAt ∧
          context.framework.apparatusRecordDensity.SourceReducedPhotonPurityAt := by
  classical
  by_cases equalRecords :
      context.framework.apparatusRecordsEqualAt
        context.framework.verticalApparatusRecord
          context.framework.horizontalApparatusRecord
            context.framework.selectedRegime
  · have source := ((cases setup).2.1 equalRecords).2.1
    exact ⟨source, source.2.2.2.1, source.2.2.2.2.1,
      source.2.2.2.2.2⟩
  · have source := (cases setup).2.2 equalRecords
    exact ⟨source, source.2.2.2.1, source.2.2.2.2.1,
      source.2.2.2.2.2⟩

/-- Equal apparatus records preserve actual unit-overlap photon coherence. -/
theorem apparatus_case_atom_retains_unit_overlap_and_pure_reduced_state
    (context : SemanticContext T)
    (setup : context.interpretAtom .polarizationAmplifierSetup)
    (cases : context.interpretAtom .apparatusRecordCaseCalculation)
    (equalRecords :
      context.framework.apparatusRecordsEqualAt
        context.framework.verticalApparatusRecord
          context.framework.horizontalApparatusRecord
            context.framework.selectedRegime) :
    context.framework.SourceApparatusRecordDensityCalculationAt ∧
      Complex.normSq context.framework.apparatusRecordDensity.recordOverlap = 1 ∧
        context.framework.apparatusRecordDensity.reducedPhotonPurity = 1 :=
  context.framework
    |>.equal_apparatus_records_retain_coherent_pure_reduced_photon_state
      setup cases equalRecords

/-- The actual represented photon-pair density is pure in the equal-record branch. -/
theorem apparatus_case_atom_retains_actual_pure_pair
    (context : SemanticContext T)
    (setup : context.interpretAtom .polarizationAmplifierSetup)
    (cases : context.interpretAtom .apparatusRecordCaseCalculation)
    (equalRecords : context.framework.apparatusRecordsEqualAt
      context.framework.verticalApparatusRecord context.framework.horizontalApparatusRecord
        context.framework.selectedRegime) :
    PhysicsLogic.Framework.FiniteQuantumState.IsPure
      (context.framework.photonPairDensityAt context.framework.linearSuperpositionOutput) :=
  context.framework.equal_record_case_derives_actual_pair_purity setup cases equalRecords

/-- Physically distinguishable apparatus records give actual purity below one. -/
theorem apparatus_case_atom_retains_distinguishable_record_and_mixed_state
    (context : SemanticContext T)
    (setup : context.interpretAtom .polarizationAmplifierSetup)
    (cases : context.interpretAtom .apparatusRecordCaseCalculation)
    (distinctRecords : context.framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt) :
    context.framework.reducedPhotonOutputMixedAt
          context.framework.linearSuperpositionOutput
            context.framework.selectedRegime ∧
      context.framework.SourceApparatusRecordDensityCalculationAt ∧
        context.framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt ∧
          context.framework.apparatusRecordDensity.reducedPhotonPurity < 1 :=
  context.framework
    |>.distinct_apparatus_records_retain_actual_mixed_reduced_photon_state
      setup cases distinctRecords

/-- The imported p. 803 claim has one incoming photon and real probabilities. -/
theorem emission_noise_atom_retains_actual_single_photon_probabilities
    (context : SemanticContext T)
    (setup : context.interpretAtom .stimulatedEmissionSetup)
    (noise : context.interpretAtom .stimulatedEmissionNoiseCalculation) :
    context.framework.incomingPhotonCountAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime = 1 ∧
      0 < context.framework.stimulatedEmissionProbabilityValueAt
          context.framework.stimulatedEmissionProcess
            context.framework.selectedRegime ∧
        context.framework.stimulatedEmissionProbabilityValueAt
            context.framework.stimulatedEmissionProcess
              context.framework.selectedRegime ≤ 1 ∧
          context.framework.spontaneousEmissionProbabilityValueAt
              context.framework.stimulatedEmissionProcess
                context.framework.selectedRegime =
            context.framework.stimulatedEmissionProbabilityValueAt
              context.framework.stimulatedEmissionProcess
                context.framework.selectedRegime :=
  context.framework
    |>.quoted_noise_calculation_retains_one_photon_equal_probabilities
      setup noise

/-- Source-level randomness retains two actual polarization probabilities. -/
theorem emission_noise_atom_retains_nontrivial_random_polarization
    (context : SemanticContext T)
    (setup : context.interpretAtom .stimulatedEmissionSetup)
    (noise : context.interpretAtom .stimulatedEmissionNoiseCalculation) :
    0 < context.framework.spontaneousPolarizationProbabilityValueAt
          context.framework.stimulatedEmissionProcess
            context.framework.verticalPolarization
              context.framework.verticalPolarization
                context.framework.selectedRegime ∧
      0 < context.framework.spontaneousPolarizationProbabilityValueAt
          context.framework.stimulatedEmissionProcess
            context.framework.verticalPolarization
              context.framework.horizontalPolarization
                context.framework.selectedRegime := by
  have random := context.framework
    |>.quoted_noise_calculation_retains_input_independent_polarization
      setup noise
  exact ⟨random.1, random.2.1⟩

/-- The predicted companion atom requires an actual clone and equal counts. -/
theorem companion_prediction_atom_retains_nonvacuous_one_for_one_counts
    (context : SemanticContext T)
    (companion : context.interpretAtom .randomCompanionPrediction) :
    0 < context.framework.stimulatedCloneCountAt
          context.framework.stimulatedEmissionProcess
            context.framework.selectedRegime ∧
      context.framework.randomSpontaneousPhotonCountAt
          context.framework.stimulatedEmissionProcess
            context.framework.selectedRegime =
        context.framework.stimulatedCloneCountAt
          context.framework.stimulatedEmissionProcess
            context.framework.selectedRegime :=
  ⟨companion.1, companion.2.1⟩

/-- The completed source assessment retains the entire photon-count claim. -/
theorem emission_assessment_atom_retains_actual_probability_and_counts
    (context : SemanticContext T)
    (assessment : context.interpretAtom .stimulatedEmissionAssessment) :
    context.framework.incomingPhotonCountAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime = 1 ∧
      0 < context.framework.stimulatedEmissionProbabilityValueAt
          context.framework.stimulatedEmissionProcess
            context.framework.selectedRegime ∧
        context.framework.spontaneousEmissionProbabilityValueAt
            context.framework.stimulatedEmissionProcess
              context.framework.selectedRegime =
          context.framework.stimulatedEmissionProbabilityValueAt
            context.framework.stimulatedEmissionProcess
              context.framework.selectedRegime ∧
          0 < context.framework.stimulatedCloneCountAt
              context.framework.stimulatedEmissionProcess
                context.framework.selectedRegime ∧
            context.framework.randomSpontaneousPhotonCountAt
                context.framework.stimulatedEmissionProcess
                  context.framework.selectedRegime =
              context.framework.stimulatedCloneCountAt
                context.framework.stimulatedEmissionProcess
                  context.framework.selectedRegime :=
  context.framework
    |>.established_emission_assessment_retains_one_for_one_photon_counts
      assessment

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem amplification_readout_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.StokesReadoutCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .amplificationReadout := by
  have calculationClaim := atomClaim context .stokesCalculation
    .stokesReadoutCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom readoutRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStokesCalculation, .deriveReadoutConsequence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStokesCalculation
        .stokesCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveReadoutConsequence
        [.stokesCalculation] .readoutConsequence (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.stokesCalculation] premises .stokesCalculation
          .stokesReadoutCalculation (by simp) (by rfl)
      exact atomClaim context .readoutConsequence
        .amplificationReadoutConsequence (by rfl)
        (context.framework.stokes_calculation_establishes_readout_consequence
          calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds readoutRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .amplificationReadout readoutRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem conditional_epr_threat_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EPRCloningProtocolSetup)
    (conditionalReadout :
      context.framework.CloningWouldEnableRemoteChoiceReadout)
    (conditionalSignal :
      context.framework.RemoteChoiceReadoutWouldEnableSignalling) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conditionalEprSignallingThreat := by
  have setupClaim := atomClaim context .eprSetup .eprProtocolSetup
    (by rfl) setup
  have readoutClaim := atomClaim context .conditionalReadout
    .cloningConditionalReadout (by rfl) conditionalReadout
  have signalClaim := atomClaim context .conditionalSignal
    .readoutConditionalSignal (by rfl) conditionalSignal
  have stepsSound :
      argument.StepsSound context.interpretAtom eprThreatRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEprSetup, .supplyConditionalReadout,
        .supplyConditionalSignal, .deriveConditionalEprThreat]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEprSetup
        .eprSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyConditionalReadout
        .conditionalReadout (by decide) readoutClaim
    · exact certifyPremiseFreeStep context .supplyConditionalSignal
        .conditionalSignal (by decide) signalClaim
    · apply certifyPremiseAwareStep context .deriveConditionalEprThreat
        [.eprSetup, .conditionalReadout, .conditionalSignal]
          .eprThreat (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.eprSetup, .conditionalReadout, .conditionalSignal]
          premises .eprSetup .eprProtocolSetup (by simp) (by rfl)
      have readoutFromPremises := atomOfPremise context
        [.eprSetup, .conditionalReadout, .conditionalSignal]
          premises .conditionalReadout .cloningConditionalReadout
            (by simp) (by rfl)
      have signalFromPremises := atomOfPremise context
        [.eprSetup, .conditionalReadout, .conditionalSignal]
          premises .conditionalSignal .readoutConditionalSignal
            (by simp) (by rfl)
      exact atomClaim context .eprThreat .conditionalEprThreat (by rfl)
        ⟨setupFromPremises, readoutFromPremises, signalFromPremises,
          fun replicator =>
            signalFromPremises setupFromPremises
              (readoutFromPremises setupFromPremises replicator)⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprThreatRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .conditionalEprSignallingThreat eprThreatRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem linearity_replication_obstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PolarizationAmplifierSetup)
    (unique : context.framework.UnitaryOutputUniqueness)
    (linearCalculation :
      context.framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : context.framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : context.framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : context.framework.OutputMismatchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearityReplicationObstruction := by
  have setupClaim := atomClaim context .amplifierSetup
    .polarizationAmplifierSetup (by rfl) setup
  have uniqueClaim := atomClaim context .unitaryUniqueness
    .unitaryOutputUniqueness (by rfl) unique
  have linearClaim := atomClaim context .linearCalculation
    .linearSuperpositionCalculation (by rfl) linearCalculation
  have apparatusClaim := atomClaim context .apparatusCases
    .apparatusRecordCaseCalculation (by rfl) apparatusCases
  have requiredClaim := atomClaim context .requiredCloneCalculation
    .requiredCloneOutputCalculation (by rfl) requiredCalculation
  have mismatchClaim := atomClaim context .mismatchCalculation
    .outputMismatchCalculation (by rfl) mismatchCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom linearityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAmplifierSetup, .stateUnitaryOutputUniqueness,
        .supplyLinearCalculation, .supplyApparatusCases,
        .supplyRequiredCloneCalculation, .supplyMismatchCalculation,
        .deriveNoArbitraryAmplifier, .realizeSharedObstruction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAmplifierSetup
        .amplifierSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateUnitaryOutputUniqueness
        .unitaryUniqueness (by decide) uniqueClaim
    · exact certifyPremiseFreeStep context .supplyLinearCalculation
        .linearCalculation (by decide) linearClaim
    · exact certifyPremiseFreeStep context .supplyApparatusCases
        .apparatusCases (by decide) apparatusClaim
    · exact certifyPremiseFreeStep context .supplyRequiredCloneCalculation
        .requiredCloneCalculation (by decide) requiredClaim
    · exact certifyPremiseFreeStep context .supplyMismatchCalculation
        .mismatchCalculation (by decide) mismatchClaim
    · apply certifyPremiseAwareStep context .deriveNoArbitraryAmplifier
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          .noArbitraryAmplifier (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .amplifierSetup .polarizationAmplifierSetup
            (by simp) (by rfl)
      have uniqueFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .unitaryUniqueness .unitaryOutputUniqueness
            (by simp) (by rfl)
      have linearFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .linearCalculation .linearSuperpositionCalculation
            (by simp) (by rfl)
      have apparatusFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .apparatusCases .apparatusRecordCaseCalculation
            (by simp) (by rfl)
      have requiredFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .requiredCloneCalculation .requiredCloneOutputCalculation
            (by simp) (by rfl)
      have mismatchFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .mismatchCalculation .outputMismatchCalculation
            (by simp) (by rfl)
      have established :=
        context.framework.arbitrary_polarization_amplifier_is_excluded
          setupFromPremises uniqueFromPremises linearFromPremises
            apparatusFromPremises requiredFromPremises mismatchFromPremises
      exact atomClaim context .noArbitraryAmplifier .arbitraryAmplifierExcluded
        (by rfl)
        (context.framework.toLinearStateReplicationContext
          |>.established_obstruction_excludes_arbitrary_state_replication
            established)
    · apply certifyPremiseAwareStep context .realizeSharedObstruction
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          .sharedObstruction (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .amplifierSetup .polarizationAmplifierSetup
            (by simp) (by rfl)
      have uniqueFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .unitaryUniqueness .unitaryOutputUniqueness
            (by simp) (by rfl)
      have linearFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .linearCalculation .linearSuperpositionCalculation
            (by simp) (by rfl)
      have apparatusFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .apparatusCases .apparatusRecordCaseCalculation
            (by simp) (by rfl)
      have requiredFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .requiredCloneCalculation .requiredCloneOutputCalculation
            (by simp) (by rfl)
      have mismatchFromPremises := atomOfPremise context
        [.amplifierSetup, .unitaryUniqueness, .linearCalculation,
          .apparatusCases, .requiredCloneCalculation, .mismatchCalculation]
          premises .mismatchCalculation .outputMismatchCalculation
            (by simp) (by rfl)
      exact atomClaim context .sharedObstruction
        .sharedLinearReplicationObstruction (by rfl)
        (context.framework.arbitrary_polarization_amplifier_is_excluded
          setupFromPremises uniqueFromPremises linearFromPremises
            apparatusFromPremises requiredFromPremises mismatchFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .linearityReplicationObstruction linearityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem epr_scheme_failure_route_is_semantically_realized
    (context : SemanticContext T)
    (threatCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalEprSignallingThreat)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (readoutRequiresCloning :
      context.framework.ProtocolReadoutRequiresArbitraryReplication)
    (signalRequiresReadout :
      context.framework.ProtocolSignallingRequiresRemoteReadout) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprSchemeFailure := by
  have readoutRequirementClaim := atomClaim context .readoutRequirement
    .protocolReadoutRequirement (by rfl) readoutRequiresCloning
  have signallingRequirementClaim := atomClaim context .signallingRequirement
    .protocolSignallingRequirement (by rfl) signalRequiresReadout
  have stepsSound :
      argument.StepsSound context.interpretAtom eprFailureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReadoutRequirement, .stateSignallingRequirement,
        .deriveEprFailure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReadoutRequirement
        .readoutRequirement (by decide) readoutRequirementClaim
    · exact certifyPremiseFreeStep context .stateSignallingRequirement
        .signallingRequirement (by decide) signallingRequirementClaim
    · apply certifyPremiseAwareStep context .deriveEprFailure
        [.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement]
          .eprFailure (by decide)
      intro premises
      have threatFromPremises := atomOfPremise context
        [.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement]
          premises .eprThreat .conditionalEprThreat (by simp) (by rfl)
      have excludedFromPremises := atomOfPremise context
        [.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement]
          premises .noArbitraryAmplifier .arbitraryAmplifierExcluded
            (by simp) (by rfl)
      have readoutFromPremises := atomOfPremise context
        [.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement]
          premises .readoutRequirement .protocolReadoutRequirement
            (by simp) (by rfl)
      have signallingFromPremises := atomOfPremise context
        [.eprThreat, .noArbitraryAmplifier, .readoutRequirement,
          .signallingRequirement]
          premises .signallingRequirement .protocolSignallingRequirement
            (by simp) (by rfl)
      exact atomClaim context .eprFailure .eprCloningSchemeFailure
        (by rfl)
        (context.framework.no_cloning_blocks_the_selected_epr_signalling_scheme
          threatFromPremises.1 threatFromPremises.2.1
            threatFromPremises.2.2.1 readoutFromPremises
              signallingFromPremises excludedFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprFailureRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.conditionalEprSignallingThreat, .linearityReplicationObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact threatCertificate
    · exact linearityCertificate
  exact certifyRoute context .eprSchemeFailure eprFailureRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem replication_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (specialScope : context.framework.SpecialStateScope)
    (generalization : context.framework.AllQuantumSystemsGeneralization) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .replicationScope := by
  have specialClaim := atomClaim context .specialScope .specialStateScope
    (by rfl) specialScope
  have generalClaim := atomClaim context .allSystemsGeneralization
    .allQuantumSystemsGeneralization (by rfl) generalization
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpecialScope, .supplyAllSystemsGeneralization,
        .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpecialScope
        .specialScope (by decide) specialClaim
    · exact certifyPremiseFreeStep context .supplyAllSystemsGeneralization
        .allSystemsGeneralization (by decide) generalClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.noArbitraryAmplifier, .specialScope, .allSystemsGeneralization]
          .scopeResult (by decide)
      intro premises
      have excludedFromPremises := atomOfPremise context
        [.noArbitraryAmplifier, .specialScope, .allSystemsGeneralization]
          premises .noArbitraryAmplifier .arbitraryAmplifierExcluded
            (by simp) (by rfl)
      have specialFromPremises := atomOfPremise context
        [.noArbitraryAmplifier, .specialScope, .allSystemsGeneralization]
          premises .specialScope .specialStateScope (by simp) (by rfl)
      have generalizationFromPremises := atomOfPremise context
        [.noArbitraryAmplifier, .specialScope, .allSystemsGeneralization]
          premises .allSystemsGeneralization .allQuantumSystemsGeneralization
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopeAssessment (by rfl)
        (context.framework
          |>.photon_obstruction_preserves_special_scope_and_generalizes
            specialFromPremises generalizationFromPremises
              excludedFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearityReplicationObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact linearityCertificate
  exact certifyRoute context .replicationScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stimulated_emission_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.StimulatedEmissionSetup)
    (noise : context.framework.StimulatedEmissionNoiseCalculation)
    (preclusion : context.framework.RandomEmissionPrecludesPerfectAmplification)
    (prediction : context.framework.RandomCompanionPrediction)
    (experiment :
      context.framework.replicationExperimentUnderwayAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stimulatedEmissionAssessment := by
  have setupClaim := atomClaim context .emissionSetup .stimulatedEmissionSetup
    (by rfl) setup
  have noiseClaim := atomClaim context .emissionNoise
    .stimulatedEmissionNoiseCalculation (by rfl) noise
  have preclusionClaim := atomClaim context .emissionPreclusion
    .randomEmissionPreclusion (by rfl) preclusion
  have companionCalculationClaim := atomClaim context .companionCalculation
    .randomCompanionCalculation (by rfl) prediction
  have experimentClaim := atomClaim context .experimentStatus
    .replicationExperimentStatus (by rfl) experiment
  have stepsSound :
      argument.StepsSound context.interpretAtom emissionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEmissionSetup, .supplyEmissionNoise,
        .stateEmissionPreclusion, .stateCompanionCalculation,
        .deriveEmissionNotAmplifier, .deriveCompanionPrediction,
        .recordExperimentStatus, .deriveEmissionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEmissionSetup
        .emissionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEmissionNoise
        .emissionNoise (by decide) noiseClaim
    · exact certifyPremiseFreeStep context .stateEmissionPreclusion
        .emissionPreclusion (by decide) preclusionClaim
    · exact certifyPremiseFreeStep context .stateCompanionCalculation
        .companionCalculation (by decide) companionCalculationClaim
    · apply certifyPremiseAwareStep context .deriveEmissionNotAmplifier
        [.emissionSetup, .emissionNoise, .emissionPreclusion]
          .emissionNotAmplifier (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionPreclusion]
          premises .emissionSetup .stimulatedEmissionSetup (by simp) (by rfl)
      have noiseFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionPreclusion]
          premises .emissionNoise .stimulatedEmissionNoiseCalculation
            (by simp) (by rfl)
      have preclusionFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionPreclusion]
          premises .emissionPreclusion .randomEmissionPreclusion
            (by simp) (by rfl)
      have calculated := noiseFromPremises setupFromPremises
      exact atomClaim context .emissionNotAmplifier
        .stimulatedEmissionNotPerfectAmplifier (by rfl)
        (preclusionFromPremises calculated.1 calculated.2)
    · apply certifyPremiseAwareStep context .deriveCompanionPrediction
        [.emissionSetup, .emissionNoise, .companionCalculation]
          .companionPrediction (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .companionCalculation]
          premises .emissionSetup .stimulatedEmissionSetup (by simp) (by rfl)
      have noiseFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .companionCalculation]
          premises .emissionNoise .stimulatedEmissionNoiseCalculation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .companionCalculation]
          premises .companionCalculation .randomCompanionCalculation
            (by simp) (by rfl)
      have calculated := noiseFromPremises setupFromPremises
      exact atomClaim context .companionPrediction .randomCompanionPrediction
        (by rfl)
        (calculationFromPremises calculated.1 calculated.2)
    · exact certifyPremiseFreeStep context .recordExperimentStatus
        .experimentStatus (by decide) experimentClaim
    · apply certifyPremiseAwareStep context .deriveEmissionResult
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          .emissionResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          premises .emissionSetup .stimulatedEmissionSetup (by simp) (by rfl)
      have noiseFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          premises .emissionNoise .stimulatedEmissionNoiseCalculation
            (by simp) (by rfl)
      have excludedFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          premises .emissionNotAmplifier
            .stimulatedEmissionNotPerfectAmplifier (by simp) (by rfl)
      have companionFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          premises .companionPrediction .randomCompanionPrediction
            (by simp) (by rfl)
      have experimentFromPremises := atomOfPremise context
        [.emissionSetup, .emissionNoise, .emissionNotAmplifier,
          .companionPrediction, .experimentStatus]
          premises .experimentStatus .replicationExperimentStatus
            (by simp) (by rfl)
      rcases noiseFromPremises setupFromPremises with
        ⟨equalProbability, randomPolarization⟩
      exact atomClaim context .emissionResult .stimulatedEmissionAssessment
        (by rfl)
        ⟨setupFromPremises, equalProbability, randomPolarization,
          excludedFromPremises, companionFromPremises, experimentFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds emissionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .stimulatedEmissionAssessment emissionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (linearityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearityReplicationObstruction)
    (eprThreatCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conditionalEprSignallingThreat)
    (eprFailureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .eprSchemeFailure)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .replicationScope)
    (emissionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stimulatedEmissionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .deriveCompleteResult
      [.sharedObstruction, .eprFailure, .scopeResult, .emissionResult]
        .completeResult (by decide)
    intro premises
    have sharedFromPremises := atomOfPremise context
      [.sharedObstruction, .eprFailure, .scopeResult, .emissionResult]
        premises .sharedObstruction .sharedLinearReplicationObstruction
          (by simp) (by rfl)
    have eprFailureFromPremises := atomOfPremise context
      [.sharedObstruction, .eprFailure, .scopeResult, .emissionResult]
        premises .eprFailure .eprCloningSchemeFailure (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.sharedObstruction, .eprFailure, .scopeResult, .emissionResult]
        premises .scopeResult .scopeAssessment (by simp) (by rfl)
    have emissionFromPremises := atomOfPremise context
      [.sharedObstruction, .eprFailure, .scopeResult, .emissionResult]
        premises .emissionResult .stimulatedEmissionAssessment
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework.complete_logic_from_independent_routes
        sharedFromPremises eprFailureFromPremises scopeFromPremises
          emissionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearityReplicationObstruction, .eprSchemeFailure,
        .replicationScope, .stimulatedEmissionAssessment,
        .conditionalEprSignallingThreat]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact linearityCertificate
    · exact eprFailureCertificate
    · exact scopeCertificate
    · exact emissionCertificate
    · exact eprThreatCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (stokesCalculation : context.framework.StokesReadoutCalculation)
    (eprSetup : context.framework.EPRCloningProtocolSetup)
    (conditionalReadout :
      context.framework.CloningWouldEnableRemoteChoiceReadout)
    (conditionalSignal :
      context.framework.RemoteChoiceReadoutWouldEnableSignalling)
    (readoutRequiresCloning :
      context.framework.ProtocolReadoutRequiresArbitraryReplication)
    (signalRequiresReadout :
      context.framework.ProtocolSignallingRequiresRemoteReadout)
    (amplifierSetup : context.framework.PolarizationAmplifierSetup)
    (unique : context.framework.UnitaryOutputUniqueness)
    (linearCalculation :
      context.framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : context.framework.ApparatusRecordCaseCalculation)
    (requiredCalculation :
      context.framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : context.framework.OutputMismatchCalculation)
    (specialScope : context.framework.SpecialStateScope)
    (generalization : context.framework.AllQuantumSystemsGeneralization)
    (emissionSetup : context.framework.StimulatedEmissionSetup)
    (noise : context.framework.StimulatedEmissionNoiseCalculation)
    (preclusion :
      context.framework.RandomEmissionPrecludesPerfectAmplification)
    (prediction : context.framework.RandomCompanionPrediction)
    (experiment :
      context.framework.replicationExperimentUnderwayAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have readoutCertificate :=
    amplification_readout_route_is_semantically_realized context
      stokesCalculation
  have eprThreatCertificate :=
    conditional_epr_threat_route_is_semantically_realized context eprSetup
      conditionalReadout conditionalSignal
  have linearityCertificate :=
    linearity_replication_obstruction_route_is_semantically_realized
      context amplifierSetup unique linearCalculation apparatusCases
        requiredCalculation mismatchCalculation
  have eprFailureCertificate :=
    epr_scheme_failure_route_is_semantically_realized context
      eprThreatCertificate linearityCertificate readoutRequiresCloning
        signalRequiresReadout
  have scopeCertificate :=
    replication_scope_route_is_semantically_realized context
      linearityCertificate specialScope generalization
  have emissionCertificate :=
    stimulated_emission_route_is_semantically_realized context emissionSetup
      noise preclusion prediction experiment
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context
      linearityCertificate eprThreatCertificate eprFailureCertificate
        scopeCertificate emissionCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.amplificationReadout, .conditionalEprSignallingThreat,
      .linearityReplicationObstruction, .eprSchemeFailure,
      .replicationScope, .stimulatedEmissionAssessment, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readoutCertificate
  · exact eprThreatCertificate
  · exact linearityCertificate
  · exact eprFailureCertificate
  · exact scopeCertificate
  · exact emissionCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (stokesCalculation : context.framework.StokesReadoutCalculation)
    (eprSetup : context.framework.EPRCloningProtocolSetup)
    (conditionalReadout :
      context.framework.CloningWouldEnableRemoteChoiceReadout)
    (conditionalSignal :
      context.framework.RemoteChoiceReadoutWouldEnableSignalling)
    (readoutRequiresCloning :
      context.framework.ProtocolReadoutRequiresArbitraryReplication)
    (signalRequiresReadout :
      context.framework.ProtocolSignallingRequiresRemoteReadout)
    (amplifierSetup : context.framework.PolarizationAmplifierSetup)
    (unique : context.framework.UnitaryOutputUniqueness)
    (linearCalculation :
      context.framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : context.framework.ApparatusRecordCaseCalculation)
    (requiredCalculation :
      context.framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : context.framework.OutputMismatchCalculation)
    (specialScope : context.framework.SpecialStateScope)
    (generalization : context.framework.AllQuantumSystemsGeneralization)
    (emissionSetup : context.framework.StimulatedEmissionSetup)
    (noise : context.framework.StimulatedEmissionNoiseCalculation)
    (preclusion :
      context.framework.RandomEmissionPrecludesPerfectAmplification)
    (prediction : context.framework.RandomCompanionPrediction)
    (experiment :
      context.framework.replicationExperimentUnderwayAt
        context.framework.stimulatedEmissionProcess
          context.framework.selectedRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context stokesCalculation eprSetup
    conditionalReadout conditionalSignal readoutRequiresCloning
      signalRequiresReadout amplifierSetup unique linearCalculation
        apparatusCases requiredCalculation mismatchCalculation specialScope
          generalization emissionSetup noise preclusion prediction experiment

end SemanticContext

end PhysicsLogic.Papers.WoottersZurek1982
