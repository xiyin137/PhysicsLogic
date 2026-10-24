import PhysicsLogic.Papers.MerminWagner1966
import PhysicsLogic.Papers.MerminWagner1966.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Mermin-Wagner 1966

Every source-map atom is interpreted by the value-bearing Mermin-Wagner
semantics. The main certificate reconstructs each operator, finite-volume,
thermodynamic, infrared, and spontaneous-limit dependency. The qualification
certificate separately retains the finite-second-moment weakening, axial
anisotropic exception, and nonmagnetic/classical comparisons.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MerminWagner1966

open Filter Topology
open PhysicsLogic.Logic

structure SemanticContext where
  model : Model

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom -> Prop
  | .sourceScopeHolds =>
      SourceScope context.model
  | .orderingChannelsAreSelected =>
      OrderingChannelSetupAt context.model
  | .operatorAveragesExist =>
      forall spinCount channel field waveNumber,
        0 < spinCount ->
          SmallNonzeroField field ->
            FirstBrillouinZoneAt context.model waveNumber ->
              OperatorAveragesExistAt context.model (.finite spinCount) channel
                field waveNumber
  | .bogoliubovCalculationHolds =>
      forall spinCount channel field waveNumber,
        0 < spinCount ->
          SmallNonzeroField field ->
            FirstBrillouinZoneAt context.model waveNumber ->
              BogoliubovCalculationAt context.model (.finite spinCount) channel
                field waveNumber
  | .bogoliubovInequalityHolds =>
      forall spinCount channel field waveNumber,
        0 < spinCount ->
          SmallNonzeroField field ->
            FirstBrillouinZoneAt context.model waveNumber ->
              BogoliubovInequalityAt context.model (.finite spinCount) channel
                field waveNumber
  | .finiteModeInputsHold =>
      FiniteModeInputsAt context.model
  | .finiteEstimateCalculationHolds =>
      FiniteEstimateCalculationAt context.model
  | .finiteBogoliubovPackageHolds =>
      forall channel field,
        SmallNonzeroField field ->
          FiniteVolumeBogoliubovPackageAt context.model channel field
  | .thermodynamicTransferHolds =>
      forall channel, ThermodynamicEquationTransferAt context.model channel
  | .infiniteVolumeEquationHolds =>
      forall channel field,
        SmallNonzeroField field ->
          EquationTwelveAt context.model channel field
  | .infraredCalculationHolds =>
      forall channel,
        LowDimensionalInfraredCalculationAt context.model channel
  | .dimensionSpecificBoundsHold =>
      forall channel,
        (context.model.dimension = 2 ->
          (forall field,
            SmallNonzeroField field ->
              EquationThirteenAt context.model channel field) /\
            TwoDimensionalSmallFieldBoundAt context.model channel) /\
          (context.model.dimension = 1 ->
            (forall field,
              SmallNonzeroField field ->
                EquationFourteenAt context.model channel field) /\
              OneDimensionalSmallFieldBoundAt context.model channel)
  | .magneticOrderExpectationIsSuppressed =>
      forall channel,
        Tendsto
          (fun field =>
            context.model.magnetization .thermodynamic channel field)
          (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0)
  | .spontaneousLimitHolds =>
      forall channel, SpontaneousLimitAt context.model channel
  | .ferromagneticOrderIsAbsent =>
      NoMagneticOrderAt context.model .ferromagnetic
  | .antiferromagneticOrderIsAbsent =>
      NoMagneticOrderAt context.model .antiferromagnetic
  | .bothMagneticOrdersAreAbsent =>
      NoMagneticOrderAt context.model .ferromagnetic /\
        NoMagneticOrderAt context.model .antiferromagnetic
  | .secondMomentQualificationHolds =>
      forall model,
        FiniteSecondMomentExchange model -> AdmissibleExchange model
  | .axialAnisotropicScopeHolds =>
      AxialAnisotropicSourceScope context.model
  | .axialAnisotropicCalculationHolds =>
      AxialAnisotropicNoOrderCalculationAt context.model
  | .axialMagneticOrderIsAbsent =>
      forall channel, NoMagneticOrderAt context.model channel
  | .otherOrderAndSusceptibilityRemainPossible =>
      Not (forall model : Model,
        NoMagneticOrderAt model .ferromagnetic ->
          NoCrystallineOrder model /\ NoOtherOrder model /\
            Not (model.susceptibilityDivergesAtZeroField .ferromagnetic))
  | .crystallineComparisonCalculationHolds =>
      CrystallineComparisonCalculationAt context.model
  | .classicalSpinComparisonCalculationHolds =>
      ClassicalSpinComparisonCalculationAt context.model
  | .qualifiedScopeConclusionHolds =>
      (forall model,
        FiniteSecondMomentExchange model -> AdmissibleExchange model) /\
        (forall channel, NoMagneticOrderAt context.model channel) /\
          Not (forall model : Model,
            NoMagneticOrderAt model .ferromagnetic ->
              NoCrystallineOrder model /\ NoOtherOrder model /\
                Not (model.susceptibilityDivergesAtZeroField
                  .ferromagnetic)) /\
            CrystallineComparisonCalculationAt context.model /\
              ClassicalSpinComparisonCalculationAt context.model

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

theorem spontaneous_atom_retains_common_finite_volume_and_field_limits
    (context : SemanticContext)
    (scope : context.interpretAtom .sourceScopeHolds)
    (spontaneous : context.interpretAtom .spontaneousLimitHolds)
    (channel : OrderChannel) :
    ThermodynamicMagnetizationLimitAt context.model channel ∧
      (magneticObservableFamily context.model channel).HasFirstThenSecondLimitAt
        (context.model.spontaneousMagnetization channel) :=
  an_established_magnetic_order_retains_the_actual_finite_volume_family
    context.model channel (context.model.spontaneousMagnetization channel)
      (spontaneous_limit_realizes_selected_volume_then_field_order context.model channel scope (spontaneous channel))

/-- The certified source-scope atom contains actual lattice-exchange physics. -/
theorem source_scope_atom_retains_physical_exchange_support_or_convergence
    (context : SemanticContext)
    (scope : context.interpretAtom .sourceScopeHolds) :
    (0 < context.model.interactionRange ∧
      ∀ displacement,
        displacement.length = context.model.dimension →
          context.model.interactionRange ^ 2 <
              latticeDisplacementSquared displacement →
            context.model.exchangeAt displacement = 0) ∨
      (HasSum (exchangeSecondMomentTerm context.model)
          context.model.exchangeSecondMoment ∧
        0 ≤ context.model.exchangeSecondMoment) :=
  source_scope_retains_physical_exchange_support_or_convergence
    context.model scope

/-- The setup atom retains the physical origin and actual operator equations. -/
theorem ordering_atom_retains_dimension_correct_origin_and_source_operators
    (context : SemanticContext)
    (ordering : context.interpretAtom .orderingChannelsAreSelected)
    (spinCount : Nat) (positive : 0 < spinCount)
    (bipartite : spinCount % 2 = 0) :
    context.model.exchangeAt
          (zeroLatticeDisplacement context.model.dimension) = 0 /\
      SourceFiniteBravaisBoxAt context.model spinCount /\
        SourceFiniteSpinAlgebraAt context.model spinCount /\
          SourceSpinAndExchangeFourierAt context.model spinCount /\
            SourceOrderingFieldAt context.model spinCount /\
              forall channel field,
                SourceHeisenbergHamiltonianAt context.model spinCount channel
                  field := by
  exact
    ⟨ordering.2.2.1.2.1,
      ordering_setup_retains_heisenberg_hamiltonian_spin_algebra_and_fourier
        context.model ordering spinCount positive bipartite⟩

/-- The certified average atom also retains Gibbs and spectral source physics. -/
theorem operator_average_atom_retains_source_gibbs_and_bogoliubov_construction
    (context : SemanticContext)
    (averages : context.interpretAtom .operatorAveragesExist)
    (spinCount : Nat) (channel : OrderChannel) (field waveNumber : Real)
    (positive : 0 < spinCount) (small : SmallNonzeroField field)
    (inZone : FirstBrillouinZoneAt context.model waveNumber) :
    SourceGibbsThermalStateAt context.model spinCount channel field /\
      SourceBogoliubovSpectralInnerProductAt context.model spinCount channel
          field /\
        SourceBogoliubovInnerProductIdentitiesAt context.model spinCount
            channel field /\
          ∀ selectedWaveVector ∈
            (context.model.sourceOperatorsAt spinCount).reciprocalWaveVectors,
            SourceSelectedBogoliubovOperatorsAt context.model spinCount
                channel selectedWaveVector /\
              SourceSelectedBogoliubovReadoutAt context.model spinCount channel
                field selectedWaveVector :=
  operator_averages_retain_gibbs_spectral_inner_product_and_selected_readouts
    context.model spinCount channel field waveNumber
      (averages spinCount channel field waveNumber positive small inZone)

/-- The certified Gibbs source atom supplies real normalized probabilities. -/
theorem operator_average_atom_proves_positive_normalized_boltzmann_weights
    (context : SemanticContext)
    (averages : context.interpretAtom .operatorAveragesExist)
    (spinCount : Nat) (channel : OrderChannel) (field waveNumber : Real)
    (positive : 0 < spinCount) (small : SmallNonzeroField field)
    (inZone : FirstBrillouinZoneAt context.model waveNumber) :
    (forall eigenstate,
      0 < (context.model.sourceOperatorsAt spinCount).gibbsWeightAt
        channel field eigenstate) /\
      (∑ eigenstate : Fin
        (context.model.sourceOperatorsAt spinCount).hilbertDimension,
        (context.model.sourceOperatorsAt spinCount).gibbsWeightAt
          channel field eigenstate) = 1 :=
  source_gibbs_weights_are_positive_and_normalized context.model spinCount
    channel field
      (operator_average_atom_retains_source_gibbs_and_bogoliubov_construction
        context averages spinCount channel field waveNumber positive small
          inZone).1

def interpretedClaims
    (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext) (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula argument context.interpretAtom id
    (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext) (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup argument context.interpretAtom
    id conclusion (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext) (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom) (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds argument context.interpretAtom id
    (.atom atom) formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext) (id : StepId) (premises : List ClaimId)
    (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule : argument.ClaimsHold context.interpretAtom premises ->
      argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup argument context.interpretAtom id
    premises conclusion (by decide) lookup rule

private theorem certifyIndependentRoute
    (context : SemanticContext) (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
      route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

theorem magnetic_no_order_route_is_semantically_realized
    (context : SemanticContext)
    (scope : SourceScope context.model)
    (ordering : OrderingChannelSetupAt context.model)
    (averages : forall spinCount channel field waveNumber,
      0 < spinCount ->
        SmallNonzeroField field ->
          FirstBrillouinZoneAt context.model waveNumber ->
            OperatorAveragesExistAt context.model (.finite spinCount) channel
              field waveNumber)
    (bogoliubov : forall spinCount channel field waveNumber,
      0 < spinCount ->
        SmallNonzeroField field ->
          FirstBrillouinZoneAt context.model waveNumber ->
            BogoliubovCalculationAt context.model (.finite spinCount) channel
              field waveNumber)
    (modeInputs : FiniteModeInputsAt context.model)
    (finiteCalculation : FiniteEstimateCalculationAt context.model)
    (transfer : forall channel,
      ThermodynamicEquationTransferAt context.model channel)
    (infrared : forall channel,
      LowDimensionalInfraredCalculationAt context.model channel)
    (spontaneous : forall channel,
      SpontaneousLimitAt context.model channel) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .magneticNoOrder := by
  have scopeClaim :=
    atomClaim context .sourceScope .sourceScopeHolds (by rfl) scope
  have orderingClaim :=
    atomClaim context .orderingChannels .orderingChannelsAreSelected
      (by rfl) ordering
  have averagesClaim :=
    atomClaim context .operatorAverages .operatorAveragesExist
      (by rfl) averages
  have bogoliubovClaim :=
    atomClaim context .bogoliubovCalculation .bogoliubovCalculationHolds
      (by rfl) bogoliubov
  have modeClaim :=
    atomClaim context .finiteModeInputs .finiteModeInputsHold
      (by rfl) modeInputs
  have finiteCalculationClaim :=
    atomClaim context .finiteEstimateCalculation
      .finiteEstimateCalculationHolds (by rfl) finiteCalculation
  have transferClaim :=
    atomClaim context .thermodynamicTransfer .thermodynamicTransferHolds
      (by rfl) transfer
  have infraredClaim :=
    atomClaim context .infraredCalculation .infraredCalculationHolds
      (by rfl) infrared
  have spontaneousClaim :=
    atomClaim context .spontaneousLimit .spontaneousLimitHolds
      (by rfl) spontaneous
  have stepsSound :
      argument.StepsSound context.interpretAtom magneticNoOrderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSourceScope, .selectOrderingChannels, .stateOperatorAverages,
        .supplyBogoliubovCalculation, .deriveBogoliubovInequality,
        .supplyFiniteModeInputs, .supplyFiniteEstimateCalculation,
        .deriveFiniteBogoliubovPackage, .supplyThermodynamicTransfer,
        .deriveInfiniteVolumeEquation, .supplyInfraredCalculation,
        .deriveDimensionSpecificBounds, .deriveMagneticOrderSuppression,
        .stateSpontaneousLimit, .deriveFerromagneticAbsence,
        .deriveAntiferromagneticAbsence, .deriveBothMagneticOrdersAbsent]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSourceScope .sourceScope
        (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .selectOrderingChannels
        .orderingChannels (by decide) orderingClaim
    · exact certifyPremiseFreeStep context .stateOperatorAverages
        .operatorAverages (by decide) averagesClaim
    · exact certifyPremiseFreeStep context .supplyBogoliubovCalculation
        .bogoliubovCalculation (by decide) bogoliubovClaim
    · apply certifyPremiseAwareStep context .deriveBogoliubovInequality
        [.operatorAverages, .bogoliubovCalculation] .bogoliubovInequality
          (by decide)
      intro premises
      apply atomClaim context .bogoliubovInequality
        .bogoliubovInequalityHolds (by rfl)
      intro spinCount channel field waveNumber positive small inZone
      have present :=
        atomOfPremise context
          [.operatorAverages, .bogoliubovCalculation] premises
            .operatorAverages .operatorAveragesExist (by decide) (by rfl)
      have calculation :=
        atomOfPremise context
          [.operatorAverages, .bogoliubovCalculation] premises
            .bogoliubovCalculation .bogoliubovCalculationHolds
              (by decide) (by rfl)
      exact calculation spinCount channel field waveNumber positive small inZone
        (present spinCount channel field waveNumber positive small inZone)
    · exact certifyPremiseFreeStep context .supplyFiniteModeInputs
        .finiteModeInputs (by decide) modeClaim
    · exact certifyPremiseFreeStep context .supplyFiniteEstimateCalculation
        .finiteEstimateCalculation (by decide) finiteCalculationClaim
    · apply certifyPremiseAwareStep context .deriveFiniteBogoliubovPackage
        [.sourceScope, .orderingChannels, .bogoliubovInequality,
          .finiteModeInputs, .finiteEstimateCalculation]
          .finiteBogoliubovPackage (by decide)
      intro premises
      apply atomClaim context .finiteBogoliubovPackage
        .finiteBogoliubovPackageHolds (by rfl)
      exact finite_estimate_inputs_establish_bogoliubov_package
        context.model
        (atomOfPremise context
          [.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation] premises
              .sourceScope .sourceScopeHolds (by decide) (by rfl))
        (atomOfPremise context
          [.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation] premises
              .orderingChannels .orderingChannelsAreSelected
                (by decide) (by rfl))
        (atomOfPremise context
          [.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation] premises
              .bogoliubovInequality .bogoliubovInequalityHolds
                (by decide) (by rfl))
        (atomOfPremise context
          [.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation] premises
              .finiteModeInputs .finiteModeInputsHold
                (by decide) (by rfl))
        (atomOfPremise context
          [.sourceScope, .orderingChannels, .bogoliubovInequality,
            .finiteModeInputs, .finiteEstimateCalculation] premises
              .finiteEstimateCalculation .finiteEstimateCalculationHolds
                (by decide) (by rfl))
    · exact certifyPremiseFreeStep context .supplyThermodynamicTransfer
        .thermodynamicTransfer (by decide) transferClaim
    · apply certifyPremiseAwareStep context .deriveInfiniteVolumeEquation
        [.finiteBogoliubovPackage, .thermodynamicTransfer]
          .infiniteVolumeEquation (by decide)
      intro premises
      apply atomClaim context .infiniteVolumeEquation
        .infiniteVolumeEquationHolds (by rfl)
      intro channel field small
      exact equation_twelve_from_finite_volume_route context.model channel field
        (atomOfPremise context
          [.finiteBogoliubovPackage, .thermodynamicTransfer] premises
            .finiteBogoliubovPackage .finiteBogoliubovPackageHolds
              (by decide) (by rfl) channel field small)
        (atomOfPremise context
          [.finiteBogoliubovPackage, .thermodynamicTransfer] premises
            .thermodynamicTransfer .thermodynamicTransferHolds
              (by decide) (by rfl) channel)
    · exact certifyPremiseFreeStep context .supplyInfraredCalculation
        .infraredCalculation (by decide) infraredClaim
    · apply certifyPremiseAwareStep context .deriveDimensionSpecificBounds
        [.sourceScope, .infiniteVolumeEquation, .infraredCalculation]
          .dimensionSpecificBounds (by decide)
      intro premises
      apply atomClaim context .dimensionSpecificBounds
        .dimensionSpecificBoundsHold (by rfl)
      intro channel
      have evaluated :=
        atomOfPremise context
          [.sourceScope, .infiniteVolumeEquation, .infraredCalculation]
            premises .infraredCalculation .infraredCalculationHolds
              (by decide) (by rfl) channel
          (atomOfPremise context
            [.sourceScope, .infiniteVolumeEquation, .infraredCalculation]
              premises .sourceScope .sourceScopeHolds
                (by decide) (by rfl))
          (atomOfPremise context
            [.sourceScope, .infiniteVolumeEquation, .infraredCalculation]
              premises .infiniteVolumeEquation .infiniteVolumeEquationHolds
                (by decide) (by rfl) channel)
      exact evaluated
    · apply certifyPremiseAwareStep context .deriveMagneticOrderSuppression
        [.sourceScope, .dimensionSpecificBounds]
          .magneticOrderSuppression (by decide)
      intro premises
      apply atomClaim context .magneticOrderSuppression
        .magneticOrderExpectationIsSuppressed (by rfl)
      intro channel
      have selectedScope :=
        atomOfPremise context
          [.sourceScope, .dimensionSpecificBounds]
            premises .sourceScope .sourceScopeHolds
              (by decide) (by rfl)
      have bounds := atomOfPremise context
        [.sourceScope, .dimensionSpecificBounds] premises
          .dimensionSpecificBounds .dimensionSpecificBoundsHold (by decide) (by rfl) channel
      exact dimension_specific_bounds_force_zero_field_limit context.model channel
        selectedScope.2.2.1 selectedScope.2.2.2.1
        (fun two => (bounds.1 two).2) (fun one => (bounds.2 one).2)
    · exact certifyPremiseFreeStep context .stateSpontaneousLimit
        .spontaneousLimit (by decide) spontaneousClaim
    · apply certifyPremiseAwareStep context .deriveFerromagneticAbsence
        [.magneticOrderSuppression, .spontaneousLimit]
          .ferromagneticAbsence (by decide)
      intro premises
      apply atomClaim context .ferromagneticAbsence
        .ferromagneticOrderIsAbsent (by rfl)
      have realized := atomOfPremise context
          [.magneticOrderSuppression, .spontaneousLimit] premises
            .spontaneousLimit .spontaneousLimitHolds (by decide) (by rfl)
              .ferromagnetic
      letI := realized.1.2
      exact tendsto_nhds_unique realized.2.2
        (atomOfPremise context
          [.magneticOrderSuppression, .spontaneousLimit] premises
            .magneticOrderSuppression .magneticOrderExpectationIsSuppressed
              (by decide) (by rfl) .ferromagnetic)
    · apply certifyPremiseAwareStep context .deriveAntiferromagneticAbsence
        [.magneticOrderSuppression, .spontaneousLimit]
          .antiferromagneticAbsence (by decide)
      intro premises
      apply atomClaim context .antiferromagneticAbsence
        .antiferromagneticOrderIsAbsent (by rfl)
      have realized := atomOfPremise context
          [.magneticOrderSuppression, .spontaneousLimit] premises
            .spontaneousLimit .spontaneousLimitHolds (by decide) (by rfl)
              .antiferromagnetic
      letI := realized.1.2
      exact tendsto_nhds_unique realized.2.2
        (atomOfPremise context
          [.magneticOrderSuppression, .spontaneousLimit] premises
            .magneticOrderSuppression .magneticOrderExpectationIsSuppressed
              (by decide) (by rfl) .antiferromagnetic)
    · apply certifyPremiseAwareStep context .deriveBothMagneticOrdersAbsent
        [.ferromagneticAbsence, .antiferromagneticAbsence]
          .bothMagneticOrdersAbsent (by decide)
      intro premises
      apply atomClaim context .bothMagneticOrdersAbsent
        .bothMagneticOrdersAreAbsent (by rfl)
      exact
        ⟨atomOfPremise context
          [.ferromagneticAbsence, .antiferromagneticAbsence] premises
            .ferromagneticAbsence .ferromagneticOrderIsAbsent
              (by decide) (by rfl),
          atomOfPremise context
          [.ferromagneticAbsence, .antiferromagneticAbsence] premises
            .antiferromagneticAbsence .antiferromagneticOrderIsAbsent
              (by decide) (by rfl)⟩
  exact certifyIndependentRoute context .magneticNoOrder magneticNoOrderRoute
    (by rfl) (by rfl) stepsSound (by native_decide) (by native_decide)
      (by native_decide)

theorem scope_qualifications_route_is_semantically_realized
    (context : SemanticContext)
    (axialScope : AxialAnisotropicSourceScope context.model)
    (axialCalculation :
      AxialAnisotropicNoOrderCalculationAt context.model)
    (crystalline : CrystallineComparisonCalculationAt context.model)
    (classical : ClassicalSpinComparisonCalculationAt context.model) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .scopeQualifications := by
  have secondMomentClaim :=
    atomClaim context .secondMomentQualification
      .secondMomentQualificationHolds (by rfl)
        finite_second_moment_is_an_admissible_exchange_scope
  have axialScopeClaim :=
    atomClaim context .axialAnisotropicScope .axialAnisotropicScopeHolds
      (by rfl) axialScope
  have axialCalculationClaim :=
    atomClaim context .axialAnisotropicCalculation
      .axialAnisotropicCalculationHolds (by rfl) axialCalculation
  have caveatClaim :=
    atomClaim context .otherOrderAndSusceptibilityCaveat
      .otherOrderAndSusceptibilityRemainPossible (by rfl)
        magnetic_no_order_does_not_imply_no_other_order_or_finite_susceptibility
  have crystallineClaim :=
    atomClaim context .crystallineComparisonCalculation
      .crystallineComparisonCalculationHolds (by rfl) crystalline
  have classicalClaim :=
    atomClaim context .classicalSpinComparisonCalculation
      .classicalSpinComparisonCalculationHolds (by rfl) classical
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scopeQualificationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSecondMomentQualification, .stateAxialAnisotropicScope,
        .supplyAxialAnisotropicCalculation,
        .deriveAxialMagneticOrderAbsence,
        .stateOtherOrderAndSusceptibilityCaveat,
        .supplyCrystallineComparisonCalculation,
        .supplyClassicalSpinComparisonCalculation,
        .retainQualifiedScopeConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSecondMomentQualification
        .secondMomentQualification (by decide) secondMomentClaim
    · exact certifyPremiseFreeStep context .stateAxialAnisotropicScope
        .axialAnisotropicScope (by decide) axialScopeClaim
    · exact certifyPremiseFreeStep context
        .supplyAxialAnisotropicCalculation .axialAnisotropicCalculation
          (by decide) axialCalculationClaim
    · apply certifyPremiseAwareStep context .deriveAxialMagneticOrderAbsence
        [.axialAnisotropicScope, .axialAnisotropicCalculation]
          .axialMagneticOrderAbsent (by decide)
      intro premises
      apply atomClaim context .axialMagneticOrderAbsent
        .axialMagneticOrderIsAbsent (by rfl)
      exact axial_anisotropic_calculation_establishes_qualified_no_order
        context.model
        (atomOfPremise context
          [.axialAnisotropicScope, .axialAnisotropicCalculation] premises
            .axialAnisotropicScope .axialAnisotropicScopeHolds
              (by decide) (by rfl))
        (atomOfPremise context
          [.axialAnisotropicScope, .axialAnisotropicCalculation] premises
            .axialAnisotropicCalculation
              .axialAnisotropicCalculationHolds (by decide) (by rfl))
    · exact certifyPremiseFreeStep context
        .stateOtherOrderAndSusceptibilityCaveat
          .otherOrderAndSusceptibilityCaveat (by decide) caveatClaim
    · exact certifyPremiseFreeStep context
        .supplyCrystallineComparisonCalculation
          .crystallineComparisonCalculation (by decide) crystallineClaim
    · exact certifyPremiseFreeStep context
        .supplyClassicalSpinComparisonCalculation
          .classicalSpinComparisonCalculation (by decide) classicalClaim
    · apply certifyPremiseAwareStep context .retainQualifiedScopeConclusion
        [.secondMomentQualification, .axialMagneticOrderAbsent,
          .otherOrderAndSusceptibilityCaveat,
          .crystallineComparisonCalculation,
          .classicalSpinComparisonCalculation]
          .qualifiedScopeConclusion (by decide)
      intro premises
      apply atomClaim context .qualifiedScopeConclusion
        .qualifiedScopeConclusionHolds (by rfl)
      exact
        ⟨atomOfPremise context
          [.secondMomentQualification, .axialMagneticOrderAbsent,
            .otherOrderAndSusceptibilityCaveat,
            .crystallineComparisonCalculation,
            .classicalSpinComparisonCalculation] premises
              .secondMomentQualification .secondMomentQualificationHolds
                (by decide) (by rfl),
          atomOfPremise context
          [.secondMomentQualification, .axialMagneticOrderAbsent,
            .otherOrderAndSusceptibilityCaveat,
            .crystallineComparisonCalculation,
            .classicalSpinComparisonCalculation] premises
              .axialMagneticOrderAbsent .axialMagneticOrderIsAbsent
                (by decide) (by rfl),
          atomOfPremise context
          [.secondMomentQualification, .axialMagneticOrderAbsent,
            .otherOrderAndSusceptibilityCaveat,
            .crystallineComparisonCalculation,
            .classicalSpinComparisonCalculation] premises
              .otherOrderAndSusceptibilityCaveat
                .otherOrderAndSusceptibilityRemainPossible
                  (by decide) (by rfl),
          atomOfPremise context
          [.secondMomentQualification, .axialMagneticOrderAbsent,
            .otherOrderAndSusceptibilityCaveat,
            .crystallineComparisonCalculation,
            .classicalSpinComparisonCalculation] premises
              .crystallineComparisonCalculation
                .crystallineComparisonCalculationHolds
                  (by decide) (by rfl),
          atomOfPremise context
          [.secondMomentQualification, .axialMagneticOrderAbsent,
            .otherOrderAndSusceptibilityCaveat,
            .crystallineComparisonCalculation,
            .classicalSpinComparisonCalculation] premises
              .classicalSpinComparisonCalculation
                .classicalSpinComparisonCalculationHolds
                  (by decide) (by rfl)⟩
  exact certifyIndependentRoute context .scopeQualifications
    scopeQualificationsRoute (by rfl) (by rfl) stepsSound
      (by native_decide) (by native_decide) (by native_decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (magnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticNoOrder)
    (qualifications : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified context.interpretAtom
        routeId := by
  intro routeId
  cases routeId with
  | magneticNoOrder => exact magnetic
  | scopeQualifications => exact qualifications

end SemanticContext

end PhysicsLogic.Papers.MerminWagner1966
