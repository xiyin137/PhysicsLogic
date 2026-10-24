import PhysicsLogic.Papers.KosterlitzThouless1973.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kosterlitz-Thouless 1973

The independent ledgers preserve the original neutral-vortex, dielectric
screening, ordinary-order, and logarithmic-barrier routes. Countermodels keep
the source's topological transition separate from stronger claims about
isolated vortices, conventional order, screening readouts, and metastability.
-/

set_option autoImplicit false

open Filter Topology

namespace PhysicsLogic.Papers.KosterlitzThouless1973

open PhysicsLogic.Logic

namespace Fidelity

def screeningDependencySteps : List StepId :=
  [.deriveScreeningPhaseReadouts, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData, .supplyScreeningInputs,
    .deriveOriginalScreeningEquation]

def conventionalOrderDependencySteps : List StepId :=
  [.deriveConventionalOrderSuppression, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData, .supplyCorrelationInputs,
    .deriveSourceCorrelationFactorization]

def solidContourDependencySteps : List StepId :=
  [.deriveSolidDislocationContourCriterion, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData]

def chargedExceptionDependencySteps : List StepId :=
  [.deriveChargedSuperfluidException, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData]

def heisenbergExceptionDependencySteps : List StepId :=
  [.deriveHeisenbergWindingException, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData]

def completeConclusionDependencySteps : List StepId :=
  [.deriveCompleteKTConclusion, .deriveMicroscopicVortexSetup,
    .stateSourceScope, .stateVortexData, .deriveScreeningPhaseReadouts,
    .supplyScreeningInputs, .deriveOriginalScreeningEquation,
    .deriveConventionalOrderSuppression, .supplyCorrelationInputs,
    .deriveSourceCorrelationFactorization,
    .deriveSolidDislocationContourCriterion,
    .deriveChargedSuperfluidException, .deriveHeisenbergWindingException,
    .supplyWindingBarrierCalculation,
    .deriveLogarithmicWindingBarrierFormula]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .screeningPhaseReadouts,
     expectedSteps := screeningDependencySteps },
   { claim := .conventionalOrderSuppression,
     expectedSteps := conventionalOrderDependencySteps },
   { claim := .solidDislocationContourCriterion,
     expectedSteps := solidContourDependencySteps },
   { claim := .chargedSuperfluidException,
     expectedSteps := chargedExceptionDependencySteps },
   { claim := .heisenbergWindingException,
     expectedSteps := heisenbergExceptionDependencySteps },
   { claim := .completeKTConclusion,
     expectedSteps := completeConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .screeningPhaseReadouts,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .conventionalOrderSuppression,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .solidDislocationContourCriterion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .chargedSuperfluidException,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .heisenbergWindingException,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .completeKTConclusion,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .microscopicVortexSetup, expectedRoutes := [] },
   { route := .screeningTransition,
     expectedRoutes := [.microscopicVortexSetup] },
   { route := .correlationAndOrder,
     expectedRoutes := [.microscopicVortexSetup] },
   { route := .physicalScopeQualifications,
     expectedRoutes := [.microscopicVortexSetup] },
   { route := .completePhysicalConclusion,
     expectedRoutes :=
       [.screeningTransition, .correlationAndOrder,
         .physicalScopeQualifications] }]

inductive BoundaryId where
  | neutralPairNotNeutralSingleVortex
  | logarithmicEnergyWithoutEntropyNotUnbinding
  | finiteChargedVortexEnergyNotPositiveFreeEnergy
  | chargedVortexFreeEnergyNotThermodynamicallyProtective
  | solidBoundPairScalingNotFreeDislocationScaling
  | transportedVortexNotSamePlanarWindingSector
  | equatorialTwistNotProtectedAgainstThirdSpinComponent
  | strictScreeningNotBareCriticalEquality
  | rescaledScreeningEquationNotOriginalUnfrozenEquation
  | zeroCoreChemicalPotentialNotDilute
  | denseDipoleShellNotNonvacuousScreening
  | susceptibilityNotDielectricResponse
  | dielectricResponseNotRenormalizedBinding
  | absentOrdinaryOrderNotAbsentRigidity
  | finiteScreeningNotAbsentFreeVortices
  | freeVorticesNotRigidityLossWithoutBridge
  | spinWaveSuppressionNotFullCorrelationSuppression
  | boundedBarrierNotThermodynamicMetastability
  | positiveDielectricNotPhysicalRunaway
  | boundedScaleRunawayNotInfiniteScaleLimit
  | logarithmicCoreNotZeroRadius
  | reciprocalRescalingNotIdentity
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .neutralPairNotNeutralSingleVortex =>
      PaperFidelity.Separates
        (([1, -1] : List Int).sum = 0)
        (([1] : List Int).sum = 0)
  | .logarithmicEnergyWithoutEntropyNotUnbinding =>
      PaperFidelity.Separates
        (0 < Countermodels.energyWithoutPositionalEntropy
          1 (Real.exp 2) 1)
        (Countermodels.energyWithoutPositionalEntropy
          1 (Real.exp 2) 1 < 0)
  | .finiteChargedVortexEnergyNotPositiveFreeEnergy =>
      PaperFidelity.Separates
        (Countermodels.finiteEnergyFreeEnergy 1 1 1 (Real.exp 2) 1 < 0)
        (0 < Countermodels.finiteEnergyFreeEnergy 1 1 1 (Real.exp 2) 1)
  | .chargedVortexFreeEnergyNotThermodynamicallyProtective =>
      PaperFidelity.Separates
        (Tendsto
          (fun area => chargedSuperfluidVortexFreeEnergy 1 1 1 area 1)
          atTop atBot)
        (Tendsto
          (fun area => chargedSuperfluidVortexFreeEnergy 1 1 1 area 1)
          atTop atTop)
  | .solidBoundPairScalingNotFreeDislocationScaling =>
      PaperFidelity.Separates
        SolidDislocationContourReadout.sourceWitness.RealizesSourceContourScaling
        (SolidDislocationContourReadout.sourceWitness.boundPairClosureFailure =
          SolidDislocationContourReadout.sourceWitness.freeDislocationClosureFailure)
  | .transportedVortexNotSamePlanarWindingSector =>
      PaperFidelity.Separates
        ((PlanarWindingSector.transportVortexAroundHorizontalCycle
          PlanarWindingSector.zeroSector).horizontal = 1)
        (PlanarWindingSector.transportVortexAroundHorizontalCycle
          PlanarWindingSector.zeroSector = PlanarWindingSector.zeroSector)
  | .equatorialTwistNotProtectedAgainstThirdSpinComponent =>
      PaperFidelity.Separates
        (heisenbergTwistHomotopy (Real.pi / 2) 0 ≠
          heisenbergTwistHomotopy (Real.pi / 2) Real.pi)
        (heisenbergTwistHomotopy 0 0 ≠
          heisenbergTwistHomotopy 0 Real.pi)
  | .strictScreeningNotBareCriticalEquality =>
      PaperFidelity.Separates
        (Real.pi * (1 : Real) < Real.pi * 2)
        (Real.pi * (1 : Real) = Real.pi * 2)
  | .rescaledScreeningEquationNotOriginalUnfrozenEquation =>
      PaperFidelity.Separates
        (HasDerivAt Countermodels.screeningComparisonTrajectory
          Countermodels.rescaledScreeningSlopeAtZero 0)
        (HasDerivAt Countermodels.screeningComparisonTrajectory
          Countermodels.originalScreeningSlopeAtZero 0)
  | .zeroCoreChemicalPotentialNotDilute =>
      PaperFidelity.Separates
        (Real.exp (-2 * (1 : Real) * 0) = 1)
        (Real.exp (-2 * (1 : Real) * 0) ≤ (1 / 2 : Real))
  | .denseDipoleShellNotNonvacuousScreening =>
      PaperFidelity.Separates
        (0 < PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.nonpolarizableDenseShell.shellPairDensity)
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.nonpolarizableDenseShell.NonvacuousDipoleScreeningResponseAt
  | .susceptibilityNotDielectricResponse =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.susceptibilityWithoutDielectricResponse.DipoleShellResponseAt
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.susceptibilityWithoutDielectricResponse.DielectricResponseFormulaAt
  | .dielectricResponseNotRenormalizedBinding =>
      PaperFidelity.Separates
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.dielectricResponseWithoutRenormalizedBinding.DielectricResponseFormulaAt
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.dielectricResponseWithoutRenormalizedBinding.RenormalizedBindingFormulaAt
  | .absentOrdinaryOrderNotAbsentRigidity =>
      PaperFidelity.Separates
        (Tendsto (fun _field : Real => (0 : Real))
          (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0))
        ((1 : Real) = 0)
  | .finiteScreeningNotAbsentFreeVortices =>
      PaperFidelity.Separates
        (∃ asymptoticValue : Real,
          0 < asymptoticValue ∧
            Tendsto (fun _scale : Real => (1 : Real)) atTop
              (nhds asymptoticValue))
        ((1 : Real) ≤ 0)
  | .freeVorticesNotRigidityLossWithoutBridge =>
      PaperFidelity.Separates
        (0 < (1 : Real))
        ((1 : Real) = 0)
  | .spinWaveSuppressionNotFullCorrelationSuppression =>
      PaperFidelity.Separates
        (Tendsto (fun _radius : Real => (0 : Real)) atTop (nhds 0))
        (Tendsto (fun _radius : Real => (1 : Real)) atTop (nhds 0))
  | .boundedBarrierNotThermodynamicMetastability =>
      PaperFidelity.Separates
        (∀ size : Real, (fun _size : Real => (1 : Real)) size ≤ 1)
        (Tendsto (fun _size : Real => (1 : Real)) atTop atTop)
  | .positiveDielectricNotPhysicalRunaway =>
      PaperFidelity.Separates
        (∀ scale, 0 <= scale -> 0 < 1 + scale ∧
          -4 < Countermodels.positiveDielectricCurve.value scale)
        (MeanFieldRunawayBranch Countermodels.positiveDielectricCurve)
  | .boundedScaleRunawayNotInfiniteScaleLimit =>
      PaperFidelity.Separates
        (MeanFieldRunawayBranch Countermodels.boundedScaleRunaway)
        (Tendsto Countermodels.boundedScaleRunaway.value atTop atBot)
  | .logarithmicCoreNotZeroRadius =>
      PaperFidelity.Separates
        (physicalRadiusAtLogScale 3 0 = 3)
        (physicalRadiusAtLogScale 3 0 = 0)
  | .reciprocalRescalingNotIdentity =>
      PaperFidelity.Separates
        ((6 / 3 : Real) * (3 * 2) = 6 * 2)
        ((3 * 2 : Real) = 2)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | neutralPairNotNeutralSingleVortex =>
      exact
        ⟨Countermodels.a_vortex_antivortex_pair_is_neutral_and_contains_both_signs.1,
          Countermodels.a_single_unit_vortex_is_not_a_neutral_configuration⟩
  | logarithmicEnergyWithoutEntropyNotUnbinding =>
      have positive :=
        Countermodels.logarithmic_energy_without_positional_entropy_remains_positive
      exact ⟨positive, not_lt_of_ge (le_of_lt positive)⟩
  | finiteChargedVortexEnergyNotPositiveFreeEnergy =>
      have negative :=
        Countermodels.finite_vortex_energy_does_not_protect_a_low_temperature_phase
      exact ⟨negative, not_lt_of_ge (le_of_lt negative)⟩
  | chargedVortexFreeEnergyNotThermodynamicallyProtective =>
      exact Countermodels.charged_vortex_free_energy_cannot_diverge_upward
  | solidBoundPairScalingNotFreeDislocationScaling =>
      obtain ⟨scaling, smaller⟩ :=
        SolidDislocationContourReadout.source_witness_realizes_distinct_solid_dislocation_scalings
      exact ⟨scaling, ne_of_lt smaller⟩
  | transportedVortexNotSamePlanarWindingSector =>
      obtain ⟨horizontal, _vertical, changesSector⟩ :=
        PlanarWindingSector.one_vortex_circuit_changes_exactly_one_planar_winding_sector
          PlanarWindingSector.zeroSector
      exact ⟨by simpa [PlanarWindingSector.zeroSector] using horizontal,
        changesSector⟩
  | equatorialTwistNotProtectedAgainstThirdSpinComponent =>
      obtain ⟨differentEquator, samePole⟩ :=
        distinct_equatorial_phases_share_the_contracted_heisenberg_state
      exact ⟨differentEquator, fun differentPole => differentPole samePole⟩
  | strictScreeningNotBareCriticalEquality =>
      exact Countermodels.strict_screening_witness_does_not_equal_the_bare_estimate
  | rescaledScreeningEquationNotOriginalUnfrozenEquation =>
      exact
        Countermodels.rescaled_unit_slope_is_not_the_unfrozen_original_screening_slope
  | zeroCoreChemicalPotentialNotDilute =>
      constructor
      · norm_num
        rfl
      · exact
          Countermodels.zero_core_chemical_potential_is_not_a_dilute_pair_regime
            1 (1 / 2) (by norm_num)
  | denseDipoleShellNotNonvacuousScreening =>
      obtain ⟨_scoped, density, notNonvacuous⟩ :=
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.a_dense_nonpolarizable_shell_is_not_nonvacuous_screening
      exact ⟨density, notNonvacuous⟩
  | susceptibilityNotDielectricResponse =>
      obtain ⟨_domain, susceptibility, _binding, notDielectric, _unchanged⟩ :=
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.susceptibility_without_dielectric_response_does_not_weaken_binding
      exact ⟨susceptibility, notDielectric⟩
  | dielectricResponseNotRenormalizedBinding =>
      obtain ⟨_domain, _susceptibility, dielectric, notBinding, _unchanged⟩ :=
        PhysicsLogic.Framework.DipoleScreeningResponseContext.Countermodels.dielectric_response_without_renormalized_binding_does_not_weaken_binding
      exact ⟨dielectric, notBinding⟩
  | absentOrdinaryOrderNotAbsentRigidity =>
      obtain ⟨suppression, positiveRigidity⟩ :=
        Countermodels.ordinary_order_suppression_does_not_exclude_topological_rigidity
      exact ⟨suppression, ne_of_gt positiveRigidity⟩
  | finiteScreeningNotAbsentFreeVortices =>
      obtain ⟨screening, positiveFreeDensity⟩ :=
        Countermodels.finite_screening_without_a_phase_bridge_does_not_forbid_free_vortices
      exact ⟨screening, not_le_of_gt positiveFreeDensity⟩
  | freeVorticesNotRigidityLossWithoutBridge =>
      obtain ⟨freeVortices, positiveRigidity⟩ :=
        Countermodels.free_vortices_without_a_rigidity_bridge_do_not_imply_rigidity_loss
      exact ⟨freeVortices, ne_of_gt positiveRigidity⟩
  | spinWaveSuppressionNotFullCorrelationSuppression =>
      obtain ⟨spinWave, _fullLimit, notSuppressed⟩ :=
        Countermodels.spin_wave_suppression_without_factorization_does_not_fix_full_order
      exact ⟨spinWave, notSuppressed⟩
  | boundedBarrierNotThermodynamicMetastability =>
      exact
        ⟨fun _size => le_rfl,
          Countermodels.bounded_barrier_does_not_define_thermodynamic_metastability⟩
  | positiveDielectricNotPhysicalRunaway =>
      exact Countermodels.positive_dielectric_response_is_not_a_physical_runaway
  | boundedScaleRunawayNotInfiniteScaleLimit =>
      exact Countermodels.bounded_scale_runaway_does_not_assert_an_infinite_scale_limit
  | logarithmicCoreNotZeroRadius =>
      exact Countermodels.a_logarithmic_core_coordinate_is_not_a_zero_physical_radius
  | reciprocalRescalingNotIdentity =>
      exact Countermodels.inverse_scale_and_value_rescaling_is_not_identity

theorem fidelity_certificate
    {Site Contour : Type}
    (context : SemanticContext Site Contour)
    (scope : SourceScope context.model context.cold ∧
      SourceScope context.model context.hot)
    (vortexData :
      NearestNeighborXYHamiltonian context.model ∧
        HarmonicAngularEnergy context.model ∧
          QuantizedCirculation context.model ∧
            NeutralVortexGas context.model ∧
              UnitVorticesPresent context.model ∧
                LocallyIrrotationalAwayFromVortices context.model)
    (screening : ScreeningInputsAt context.model context.cold context.hot
      context.tolerance)
    (correlation : CorrelationInputsAt context.model context.cold context.hot)
    (barrier : WindingBarrierCalculation context.model context.cold) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      scope vortexData screening correlation barrier route.id
        (List.mem_map.mpr ⟨route, routeMem, rfl⟩)

end Fidelity

end PhysicsLogic.Papers.KosterlitzThouless1973
