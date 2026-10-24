import PhysicsLogic.Papers.WittenDynamicalBreaking1981
import PhysicsLogic.Papers.WittenDynamicalBreaking1981.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Witten 1981

Every source-map atom is interpreted in the paper-local dynamical-breaking
semantics. Each named route has a checked realization from explicit physical
principles, calculations, deformations, expectations, and open obligations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenDynamicalBreaking1981

open PhysicsLogic.Logic

universe
  uState uRegime uSupercharge uFermion uAuxiliary
  uInstanton uEffectiveOperator

structure SemanticContext
    (State : Type uState)
    (Regime : Type uRegime)
    (Supercharge : Type uSupercharge)
    (Fermion : Type uFermion)
    (Auxiliary : Type uAuxiliary)
    (Instanton : Type uInstanton)
    (EffectiveOperator : Type uEffectiveOperator) where
  framework :
    DynamicalBreakingFramework
      State Regime Supercharge Fermion Auxiliary Instanton EffectiveOperator

namespace SemanticContext

variable
  {State : Type uState}
  {Regime : Type uRegime}
  {Supercharge : Type uSupercharge}
  {Fermion : Type uFermion}
  {Auxiliary : Type uAuxiliary}
  {Instanton : Type uInstanton}
  {EffectiveOperator : Type uEffectiveOperator}

local notation "Context" =>
  SemanticContext
    State Regime Supercharge Fermion Auxiliary Instanton EffectiveOperator

def interpretAtom (context : Context) : Atom → Prop
  | .hamiltonianSquareCalculation =>
      context.framework.HamiltonianSquareCalculation
        context.framework.globalVacuumRegime
  | .groundStateCalculation =>
      context.framework.GroundStateCalculation
        context.framework.globalVacuumRegime
  | .globalVacuumEnergyCriterion =>
      context.framework.GlobalVacuumEnergyCriterionAt
        context.framework.globalVacuumRegime
  | .brokenGlobalSupersymmetryHasPositiveEnergy =>
      context.framework.SupersymmetryBrokenAt
          context.framework.globalVacuumRegime →
        0 < context.framework.groundStateEnergy
          context.framework.globalVacuumRegime
  | .goldstinoCurrentAlgebraCalculation =>
      context.framework.GroundEnergyEqualsVacuumEnergyDensity
          context.framework.globalVacuumRegime ∧
        context.framework.GoldstinoCurrentAlgebraCalculation
          context.framework.globalVacuumRegime
  | .brokenGlobalSupersymmetryHasGoldstino =>
      context.framework.SupersymmetryBrokenAt
          context.framework.globalVacuumRegime →
        ∃ fermion,
          context.framework.GoldstinoAt fermion
              context.framework.globalVacuumRegime ∧
            context.framework.vacuumEnergyDensity
                context.framework.globalVacuumRegime =
              context.framework.goldstinoCouplingSquared fermion
                context.framework.globalVacuumRegime ∧
                  context.framework.SelectedGoldstinoCurrentFormulaAt
                    fermion context.framework.globalVacuumRegime
  | .derivativeSupercurrentCouplingQualification =>
      context.framework.DerivativeSupercurrentCouplingQualificationAt
        context.framework.globalVacuumRegime

  | .perturbativeSemisimpleSetup =>
      context.framework.PerturbativeSemisimpleSetup
  | .finiteOrderAuxiliaryCalculation =>
      context.framework.FiniteOrderAuxiliaryCalculation
  | .perturbativeBreakingRequiresAuxiliary =>
      context.framework.PerturbativeBreakingRequiresAuxiliaryExpectation
  | .finiteOrderSupersymmetryProtected =>
      ¬context.framework.SupersymmetryBrokenAt
        context.framework.finiteOrderRegime
  | .fundamentalUOneDTermException =>
      context.framework.FundamentalUOneDTermException

  | .twoZeroQuantumMechanicsSetup =>
      context.framework.TwoZeroQuantumMechanicsSetup
  | .quantumMechanicsNormalizabilityCalculation =>
      context.framework.QuantumMechanicsNormalizabilityCalculation
  | .quantumMechanicsExactBreakingCriterion =>
      context.framework.QuantumMechanicsExactBreakingCriterion
  | .exactInvariantStateCountZero =>
      context.framework.quantumMechanicsInvariantStateCount .exact = 0
  | .quantumMechanicsDynamicallyBroken =>
      context.framework.QuantumMechanicsDynamicallyBroken

  | .threeDimensionalInstantonSetup =>
      context.framework.ThreeDimensionalInstantonSetup
  | .threeDimensionalZeroModeCalculation =>
      context.framework.ThreeDimensionalZeroModeCalculation
  | .threeDimensionalOrderParameterBreakingCriterion =>
      context.framework.OrderParameterBreakingCriterion
        context.framework.threeDimensionalRegime
  | .undeformedDiscreteCancellation =>
      context.framework.UndeformedDiscreteCancellation
  | .discreteBreakingDeformation =>
      context.framework.discreteSymmetryBreakingDeformationAt
        context.framework.threeDimensionalRegime
  | .deformedInstantonSumCalculation =>
      context.framework.DeformedInstantonSumCalculation ∧
        ¬context.framework.instantonContributionsCancelAt
          context.framework.threeDimensionalRegime
  | .threeDimensionalSupersymmetryBroken =>
      context.framework.SupersymmetryBrokenAt
        context.framework.threeDimensionalRegime

  | .fourDimensionalPreliminaryConditions =>
      context.framework.FourDimensionalPreliminaryConditions
  | .instantonScaleAssessment =>
      context.framework.FourDimensionalInstantonScaleAssessment
  | .fourDimensionalZeroModeCalculation =>
      context.framework.FourDimensionalZeroModeCalculation
  | .fourDimensionalThreeFermionLoopholeAssessment =>
      context.framework.FourDimensionalThreeFermionLoopholeAssessment
  | .fourDimensionalGaugeSectorZeroModeAssessment =>
      context.framework.FourDimensionalGaugeSectorZeroModeAssessment
  | .straightforwardFourDimensionalRouteBlocked =>
      ¬context.framework.StraightforwardFourDimensionalInstantonRouteWorks

  | .pureSupergravityInstantonObstruction =>
      context.framework.PureSupergravityInstantonObstruction
  | .gravityMatterTwoZeroModeSetup =>
      context.framework.GravityMatterTwoZeroModeSetup
  | .gravitationalMassGenerationCalculation =>
      context.framework.GravitationalMassGenerationCalculation ∧
        context.framework.LocalSupersymmetryMassCriterion
          context.framework.gravityMatterRegime
  | .conditionalGravityMatterBreaking =>
      context.framework.localSupersymmetryBrokenAt
        context.framework.gravityMatterRegime

  | .supersymmetricTechnicolorSetup =>
      context.framework.SupersymmetricTechnicolorSetup
  | .boundGoldstinoBreakingBridge =>
      context.framework.BoundGoldstinoBreakingBridge
  | .conditionalTechnicolorBreaking =>
      context.framework.SupersymmetryBrokenAt
          context.framework.technicolorRegime ∧
        context.framework.electroweakSymmetryBrokenAt
          context.framework.technicolorRegime
  | .chiralBreakingInsufficient =>
      DynamicalBreakingFramework.ChiralOrderData.chiralSymmetryBroken
          DynamicalBreakingFramework.ChiralOrderData.scalarOnlyCountermodel =
          true ∧
        DynamicalBreakingFramework.ChiralOrderData.scalarBilinearNonzero
            DynamicalBreakingFramework.ChiralOrderData.scalarOnlyCountermodel =
            true ∧
          DynamicalBreakingFramework.ChiralOrderData.fermionBilinearNonzero
              DynamicalBreakingFramework.ChiralOrderData.scalarOnlyCountermodel =
              false ∧
            DynamicalBreakingFramework.ChiralOrderData.supersymmetryBroken
                DynamicalBreakingFramework.ChiralOrderData.scalarOnlyCountermodel =
              false

  | .qualitativeScopeAssessment =>
      context.framework.PaperScopeAssessment
  | .noRealisticFourDimensionalMechanism =>
      ¬context.framework.realisticFourDimensionalMechanismEstablishedAt
        context.framework.fourDimensionalGUTRegime
  | .globalLocalVacuumEnergyDistinction =>
      ¬context.framework.globalBreakingWithZeroVacuumEnergyPossibleAt
          context.framework.globalVacuumRegime ∧
        context.framework.supergravityBreakingWithZeroVacuumEnergyPossibleAt
          context.framework.gravityMatterRegime
  | .fourDimensionalQuestionOpen =>
      context.framework.discussionIsQualitativeAt
          context.framework.paperAssessmentRegime ∧
        ¬context.framework.realisticFourDimensionalMechanismEstablishedAt
          context.framework.fourDimensionalGUTRegime

def interpretFormula
    (context : Context) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : Context) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : Context) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

theorem goldstino_atom_retains_original_current_coupling_formula
    (context : Context)
    (result : context.interpretAtom .brokenGlobalSupersymmetryHasGoldstino)
    (broken : context.framework.SupersymmetryBrokenAt
      context.framework.globalVacuumRegime) :
    ∃ fermion,
      context.framework.SelectedGoldstinoCurrentFormulaAt
        fermion context.framework.globalVacuumRegime := by
  obtain ⟨fermion, _, _, source⟩ := result broken
  exact ⟨fermion, source⟩

theorem normalizability_atom_retains_original_quantum_mechanics_equations
    (context : Context)
    (normalizability :
      context.interpretAtom .quantumMechanicsNormalizabilityCalculation) :
    context.framework.SelectedQuantumMechanicsFormulaAt :=
  context.framework
    |>.quantum_mechanics_normalizability_retains_equations_twenty_eight_through_thirty_one
      normalizability

theorem monopole_setup_atom_retains_signed_topological_zero_modes
    (context : Context)
    (setup : context.interpretAtom .threeDimensionalInstantonSetup) :
    context.framework.SelectedMonopoleZeroModeFormulaAt :=
  context.framework.three_dimensional_setup_retains_signed_monopole_zero_mode_formula
    setup

theorem monopole_setup_atom_retains_both_classical_scalar_vacua
    (context : Context)
    (setup : context.interpretAtom .threeDimensionalInstantonSetup) :
    context.framework.monopoleInstantonFormulaReadout.scalarPotentialValueAtMagnitude
        0 = 0 ∧
      context.framework.monopoleInstantonFormulaReadout.scalarPotentialValueAtMagnitude
          context.framework.monopoleInstantonFormulaReadout.higgsVacuumMagnitude =
        0 :=
  context.framework.three_dimensional_setup_retains_both_classical_scalar_vacua
    setup

theorem deformed_sum_atom_retains_genuine_discrete_breaking
    (context : Context)
    (sumCalculation : context.interpretAtom .deformedInstantonSumCalculation) :
    context.framework.SelectedMonopoleDeformationFormulaAt :=
  context.framework.deformed_instanton_sum_retains_genuine_discrete_breaking_formula
    sumCalculation.1

private theorem atomClaim
    (context : Context)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : Context)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : Context)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : Context)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : Context)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : Context)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputsAvailable

theorem vacuum_energy_and_goldstino_route_is_semantically_realized
    (context : Context)
    (hamiltonian :
      context.framework.HamiltonianSquareCalculation
        context.framework.globalVacuumRegime)
    (ground :
      context.framework.GroundStateCalculation
        context.framework.globalVacuumRegime)
    (density :
      context.framework.GroundEnergyEqualsVacuumEnergyDensity
        context.framework.globalVacuumRegime)
    (currentAlgebra :
      context.framework.GoldstinoCurrentAlgebraCalculation
        context.framework.globalVacuumRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumEnergyAndGoldstino := by
  apply certifyIndependentRoute context .vacuumEnergyAndGoldstino
    vacuumEnergyAndGoldstinoRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [vacuumEnergyAndGoldstinoRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateHamiltonianCalculation .hamiltonian
        .hamiltonianSquareCalculation (by decide) (by rfl) hamiltonian
    · exact certifyPremiseFreeAtomStep context
        .stateGroundStateCalculation .groundState
        .groundStateCalculation (by decide) (by rfl) ground
    · apply certifyPremiseAwareStep context .deriveVacuumCriterion
        [.hamiltonian, .groundState] .vacuumCriterion
        .globalVacuumEnergyCriterion (by decide) (by rfl)
      intro premises
      have selectedHamiltonian :=
        atomOfPremise context premises .hamiltonian
          .hamiltonianSquareCalculation (by simp) (by rfl)
      have selectedGround :=
        atomOfPremise context premises .groundState
          .groundStateCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.hamiltonian_and_ground_calculations_establish_global_vacuum_energy_criterion
            context.framework.globalVacuumRegime selectedHamiltonian
              selectedGround
    · apply certifyPremiseAwareStep context .derivePositiveEnergy
        [.hamiltonian, .groundState] .positiveEnergy
        .brokenGlobalSupersymmetryHasPositiveEnergy (by decide) (by rfl)
      intro premises
      have selectedHamiltonian :=
        atomOfPremise context premises .hamiltonian
          .hamiltonianSquareCalculation (by simp) (by rfl)
      have selectedGround :=
        atomOfPremise context premises .groundState
          .groundStateCalculation (by simp) (by rfl)
      intro broken
      exact
        context.framework
          |>.broken_supersymmetry_has_positive_ground_energy
            context.framework.globalVacuumRegime selectedHamiltonian
              selectedGround broken
    · exact certifyPremiseFreeAtomStep context
        .stateCurrentAlgebraCalculation .currentAlgebra
        .goldstinoCurrentAlgebraCalculation (by decide) (by rfl)
          ⟨density, currentAlgebra⟩
    · apply certifyPremiseAwareStep context .deriveGoldstino
        [.positiveEnergy, .currentAlgebra] .goldstino
        .brokenGlobalSupersymmetryHasGoldstino (by decide) (by rfl)
      intro premises
      have selectedPositive :=
        atomOfPremise context premises .positiveEnergy
          .brokenGlobalSupersymmetryHasPositiveEnergy (by simp) (by rfl)
      have selectedCurrent :=
        atomOfPremise context premises .currentAlgebra
          .goldstinoCurrentAlgebraCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.positive_ground_energy_and_current_algebra_establish_goldstino
            context.framework.globalVacuumRegime selectedPositive
              selectedCurrent.1 selectedCurrent.2
    · exact certifyPremiseFreeAtomStep context
        .retainDerivativeQualification .derivativeQualification
        .derivativeSupercurrentCouplingQualification
          (by decide) (by rfl)
            (context.framework
              |>.derivative_supercurrent_coupling_does_not_establish_goldstino
                context.framework.globalVacuumRegime)
  · rfl
  · rfl
  · rfl

theorem perturbative_protection_route_is_semantically_realized
    (context : Context)
    (setup : context.framework.PerturbativeSemisimpleSetup)
    (calculation : context.framework.FiniteOrderAuxiliaryCalculation)
    (necessity :
      context.framework.PerturbativeBreakingRequiresAuxiliaryExpectation)
    (exception : context.framework.FundamentalUOneDTermException) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeProtection := by
  apply certifyIndependentRoute context .perturbativeProtection
    perturbativeProtectionRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [perturbativeProtectionRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .statePerturbativeSetup .perturbativeSetup
        .perturbativeSemisimpleSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateAuxiliaryCalculation .auxiliaryCalculation
        .finiteOrderAuxiliaryCalculation (by decide) (by rfl)
          calculation
    · exact certifyPremiseFreeAtomStep context
        .stateAuxiliaryNecessity .auxiliaryNecessity
        .perturbativeBreakingRequiresAuxiliary (by decide) (by rfl)
          necessity
    · apply certifyPremiseAwareStep context
        .derivePerturbativeProtection
        [.perturbativeSetup, .auxiliaryCalculation,
          .auxiliaryNecessity]
        .perturbativeProtection .finiteOrderSupersymmetryProtected
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .perturbativeSetup
          .perturbativeSemisimpleSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .auxiliaryCalculation
          .finiteOrderAuxiliaryCalculation (by simp) (by rfl)
      have selectedNecessity :=
        atomOfPremise context premises .auxiliaryNecessity
          .perturbativeBreakingRequiresAuxiliary (by simp) (by rfl)
      exact
        context.framework
          |>.semisimple_nonrenormalization_protects_finite_order_supersymmetry
            selectedSetup selectedCalculation selectedNecessity
    · exact certifyPremiseFreeAtomStep context .retainUOneException
        .uOneException .fundamentalUOneDTermException
        (by decide) (by rfl) exception
  · rfl
  · rfl
  · rfl

theorem quantum_mechanics_example_route_is_semantically_realized
    (context : Context)
    (setup : context.framework.TwoZeroQuantumMechanicsSetup)
    (normalizability :
      context.framework.QuantumMechanicsNormalizabilityCalculation)
    (criterion :
      context.framework.QuantumMechanicsExactBreakingCriterion) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumMechanicsExample := by
  apply certifyIndependentRoute context .quantumMechanicsExample
    quantumMechanicsExampleRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [quantumMechanicsExampleRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateQuantumMechanicsSetup .quantumMechanicsSetup
        .twoZeroQuantumMechanicsSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateNormalizabilityCalculation .normalizability
        .quantumMechanicsNormalizabilityCalculation
          (by decide) (by rfl) normalizability
    · exact certifyPremiseFreeAtomStep context
        .stateQuantumMechanicsCriterion .quantumMechanicsCriterion
        .quantumMechanicsExactBreakingCriterion
          (by decide) (by rfl) criterion
    · apply certifyPremiseAwareStep context .deriveExactCountZero
        [.quantumMechanicsSetup, .normalizability] .exactCountZero
        .exactInvariantStateCountZero (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .quantumMechanicsSetup
          .twoZeroQuantumMechanicsSetup (by simp) (by rfl)
      have selectedNormalizability :=
        atomOfPremise context premises .normalizability
          .quantumMechanicsNormalizabilityCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.two_zero_normalizability_gives_no_exact_invariant_state
            selectedSetup selectedNormalizability
    · apply certifyPremiseAwareStep context
        .deriveQuantumMechanicsBreaking
        [.quantumMechanicsSetup, .exactCountZero,
          .quantumMechanicsCriterion]
        .quantumMechanicsBreaking .quantumMechanicsDynamicallyBroken
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .quantumMechanicsSetup
          .twoZeroQuantumMechanicsSetup (by simp) (by rfl)
      have selectedCount :=
        atomOfPremise context premises .exactCountZero
          .exactInvariantStateCountZero (by simp) (by rfl)
      have selectedCriterion :=
        atomOfPremise context premises .quantumMechanicsCriterion
          .quantumMechanicsExactBreakingCriterion (by simp) (by rfl)
      exact
        context.framework
          |>.two_zero_exact_count_establishes_dynamical_breaking
            selectedSetup selectedCount selectedCriterion
  · rfl
  · rfl
  · rfl

theorem three_dimensional_instanton_route_is_semantically_realized
    (context : Context)
    (setup : context.framework.ThreeDimensionalInstantonSetup)
    (zeroModes : context.framework.ThreeDimensionalZeroModeCalculation)
    (undeformed : context.framework.UndeformedDiscreteCancellation)
    (deformation :
      context.framework.discreteSymmetryBreakingDeformationAt
        context.framework.threeDimensionalRegime)
    (sumCalculation : context.framework.DeformedInstantonSumCalculation)
    (noCancellation :
      ¬context.framework.instantonContributionsCancelAt
        context.framework.threeDimensionalRegime)
    (criterion :
      context.framework.OrderParameterBreakingCriterion
        context.framework.threeDimensionalRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalInstanton := by
  apply certifyIndependentRoute context .threeDimensionalInstanton
    threeDimensionalInstantonRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [threeDimensionalInstantonRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateThreeDimensionalSetup .threeDimensionalSetup
        .threeDimensionalInstantonSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateThreeDimensionalCalculation .threeDimensionalCalculation
        .threeDimensionalZeroModeCalculation (by decide) (by rfl)
          zeroModes
    · exact certifyPremiseFreeAtomStep context
        .stateThreeDimensionalCriterion .threeDimensionalCriterion
        .threeDimensionalOrderParameterBreakingCriterion
          (by decide) (by rfl) criterion
    · exact certifyPremiseFreeAtomStep context
        .retainUndeformedCancellation .undeformedCancellation
        .undeformedDiscreteCancellation (by decide) (by rfl) undeformed
    · exact certifyPremiseFreeAtomStep context
        .stateDiscreteBreakingDeformation .deformation
        .discreteBreakingDeformation (by decide) (by rfl) deformation
    · exact certifyPremiseFreeAtomStep context
        .stateDeformedSumCalculation .deformedSum
        .deformedInstantonSumCalculation (by decide) (by rfl)
          ⟨sumCalculation, noCancellation⟩
    · apply certifyPremiseAwareStep context
        .deriveThreeDimensionalBreaking
        [.threeDimensionalSetup, .threeDimensionalCalculation,
          .deformation, .deformedSum, .threeDimensionalCriterion]
        .threeDimensionalBreaking .threeDimensionalSupersymmetryBroken
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .threeDimensionalSetup
          .threeDimensionalInstantonSetup (by simp) (by rfl)
      have selectedZeroModes :=
        atomOfPremise context premises .threeDimensionalCalculation
          .threeDimensionalZeroModeCalculation (by simp) (by rfl)
      have selectedDeformation :=
        atomOfPremise context premises .deformation
          .discreteBreakingDeformation (by simp) (by rfl)
      have selectedSum :=
        atomOfPremise context premises .deformedSum
          .deformedInstantonSumCalculation (by simp) (by rfl)
      have selectedCriterion :=
        atomOfPremise context premises .threeDimensionalCriterion
          .threeDimensionalOrderParameterBreakingCriterion
            (by simp) (by rfl)
      exact
        context.framework
          |>.deformed_three_dimensional_instantons_break_supersymmetry
            selectedSetup selectedZeroModes selectedDeformation
              selectedSum.2 selectedSum.1 selectedCriterion
  · rfl
  · rfl
  · rfl

theorem four_dimensional_assessment_route_is_semantically_realized
    (context : Context)
    (conditions :
      context.framework.FourDimensionalPreliminaryConditions)
    (scale :
      context.framework.FourDimensionalInstantonScaleAssessment)
    (calculation :
      context.framework.FourDimensionalZeroModeCalculation)
    (threeFermion :
      context.framework.FourDimensionalThreeFermionLoopholeAssessment)
    (gaugeSectors :
      context.framework.FourDimensionalGaugeSectorZeroModeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalAssessment := by
  have conditionsClaim :=
    atomClaim context .fourDimensionalConditions
      .fourDimensionalPreliminaryConditions (by rfl) conditions
  have scaleClaim :=
    atomClaim context .scaleAssessment .instantonScaleAssessment
      (by rfl) scale
  have calculationClaim :=
    atomClaim context .fourDimensionalCalculation
      .fourDimensionalZeroModeCalculation (by rfl) calculation
  have threeFermionClaim :=
    atomClaim context .threeFermionLoophole
      .fourDimensionalThreeFermionLoopholeAssessment
        (by rfl) threeFermion
  have gaugeSectorsClaim :=
    atomClaim context .gaugeSectorZeroModes
      .fourDimensionalGaugeSectorZeroModeAssessment
        (by rfl) gaugeSectors
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fourDimensionalAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFourDimensionalConditions, .assessInstantonScale,
       .stateFourDimensionalCalculation,
       .deriveFourDimensionalObstruction,
       .assessThreeFermionLoophole,
       .assessGaugeSectorZeroModes]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateFourDimensionalConditions .fourDimensionalConditions
          (by decide) conditionsClaim
    · exact certifyPremiseFreeStep context
        .assessInstantonScale .scaleAssessment
          (by decide) scaleClaim
    · exact certifyPremiseFreeStep context
        .stateFourDimensionalCalculation .fourDimensionalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveFourDimensionalObstruction [.fourDimensionalCalculation]
        .fourDimensionalObstruction
        .straightforwardFourDimensionalRouteBlocked
          (by decide) (by rfl)
      intro premises
      have calculationFromPremises :=
        atomOfPremise context premises .fourDimensionalCalculation
          .fourDimensionalZeroModeCalculation (by simp) (by rfl)
      exact
        (context.framework
          |>.four_dimensional_zero_modes_block_straightforward_instanton_route
            calculationFromPremises).2.2
    · exact certifyPremiseFreeStep context
        .assessThreeFermionLoophole .threeFermionLoophole
          (by decide) threeFermionClaim
    · exact certifyPremiseFreeStep context
        .assessGaugeSectorZeroModes .gaugeSectorZeroModes
          (by decide) gaugeSectorsClaim
  exact
    certifyIndependentRoute context .fourDimensionalAssessment
      fourDimensionalAssessmentRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem gravitational_instantons_route_is_semantically_realized
    (context : Context)
    (pureObstruction :
      context.framework.PureSupergravityInstantonObstruction)
    (matterSetup : context.framework.GravityMatterTwoZeroModeSetup)
    (massCalculation :
      context.framework.GravitationalMassGenerationCalculation)
    (criterion :
      context.framework.LocalSupersymmetryMassCriterion
        context.framework.gravityMatterRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gravitationalInstantons := by
  apply certifyIndependentRoute context .gravitationalInstantons
    gravitationalInstantonsRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [gravitationalInstantonsRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .statePureGravityObstruction .pureGravityObstruction
        .pureSupergravityInstantonObstruction
          (by decide) (by rfl) pureObstruction
    · exact certifyPremiseFreeAtomStep context
        .stateGravityMatterSetup .gravityMatterSetup
        .gravityMatterTwoZeroModeSetup (by decide) (by rfl)
          matterSetup
    · exact certifyPremiseFreeAtomStep context
        .stateGravitationalMassCalculation .gravitationalMassCalculation
        .gravitationalMassGenerationCalculation (by decide) (by rfl)
          ⟨massCalculation, criterion⟩
    · apply certifyPremiseAwareStep context
        .deriveConditionalGravityMatterBreaking
        [.gravityMatterSetup, .gravitationalMassCalculation]
        .gravityMatterBreaking .conditionalGravityMatterBreaking
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .gravityMatterSetup
          .gravityMatterTwoZeroModeSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .gravitationalMassCalculation
          .gravitationalMassGenerationCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.gravity_matter_two_zero_mode_route_conditionally_breaks_supersymmetry
            selectedSetup selectedCalculation.1 selectedCalculation.2
  · rfl
  · rfl
  · rfl

theorem supersymmetric_technicolor_route_is_semantically_realized
    (context : Context)
    (setup : context.framework.SupersymmetricTechnicolorSetup)
    (bridge : context.framework.BoundGoldstinoBreakingBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .supersymmetricTechnicolor := by
  apply certifyIndependentRoute context .supersymmetricTechnicolor
    supersymmetricTechnicolorRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [supersymmetricTechnicolorRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTechnicolorSetup
        .technicolorSetup .supersymmetricTechnicolorSetup
        (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateBoundGoldstinoBridge .boundGoldstinoBridge
        .boundGoldstinoBreakingBridge (by decide) (by rfl) bridge
    · apply certifyPremiseAwareStep context
        .deriveConditionalTechnicolorBreaking
        [.technicolorSetup, .boundGoldstinoBridge]
        .technicolorBreaking .conditionalTechnicolorBreaking
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .technicolorSetup
          .supersymmetricTechnicolorSetup (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .boundGoldstinoBridge
          .boundGoldstinoBreakingBridge (by simp) (by rfl)
      exact
        context.framework
          |>.bound_goldstino_would_break_supersymmetry_and_electroweak_symmetry
            selectedSetup selectedBridge
    · exact certifyPremiseFreeAtomStep context
        .retainChiralInsufficiency .chiralInsufficiency
        .chiralBreakingInsufficient (by decide) (by rfl)
          DynamicalBreakingFramework.ChiralOrderData.chiral_breaking_does_not_logically_force_supersymmetry_breaking
  · rfl
  · rfl
  · rfl

theorem paper_scope_route_is_semantically_realized
    (context : Context)
    (assessment : context.framework.PaperScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope := by
  apply certifyIndependentRoute context .paperScope paperScopeRoute
    (by rfl) (by rfl)
  · intro stepId stepMem
    simp [paperScopeRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateQualitativeScope
        .qualitativeScope .qualitativeScopeAssessment
        (by decide) (by rfl) assessment
    · apply certifyPremiseAwareStep context
        .retainNoRealisticMechanism [.qualitativeScope]
        .noRealisticMechanism .noRealisticFourDimensionalMechanism
          (by decide) (by rfl)
      intro premises
      have selectedAssessment :=
        atomOfPremise context premises .qualitativeScope
          .qualitativeScopeAssessment (by simp) (by rfl)
      exact
        context.framework
          |>.paper_scope_excludes_realistic_four_dimensional_mechanism
            selectedAssessment
    · apply certifyPremiseAwareStep context
        .distinguishGlobalAndLocalVacuumEnergy [.qualitativeScope]
        .globalLocalDistinction .globalLocalVacuumEnergyDistinction
          (by decide) (by rfl)
      intro premises
      have selectedAssessment :=
        atomOfPremise context premises .qualitativeScope
          .qualitativeScopeAssessment (by simp) (by rfl)
      exact
        context.framework
          |>.paper_scope_distinguishes_global_and_local_vacuum_energy
            selectedAssessment
    · apply certifyPremiseAwareStep context .retainOpenQuestion
        [.qualitativeScope, .noRealisticMechanism]
        .openQuestion .fourDimensionalQuestionOpen (by decide) (by rfl)
      intro premises
      have selectedAssessment :=
        atomOfPremise context premises .qualitativeScope
          .qualitativeScopeAssessment (by simp) (by rfl)
      have selectedNoMechanism :=
        atomOfPremise context premises .noRealisticMechanism
          .noRealisticFourDimensionalMechanism (by simp) (by rfl)
      exact
        context.framework
          |>.qualitative_scope_and_no_mechanism_keep_question_open
            selectedAssessment selectedNoMechanism
  · rfl
  · rfl
  · rfl

theorem all_routes_are_semantically_realizable
    (context : Context)
    (hamiltonian :
      context.framework.HamiltonianSquareCalculation
        context.framework.globalVacuumRegime)
    (ground :
      context.framework.GroundStateCalculation
        context.framework.globalVacuumRegime)
    (density :
      context.framework.GroundEnergyEqualsVacuumEnergyDensity
        context.framework.globalVacuumRegime)
    (currentAlgebra :
      context.framework.GoldstinoCurrentAlgebraCalculation
        context.framework.globalVacuumRegime)
    (perturbativeSetup : context.framework.PerturbativeSemisimpleSetup)
    (auxiliaryCalculation :
      context.framework.FiniteOrderAuxiliaryCalculation)
    (auxiliaryNecessity :
      context.framework.PerturbativeBreakingRequiresAuxiliaryExpectation)
    (uOneException : context.framework.FundamentalUOneDTermException)
    (quantumMechanicsSetup :
      context.framework.TwoZeroQuantumMechanicsSetup)
    (normalizability :
      context.framework.QuantumMechanicsNormalizabilityCalculation)
    (quantumMechanicsCriterion :
      context.framework.QuantumMechanicsExactBreakingCriterion)
    (threeDimensionalSetup :
      context.framework.ThreeDimensionalInstantonSetup)
    (threeDimensionalZeroModes :
      context.framework.ThreeDimensionalZeroModeCalculation)
    (undeformed : context.framework.UndeformedDiscreteCancellation)
    (deformation :
      context.framework.discreteSymmetryBreakingDeformationAt
        context.framework.threeDimensionalRegime)
    (deformedSum : context.framework.DeformedInstantonSumCalculation)
    (noCancellation :
      ¬context.framework.instantonContributionsCancelAt
        context.framework.threeDimensionalRegime)
    (threeDimensionalCriterion :
      context.framework.OrderParameterBreakingCriterion
        context.framework.threeDimensionalRegime)
    (fourDimensionalConditions :
      context.framework.FourDimensionalPreliminaryConditions)
    (scale : context.framework.FourDimensionalInstantonScaleAssessment)
    (fourDimensionalCalculation :
      context.framework.FourDimensionalZeroModeCalculation)
    (threeFermion :
      context.framework.FourDimensionalThreeFermionLoopholeAssessment)
    (gaugeSectors :
      context.framework.FourDimensionalGaugeSectorZeroModeAssessment)
    (pureObstruction :
      context.framework.PureSupergravityInstantonObstruction)
    (matterSetup : context.framework.GravityMatterTwoZeroModeSetup)
    (massCalculation :
      context.framework.GravitationalMassGenerationCalculation)
    (gravityCriterion :
      context.framework.LocalSupersymmetryMassCriterion
        context.framework.gravityMatterRegime)
    (technicolorSetup : context.framework.SupersymmetricTechnicolorSetup)
    (boundGoldstinoBridge : context.framework.BoundGoldstinoBreakingBridge)
    (scopeAssessment : context.framework.PaperScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have vacuumCertificate :=
    vacuum_energy_and_goldstino_route_is_semantically_realized
      context hamiltonian ground density currentAlgebra
  have perturbativeCertificate :=
    perturbative_protection_route_is_semantically_realized
      context perturbativeSetup auxiliaryCalculation auxiliaryNecessity
        uOneException
  have quantumMechanicsCertificate :=
    quantum_mechanics_example_route_is_semantically_realized
      context quantumMechanicsSetup normalizability
        quantumMechanicsCriterion
  have threeDimensionalCertificate :=
    three_dimensional_instanton_route_is_semantically_realized
      context threeDimensionalSetup threeDimensionalZeroModes undeformed
        deformation deformedSum noCancellation threeDimensionalCriterion
  have fourDimensionalCertificate :=
    four_dimensional_assessment_route_is_semantically_realized
      context fourDimensionalConditions scale fourDimensionalCalculation
        threeFermion gaugeSectors
  have gravityCertificate :=
    gravitational_instantons_route_is_semantically_realized
      context pureObstruction matterSetup massCalculation gravityCriterion
  have technicolorCertificate :=
    supersymmetric_technicolor_route_is_semantically_realized
      context technicolorSetup boundGoldstinoBridge
  have scopeCertificate :=
    paper_scope_route_is_semantically_realized context scopeAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.vacuumEnergyAndGoldstino, .perturbativeProtection,
      .quantumMechanicsExample, .threeDimensionalInstanton,
      .fourDimensionalAssessment, .gravitationalInstantons,
      .supersymmetricTechnicolor, .paperScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vacuumCertificate
  · exact perturbativeCertificate
  · exact quantumMechanicsCertificate
  · exact threeDimensionalCertificate
  · exact fourDimensionalCertificate
  · exact gravityCertificate
  · exact technicolorCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.WittenDynamicalBreaking1981
