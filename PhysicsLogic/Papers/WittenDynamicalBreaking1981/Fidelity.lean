import PhysicsLogic.Papers.WittenDynamicalBreaking1981.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for WittenDynamicalBreaking1981

Global vacuum-energy criteria, derivative versus Goldstino supercurrent couplings, four-dimensional instanton zero modes, unresolved three-fermion loopholes, deferred two-mode sectors, scalar condensates, and supersymmetry-breaking order parameters remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenDynamicalBreaking1981

open PhysicsLogic.Logic

universe
  uState uRegime uSupercharge uFermion uAuxiliary uInstanton uEffectiveOperator

namespace Fidelity

open DynamicalBreakingFramework.GoldstinoCouplingData
open DynamicalBreakingFramework.FourDimensionalZeroModeData
open DynamicalBreakingFramework.ChiralCondensateCountermodels
open DynamicalBreakingFramework.SourceFormulaCountermodels
open SupersymmetricQuantumMechanicsFormulaReadout
open MonopoleInstantonFormulaReadout
open PhysicsLogic.Framework.SupersymmetricOperator
open PhysicsLogic.Framework.SupersymmetricOperator.GroundAttainmentCountermodels

def vacuumCriterionDependencySteps : List StepId :=
  [.deriveVacuumCriterion, .stateHamiltonianCalculation, .stateGroundStateCalculation]

def positiveEnergyDependencySteps : List StepId :=
  [.derivePositiveEnergy, .stateHamiltonianCalculation, .stateGroundStateCalculation]

def goldstinoDependencySteps : List StepId :=
  [.deriveGoldstino, .derivePositiveEnergy, .stateHamiltonianCalculation,
   .stateGroundStateCalculation, .stateCurrentAlgebraCalculation]

def perturbativeProtectionDependencySteps : List StepId :=
  [.derivePerturbativeProtection, .statePerturbativeSetup, .stateAuxiliaryCalculation,
   .stateAuxiliaryNecessity]

def exactCountZeroDependencySteps : List StepId :=
  [.deriveExactCountZero, .stateQuantumMechanicsSetup,
   .stateNormalizabilityCalculation]

def quantumMechanicsBreakingDependencySteps : List StepId :=
  [.deriveQuantumMechanicsBreaking, .stateQuantumMechanicsSetup,
   .deriveExactCountZero, .stateNormalizabilityCalculation,
   .stateQuantumMechanicsCriterion]

def threeDimensionalBreakingDependencySteps : List StepId :=
  [.deriveThreeDimensionalBreaking, .stateThreeDimensionalSetup,
   .stateThreeDimensionalCalculation, .stateDiscreteBreakingDeformation,
   .stateDeformedSumCalculation, .stateThreeDimensionalCriterion]

def fourDimensionalObstructionDependencySteps : List StepId :=
  [.deriveFourDimensionalObstruction, .stateFourDimensionalCalculation]

def gravityMatterBreakingDependencySteps : List StepId :=
  [.deriveConditionalGravityMatterBreaking, .stateGravityMatterSetup,
   .stateGravitationalMassCalculation]

def technicolorBreakingDependencySteps : List StepId :=
  [.deriveConditionalTechnicolorBreaking, .stateTechnicolorSetup,
   .stateBoundGoldstinoBridge]

def noRealisticMechanismDependencySteps : List StepId :=
  [.retainNoRealisticMechanism, .stateQualitativeScope]

def globalLocalDistinctionDependencySteps : List StepId :=
  [.distinguishGlobalAndLocalVacuumEnergy, .stateQualitativeScope]

def openQuestionDependencySteps : List StepId :=
  [.retainOpenQuestion, .stateQualitativeScope, .retainNoRealisticMechanism]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .hamiltonian, expectedSteps := [.stateHamiltonianCalculation] },
   { claim := .groundState, expectedSteps := [.stateGroundStateCalculation] },
   { claim := .vacuumCriterion, expectedSteps := vacuumCriterionDependencySteps },
   { claim := .positiveEnergy, expectedSteps := positiveEnergyDependencySteps },
   { claim := .currentAlgebra, expectedSteps := [.stateCurrentAlgebraCalculation] },
   { claim := .goldstino, expectedSteps := goldstinoDependencySteps },
   { claim := .derivativeQualification, expectedSteps := [.retainDerivativeQualification] },
   { claim := .perturbativeSetup, expectedSteps := [.statePerturbativeSetup] },
   { claim := .auxiliaryCalculation, expectedSteps := [.stateAuxiliaryCalculation] },
   { claim := .auxiliaryNecessity, expectedSteps := [.stateAuxiliaryNecessity] },
   { claim := .perturbativeProtection, expectedSteps := perturbativeProtectionDependencySteps },
   { claim := .uOneException, expectedSteps := [.retainUOneException] },
   { claim := .quantumMechanicsSetup, expectedSteps := [.stateQuantumMechanicsSetup] },
   { claim := .normalizability, expectedSteps := [.stateNormalizabilityCalculation] },
   { claim := .quantumMechanicsCriterion, expectedSteps := [.stateQuantumMechanicsCriterion] },
   { claim := .exactCountZero, expectedSteps := exactCountZeroDependencySteps },
   { claim := .quantumMechanicsBreaking, expectedSteps := quantumMechanicsBreakingDependencySteps },
   { claim := .threeDimensionalSetup, expectedSteps := [.stateThreeDimensionalSetup] },
   { claim := .threeDimensionalCalculation, expectedSteps := [.stateThreeDimensionalCalculation] },
   { claim := .threeDimensionalCriterion, expectedSteps := [.stateThreeDimensionalCriterion] },
   { claim := .undeformedCancellation, expectedSteps := [.retainUndeformedCancellation] },
   { claim := .deformation, expectedSteps := [.stateDiscreteBreakingDeformation] },
   { claim := .deformedSum, expectedSteps := [.stateDeformedSumCalculation] },
   { claim := .threeDimensionalBreaking, expectedSteps := threeDimensionalBreakingDependencySteps },
   { claim := .fourDimensionalConditions, expectedSteps := [.stateFourDimensionalConditions] },
   { claim := .scaleAssessment, expectedSteps := [.assessInstantonScale] },
   { claim := .fourDimensionalCalculation, expectedSteps := [.stateFourDimensionalCalculation] },
   { claim := .threeFermionLoophole, expectedSteps := [.assessThreeFermionLoophole] },
   { claim := .gaugeSectorZeroModes, expectedSteps := [.assessGaugeSectorZeroModes] },
   { claim := .fourDimensionalObstruction, expectedSteps := fourDimensionalObstructionDependencySteps },
   { claim := .pureGravityObstruction, expectedSteps := [.statePureGravityObstruction] },
   { claim := .gravityMatterSetup, expectedSteps := [.stateGravityMatterSetup] },
   { claim := .gravitationalMassCalculation, expectedSteps := [.stateGravitationalMassCalculation] },
   { claim := .gravityMatterBreaking, expectedSteps := gravityMatterBreakingDependencySteps },
   { claim := .technicolorSetup, expectedSteps := [.stateTechnicolorSetup] },
   { claim := .boundGoldstinoBridge, expectedSteps := [.stateBoundGoldstinoBridge] },
   { claim := .technicolorBreaking, expectedSteps := technicolorBreakingDependencySteps },
   { claim := .chiralInsufficiency, expectedSteps := [.retainChiralInsufficiency] },
   { claim := .qualitativeScope, expectedSteps := [.stateQualitativeScope] },
   { claim := .noRealisticMechanism, expectedSteps := noRealisticMechanismDependencySteps },
   { claim := .globalLocalDistinction, expectedSteps := globalLocalDistinctionDependencySteps },
   { claim := .openQuestion, expectedSteps := openQuestionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .hamiltonian, expectedStatuses := [.paperDerivation] },
   { claim := .groundState, expectedStatuses := [.physicalPrinciple] },
   { claim := .vacuumCriterion, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .positiveEnergy, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .currentAlgebra, expectedStatuses := [.paperDerivation] },
   { claim := .goldstino, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] },
   { claim := .derivativeQualification, expectedStatuses := [.interpretiveInference] },
   { claim := .perturbativeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .auxiliaryCalculation, expectedStatuses := [.importedResult] },
   { claim := .auxiliaryNecessity, expectedStatuses := [.physicalPrinciple] },
   { claim := .perturbativeProtection, expectedStatuses := [.logicalRule, .physicalPrinciple, .importedResult] },
   { claim := .uOneException, expectedStatuses := [.paperDerivation] },
   { claim := .quantumMechanicsSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .normalizability, expectedStatuses := [.paperDerivation] },
   { claim := .quantumMechanicsCriterion, expectedStatuses := [.physicalPrinciple] },
   { claim := .exactCountZero, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .quantumMechanicsBreaking, expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .threeDimensionalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .threeDimensionalCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .threeDimensionalCriterion, expectedStatuses := [.physicalPrinciple] },
   { claim := .undeformedCancellation, expectedStatuses := [.paperDerivation] },
   { claim := .deformation, expectedStatuses := [.deformationArgument] },
   { claim := .deformedSum, expectedStatuses := [.paperDerivation] },
   { claim := .threeDimensionalBreaking, expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .deformationArgument] },
   { claim := .fourDimensionalConditions, expectedStatuses := [.physicalPrinciple] },
   { claim := .scaleAssessment, expectedStatuses := [.controlledApproximation] },
   { claim := .fourDimensionalCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .threeFermionLoophole, expectedStatuses := [.authorExpectation] },
   { claim := .gaugeSectorZeroModes, expectedStatuses := [.deferredCalculation] },
   { claim := .fourDimensionalObstruction, expectedStatuses := [.paperDerivation] },
   { claim := .pureGravityObstruction, expectedStatuses := [.paperDerivation] },
   { claim := .gravityMatterSetup, expectedStatuses := [.authorExpectation] },
   { claim := .gravitationalMassCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .gravityMatterBreaking, expectedStatuses := [.authorExpectation, .deferredCalculation] },
   { claim := .technicolorSetup, expectedStatuses := [.authorExpectation] },
   { claim := .boundGoldstinoBridge, expectedStatuses := [.physicalPrinciple] },
   { claim := .technicolorBreaking, expectedStatuses := [.authorExpectation, .physicalPrinciple] },
   { claim := .chiralInsufficiency, expectedStatuses := [.paperDerivation] },
   { claim := .qualitativeScope, expectedStatuses := [.openObligation] },
   { claim := .noRealisticMechanism, expectedStatuses := [.openObligation] },
   { claim := .globalLocalDistinction, expectedStatuses := [.physicalPrinciple, .openObligation] },
   { claim := .openQuestion, expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .vacuumEnergyAndGoldstino, expectedRoutes := [] },
   { route := .perturbativeProtection, expectedRoutes := [] },
   { route := .quantumMechanicsExample, expectedRoutes := [] },
   { route := .threeDimensionalInstanton, expectedRoutes := [] },
   { route := .fourDimensionalAssessment, expectedRoutes := [] },
   { route := .gravitationalInstantons, expectedRoutes := [] },
   { route := .supersymmetricTechnicolor, expectedRoutes := [] },
   { route := .paperScope, expectedRoutes := [] }]

inductive BoundaryId where
  | zeroInfimumNotAttainedGroundState
  | positiveStateEnergiesNotUniformGap
  | masslessDerivativeFermionNotGoldstinoCoupling
  | fourZeroModesNotClosedThreeFermionLoophole
  | twoZeroModeCandidateNotEstablishedBreaking
  | scalarChiralCondensateNotSupersymmetryBreaking
  | positiveEnergyNotSquaredGoldstinoCoupling
  | derivativeCoefficientNotNonzeroSoftMatrixElement
  | cubicCurrentFalloffNotNonzeroSurfaceResidue
  | derivativeSupercurrentNotNonderivativeGoldstinoCoupling
  | vacuumCouplingIdentityNotGoldstinoSurfacePole
  | twoClassicalZerosNotNormalizableExactState
  | oneDecayingTailNotNormalizableSpinComponent
  | superchargeScalarCoefficientsNotPauliAxisAssignment
  | superchargeCoefficientsNotSpinDerivativeHamiltonian
  | numericHamiltonianNotSigmaThreeAxis
  | symmetricSuTwoVacuumNotHiggsedMonopoleBranch
  | higgsedGaugeBreakingNotMasslessGoldstinoCandidate
  | higgsedGaugeBreakingNotHiggsTripletContent
  | oppositeMonopoleFluxesNotBianchiIdentity
  | higgsedZeroEnergyNotSymmetricScalarVacuum
  | twoTotalZeroModesNotMixedSpeciesSaturation
  | twoZeroModesNotVacuumInsertionSaturation
  | bilinearSaturationNotVacuumSaturation
  | nonzeroMonopoleInsertionNotNonzeroSignedSum
  | oppositeChargesNotUnequalUndeformedWeights
  | totalDerivativeThetaNotGenuineDiscreteBreaking
  | twoZeroModesNotGenuineDiscreteBreaking
  | equalWeightsNotCancellationWithoutOppositeCharges
  | threeDimensionalDeformationNotFourDimensionalBreaking
  | finiteOrderZeroEnergyNotExactZeroEnergy
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .zeroInfimumNotAttainedGroundState =>
      PaperFidelity.Separates
        (accumulatingPairs.AlgebraAt ∧
          IsGLB {value : Real | ∃ state : State, NormalizedAt state ∧
            accumulatingPairs.energyData.energy state = value} 0)
        (∃ value : Real, accumulatingPairs.energyData.AttainedGroundEnergyAt value)
  | .positiveStateEnergiesNotUniformGap =>
      PaperFidelity.Separates
        (NormalizedAt (boson 0) ∧
          ∀ state : State, NormalizedAt state ->
            0 < accumulatingPairs.energyData.energy state)
        (∃ gap : Real, 0 < gap ∧
          ∀ state : State, NormalizedAt state ->
            gap ≤ accumulatingPairs.energyData.energy state)
  | .masslessDerivativeFermionNotGoldstinoCoupling =>
      PaperFidelity.Separates
        (derivativeNeutralFermionWithoutGoldstinoCoupling.HasMasslessFermion ∧ derivativeNeutralFermionWithoutGoldstinoCoupling.HasNeutralFermion ∧ derivativeNeutralFermionWithoutGoldstinoCoupling.HasDerivativeSupercurrentCoupling)
        (derivativeNeutralFermionWithoutGoldstinoCoupling.HasGoldstinoSupercurrentCoupling)
  | .fourZeroModesNotClosedThreeFermionLoophole =>
      PaperFidelity.Separates
        (fourZeroModesWithUnresolvedThreeFermionCoupling.HasFourFermionZeroModes)
        (fourZeroModesWithUnresolvedThreeFermionCoupling.HasClosedThreeFermionLoophole)
  | .twoZeroModeCandidateNotEstablishedBreaking =>
      PaperFidelity.Separates
        (deferredTwoZeroModeInstantonWithoutBreakingCalculation.HasTwoZeroModeCandidate)
        (deferredTwoZeroModeInstantonWithoutBreakingCalculation.HasEstablishedSupersymmetryBreaking)
  | .scalarChiralCondensateNotSupersymmetryBreaking =>
      PaperFidelity.Separates
        (scalarCondensateWithoutSupersymmetryBreaking.HasBrokenScalarChiralSymmetry)
        (scalarCondensateWithoutSupersymmetryBreaking.HasSupersymmetryBreakingOrderParameter)
  | .positiveEnergyNotSquaredGoldstinoCoupling =>
      PaperFidelity.Separates
        (0 < wrongGoldstinoSquaredCoupling.vacuumEnergyDensityValue)
        wrongGoldstinoSquaredCoupling.EquationSevenVacuumCouplingAt
  | .derivativeCoefficientNotNonzeroSoftMatrixElement =>
      PaperFidelity.Separates
        (derivativeOnlyCurrent.DerivativeCurrentMatrixElementAt ∧
          derivativeOnlyCurrent.derivativeCouplingCoefficient ≠ 0)
        (derivativeOnlyCurrent.derivativeMatrixElementAt 0 ≠ 0)
  | .cubicCurrentFalloffNotNonzeroSurfaceResidue =>
      PaperFidelity.Separates
        (derivativeOnlyCurrent.currentTwoPointFalloffPower = 3)
        (0 < derivativeOnlyCurrent.currentAlgebraSurfaceResidue)
  | .derivativeSupercurrentNotNonderivativeGoldstinoCoupling =>
      PaperFidelity.Separates
        derivativeOnlyCurrent.DerivativeCurrentMatrixElementAt
        (derivativeOnlyCurrent.nonderivativeCouplingValue ≠ 0)
  | .vacuumCouplingIdentityNotGoldstinoSurfacePole =>
      PaperFidelity.Separates
        wrongCurrentSurfacePole.EquationSevenVacuumCouplingAt
        wrongCurrentSurfacePole.GoldstinoSurfaceTermAt
  | .twoClassicalZerosNotNormalizableExactState =>
      PaperFidelity.Separates
        quadraticTwoZeroWitnessReadout.TwoZeroSuperpotentialAt
        (∃ component : QuantumMechanicsSpinComponent,
          quadraticTwoZeroWitnessReadout.SpinComponentNormalizableAt
            component)
  | .oneDecayingTailNotNormalizableSpinComponent =>
      PaperFidelity.Separates
        (quadraticTwoZeroWitnessReadout.tailLeadingExponentCoefficientAt
          .up .negativeInfinity < 0)
        (quadraticTwoZeroWitnessReadout.SpinComponentNormalizableAt .up)
  | .superchargeScalarCoefficientsNotPauliAxisAssignment =>
      PaperFidelity.Separates
        (CorrectSuperchargeScalarCoefficientsAt swappedPauliAxisSupercharges)
        swappedPauliAxisSupercharges.EquationTwentyEightSuperchargesAt
  | .superchargeCoefficientsNotSpinDerivativeHamiltonian =>
      PaperFidelity.Separates
        wrongSpinDerivativeHamiltonian.EquationTwentyEightSuperchargesAt
        wrongSpinDerivativeHamiltonian.EquationTwentyNineHamiltonianAt
  | .numericHamiltonianNotSigmaThreeAxis =>
      PaperFidelity.Separates
        (HamiltonianNumericFormulaAt wrongHamiltonianPauliAxis)
        wrongHamiltonianPauliAxis.EquationTwentyNineHamiltonianAt
  | .symmetricSuTwoVacuumNotHiggsedMonopoleBranch =>
      PaperFidelity.Separates
        (SymmetricGaugeVacuumAt symmetricUnresolvedGaugeVacuum)
        symmetricUnresolvedGaugeVacuum.FormulaDomainAt
  | .higgsedGaugeBreakingNotMasslessGoldstinoCandidate =>
      PaperFidelity.Separates
        (HiggsedGaugeBreakingAt higgsedVacuumWithoutMasslessFermion)
        (higgsedVacuumWithoutMasslessFermion.masslessFermionCount = 1)
  | .higgsedGaugeBreakingNotHiggsTripletContent =>
      PaperFidelity.Separates
        (HiggsedGaugeBreakingAt higgsedVacuumWithoutHiggsTriplet)
        (higgsedVacuumWithoutHiggsTriplet.higgsTripletComponentCount = 3)
  | .oppositeMonopoleFluxesNotBianchiIdentity =>
      PaperFidelity.Separates
        (OppositeNonzeroMagneticChargesAt chargedMonopoleWithoutBianchiReduction)
        chargedMonopoleWithoutBianchiReduction.OppositeTopologicalChargesAt
  | .higgsedZeroEnergyNotSymmetricScalarVacuum =>
      PaperFidelity.Separates
        (SelectedHiggsedZeroEnergyAt higgsedOnlyScalarPotential)
        (higgsedOnlyScalarPotential.scalarPotentialValueAtMagnitude 0 = 0)
  | .twoTotalZeroModesNotMixedSpeciesSaturation =>
      PaperFidelity.Separates
        (TwoTotalModesAndBilinearCapacityAt sameSpeciesZeroModeMonopole)
        sameSpeciesZeroModeMonopole.TwoZeroModeSaturationAt
  | .twoZeroModesNotVacuumInsertionSaturation =>
      PaperFidelity.Separates
        originalMonopoleInstantonReadout.TwoZeroModeSaturationAt
        (VacuumInsertionSaturatesAt originalMonopoleInstantonReadout)
  | .bilinearSaturationNotVacuumSaturation =>
      PaperFidelity.Separates
        (OrderParameterInsertionSaturatesAt originalMonopoleInstantonReadout)
        (VacuumInsertionSaturatesAt originalMonopoleInstantonReadout)
  | .nonzeroMonopoleInsertionNotNonzeroSignedSum =>
      PaperFidelity.Separates
        (originalMonopoleInstantonReadout.instantonTopologicalIntegral ≠ 0)
        (originalMonopoleInstantonReadout.undeformedSignedOrderParameter ≠ 0)
  | .oppositeChargesNotUnequalUndeformedWeights =>
      PaperFidelity.Separates
        originalMonopoleInstantonReadout.OppositeTopologicalChargesAt
        (originalMonopoleInstantonReadout.undeformedInstantonWeight ≠
          originalMonopoleInstantonReadout.undeformedAntiInstantonWeight)
  | .totalDerivativeThetaNotGenuineDiscreteBreaking =>
      PaperFidelity.Separates
        (totalDerivativeOnlyMonopoleReadout.OppositeTopologicalChargesAt ∧
          totalDerivativeOnlyMonopoleReadout.totalDerivativeThetaContribution = 0)
        totalDerivativeOnlyMonopoleReadout.GenuineDiscreteBreakingDeformationAt
  | .twoZeroModesNotGenuineDiscreteBreaking =>
      PaperFidelity.Separates
        totalDerivativeOnlyMonopoleReadout.TwoZeroModeSaturationAt
        totalDerivativeOnlyMonopoleReadout.GenuineDiscreteBreakingDeformationAt
  | .equalWeightsNotCancellationWithoutOppositeCharges =>
      PaperFidelity.Separates
        (equalWeightSameChargeMonopoles.undeformedInstantonWeight =
          equalWeightSameChargeMonopoles.undeformedAntiInstantonWeight)
        (equalWeightSameChargeMonopoles.undeformedSignedOrderParameter = 0)
  | .threeDimensionalDeformationNotFourDimensionalBreaking =>
      PaperFidelity.Separates
        (MonopoleInstantonFormulaReadout.SourceDeformationFormulaAt
          threeDimensionalBreakingWithUnbrokenFourDimensionalSector.threeDimensionalInstantonReadout)
        threeDimensionalBreakingWithUnbrokenFourDimensionalSector.FourDimensionalBreakingAt
  | .finiteOrderZeroEnergyNotExactZeroEnergy =>
      PaperFidelity.Separates
        finiteOrderProtectionWithExactBreaking.AllFiniteOrderEnergiesVanishAt
        finiteOrderProtectionWithExactBreaking.ExactZeroEnergyVacuumAt

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | zeroInfimumNotAttainedGroundState =>
      exact ⟨⟨accumulating_pairs_obey_actual_supersymmetry_algebra,
        zero_is_the_greatest_lower_bound_of_actual_normalized_energies⟩,
        actual_supersymmetry_and_zero_lower_bound_do_not_supply_an_attained_ground_state.2.2.2⟩
  | positiveStateEnergiesNotUniformGap =>
      refine ⟨⟨basis_boson_is_normalized 0,
        every_normalized_state_has_strictly_positive_energy⟩, ?_⟩
      rintro ⟨gap, positive, lowerBound⟩
      obtain ⟨state, normalized, _positive, smaller⟩ :=
        normalized_positive_energy_states_exist_arbitrarily_close_to_zero gap positive
      exact (not_lt_of_ge (lowerBound state normalized)) smaller
  | masslessDerivativeFermionNotGoldstinoCoupling =>
      exact by have w := derivative_massless_neutral_fermion_does_not_supply_goldstino; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | fourZeroModesNotClosedThreeFermionLoophole =>
      exact four_zero_mode_count_does_not_close_three_fermion_loophole
  | twoZeroModeCandidateNotEstablishedBreaking =>
      exact deferred_unbroken_two_zero_mode_sector_does_not_establish_breaking
  | scalarChiralCondensateNotSupersymmetryBreaking =>
      exact scalar_chiral_condensate_does_not_force_supersymmetry_breaking
  | positiveEnergyNotSquaredGoldstinoCoupling =>
      exact positive_vacuum_energy_does_not_determine_goldstino_coupling_formula
  | derivativeCoefficientNotNonzeroSoftMatrixElement =>
      exact derivative_current_coefficient_does_not_give_nonzero_soft_coupling
  | cubicCurrentFalloffNotNonzeroSurfaceResidue =>
      exact correct_current_falloff_does_not_supply_nonzero_surface_residue
  | derivativeSupercurrentNotNonderivativeGoldstinoCoupling =>
      exact derivative_supercurrent_formula_does_not_supply_goldstino_coupling
  | vacuumCouplingIdentityNotGoldstinoSurfacePole =>
      exact vacuum_coupling_identity_does_not_supply_goldstino_surface_pole
  | twoClassicalZerosNotNormalizableExactState =>
      exact two_classical_zeros_do_not_supply_a_normalizable_exact_state
  | oneDecayingTailNotNormalizableSpinComponent =>
      exact one_decaying_tail_does_not_make_a_spin_component_normalizable
  | superchargeScalarCoefficientsNotPauliAxisAssignment =>
      exact
        scalar_supercharge_coefficients_do_not_determine_pauli_axis_assignment
  | superchargeCoefficientsNotSpinDerivativeHamiltonian =>
      exact correct_supercharges_do_not_supply_hamiltonian_spin_derivative
  | numericHamiltonianNotSigmaThreeAxis =>
      exact numerical_hamiltonian_formula_does_not_determine_sigma_three_axis
  | symmetricSuTwoVacuumNotHiggsedMonopoleBranch =>
      exact
        symmetric_su_two_vacuum_is_not_the_analyzed_higgsed_monopole_branch
  | higgsedGaugeBreakingNotMasslessGoldstinoCandidate =>
      exact higgsed_gauge_breaking_does_not_supply_massless_goldstino_candidate
  | higgsedGaugeBreakingNotHiggsTripletContent =>
      exact higgsed_gauge_breaking_does_not_determine_higgs_triplet_content
  | oppositeMonopoleFluxesNotBianchiIdentity =>
      exact opposite_nonzero_monopole_fluxes_do_not_supply_bianchi_identity
  | higgsedZeroEnergyNotSymmetricScalarVacuum =>
      exact selected_higgsed_zero_energy_does_not_supply_the_symmetric_vacuum
  | twoTotalZeroModesNotMixedSpeciesSaturation =>
      exact
        two_total_zero_modes_do_not_supply_mixed_fermion_bilinear_saturation
  | twoZeroModesNotVacuumInsertionSaturation =>
      exact two_fermion_zero_modes_do_not_saturate_a_vacuum_insertion
  | bilinearSaturationNotVacuumSaturation =>
      exact bilinear_saturation_does_not_imply_vacuum_saturation
  | nonzeroMonopoleInsertionNotNonzeroSignedSum =>
      exact nonzero_monopole_insertion_does_not_prevent_signed_cancellation
  | oppositeChargesNotUnequalUndeformedWeights =>
      exact opposite_monopole_charges_do_not_make_undeformed_weights_unequal
  | totalDerivativeThetaNotGenuineDiscreteBreaking =>
      exact total_derivative_theta_term_does_not_supply_genuine_discrete_breaking
  | twoZeroModesNotGenuineDiscreteBreaking =>
      exact two_zero_modes_do_not_supply_genuine_discrete_breaking
  | equalWeightsNotCancellationWithoutOppositeCharges =>
      exact equal_weights_do_not_cancel_without_opposite_topological_charges
  | threeDimensionalDeformationNotFourDimensionalBreaking =>
      exact
        three_dimensional_deformed_weights_do_not_establish_four_dimensional_breaking
  | finiteOrderZeroEnergyNotExactZeroEnergy =>
      exact finite_order_zero_vacuum_energy_does_not_imply_exact_unbroken_vacuum

theorem fidelity_certificate
    {State : Type uState} {Regime : Type uRegime}
    {Supercharge : Type uSupercharge} {Fermion : Type uFermion}
    {Auxiliary : Type uAuxiliary} {Instanton : Type uInstanton}
    {EffectiveOperator : Type uEffectiveOperator}
    (context : SemanticContext
      State Regime Supercharge Fermion Auxiliary Instanton EffectiveOperator)
    (vacuumEnergyAndGoldstino : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumEnergyAndGoldstino)
    (perturbativeProtection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeProtection)
    (quantumMechanicsExample : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumMechanicsExample)
    (threeDimensionalInstanton : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeDimensionalInstanton)
    (fourDimensionalAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalAssessment)
    (gravitationalInstantons : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gravitationalInstantons)
    (supersymmetricTechnicolor : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .supersymmetricTechnicolor)
    (paperScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | vacuumEnergyAndGoldstino => exact vacuumEnergyAndGoldstino
  | perturbativeProtection => exact perturbativeProtection
  | quantumMechanicsExample => exact quantumMechanicsExample
  | threeDimensionalInstanton => exact threeDimensionalInstanton
  | fourDimensionalAssessment => exact fourDimensionalAssessment
  | gravitationalInstantons => exact gravitationalInstantons
  | supersymmetricTechnicolor => exact supersymmetricTechnicolor
  | paperScope => exact paperScope

end Fidelity

end PhysicsLogic.Papers.WittenDynamicalBreaking1981
