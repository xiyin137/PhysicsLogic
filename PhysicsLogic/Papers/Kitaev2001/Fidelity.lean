import PhysicsLogic.Papers.Kitaev2001.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kitaev 2001

Exact special points, boundary-root phases, finite-size Majorana splitting,
adiabatic parity cycles, loop parity, Pfaffian invariants, weak-pairing gap
conditions, and an experimentally unverified Josephson proposal are distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kitaev2001

open PhysicsLogic.Logic

namespace Fidelity

def exactSpecialPointDependencySteps : List StepId :=
  [.deriveSpecialResult, .stateSpecialSetup, .supplySpecialCalculation]

def boundaryFormulaDependencySteps : List StepId :=
  [.retainBoundaryFormula, .stateBoundarySetup,
    .supplyBoundaryCalculation]

def boundaryPhaseDependencySteps : List StepId :=
  [.deriveBoundaryResult, .stateBoundarySetup,
    .supplyBoundaryCalculation, .retainBoundaryFormula]

def finiteChainSetupDependencySteps : List StepId :=
  [.stateFiniteSetup] ++ boundaryPhaseDependencySteps

def finiteChainFormulaDependencySteps : List StepId :=
  [.retainFiniteFormula] ++ finiteChainSetupDependencySteps ++
    [.supplyFiniteCalculation]

def finiteChainSplittingDependencySteps : List StepId :=
  [.deriveFiniteResult] ++ finiteChainSetupDependencySteps ++
    [.supplyFiniteCalculation, .retainFiniteFormula]

def phaseCycleSetupDependencySteps : List StepId :=
  [.stateCycleSetup] ++ finiteChainSplittingDependencySteps

def phaseCycleFormulaDependencySteps : List StepId :=
  [.retainCycleFormula] ++ phaseCycleSetupDependencySteps ++
    [.supplyCycleCalculation]

def phaseCycleParityDependencySteps : List StepId :=
  [.deriveCycleResult] ++ phaseCycleSetupDependencySteps ++
    [.supplyCycleCalculation, .retainCycleFormula]

def majoranaLoopFormulaDependencySteps : List StepId :=
  [.retainLoopFormula, .stateNumberSetup, .supplyNumberCalculation]

def majoranaNumberDependencySteps : List StepId :=
  [.deriveNumberResult, .stateNumberSetup, .supplyNumberCalculation,
    .retainLoopFormula]

def pfaffianSetupDependencySteps : List StepId :=
  [.statePfaffianSetup] ++ majoranaNumberDependencySteps

def pfaffianFormulaDependencySteps : List StepId :=
  [.retainPfaffianFormula] ++ pfaffianSetupDependencySteps ++
    [.supplyPfaffianCalculation]

def pfaffianInvariantDependencySteps : List StepId :=
  [.derivePfaffianResult] ++ pfaffianSetupDependencySteps ++
    [.supplyPfaffianCalculation, .retainPfaffianFormula]

def weakPairingSetupDependencySteps : List StepId :=
  [.stateWeakSetup] ++ pfaffianInvariantDependencySteps

def weakPairingFormulaDependencySteps : List StepId :=
  [.retainWeakFormula] ++ weakPairingSetupDependencySteps ++
    [.supplyWeakCalculation]

def weakPairingCriterionDependencySteps : List StepId :=
  [.deriveWeakResult] ++ weakPairingSetupDependencySteps ++
    [.supplyWeakCalculation, .retainWeakFormula]

def josephsonSetupDependencySteps : List StepId :=
  [.stateJosephsonSetup] ++ phaseCycleParityDependencySteps

def conditionalJosephsonDependencySteps : List StepId :=
  [.deriveJosephsonResult] ++ josephsonSetupDependencySteps ++
    [.supplyJosephsonCalculation, .retainRealizationOpen,
      .retainFaultToleranceOpen]

def completeScopedPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveSpecialResult, .stateSpecialSetup,
    .supplySpecialCalculation, .deriveBoundaryResult,
    .stateBoundarySetup, .supplyBoundaryCalculation,
    .retainBoundaryFormula, .deriveFiniteResult, .stateFiniteSetup,
    .supplyFiniteCalculation, .retainFiniteFormula,
    .deriveCycleResult, .stateCycleSetup, .supplyCycleCalculation,
    .retainCycleFormula, .deriveNumberResult, .stateNumberSetup,
    .supplyNumberCalculation, .retainLoopFormula,
    .derivePfaffianResult, .statePfaffianSetup,
    .supplyPfaffianCalculation, .retainPfaffianFormula,
    .deriveWeakResult, .stateWeakSetup, .supplyWeakCalculation,
    .retainWeakFormula, .deriveJosephsonResult, .stateJosephsonSetup,
    .supplyJosephsonCalculation, .retainRealizationOpen,
    .retainFaultToleranceOpen]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .specialSetup, expectedSteps := [.stateSpecialSetup] },
   { claim := .specialCalculation,
     expectedSteps := [.supplySpecialCalculation] },
   { claim := .specialResult,
     expectedSteps := exactSpecialPointDependencySteps },
   { claim := .boundarySetup, expectedSteps := [.stateBoundarySetup] },
   { claim := .boundaryCalculation,
     expectedSteps := [.supplyBoundaryCalculation] },
   { claim := .boundaryFormula,
     expectedSteps := boundaryFormulaDependencySteps },
   { claim := .boundaryResult,
     expectedSteps := boundaryPhaseDependencySteps },
   { claim := .finiteSetup,
     expectedSteps := finiteChainSetupDependencySteps },
   { claim := .finiteCalculation,
     expectedSteps := [.supplyFiniteCalculation] },
   { claim := .finiteFormula,
     expectedSteps := finiteChainFormulaDependencySteps },
   { claim := .finiteResult,
     expectedSteps := finiteChainSplittingDependencySteps },
   { claim := .cycleSetup,
     expectedSteps := phaseCycleSetupDependencySteps },
   { claim := .cycleCalculation,
     expectedSteps := [.supplyCycleCalculation] },
   { claim := .cycleFormula,
     expectedSteps := phaseCycleFormulaDependencySteps },
   { claim := .cycleResult,
     expectedSteps := phaseCycleParityDependencySteps },
   { claim := .numberSetup, expectedSteps := [.stateNumberSetup] },
   { claim := .numberCalculation,
     expectedSteps := [.supplyNumberCalculation] },
   { claim := .loopFormula,
     expectedSteps := majoranaLoopFormulaDependencySteps },
   { claim := .numberResult,
     expectedSteps := majoranaNumberDependencySteps },
   { claim := .pfaffianSetup,
     expectedSteps := pfaffianSetupDependencySteps },
   { claim := .pfaffianCalculation,
     expectedSteps := [.supplyPfaffianCalculation] },
   { claim := .pfaffianFormula,
     expectedSteps := pfaffianFormulaDependencySteps },
   { claim := .pfaffianResult,
     expectedSteps := pfaffianInvariantDependencySteps },
   { claim := .weakSetup,
     expectedSteps := weakPairingSetupDependencySteps },
   { claim := .weakCalculation,
     expectedSteps := [.supplyWeakCalculation] },
   { claim := .weakFormula,
     expectedSteps := weakPairingFormulaDependencySteps },
   { claim := .weakResult,
     expectedSteps := weakPairingCriterionDependencySteps },
   { claim := .josephsonSetup,
     expectedSteps := josephsonSetupDependencySteps },
   { claim := .josephsonCalculation,
     expectedSteps := [.supplyJosephsonCalculation] },
   { claim := .realizationOpen,
     expectedSteps := [.retainRealizationOpen] },
   { claim := .faultToleranceOpen,
     expectedSteps := [.retainFaultToleranceOpen] },
   { claim := .josephsonResult,
     expectedSteps := conditionalJosephsonDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .specialSetup, expectedStatuses := [.paperDerivation] },
   { claim := .specialCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .specialResult, expectedStatuses := [.paperDerivation] },
   { claim := .boundarySetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .boundaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .boundaryFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .boundaryResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .finiteSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .finiteCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .finiteFormula,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .finiteResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .cycleSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .cycleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .cycleFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .cycleResult,
     expectedStatuses := [.interpretiveInference,
       .controlledApproximation, .paperDerivation] },
   { claim := .numberSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .numberCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .loopFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .numberResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .pfaffianSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple] },
   { claim := .pfaffianCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .pfaffianFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .pfaffianResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .weakSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .weakCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .weakFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .weakResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
       .physicalPrinciple, .deferredCalculation] },
   { claim := .josephsonSetup,
     expectedStatuses := [.authorExpectation, .interpretiveInference,
       .controlledApproximation, .paperDerivation] },
   { claim := .josephsonCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .realizationOpen,
     expectedStatuses := [.openObligation] },
   { claim := .faultToleranceOpen,
     expectedStatuses := [.openObligation] },
   { claim := .josephsonResult,
     expectedStatuses := [.openObligation, .authorExpectation,
       .interpretiveInference, .controlledApproximation,
       .paperDerivation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .interpretiveInference, .physicalPrinciple,
       .deferredCalculation, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .exactSpecialPoint, expectedRoutes := [] },
   { route := .boundaryPhase, expectedRoutes := [] },
   { route := .finiteChain, expectedRoutes := [.boundaryPhase] },
   { route := .phaseCycle, expectedRoutes := [.finiteChain] },
   { route := .majoranaNumber, expectedRoutes := [] },
   { route := .pfaffianInvariant,
     expectedRoutes := [.majoranaNumber] },
   { route := .weakPairingCriterion,
     expectedRoutes := [.pfaffianInvariant] },
   { route := .josephsonTest, expectedRoutes := [.phaseCycle] },
   { route := .completeScopedResult,
     expectedRoutes := [.exactSpecialPoint, .boundaryPhase,
       .finiteChain, .phaseCycle, .majoranaNumber,
       .pfaffianInvariant, .weakPairingCriterion, .josephsonTest] }]

open MajoranaWireScalarFormulaReadout
open MajoranaWireScalarFormulaReadout.Countermodels
open MajoranaWireFramework.Countermodels

open PhysicsLogic.Framework
open FermionicModeAlgebra

inductive BoundaryId where
  | canonicalMajoranaNotZeroEnergy
  | parityPreservingCouplingNotExactZeroMode
  | namedMajoranaOutputNotCompletePrintedScalarFormulas
  | namedMajoranaOutputNotPrintedBulkSpectrum
  | namedMajoranaOutputNotPrintedBoundaryPhaseDomains
  | namedMajoranaOutputNotPrintedFiniteTunnelingFormula
  | gappedFiniteChainNotExactGroundStateDegeneracy
  | gappedFiniteChainNotZeroEndModeTunneling
  | algebraShiftNotPhysicalBoundaryEquivalence
  | oddNormalFermiParityNotBoundaryMajoranas
  | oddNormalFermiParityNotNonzeroPairing
  | oddNormalFermiParityNotOpenedBulkGap
  | proposedJosephsonSignatureNotEstablishedMaterialRealization
deriving DecidableEq, Repr

noncomputable def countermodelMatrix :
    PaperFidelity.CountermodelMatrix BoundaryId
  | .canonicalMajoranaNotZeroEnergy =>
      PaperFidelity.Separates
        FermionicModeAlgebra.Countermodels.canonicalPair.NonvacuousCanonicalMajoranaPairAt
        (EigenoperatorAt
          (FermionicModeAlgebra.Countermodels.canonicalPair.effectiveHamiltonian 1)
          FermionicModeAlgebra.Countermodels.canonicalPair.first 0)
  | .parityPreservingCouplingNotExactZeroMode =>
      PaperFidelity.Separates
        (FermionicModeAlgebra.Countermodels.canonicalPair.NonvacuousCanonicalMajoranaPairAt ∧
          FermionicModeAlgebra.commutator
            (FermionicModeAlgebra.Countermodels.canonicalPair.effectiveHamiltonian 1)
            FermionicModeAlgebra.Countermodels.canonicalPair.parity = 0)
        (FermionicModeAlgebra.commutator
          (FermionicModeAlgebra.Countermodels.canonicalPair.effectiveHamiltonian 1)
          FermionicModeAlgebra.Countermodels.canonicalPair.first = 0)
  | .namedMajoranaOutputNotCompletePrintedScalarFormulas =>
      PaperFidelity.Separates
        (NamedMajoranaWireScalarOutputAt wrongNamedScalarFormulaReadout)
        wrongNamedScalarFormulaReadout.SourceFormulaAt
  | .namedMajoranaOutputNotPrintedBulkSpectrum =>
      PaperFidelity.Separates
        (NamedMajoranaWireScalarOutputAt wrongNamedScalarFormulaReadout)
        wrongNamedScalarFormulaReadout.EquationNineBulkSpectrumAt
  | .namedMajoranaOutputNotPrintedBoundaryPhaseDomains =>
      PaperFidelity.Separates
        (NamedMajoranaWireScalarOutputAt wrongNamedScalarFormulaReadout)
        wrongNamedScalarFormulaReadout.BoundaryRootPhaseDomainsAt
  | .namedMajoranaOutputNotPrintedFiniteTunnelingFormula =>
      PaperFidelity.Separates
        (NamedMajoranaWireScalarOutputAt wrongNamedScalarFormulaReadout)
        wrongNamedScalarFormulaReadout.EquationElevenFiniteTunnelingAt
  | .gappedFiniteChainNotExactGroundStateDegeneracy =>
      PaperFidelity.Separates
        (gappedFiniteChainWithTunneling gappedChainWithFiniteSplitting)
        (exactFiniteDegeneracy gappedChainWithFiniteSplitting)
  | .gappedFiniteChainNotZeroEndModeTunneling =>
      PaperFidelity.Separates
        (gappedFiniteChainWithTunneling gappedChainWithFiniteSplitting)
        (gappedChainWithFiniteSplitting.tunnelingAmplitude = 0)
  | .algebraShiftNotPhysicalBoundaryEquivalence =>
      PaperFidelity.Separates
        (algebraShiftAvailable algebraShiftWithDifferentBoundaries)
        (physicalBoundaryEquivalence algebraShiftWithDifferentBoundaries)
  | .oddNormalFermiParityNotBoundaryMajoranas =>
      PaperFidelity.Separates
        (oddNormalFermiPointParity oddNormalMetalWithoutGapOpening)
        (boundaryMajoranasFromNormalMetal oddNormalMetalWithoutGapOpening)
  | .oddNormalFermiParityNotNonzeroPairing =>
      PaperFidelity.Separates
        (oddNormalFermiPointParity oddNormalMetalWithoutGapOpening)
        (0 < oddNormalMetalWithoutGapOpening.pairingMagnitude)
  | .oddNormalFermiParityNotOpenedBulkGap =>
      PaperFidelity.Separates
        (oddNormalFermiPointParity oddNormalMetalWithoutGapOpening)
        (0 < oddNormalMetalWithoutGapOpening.bulkGap)
  | .proposedJosephsonSignatureNotEstablishedMaterialRealization =>
      PaperFidelity.Separates
        (conditionalJosephsonSignature conditionalSignatureWithoutMaterial)
        (establishedMaterialRealization conditionalSignatureWithoutMaterial)

set_option maxRecDepth 375000 in
set_option maxHeartbeats 210000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | canonicalMajoranaNotZeroEnergy =>
      refine ⟨FermionicModeAlgebra.Countermodels.actual_pair_is_nonvacuous, ?_⟩
      intro zero
      exact FermionicModeAlgebra.Countermodels.a_canonical_majorana_pair_need_not_be_at_zero_energy.2.1
        (by simpa using zero.2)
  | parityPreservingCouplingNotExactZeroMode =>
      exact ⟨⟨FermionicModeAlgebra.Countermodels.actual_pair_is_nonvacuous,
        MajoranaPair.effective_pair_coupling_preserves_parity _ 1⟩,
        FermionicModeAlgebra.Countermodels.a_canonical_majorana_pair_need_not_be_at_zero_energy.2.1⟩
  | namedMajoranaOutputNotCompletePrintedScalarFormulas =>
      exact named_majorana_wire_output_does_not_supply_printed_scalar_formulas
  | namedMajoranaOutputNotPrintedBulkSpectrum =>
      refine
        ⟨named_majorana_wire_output_does_not_supply_printed_scalar_formulas.1,
          ?_⟩
      intro formula
      have lower : -Real.pi ≤ (0 : Real) := by
        linarith [Real.pi_pos]
      have upper : (0 : Real) ≤ Real.pi := by
        linarith [Real.pi_pos]
      have selected := formula.2 0 lower upper
      have spectrum := selected.2.1
      norm_num [BulkSpectrumRadicandValueAt,
        wrongNamedScalarFormulaReadout] at spectrum
  | namedMajoranaOutputNotPrintedBoundaryPhaseDomains =>
      refine
        ⟨named_majorana_wire_output_does_not_supply_printed_scalar_formulas.1,
          ?_⟩
      norm_num [BoundaryRootPhaseDomainsAt, wrongNamedScalarFormulaReadout]
  | namedMajoranaOutputNotPrintedFiniteTunnelingFormula =>
      refine
        ⟨named_majorana_wire_output_does_not_supply_printed_scalar_formulas.1,
          ?_⟩
      rintro ⟨prefactor, nonzero, tunneling, _splitting⟩
      have vanishes : prefactor = 0 := by
        have product : prefactor * Real.exp (-1) = 0 := by
          simpa [wrongNamedScalarFormulaReadout] using tunneling.symm
        exact (mul_eq_zero.mp product).resolve_right (Real.exp_ne_zero _)
      subst prefactor
      norm_num at nonzero
  | gappedFiniteChainNotExactGroundStateDegeneracy =>
      exact a_bulk_gap_does_not_force_exact_finite_chain_degeneracy
  | gappedFiniteChainNotZeroEndModeTunneling =>
      refine
        ⟨a_bulk_gap_does_not_force_exact_finite_chain_degeneracy.1, ?_⟩
      norm_num [gappedChainWithFiniteSplitting]
  | algebraShiftNotPhysicalBoundaryEquivalence =>
      exact an_algebra_shift_does_not_establish_physical_boundary_equivalence
  | oddNormalFermiParityNotBoundaryMajoranas =>
      exact
        odd_normal_fermi_point_parity_without_gap_opening_does_not_supply_boundary_modes
  | oddNormalFermiParityNotNonzeroPairing =>
      refine
        ⟨odd_normal_fermi_point_parity_without_gap_opening_does_not_supply_boundary_modes.1,
          ?_⟩
      norm_num [oddNormalMetalWithoutGapOpening]
  | oddNormalFermiParityNotOpenedBulkGap =>
      refine
        ⟨odd_normal_fermi_point_parity_without_gap_opening_does_not_supply_boundary_modes.1,
          ?_⟩
      norm_num [oddNormalMetalWithoutGapOpening]
  | proposedJosephsonSignatureNotEstablishedMaterialRealization =>
      exact
        a_conditional_josephson_signature_does_not_establish_a_material_realization

theorem fidelity_certificate
    {T : KitaevTypes}
    (context : SemanticContext T)
    (special : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSpecialPoint)
    (boundary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryPhase)
    (finite : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteChain)
    (cycle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseCycle)
    (number : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .majoranaNumber)
    (pfaffian : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pfaffianInvariant)
    (weakPairing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakPairingCriterion)
    (josephson : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .josephsonTest)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | exactSpecialPoint => exact special
  | boundaryPhase => exact boundary
  | finiteChain => exact finite
  | phaseCycle => exact cycle
  | majoranaNumber => exact number
  | pfaffianInvariant => exact pfaffian
  | weakPairingCriterion => exact weakPairing
  | josephsonTest => exact josephson
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Kitaev2001
