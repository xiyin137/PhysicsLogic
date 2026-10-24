import PhysicsLogic.Papers.AndersonLocalization1958.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Anderson's 1958 Localization Argument

The independently reviewed ledgers retain the initial amplitude equation,
printed first-order locator formulas and heavy-tail law, distinct typical and
averaged behavior, the separately controlled high-order path argument,
probability-qualified localization, isolated no-diffusion interpretation,
inverse-cube boundary transport, and the restricted overall scope.

Section V's pole weights are distinguished from instantaneous coherent
return and from an infinite-volume limit. Constructed controls check actual
Schrodinger evolution, normalization, spectral extraction, and time averaging;
they do not assert a realization of Anderson's full random lattice.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonLocalization1958

open PhysicsLogic.Logic
open scoped BigOperators

namespace Fidelity

open MarkoffHoltsmarkFormulaReadout.Countermodels
open PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels

def amplitudeEvolutionEquationDependencySteps : List StepId :=
  [.stateEquationOneAmplitudeEvolution]

def singleSiteInitialAmplitudeDependencySteps : List StepId :=
  [.stateSingleSiteInitialAmplitude]

def printedFirstOrderLocatorFormulaDependencySteps : List StepId :=
  [.retainFirstOrderLocatorSourceFormula,
    .calculateFirstOrderLocatorDistribution]

def printedFirstOrderProbabilityFormulaDependencySteps : List StepId :=
  [.retainFirstOrderProbabilitySourceFormula,
    .calculateFirstOrderLocatorDistribution]

def typicalFirstOrderNontransportDependencySteps : List StepId :=
  [.deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup, .assembleRandomLatticeSetup,
    .selectRandomLatticeLocalSetup, .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution]

def shortRangeInteractionBoundaryDependencySteps : List StepId :=
  [.deriveShortRangeBoundary, .assembleInteractionRangeSetup,
    .assembleRandomLatticeSetup, .selectRandomLatticeLocalSetup,
    .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary]

def highOrderPathConvergenceDependencySteps : List StepId :=
  [.deriveHighOrderConvergence, .assembleHighOrderPathSetup,
    .deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup, .assembleRandomLatticeSetup,
    .selectRandomLatticeLocalSetup, .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution, .deriveShortRangeBoundary,
    .assembleInteractionRangeSetup, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary, .selectHighOrderPathLocalSetup,
    .separateCoherentReturnsFromRealTransitions,
    .calculateMultipleScatteringPaths]

def probabilityQualifiedLocalizationDependencySteps : List StepId :=
  [.deriveProbabilisticLocalization,
    .assembleLocalizationInterpretationSetup, .deriveHighOrderConvergence,
    .assembleHighOrderPathSetup, .deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup, .assembleRandomLatticeSetup,
    .selectRandomLatticeLocalSetup, .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution, .deriveShortRangeBoundary,
    .assembleInteractionRangeSetup, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary, .selectHighOrderPathLocalSetup,
    .separateCoherentReturnsFromRealTransitions,
    .calculateMultipleScatteringPaths,
    .selectLocalizationInterpretationLocalSetup,
    .interpretGreenFunctionConvergence]

def isolatedShortRangeNoDiffusionDependencySteps : List StepId :=
  [.deriveShortRangeNoDiffusion, .assembleRandomLatticeSetup,
    .selectRandomLatticeLocalSetup, .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup, .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution, .deriveHighOrderConvergence,
    .assembleHighOrderPathSetup, .deriveShortRangeBoundary,
    .assembleInteractionRangeSetup, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary, .selectHighOrderPathLocalSetup,
    .separateCoherentReturnsFromRealTransitions,
    .calculateMultipleScatteringPaths, .deriveProbabilisticLocalization,
    .assembleLocalizationInterpretationSetup,
    .selectLocalizationInterpretationLocalSetup,
    .interpretGreenFunctionConvergence,
    .interpretLocalizationAsNoDiffusion]

def inverseCubeQualifiedTransportDependencySteps : List StepId :=
  [.deriveInverseCubeTransport, .assembleInverseCubeBoundarySetup,
    .assembleRandomLatticeSetup, .selectRandomLatticeLocalSetup,
    .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectInverseCubeBoundaryLocalSetup,
    .calculateInverseCubeBoundary]

def qualifiedLocalizationScopeDependencySteps : List StepId :=
  [.deriveQualifiedScope, .deriveShortRangeNoDiffusion,
    .assembleRandomLatticeSetup, .selectRandomLatticeLocalSetup,
    .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup,
    .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution, .deriveHighOrderConvergence,
    .assembleHighOrderPathSetup, .deriveShortRangeBoundary,
    .assembleInteractionRangeSetup, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary, .selectHighOrderPathLocalSetup,
    .separateCoherentReturnsFromRealTransitions,
    .calculateMultipleScatteringPaths, .deriveProbabilisticLocalization,
    .assembleLocalizationInterpretationSetup,
    .selectLocalizationInterpretationLocalSetup,
    .interpretGreenFunctionConvergence,
    .interpretLocalizationAsNoDiffusion, .deriveInverseCubeTransport,
    .assembleInverseCubeBoundarySetup,
    .selectInverseCubeBoundaryLocalSetup, .calculateInverseCubeBoundary,
    .assessBathDensityAndCriterionScope]

def completeQualifiedLocalizationDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveTypicalFirstOrderNontransport,
    .assembleShortRangeFirstOrderSetup, .assembleRandomLatticeSetup,
    .selectRandomLatticeLocalSetup, .stateEquationOneAmplitudeEvolution,
    .stateSingleSiteInitialAmplitude, .selectShortRangeFirstOrderLocalSetup,
    .calculateFirstOrderLocatorDistribution, .deriveShortRangeBoundary,
    .assembleInteractionRangeSetup, .selectInteractionRangeLocalSetup,
    .calculateInteractionRangeBoundary, .deriveHighOrderConvergence,
    .assembleHighOrderPathSetup, .selectHighOrderPathLocalSetup,
    .separateCoherentReturnsFromRealTransitions,
    .calculateMultipleScatteringPaths, .deriveProbabilisticLocalization,
    .assembleLocalizationInterpretationSetup,
    .selectLocalizationInterpretationLocalSetup,
    .interpretGreenFunctionConvergence, .deriveShortRangeNoDiffusion,
    .interpretLocalizationAsNoDiffusion, .deriveInverseCubeTransport,
    .assembleInverseCubeBoundarySetup,
    .selectInverseCubeBoundaryLocalSetup, .calculateInverseCubeBoundary,
    .deriveQualifiedScope, .assessBathDensityAndCriterionScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .equationOne,
     expectedSteps := amplitudeEvolutionEquationDependencySteps },
   { claim := .singleSiteInitialAmplitude,
     expectedSteps := singleSiteInitialAmplitudeDependencySteps },
   { claim := .firstOrderLocatorSourceFormula,
     expectedSteps := printedFirstOrderLocatorFormulaDependencySteps },
   { claim := .firstOrderProbabilitySourceFormula,
     expectedSteps := printedFirstOrderProbabilityFormulaDependencySteps },
   { claim := .firstOrderResult,
     expectedSteps := typicalFirstOrderNontransportDependencySteps },
   { claim := .rangeBoundary,
     expectedSteps := shortRangeInteractionBoundaryDependencySteps },
   { claim := .highOrderResult,
     expectedSteps := highOrderPathConvergenceDependencySteps },
   { claim := .localizationResult,
     expectedSteps := probabilityQualifiedLocalizationDependencySteps },
   { claim := .noDiffusionResult,
     expectedSteps := isolatedShortRangeNoDiffusionDependencySteps },
   { claim := .inverseCubeResult,
     expectedSteps := inverseCubeQualifiedTransportDependencySteps },
   { claim := .scopeResult,
     expectedSteps := qualifiedLocalizationScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedLocalizationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .equationOne, expectedStatuses := [.definition] },
   { claim := .singleSiteInitialAmplitude,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .firstOrderLocatorSourceFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .firstOrderProbabilitySourceFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .firstOrderResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition] },
   { claim := .rangeBoundary,
     expectedStatuses :=
       [.controlledApproximation, .physicalPrinciple, .definition] },
   { claim := .highOrderResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .controlledApproximation] },
   { claim := .localizationResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .definition, .controlledApproximation] },
   { claim := .noDiffusionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .controlledApproximation, .interpretiveInference] },
   { claim := .inverseCubeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .definition,
         .controlledApproximation] },
   { claim := .scopeResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .definition, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .definition, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .randomLatticeSetup, expectedRoutes := [] },
   { route := .shortRangeRegimeSetup,
     expectedRoutes := [.randomLatticeSetup] },
   { route := .typicalFirstOrderNontransport,
     expectedRoutes := [.shortRangeRegimeSetup] },
   { route := .interactionRangeBoundary,
     expectedRoutes := [.randomLatticeSetup] },
   { route := .highOrderPathConvergence,
     expectedRoutes :=
       [.typicalFirstOrderNontransport, .interactionRangeBoundary] },
   { route := .probabilisticLocalization,
     expectedRoutes := [.highOrderPathConvergence] },
   { route := .shortRangeNoDiffusion,
     expectedRoutes :=
       [.randomLatticeSetup, .typicalFirstOrderNontransport,
         .highOrderPathConvergence, .probabilisticLocalization] },
   { route := .inverseCubeQualifiedTransport,
     expectedRoutes := [.randomLatticeSetup] },
   { route := .qualifiedScope,
     expectedRoutes := [.shortRangeNoDiffusion,
       .inverseCubeQualifiedTransport] },
   { route := .completeScopedResult,
     expectedRoutes :=
       [.typicalFirstOrderNontransport, .interactionRangeBoundary,
         .highOrderPathConvergence, .probabilisticLocalization,
         .shortRangeNoDiffusion, .inverseCubeQualifiedTransport,
         .qualifiedScope] }]

inductive BoundaryId where
  | namedLocatorDistributionNotPrintedFormulaPackage
  | namedHeavyTailNotPrintedProbabilityDensity
  | positiveGammaParameterNotSourceGammaHalf
  | positiveDisorderWidthNotNormalizedBoxHeight
  | centralDensityNotFiniteDisorderSupport
  | positiveDisorderWidthNotNonzeroEnergyDensity
  | normalizedDisorderBoxNotGammaHalfCoefficient
  | gammaHalfCoefficientNotNormalizedDisorderBox
  | sharedPositiveGammaNotExactHeavyTailCoefficient
  | sharedExactGammaNotCorrectHeavyTailSuppression
  | sharedPositiveDisorderWidthNotBoxHeight
  | sharedCentralBoxDensityNotFiniteSupport
  | localizedAmplitudeAndRetainedOriginNotZeroTransportRate
  | positivePoleAndMeanNotPersistentInstantaneousReturn
  | positiveFinitePolesNotPositiveInfiniteLimit
  | degenerateModeSquaresNotGroupedEnergyReturn
  | printedLaplaceSignNotPositiveResolventEnergy
  | fabricatedDerivativeNotActualEvolution
  | actualEvolutionNotHermitianProbabilityConservation
  | offDiagonalDynamicsNotFullHoppingSum
  | selectedDisorderedSetupNotKernelDecayCalculation
  | calculatedKernelDecayNotLocalizationInterpretation
  | selectedLocalizationNotUnqualifiedAllStates
  | completedLocalizationNotTheoryWorldGrounding
  | theoryWorldGroundingNotKernelDecayRoute
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedLocatorDistributionNotPrintedFormulaPackage =>
      PaperFidelity.Separates
        (FirstOrderLocatorFormulaReadout.Countermodels.NamedFirstOrderLocatorDistributionAt
          FirstOrderLocatorFormulaReadout.Countermodels.wrongNamedLocatorDistribution)
        (FirstOrderLocatorFormulaReadout.Countermodels.wrongNamedLocatorDistribution.SourceFormulaAt)
  | .namedHeavyTailNotPrintedProbabilityDensity =>
      PaperFidelity.Separates
        (MarkoffHoltsmarkFormulaReadout.Countermodels.NamedHeavyTailOutputAt
          MarkoffHoltsmarkFormulaReadout.Countermodels.wrongNamedHeavyTailOutput)
        (MarkoffHoltsmarkFormulaReadout.Countermodels.wrongNamedHeavyTailOutput.EquationThirtyThreeLargeXDensityAt)
  | .positiveGammaParameterNotSourceGammaHalf =>
      PaperFidelity.Separates
        incorrectGammaHalfReadout.FormulaDomainAt
        incorrectGammaHalfReadout.GammaHalfSourceValueAt
  | .positiveDisorderWidthNotNormalizedBoxHeight =>
      PaperFidelity.Separates
        (0 < incorrectBoxHeightReadout.disorderWidthValue)
        incorrectBoxHeightReadout.EquationNineteenFlatEnergyDensityAt
  | .centralDensityNotFiniteDisorderSupport =>
      PaperFidelity.Separates
        (incorrectBoxSupportReadout.energyDensityValueAt 0 =
          incorrectBoxSupportReadout.disorderWidthValue⁻¹)
        incorrectBoxSupportReadout.EquationNineteenFlatEnergyDensityAt
  | .positiveDisorderWidthNotNonzeroEnergyDensity =>
      PaperFidelity.Separates
        (0 < erasedDisorderDensityReadout.disorderWidthValue)
        erasedDisorderDensityReadout.EquationNineteenFlatEnergyDensityAt
  | .normalizedDisorderBoxNotGammaHalfCoefficient =>
      PaperFidelity.Separates
        incorrectGammaHalfReadout.EquationNineteenFlatEnergyDensityAt
        incorrectGammaHalfReadout.GammaHalfSourceValueAt
  | .gammaHalfCoefficientNotNormalizedDisorderBox =>
      PaperFidelity.Separates
        incorrectBoxHeightReadout.GammaHalfSourceValueAt
        incorrectBoxHeightReadout.EquationNineteenFlatEnergyDensityAt
  | .sharedPositiveGammaNotExactHeavyTailCoefficient =>
      PaperFidelity.Separates
        (0 < physicalAndersonGammaHalfErasedControl.gammaHalfValue)
        (PhysicalAndersonRareResonanceHeavyTailAt
          physicalAndersonGammaHalfErasedControl)
  | .sharedExactGammaNotCorrectHeavyTailSuppression =>
      PaperFidelity.Separates
        (physicalAndersonHeavyTailSuppressionErasedControl.gammaHalfValue =
          Real.sqrt Real.pi)
        (PhysicalAndersonRareResonanceHeavyTailAt
          physicalAndersonHeavyTailSuppressionErasedControl)
  | .sharedPositiveDisorderWidthNotBoxHeight =>
      PaperFidelity.Separates
        (0 < physicalAndersonDisorderBoxHeightErasedControl.disorderWidthValue)
        (PhysicalAndersonHighOrderPathConvergenceAt
          physicalAndersonDisorderBoxHeightErasedControl)
  | .sharedCentralBoxDensityNotFiniteSupport =>
      PaperFidelity.Separates
        (physicalAndersonDisorderBoxSupportErasedControl.centralDisorderEnergyDensityValue =
          physicalAndersonDisorderBoxSupportErasedControl.disorderWidthValue⁻¹)
        (PhysicalAndersonHighOrderPathConvergenceAt
          physicalAndersonDisorderBoxSupportErasedControl)
  | .localizedAmplitudeAndRetainedOriginNotZeroTransportRate =>
      PaperFidelity.Separates
        (Framework.Countermodels.ReducedLocalizedTransportReadout.HasUnboundedSpatialDecayAt
              Framework.Countermodels.localizedAmplitudeWithoutZeroTransportBridge ∧
          Framework.Countermodels.ReducedLocalizedTransportReadout.HasRetainedInitialAmplitudeAt
            Framework.Countermodels.localizedAmplitudeWithoutZeroTransportBridge)
        (Framework.Countermodels.ReducedLocalizedTransportReadout.HasZeroTransportRateAt
          Framework.Countermodels.localizedAmplitudeWithoutZeroTransportBridge)
  | .positivePoleAndMeanNotPersistentInstantaneousReturn =>
      PaperFidelity.Separates
        ((CoherentReturn.pole 1).SourceCalculationAt ∧
          (∀ time, (∑' site, Complex.normSq (CoherentReturn.latticeAmplitude 1 site time)) = 1) ∧
          (∀ site time, 2 ≤ site -> CoherentReturn.latticeAmplitude 1 site time = 0) ∧
          Filter.Tendsto (CoherentReturn.meanReturnProbability 1) Filter.atTop (nhds (1 / 2 : Real)))
        (∃ threshold lower : Real, 0 < lower ∧
          ∀ time, threshold ≤ time -> lower ≤ ‖CoherentReturn.initialSiteAmplitude 1 time‖)
  | .positiveFinitePolesNotPositiveInfiniteLimit =>
      PaperFidelity.Separates
        (∀ cutoff, (CoherentReturn.spreadingSpectrum cutoff).NormalizedAt ∧
          0 < (CoherentReturn.spreadingSpectrum cutoff).poleWeight 0)
        (∃ weight : Real, 0 < weight ∧
          Filter.Tendsto (fun cutoff => (CoherentReturn.spreadingSpectrum cutoff).poleWeight 0)
            Filter.atTop (nhds weight))
  | .degenerateModeSquaresNotGroupedEnergyReturn =>
      PaperFidelity.Separates
        ((CoherentReturn.spectrum 0).NormalizedAt ∧
          (CoherentReturn.spectrum 0).poleWeight 0 = 1)
        (CoherentReturn.meanReturnProbability 0 1 =
          (CoherentReturn.spectrum 0).weight 0 ^ 2 + (CoherentReturn.spectrum 0).weight 1 ^ 2)
  | .printedLaplaceSignNotPositiveResolventEnergy =>
      PaperFidelity.Separates
        (Complex.I * CoherentReturn.retardedLaplaceParameter 1 2 = Complex.I * (1 : Complex) + 2)
        (Complex.I * CoherentReturn.printedLaplaceParameter 1 2 = Complex.I * (1 : Complex) + 2)
  | .fabricatedDerivativeNotActualEvolution =>
      PaperFidelity.Separates
        ((∀ site time, Complex.I * SiteEvolutionControls.fabricatedDerivative site time =
          SiteEvolutionControls.frozen.hamiltonianAction site time) ∧
          SiteEvolutionControls.frozen.InitialSingleSiteAt ∧
          SiteEvolutionControls.frozen.HermitianHoppingAt ∧
          ∀ time, SiteEvolutionControls.frozen.totalProbability time = 1)
        SiteEvolutionControls.frozen.EquationOneOnFutureAt
  | .actualEvolutionNotHermitianProbabilityConservation =>
      PaperFidelity.Separates
        (SiteEvolutionControls.oneWay.EquationOneOnFutureAt ∧
          SiteEvolutionControls.oneWay.InitialSingleSiteAt)
        (∀ time : Real, 0 ≤ time -> SiteEvolutionControls.oneWay.totalProbability time = 1)
  | .offDiagonalDynamicsNotFullHoppingSum =>
      PaperFidelity.Separates
        (SiteEvolutionControls.diagonalOnly.EquationOneOnFutureAt ∧
          SiteEvolutionControls.diagonalOnly.InitialSingleSiteAt ∧
          SiteEvolutionControls.diagonalOnly.HermitianHoppingAt)
        ((∑ other : Unit, SiteEvolutionControls.diagonalOnly.hopping () other *
          SiteEvolutionControls.diagonalOnly.amplitude other 1) =
            SiteEvolutionControls.diagonalOnly.hoppingAction () 1)
  | .selectedDisorderedSetupNotKernelDecayCalculation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.setupOnlyContext.SelectedDisorderedPropagationSetupAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.setupOnlyModel)
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.setupOnlyContext.LocalizationDescriptorCalculationAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.setupOnlyModel)
  | .calculatedKernelDecayNotLocalizationInterpretation =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.decayWithoutLocalizationContext.KernelDecayResultAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.decayWithoutLocalizationModel)
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.decayWithoutLocalizationContext.LocalizationInterpretationAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.decayWithoutLocalizationModel)
  | .selectedLocalizationNotUnqualifiedAllStates =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedContext.EstablishedResolventDecayLocalizationAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedModel)
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedModel.unqualifiedAllStateLocalizationEstablishedAt
          () ())
  | .completedLocalizationNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedContext.EstablishedResolventDecayLocalizationAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedModel)
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedContext.TheoryModelGroundingAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.rejectingInterpretation
            () ()
              PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completedModel)
  | .theoryWorldGroundingNotKernelDecayRoute =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.allClaimsDeclaredTrue
            () ()
              PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.groundingWithoutRouteModel)
        (PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.groundingWithoutRouteContext.KernelDecayResultAt
          PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.groundingWithoutRouteModel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 50000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedLocatorDistributionNotPrintedFormulaPackage =>
      exact
        FirstOrderLocatorFormulaReadout.Countermodels.named_first_order_locator_distribution_does_not_supply_equations_nine_and_eleven
  | namedHeavyTailNotPrintedProbabilityDensity =>
      exact
        MarkoffHoltsmarkFormulaReadout.Countermodels.named_heavy_tail_output_does_not_supply_equation_thirty_three
  | positiveGammaParameterNotSourceGammaHalf =>
      exact positive_gamma_parameter_does_not_determine_source_gamma_half
  | positiveDisorderWidthNotNormalizedBoxHeight =>
      exact positive_disorder_width_does_not_fix_box_height
  | centralDensityNotFiniteDisorderSupport =>
      exact correct_central_density_does_not_fix_finite_box_support
  | positiveDisorderWidthNotNonzeroEnergyDensity =>
      exact positive_disorder_width_does_not_supply_nonzero_energy_density
  | normalizedDisorderBoxNotGammaHalfCoefficient =>
      exact normalized_box_distribution_does_not_fix_gamma_half_coefficient
  | gammaHalfCoefficientNotNormalizedDisorderBox =>
      exact exact_gamma_half_coefficient_does_not_fix_flat_box_distribution
  | sharedPositiveGammaNotExactHeavyTailCoefficient =>
      refine ⟨?_, anderson_gamma_half_and_heavy_tail_suppression_are_independent.2.1⟩
      norm_num [physicalAndersonGammaHalfErasedControl,
        physicalAndersonHeavyTailReadout, physicalAndersonRandomLocatorReadout]
  | sharedExactGammaNotCorrectHeavyTailSuppression =>
      exact
        ⟨rfl, anderson_gamma_half_and_heavy_tail_suppression_are_independent.2.2⟩
  | sharedPositiveDisorderWidthNotBoxHeight =>
      refine ⟨?_, anderson_disorder_box_height_and_finite_support_are_independent.2.1⟩
      norm_num [physicalAndersonDisorderBoxHeightErasedControl,
        physicalAndersonHighOrderReadout, physicalAndersonRandomLocatorReadout]
  | sharedCentralBoxDensityNotFiniteSupport =>
      refine ⟨?_, anderson_disorder_box_height_and_finite_support_are_independent.2.2⟩
      norm_num [physicalAndersonDisorderBoxSupportErasedControl,
        physicalAndersonHighOrderReadout, physicalAndersonRandomLocatorReadout]
  | localizedAmplitudeAndRetainedOriginNotZeroTransportRate =>
      obtain ⟨decay, retained, notZero⟩ :=
        Framework.Countermodels.localized_amplitude_and_retained_initial_site_do_not_set_transport_rate
      exact ⟨⟨decay, retained⟩, notZero⟩
  | positivePoleAndMeanNotPersistentInstantaneousReturn =>
      refine ⟨⟨CoherentReturn.the_two_site_data_realizes_the_source_pole_calculation 1 (by norm_num),
        CoherentReturn.the_unbounded_lattice_state_has_total_probability_one 1,
        (CoherentReturn.the_actual_lattice_is_unbounded_but_the_wave_is_uniformly_confined 1).2,
        CoherentReturn.the_actual_long_time_mean_is_half 1 (by norm_num)⟩, ?_⟩
      rintro ⟨threshold, lower, positive, bound⟩
      exact CoherentReturn.no_positive_bound_holds_at_all_late_times threshold lower positive bound
  | positiveFinitePolesNotPositiveInfiniteLimit =>
      refine ⟨CoherentReturn.positive_finite_volume_spectral_weights_can_vanish_in_the_limit.1, ?_⟩
      rintro ⟨weight, positive, limit⟩
      have zero : weight = 0 := tendsto_nhds_unique limit
        CoherentReturn.positive_finite_volume_spectral_weights_can_vanish_in_the_limit.2
      linarith
  | degenerateModeSquaresNotGroupedEnergyReturn =>
      have computed := CoherentReturn.coincident_energies_must_be_grouped_before_squaring 1 (by norm_num)
      refine ⟨⟨CoherentReturn.the_initial_spectral_state_is_normalized 0, computed.1⟩, ?_⟩
      rw [computed.2.2, CoherentReturn.each_mode_has_the_computed_half_weight,
        CoherentReturn.each_mode_has_the_computed_half_weight]
      norm_num
  | printedLaplaceSignNotPositiveResolventEnergy =>
      refine ⟨CoherentReturn.the_retarded_parameter_has_the_positive_resolvent_energy 1 2, ?_⟩
      intro equality
      have zero := (CoherentReturn.the_printed_substitution_matches_the_printed_resolvent_energy_only_at_zero 1 2).mp equality
      norm_num at zero
  | fabricatedDerivativeNotActualEvolution =>
      exact ⟨⟨SiteEvolutionControls.a_fabricated_derivative_satisfies_the_numeric_equation,
        SiteEvolutionControls.the_frozen_state_has_the_actual_initial_data_and_hermitian_hopping.1,
        SiteEvolutionControls.the_frozen_state_has_the_actual_initial_data_and_hermitian_hopping.2,
        SiteEvolutionControls.the_frozen_state_has_unit_probability_at_every_time⟩,
        SiteEvolutionControls.the_frozen_state_is_not_an_actual_solution⟩
  | actualEvolutionNotHermitianProbabilityConservation =>
      have control := SiteEvolutionControls.actual_evolution_and_initial_normalization_do_not_supply_closed_probability_conservation
      exact ⟨⟨control.1, control.2.1⟩, control.2.2.2⟩
  | offDiagonalDynamicsNotFullHoppingSum =>
      exact ⟨SiteEvolutionControls.diagonal_only_data_obey_the_actual_offdiagonal_source_equation,
        (SiteEvolutionControls.the_source_hopping_sum_does_not_include_the_diagonal 1).2⟩
  | selectedDisorderedSetupNotKernelDecayCalculation =>
      exact
        PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.selected_setup_does_not_supply_kernel_decay_calculation
  | calculatedKernelDecayNotLocalizationInterpretation =>
      exact
        PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.kernel_decay_does_not_supply_localization_interpretation
  | selectedLocalizationNotUnqualifiedAllStates =>
      exact
        PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.selected_localization_does_not_establish_unqualified_all_state_localization
  | completedLocalizationNotTheoryWorldGrounding =>
      exact
        PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.completed_localization_does_not_supply_theory_model_grounding
  | theoryWorldGroundingNotKernelDecayRoute =>
      exact
        PhysicsLogic.Framework.ResolventDecayLocalizationContext.Countermodels.theory_and_world_claims_do_not_reconstruct_kernel_decay

theorem fidelity_certificate
    {T : AndersonLocalizationTypes}
    (context : SemanticContext T)
    (setup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .randomLatticeSetup)
    (shortRange : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortRangeRegimeSetup)
    (firstOrder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .typicalFirstOrderNontransport)
    (range : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interactionRangeBoundary)
    (highOrder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .highOrderPathConvergence)
    (localization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .probabilisticLocalization)
    (noDiffusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .shortRangeNoDiffusion)
    (inverseCube : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inverseCubeQualifiedTransport)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | randomLatticeSetup => exact setup
  | shortRangeRegimeSetup => exact shortRange
  | typicalFirstOrderNontransport => exact firstOrder
  | interactionRangeBoundary => exact range
  | highOrderPathConvergence => exact highOrder
  | probabilisticLocalization => exact localization
  | shortRangeNoDiffusion => exact noDiffusion
  | inverseCubeQualifiedTransport => exact inverseCube
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.AndersonLocalization1958
