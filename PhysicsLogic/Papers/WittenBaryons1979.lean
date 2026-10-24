import PhysicsLogic.Paradigm.LargeRankLimit
import PhysicsLogic.Framework.PlanarDiagramExpansion
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Witten 1979: Baryons in the 1/N Expansion

This module parses the logical structure of Edward Witten's
`Baryons in the 1/N Expansion`.

Sections II-IV review the established meson and glue-state large-rank
picture.  Sections V-X develop the baryon argument: rank combinatorics,
the heavy-quark Hartree limit, scattering, collective excitations,
exponentially suppressed production channels, the light-quark path-integral
extension, and the final comparison of baryons with solitons or magnetic
monopoles.

The diagram evaluations, variational calculations, stationary-phase
analysis, and dynamical claims are explicit theorem parameters.  The Lean
proofs check only the paper's logical composition.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenBaryons1979

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm

universe u

structure WittenBaryonTypes where
  GaugeTheory : Type u
  Diagram : Type u
  Regime : Type u
  Observable : Type u
  Coupling : Type u
  MesonState : Type u
  GlueState : Type u
  BaryonState : Type u
  QuarkState : Type u
  SpacePoint : Type u
  WaveFunction : Type u
  Hamiltonian : Type u
  Equation : Type u
  Process : Type u
  Amplitude : Type u
  CrossSection : Type u
  AuxiliaryField : Type u
  EffectiveAction : Type u
  MonopoleState : Type u

structure LargeNBaryonFramework (T : WittenBaryonTypes) where
  rankIndexedTheory : Nat → T.GaugeTheory
  largeRankDescription : T.GaugeTheory
  rescaledCouplingAt : Nat → T.Coupling
  fixedRescaledCoupling : T.Coupling
  selectedRegime : T.Regime
  selectedObservable : T.Observable
  selectedPlanarDiagram : T.Diagram
  selectedNonplanarDiagram : T.Diagram
  selectedExtraQuarkLoopDiagram : T.Diagram
  selectedMeson : T.MesonState
  selectedGlueState : T.GlueState
  selectedBaryon : T.BaryonState
  selectedQuarkState : T.QuarkState
  selectedProductWaveFunction : T.WaveFunction
  selectedOneBodyWaveFunction : T.WaveFunction
  selectedSpatialPoint : T.SpacePoint
  selectedQuarkPositions : List T.SpacePoint
  selectedHartreeEquation : T.Equation
  selectedScatteringProcess : T.Process
  selectedProductionProcess : T.Process
  selectedAuxiliaryField : T.AuxiliaryField
  selectedEffectiveAction : T.EffectiveAction
  selectedMonopole : T.MonopoleState

  observableIn : T.Observable → T.Regime → Prop
  diagramContributesTo :
    T.Diagram → T.GaugeTheory → T.Observable → Prop
  suNGaugeTheory : Nat → T.GaugeTheory → Prop
  couplingScaledAsInverseSqrtRank : T.Regime → Prop
  doubleLineRepresentation : T.Diagram → Prop
  connectedDiagram : T.Diagram → Prop
  eachClosedColorLoopContributesRank : T.Diagram → Prop
  verticesNormalizedAtFixedRescaledCoupling : T.Diagram → Prop
  planarDiagram : T.Diagram → Prop
  nonplanarDiagram : T.Diagram → Prop
  internalQuarkLoop : T.Diagram → Prop
  minimumQuarkLoopsFor : T.Diagram → T.Observable → Prop
  nonplanarSuppressedByTwoRankPowers :
    T.Diagram → T.Observable → Prop
  internalQuarkLoopSuppressedByOneRankPower :
    T.Diagram → T.Observable → Prop
  leadingAtLargeRank : T.Diagram → T.Observable → Prop
  handleCount : T.Diagram → Nat
  quarkBoundaryCount : T.Diagram → Nat
  diagramRankExponent : T.Diagram → Int

  confinementPersistsAtLargeRank : T.GaugeTheory → Prop
  cutPlanarCurrentDiagramHasSingleColorSinglet :
    T.Diagram → Prop
  currentTwoPointHasOnlySingleMesonPoles :
    T.MesonState → Prop
  currentMatrixElementOrderSqrtRank : T.MesonState → Prop
  mesonMassHasSmoothLargeRankLimit : T.MesonState → Prop
  infinitelyManyMesonsInEachChannel : T.GaugeTheory → Prop
  mesonsFreeStableNoninteracting : T.GaugeTheory → Prop
  mesonDecayAmplitudeOrderInverseSqrtRank : T.MesonState → Prop
  mesonScatteringAmplitudeOrderInverseRank : T.MesonState → Prop
  mesonAmplitudesAreHadronTreeDiagrams : T.GaugeTheory → Prop
  generalKMesonVertexScaling : T.GaugeTheory → Prop
  zweigRuleExactAtLargeRank : T.GaugeTheory → Prop
  glueStatesDecoupleFromMesons : T.GaugeTheory → Prop
  glueStatesFreeStableNoninteracting : T.GaugeTheory → Prop

  observedQualitativeHadronFeatures : T.GaugeTheory → Prop
  largeRankPictureMatchesThoseFeatures : T.GaugeTheory → Prop
  finiteRankApproximationPlausible : T.GaugeTheory → Prop
  planarSeriesCoefficientsKnown : T.GaugeTheory → Prop
  quantitativeFiniteRankControl : T.GaugeTheory → Prop

  baryonIsCompletelyAntisymmetricColorSinglet :
    T.BaryonState → Prop
  baryonContainsRankQuarks : T.BaryonState → Prop
  selectedRankValueAt : T.BaryonState → ℕ
  quarkCountValueAt : T.BaryonState → ℕ
  quarkMassValueAt : T.BaryonState → ℝ
  oneQuarkKineticEnergyValueAt : T.BaryonState → ℝ
  pairPotentialCoefficientValueAt : T.BaryonState → ℝ
  exactQuarkPairCountValueAt : T.BaryonState → ℕ
  leadingQuarkPairMultiplicityValueAt : T.BaryonState → ℝ
  pairInteractionEnergyValueAt : T.BaryonState → ℝ
  totalPairPotentialEnergyValueAt : T.BaryonState → ℝ
  leadingBaryonMassValueAt : T.BaryonState → ℝ
  oneBodyContributionOrderRank : T.BaryonState → Prop
  pairInteractionOrderInverseRank : T.BaryonState → Prop
  numberOfQuarkPairsOrderRankSquared : T.BaryonState → Prop
  baryonMassOrderRank : T.BaryonState → Prop
  baryonSizeOrderOne : T.BaryonState → Prop
  baryonShapeHasSmoothLargeRankLimit : T.BaryonState → Prop
  fixedOrderPerturbationTermsGrowWithRank : T.BaryonState → Prop
  perturbativeGrowthIsExpansionOfOrderRankEnergy :
    T.BaryonState → Prop

  veryHeavyQuarkRegime : T.Regime → Prop
  nonrelativisticNQuarkHamiltonian : T.Hamiltonian → Prop
  colorAntisymmetryMakesSpatialSpinStateSymmetric :
    T.BaryonState → Prop
  eachPairInteractionWeak : T.BaryonState → Prop
  eachQuarkFeelsOrderOneTotalPotential : T.BaryonState → Prop
  meanFieldFluctuationsNegligibleAtLargeRank :
    T.BaryonState → Prop
  manyBodyWaveFunctionValueAt :
    T.WaveFunction → List T.SpacePoint → ℝ
  oneBodyWaveFunctionValueAt :
    T.WaveFunction → T.SpacePoint → ℝ
  oneBodyNormSquaredIntegralValueAt : T.WaveFunction → ℝ
  oneBodyLaplacianValueAt :
    T.WaveFunction → T.SpacePoint → ℝ
  hartreePotentialIntegralValueAt :
    T.WaveFunction → T.SpacePoint → ℝ
  rescaledCouplingSquaredValueAt : T.Regime → ℝ
  energyPerQuarkValueAt : T.BaryonState → ℝ
  productWaveFunctionForBaryon :
    T.WaveFunction → T.BaryonState → Prop
  variationalEquation :
    T.WaveFunction → T.Equation → Prop
  hartreeEquation : T.Equation → Prop
  timeDependentHartreeEquation : T.Equation → Prop
  productAnsatzExactAtLargeRank :
    T.WaveFunction → T.BaryonState → Prop
  hartreeIsLeadingOneOverRankTerm : T.BaryonState → Prop
  systematicOneOverRankCorrections : T.BaryonState → Prop

  baryonBaryonInteractionOrderRank : T.Process → Prop
  baryonAntibaryonInteractionOrderRank : T.Process → Prop
  baryonKineticEnergyOrderRank : T.Process → Prop
  smoothNontrivialLargeRankScattering : T.Process → Prop
  mesonBaryonInteractionOrderOne : T.Process → Prop
  baryonMotionUnaffectedAtLeadingOrder : T.Process → Prop
  mesonMovesInBackgroundBaryonField : T.Process → Prop
  mesonBackgroundEquationLinear : T.Process → Prop

  lowExcitationIsOneBodyPromotion : T.BaryonState → Prop
  finiteExcitedFractionIsCollectiveMotion : T.BaryonState → Prop
  periodicHartreeSolution : T.BaryonState → Prop
  actionPerPeriodIsQuantized : T.BaryonState → Prop
  periodicMotionYieldsEnergyEigenstate : T.BaryonState → Prop
  nuclearBoundHartreeSolutionExists : T.BaryonState → Prop
  baryoniumBoundHartreeSolutionExists : T.BaryonState → Prop
  baryoniumWidthVanishesAtLargeRank : T.BaryonState → Prop

  productionRequiresRankQuarkPairs : T.Process → Prop
  eachAdditionalPairProbabilityBelowOne : T.Process → Prop
  productionCrossSectionExponentiallySuppressed : T.Process → Prop
  fixedMomentumTransferRegime : T.Process → Prop
  fixedVelocityTransferRegime : T.Process → Prop
  fixedMomentumFormFactorOrderRank : T.Process → Prop
  spectatorOverlapBelowOne : T.Process → Prop
  fixedVelocityFormFactorExponentiallySuppressed :
    T.Process → Prop
  crossedProcessesShareExponentialSuppression : T.Process → Prop
  thresholdAnnihilationNotForbidden : T.Process → Prop

  kBodyForceOrderInverseRankPower : T.BaryonState → Prop
  numberOfKTuplesCompensatesForceSuppression :
    T.BaryonState → Prop
  manyBodyForcesRenormalizeMeanField : T.BaryonState → Prop
  relativisticHartreeDescription : T.BaryonState → Prop
  explicitFourDimensionalHartreeEquationKnown :
    T.BaryonState → Prop
  twoDimensionalGaugeFieldEliminated : T.GaugeTheory → Prop
  bilocalAuxiliaryFieldIntroduced : T.AuxiliaryField → Prop
  quarksIntegratedOut : T.AuxiliaryField → Prop
  effectiveActionHasOverallRank :
    T.EffectiveAction → Prop
  stationaryPhaseExactAtLargeRank :
    T.EffectiveAction → Prop
  fluctuationExpansionInInverseSqrtRank :
    T.EffectiveAction → Prop
  heavyLimitRecoversNonrelativisticHartree :
    T.EffectiveAction → T.Equation → Prop
  mesonEquationLinearizedAroundBaryonSaddle :
    T.EffectiveAction → Prop

  mesonCouplingOrderInverseRank : T.GaugeTheory → Prop
  baryonMassInverseMesonCoupling : T.BaryonState → Prop
  baryonEquationsIndependentOfRankAtLeadingOrder :
    T.BaryonState → Prop
  monopoleMassInverseWeakCoupling : T.MonopoleState → Prop
  monopoleClassicalEquationsCouplingIndependent :
    T.MonopoleState → Prop
  baryonMonopoleStructuralAnalogy :
    T.BaryonState → T.MonopoleState → Prop
  baryonIdenticalToMonopole :
    T.BaryonState → T.MonopoleState → Prop

namespace LargeNBaryonFramework

variable {T : WittenBaryonTypes}

def ReviewedPlanarSetup
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.couplingScaledAsInverseSqrtRank framework.selectedRegime ∧
    framework.connectedDiagram framework.selectedPlanarDiagram ∧
      framework.doubleLineRepresentation framework.selectedPlanarDiagram ∧
        framework.eachClosedColorLoopContributesRank
          framework.selectedPlanarDiagram ∧
          framework.verticesNormalizedAtFixedRescaledCoupling
            framework.selectedPlanarDiagram ∧
            framework.observableIn
              framework.selectedObservable framework.selectedRegime ∧
              (∀ rank,
                framework.diagramContributesTo
                  framework.selectedPlanarDiagram
                    (framework.rankIndexedTheory rank)
                      framework.selectedObservable)

def ReviewedPlanarCountingCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.ReviewedPlanarSetup →
    (∀ diagram,
      framework.nonplanarDiagram diagram →
        framework.nonplanarSuppressedByTwoRankPowers
          diagram framework.selectedObservable) ∧
      (∀ diagram,
        framework.internalQuarkLoop diagram →
          framework.internalQuarkLoopSuppressedByOneRankPower
            diagram framework.selectedObservable) ∧
        (framework.planarDiagram framework.selectedPlanarDiagram →
          framework.minimumQuarkLoopsFor
              framework.selectedPlanarDiagram framework.selectedObservable →
            framework.leadingAtLargeRank
              framework.selectedPlanarDiagram framework.selectedObservable)

def ReviewedPlanarResult
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.ReviewedPlanarSetup ∧
    framework.nonplanarSuppressedByTwoRankPowers
      framework.selectedNonplanarDiagram framework.selectedObservable ∧
      framework.internalQuarkLoopSuppressedByOneRankPower
        framework.selectedExtraQuarkLoopDiagram
          framework.selectedObservable ∧
        framework.leadingAtLargeRank
          framework.selectedPlanarDiagram framework.selectedObservable

theorem reviewed_double_line_counting_selects_planar_minimal_loop_diagrams
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (nonplanar :
      framework.nonplanarDiagram framework.selectedNonplanarDiagram)
    (quarkLoop :
      framework.internalQuarkLoop framework.selectedExtraQuarkLoopDiagram)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.ReviewedPlanarResult := by
  have counted := calculation setup
  exact
    ⟨setup,
      counted.1 framework.selectedNonplanarDiagram nonplanar,
      counted.2.1 framework.selectedExtraQuarkLoopDiagram quarkLoop,
      counted.2.2 planar minimum⟩

def MesonConfinementSetup
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.ReviewedPlanarResult ∧
    framework.confinementPersistsAtLargeRank
      framework.largeRankDescription

def MesonLargeRankCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.MesonConfinementSetup →
    framework.cutPlanarCurrentDiagramHasSingleColorSinglet
        framework.selectedPlanarDiagram ∧
      framework.currentTwoPointHasOnlySingleMesonPoles
          framework.selectedMeson ∧
        framework.currentMatrixElementOrderSqrtRank
            framework.selectedMeson ∧
          framework.mesonMassHasSmoothLargeRankLimit
              framework.selectedMeson ∧
            framework.infinitelyManyMesonsInEachChannel
                framework.largeRankDescription ∧
              framework.mesonsFreeStableNoninteracting
                  framework.largeRankDescription ∧
                framework.mesonDecayAmplitudeOrderInverseSqrtRank
                    framework.selectedMeson ∧
                  framework.mesonScatteringAmplitudeOrderInverseRank
                      framework.selectedMeson ∧
                    framework.mesonAmplitudesAreHadronTreeDiagrams
                        framework.largeRankDescription ∧
                      framework.generalKMesonVertexScaling
                          framework.largeRankDescription ∧
                        framework.zweigRuleExactAtLargeRank
                            framework.largeRankDescription ∧
                          framework.glueStatesDecoupleFromMesons
                              framework.largeRankDescription ∧
                            framework.glueStatesFreeStableNoninteracting
                              framework.largeRankDescription

def MesonLargeRankResult
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.MesonConfinementSetup ∧
    framework.currentTwoPointHasOnlySingleMesonPoles
        framework.selectedMeson ∧
      framework.mesonsFreeStableNoninteracting
          framework.largeRankDescription ∧
        framework.mesonDecayAmplitudeOrderInverseSqrtRank
            framework.selectedMeson ∧
          framework.mesonScatteringAmplitudeOrderInverseRank
              framework.selectedMeson ∧
            framework.mesonAmplitudesAreHadronTreeDiagrams
                framework.largeRankDescription ∧
              framework.zweigRuleExactAtLargeRank
                  framework.largeRankDescription ∧
                framework.glueStatesDecoupleFromMesons
                  framework.largeRankDescription

theorem confinement_and_planarity_give_the_reviewed_mesonic_picture
    (framework : LargeNBaryonFramework T)
    (setup : framework.MesonConfinementSetup)
    (calculation : framework.MesonLargeRankCalculation) :
    framework.MesonLargeRankResult := by
  have result := calculation setup
  exact
    ⟨setup, result.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.2.2.1⟩

def PhenomenologicalDiagnosticCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.MesonLargeRankResult →
    framework.observedQualitativeHadronFeatures
        framework.largeRankDescription →
      framework.largeRankPictureMatchesThoseFeatures
          framework.largeRankDescription →
        framework.finiteRankApproximationPlausible
          framework.largeRankDescription

def PhenomenologicalScope
    (framework : LargeNBaryonFramework T) : Prop :=
  ¬framework.planarSeriesCoefficientsKnown
      framework.largeRankDescription ∧
    ¬framework.quantitativeFiniteRankControl
      framework.largeRankDescription

theorem phenomenological_success_is_diagnostic_not_quantitative_control
    (framework : LargeNBaryonFramework T)
    (mesons : framework.MesonLargeRankResult)
    (observed :
      framework.observedQualitativeHadronFeatures
        framework.largeRankDescription)
    (featureMatch :
      framework.largeRankPictureMatchesThoseFeatures
        framework.largeRankDescription)
    (diagnostic : framework.PhenomenologicalDiagnosticCalculation)
    (scope : framework.PhenomenologicalScope) :
    framework.finiteRankApproximationPlausible
        framework.largeRankDescription ∧
      ¬framework.planarSeriesCoefficientsKnown
          framework.largeRankDescription ∧
        ¬framework.quantitativeFiniteRankControl
          framework.largeRankDescription :=
  ⟨diagnostic mesons observed featureMatch, scope⟩

def BaryonCountingSetup
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.baryonIsCompletelyAntisymmetricColorSinglet
      framework.selectedBaryon ∧
    framework.baryonContainsRankQuarks framework.selectedBaryon ∧
      framework.oneBodyContributionOrderRank framework.selectedBaryon ∧
        framework.pairInteractionOrderInverseRank
          framework.selectedBaryon ∧
          framework.numberOfQuarkPairsOrderRankSquared
            framework.selectedBaryon

/--
Original preprint pp. 44-45, equations (10)-(11): an SU(N) baryon contains N
quarks, so the one-body terms are N M and N T; the pair force is
V / N, while the leading pair multiplicity is N^2 / 2. Thus

M_B = N M + N T + (N^2 / 2) (V / N)
    = N (M + T + V / 2).

The exact finite unordered-pair count is retained separately from Witten's
leading N^2 / 2 replacement. The equality is the printed leading mass
balance, not a claim that subleading finite-rank corrections vanish.
-/
def PrintedLeadingBaryonMassBalanceFormulaAt
    (framework : LargeNBaryonFramework T) : Prop :=
  let baryon := framework.selectedBaryon
  let rankNat := framework.selectedRankValueAt baryon
  let rank : ℝ := rankNat
  let quarkCount := framework.quarkCountValueAt baryon
  let quarkMass := framework.quarkMassValueAt baryon
  let kinetic := framework.oneQuarkKineticEnergyValueAt baryon
  let potential := framework.pairPotentialCoefficientValueAt baryon
  let exactPairs := framework.exactQuarkPairCountValueAt baryon
  let leadingPairs := framework.leadingQuarkPairMultiplicityValueAt baryon
  let pairEnergy := framework.pairInteractionEnergyValueAt baryon
  let totalPotential := framework.totalPairPotentialEnergyValueAt baryon
  let baryonMass := framework.leadingBaryonMassValueAt baryon
  2 ≤ rankNat ∧
    quarkCount = rankNat ∧
      exactPairs = quarkCount * (quarkCount - 1) / 2 ∧
        leadingPairs = rank ^ 2 / 2 ∧
          pairEnergy = potential / rank ∧
            totalPotential = leadingPairs * pairEnergy ∧
              baryonMass =
                rank * quarkMass + rank * kinetic + totalPotential ∧
                baryonMass =
                  rank * (quarkMass + kinetic + potential / 2)

def BaryonCountingCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.BaryonCountingSetup →
    framework.PrintedLeadingBaryonMassBalanceFormulaAt ∧
      (framework.PrintedLeadingBaryonMassBalanceFormulaAt →
        framework.baryonMassOrderRank framework.selectedBaryon ∧
          framework.baryonSizeOrderOne framework.selectedBaryon ∧
            framework.baryonShapeHasSmoothLargeRankLimit
                framework.selectedBaryon ∧
              framework.fixedOrderPerturbationTermsGrowWithRank
                  framework.selectedBaryon ∧
                framework.perturbativeGrowthIsExpansionOfOrderRankEnergy
                  framework.selectedBaryon)

def BaryonCountingResult
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.BaryonCountingSetup ∧
    framework.baryonMassOrderRank framework.selectedBaryon ∧
      framework.baryonSizeOrderOne framework.selectedBaryon ∧
        framework.baryonShapeHasSmoothLargeRankLimit
          framework.selectedBaryon

theorem rank_quark_combinatorics_give_order_rank_mass_and_order_one_size
    (framework : LargeNBaryonFramework T)
    (setup : framework.BaryonCountingSetup)
    (calculation : framework.BaryonCountingCalculation) :
    framework.BaryonCountingResult := by
  rcases calculation setup with ⟨formula, outputsFromFormula⟩
  have result := outputsFromFormula formula
  exact ⟨setup, result.1, result.2.1, result.2.2.1⟩

/-- The checked baryon-counting route retains Witten's printed leading
equation (11), rather than merely an order-rank mass label. -/
theorem baryon_counting_calculation_retains_printed_leading_mass_balance
    (framework : LargeNBaryonFramework T)
    (setup : framework.BaryonCountingSetup)
    (calculation : framework.BaryonCountingCalculation) :
    framework.PrintedLeadingBaryonMassBalanceFormulaAt :=
  (calculation setup).1

def HeavyQuarkMeanFieldSetup
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian) : Prop :=
  framework.BaryonCountingResult ∧
    framework.veryHeavyQuarkRegime framework.selectedRegime ∧
      framework.nonrelativisticNQuarkHamiltonian hamiltonian ∧
        framework.colorAntisymmetryMakesSpatialSpinStateSymmetric
            framework.selectedBaryon ∧
          framework.eachPairInteractionWeak framework.selectedBaryon ∧
            framework.eachQuarkFeelsOrderOneTotalPotential
                framework.selectedBaryon ∧
              framework.meanFieldFluctuationsNegligibleAtLargeRank
                framework.selectedBaryon ∧
                framework.productWaveFunctionForBaryon
                  framework.selectedProductWaveFunction
                    framework.selectedBaryon

/--
Original preprint pp. 49-50, equations (14), (16), and (17): the selected
N-quark wavefunction is the product of one normalized one-body wavefunction,
and variation of the energy per quark gives

-(1 / 2M) nabla^2 phi(x) - g^2 phi(x) integral dy |phi(y)|^2 / |x-y|
  = epsilon phi(x).

The integral and Laplacian values are explicit paper-local mathematical
inputs. This proposition retains the printed static equation and product
ansatz without pretending to prove the variational analysis or the
large-rank exactness of Hartree theory.
-/
def PrintedStaticHeavyQuarkHartreeFormulaAt
    (framework : LargeNBaryonFramework T) : Prop :=
  let baryon := framework.selectedBaryon
  let rankNat := framework.selectedRankValueAt baryon
  let quarkMass := framework.quarkMassValueAt baryon
  let couplingSquared :=
    framework.rescaledCouplingSquaredValueAt framework.selectedRegime
  let productWaveFunction := framework.selectedProductWaveFunction
  let oneBodyWaveFunction := framework.selectedOneBodyWaveFunction
  let positions := framework.selectedQuarkPositions
  let point := framework.selectedSpatialPoint
  let energyPerQuark := framework.energyPerQuarkValueAt baryon
  2 ≤ rankNat ∧
    0 < quarkMass ∧
      0 < couplingSquared ∧
        positions.length = rankNat ∧
          framework.manyBodyWaveFunctionValueAt
              productWaveFunction positions =
            List.prod
              (positions.map
                (framework.oneBodyWaveFunctionValueAt oneBodyWaveFunction)) ∧
            framework.oneBodyNormSquaredIntegralValueAt
                oneBodyWaveFunction = 1 ∧
              -(1 / (2 * quarkMass)) *
                    framework.oneBodyLaplacianValueAt
                      oneBodyWaveFunction point -
                  couplingSquared *
                    framework.oneBodyWaveFunctionValueAt
                        oneBodyWaveFunction point *
                      framework.hartreePotentialIntegralValueAt
                        oneBodyWaveFunction point =
                energyPerQuark *
                  framework.oneBodyWaveFunctionValueAt
                    oneBodyWaveFunction point

def HeavyQuarkHartreeCalculation
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian) : Prop :=
  framework.HeavyQuarkMeanFieldSetup hamiltonian →
    framework.PrintedStaticHeavyQuarkHartreeFormulaAt ∧
      (framework.PrintedStaticHeavyQuarkHartreeFormulaAt →
        framework.variationalEquation
            framework.selectedProductWaveFunction
              framework.selectedHartreeEquation ∧
          framework.hartreeEquation framework.selectedHartreeEquation ∧
            framework.timeDependentHartreeEquation
                framework.selectedHartreeEquation ∧
              framework.productAnsatzExactAtLargeRank
                  framework.selectedProductWaveFunction
                    framework.selectedBaryon ∧
                framework.hartreeIsLeadingOneOverRankTerm
                    framework.selectedBaryon ∧
                  framework.systematicOneOverRankCorrections
                    framework.selectedBaryon)

def HeavyQuarkHartreeResult
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian) : Prop :=
  framework.HeavyQuarkMeanFieldSetup hamiltonian ∧
    framework.hartreeEquation framework.selectedHartreeEquation ∧
      framework.productAnsatzExactAtLargeRank
          framework.selectedProductWaveFunction framework.selectedBaryon ∧
        framework.hartreeIsLeadingOneOverRankTerm
            framework.selectedBaryon ∧
          framework.systematicOneOverRankCorrections
            framework.selectedBaryon

theorem heavy_quark_variational_route_establishes_the_hartree_limit
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian)
    (setup : framework.HeavyQuarkMeanFieldSetup hamiltonian)
    (calculation : framework.HeavyQuarkHartreeCalculation hamiltonian) :
    framework.HeavyQuarkHartreeResult hamiltonian := by
  rcases calculation setup with ⟨formula, outputsFromFormula⟩
  have result := outputsFromFormula formula
  exact
    ⟨setup, result.2.1, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2⟩

/-- The checked heavy-quark branch retains the printed product ansatz and
static Hartree equation, rather than merely a Hartree-equation name. -/
theorem heavy_quark_calculation_retains_printed_static_hartree_formula
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian)
    (setup : framework.HeavyQuarkMeanFieldSetup hamiltonian)
    (calculation : framework.HeavyQuarkHartreeCalculation hamiltonian) :
    framework.PrintedStaticHeavyQuarkHartreeFormulaAt :=
  (calculation setup).1

def BaryonScatteringCalculation
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian) : Prop :=
  framework.HeavyQuarkHartreeResult hamiltonian →
    framework.baryonBaryonInteractionOrderRank
        framework.selectedScatteringProcess ∧
      framework.baryonAntibaryonInteractionOrderRank
          framework.selectedScatteringProcess ∧
        framework.baryonKineticEnergyOrderRank
            framework.selectedScatteringProcess ∧
          framework.smoothNontrivialLargeRankScattering
              framework.selectedScatteringProcess ∧
            framework.mesonBaryonInteractionOrderOne
                framework.selectedScatteringProcess ∧
              framework.baryonMotionUnaffectedAtLeadingOrder
                  framework.selectedScatteringProcess ∧
                framework.mesonMovesInBackgroundBaryonField
                    framework.selectedScatteringProcess ∧
                  framework.mesonBackgroundEquationLinear
                    framework.selectedScatteringProcess

def BaryonScatteringResult
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.smoothNontrivialLargeRankScattering
      framework.selectedScatteringProcess ∧
    framework.baryonMotionUnaffectedAtLeadingOrder
        framework.selectedScatteringProcess ∧
      framework.mesonMovesInBackgroundBaryonField
          framework.selectedScatteringProcess ∧
        framework.mesonBackgroundEquationLinear
          framework.selectedScatteringProcess

theorem relative_order_rank_energies_give_smooth_baryon_scattering
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian)
    (hartree : framework.HeavyQuarkHartreeResult hamiltonian)
    (calculation : framework.BaryonScatteringCalculation hamiltonian) :
    framework.BaryonScatteringResult := by
  have result := calculation hartree
  exact
    ⟨result.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2⟩

def ExcitedBaryonCalculation
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian) : Prop :=
  framework.HeavyQuarkHartreeResult hamiltonian →
    framework.lowExcitationIsOneBodyPromotion framework.selectedBaryon ∧
      framework.finiteExcitedFractionIsCollectiveMotion
          framework.selectedBaryon ∧
        (framework.periodicHartreeSolution framework.selectedBaryon →
          framework.actionPerPeriodIsQuantized framework.selectedBaryon →
            framework.periodicMotionYieldsEnergyEigenstate
              framework.selectedBaryon) ∧
          (framework.nuclearBoundHartreeSolutionExists
              framework.selectedBaryon →
            framework.periodicHartreeSolution framework.selectedBaryon) ∧
            (framework.baryoniumBoundHartreeSolutionExists
                framework.selectedBaryon →
              framework.baryoniumWidthVanishesAtLargeRank
                framework.selectedBaryon)

theorem periodic_hartree_motion_supports_conditional_collective_quantization
    (framework : LargeNBaryonFramework T)
    (hamiltonian : T.Hamiltonian)
    (hartree : framework.HeavyQuarkHartreeResult hamiltonian)
    (calculation : framework.ExcitedBaryonCalculation hamiltonian) :
    framework.lowExcitationIsOneBodyPromotion framework.selectedBaryon ∧
      framework.finiteExcitedFractionIsCollectiveMotion
          framework.selectedBaryon ∧
        (framework.periodicHartreeSolution framework.selectedBaryon →
          framework.actionPerPeriodIsQuantized framework.selectedBaryon →
            framework.periodicMotionYieldsEnergyEigenstate
              framework.selectedBaryon) ∧
          (framework.nuclearBoundHartreeSolutionExists
              framework.selectedBaryon →
            framework.periodicHartreeSolution framework.selectedBaryon) ∧
            (framework.baryoniumBoundHartreeSolutionExists
                framework.selectedBaryon →
              framework.baryoniumWidthVanishesAtLargeRank
                framework.selectedBaryon) :=
  calculation hartree

def ExponentialProductionCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.productionRequiresRankQuarkPairs
      framework.selectedProductionProcess →
    framework.eachAdditionalPairProbabilityBelowOne
        framework.selectedProductionProcess →
      framework.productionCrossSectionExponentiallySuppressed
          framework.selectedProductionProcess ∧
        (framework.fixedMomentumTransferRegime
            framework.selectedProductionProcess →
          framework.fixedMomentumFormFactorOrderRank
            framework.selectedProductionProcess) ∧
          (framework.fixedVelocityTransferRegime
              framework.selectedProductionProcess →
            framework.spectatorOverlapBelowOne
                framework.selectedProductionProcess →
              framework.fixedVelocityFormFactorExponentiallySuppressed
                framework.selectedProductionProcess) ∧
            framework.crossedProcessesShareExponentialSuppression
                framework.selectedProductionProcess ∧
              framework.thresholdAnnihilationNotForbidden
                framework.selectedProductionProcess

theorem fixed_velocity_pair_production_is_exponentially_suppressed_but_threshold_annihilation_is_not
    (framework : LargeNBaryonFramework T)
    (rankPairs :
      framework.productionRequiresRankQuarkPairs
        framework.selectedProductionProcess)
    (probability :
      framework.eachAdditionalPairProbabilityBelowOne
        framework.selectedProductionProcess)
    (calculation : framework.ExponentialProductionCalculation) :
    framework.productionCrossSectionExponentiallySuppressed
        framework.selectedProductionProcess ∧
      (framework.fixedMomentumTransferRegime
          framework.selectedProductionProcess →
        framework.fixedMomentumFormFactorOrderRank
          framework.selectedProductionProcess) ∧
        (framework.fixedVelocityTransferRegime
            framework.selectedProductionProcess →
          framework.spectatorOverlapBelowOne
              framework.selectedProductionProcess →
            framework.fixedVelocityFormFactorExponentiallySuppressed
              framework.selectedProductionProcess) ∧
          framework.crossedProcessesShareExponentialSuppression
              framework.selectedProductionProcess ∧
            framework.thresholdAnnihilationNotForbidden
              framework.selectedProductionProcess :=
  calculation rankPairs probability

def LightQuarkMeanFieldSetup
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.kBodyForceOrderInverseRankPower framework.selectedBaryon ∧
    framework.numberOfKTuplesCompensatesForceSuppression
        framework.selectedBaryon ∧
      framework.twoDimensionalGaugeFieldEliminated
          framework.largeRankDescription ∧
        framework.bilocalAuxiliaryFieldIntroduced
          framework.selectedAuxiliaryField

def BilocalStationaryPhaseCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.LightQuarkMeanFieldSetup →
    framework.manyBodyForcesRenormalizeMeanField
        framework.selectedBaryon ∧
      framework.relativisticHartreeDescription
          framework.selectedBaryon ∧
        ¬framework.explicitFourDimensionalHartreeEquationKnown
            framework.selectedBaryon ∧
          framework.quarksIntegratedOut framework.selectedAuxiliaryField ∧
            framework.effectiveActionHasOverallRank
                framework.selectedEffectiveAction ∧
              framework.stationaryPhaseExactAtLargeRank
                  framework.selectedEffectiveAction ∧
                framework.fluctuationExpansionInInverseSqrtRank
                    framework.selectedEffectiveAction ∧
                  framework.heavyLimitRecoversNonrelativisticHartree
                      framework.selectedEffectiveAction
                        framework.selectedHartreeEquation ∧
                    framework.mesonEquationLinearizedAroundBaryonSaddle
                      framework.selectedEffectiveAction

def RelativisticHartreeResult
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.LightQuarkMeanFieldSetup ∧
    framework.manyBodyForcesRenormalizeMeanField framework.selectedBaryon ∧
      framework.relativisticHartreeDescription framework.selectedBaryon ∧
        ¬framework.explicitFourDimensionalHartreeEquationKnown
            framework.selectedBaryon ∧
          framework.effectiveActionHasOverallRank
              framework.selectedEffectiveAction ∧
            framework.stationaryPhaseExactAtLargeRank
                framework.selectedEffectiveAction ∧
              framework.fluctuationExpansionInInverseSqrtRank
                  framework.selectedEffectiveAction ∧
                framework.mesonEquationLinearizedAroundBaryonSaddle
                  framework.selectedEffectiveAction

theorem bilocal_stationary_phase_establishes_the_relativistic_hartree_route
    (framework : LargeNBaryonFramework T)
    (setup : framework.LightQuarkMeanFieldSetup)
    (calculation : framework.BilocalStationaryPhaseCalculation) :
    framework.RelativisticHartreeResult := by
  have result := calculation setup
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2.1,
      result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2⟩

def BaryonMonopoleAnalogyCalculation
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.MesonLargeRankResult →
    framework.RelativisticHartreeResult →
      framework.mesonCouplingOrderInverseRank
          framework.largeRankDescription →
        framework.baryonMassOrderRank framework.selectedBaryon →
          framework.baryonMassInverseMesonCoupling
              framework.selectedBaryon ∧
            framework.baryonEquationsIndependentOfRankAtLeadingOrder
                framework.selectedBaryon ∧
              framework.monopoleMassInverseWeakCoupling
                  framework.selectedMonopole ∧
                framework.monopoleClassicalEquationsCouplingIndependent
                    framework.selectedMonopole ∧
                  framework.baryonMonopoleStructuralAnalogy
                    framework.selectedBaryon framework.selectedMonopole

theorem baryons_are_monopole_analogues_not_identical_monopoles
    (framework : LargeNBaryonFramework T)
    (mesons : framework.MesonLargeRankResult)
    (hartree : framework.RelativisticHartreeResult)
    (mesonCoupling :
      framework.mesonCouplingOrderInverseRank framework.largeRankDescription)
    (mass : framework.baryonMassOrderRank framework.selectedBaryon)
    (calculation : framework.BaryonMonopoleAnalogyCalculation)
    (notIdentical :
      ¬framework.baryonIdenticalToMonopole
        framework.selectedBaryon framework.selectedMonopole) :
    framework.baryonMonopoleStructuralAnalogy
        framework.selectedBaryon framework.selectedMonopole ∧
      ¬framework.baryonIdenticalToMonopole
        framework.selectedBaryon framework.selectedMonopole := by
  have result := calculation mesons hartree mesonCoupling mass
  exact ⟨result.2.2.2.2, notIdentical⟩

/-! ## Shared large-rank paradigm adapter -/

/--
Witten's reviewed large-`N` family and nonplanar suppression relation from
pp. 6-13, projected to the neutral large-rank paradigm. Suppression is an
asymptotic order statement and therefore does not depend on a selected finite
rank in this paper-local interpretation.
-/
def toLargeRankContext
    (framework : LargeNBaryonFramework T) :
    LargeRankLimit.LargeRankContext
      Nat T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  family := framework.rankIndexedTheory
  rescaledCoupling := framework.rescaledCouplingAt
  observableIn := framework.observableIn
  contributesTo := framework.diagramContributesTo
  leadingTopology := framework.planarDiagram
  suppressedAtRank := fun _rank diagram observable =>
    framework.nonplanarSuppressedByTwoRankPowers diagram observable

def SelectedObservableSector
    (framework : LargeNBaryonFramework T) (observable : T.Observable) : Prop :=
  observable = framework.selectedObservable

def RankIndexedFamilyVaries
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.toLargeRankContext.toLargeParameterContext.FamilyVaries

def SelectedObservableAvailable
    (framework : LargeNBaryonFramework T) : Prop :=
  framework.observableIn
    framework.selectedObservable framework.selectedRegime

/--
The paper uses `nonplanar` for the complement of diagrams drawable in the
plane without nonvertex crossings (pp. 10-11). Keeping this as an explicit
paper premise prevents a pair of unrelated named predicates from being
silently identified.
-/
def PlanarityClassification
    (framework : LargeNBaryonFramework T) : Prop :=
  ∀ diagram,
    framework.nonplanarDiagram diagram ↔
      ¬framework.planarDiagram diagram

/-- Figure 9 supplies an actual suppressed nonplanar contribution. -/
def SelectedNonplanarContributionWitness
    (framework : LargeNBaryonFramework T) : Prop :=
  ∃ rank,
    framework.diagramContributesTo
        framework.selectedNonplanarDiagram
          (framework.rankIndexedTheory rank)
            framework.selectedObservable ∧
      framework.nonplanarDiagram framework.selectedNonplanarDiagram

/--
Figures 16-17 compare an actual internal-quark-loop contribution with the
corresponding gluon-loop contribution. This is kept separate from the
figure-9 nonplanar witness because the paper assigns it one, not two, inverse
rank powers.
-/
def SelectedAdditionalBoundaryContributionWitness
    (framework : LargeNBaryonFramework T) : Prop :=
  ∃ rank,
    framework.diagramContributesTo
        framework.selectedExtraQuarkLoopDiagram
          (framework.rankIndexedTheory rank)
            framework.selectedObservable ∧
      framework.internalQuarkLoop framework.selectedExtraQuarkLoopDiagram

theorem rank_family_and_selected_observable_realize_shared_large_parameter_setup
    (framework : LargeNBaryonFramework T)
    (varies : framework.RankIndexedFamilyVaries)
    (observable : framework.SelectedObservableAvailable) :
    framework.toLargeRankContext.toLargeParameterContext
      |>.LargeParameterSetupAt
        framework.selectedRegime framework.SelectedObservableSector :=
  ⟨varies,
    ⟨framework.selectedObservable, rfl, observable⟩⟩

theorem selected_nonplanar_diagram_realizes_shared_contribution_witness
    (framework : LargeNBaryonFramework T)
    (observable : framework.SelectedObservableAvailable)
    (planarity : framework.PlanarityClassification)
    (witness : framework.SelectedNonplanarContributionWitness) :
    framework.toLargeRankContext.toAsymptoticContributionContext
      |>.HasRelevantNonleadingContributionAt
        framework.selectedRegime framework.SelectedObservableSector := by
  obtain ⟨rank, contributes, nonplanar⟩ := witness
  exact
    ⟨framework.selectedNonplanarDiagram, framework.selectedObservable,
      rfl, observable, ⟨rank, contributes⟩,
      (planarity framework.selectedNonplanarDiagram).1 nonplanar⟩

theorem reviewed_counting_realizes_shared_topological_dominance
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (planarity : framework.PlanarityClassification) :
    framework.toLargeRankContext.TopologicalDominanceInSector
      framework.selectedRegime framework.SelectedObservableSector := by
  intro rank diagram observable selected observableIn contributes nonleading
  subst observable
  exact (calculation setup).1 diagram ((planarity diagram).2 nonleading)

theorem witten_review_realizes_shared_fixed_coupling_asymptotic_organization
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (varies : framework.RankIndexedFamilyVaries)
    (planarity : framework.PlanarityClassification)
    (witness : framework.SelectedNonplanarContributionWitness) :
    framework.toLargeRankContext.FixedCouplingAsymptoticallyOrganizedAt
      framework.fixedRescaledCoupling framework.selectedRegime
        framework.SelectedObservableSector := by
  have observable : framework.SelectedObservableAvailable :=
    setup.2.2.2.2.2.1
  exact
    LargeRankLimit.fixed_coupling_setup_witness_and_topological_dominance_establish_asymptotic_organization
      framework.toLargeRankContext framework.fixedRescaledCoupling
        framework.selectedRegime framework.SelectedObservableSector fixed
          (framework
            |>.rank_family_and_selected_observable_realize_shared_large_parameter_setup
              varies observable)
          (framework
            |>.selected_nonplanar_diagram_realizes_shared_contribution_witness
              observable planarity witness)
          (framework
            |>.reviewed_counting_realizes_shared_topological_dominance
              setup calculation planarity)

/--
Typed provenance for Witten's reviewed pp. 6-13 large-rank planar-counting
route. The token names the source argument but carries no proof.
-/
inductive WittenPlanarSelectionDerivation where
  | reviewedLargeNCountingAndPlanarDominance
deriving DecidableEq, Repr

/--
The source token obtains exactly when the reviewed planar setup, counting
calculation, fixed trajectory, two correction witnesses, and selected
minimum-boundary planar candidate are available.
-/
def wittenPlanarSelectionDerivationObtains
    (framework : LargeNBaryonFramework T) :
    WittenPlanarSelectionDerivation -> Prop
  | .reviewedLargeNCountingAndPlanarDominance =>
      framework.ReviewedPlanarSetup /\
        framework.ReviewedPlanarCountingCalculation /\
        (forall rank,
          framework.rescaledCouplingAt rank =
            framework.fixedRescaledCoupling) /\
        framework.SelectedNonplanarContributionWitness /\
        framework.SelectedAdditionalBoundaryContributionWitness /\
        framework.planarDiagram framework.selectedPlanarDiagram /\
        framework.minimumQuarkLoopsFor
          framework.selectedPlanarDiagram framework.selectedObservable

def toPlanarDiagramExpansionContext
    (framework : LargeNBaryonFramework T) :
    PlanarDiagramExpansionContext
      T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  rankIndexedTheory := framework.rankIndexedTheory
  rescaledCouplingAt := framework.rescaledCouplingAt
  fixedRescaledCoupling := framework.fixedRescaledCoupling
  selectedRegime := framework.selectedRegime
  selectedObservable := framework.selectedObservable
  selectedDiagram := framework.selectedPlanarDiagram
  observableIn := framework.observableIn
  contributesTo := framework.diagramContributesTo
  connectedDiagram := framework.connectedDiagram
  doubleLineRepresentation := framework.doubleLineRepresentation
  eachClosedColorLoopContributesRank :=
    framework.eachClosedColorLoopContributesRank
  verticesNormalizedAtFixedRescaledCoupling :=
    framework.verticesNormalizedAtFixedRescaledCoupling
  planarDiagram := framework.planarDiagram
  nonplanarDiagram := framework.nonplanarDiagram
  hasAdditionalQuarkBoundary := framework.internalQuarkLoop
  hasMinimumQuarkBoundariesFor := framework.minimumQuarkLoopsFor
  nonplanarSuppressedByTwoRankPowers :=
    framework.nonplanarSuppressedByTwoRankPowers
  additionalQuarkBoundarySuppressedByOneRankPower :=
    framework.internalQuarkLoopSuppressedByOneRankPower
  leadingAtLargeRank := framework.leadingAtLargeRank

def planarDiagramModel
    (framework : LargeNBaryonFramework T) :
    PlanarDiagramCalculationModel
      T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram :=
  framework.toPlanarDiagramExpansionContext.selectedModel

theorem witten_planar_diagram_model_retains_exact_paper_semantics
    (framework : LargeNBaryonFramework T) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectedPlanarDiagramSemanticsAt framework.planarDiagramModel :=
  rfl

theorem reviewed_planar_setup_realizes_shared_double_line_setup
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup) :
    framework.toPlanarDiagramExpansionContext
      |>.DoubleLineSetupAt framework.planarDiagramModel :=
  ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1,
    setup.2.2.2.2.1, setup.2.2.2.2.2.1,
    setup.2.2.2.2.2.2⟩

theorem reviewed_counting_realizes_shared_selection_calculation
    (framework : LargeNBaryonFramework T)
    (scaled :
      framework.couplingScaledAsInverseSqrtRank framework.selectedRegime)
    (calculation : framework.ReviewedPlanarCountingCalculation) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectionCalculationAt framework.planarDiagramModel := by
  intro sharedSetup
  have paperSetup : framework.ReviewedPlanarSetup :=
    ⟨scaled, sharedSetup⟩
  have result := calculation paperSetup
  exact ⟨result.1, result.2.1⟩

theorem reviewed_nonplanar_witness_realizes_shared_contribution
    (framework : LargeNBaryonFramework T)
    (witness : framework.SelectedNonplanarContributionWitness) :
    framework.planarDiagramModel.NonplanarContributionWitness := by
  obtain ⟨rank, contributes, nonplanar⟩ := witness
  exact
    ⟨rank, framework.selectedNonplanarDiagram, contributes, nonplanar⟩

theorem reviewed_additional_boundary_witness_realizes_shared_contribution
    (framework : LargeNBaryonFramework T)
    (witness : framework.SelectedAdditionalBoundaryContributionWitness) :
    framework.planarDiagramModel.AdditionalBoundaryContributionWitness := by
  obtain ⟨rank, contributes, additional⟩ := witness
  exact
    ⟨rank, framework.selectedExtraQuarkLoopDiagram, contributes, additional⟩

theorem reviewed_planar_inputs_realize_shared_planar_setup
    (framework : LargeNBaryonFramework T)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel :=
  ⟨fixed, planar, minimum⟩

theorem reviewed_counting_realizes_shared_leading_calculation
    (framework : LargeNBaryonFramework T)
    (scaled :
      framework.couplingScaledAsInverseSqrtRank framework.selectedRegime)
    (calculation : framework.ReviewedPlanarCountingCalculation) :
    framework.toPlanarDiagramExpansionContext
      |>.LeadingCalculationAt framework.planarDiagramModel := by
  intro sharedSetup _rules planarSetup
  have paperSetup : framework.ReviewedPlanarSetup :=
    ⟨scaled, sharedSetup⟩
  exact (calculation paperSetup).2.2 planarSetup.2.1 planarSetup.2.2

theorem witten_source_inputs_make_shared_planar_route_applicable
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarSelectionRouteApplicableAt framework.planarDiagramModel :=
  ⟨framework
      |>.witten_planar_diagram_model_retains_exact_paper_semantics,
    framework.reviewed_planar_setup_realizes_shared_double_line_setup setup,
    framework.reviewed_counting_realizes_shared_selection_calculation
      setup.1 calculation,
    framework
      |>.reviewed_nonplanar_witness_realizes_shared_contribution
        nonplanarWitness,
    framework
      |>.reviewed_additional_boundary_witness_realizes_shared_contribution
        additionalBoundaryWitness,
    framework.reviewed_planar_inputs_realize_shared_planar_setup
      fixed planar minimum,
    framework.reviewed_counting_realizes_shared_leading_calculation
      setup.1 calculation⟩

theorem witten_review_route_realizes_shared_planar_selection
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.EstablishedPlanarLargeRankSelectionAt
        framework.planarDiagramModel := by
  let shared := framework.toPlanarDiagramExpansionContext
  apply shared.applicable_route_establishes_planar_large_rank_selection
  exact
    framework.witten_source_inputs_make_shared_planar_route_applicable
      setup calculation fixed nonplanarWitness additionalBoundaryWitness
        planar minimum

theorem witten_source_inputs_realize_structural_planar_selection_explanation
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.DirectStructuralPlanarSelectionExplanationAt
        framework.planarDiagramModel :=
  framework.toPlanarDiagramExpansionContext
    |>.applicable_route_realizes_structural_planar_selection_explanation
      (framework.witten_source_inputs_make_shared_planar_route_applicable
        setup calculation fixed nonplanarWitness additionalBoundaryWitness
          planar minimum)

theorem witten_planar_source_derivation_makes_shared_route_applicable
    (framework : LargeNBaryonFramework T)
    (derivation : WittenPlanarSelectionDerivation)
    (source :
      framework.wittenPlanarSelectionDerivationObtains derivation) :
    framework.toPlanarDiagramExpansionContext
      |>.PlanarSelectionRouteApplicableAt framework.planarDiagramModel := by
  cases derivation
  rcases source with
    ⟨setup, calculation, fixed, nonplanarWitness,
      additionalBoundaryWitness, planar, minimum⟩
  exact
    framework.witten_source_inputs_make_shared_planar_route_applicable
      setup calculation fixed nonplanarWitness additionalBoundaryWitness
        planar minimum

theorem
    witten_source_inputs_realize_source_structural_planar_selection_explanation
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.toPlanarDiagramExpansionContext
      |>.DirectSourceStructuralPlanarSelectionExplanationAt
        framework.planarDiagramModel
          WittenPlanarSelectionDerivation.reviewedLargeNCountingAndPlanarDominance
            framework.wittenPlanarSelectionDerivationObtains := by
  apply
    framework.toPlanarDiagramExpansionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_planar_selection_explanation
        framework.planarDiagramModel
          WittenPlanarSelectionDerivation.reviewedLargeNCountingAndPlanarDominance
            framework.wittenPlanarSelectionDerivationObtains
  · exact
      ⟨setup, calculation, fixed, nonplanarWitness,
        additionalBoundaryWitness, planar, minimum⟩
  · exact
      framework.witten_source_inputs_make_shared_planar_route_applicable
        setup calculation fixed nonplanarWitness additionalBoundaryWitness
          planar minimum

theorem witten_review_route_exhibits_nonvacuous_shared_selection
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      ∀ rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable) :
    framework.planarDiagramModel.NonvacuousPlanarDiagramSelectionAt :=
  framework.toPlanarDiagramExpansionContext
    |>.established_planar_selection_exhibits_nonvacuous_planar_diagram_selection
      (framework.witten_review_route_realizes_shared_planar_selection
        setup calculation fixed nonplanarWitness additionalBoundaryWitness
          planar minimum)

/-
Source: preprint pp. 6-13. Witten reviews the varying `N` family, fixed
rescaled coupling, double-line planar/nonplanar classification, figure-9
nonplanar suppression, and the separate internal-quark-loop correction.
-/
theorem witten_review_route_realizes_shared_large_rank_organization
    (framework : LargeNBaryonFramework T)
    (setup : framework.ReviewedPlanarSetup)
    (calculation : framework.ReviewedPlanarCountingCalculation)
    (fixed :
      forall rank,
        framework.rescaledCouplingAt rank =
          framework.fixedRescaledCoupling)
    (nonplanarWitness : framework.SelectedNonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.SelectedAdditionalBoundaryContributionWitness)
    (planar :
      framework.planarDiagram framework.selectedPlanarDiagram)
    (minimum :
      framework.minimumQuarkLoopsFor
        framework.selectedPlanarDiagram framework.selectedObservable)
    (varies : framework.RankIndexedFamilyVaries)
    (planarity : framework.PlanarityClassification) :
    framework.planarDiagramModel.toLargeRankContext
      |>.FixedCouplingAsymptoticallyOrganizedAt
        framework.fixedRescaledCoupling framework.selectedRegime
          framework.planarDiagramModel.selectedObservableSector := by
  have sharedVaries :
      framework.planarDiagramModel.RankIndexedFamilyVaries :=
    varies
  have sharedPlanarity :
      framework.planarDiagramModel.TopologicalPlanarityClassification :=
    planarity
  exact
    framework.toPlanarDiagramExpansionContext
      |>.established_planar_selection_with_family_and_classification_realizes_large_rank_organization
        (framework.witten_review_route_realizes_shared_planar_selection
          setup calculation fixed nonplanarWitness additionalBoundaryWitness
            planar minimum)
        sharedVaries sharedPlanarity

inductive WittenPlanarTheory where
  | reviewedLargeNQCD
deriving DecidableEq

inductive WittenPlanarWorld where
  | selectedMesonSector
deriving DecidableEq

def toPlanarDiagramInterpretation
    (framework : LargeNBaryonFramework T) :
    PlanarDiagramInterpretation
      WittenPlanarTheory WittenPlanarWorld
        T.GaugeTheory T.Coupling T.Regime T.Observable T.Diagram where
  theoryUsesPlanarDiagramModel := fun theory model =>
    theory = .reviewedLargeNQCD ∧
      model.doubleLineRepresentation model.diagram ∧
        model.verticesNormalizedAtFixedRescaledCoupling model.diagram
  planarDiagramModelRepresentsWorld := fun model world =>
    world = .selectedMesonSector ∧
      model.connectedDiagram model.diagram ∧
        model.observableIn model.selectedObservable model.selectedRegime ∧
          ∀ rank,
            model.contributesTo
              model.diagram (model.rankIndexedTheory rank)
                model.selectedObservable
  theoryClaim := fun _ model claim =>
    framework.toPlanarDiagramExpansionContext
      |>.PlanarDiagramClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toPlanarDiagramExpansionContext
      |>.PlanarDiagramClaimHoldsAt model claim

theorem witten_inputs_realize_selected_planar_diagram_setup
    (framework : LargeNBaryonFramework T)
    (setup :
      framework.toPlanarDiagramExpansionContext
        |>.DoubleLineSetupAt framework.planarDiagramModel)
    (nonplanarWitness :
      framework.planarDiagramModel.NonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.planarDiagramModel.AdditionalBoundaryContributionWitness)
    (planarSetup :
      framework.toPlanarDiagramExpansionContext
        |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.SelectedPlanarDiagramSetupAt framework.planarDiagramModel :=
  ⟨framework.witten_planar_diagram_model_retains_exact_paper_semantics,
    setup, nonplanarWitness, additionalBoundaryWitness, planarSetup⟩

theorem witten_planar_setup_establishes_theory_model_grounding
    (framework : LargeNBaryonFramework T)
    (setup :
      framework.toPlanarDiagramExpansionContext
        |>.DoubleLineSetupAt framework.planarDiagramModel)
    (nonplanarWitness :
      framework.planarDiagramModel.NonplanarContributionWitness)
    (additionalBoundaryWitness :
      framework.planarDiagramModel.AdditionalBoundaryContributionWitness)
    (planarSetup :
      framework.toPlanarDiagramExpansionContext
        |>.PlanarMinimalBoundarySetupAt framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundingAt
        framework.toPlanarDiagramInterpretation
          .reviewedLargeNQCD .selectedMesonSector
            framework.planarDiagramModel := by
  let shared := framework.toPlanarDiagramExpansionContext
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toPlanarDiagramInterpretation
  · exact framework.witten_inputs_realize_selected_planar_diagram_setup
      setup nonplanarWitness additionalBoundaryWitness planarSetup
  · exact ⟨rfl, setup.2.1, setup.2.2.2.1⟩
  · exact ⟨rfl, setup.1, setup.2.2.2.2.1, setup.2.2.2.2.2⟩
  · intro claim conclusion
    exact conclusion
  · intro claim conclusion
    exact conclusion

theorem established_witten_selection_establishes_theory_model_grounding
    (framework : LargeNBaryonFramework T)
    (established :
      framework.toPlanarDiagramExpansionContext
        |>.EstablishedPlanarLargeRankSelectionAt
          framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundingAt
        framework.toPlanarDiagramInterpretation
          .reviewedLargeNQCD .selectedMesonSector
            framework.planarDiagramModel :=
  framework.witten_planar_setup_establishes_theory_model_grounding
    established.1.2.1 established.1.2.2.1
      established.1.2.2.2.1 established.1.2.2.2.2

theorem established_witten_selection_is_theory_model_grounded
    (framework : LargeNBaryonFramework T)
    (established :
      framework.toPlanarDiagramExpansionContext
        |>.EstablishedPlanarLargeRankSelectionAt
          framework.planarDiagramModel) :
    framework.toPlanarDiagramExpansionContext
      |>.TheoryModelGroundedPlanarLargeRankSelectionAt
        framework.toPlanarDiagramInterpretation
          .reviewedLargeNQCD .selectedMesonSector
            framework.planarDiagramModel :=
  framework.toPlanarDiagramExpansionContext
    |>.established_selection_and_grounding_establish_grounded_selection
      established
        (framework
          |>.established_witten_selection_establishes_theory_model_grounding
            established)

theorem grounded_witten_selection_transfers_every_shared_claim
    (framework : LargeNBaryonFramework T)
    (grounded :
      framework.toPlanarDiagramExpansionContext
        |>.TheoryModelGroundedPlanarLargeRankSelectionAt
          framework.toPlanarDiagramInterpretation
            .reviewedLargeNQCD .selectedMesonSector
              framework.planarDiagramModel) :
    ∀ claim : PlanarDiagramClaim,
      (framework.toPlanarDiagramExpansionContext
        |>.toTheoryModelContext framework.toPlanarDiagramInterpretation
        |>.theoryEntails
          (PlanarDiagramExpansionContext.planarDiagramTheoryAt
            WittenPlanarTheory.reviewedLargeNQCD
              framework.planarDiagramModel)
          claim ()) ∧
        (framework.toPlanarDiagramExpansionContext
          |>.toTheoryModelContext framework.toPlanarDiagramInterpretation
          |>.trueIn
            (PlanarDiagramExpansionContext.planarDiagramWorldAt
              WittenPlanarWorld.selectedMesonSector
                framework.planarDiagramModel)
            claim ()) :=
  framework.toPlanarDiagramExpansionContext
    |>.grounded_planar_selection_transfers_all_claims
      framework.toPlanarDiagramInterpretation grounded

namespace Countermodels

structure ReducedLargeNBaryonReadout where
  rankValue : Nat
  bareCouplingSquaredValue : Real
  rescaledCouplingValue : Real
  selectedHandleCountValue : Nat
  selectedQuarkBoundaryCountValue : Nat
  selectedRankExponentValue : Int
  nonplanarRelativeWeightValue : Real
  extraBoundaryRelativeWeightValue : Real
  countingResidualValue : Real
  nonplanarDiagramCountValue : Nat
  suppressedNonplanarDiagramCountValue : Nat
  unclassifiedNonleadingDiagramCountValue : Nat
  suppressedUnclassifiedDiagramCountValue : Nat
  confinementResidualValue : Real
  singleMesonPoleCountValue : Nat
  exactQuarkPairCountValue : Nat
  pairInteractionValue : Real
  totalPairInteractionValue : Real
  baryonMassValue : Real
  baryonMassPerRankValue : Real
  baryonSizeValue : Real
  baryonDensityValue : Real
  hartreeResidualValue : Real
  systematicCorrectionResidualValue : Real
  scatteringPotentialValue : Real
  scatteringKineticValue : Real
  scatteringLimitResidualValue : Real
  pairCreationProbabilityValue : Real
  additionalPairCountValue : Nat
  pairProductionWeightValue : Real
  fixedMomentumTransferValue : Real
  fixedMomentumVelocityChangeValue : Real
  fixedVelocityChangeValue : Real
  fixedVelocityMomentumTransferValue : Real
  mesonCouplingValue : Real
  baryonAnalogyMassValue : Real
  monopoleCouplingValue : Real
  monopoleAnalogyMassValue : Real
  physicalIdentityResidualValue : Real
  qualitativeFeatureCountValue : Nat
  finiteRankErrorBoundValue : Real
  quantitativeErrorValue : Real

namespace ReducedLargeNBaryonReadout

def HasFixedRescaledCouplingAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  2 ≤ readout.rankValue ∧
    0 < readout.bareCouplingSquaredValue ∧
      readout.bareCouplingSquaredValue * (readout.rankValue : Real) =
        readout.rescaledCouplingValue ∧
        readout.rescaledCouplingValue = 1

def HasPlanarCountingAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.HasFixedRescaledCouplingAt ∧
    readout.selectedRankExponentValue =
        2 - 2 * (readout.selectedHandleCountValue : Int) -
          readout.selectedQuarkBoundaryCountValue ∧
      readout.nonplanarRelativeWeightValue *
          (readout.rankValue : Real) ^ 2 = 1 ∧
        readout.extraBoundaryRelativeWeightValue *
            (readout.rankValue : Real) = 1 ∧
          readout.countingResidualValue = 0

def HasPlanarMesonSelectionAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.HasPlanarCountingAt ∧
    readout.selectedHandleCountValue = 0 ∧
      readout.selectedQuarkBoundaryCountValue = 1 ∧
        readout.selectedRankExponentValue = 1

def HasClassifiedNonplanarSuppressionAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 < readout.nonplanarDiagramCountValue ∧
    readout.suppressedNonplanarDiagramCountValue =
      readout.nonplanarDiagramCountValue

def HasCompleteNonleadingClassificationAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.suppressedUnclassifiedDiagramCountValue =
    readout.unclassifiedNonleadingDiagramCountValue

def HasConfiningSingleMesonSectorAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.confinementResidualValue = 0 ∧
    0 < readout.singleMesonPoleCountValue

def HasWeakPairForceAndManyPairsAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  2 ≤ readout.rankValue ∧
    readout.exactQuarkPairCountValue =
        readout.rankValue * (readout.rankValue - 1) / 2 ∧
      readout.pairInteractionValue * (readout.rankValue : Real) = 1 ∧
        readout.totalPairInteractionValue =
          (readout.exactQuarkPairCountValue : Real) *
            readout.pairInteractionValue

def HasWeakTotalBaryonInteractionAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.totalPairInteractionValue < 1

def HasOrderRankBaryonMassAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 < readout.baryonMassPerRankValue ∧
    readout.baryonMassValue =
      (readout.rankValue : Real) * readout.baryonMassPerRankValue

def HasControlledHartreeLimitAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 < readout.baryonSizeValue ∧
    readout.baryonDensityValue = (readout.rankValue : Real) ∧
      readout.hartreeResidualValue = 0 ∧
        readout.systematicCorrectionResidualValue = 0

def HasSmoothBaryonScatteringAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.scatteringPotentialValue = (readout.rankValue : Real) ∧
    readout.scatteringKineticValue = (readout.rankValue : Real) ∧
      readout.scatteringLimitResidualValue = 0

def HasSuppressedPairProductionAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 < readout.pairCreationProbabilityValue ∧
    readout.pairCreationProbabilityValue < 1 ∧
      readout.additionalPairCountValue = readout.rankValue - 1 ∧
        readout.pairProductionWeightValue =
          readout.pairCreationProbabilityValue ^
            readout.additionalPairCountValue

def HasUnsuppressedPairProductionAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  1 / 2 < readout.pairProductionWeightValue

def HasFixedMomentumTransferAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.fixedMomentumTransferValue = 1 ∧
    readout.fixedMomentumVelocityChangeValue * readout.baryonMassValue =
      readout.fixedMomentumTransferValue

def HasFixedVelocityTransferAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.fixedVelocityChangeValue = 1 ∧
    readout.fixedVelocityMomentumTransferValue =
      readout.baryonMassValue * readout.fixedVelocityChangeValue

def HasBaryonMonopoleStructuralAnalogyAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.mesonCouplingValue * (readout.rankValue : Real) = 1 ∧
    readout.baryonAnalogyMassValue * readout.mesonCouplingValue = 1 ∧
      readout.monopoleAnalogyMassValue * readout.monopoleCouplingValue = 1

def HasPhysicalBaryonMonopoleIdentityAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  readout.physicalIdentityResidualValue = 0

def HasQualitativeLargeRankSuccessAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 < readout.qualitativeFeatureCountValue

def HasFiniteRankQuantitativeControlAt
    (readout : ReducedLargeNBaryonReadout) : Prop :=
  0 ≤ readout.finiteRankErrorBoundValue ∧
    |readout.quantitativeErrorValue| ≤ readout.finiteRankErrorBoundValue

end ReducedLargeNBaryonReadout

open ReducedLargeNBaryonReadout

noncomputable def boundaryReducedLargeNBaryonReadout :
    ReducedLargeNBaryonReadout where
  rankValue := 4
  bareCouplingSquaredValue := 1 / 4
  rescaledCouplingValue := 1
  selectedHandleCountValue := 0
  selectedQuarkBoundaryCountValue := 1
  selectedRankExponentValue := 1
  nonplanarRelativeWeightValue := 1 / 16
  extraBoundaryRelativeWeightValue := 1 / 4
  countingResidualValue := 0
  nonplanarDiagramCountValue := 1
  suppressedNonplanarDiagramCountValue := 1
  unclassifiedNonleadingDiagramCountValue := 1
  suppressedUnclassifiedDiagramCountValue := 0
  confinementResidualValue := 1
  singleMesonPoleCountValue := 0
  exactQuarkPairCountValue := 6
  pairInteractionValue := 1 / 4
  totalPairInteractionValue := 3 / 2
  baryonMassValue := 8
  baryonMassPerRankValue := 2
  baryonSizeValue := 1
  baryonDensityValue := 4
  hartreeResidualValue := 1
  systematicCorrectionResidualValue := 1
  scatteringPotentialValue := 4
  scatteringKineticValue := 4
  scatteringLimitResidualValue := 0
  pairCreationProbabilityValue := 1 / 2
  additionalPairCountValue := 3
  pairProductionWeightValue := 1 / 8
  fixedMomentumTransferValue := 1
  fixedMomentumVelocityChangeValue := 1 / 8
  fixedVelocityChangeValue := 1
  fixedVelocityMomentumTransferValue := 8
  mesonCouplingValue := 1 / 4
  baryonAnalogyMassValue := 4
  monopoleCouplingValue := 1 / 4
  monopoleAnalogyMassValue := 4
  physicalIdentityResidualValue := 1
  qualitativeFeatureCountValue := 3
  finiteRankErrorBoundValue := 1 / 10
  quantitativeErrorValue := 1 / 3

noncomputable def fixedCouplingWithoutPlanarCounting :
    ReducedLargeNBaryonReadout :=
  { boundaryReducedLargeNBaryonReadout with countingResidualValue := 1 }

theorem named_nonplanar_suppression_without_classification_does_not_cover_every_nonleading_diagram :
    boundaryReducedLargeNBaryonReadout.HasClassifiedNonplanarSuppressionAt ∧
      0 < boundaryReducedLargeNBaryonReadout.unclassifiedNonleadingDiagramCountValue ∧
        ¬boundaryReducedLargeNBaryonReadout.HasCompleteNonleadingClassificationAt := by
  norm_num [HasClassifiedNonplanarSuppressionAt,
    HasCompleteNonleadingClassificationAt,
    boundaryReducedLargeNBaryonReadout]

theorem fixed_coupling_does_not_supply_planar_counting :
    fixedCouplingWithoutPlanarCounting.HasFixedRescaledCouplingAt ∧
      ¬fixedCouplingWithoutPlanarCounting.HasPlanarCountingAt := by
  norm_num [HasFixedRescaledCouplingAt, HasPlanarCountingAt,
    fixedCouplingWithoutPlanarCounting, boundaryReducedLargeNBaryonReadout]

theorem planarity_without_confinement_does_not_supply_single_mesons :
    boundaryReducedLargeNBaryonReadout.HasPlanarMesonSelectionAt ∧
      ¬boundaryReducedLargeNBaryonReadout.HasConfiningSingleMesonSectorAt := by
  norm_num [HasPlanarMesonSelectionAt, HasPlanarCountingAt,
    HasFixedRescaledCouplingAt, HasConfiningSingleMesonSectorAt,
    boundaryReducedLargeNBaryonReadout]

theorem weak_pair_force_does_not_make_total_baryon_interaction_weak :
    boundaryReducedLargeNBaryonReadout.HasWeakPairForceAndManyPairsAt ∧
      ¬boundaryReducedLargeNBaryonReadout.HasWeakTotalBaryonInteractionAt := by
  norm_num [HasWeakPairForceAndManyPairsAt,
    HasWeakTotalBaryonInteractionAt, boundaryReducedLargeNBaryonReadout]

structure ReducedPrintedLeadingMassBalanceModel where
  rank : ℕ
  quarkCount : ℕ
  quarkMass : ℝ
  kinetic : ℝ
  potential : ℝ
  exactPairs : ℕ
  leadingPairs : ℝ
  pairEnergy : ℝ
  totalPotential : ℝ
  baryonMass : ℝ

def hasNamedBaryonCountingCalculation
    (model : ReducedPrintedLeadingMassBalanceModel) : Prop :=
  2 ≤ model.rank ∧
    model.quarkCount = model.rank ∧
      model.exactPairs =
        model.quarkCount * (model.quarkCount - 1) / 2 ∧
        model.leadingPairs = (model.rank : ℝ) ^ 2 / 2 ∧
          model.pairEnergy = model.potential / (model.rank : ℝ) ∧
            model.totalPotential = model.leadingPairs * model.pairEnergy

def realizesPrintedLeadingMassBalance
    (model : ReducedPrintedLeadingMassBalanceModel) : Prop :=
  2 ≤ model.rank ∧
    model.quarkCount = model.rank ∧
      model.exactPairs =
        model.quarkCount * (model.quarkCount - 1) / 2 ∧
        model.leadingPairs = (model.rank : ℝ) ^ 2 / 2 ∧
          model.pairEnergy = model.potential / (model.rank : ℝ) ∧
            model.totalPotential = model.leadingPairs * model.pairEnergy ∧
              model.baryonMass =
                (model.rank : ℝ) * model.quarkMass +
                  (model.rank : ℝ) * model.kinetic +
                    model.totalPotential ∧
                model.baryonMass =
                  (model.rank : ℝ) *
                    (model.quarkMass + model.kinetic +
                      model.potential / 2)

def wrongPrintedLeadingMassBalanceModel :
    ReducedPrintedLeadingMassBalanceModel :=
  {
    rank := 2
    quarkCount := 2
    quarkMass := 1
    kinetic := 1
    potential := 2
    exactPairs := 1
    leadingPairs := 2
    pairEnergy := 1
    totalPotential := 2
    baryonMass := 0
  }

theorem named_baryon_counting_does_not_supply_printed_leading_mass_balance :
    hasNamedBaryonCountingCalculation
        wrongPrintedLeadingMassBalanceModel ∧
      ¬realizesPrintedLeadingMassBalance
        wrongPrintedLeadingMassBalanceModel := by
  norm_num [hasNamedBaryonCountingCalculation,
    realizesPrintedLeadingMassBalance,
    wrongPrintedLeadingMassBalanceModel]
  rfl

theorem order_rank_mass_does_not_by_itself_supply_hartree_exactness :
    boundaryReducedLargeNBaryonReadout.HasOrderRankBaryonMassAt ∧
      ¬boundaryReducedLargeNBaryonReadout.HasControlledHartreeLimitAt := by
  norm_num [HasOrderRankBaryonMassAt, HasControlledHartreeLimitAt,
    boundaryReducedLargeNBaryonReadout]

structure ReducedPrintedStaticHartreeModel where
  rank : ℕ
  quarkMass : ℝ
  couplingSquared : ℝ
  positionCount : ℕ
  manyBodyValue : ℝ
  productValue : ℝ
  normSquaredIntegral : ℝ
  oneBodyValue : ℝ
  laplacianValue : ℝ
  potentialIntegral : ℝ
  energyPerQuark : ℝ

def hasNamedHartreeCalculation
    (model : ReducedPrintedStaticHartreeModel) : Prop :=
  2 ≤ model.rank ∧
    0 < model.quarkMass ∧
      0 < model.couplingSquared ∧
        model.positionCount = model.rank ∧
          model.manyBodyValue = model.productValue ∧
            model.normSquaredIntegral = 1

def realizesPrintedStaticHartreeFormula
    (model : ReducedPrintedStaticHartreeModel) : Prop :=
  2 ≤ model.rank ∧
    0 < model.quarkMass ∧
      0 < model.couplingSquared ∧
        model.positionCount = model.rank ∧
          model.manyBodyValue = model.productValue ∧
            model.normSquaredIntegral = 1 ∧
              -(1 / (2 * model.quarkMass)) * model.laplacianValue -
                  model.couplingSquared * model.oneBodyValue *
                    model.potentialIntegral =
                model.energyPerQuark * model.oneBodyValue

def wrongPrintedStaticHartreeModel :
    ReducedPrintedStaticHartreeModel :=
  {
    rank := 2
    quarkMass := 1
    couplingSquared := 1
    positionCount := 2
    manyBodyValue := 1
    productValue := 1
    normSquaredIntegral := 1
    oneBodyValue := 1
    laplacianValue := 0
    potentialIntegral := 1
    energyPerQuark := 0
  }

theorem named_hartree_calculation_does_not_supply_printed_static_formula :
    hasNamedHartreeCalculation wrongPrintedStaticHartreeModel ∧
      ¬realizesPrintedStaticHartreeFormula
        wrongPrintedStaticHartreeModel := by
  norm_num [hasNamedHartreeCalculation,
    realizesPrintedStaticHartreeFormula,
    wrongPrintedStaticHartreeModel]

theorem smooth_scattering_does_not_imply_pair_production_is_unsuppressed :
    boundaryReducedLargeNBaryonReadout.HasSmoothBaryonScatteringAt ∧
      boundaryReducedLargeNBaryonReadout.HasSuppressedPairProductionAt ∧
        ¬boundaryReducedLargeNBaryonReadout.HasUnsuppressedPairProductionAt := by
  norm_num [HasSmoothBaryonScatteringAt, HasSuppressedPairProductionAt,
    HasUnsuppressedPairProductionAt, boundaryReducedLargeNBaryonReadout]

theorem fixed_momentum_and_fixed_velocity_limits_are_not_interchangeable :
    boundaryReducedLargeNBaryonReadout.HasFixedMomentumTransferAt ∧
      boundaryReducedLargeNBaryonReadout.HasFixedVelocityTransferAt ∧
        boundaryReducedLargeNBaryonReadout.fixedMomentumTransferValue ≠
            boundaryReducedLargeNBaryonReadout.fixedVelocityMomentumTransferValue ∧
          boundaryReducedLargeNBaryonReadout.fixedMomentumVelocityChangeValue ≠
            boundaryReducedLargeNBaryonReadout.fixedVelocityChangeValue := by
  norm_num [HasFixedMomentumTransferAt, HasFixedVelocityTransferAt,
    boundaryReducedLargeNBaryonReadout]

theorem structural_analogy_does_not_establish_physical_identity :
    boundaryReducedLargeNBaryonReadout.HasBaryonMonopoleStructuralAnalogyAt ∧
      ¬boundaryReducedLargeNBaryonReadout.HasPhysicalBaryonMonopoleIdentityAt := by
  norm_num [HasBaryonMonopoleStructuralAnalogyAt,
    HasPhysicalBaryonMonopoleIdentityAt,
    boundaryReducedLargeNBaryonReadout]
  rfl

theorem qualitative_large_rank_success_does_not_supply_finite_rank_control :
    boundaryReducedLargeNBaryonReadout.HasQualitativeLargeRankSuccessAt ∧
      ¬boundaryReducedLargeNBaryonReadout.HasFiniteRankQuantitativeControlAt := by
  norm_num [HasQualitativeLargeRankSuccessAt,
    HasFiniteRankQuantitativeControlAt,
    boundaryReducedLargeNBaryonReadout]

end Countermodels

end LargeNBaryonFramework

end PhysicsLogic.Papers.WittenBaryons1979
