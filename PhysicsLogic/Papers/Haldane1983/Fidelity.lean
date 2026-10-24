import PhysicsLogic.Papers.Haldane1983.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Haldane1983

All original source claims preserve the spherical-monopole and lowest-Landau formulas, parent flux/filling and fixed-field quasihole charge formulas, the hierarchy construction, independently required child-state gap, finite-sphere versus thermodynamic limits, and fractional charge versus Hall plateau.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1983

open PhysicsLogic.Logic

namespace Fidelity

open HierarchyFramework.Countermodels

def gappedFluidDependencySteps : List StepId :=
  [.deriveGappedFluid, .stateParentFluid, .assumeParentGap, .stateGapPrinciple]

def sphereFormulaDependencySteps : List StepId :=
  [.retainSphereFormula, .stateSphereSetup, .supplySphereCalculation]

def sphereConclusionDependencySteps : List StepId :=
  [.deriveSphereConclusion, .stateSphereSetup, .supplySphereCalculation]

def parentFormulaDependencySteps : List StepId :=
  [.retainParentFormula, .stateParentSetup]

def parentConclusionDependencySteps : List StepId :=
  [.deriveParentConclusion, .deriveSphereConclusion, .stateSphereSetup,
   .supplySphereCalculation, .stateParentSetup, .supplyParentCalculation, .stateFiniteEvidence]

def chargeFormulaDependencySteps : List StepId :=
  [.retainChargeFormula, .deriveParentConclusion, .deriveSphereConclusion, .stateSphereSetup,
   .supplySphereCalculation, .stateParentSetup, .supplyParentCalculation,
   .stateFiniteEvidence, .stateExcitationSetup, .supplyChargeCalculation]

def excitationConclusionDependencySteps : List StepId :=
  [.deriveExcitationConclusion, .deriveParentConclusion, .deriveSphereConclusion,
   .stateSphereSetup, .supplySphereCalculation, .stateParentSetup, .supplyParentCalculation,
   .stateFiniteEvidence, .stateExcitationSetup, .supplyExcitationCalculation,
   .supplyChargeCalculation]

def sharedChargeDependencySteps : List StepId :=
  [.establishSharedCharge, .deriveExcitationConclusion, .deriveParentConclusion,
   .deriveSphereConclusion, .stateSphereSetup, .supplySphereCalculation, .stateParentSetup,
   .supplyParentCalculation, .stateFiniteEvidence, .stateExcitationSetup,
   .supplyExcitationCalculation, .supplyChargeCalculation, .supplySharedChargeInputs]

def hierarchyConclusionDependencySteps : List StepId :=
  [.deriveHierarchyConclusion, .deriveGappedFluid, .stateParentFluid, .assumeParentGap,
   .stateGapPrinciple, .deriveExcitationConclusion, .deriveParentConclusion,
   .deriveSphereConclusion, .stateSphereSetup, .supplySphereCalculation, .stateParentSetup,
   .supplyParentCalculation, .stateFiniteEvidence, .stateExcitationSetup,
   .supplyExcitationCalculation, .supplyChargeCalculation, .stateHierarchyParent,
   .supplyManifoldCalculation, .assumeWeakExcitationInteraction,
   .supplyEvenExponentCalculation, .supplyHierarchyCalculation]

def observableConclusionDependencySteps : List StepId :=
  [.deriveObservableConclusion, .deriveHierarchyConclusion, .deriveGappedFluid,
   .stateParentFluid, .assumeParentGap, .stateGapPrinciple, .deriveExcitationConclusion,
   .deriveParentConclusion, .deriveSphereConclusion, .stateSphereSetup,
   .supplySphereCalculation, .stateParentSetup, .supplyParentCalculation,
   .stateFiniteEvidence, .stateExcitationSetup, .supplyExcitationCalculation,
   .supplyChargeCalculation, .stateHierarchyParent, .supplyManifoldCalculation,
   .assumeWeakExcitationInteraction, .supplyEvenExponentCalculation,
   .supplyHierarchyCalculation, .supplyObservableCalculation, .stateObservedAnomalies]

def scopeConclusionDependencySteps : List StepId :=
  [.retainOpenExistenceProblem, .stateExistenceScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .scope, expectedSteps := [.stateOpeningScope] },
   { claim := .fluid, expectedSteps := [.stateParentFluid] },
   { claim := .gap, expectedSteps := [.assumeParentGap] },
   { claim := .gapPrinciple, expectedSteps := [.stateGapPrinciple] },
   { claim := .gappedFluid, expectedSteps := gappedFluidDependencySteps },
   { claim := .sphereSetup, expectedSteps := [.stateSphereSetup] },
   { claim := .sphereCalculation, expectedSteps := [.supplySphereCalculation] },
   { claim := .sphereFormula, expectedSteps := sphereFormulaDependencySteps },
   { claim := .sphereConclusion, expectedSteps := sphereConclusionDependencySteps },
   { claim := .parentSetup, expectedSteps := [.stateParentSetup] },
   { claim := .parentFormula, expectedSteps := parentFormulaDependencySteps },
   { claim := .parentCalculation, expectedSteps := [.supplyParentCalculation] },
   { claim := .finiteEvidence, expectedSteps := [.stateFiniteEvidence] },
   { claim := .parentConclusion, expectedSteps := parentConclusionDependencySteps },
   { claim := .excitationSetup, expectedSteps := [.stateExcitationSetup] },
   { claim := .excitationCalculation, expectedSteps := [.supplyExcitationCalculation] },
   { claim := .chargeCalculation, expectedSteps := [.supplyChargeCalculation] },
   { claim := .chargeFormula, expectedSteps := chargeFormulaDependencySteps },
   { claim := .excitationConclusion, expectedSteps := excitationConclusionDependencySteps },
   { claim := .sharedChargeInputs, expectedSteps := [.supplySharedChargeInputs] },
   { claim := .sharedCharge, expectedSteps := sharedChargeDependencySteps },
   { claim := .hierarchyParent, expectedSteps := [.stateHierarchyParent] },
   { claim := .manifoldCalculation, expectedSteps := [.supplyManifoldCalculation] },
   { claim := .weakInteraction, expectedSteps := [.assumeWeakExcitationInteraction] },
   { claim := .evenExponent, expectedSteps := [.supplyEvenExponentCalculation] },
   { claim := .hierarchyCalculation, expectedSteps := [.supplyHierarchyCalculation] },
   { claim := .hierarchyConclusion, expectedSteps := hierarchyConclusionDependencySteps },
   { claim := .observableCalculation, expectedSteps := [.supplyObservableCalculation] },
   { claim := .anomalies, expectedSteps := [.stateObservedAnomalies] },
   { claim := .observableConclusion, expectedSteps := observableConclusionDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateExistenceScope] },
   { claim := .scopeConclusion, expectedSteps := scopeConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .scope,
     expectedStatuses := [.paperDerivation] },
   { claim := .fluid,
     expectedStatuses := [.paperDerivation] },
   { claim := .gap,
     expectedStatuses := [.authorExpectation] },
   { claim := .gapPrinciple,
     expectedStatuses := [.paperDerivation] },
   { claim := .gappedFluid,
     expectedStatuses := [.paperDerivation, .authorExpectation] },
   { claim := .sphereSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .sphereCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .sphereFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .sphereConclusion,
     expectedStatuses := [.paperDerivation] },
   { claim := .parentSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .parentFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .parentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .finiteEvidence,
     expectedStatuses := [.importedResult] },
   { claim := .parentConclusion,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .excitationSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .excitationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chargeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chargeFormula,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .excitationConclusion,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .sharedChargeInputs,
     expectedStatuses := [.paperDerivation] },
   { claim := .sharedCharge,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .hierarchyParent,
     expectedStatuses := [.authorExpectation] },
   { claim := .manifoldCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .weakInteraction,
     expectedStatuses := [.controlledApproximation] },
   { claim := .evenExponent,
     expectedStatuses := [.paperDerivation] },
   { claim := .hierarchyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .hierarchyConclusion,
     expectedStatuses := [.paperDerivation, .authorExpectation, .importedResult, .controlledApproximation] },
   { claim := .observableCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .anomalies,
     expectedStatuses := [.importedResult] },
   { claim := .observableConclusion,
     expectedStatuses := [.paperDerivation, .authorExpectation, .importedResult, .controlledApproximation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeConclusion,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .gappedFluid, expectedRoutes := [] },
   { route := .sphericalGeometry, expectedRoutes := [] },
   { route := .parentState, expectedRoutes := [.sphericalGeometry] },
   { route := .excitationsAndCharge, expectedRoutes := [.parentState] },
   { route := .hierarchyConstruction, expectedRoutes := [.gappedFluid, .excitationsAndCharge] },
   { route := .hierarchyObservables, expectedRoutes := [.hierarchyConstruction] },
   { route := .existenceScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedSphericalMonopoleNotPrintedFormulas
  | namedParentFillingNotPrintedFormulas
  | namedFixedFieldChargeNotPrintedFormulas
  | hierarchyConstructionNotChildStateExistence
  | finiteSphereHomogeneityNotThermodynamicGap
  | fractionalChargeNotHallPlateau
  | positiveSphereRadiusNotRadialMonopoleField
  | radialMonopoleFieldNotDiracTotalFlux
  | diracTotalFluxNotLowestLandauDegeneracy
  | lowestLandauDegeneracyNotMagneticLength
  | lowestLandauEnergyNotCyclotronFrequency
  | oddParentExponentNotFiniteSphereFlux
  | finiteParentFluxNotFiniteFilling
  | finiteParentFluxNotThermodynamicFilling
  | finiteSphereFillingNotThermodynamicParentLimit
  | holeFluxShiftNotParticleFluxShift
  | excitationFluxShiftsNotOppositeAngularShifts
  | fixedFieldHoleCountNotHoleDegeneracy
  | fractionalHoleChargeNotOppositeParticleCharge
  | oddHierarchyParentNotEvenBosonicChild
  | evenBosonicChildNotPositiveHierarchyFilling
  | twoSeventhsBranchNotTwoFifthsBranch
  | positiveFiniteChildFillingNotTwoSevenths
  | negativeFiniteChildFillingNotTwoFifths
  | oddHierarchyDenominatorNotFractionalCharge
  | positiveHierarchyChargeNotHallResistance
  | positiveHierarchyChargeNotNegativeBranchCharge
  | positiveHierarchyFluxNotNegativeBranchFlux
  | positiveHallResistanceNotNegativeBranchResistance
  | positiveParentGapNotPositiveChildGap
  | weakExcitationInteractionNotPositiveChildGap
  | completePrintedHierarchyNotPositiveChildGap
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedSphericalMonopoleNotPrintedFormulas =>
      PaperFidelity.Separates
        (SphericalMonopoleFormulaReadout.Countermodels.NamedSphericalMonopoleOutputsAt SphericalMonopoleFormulaReadout.Countermodels.wrongNamedOutputs)
        SphericalMonopoleFormulaReadout.Countermodels.wrongNamedOutputs.SphericalMonopoleAndLowestLandauFormulaAt
  | .namedParentFillingNotPrintedFormulas =>
      PaperFidelity.Separates
        (ParentFluxFillingFormulaReadout.Countermodels.NamedParentFillingOutputsAt ParentFluxFillingFormulaReadout.Countermodels.wrongNamedOutputs)
        ParentFluxFillingFormulaReadout.Countermodels.wrongNamedOutputs.ParentFluxAndFillingFormulaAt
  | .namedFixedFieldChargeNotPrintedFormulas =>
      PaperFidelity.Separates
        (FixedFieldChargeFormulaReadout.Countermodels.NamedFixedFieldChargeOutputsAt FixedFieldChargeFormulaReadout.Countermodels.wrongNamedOutputs)
        FixedFieldChargeFormulaReadout.Countermodels.wrongNamedOutputs.ExcitationAndFixedFieldChargeFormulaAt
  | .hierarchyConstructionNotChildStateExistence =>
      PaperFidelity.Separates
        (HasConstructibleHierarchyAt hierarchyConstructionWithoutChildGap)
        (HasChildFluidForInteractionAt hierarchyConstructionWithoutChildGap)
  | .finiteSphereHomogeneityNotThermodynamicGap =>
      PaperFidelity.Separates
        (HasHomogeneousFiniteSphereStateAt homogeneousFiniteSphereWithoutThermodynamicGap)
        (HasGappedThermodynamicFluidAt homogeneousFiniteSphereWithoutThermodynamicGap)
  | .fractionalChargeNotHallPlateau =>
      PaperFidelity.Separates
        (HasFractionalChargeAt fractionalChargeWithoutPlateau)
        (HasHallPlateauAt fractionalChargeWithoutPlateau)
  | .positiveSphereRadiusNotRadialMonopoleField =>
      PaperFidelity.Separates
        (HasPositiveSphereRadiusAt positiveRadiusWithoutPrintedField)
        (HasPrintedRadialMonopoleFieldAt positiveRadiusWithoutPrintedField)
  | .radialMonopoleFieldNotDiracTotalFlux =>
      PaperFidelity.Separates
        (HasPrintedRadialMonopoleFieldAt printedRadialFieldWithoutDiracTotalFlux)
        (HasPrintedDiracTotalFluxAt printedRadialFieldWithoutDiracTotalFlux)
  | .diracTotalFluxNotLowestLandauDegeneracy =>
      PaperFidelity.Separates
        (HasPrintedDiracTotalFluxAt diracTotalFluxWithoutLowestLandauDegeneracy)
        (HasPrintedLowestLandauDegeneracyAt
          diracTotalFluxWithoutLowestLandauDegeneracy)
  | .lowestLandauDegeneracyNotMagneticLength =>
      PaperFidelity.Separates
        (HasPrintedLowestLandauDegeneracyAt
          lowestLandauDegeneracyWithoutMagneticLength)
        (HasPrintedMagneticLengthAt
          lowestLandauDegeneracyWithoutMagneticLength)
  | .lowestLandauEnergyNotCyclotronFrequency =>
      PaperFidelity.Separates
        (HasPrintedLowestLandauEnergyAt
          lowestLandauEnergyWithoutCyclotronFrequency)
        (HasPrintedCyclotronFrequencyAt
          lowestLandauEnergyWithoutCyclotronFrequency)
  | .oddParentExponentNotFiniteSphereFlux =>
      PaperFidelity.Separates
        (HasOddParentExponentAt oddParentExponentWithoutPrintedFlux)
        (HasPrintedFiniteParentFluxAt oddParentExponentWithoutPrintedFlux)
  | .finiteParentFluxNotFiniteFilling =>
      PaperFidelity.Separates
        (HasPrintedFiniteParentFluxAt finiteParentFluxWithoutFiniteFilling)
        (HasPrintedFiniteParentFillingAt finiteParentFluxWithoutFiniteFilling)
  | .finiteParentFluxNotThermodynamicFilling =>
      PaperFidelity.Separates
        (HasPrintedFiniteParentFluxAt
          finiteParentFluxWithoutThermodynamicFilling)
        (HasPrintedThermodynamicParentFillingAt
          finiteParentFluxWithoutThermodynamicFilling)
  | .finiteSphereFillingNotThermodynamicParentLimit =>
      PaperFidelity.Separates
        (HasPrintedFiniteParentFillingAt
          ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling)
        (HasFiniteAndThermodynamicParentFillingAgreementAt
          ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling)
  | .holeFluxShiftNotParticleFluxShift =>
      PaperFidelity.Separates
        (HasPrintedHoleFluxShiftAt holeFluxShiftWithoutParticleFluxShift)
        (HasPrintedParticleFluxShiftAt holeFluxShiftWithoutParticleFluxShift)
  | .excitationFluxShiftsNotOppositeAngularShifts =>
      PaperFidelity.Separates
        (HasPrintedHoleFluxShiftAt fluxShiftsWithoutOppositeAngularShifts ∧
          HasPrintedParticleFluxShiftAt fluxShiftsWithoutOppositeAngularShifts)
        (HasOppositeExcitationAngularShiftsAt
          fluxShiftsWithoutOppositeAngularShifts)
  | .fixedFieldHoleCountNotHoleDegeneracy =>
      PaperFidelity.Separates
        (HasPrintedFixedFieldHoleCountAt
          fixedFieldHoleCountWithoutHoleDegeneracy)
        (HasPrintedHoleDegeneracyAt fixedFieldHoleCountWithoutHoleDegeneracy)
  | .fractionalHoleChargeNotOppositeParticleCharge =>
      PaperFidelity.Separates
        (HasPrintedHoleChargeAt
          fractionalHoleChargeWithoutOppositeParticleCharge)
        (HasOppositeParticleChargeAt
          fractionalHoleChargeWithoutOppositeParticleCharge)
  | .oddHierarchyParentNotEvenBosonicChild =>
      PaperFidelity.Separates
        (HasOddHierarchyParentExponentAt
          oddHierarchyParentWithoutEvenBosonicChild)
        (HasEvenBosonicHierarchyExponentAt
          oddHierarchyParentWithoutEvenBosonicChild)
  | .evenBosonicChildNotPositiveHierarchyFilling =>
      PaperFidelity.Separates
        (HasEvenBosonicHierarchyExponentAt
          evenBosonicChildWithoutPositiveHierarchyFilling)
        (HasPrintedPositiveHierarchyFillingAt
          evenBosonicChildWithoutPositiveHierarchyFilling)
  | .twoSeventhsBranchNotTwoFifthsBranch =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyFillingAt
          positiveHierarchyFillingWithoutNegativeBranch)
        (HasPrintedNegativeHierarchyFillingAt
          positiveHierarchyFillingWithoutNegativeBranch)
  | .positiveFiniteChildFillingNotTwoSevenths =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyFillingAt
          ContinuedFractionHierarchyReadout.physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren)
        (HasPositiveFiniteAndThermodynamicChildAgreementAt
          ContinuedFractionHierarchyReadout.physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren)
  | .negativeFiniteChildFillingNotTwoFifths =>
      PaperFidelity.Separates
        (HasPrintedNegativeHierarchyFillingAt
          ContinuedFractionHierarchyReadout.physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren)
        (HasNegativeFiniteAndThermodynamicChildAgreementAt
          ContinuedFractionHierarchyReadout.physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren)
  | .oddHierarchyDenominatorNotFractionalCharge =>
      PaperFidelity.Separates
        (HasOddPositiveHierarchyDenominatorAt
          oddHierarchyDenominatorWithoutFractionalCharge)
        (HasPrintedPositiveHierarchyChargeAt
          oddHierarchyDenominatorWithoutFractionalCharge)
  | .positiveHierarchyChargeNotHallResistance =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyChargeAt
          positiveHierarchyChargeWithoutHallResistance)
        (HasPrintedPositiveHierarchyHallResistanceAt
          positiveHierarchyChargeWithoutHallResistance)
  | .positiveHierarchyChargeNotNegativeBranchCharge =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyChargeAt
          positiveHierarchyChargeWithoutNegativeCharge)
        (HasPrintedNegativeHierarchyChargeAt
          positiveHierarchyChargeWithoutNegativeCharge)
  | .positiveHierarchyFluxNotNegativeBranchFlux =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyFluxAt
          positiveHierarchyFluxWithoutNegativeFlux)
        (HasPrintedNegativeHierarchyFluxAt
          positiveHierarchyFluxWithoutNegativeFlux)
  | .positiveHallResistanceNotNegativeBranchResistance =>
      PaperFidelity.Separates
        (HasPrintedPositiveHierarchyHallResistanceAt
          positiveHallResistanceWithoutNegativeHallResistance)
        (HasPrintedNegativeHierarchyHallResistanceAt
          positiveHallResistanceWithoutNegativeHallResistance)
  | .positiveParentGapNotPositiveChildGap =>
      PaperFidelity.Separates
        (HasPositiveParentGapAt printedHierarchyWithoutChildGap)
        (HasPositiveChildGapAt printedHierarchyWithoutChildGap)
  | .weakExcitationInteractionNotPositiveChildGap =>
      PaperFidelity.Separates
        (HasWeakExcitationInteractionAt printedHierarchyWithoutChildGap)
        (HasPositiveChildGapAt printedHierarchyWithoutChildGap)
  | .completePrintedHierarchyNotPositiveChildGap =>
      PaperFidelity.Separates
        (printedHierarchyWithoutChildGap
          |>.RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence)
        (HasPositiveChildGapAt printedHierarchyWithoutChildGap)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedSphericalMonopoleNotPrintedFormulas =>
      exact SphericalMonopoleFormulaReadout.Countermodels.named_spherical_monopole_outputs_do_not_supply_source_formulas
  | namedParentFillingNotPrintedFormulas =>
      exact ParentFluxFillingFormulaReadout.Countermodels.named_parent_filling_outputs_do_not_supply_source_formulas
  | namedFixedFieldChargeNotPrintedFormulas =>
      exact FixedFieldChargeFormulaReadout.Countermodels.named_fixed_field_charge_outputs_do_not_supply_source_formulas
  | hierarchyConstructionNotChildStateExistence =>
      exact a_hierarchy_construction_does_not_establish_state_existence
  | finiteSphereHomogeneityNotThermodynamicGap =>
      exact finite_sphere_homogeneity_does_not_establish_a_thermodynamic_gap
  | fractionalChargeNotHallPlateau =>
      exact fractional_charge_alone_does_not_establish_a_hall_plateau
  | positiveSphereRadiusNotRadialMonopoleField =>
      exact positive_sphere_radius_does_not_fix_the_radial_monopole_field
  | radialMonopoleFieldNotDiracTotalFlux =>
      exact the_radial_monopole_field_does_not_fix_the_dirac_total_flux
  | diracTotalFluxNotLowestLandauDegeneracy =>
      exact dirac_flux_count_does_not_fix_the_lowest_landau_degeneracy
  | lowestLandauDegeneracyNotMagneticLength =>
      exact lowest_landau_degeneracy_does_not_fix_the_magnetic_length
  | lowestLandauEnergyNotCyclotronFrequency =>
      exact lowest_landau_energy_does_not_fix_the_cyclotron_frequency
  | oddParentExponentNotFiniteSphereFlux =>
      exact an_odd_parent_exponent_does_not_fix_the_finite_sphere_flux
  | finiteParentFluxNotFiniteFilling =>
      exact finite_parent_flux_does_not_fix_the_finite_sphere_filling
  | finiteParentFluxNotThermodynamicFilling =>
      exact finite_parent_flux_does_not_fix_the_thermodynamic_parent_filling
  | finiteSphereFillingNotThermodynamicParentLimit =>
      exact finite_sphere_filling_does_not_equal_the_thermodynamic_parent_limit
  | holeFluxShiftNotParticleFluxShift =>
      exact the_hole_flux_shift_does_not_fix_the_opposite_particle_flux_shift
  | excitationFluxShiftsNotOppositeAngularShifts =>
      exact excitation_flux_shifts_do_not_fix_opposite_angular_momentum_shifts
  | fixedFieldHoleCountNotHoleDegeneracy =>
      exact fixed_field_hole_count_does_not_fix_the_one_hole_degeneracy
  | fractionalHoleChargeNotOppositeParticleCharge =>
      exact fractional_hole_charge_does_not_fix_the_opposite_particle_charge
  | oddHierarchyParentNotEvenBosonicChild =>
      exact an_odd_hierarchy_parent_does_not_force_an_even_bosonic_child
  | evenBosonicChildNotPositiveHierarchyFilling =>
      exact an_even_bosonic_child_does_not_fix_the_positive_hierarchy_filling
  | twoSeventhsBranchNotTwoFifthsBranch =>
      exact the_two_sevenths_branch_does_not_determine_the_two_fifths_branch
  | positiveFiniteChildFillingNotTwoSevenths =>
      exact positive_child_finite_filling_does_not_equal_two_sevenths
  | negativeFiniteChildFillingNotTwoFifths =>
      exact negative_child_finite_filling_does_not_equal_two_fifths
  | oddHierarchyDenominatorNotFractionalCharge =>
      exact an_odd_hierarchy_denominator_does_not_fix_fractional_charge
  | positiveHierarchyChargeNotHallResistance =>
      exact positive_hierarchy_charge_does_not_fix_its_hall_resistance
  | positiveHierarchyChargeNotNegativeBranchCharge =>
      exact positive_hierarchy_charge_does_not_fix_negative_branch_charge
  | positiveHierarchyFluxNotNegativeBranchFlux =>
      exact positive_hierarchy_flux_does_not_fix_negative_branch_flux
  | positiveHallResistanceNotNegativeBranchResistance =>
      exact positive_hall_resistance_does_not_fix_negative_branch_resistance
  | positiveParentGapNotPositiveChildGap =>
      exact a_positive_parent_gap_does_not_supply_a_positive_child_gap
  | weakExcitationInteractionNotPositiveChildGap =>
      exact weak_excitation_interactions_do_not_supply_a_positive_child_gap
  | completePrintedHierarchyNotPositiveChildGap =>
      exact complete_printed_hierarchy_data_do_not_supply_a_positive_child_gap

theorem fidelity_certificate
    {T : HaldaneTypes}
    (context : SemanticContext T)
    (gappedFluid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gappedFluid)
    (sphericalGeometry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sphericalGeometry)
    (parentState : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parentState)
    (excitationsAndCharge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationsAndCharge)
    (hierarchyConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hierarchyConstruction)
    (hierarchyObservables : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hierarchyObservables)
    (existenceScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .existenceScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | gappedFluid => exact gappedFluid
  | sphericalGeometry => exact sphericalGeometry
  | parentState => exact parentState
  | excitationsAndCharge => exact excitationsAndCharge
  | hierarchyConstruction => exact hierarchyConstruction
  | hierarchyObservables => exact hierarchyObservables
  | existenceScope => exact existenceScope

end Fidelity

end PhysicsLogic.Papers.Haldane1983
