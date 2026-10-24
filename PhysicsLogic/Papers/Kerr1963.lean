import PhysicsLogic.Framework.ExactExteriorVacuumMetricSolution
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Logic of Kerr 1963

This module parses Roy Kerr's original two-page Letter, *Gravitational Field
of a Spinning Mass as an Example of Algebraically Special Metrics*.

The tensor, tetrad, integrability, vacuum-equation, coordinate-transformation,
analyticity, and Einstein-Infeld-Hoffmann calculations remain explicit
proposition-valued hypotheses. Checked Lean theorems preserve the paper's
source order and its distinction between exact vacuum geometry,
approximation-qualified physical parameter identification, and unresolved
exact multipole and interior-solution questions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kerr1963

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uMetric uCongruence uTetrad uCoordinate uEquation uTransformation
  uExpression uParameter uQuantity uExpansion uApproximation uLocus

inductive Regime where
  | exactEmptySpace
  | asymptoticExterior
  | thirdOrderEIH
deriving DecidableEq, Repr

inductive PetrovClass where
  | typeIIIOrNull
  | typeD
deriving DecidableEq, Repr

inductive Theory where
  | vacuumGeneralRelativity
deriving DecidableEq, Repr

inductive World where
  | selectedExteriorSpinningMass
deriving DecidableEq, Repr

/-- Kerr's paper-local source of the exact stationary exterior metric. -/
inductive KerrExteriorMetricDerivation where
  | algebraicallySpecialStationaryNullCongruenceAndRingScope
deriving DecidableEq, Repr

structure KerrTypes where
  Metric : Type uMetric
  Congruence : Type uCongruence
  NullTetrad : Type uTetrad
  CoordinateSystem : Type uCoordinate
  EquationSystem : Type uEquation
  Transformation : Type uTransformation
  MetricExpression : Type uExpression
  Parameter : Type uParameter
  PhysicalQuantity : Type uQuantity
  Expansion : Type uExpansion
  Approximation : Type uApproximation
  Locus : Type uLocus

/--
Paper-local construction data for the exact Kerr exterior solution. The
structure records the selected tetrad, equation systems, and coordinate
transformations but contains no proof that any calculation succeeds.
-/
structure ExteriorVacuumConstruction (T : KerrTypes) where
  nullTetrad : T.NullTetrad
  coordinateChoiceA : T.CoordinateSystem
  coordinateChoiceB : T.CoordinateSystem
  choiceAEquations : T.EquationSystem
  degenerateBranchEquations : T.EquationSystem
  toChoiceB : T.Transformation
  stationaryMetricExpression : T.MetricExpression
  toAsymptoticallyFlatCoordinates : T.Transformation
  asymptoticallyFlatCoordinates : T.CoordinateSystem
  asymptoticMetricExpression : T.MetricExpression

/-!
Paper-local data and relation families. No field stores a proof of a desired
route or conclusion.
-/
structure Framework (T : KerrTypes) where
  generalMetric : T.Metric
  stationaryMetric : T.Metric
  rayCongruence : T.Congruence
  nullTetrad : T.NullTetrad
  coordinateChoiceA : T.CoordinateSystem
  coordinateChoiceB : T.CoordinateSystem
  asymptoticallyFlatCoordinates : T.CoordinateSystem
  choiceAEquations : T.EquationSystem
  degenerateBranchEquations : T.EquationSystem
  toChoiceB : T.Transformation
  toAsymptoticallyFlatCoordinates : T.Transformation
  stationaryMetricExpression : T.MetricExpression
  asymptoticMetricExpression : T.MetricExpression
  massParameter : T.Parameter
  rotationParameter : T.Parameter
  parameterValueAt : T.Parameter -> Real
  selectedRadialCoordinateValue : Real
  selectedPolarAngleValue : Real
  selectedRetardedTimeDifferentialValue : Real
  selectedRadialDifferentialValue : Real
  selectedPolarDifferentialValue : Real
  selectedAzimuthalDifferentialValue : Real
  selectedCartesianXValue : Real
  selectedCartesianYValue : Real
  selectedCartesianZValue : Real
  selectedCartesianXDifferentialValue : Real
  selectedCartesianYDifferentialValue : Real
  selectedCartesianZDifferentialValue : Real
  selectedTimeDifferentialValue : Real
  selectedKerrSchildOneFormValue : Real
  selectedEuclideanRadiusValue : Real
  lineElementValueAt : T.MetricExpression -> Real
  physicalMass : T.PhysicalQuantity
  axialAngularMomentum : T.PhysicalQuantity
  eihExpansion : T.Expansion
  thirdOrderEIHApproximation : T.Approximation
  exceptionalRing : T.Locus

  validity : ValidityContext T.Metric Regime

  physicalMetricAt : T.Metric -> Regime -> Prop
  einsteinEmptySpaceEquationSelectedAt : T.Metric -> Regime -> Prop
  algebraicallySpecialAt : T.Metric -> Regime -> Prop
  goldbergSachsCharacterizationImportedAt :
    T.Metric -> T.Congruence -> Regime -> Prop
  congruenceGeodesicAt : T.Congruence -> T.Metric -> Regime -> Prop
  congruenceShearFreeAt : T.Congruence -> T.Metric -> Regime -> Prop
  congruenceDivergingAt : T.Congruence -> T.Metric -> Regime -> Prop
  congruenceHypersurfaceOrthogonalAt :
    T.Congruence -> T.Metric -> Regime -> Prop
  knownOrthogonalExamplesLocatedAt : T.Metric -> Regime -> Prop
  nutOnlyKnownGeneralExampleAt : T.Metric -> Regime -> Prop

  complexNullTetradSelectedAt : T.NullTetrad -> T.Metric -> Regime -> Prop
  tetradDefinesMetricAt : T.NullTetrad -> T.Metric -> Regime -> Prop
  generalCoordinateAnsatzSelectedAt :
    T.CoordinateSystem -> T.Metric -> Regime -> Prop
  ansatzMetricCalculatedAt :
    T.NullTetrad -> T.CoordinateSystem -> T.Metric -> Regime -> Prop

  coordinateChoiceASelectedAt :
    T.CoordinateSystem -> T.Metric -> Regime -> Prop
  choiceAFieldEquationsCalculatedAt :
    T.Metric -> T.EquationSystem -> T.CoordinateSystem -> Regime -> Prop
  massFunctionVanishesAt : T.Metric -> Regime -> Prop
  fieldEquationsIntegrableAt : T.EquationSystem -> Regime -> Prop
  solutionClassifiedAt : T.Metric -> PetrovClass -> Regime -> Prop
  solutionHasNonzeroDivergenceAt : T.Metric -> Regime -> Prop

  massFunctionNonzeroAt : T.Metric -> Regime -> Prop
  massiveIntegrabilityConditionsRequiredAt :
    T.EquationSystem -> T.Metric -> Regime -> Prop
  deltaOrCongruenceDerivativeNonzeroAt : T.Metric -> Regime -> Prop
  massFunctionSolvedFromIntegrabilityAt :
    T.Metric -> T.EquationSystem -> Regime -> Prop
  solvedMassSubstitutedIntoFieldEquationsAt :
    T.Metric -> T.EquationSystem -> Regime -> Prop
  furtherIntegrabilityConditionsExtractedAt :
    T.Metric -> T.EquationSystem -> Regime -> Prop

  deltaAndCongruenceDerivativeVanishAt : T.Metric -> Regime -> Prop
  transformedToChoiceBAt :
    T.Transformation -> T.Metric -> T.CoordinateSystem -> Regime -> Prop
  reducedBranchEquationsCalculatedAt :
    T.Metric -> T.EquationSystem -> T.CoordinateSystem -> Regime -> Prop
  branchConstantZeroAt : T.Metric -> Regime -> Prop
  timeDerivativeIsKillingAt : T.Metric -> Regime -> Prop

  stationaryAt : T.Metric -> Regime -> Prop
  axiallySymmetricAt : T.Metric -> Regime -> Prop
  typeDAt : T.Metric -> Regime -> Prop
  containsSchwarzschildMetricAt :
    T.Metric -> T.Parameter -> Regime -> Prop
  secondBranchFunctionVanishesAt : T.Metric -> Regime -> Prop
  parameterRealAt : T.Parameter -> Regime -> Prop
  explicitMetricExpressionCalculatedAt :
    T.Metric -> T.MetricExpression -> Regime -> Prop
  vacuumFieldEquationSatisfiedAt : T.Metric -> Regime -> Prop

  coordinateTransformationAppliedAt :
    T.Transformation -> T.Metric -> T.CoordinateSystem -> Regime -> Prop
  transformedMetricExpressionCalculatedAt :
    T.Metric -> T.MetricExpression -> T.CoordinateSystem -> Regime -> Prop
  implicitRadialRelationCalculatedAt :
    T.Metric -> T.CoordinateSystem -> Regime -> Prop
  asymptoticallyFlatAt : T.Metric -> T.CoordinateSystem -> Regime -> Prop
  analyticAwayFromAt : T.Metric -> T.Locus -> Regime -> Prop
  exceptionalAt : T.Metric -> T.Locus -> Regime -> Prop

  metricExpandedAt :
    T.Metric -> T.Expansion -> T.Parameter -> T.Parameter -> Regime -> Prop
  massParameterAssignedOrderTwoAt : T.Parameter -> T.Expansion -> Prop
  rotationParameterAssignedOrderOneAt : T.Parameter -> T.Expansion -> Prop
  comparedWithApproximationAt :
    T.Expansion -> T.Approximation -> Regime -> Prop
  parameterIdentifiesQuantityAt :
    T.Parameter -> T.PhysicalQuantity -> T.Approximation -> Regime -> Prop
  parameterProductIdentifiesQuantityAt :
    T.Parameter -> T.Parameter -> T.PhysicalQuantity ->
      T.Approximation -> Regime -> Prop
  noHigherMultipolesInApproximationAt :
    T.Metric -> T.Approximation -> Regime -> Prop
  invariantExactMultipoleDefinitionAvailableAt : T.Metric -> Prop
  exactHigherMultipolesDeterminedAt : T.Metric -> Prop
  exactHigherMultipolesExpectedSmallAt : T.Metric -> Prop
  interiorSolutionConstructedAt : T.Metric -> Prop
  interiorSolutionDesiredAt : T.Metric -> Prop

  theoryUsesMetric : Theory -> T.Metric -> Prop
  metricRepresentsWorld : T.Metric -> World -> Prop

namespace Framework

variable {T : KerrTypes}

def validityContext (framework : Framework T) :
    ValidityContext T.Metric Regime :=
  framework.validity

/-! ## Algebraically special null-congruence setup -/

def AlgebraicallySpecialSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.generalMetric .exactEmptySpace ∧
    framework.einsteinEmptySpaceEquationSelectedAt
        framework.generalMetric .exactEmptySpace ∧
      framework.algebraicallySpecialAt
          framework.generalMetric .exactEmptySpace ∧
        framework.goldbergSachsCharacterizationImportedAt
            framework.generalMetric framework.rayCongruence
              .exactEmptySpace ∧
          framework.congruenceGeodesicAt
              framework.rayCongruence framework.generalMetric
                .exactEmptySpace ∧
            framework.congruenceShearFreeAt
                framework.rayCongruence framework.generalMetric
                  .exactEmptySpace ∧
              framework.congruenceDivergingAt
                  framework.rayCongruence framework.generalMetric
                    .exactEmptySpace ∧
                ¬framework.congruenceHypersurfaceOrthogonalAt
                    framework.rayCongruence framework.generalMetric
                      .exactEmptySpace

def NullTetradAnsatzCalculation (framework : Framework T) : Prop :=
  framework.AlgebraicallySpecialSetup ->
    framework.knownOrthogonalExamplesLocatedAt
        framework.generalMetric .exactEmptySpace ∧
      framework.nutOnlyKnownGeneralExampleAt
          framework.generalMetric .exactEmptySpace ∧
        framework.complexNullTetradSelectedAt
            framework.nullTetrad framework.generalMetric .exactEmptySpace ∧
          framework.tetradDefinesMetricAt
              framework.nullTetrad framework.generalMetric .exactEmptySpace ∧
            framework.generalCoordinateAnsatzSelectedAt
                framework.coordinateChoiceA framework.generalMetric
                  .exactEmptySpace ∧
              framework.ansatzMetricCalculatedAt
                framework.nullTetrad framework.coordinateChoiceA
                  framework.generalMetric .exactEmptySpace

def EstablishedDivergingTwistingAnsatz (framework : Framework T) : Prop :=
  framework.AlgebraicallySpecialSetup ∧
    framework.NullTetradAnsatzCalculation ∧
      framework.complexNullTetradSelectedAt
          framework.nullTetrad framework.generalMetric .exactEmptySpace ∧
        framework.tetradDefinesMetricAt
            framework.nullTetrad framework.generalMetric .exactEmptySpace ∧
          framework.generalCoordinateAnsatzSelectedAt
              framework.coordinateChoiceA framework.generalMetric
                .exactEmptySpace ∧
            framework.ansatzMetricCalculatedAt
              framework.nullTetrad framework.coordinateChoiceA
                framework.generalMetric .exactEmptySpace

theorem null_tetrad_calculation_establishes_diverging_twisting_ansatz
    (framework : Framework T)
    (setup : framework.AlgebraicallySpecialSetup)
    (calculation : framework.NullTetradAnsatzCalculation) :
    framework.EstablishedDivergingTwistingAnsatz := by
  rcases calculation setup with
    ⟨_knownExamples, _nutExample, tetrad, definesMetric, coordinates,
      metricCalculation⟩
  exact
    ⟨setup, calculation, tetrad, definesMetric, coordinates,
      metricCalculation⟩

/-! ## Choice-A equations and massless branch -/

def ChoiceAFieldEquationLocalSetup (framework : Framework T) : Prop :=
  framework.coordinateChoiceASelectedAt
    framework.coordinateChoiceA framework.generalMetric .exactEmptySpace

def ChoiceAFieldEquationSetup (framework : Framework T) : Prop :=
  framework.EstablishedDivergingTwistingAnsatz ∧
    framework.ChoiceAFieldEquationLocalSetup

def ChoiceAFieldEquationCalculation (framework : Framework T) : Prop :=
  framework.ChoiceAFieldEquationSetup ->
    framework.choiceAFieldEquationsCalculatedAt
        framework.generalMetric framework.choiceAEquations
          framework.coordinateChoiceA .exactEmptySpace ∧
      (framework.massFunctionVanishesAt
          framework.generalMetric .exactEmptySpace ->
        framework.fieldEquationsIntegrableAt
            framework.choiceAEquations .exactEmptySpace ∧
          framework.solutionClassifiedAt
              framework.generalMetric .typeIIIOrNull .exactEmptySpace ∧
            framework.solutionHasNonzeroDivergenceAt
              framework.generalMetric .exactEmptySpace)

def EstablishedChoiceAAndMasslessBranch (framework : Framework T) : Prop :=
  framework.ChoiceAFieldEquationSetup ∧
    framework.ChoiceAFieldEquationCalculation ∧
      framework.choiceAFieldEquationsCalculatedAt
          framework.generalMetric framework.choiceAEquations
            framework.coordinateChoiceA .exactEmptySpace ∧
        (framework.massFunctionVanishesAt
            framework.generalMetric .exactEmptySpace ->
          framework.fieldEquationsIntegrableAt
              framework.choiceAEquations .exactEmptySpace ∧
            framework.solutionClassifiedAt
                framework.generalMetric .typeIIIOrNull .exactEmptySpace ∧
              framework.solutionHasNonzeroDivergenceAt
                framework.generalMetric .exactEmptySpace)

theorem choice_a_calculation_retains_conditional_massless_classification
    (framework : Framework T)
    (setup : framework.ChoiceAFieldEquationSetup)
    (calculation : framework.ChoiceAFieldEquationCalculation) :
    framework.EstablishedChoiceAAndMasslessBranch := by
  rcases calculation setup with ⟨equations, masslessBranch⟩
  exact ⟨setup, calculation, equations, masslessBranch⟩

/-! ## Nonzero-mass integrability route -/

def MassiveIntegrabilityLocalSetup (framework : Framework T) : Prop :=
  framework.massFunctionNonzeroAt
    framework.generalMetric .exactEmptySpace ∧
    framework.deltaOrCongruenceDerivativeNonzeroAt
      framework.generalMetric .exactEmptySpace

def MassiveIntegrabilitySetup (framework : Framework T) : Prop :=
  framework.EstablishedChoiceAAndMasslessBranch ∧
    framework.MassiveIntegrabilityLocalSetup

def MassiveIntegrabilityCalculation (framework : Framework T) : Prop :=
  framework.MassiveIntegrabilitySetup ->
    framework.massiveIntegrabilityConditionsRequiredAt
        framework.choiceAEquations framework.generalMetric
          .exactEmptySpace ∧
      framework.massFunctionSolvedFromIntegrabilityAt
          framework.generalMetric framework.choiceAEquations
            .exactEmptySpace ∧
        framework.solvedMassSubstitutedIntoFieldEquationsAt
            framework.generalMetric framework.choiceAEquations
              .exactEmptySpace ∧
          framework.furtherIntegrabilityConditionsExtractedAt
            framework.generalMetric framework.choiceAEquations
              .exactEmptySpace

def EstablishedMassiveIntegrabilityReduction (framework : Framework T) :
    Prop :=
  framework.MassiveIntegrabilitySetup ∧
    framework.MassiveIntegrabilityCalculation ∧
      framework.massiveIntegrabilityConditionsRequiredAt
          framework.choiceAEquations framework.generalMetric
            .exactEmptySpace ∧
        framework.massFunctionSolvedFromIntegrabilityAt
            framework.generalMetric framework.choiceAEquations
              .exactEmptySpace ∧
          framework.solvedMassSubstitutedIntoFieldEquationsAt
              framework.generalMetric framework.choiceAEquations
                .exactEmptySpace ∧
            framework.furtherIntegrabilityConditionsExtractedAt
              framework.generalMetric framework.choiceAEquations
                .exactEmptySpace

theorem nonzero_mass_conditions_establish_integrability_reduction
    (framework : Framework T)
    (setup : framework.MassiveIntegrabilitySetup)
    (calculation : framework.MassiveIntegrabilityCalculation) :
    framework.EstablishedMassiveIntegrabilityReduction := by
  rcases calculation setup with
    ⟨conditions, solvedMass, substituted, furtherConditions⟩
  exact
    ⟨setup, calculation, conditions, solvedMass, substituted,
      furtherConditions⟩

/-! ## Degenerate branch and Killing specialization -/

def DegenerateBranchLocalSetup (framework : Framework T) : Prop :=
  framework.deltaAndCongruenceDerivativeVanishAt
    framework.generalMetric .exactEmptySpace

def DegenerateBranchSetup (framework : Framework T) : Prop :=
  framework.EstablishedChoiceAAndMasslessBranch ∧
    framework.DegenerateBranchLocalSetup

def DegenerateBranchCalculation (framework : Framework T) : Prop :=
  framework.DegenerateBranchSetup ->
    framework.transformedToChoiceBAt
        framework.toChoiceB framework.generalMetric
          framework.coordinateChoiceB .exactEmptySpace ∧
      framework.reducedBranchEquationsCalculatedAt
          framework.generalMetric framework.degenerateBranchEquations
            framework.coordinateChoiceB .exactEmptySpace ∧
        (framework.branchConstantZeroAt
            framework.generalMetric .exactEmptySpace ->
          framework.timeDerivativeIsKillingAt
            framework.generalMetric .exactEmptySpace)

def EstablishedDegenerateBranchReduction (framework : Framework T) : Prop :=
  framework.DegenerateBranchSetup ∧
    framework.DegenerateBranchCalculation ∧
      framework.transformedToChoiceBAt
          framework.toChoiceB framework.generalMetric
            framework.coordinateChoiceB .exactEmptySpace ∧
        framework.reducedBranchEquationsCalculatedAt
            framework.generalMetric framework.degenerateBranchEquations
              framework.coordinateChoiceB .exactEmptySpace ∧
          (framework.branchConstantZeroAt
              framework.generalMetric .exactEmptySpace ->
            framework.timeDerivativeIsKillingAt
              framework.generalMetric .exactEmptySpace)

theorem vanishing_branch_data_establishes_reduced_equations_and_killing_rule
    (framework : Framework T)
    (setup : framework.DegenerateBranchSetup)
    (calculation : framework.DegenerateBranchCalculation) :
    framework.EstablishedDegenerateBranchReduction := by
  rcases calculation setup with ⟨transformed, equations, killingRule⟩
  exact ⟨setup, calculation, transformed, equations, killingRule⟩

/-! ## Stationary axisymmetric exact vacuum metric -/

/--
Journal p. 238, displayed stationary metric, evaluated on the selected
coordinate differentials. The tensor calculation remains supplied, but the
source line element is no longer hidden behind the name of a metric-expression
predicate.
-/
def StationaryLineElementFormulaAt (framework : Framework T) : Prop :=
  let r := framework.selectedRadialCoordinateValue
  let theta := framework.selectedPolarAngleValue
  let m := framework.parameterValueAt framework.massParameter
  let a := framework.parameterValueAt framework.rotationParameter
  let du := framework.selectedRetardedTimeDifferentialValue
  let dr := framework.selectedRadialDifferentialValue
  let dtheta := framework.selectedPolarDifferentialValue
  let dphi := framework.selectedAzimuthalDifferentialValue
  let rhoSquared := r ^ 2 + a ^ 2 * Real.cos theta ^ 2
  rhoSquared ≠ 0 ∧
    framework.lineElementValueAt framework.stationaryMetricExpression =
      rhoSquared * (dtheta ^ 2 + Real.sin theta ^ 2 * dphi ^ 2) +
        2 * (du + a * Real.sin theta ^ 2 * dphi) *
          (dr + a * Real.sin theta ^ 2 * dphi) -
        (1 - 2 * m * r / rhoSquared) *
          (du + a * Real.sin theta ^ 2 * dphi) ^ 2

def StationaryAxisymmetricLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.stationaryMetric .exactEmptySpace ∧
    framework.physicalMetricAt
        framework.stationaryMetric .exactEmptySpace ∧
      framework.einsteinEmptySpaceEquationSelectedAt
          framework.stationaryMetric .exactEmptySpace ∧
        framework.branchConstantZeroAt
          framework.stationaryMetric .exactEmptySpace ∧
          framework.stationaryAt
              framework.stationaryMetric .exactEmptySpace ∧
            framework.axiallySymmetricAt
              framework.stationaryMetric .exactEmptySpace

def StationaryAxisymmetricSetup (framework : Framework T) : Prop :=
  framework.EstablishedDegenerateBranchReduction ∧
    framework.StationaryAxisymmetricLocalSetup

def StationaryAxisymmetricCalculation (framework : Framework T) : Prop :=
  framework.StationaryAxisymmetricSetup ->
    framework.timeDerivativeIsKillingAt
        framework.stationaryMetric .exactEmptySpace ∧
      framework.typeDAt framework.stationaryMetric .exactEmptySpace ∧
        framework.secondBranchFunctionVanishesAt
            framework.stationaryMetric .exactEmptySpace ∧
          framework.parameterRealAt
              framework.massParameter .exactEmptySpace ∧
            framework.parameterRealAt
                framework.rotationParameter .exactEmptySpace ∧
              framework.containsSchwarzschildMetricAt
                  framework.stationaryMetric framework.rotationParameter
                    .exactEmptySpace ∧
                framework.explicitMetricExpressionCalculatedAt
                    framework.stationaryMetric
                      framework.stationaryMetricExpression
                        .exactEmptySpace ∧
                  framework.StationaryLineElementFormulaAt ∧
                    framework.vacuumFieldEquationSatisfiedAt
                      framework.stationaryMetric .exactEmptySpace

def EstablishedStationaryAxisymmetricVacuumMetric
    (framework : Framework T) : Prop :=
  framework.StationaryAxisymmetricSetup ∧
    framework.StationaryAxisymmetricCalculation ∧
      framework.timeDerivativeIsKillingAt
          framework.stationaryMetric .exactEmptySpace ∧
        framework.typeDAt framework.stationaryMetric .exactEmptySpace ∧
          framework.secondBranchFunctionVanishesAt
              framework.stationaryMetric .exactEmptySpace ∧
            framework.parameterRealAt
                framework.massParameter .exactEmptySpace ∧
              framework.parameterRealAt
                  framework.rotationParameter .exactEmptySpace ∧
                framework.containsSchwarzschildMetricAt
                    framework.stationaryMetric framework.rotationParameter
                      .exactEmptySpace ∧
                  framework.explicitMetricExpressionCalculatedAt
                      framework.stationaryMetric
                        framework.stationaryMetricExpression .exactEmptySpace ∧
                    framework.StationaryLineElementFormulaAt ∧
                      framework.vacuumFieldEquationSatisfiedAt
                        framework.stationaryMetric .exactEmptySpace

theorem stationary_axisymmetric_specialization_establishes_exact_vacuum_metric
    (framework : Framework T)
    (setup : framework.StationaryAxisymmetricSetup)
    (calculation : framework.StationaryAxisymmetricCalculation) :
    framework.EstablishedStationaryAxisymmetricVacuumMetric := by
  rcases calculation setup with
    ⟨killing, typeD, secondFunction, massReal, rotationReal,
      schwarzschildLimit, expression, lineElementFormula, vacuum⟩
  exact
    ⟨setup, calculation, killing, typeD, secondFunction, massReal,
      rotationReal, schwarzschildLimit, expression, lineElementFormula,
      vacuum⟩

theorem stationary_metric_retains_vanishing_branch_and_real_parameters
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric) :
    framework.secondBranchFunctionVanishesAt
        framework.stationaryMetric .exactEmptySpace ∧
      framework.parameterRealAt
          framework.massParameter .exactEmptySpace ∧
        framework.parameterRealAt
          framework.rotationParameter .exactEmptySpace := by
  rcases stationary with
    ⟨_setup, _calculation, _killing, _typeD, secondFunction,
      massReal, rotationReal, _schwarzschild, _expression, _formula,
      _vacuum⟩
  exact ⟨secondFunction, massReal, rotationReal⟩

/-- The established stationary route retains Kerr's displayed line element,
rather than only a predicate named after an explicit metric expression. -/
theorem stationary_metric_retains_displayed_line_element_formula
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric) :
    framework.StationaryLineElementFormulaAt := by
  rcases stationary with
    ⟨_setup, _calculation, _killing, _typeD, _secondFunction,
      _massReal, _rotationReal, _schwarzschild, _expression, formula,
      _vacuum⟩
  exact formula

private theorem established_stationary_metric_retains_shared_outputs
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric) :
    framework.containsSchwarzschildMetricAt
        framework.stationaryMetric framework.rotationParameter
          .exactEmptySpace ∧
      framework.explicitMetricExpressionCalculatedAt
          framework.stationaryMetric
            framework.stationaryMetricExpression .exactEmptySpace ∧
        framework.StationaryLineElementFormulaAt ∧
        framework.vacuumFieldEquationSatisfiedAt
          framework.stationaryMetric .exactEmptySpace := by
  rcases stationary with
    ⟨_setup, _calculation, _killing, _typeD, _secondFunction,
      _massReal, _rotationReal, schwarzschild, expression, formula, vacuum⟩
  exact ⟨schwarzschild, expression, formula, vacuum⟩

/-! ## Asymptotic coordinates and analytic scope -/

/--
Journal p. 238, equation (5): after the asymptotically flat coordinate
transformation, the metric is Minkowski space plus the Kerr-Schild square,
and the selected one-form is fixed by the displayed algebraic relation.
The denominator is kept explicit so the value-level shadow is only asserted
where the printed coefficient is defined.
-/
def EquationFiveAsymptoticKerrSchildFormulaAt
    (framework : Framework T) : Prop :=
  let r := framework.selectedRadialCoordinateValue
  let a := framework.parameterValueAt framework.rotationParameter
  let m := framework.parameterValueAt framework.massParameter
  let x := framework.selectedCartesianXValue
  let y := framework.selectedCartesianYValue
  let z := framework.selectedCartesianZValue
  let dx := framework.selectedCartesianXDifferentialValue
  let dy := framework.selectedCartesianYDifferentialValue
  let dz := framework.selectedCartesianZDifferentialValue
  let dt := framework.selectedTimeDifferentialValue
  let k := framework.selectedKerrSchildOneFormValue
  let denominator := r ^ 4 + a ^ 2 * z ^ 2
  denominator ≠ 0 ∧
    (r ^ 2 + a ^ 2) * r * k =
      r ^ 2 * (x * dx + y * dy) +
        a * r * (x * dy - y * dx) +
          (r ^ 2 + a ^ 2) * (z * dz + r * dt) ∧
      framework.lineElementValueAt framework.asymptoticMetricExpression =
        dx ^ 2 + dy ^ 2 + dz ^ 2 - dt ^ 2 +
          (2 * m * r ^ 3 / denominator) * k ^ 2

/--
Journal p. 238, immediately after equation (5): the transformed radial
function is defined implicitly by a quartic, with R squared the Euclidean
Cartesian radius squared.
-/
def EquationFiveImplicitRadialQuarticFormulaAt
    (framework : Framework T) : Prop :=
  let r := framework.selectedRadialCoordinateValue
  let a := framework.parameterValueAt framework.rotationParameter
  let x := framework.selectedCartesianXValue
  let y := framework.selectedCartesianYValue
  let z := framework.selectedCartesianZValue
  let R := framework.selectedEuclideanRadiusValue
  R ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
    r ^ 4 - (R ^ 2 - a ^ 2) * r ^ 2 - a ^ 2 * z ^ 2 = 0

/--
Journal p. 238 source package: equation (5)'s transformed Kerr-Schild
line element and one-form remain paired with the immediately following
Euclidean-radius and implicit-quartic definition of the transformed radial
coordinate.
-/
def EquationFiveSourceFormulaPackageAt (framework : Framework T) : Prop :=
  framework.EquationFiveAsymptoticKerrSchildFormulaAt ∧
    framework.EquationFiveImplicitRadialQuarticFormulaAt

def AsymptoticAnalyticLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.stationaryMetric .asymptoticExterior

def AsymptoticAnalyticSetup (framework : Framework T) : Prop :=
  framework.EstablishedStationaryAxisymmetricVacuumMetric ∧
    framework.AsymptoticAnalyticLocalSetup

def AsymptoticAnalyticCalculation (framework : Framework T) : Prop :=
  framework.AsymptoticAnalyticSetup ->
    framework.coordinateTransformationAppliedAt
        framework.toAsymptoticallyFlatCoordinates framework.stationaryMetric
          framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
      framework.transformedMetricExpressionCalculatedAt
          framework.stationaryMetric framework.asymptoticMetricExpression
            framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
        framework.EquationFiveAsymptoticKerrSchildFormulaAt ∧
          framework.implicitRadialRelationCalculatedAt
              framework.stationaryMetric
                framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
            framework.EquationFiveImplicitRadialQuarticFormulaAt ∧
              framework.asymptoticallyFlatAt
                  framework.stationaryMetric
                    framework.asymptoticallyFlatCoordinates
                      .asymptoticExterior ∧
                framework.analyticAwayFromAt
                    framework.stationaryMetric framework.exceptionalRing
                      .asymptoticExterior ∧
                  framework.exceptionalAt
                    framework.stationaryMetric framework.exceptionalRing
                      .asymptoticExterior

def EstablishedAsymptoticAndAnalyticScope (framework : Framework T) : Prop :=
  framework.AsymptoticAnalyticSetup ∧
    framework.AsymptoticAnalyticCalculation ∧
      framework.coordinateTransformationAppliedAt
          framework.toAsymptoticallyFlatCoordinates
            framework.stationaryMetric
              framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
        framework.transformedMetricExpressionCalculatedAt
            framework.stationaryMetric framework.asymptoticMetricExpression
              framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
          framework.EquationFiveAsymptoticKerrSchildFormulaAt ∧
            framework.implicitRadialRelationCalculatedAt
                framework.stationaryMetric
                  framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
              framework.EquationFiveImplicitRadialQuarticFormulaAt ∧
                framework.asymptoticallyFlatAt
                    framework.stationaryMetric
                      framework.asymptoticallyFlatCoordinates
                        .asymptoticExterior ∧
                  framework.analyticAwayFromAt
                      framework.stationaryMetric framework.exceptionalRing
                        .asymptoticExterior ∧
                    framework.exceptionalAt
                      framework.stationaryMetric framework.exceptionalRing
                        .asymptoticExterior

theorem asymptotic_transformation_establishes_flatness_and_ring_scope
    (framework : Framework T)
    (setup : framework.AsymptoticAnalyticSetup)
    (calculation : framework.AsymptoticAnalyticCalculation) :
    framework.EstablishedAsymptoticAndAnalyticScope := by
  rcases calculation setup with
    ⟨transformation, expression, kerrSchildFormula, radialRelation,
      radialFormula, flatness, analytic, exceptional⟩
  exact
    ⟨setup, calculation, transformation, expression, kerrSchildFormula,
      radialRelation, radialFormula, flatness, analytic, exceptional⟩

theorem asymptotic_scope_retains_coordinate_and_radial_construction
    (framework : Framework T)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.coordinateTransformationAppliedAt
        framework.toAsymptoticallyFlatCoordinates
          framework.stationaryMetric
            framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
      framework.transformedMetricExpressionCalculatedAt
          framework.stationaryMetric framework.asymptoticMetricExpression
            framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
        framework.implicitRadialRelationCalculatedAt
          framework.stationaryMetric
            framework.asymptoticallyFlatCoordinates .asymptoticExterior := by
  rcases asymptotic with
    ⟨_setup, _calculation, transformation, expression,
      _kerrSchildFormula, radialRelation, _radialFormula, _flatness,
      _analytic, _exceptional⟩
  exact ⟨transformation, expression, radialRelation⟩

/--
The established asymptotic route retains Kerr's full equation-(5)
Kerr-Schild line element and defining one-form, rather than only a predicate
named after the transformed metric expression.
-/
theorem asymptotic_scope_retains_equation_five_kerr_schild_formula
    (framework : Framework T)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.EquationFiveAsymptoticKerrSchildFormulaAt := by
  rcases asymptotic with
    ⟨_setup, _calculation, _transformation, _expression, formula,
      _radialRelation, _radialFormula, _flatness, _analytic, _exceptional⟩
  exact formula

/-- The established asymptotic route retains the quartic radial relation,
rather than only a predicate named after an implicit radial calculation. -/
theorem asymptotic_scope_retains_equation_five_radial_quartic_formula
    (framework : Framework T)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.EquationFiveImplicitRadialQuarticFormulaAt := by
  rcases asymptotic with
    ⟨_setup, _calculation, _transformation, _expression,
      _kerrSchildFormula, _radialRelation, formula, _flatness, _analytic,
      _exceptional⟩
  exact formula

/--
The established asymptotic route exposes the complete source-visible
equation-(5) formula package rather than leaving its two displayed components
as hidden fields of the broad asymptotic result.
-/
theorem asymptotic_scope_retains_equation_five_source_formula_package
    (framework : Framework T)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.EquationFiveSourceFormulaPackageAt :=
  ⟨framework.asymptotic_scope_retains_equation_five_kerr_schild_formula
      asymptotic,
    framework.asymptotic_scope_retains_equation_five_radial_quartic_formula
      asymptotic⟩

private theorem established_asymptotic_scope_retains_shared_outputs
    (framework : Framework T)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.asymptoticallyFlatAt
        framework.stationaryMetric
          framework.asymptoticallyFlatCoordinates .asymptoticExterior ∧
      framework.analyticAwayFromAt
          framework.stationaryMetric framework.exceptionalRing
            .asymptoticExterior ∧
        framework.exceptionalAt
          framework.stationaryMetric framework.exceptionalRing
            .asymptoticExterior := by
  rcases asymptotic with
    ⟨_setup, _calculation, _transformation, _expression,
      _kerrSchildFormula, _radialRelation, _radialFormula, flatness,
      analytic, exceptional⟩
  exact ⟨flatness, analytic, exceptional⟩

/-! ## Shared exact exterior vacuum-solution component -/

def selectedExteriorVacuumConstruction
    (framework : Framework T) : ExteriorVacuumConstruction T where
  nullTetrad := framework.nullTetrad
  coordinateChoiceA := framework.coordinateChoiceA
  coordinateChoiceB := framework.coordinateChoiceB
  choiceAEquations := framework.choiceAEquations
  degenerateBranchEquations := framework.degenerateBranchEquations
  toChoiceB := framework.toChoiceB
  stationaryMetricExpression := framework.stationaryMetricExpression
  toAsymptoticallyFlatCoordinates :=
    framework.toAsymptoticallyFlatCoordinates
  asymptoticallyFlatCoordinates := framework.asymptoticallyFlatCoordinates
  asymptoticMetricExpression := framework.asymptoticMetricExpression

/--
Interpret Kerr's algebraically special construction in the shared exterior
vacuum-solution vocabulary. The exact and asymptotic regimes remain explicit,
and the exceptional ring is retained as the boundary of the analytic claim.
-/
def selectedExactExteriorVacuumMetricContext
    (framework : Framework T) :
    ExactExteriorVacuumMetricContext
      T.Metric World T.Locus (ExteriorVacuumConstruction T) where
  selectedMetric := framework.stationaryMetric
  selectedSituation := .selectedExteriorSpinningMass
  selectedBoundary := framework.exceptionalRing
  selectedConstruction := framework.selectedExteriorVacuumConstruction
  physicalMetric := fun metric =>
    framework.physicalMetricAt metric .exactEmptySpace
  governedByFieldEquation := fun metric world =>
    world = .selectedExteriorSpinningMass ∧
      framework.einsteinEmptySpaceEquationSelectedAt
        metric .exactEmptySpace
  exteriorVacuumSelectedAt := fun metric world locus =>
    metric = framework.stationaryMetric ∧
      world = .selectedExteriorSpinningMass ∧
        locus = framework.exceptionalRing ∧
          framework.validity.validAt metric .exactEmptySpace
  constructionSelectedAt := fun construction metric world =>
    construction = framework.selectedExteriorVacuumConstruction ∧
      metric = framework.stationaryMetric ∧
        world = .selectedExteriorSpinningMass ∧
          framework.complexNullTetradSelectedAt
              construction.nullTetrad framework.generalMetric
                .exactEmptySpace
  vacuumEquationCalculatedAt := fun construction metric world =>
    construction = framework.selectedExteriorVacuumConstruction ∧
      metric = framework.stationaryMetric ∧
        world = .selectedExteriorSpinningMass ∧
          framework.vacuumFieldEquationSatisfiedAt
            metric .exactEmptySpace
  exactMetricExpressionCalculatedAt := fun metric world =>
    metric = framework.stationaryMetric ∧
      world = .selectedExteriorSpinningMass ∧
        framework.explicitMetricExpressionCalculatedAt
            metric framework.stationaryMetricExpression .exactEmptySpace ∧
          framework.StationaryLineElementFormulaAt
  asymptoticReferenceMatchedAt := fun metric world =>
    metric = framework.stationaryMetric ∧
      world = .selectedExteriorSpinningMass ∧
        framework.asymptoticallyFlatAt
          metric framework.asymptoticallyFlatCoordinates
            .asymptoticExterior
  exteriorRegularityScopeRetainedAt := fun metric locus world =>
    metric = framework.stationaryMetric ∧
      locus = framework.exceptionalRing ∧
        world = .selectedExteriorSpinningMass ∧
          framework.analyticAwayFromAt
              metric locus .asymptoticExterior ∧
            framework.exceptionalAt metric locus .asymptoticExterior

def selectedExactExteriorVacuumMetricModel
    (framework : Framework T) :
    ExactExteriorVacuumMetricModel
      T.Metric World T.Locus (ExteriorVacuumConstruction T) :=
  framework.selectedExactExteriorVacuumMetricContext
    |>.selectedModel

theorem exact_exterior_vacuum_metric_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.SelectedExteriorSolutionSemanticsAt
        framework.selectedExactExteriorVacuumMetricModel :=
  rfl

/--
The paper-local physical and construction premises needed to ground the shared
model before using vacuum satisfaction, the explicit stationary metric,
asymptotic flatness, or ring-delimited analyticity outputs.
-/
def SharedExteriorVacuumGroundingSetup (framework : Framework T) : Prop :=
  framework.physicalMetricAt framework.stationaryMetric .exactEmptySpace ∧
    framework.einsteinEmptySpaceEquationSelectedAt
        framework.stationaryMetric .exactEmptySpace ∧
      framework.validity.validAt framework.stationaryMetric .exactEmptySpace ∧
        framework.complexNullTetradSelectedAt
          framework.selectedExteriorVacuumConstruction.nullTetrad
            framework.generalMetric .exactEmptySpace

theorem stationary_route_supplies_shared_exterior_vacuum_grounding_setup
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric) :
    framework.SharedExteriorVacuumGroundingSetup := by
  have degenerate : framework.EstablishedDegenerateBranchReduction :=
    stationary.1.1
  have choiceA : framework.EstablishedChoiceAAndMasslessBranch :=
    degenerate.1.1
  have ansatz : framework.EstablishedDivergingTwistingAnsatz :=
    choiceA.1.1
  exact
    ⟨stationary.1.2.2.1, stationary.1.2.2.2.1,
      stationary.1.2.1, ansatz.2.2.1⟩

theorem paper_setup_realizes_shared_selected_exterior_vacuum_setup
    (framework : Framework T)
    (groundingSetup : framework.SharedExteriorVacuumGroundingSetup) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.SelectedExteriorVacuumSetupAt
        framework.selectedExactExteriorVacuumMetricModel := by
  rcases groundingSetup with
    ⟨physical, fieldEquation, valid, nullTetrad⟩
  exact
    ⟨framework.exact_exterior_vacuum_metric_model_retains_paper_semantics,
      ⟨physical, ⟨rfl, fieldEquation⟩,
        ⟨rfl, rfl, rfl, valid⟩,
        ⟨rfl, rfl, rfl, nullTetrad⟩⟩⟩

/--
The selected metric is interpreted as a model of vacuum general relativity
and of the exterior spinning-mass world. These bridges are independent of the
null-tetrad and field-equation calculations.
-/
def selectedExactExteriorVacuumMetricInterpretation
    (framework : Framework T) :
    ExactExteriorVacuumMetricInterpretation
      Theory World T.Metric World T.Locus (ExteriorVacuumConstruction T) where
  theoryUsesExteriorVacuumMetricModel := fun theory model =>
    theory = .vacuumGeneralRelativity ∧
      framework.theoryUsesMetric theory model.metric
  exteriorVacuumMetricModelRepresentsWorld := fun model world =>
    world = model.situation ∧
      framework.metricRepresentsWorld model.metric world
  theoryClaim := fun theory model claim =>
    theory = .vacuumGeneralRelativity ∧
      (framework.selectedExactExteriorVacuumMetricContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = model.situation ∧
      (framework.selectedExactExteriorVacuumMetricContext
        |>.SharedClaimHoldsAt model claim)

/--
The exact stationary metric and asymptotic routes on journal pp. 237-238
jointly realize the shared exterior-vacuum route. The EIH identification and
unresolved exact multipoles are deliberately outside this component.
-/
theorem stationary_and_asymptotic_routes_make_shared_exterior_solution_applicable
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.ExactExteriorVacuumMetricRouteApplicableAt
        framework.selectedExactExteriorVacuumMetricModel := by
  have degenerate : framework.EstablishedDegenerateBranchReduction :=
    stationary.1.1
  have choiceA : framework.EstablishedChoiceAAndMasslessBranch :=
    degenerate.1.1
  have ansatz : framework.EstablishedDivergingTwistingAnsatz :=
    choiceA.1.1
  have stationaryOutputs :=
    framework.established_stationary_metric_retains_shared_outputs
      stationary
  have asymptoticOutputs :=
    framework.established_asymptotic_scope_retains_shared_outputs
      asymptotic
  have setup :
      framework.selectedExactExteriorVacuumMetricContext
        |>.ExteriorVacuumSetupAt
          framework.selectedExactExteriorVacuumMetricModel :=
    ⟨stationary.1.2.2.1,
      ⟨rfl, stationary.1.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, stationary.1.2.1⟩,
      ⟨rfl, rfl, rfl, ansatz.2.2.1⟩⟩
  have calculation :
      framework.selectedExactExteriorVacuumMetricContext
        |>.ExactSolutionCalculationAt
          framework.selectedExactExteriorVacuumMetricModel := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _selectedSetup
      exact ⟨rfl, rfl, rfl, stationaryOutputs.2.2.2⟩
    · intro _selectedSetup
      exact
        ⟨rfl, rfl, stationaryOutputs.2.1, stationaryOutputs.2.2.1⟩
    · intro _selectedSetup
      exact ⟨rfl, rfl, asymptoticOutputs.1⟩
    · intro _selectedSetup
      exact
        ⟨rfl, rfl, rfl, asymptoticOutputs.2.1,
          asymptoticOutputs.2.2⟩
  exact
    framework.selectedExactExteriorVacuumMetricContext
      |>.setup_and_calculation_make_route_applicable
        framework.exact_exterior_vacuum_metric_model_retains_paper_semantics
          setup calculation

theorem stationary_and_asymptotic_routes_establish_shared_exterior_solution
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.EstablishedExactExteriorVacuumMetricSolutionAt
        framework.selectedExactExteriorVacuumMetricModel :=
  framework.selectedExactExteriorVacuumMetricContext
    |>.applicable_route_establishes_exact_exterior_vacuum_solution
      (framework
        |>.stationary_and_asymptotic_routes_make_shared_exterior_solution_applicable
          stationary asymptotic)

/--
Journal p. 238 also exhibits the direct realized stopping point: the selected
stationary exterior metric has its vacuum equation, exact expression,
asymptotic presentation, and ring-delimited analytic scope simultaneously.
-/
theorem stationary_and_asymptotic_routes_exhibit_nonvacuous_shared_exterior_solution
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.selectedExactExteriorVacuumMetricModel
      |>.NonvacuousExactExteriorVacuumMetricSolutionAt :=
  framework.selectedExactExteriorVacuumMetricContext
    |>.established_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
      (framework
        |>.stationary_and_asymptotic_routes_establish_shared_exterior_solution
          stationary asymptotic)

/--
The selected stationary field-equation construction structurally explains
the exact spinning-mass exterior metric in its ring-delimited analytic scope.
-/
theorem stationary_and_asymptotic_routes_realize_structural_exact_exterior_vacuum_metric_explanation
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.DirectStructuralExactExteriorVacuumMetricExplanationAt
        framework.selectedExactExteriorVacuumMetricModel :=
  framework.selectedExactExteriorVacuumMetricContext
    |>.applicable_route_realizes_structural_exact_exterior_vacuum_metric_explanation
      (framework
        |>.stationary_and_asymptotic_routes_make_shared_exterior_solution_applicable
          stationary asymptotic)

/-!
The source derivation retains the algebraically special diverging null
congruence, complex null-tetrad ansatz, degenerate branch, stationary
axisymmetric Type-D specialization, asymptotically flat transformation, and
ring-delimited analytic scope. These facts are already retained by the two
paper-local established route bundles, not by the shared exterior endpoint.
-/
def kerrExteriorMetricDerivationObtains (framework : Framework T) :
    KerrExteriorMetricDerivation -> Prop
  | .algebraicallySpecialStationaryNullCongruenceAndRingScope =>
      framework.EstablishedStationaryAxisymmetricVacuumMetric ∧
        framework.EstablishedAsymptoticAndAnalyticScope

/-!
Kerr's stationary and asymptotic source routes realize the source-sensitive
structural explanation without consuming an established shared solution or
the ordinary structural explanation.
-/
theorem
    null_congruence_stationary_route_realizes_source_structural_exact_exterior_vacuum_metric_explanation
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
        framework.selectedExactExteriorVacuumMetricModel
        .algebraicallySpecialStationaryNullCongruenceAndRingScope
        framework.kerrExteriorMetricDerivationObtains := by
  have route :=
    framework
      |>.stationary_and_asymptotic_routes_make_shared_exterior_solution_applicable
        stationary asymptotic
  have sourceRealized :
      framework.kerrExteriorMetricDerivationObtains
        .algebraicallySpecialStationaryNullCongruenceAndRingScope :=
    ⟨stationary, asymptotic⟩
  exact
    framework.selectedExactExteriorVacuumMetricContext
      |>.source_derivation_and_applicable_route_realize_source_structural_exact_exterior_vacuum_metric_explanation
        .algebraicallySpecialStationaryNullCongruenceAndRingScope
        framework.kerrExteriorMetricDerivationObtains sourceRealized route

theorem exterior_solution_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (groundingSetup : framework.SharedExteriorVacuumGroundingSetup)
    (theoryUse :
      framework.theoryUsesMetric
        .vacuumGeneralRelativity framework.stationaryMetric)
    (worldRepresentation :
      framework.metricRepresentsWorld
        framework.stationaryMetric .selectedExteriorSpinningMass) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.TheoryModelGroundingAt
        framework.selectedExactExteriorVacuumMetricInterpretation
          .vacuumGeneralRelativity .selectedExteriorSpinningMass
            framework.selectedExactExteriorVacuumMetricModel := by
  apply
    framework.selectedExactExteriorVacuumMetricContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedExactExteriorVacuumMetricInterpretation
  · exact
      framework.paper_setup_realizes_shared_selected_exterior_vacuum_setup
        groundingSetup
  · exact ⟨rfl, theoryUse⟩
  · exact ⟨rfl, worldRepresentation⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem exact_routes_and_grounding_establish_grounded_shared_exterior_solution
    (framework : Framework T)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope)
    (grounding :
      framework.theoryUsesMetric
          .vacuumGeneralRelativity framework.stationaryMetric ∧
        framework.metricRepresentsWorld
          framework.stationaryMetric .selectedExteriorSpinningMass) :
    framework.selectedExactExteriorVacuumMetricContext
      |>.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
        framework.selectedExactExteriorVacuumMetricInterpretation
          .vacuumGeneralRelativity .selectedExteriorSpinningMass
            framework.selectedExactExteriorVacuumMetricModel := by
  apply
    framework.selectedExactExteriorVacuumMetricContext
      |>.established_solution_and_grounding_establish_grounded_solution
        framework.selectedExactExteriorVacuumMetricInterpretation
  · exact
      framework
        |>.stationary_and_asymptotic_routes_establish_shared_exterior_solution
          stationary asymptotic
  · exact
      framework.exterior_solution_model_inputs_establish_theory_model_grounding
        (framework
          |>.stationary_route_supplies_shared_exterior_vacuum_grounding_setup
            stationary)
        grounding.1 grounding.2

theorem grounded_exact_exterior_solution_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedExactExteriorVacuumMetricContext
        |>.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
          framework.selectedExactExteriorVacuumMetricInterpretation
            .vacuumGeneralRelativity .selectedExteriorSpinningMass
              framework.selectedExactExteriorVacuumMetricModel) :
    forall claim : ExactExteriorVacuumMetricClaim,
      ((framework.selectedExactExteriorVacuumMetricContext
        |>.toTheoryModelContext
          framework.selectedExactExteriorVacuumMetricInterpretation)
        |>.theoryEntails
          (ExactExteriorVacuumMetricContext.exteriorVacuumMetricTheoryAt
            Theory.vacuumGeneralRelativity
              framework.selectedExactExteriorVacuumMetricModel) claim ()) ∧
        ((framework.selectedExactExteriorVacuumMetricContext
          |>.toTheoryModelContext
            framework.selectedExactExteriorVacuumMetricInterpretation)
          |>.trueIn
            (ExactExteriorVacuumMetricContext.exteriorVacuumMetricWorldAt
              World.selectedExteriorSpinningMass
                framework.selectedExactExteriorVacuumMetricModel) claim ()) :=
  framework.selectedExactExteriorVacuumMetricContext
    |>.grounded_solution_transfers_all_claims_to_theory_and_world
      framework.selectedExactExteriorVacuumMetricInterpretation grounded

/-! ## Approximation-qualified physical identification -/

def PhysicalIdentificationLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.stationaryMetric .thirdOrderEIH ∧
    framework.metricExpandedAt
        framework.stationaryMetric framework.eihExpansion
          framework.massParameter framework.rotationParameter
            .thirdOrderEIH ∧
      framework.massParameterAssignedOrderTwoAt
          framework.massParameter framework.eihExpansion ∧
        framework.rotationParameterAssignedOrderOneAt
          framework.rotationParameter framework.eihExpansion

def PhysicalIdentificationSetup (framework : Framework T) : Prop :=
  framework.EstablishedAsymptoticAndAnalyticScope ∧
    framework.PhysicalIdentificationLocalSetup

def PhysicalIdentificationCalculation (framework : Framework T) : Prop :=
  framework.PhysicalIdentificationSetup ->
    framework.comparedWithApproximationAt
        framework.eihExpansion framework.thirdOrderEIHApproximation
          .thirdOrderEIH ∧
      framework.parameterIdentifiesQuantityAt
          framework.massParameter framework.physicalMass
            framework.thirdOrderEIHApproximation .thirdOrderEIH ∧
        framework.parameterProductIdentifiesQuantityAt
            framework.massParameter framework.rotationParameter
              framework.axialAngularMomentum
                framework.thirdOrderEIHApproximation .thirdOrderEIH ∧
          framework.noHigherMultipolesInApproximationAt
              framework.stationaryMetric framework.thirdOrderEIHApproximation
                .thirdOrderEIH ∧
            ¬framework.invariantExactMultipoleDefinitionAvailableAt
                framework.stationaryMetric ∧
              ¬framework.exactHigherMultipolesDeterminedAt
                  framework.stationaryMetric ∧
                framework.exactHigherMultipolesExpectedSmallAt
                    framework.stationaryMetric ∧
                  ¬framework.interiorSolutionConstructedAt
                      framework.stationaryMetric ∧
                    framework.interiorSolutionDesiredAt
                      framework.stationaryMetric

def EstablishedQualifiedPhysicalIdentification
    (framework : Framework T) : Prop :=
  framework.PhysicalIdentificationSetup ∧
    framework.PhysicalIdentificationCalculation ∧
      framework.comparedWithApproximationAt
          framework.eihExpansion framework.thirdOrderEIHApproximation
            .thirdOrderEIH ∧
        framework.parameterIdentifiesQuantityAt
            framework.massParameter framework.physicalMass
              framework.thirdOrderEIHApproximation .thirdOrderEIH ∧
          framework.parameterProductIdentifiesQuantityAt
              framework.massParameter framework.rotationParameter
                framework.axialAngularMomentum
                  framework.thirdOrderEIHApproximation .thirdOrderEIH ∧
            framework.noHigherMultipolesInApproximationAt
                framework.stationaryMetric framework.thirdOrderEIHApproximation
                  .thirdOrderEIH ∧
              ¬framework.invariantExactMultipoleDefinitionAvailableAt
                  framework.stationaryMetric ∧
                ¬framework.exactHigherMultipolesDeterminedAt
                    framework.stationaryMetric ∧
                  framework.exactHigherMultipolesExpectedSmallAt
                      framework.stationaryMetric ∧
                    ¬framework.interiorSolutionConstructedAt
                        framework.stationaryMetric ∧
                      framework.interiorSolutionDesiredAt
                        framework.stationaryMetric

theorem eih_comparison_identifies_mass_and_spin_with_qualified_scope
    (framework : Framework T)
    (setup : framework.PhysicalIdentificationSetup)
    (calculation : framework.PhysicalIdentificationCalculation) :
    framework.EstablishedQualifiedPhysicalIdentification := by
  rcases calculation setup with
    ⟨comparison, mass, angularMomentum, noHigherApproximation,
      noInvariantDefinition, noExactDetermination, expectedSmall,
      noInterior, interiorDesired⟩
  exact
    ⟨setup, calculation, comparison, mass, angularMomentum,
      noHigherApproximation, noInvariantDefinition, noExactDetermination,
      expectedSmall, noInterior, interiorDesired⟩

theorem qualified_identification_retains_eih_comparison_and_open_interior_scope
    (framework : Framework T)
    (identification : framework.EstablishedQualifiedPhysicalIdentification) :
    framework.comparedWithApproximationAt
        framework.eihExpansion framework.thirdOrderEIHApproximation
          .thirdOrderEIH ∧
      framework.exactHigherMultipolesExpectedSmallAt
          framework.stationaryMetric ∧
        ¬framework.interiorSolutionConstructedAt
            framework.stationaryMetric ∧
          framework.interiorSolutionDesiredAt
            framework.stationaryMetric := by
  rcases identification with
    ⟨_setup, _calculation, comparison, _mass, _angularMomentum,
      _noHigherApproximation, _noInvariantDefinition, _noExactDetermination,
      expectedSmall, noInterior, interiorDesired⟩
  exact ⟨comparison, expectedSmall, noInterior, interiorDesired⟩

/-! ## Complete scoped assessment and grounding -/

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedDivergingTwistingAnsatz ∧
    framework.EstablishedChoiceAAndMasslessBranch ∧
      framework.EstablishedMassiveIntegrabilityReduction ∧
        framework.EstablishedDegenerateBranchReduction ∧
          framework.EstablishedStationaryAxisymmetricVacuumMetric ∧
            framework.EstablishedAsymptoticAndAnalyticScope ∧
              framework.EstablishedQualifiedPhysicalIdentification

theorem independent_routes_establish_complete_scoped_result
    (framework : Framework T)
    (ansatz : framework.EstablishedDivergingTwistingAnsatz)
    (choiceA : framework.EstablishedChoiceAAndMasslessBranch)
    (massive : framework.EstablishedMassiveIntegrabilityReduction)
    (degenerate : framework.EstablishedDegenerateBranchReduction)
    (stationary : framework.EstablishedStationaryAxisymmetricVacuumMetric)
    (asymptotic : framework.EstablishedAsymptoticAndAnalyticScope)
    (identification : framework.EstablishedQualifiedPhysicalIdentification) :
    framework.CompleteScopedResult :=
  ⟨ansatz, choiceA, massive, degenerate, stationary, asymptotic,
    identification⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesMetric
      .vacuumGeneralRelativity framework.stationaryMetric ∧
    framework.metricRepresentsWorld
      framework.stationaryMetric .selectedExteriorSpinningMass

def TheoryModelGroundedCompleteScopedResult (framework : Framework T) :
    Prop :=
  framework.CompleteScopedResult ∧ framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : Framework T)
    (complete : framework.CompleteScopedResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedCompleteScopedResult :=
  ⟨complete, grounding⟩

namespace Countermodels

/-- A value-level shadow of Kerr's stationary, asymptotic, and EIH data. -/
structure ReducedKerrReadout where
  timeDerivativeValue : Real
  azimuthalDerivativeValue : Real
  vacuumResidualValue : Real
  weylMagnitudeValue : Real
  typeDDiscriminantValue : Real
  rotationImaginaryComponentValue : Real
  stationaryExpressionComponentCount : Nat
  asymptoticExpressionComponentCount : Nat
  implicitRadialRelationSampleCount : Nat
  selectedParameterCount : Nat
  radialCoordinateValue : Real
  polarAngleValue : Real
  massParameterValue : Real
  rotationParameterValue : Real
  retardedTimeDifferentialValue : Real
  radialDifferentialValue : Real
  polarDifferentialValue : Real
  azimuthalDifferentialValue : Real
  stationaryLineElementValue : Real
  cartesianXValue : Real
  cartesianYValue : Real
  cartesianZValue : Real
  cartesianXDifferentialValue : Real
  cartesianYDifferentialValue : Real
  cartesianZDifferentialValue : Real
  timeDifferentialValue : Real
  kerrSchildOneFormValue : Real
  euclideanRadiusValue : Real
  transformedLineElementValue : Real
  asymptoticFlatnessResidualValue : Real
  exteriorRadiusValue : Real
  ringRadiusValue : Real
  ringPlaneHeightValue : Real
  exteriorAnalyticDefectValue : Real
  ringAnalyticDefectValue : Real
  massExpansionOrderValue : Nat
  rotationExpansionOrderValue : Nat
  physicalMassValue : Real
  axialAngularMomentumValue : Real
  approximateHigherMultipoleResidualValue : Real
  exactMultipoleDefinitionSampleCount : Nat
  exactHigherMultipoleResidualValue : Real
  desiredInteriorBoundaryRadiusValue : Real
  constructedInteriorSampleCount : Nat
  interiorMatchingResidualValue : Real
  worldMassValue : Real
  worldAxialAngularMomentumValue : Real

def stationaryAt (readout : ReducedKerrReadout) : Prop :=
  readout.timeDerivativeValue = 0

def axiallySymmetricAt (readout : ReducedKerrReadout) : Prop :=
  readout.azimuthalDerivativeValue = 0

def vacuumEquationSatisfiedAt (readout : ReducedKerrReadout) : Prop :=
  readout.vacuumResidualValue = 0

def exactTypeDVacuumMetricAt (readout : ReducedKerrReadout) : Prop :=
  0 < readout.weylMagnitudeValue ∧
    readout.typeDDiscriminantValue = 0 ∧
      vacuumEquationSatisfiedAt readout

def rotationParameterRealAt (readout : ReducedKerrReadout) : Prop :=
  readout.rotationImaginaryComponentValue = 0

def namedExactMetricExpressionCalculated
    (readout : ReducedKerrReadout) : Prop :=
  0 < readout.stationaryExpressionComponentCount

def stationaryLineElementFormulaRetained
    (readout : ReducedKerrReadout) : Prop :=
  let rhoSquared :=
    readout.radialCoordinateValue ^ 2 +
      readout.rotationParameterValue ^ 2 *
        Real.cos readout.polarAngleValue ^ 2
  rhoSquared ≠ 0 ∧
    readout.stationaryLineElementValue =
      rhoSquared *
          (readout.polarDifferentialValue ^ 2 +
            Real.sin readout.polarAngleValue ^ 2 *
              readout.azimuthalDifferentialValue ^ 2) +
        2 *
            (readout.retardedTimeDifferentialValue +
              readout.rotationParameterValue *
                Real.sin readout.polarAngleValue ^ 2 *
                  readout.azimuthalDifferentialValue) *
            (readout.radialDifferentialValue +
              readout.rotationParameterValue *
                Real.sin readout.polarAngleValue ^ 2 *
                  readout.azimuthalDifferentialValue) -
          (1 -
            2 * readout.massParameterValue *
              readout.radialCoordinateValue / rhoSquared) *
            (readout.retardedTimeDifferentialValue +
              readout.rotationParameterValue *
                Real.sin readout.polarAngleValue ^ 2 *
                  readout.azimuthalDifferentialValue) ^ 2

def namedTransformedMetricExpressionCalculated
    (readout : ReducedKerrReadout) : Prop :=
  0 < readout.asymptoticExpressionComponentCount

def asymptoticKerrSchildFormulaRetained
    (readout : ReducedKerrReadout) : Prop :=
  let r := readout.radialCoordinateValue
  let a := readout.rotationParameterValue
  let denominator := r ^ 4 + a ^ 2 * readout.cartesianZValue ^ 2
  denominator ≠ 0 ∧
    (r ^ 2 + a ^ 2) * r * readout.kerrSchildOneFormValue =
      r ^ 2 *
          (readout.cartesianXValue * readout.cartesianXDifferentialValue +
            readout.cartesianYValue *
              readout.cartesianYDifferentialValue) +
        a * r *
            (readout.cartesianXValue *
                readout.cartesianYDifferentialValue -
              readout.cartesianYValue *
                readout.cartesianXDifferentialValue) +
          (r ^ 2 + a ^ 2) *
            (readout.cartesianZValue *
                readout.cartesianZDifferentialValue +
              r * readout.timeDifferentialValue) ∧
      readout.transformedLineElementValue =
        readout.cartesianXDifferentialValue ^ 2 +
          readout.cartesianYDifferentialValue ^ 2 +
            readout.cartesianZDifferentialValue ^ 2 -
              readout.timeDifferentialValue ^ 2 +
                (2 * readout.massParameterValue * r ^ 3 / denominator) *
                  readout.kerrSchildOneFormValue ^ 2

def selectedParameter (readout : ReducedKerrReadout) : Prop :=
  0 < readout.selectedParameterCount

def physicallyIdentified (readout : ReducedKerrReadout) : Prop :=
  readout.massExpansionOrderValue = 2 ∧
    readout.rotationExpansionOrderValue = 1 ∧
      readout.massParameterValue = readout.physicalMassValue ∧
        readout.massParameterValue * readout.rotationParameterValue =
          readout.axialAngularMomentumValue

def candidateAsymptoticallyFlat (readout : ReducedKerrReadout) : Prop :=
  readout.asymptoticFlatnessResidualValue = 0

def candidateHasImplicitRadialRelation
    (readout : ReducedKerrReadout) : Prop :=
  0 < readout.implicitRadialRelationSampleCount

def candidateHasRadialQuarticFormula
    (readout : ReducedKerrReadout) : Prop :=
  readout.euclideanRadiusValue ^ 2 =
      readout.cartesianXValue ^ 2 + readout.cartesianYValue ^ 2 +
        readout.cartesianZValue ^ 2 ∧
    readout.radialCoordinateValue ^ 4 -
        (readout.euclideanRadiusValue ^ 2 -
          readout.rotationParameterValue ^ 2) *
          readout.radialCoordinateValue ^ 2 -
        readout.rotationParameterValue ^ 2 *
          readout.cartesianZValue ^ 2 = 0

def analyticExteriorEstablished (readout : ReducedKerrReadout) : Prop :=
  0 ≤ readout.rotationParameterValue ∧
    readout.rotationParameterValue < readout.exteriorRadiusValue ∧
      readout.ringRadiusValue = readout.rotationParameterValue ∧
        readout.ringPlaneHeightValue = 0 ∧
          readout.exteriorAnalyticDefectValue = 0

def globallyAnalytic (readout : ReducedKerrReadout) : Prop :=
  readout.exteriorAnalyticDefectValue = 0 ∧
    readout.ringAnalyticDefectValue = 0

def approximationMultipoleResultEstablished
    (readout : ReducedKerrReadout) : Prop :=
  readout.massExpansionOrderValue = 2 ∧
    readout.rotationExpansionOrderValue = 1 ∧
      readout.approximateHigherMultipoleResidualValue = 0

def exactInvariantMultipoleResultEstablished
    (readout : ReducedKerrReadout) : Prop :=
  0 < readout.exactMultipoleDefinitionSampleCount ∧
    readout.exactHigherMultipoleResidualValue = 0

def interiorDesired (readout : ReducedKerrReadout) : Prop :=
  0 < readout.desiredInteriorBoundaryRadiusValue

def interiorConstructed (readout : ReducedKerrReadout) : Prop :=
  0 < readout.constructedInteriorSampleCount ∧
    readout.interiorMatchingResidualValue = 0

def technicalRouteComplete (readout : ReducedKerrReadout) : Prop :=
  stationaryAt readout ∧ axiallySymmetricAt readout ∧
    exactTypeDVacuumMetricAt readout ∧ rotationParameterRealAt readout ∧
      namedExactMetricExpressionCalculated readout ∧
        stationaryLineElementFormulaRetained readout ∧
          namedTransformedMetricExpressionCalculated readout ∧
            asymptoticKerrSchildFormulaRetained readout ∧
              candidateAsymptoticallyFlat readout ∧
                candidateHasImplicitRadialRelation readout ∧
                  candidateHasRadialQuarticFormula readout ∧
                    analyticExteriorEstablished readout

def theoryWorldGrounded (readout : ReducedKerrReadout) : Prop :=
  readout.massParameterValue = readout.worldMassValue ∧
    readout.massParameterValue * readout.rotationParameterValue =
      readout.worldAxialAngularMomentumValue

def completeReducedKerrReadout : ReducedKerrReadout where
  timeDerivativeValue := 0
  azimuthalDerivativeValue := 0
  vacuumResidualValue := 0
  weylMagnitudeValue := 1
  typeDDiscriminantValue := 0
  rotationImaginaryComponentValue := 0
  stationaryExpressionComponentCount := 4
  asymptoticExpressionComponentCount := 4
  implicitRadialRelationSampleCount := 1
  selectedParameterCount := 2
  radialCoordinateValue := 1
  polarAngleValue := 0
  massParameterValue := 0
  rotationParameterValue := 0
  retardedTimeDifferentialValue := 1
  radialDifferentialValue := 0
  polarDifferentialValue := 0
  azimuthalDifferentialValue := 0
  stationaryLineElementValue := -1
  cartesianXValue := 1
  cartesianYValue := 0
  cartesianZValue := 0
  cartesianXDifferentialValue := 0
  cartesianYDifferentialValue := 0
  cartesianZDifferentialValue := 0
  timeDifferentialValue := 1
  kerrSchildOneFormValue := 1
  euclideanRadiusValue := 1
  transformedLineElementValue := -1
  asymptoticFlatnessResidualValue := 0
  exteriorRadiusValue := 2
  ringRadiusValue := 0
  ringPlaneHeightValue := 0
  exteriorAnalyticDefectValue := 0
  ringAnalyticDefectValue := 1
  massExpansionOrderValue := 2
  rotationExpansionOrderValue := 1
  physicalMassValue := 0
  axialAngularMomentumValue := 0
  approximateHigherMultipoleResidualValue := 0
  exactMultipoleDefinitionSampleCount := 0
  exactHigherMultipoleResidualValue := 1
  desiredInteriorBoundaryRadiusValue := 1
  constructedInteriorSampleCount := 0
  interiorMatchingResidualValue := 1
  worldMassValue := 0
  worldAxialAngularMomentumValue := 0

def stationaryAndAxialWithoutVacuum : ReducedKerrReadout :=
  { completeReducedKerrReadout with vacuumResidualValue := 1 }

def exactMetricWithoutRealRotation : ReducedKerrReadout :=
  { completeReducedKerrReadout with rotationImaginaryComponentValue := 1 }

def namedStationaryWithoutLineElement : ReducedKerrReadout :=
  { completeReducedKerrReadout with stationaryLineElementValue := 0 }

def namedTransformedWithoutKerrSchild : ReducedKerrReadout :=
  { completeReducedKerrReadout with transformedLineElementValue := 0 }

def selectedParametersWithoutIdentification : ReducedKerrReadout :=
  { completeReducedKerrReadout with physicalMassValue := 1 }

def flatWithoutRadialRelation : ReducedKerrReadout :=
  { completeReducedKerrReadout with implicitRadialRelationSampleCount := 0 }

def namedRadialWithoutQuartic : ReducedKerrReadout :=
  { completeReducedKerrReadout with radialCoordinateValue := 2 }

def exteriorWithExceptionalRing : ReducedKerrReadout :=
  { completeReducedKerrReadout with
      rotationParameterValue := 1, ringRadiusValue := 1 }

def approximationWithoutExactInvariant : ReducedKerrReadout :=
  completeReducedKerrReadout

def desiredInteriorWithoutConstruction : ReducedKerrReadout :=
  completeReducedKerrReadout

def technicalWithoutGrounding : ReducedKerrReadout :=
  { completeReducedKerrReadout with worldMassValue := 1 }

theorem stationary_and_axial_labels_do_not_supply_vacuum_equation :
    Exists fun readout =>
      stationaryAt readout ∧ axiallySymmetricAt readout ∧
        ¬vacuumEquationSatisfiedAt readout := by
  refine ⟨stationaryAndAxialWithoutVacuum, ?_⟩
  norm_num [stationaryAt, axiallySymmetricAt, vacuumEquationSatisfiedAt,
    stationaryAndAxialWithoutVacuum, completeReducedKerrReadout]

theorem exact_type_d_vacuum_metric_does_not_supply_real_rotation_parameter :
    Exists fun readout =>
      exactTypeDVacuumMetricAt readout ∧
        ¬rotationParameterRealAt readout := by
  refine ⟨exactMetricWithoutRealRotation, ?_⟩
  norm_num [exactTypeDVacuumMetricAt, vacuumEquationSatisfiedAt,
    rotationParameterRealAt, exactMetricWithoutRealRotation,
    completeReducedKerrReadout]

theorem
    named_exact_metric_expression_does_not_supply_stationary_line_element_formula :
    namedExactMetricExpressionCalculated namedStationaryWithoutLineElement ∧
      ¬stationaryLineElementFormulaRetained
        namedStationaryWithoutLineElement := by
  norm_num [namedExactMetricExpressionCalculated,
    stationaryLineElementFormulaRetained, namedStationaryWithoutLineElement,
    completeReducedKerrReadout]

theorem
    named_transformed_metric_expression_does_not_supply_equation_five_kerr_schild_formula :
    namedTransformedMetricExpressionCalculated
        namedTransformedWithoutKerrSchild ∧
      ¬asymptoticKerrSchildFormulaRetained
        namedTransformedWithoutKerrSchild := by
  norm_num [namedTransformedMetricExpressionCalculated,
    asymptoticKerrSchildFormulaRetained, namedTransformedWithoutKerrSchild,
    completeReducedKerrReadout]

theorem selected_parameter_does_not_supply_physical_identification :
    Exists fun readout =>
      selectedParameter readout ∧ ¬physicallyIdentified readout := by
  refine ⟨selectedParametersWithoutIdentification, ?_⟩
  norm_num [selectedParameter, physicallyIdentified,
    selectedParametersWithoutIdentification, completeReducedKerrReadout]

theorem asymptotic_flatness_does_not_supply_implicit_radial_relation :
    Exists fun readout =>
      candidateAsymptoticallyFlat readout ∧
        ¬candidateHasImplicitRadialRelation readout := by
  refine ⟨flatWithoutRadialRelation, ?_⟩
  norm_num [candidateAsymptoticallyFlat,
    candidateHasImplicitRadialRelation, flatWithoutRadialRelation,
    completeReducedKerrReadout]

theorem
    named_implicit_radial_relation_does_not_supply_quartic_formula :
    candidateHasImplicitRadialRelation namedRadialWithoutQuartic ∧
      ¬candidateHasRadialQuarticFormula namedRadialWithoutQuartic := by
  norm_num [candidateHasImplicitRadialRelation,
    candidateHasRadialQuarticFormula, namedRadialWithoutQuartic,
    completeReducedKerrReadout]
  intro impossibleQuartic
  exact (by norm_num : (12 : Real) ≠ 0) impossibleQuartic

theorem analytic_exterior_does_not_establish_global_analyticity :
    analyticExteriorEstablished exteriorWithExceptionalRing ∧
      ¬globallyAnalytic exteriorWithExceptionalRing := by
  norm_num [analyticExteriorEstablished, globallyAnalytic,
    exteriorWithExceptionalRing, completeReducedKerrReadout]

theorem approximation_multipole_result_does_not_supply_exact_invariant_result :
    approximationMultipoleResultEstablished
        approximationWithoutExactInvariant ∧
      ¬exactInvariantMultipoleResultEstablished
        approximationWithoutExactInvariant := by
  norm_num [approximationMultipoleResultEstablished,
    exactInvariantMultipoleResultEstablished,
    approximationWithoutExactInvariant, completeReducedKerrReadout]

theorem desired_interior_does_not_supply_constructed_interior :
    Exists fun readout =>
      interiorDesired readout ∧ ¬interiorConstructed readout := by
  refine ⟨desiredInteriorWithoutConstruction, ?_⟩
  norm_num [interiorDesired, interiorConstructed,
    desiredInteriorWithoutConstruction, completeReducedKerrReadout]

theorem completed_technical_routes_do_not_supply_theory_model_grounding :
    Exists fun readout =>
      technicalRouteComplete readout ∧ ¬theoryWorldGrounded readout := by
  refine ⟨technicalWithoutGrounding, ?_⟩
  norm_num [technicalRouteComplete, stationaryAt, axiallySymmetricAt,
    exactTypeDVacuumMetricAt, vacuumEquationSatisfiedAt,
    rotationParameterRealAt, namedExactMetricExpressionCalculated,
    stationaryLineElementFormulaRetained,
    namedTransformedMetricExpressionCalculated,
    asymptoticKerrSchildFormulaRetained, candidateAsymptoticallyFlat,
    candidateHasImplicitRadialRelation, candidateHasRadialQuarticFormula,
    analyticExteriorEstablished, theoryWorldGrounded,
    technicalWithoutGrounding, completeReducedKerrReadout]

end Countermodels

end Framework

end PhysicsLogic.Papers.Kerr1963
