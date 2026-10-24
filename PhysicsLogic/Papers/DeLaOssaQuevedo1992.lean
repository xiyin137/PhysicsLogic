import PhysicsLogic.Framework.ParentActionDualReduction
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of de la Ossa and Quevedo's Non-Abelian Duality Paper

This module parses the available original-author revision of *Duality
Symmetries from Non-Abelian Isometries in String Theory*. It separates the
abelian review, non-abelian parent-action construction, path-integral measure
and dilaton correction, explicit SO(N) examples, black-hole applications, and
the unresolved global-equivalence problem.

Functional determinants, gauge fixing, background-field formulas, Killing
equations, and string equations remain explicit proposition-valued inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DeLaOssaQuevedo1992

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

inductive DeLaOssaQuevedoTheory where
  | nonAbelianSigmaModelDuality

inductive DeLaOssaQuevedoWorld where
  | selectedNonAbelianStringBackground

/-- Typed source route for the local nonabelian parent path integral. -/
inductive DeLaOssaQuevedoParentActionDerivation where
  | nonAbelianParentPathIntegralEliminations

structure DeLaOssaQuevedoTypes where
  Description : Type u
  System : Type u
  Action : Type u
  SymmetryGroup : Type u
  LieIndex : Type u
  GaugeField : Type u
  Multiplier : Type u
  Background : Type u
  Determinant : Type u
  Measure : Type u
  Dilaton : Type u
  Equation : Type u
  Geometry : Type u
  Regime : Type u

structure DeLaOssaQuevedoFramework (T : DeLaOssaQuevedoTypes) where
  originalDescription : T.Description
  dualDescription : T.Description
  selectedSystem : T.System
  originalAction : T.Action
  abelianParentAction : T.Action
  abelianDualAction : T.Action
  nonAbelianParentAction : T.Action
  nonAbelianDualAction : T.Action
  selectedIsometryGroup : T.SymmetryGroup
  selectedSubgroup : T.SymmetryGroup
  selectedGaugeField : T.GaugeField
  selectedMultiplier : T.Multiplier
  originalBackground : T.Background
  dualBackground : T.Background
  fieldDeterminant : T.Determinant
  fadeevPopovDeterminant : T.Determinant
  originalMeasure : T.Measure
  dualMeasure : T.Measure
  originalDilaton : T.Dilaton
  dualDilaton : T.Dilaton
  leadingStringEquations : T.Equation
  sphericalGeometry : T.Geometry
  dualGeometry : T.Geometry
  abelianRegime : T.Regime
  localNonAbelianRegime : T.Regime
  oneLoopRegime : T.Regime
  exampleRegime : T.Regime
  blackHoleRegime : T.Regime
  globalRegime : T.Regime

  validity : ValidityContext T.Description T.Regime

  selectedLieIndices : Finset T.LieIndex
  alphaPrimeValue : Real
  worldsheetMeasure : MeasureTheory.Measure (Real × Real)
  holomorphicGaugeComponentValueAt :
    T.GaugeField -> T.LieIndex -> Real -> Real -> Real
  antiholomorphicGaugeComponentValueAt :
    T.GaugeField -> T.LieIndex -> Real -> Real -> Real
  structureConstantValueAt :
    T.LieIndex -> T.LieIndex -> T.LieIndex -> Real
  curvatureComponentValueAt :
    T.GaugeField -> T.LieIndex -> Real -> Real -> Real
  multiplierComponentValueAt :
    T.Multiplier -> T.LieIndex -> Real -> Real -> Real
  gaugedActionValueAt : T.Action -> Real
  actionValueAt : T.Action -> Real
  hComponentValueAt :
    T.Multiplier -> T.LieIndex -> Real -> Real -> Real
  barHComponentValueAt :
    T.Multiplier -> T.LieIndex -> Real -> Real -> Real
  inverseFComponentValueAt :
    T.Multiplier -> T.LieIndex -> T.LieIndex -> Real -> Real -> Real
  determinantValueAt : T.Determinant -> Real
  dilatonValueAt : T.Dilaton -> Real

  systemDescribedByAt :
    T.System -> T.Description -> T.Action -> T.Regime -> Prop
  sigmaModelActionAt :
    T.Action -> T.Background -> T.System -> T.Regime -> Prop
  abelianIsometryGroupAt :
    T.SymmetryGroup -> T.Action -> T.Regime -> Prop
  nonAbelianIsometryGroupAt :
    T.SymmetryGroup -> T.Action -> T.Regime -> Prop
  subgroupOfAt :
    T.SymmetryGroup -> T.SymmetryGroup -> T.Regime -> Prop
  parentActionGaugesSubgroupAt :
    T.Action -> T.SymmetryGroup -> T.Action -> T.Regime -> Prop
  multiplierConstrainsNonAbelianFlatnessAt :
    T.Multiplier -> T.GaugeField -> T.Action -> T.Regime -> Prop
  parentPathIntegralConstructedAt :
    T.Action -> T.GaugeField -> T.Multiplier -> T.Regime -> Prop
  gaugeFixingAdmissibleAt :
    T.GaugeField -> T.SymmetryGroup -> T.Action -> T.Regime -> Prop
  integratingOutMultiplierRecoversAt :
    T.Multiplier -> T.Action -> T.Action -> T.Regime -> Prop
  integratingOutGaugeFieldsProducesAt :
    T.GaugeField -> T.Action -> T.Action -> T.Regime -> Prop
  dualActionFormulaCalculatedAt :
    T.Action -> T.Background -> T.Regime -> Prop

  fieldIntegrationDeterminantCalculatedAt :
    T.Determinant -> T.GaugeField -> T.Action -> T.Regime -> Prop
  gaugeFixingDeterminantCalculatedAt :
    T.Determinant -> T.SymmetryGroup -> T.Action -> T.Regime -> Prop
  dualMeasureCalculatedAt :
    T.Measure -> T.Determinant -> T.Determinant -> T.Regime -> Prop
  dilatonShiftCalculatedAt :
    T.Dilaton -> T.Dilaton -> T.Determinant -> T.Regime -> Prop
  leadingConformalInvarianceRetainedAt :
    T.Action -> T.Dilaton -> T.Regime -> Prop

  soNIsometryAt : T.SymmetryGroup -> T.Geometry -> T.Regime -> Prop
  explicitSONDualCalculatedAt :
    T.Geometry -> T.Geometry -> T.Action -> T.Regime -> Prop
  abelianCaseRecoversRadiusInversionAt :
    T.Action -> T.Regime -> Prop
  originalIsometryLostInDualAt :
    T.SymmetryGroup -> T.Geometry -> T.Regime -> Prop
  dualMayHaveNoContinuousIsometryAt : T.Geometry -> T.Regime -> Prop

  backgroundSolvesAt :
    T.Background -> T.Equation -> T.Regime -> Prop
  dualBlackHoleBackgroundCalculatedAt :
    T.Background -> T.Background -> T.Geometry -> T.Regime -> Prop
  dualBackgroundSolvesLeadingEquationsAt :
    T.Background -> T.Equation -> T.Regime -> Prop
  dualBackgroundNotAsymptoticallyFlatAt :
    T.Background -> T.Regime -> Prop
  dualBackgroundHasNakedSingularityAt :
    T.Background -> T.Regime -> Prop
  smallCurvatureApproximationAt : T.Background -> T.Regime -> Prop
  exactAllOrdersSolutionEstablishedAt : T.Background -> T.Regime -> Prop

  nontrivialWorldsheetConfigurationsAt : T.System -> T.Regime -> Prop
  multiplierRangeKnownAt : T.Multiplier -> T.Regime -> Prop
  globalCFTEquivalenceEstablishedAt :
    T.Description -> T.Description -> T.Regime -> Prop
  equivalenceNotNecessaryAt :
    T.Description -> T.Description -> T.Regime -> Prop
  orbifoldRelationClaimedAt :
    T.Description -> T.Description -> T.Regime -> Prop
  fullDualityGroupKnownAt : T.SymmetryGroup -> T.Regime -> Prop

namespace DeLaOssaQuevedoFramework

variable {T : DeLaOssaQuevedoTypes}

/-- The selected finite Lie-algebra component domain is nonempty. -/
def SelectedLieFormulaDomainAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.selectedLieIndices.Nonempty

/-- The sigma-model normalization uses a positive string slope. -/
def AlphaPrimeFormulaDomainAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  0 < framework.alphaPrimeValue

/--
The selected component of [A, Abar] in the source curvature formula.
The finite sum makes the Lie-algebra contraction visible rather than hiding
it behind a named commutator predicate.
-/
noncomputable def nonAbelianCommutatorComponentValueAt
    (framework : DeLaOssaQuevedoFramework T)
    (alpha : T.LieIndex) (z zbar : Real) : Real :=
  Finset.sum framework.selectedLieIndices fun beta =>
    Finset.sum framework.selectedLieIndices fun gamma =>
      framework.structureConstantValueAt beta gamma alpha *
        framework.holomorphicGaugeComponentValueAt
          framework.selectedGaugeField beta z zbar *
          framework.antiholomorphicGaugeComponentValueAt
            framework.selectedGaugeField gamma z zbar

/--
Original-author v2 p. 6, equation (3.3):
F = d Abar - dbar A + [A, Abar], componentwise for the selected Lie basis.
-/
def EquationThreeThreeCurvatureFormulaAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.SelectedLieFormulaDomainAt ∧
    forall alpha,
      alpha ∈ framework.selectedLieIndices ->
        forall z zbar,
          DifferentiableAt Real
              (fun coordinate =>
                framework.antiholomorphicGaugeComponentValueAt
                  framework.selectedGaugeField alpha coordinate zbar)
              z ∧
            DifferentiableAt Real
                (fun coordinate =>
                  framework.holomorphicGaugeComponentValueAt
                    framework.selectedGaugeField alpha z coordinate)
                zbar ∧
              framework.curvatureComponentValueAt
                  framework.selectedGaugeField alpha z zbar =
                deriv
                    (fun coordinate =>
                      framework.antiholomorphicGaugeComponentValueAt
                        framework.selectedGaugeField alpha coordinate zbar)
                    z -
                  deriv
                      (fun coordinate =>
                        framework.holomorphicGaugeComponentValueAt
                          framework.selectedGaugeField alpha z coordinate)
                      zbar +
                    framework.nonAbelianCommutatorComponentValueAt
                      alpha z zbar

/-- The integrand of the multiplier-flatness term int tr(Lambda F). -/
noncomputable def multiplierCurvatureIntegrandValueAt
    (framework : DeLaOssaQuevedoFramework T) (point : Real × Real) : Real :=
  Finset.sum framework.selectedLieIndices fun alpha =>
    framework.multiplierComponentValueAt framework.selectedMultiplier
        alpha point.1 point.2 *
      framework.curvatureComponentValueAt framework.selectedGaugeField
        alpha point.1 point.2

/-- The selected worldsheet integral of the multiplier-flatness term. -/
noncomputable def multiplierCurvatureTermValueAt
    (framework : DeLaOssaQuevedoFramework T) : Real :=
  MeasureTheory.integral framework.worldsheetMeasure
    framework.multiplierCurvatureIntegrandValueAt

/--
Original-author v2 p. 6, equation (3.2), retained as the selected parent
action equality with the actual multiplier-curvature integral.
-/
def EquationThreeTwoMultiplierConstraintFormulaAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EquationThreeThreeCurvatureFormulaAt ∧
    MeasureTheory.Integrable
        framework.multiplierCurvatureIntegrandValueAt
        framework.worldsheetMeasure ∧
      framework.actionValueAt framework.nonAbelianParentAction =
        framework.gaugedActionValueAt framework.nonAbelianParentAction +
          framework.multiplierCurvatureTermValueAt

/--
The selected Lie-index contraction bar h_alpha (f^-1)^(alpha beta) h_beta
appearing after gauge-field elimination.
-/
noncomputable def predualContractionIntegrandValueAt
    (framework : DeLaOssaQuevedoFramework T) (point : Real × Real) : Real :=
  Finset.sum framework.selectedLieIndices fun alpha =>
    Finset.sum framework.selectedLieIndices fun beta =>
      framework.barHComponentValueAt framework.selectedMultiplier
          alpha point.1 point.2 *
        framework.inverseFComponentValueAt framework.selectedMultiplier
            alpha beta point.1 point.2 *
          framework.hComponentValueAt framework.selectedMultiplier
            beta point.1 point.2

/-- The selected worldsheet integral in the predual action. -/
noncomputable def predualContractionTermValueAt
    (framework : DeLaOssaQuevedoFramework T) : Real :=
  MeasureTheory.integral framework.worldsheetMeasure
    framework.predualContractionIntegrandValueAt

/--
Original-author v2 p. 7, equation (3.10):
S' = S - (4 pi alpha')^-1 int bar h f^-1 h.
-/
def EquationThreeTenPredualActionFormulaAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.SelectedLieFormulaDomainAt ∧
    framework.AlphaPrimeFormulaDomainAt ∧
      MeasureTheory.Integrable
          framework.predualContractionIntegrandValueAt
          framework.worldsheetMeasure ∧
        framework.actionValueAt framework.nonAbelianDualAction =
          framework.actionValueAt framework.originalAction -
            (1 / (4 * Real.pi * framework.alphaPrimeValue)) *
              framework.predualContractionTermValueAt

/--
Original-author v2 p. 7, equation (3.15): the determinant generated by the
gauge-field integral shifts the dilaton.
-/
def EquationThreeFifteenDilatonShiftFormulaAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  0 < framework.determinantValueAt framework.fieldDeterminant ∧
    framework.dilatonValueAt framework.dualDilaton =
      framework.dilatonValueAt framework.originalDilaton -
        Real.log (framework.determinantValueAt framework.fieldDeterminant)

/-- Literal local formulas retained across the parent and measure routes. -/
def EquationsThreeTwoThreeTenAndFifteenFormulaAt
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EquationThreeThreeCurvatureFormulaAt ∧
    framework.EquationThreeTwoMultiplierConstraintFormulaAt ∧
      framework.EquationThreeTenPredualActionFormulaAt ∧
        framework.EquationThreeFifteenDilatonShiftFormulaAt

def toValidityContext (framework : DeLaOssaQuevedoFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

def AbelianReviewSetup (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.validity.validAt
      framework.originalDescription framework.abelianRegime ∧
    framework.systemDescribedByAt
      framework.selectedSystem framework.originalDescription
        framework.originalAction framework.abelianRegime ∧
    framework.abelianIsometryGroupAt
      framework.selectedSubgroup framework.originalAction
        framework.abelianRegime ∧
    framework.parentActionGaugesSubgroupAt
      framework.abelianParentAction framework.selectedSubgroup
        framework.originalAction framework.abelianRegime

def AbelianReviewCalculation
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.AbelianReviewSetup ->
    framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.abelianParentAction
          framework.originalAction framework.abelianRegime ∧
      framework.integratingOutGaugeFieldsProducesAt
        framework.selectedGaugeField framework.abelianParentAction
          framework.abelianDualAction framework.abelianRegime

def EstablishedAbelianReview
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.AbelianReviewSetup ∧
    framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.abelianParentAction
          framework.originalAction framework.abelianRegime ∧
      framework.integratingOutGaugeFieldsProducesAt
        framework.selectedGaugeField framework.abelianParentAction
          framework.abelianDualAction framework.abelianRegime

theorem abelian_first_order_review_recovers_original_and_dual_actions
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.AbelianReviewSetup)
    (calculation : framework.AbelianReviewCalculation) :
    framework.EstablishedAbelianReview :=
  ⟨setup, calculation setup⟩

def NonAbelianParentLocalSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.validity.validAt
      framework.originalDescription framework.localNonAbelianRegime ∧
    framework.systemDescribedByAt
      framework.selectedSystem framework.originalDescription
        framework.originalAction framework.localNonAbelianRegime ∧
    framework.sigmaModelActionAt
      framework.originalAction framework.originalBackground
        framework.selectedSystem framework.localNonAbelianRegime ∧
    framework.nonAbelianIsometryGroupAt
      framework.selectedIsometryGroup framework.originalAction
        framework.localNonAbelianRegime ∧
    framework.subgroupOfAt
      framework.selectedSubgroup framework.selectedIsometryGroup
        framework.localNonAbelianRegime ∧
    framework.parentActionGaugesSubgroupAt
      framework.nonAbelianParentAction framework.selectedSubgroup
        framework.originalAction framework.localNonAbelianRegime ∧
    framework.multiplierConstrainsNonAbelianFlatnessAt
      framework.selectedMultiplier framework.selectedGaugeField
        framework.nonAbelianParentAction framework.localNonAbelianRegime ∧
    framework.gaugeFixingAdmissibleAt
      framework.selectedGaugeField framework.selectedSubgroup
        framework.nonAbelianParentAction framework.localNonAbelianRegime

def NonAbelianParentSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedAbelianReview ∧
    framework.NonAbelianParentLocalSetup

def NonAbelianParentConstruction
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.NonAbelianParentSetup ->
    framework.parentPathIntegralConstructedAt
      framework.nonAbelianParentAction framework.selectedGaugeField
        framework.selectedMultiplier framework.localNonAbelianRegime ∧
      framework.EquationThreeThreeCurvatureFormulaAt ∧
        framework.EquationThreeTwoMultiplierConstraintFormulaAt

def NonAbelianParentCalculation
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.NonAbelianParentSetup ->
    framework.parentPathIntegralConstructedAt
      framework.nonAbelianParentAction framework.selectedGaugeField
        framework.selectedMultiplier framework.localNonAbelianRegime ->
      framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.nonAbelianParentAction
          framework.originalAction framework.localNonAbelianRegime ∧
      framework.integratingOutGaugeFieldsProducesAt
        framework.selectedGaugeField framework.nonAbelianParentAction
          framework.nonAbelianDualAction framework.localNonAbelianRegime ∧
      framework.dualActionFormulaCalculatedAt
        framework.nonAbelianDualAction framework.dualBackground
          framework.localNonAbelianRegime ∧
        framework.EquationThreeTenPredualActionFormulaAt

def EstablishedNonAbelianParentDualReduction
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.NonAbelianParentSetup ∧
    framework.parentPathIntegralConstructedAt
        framework.nonAbelianParentAction framework.selectedGaugeField
          framework.selectedMultiplier framework.localNonAbelianRegime ∧
      framework.EquationThreeThreeCurvatureFormulaAt ∧
      framework.EquationThreeTwoMultiplierConstraintFormulaAt ∧
      framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.nonAbelianParentAction
          framework.originalAction framework.localNonAbelianRegime ∧
      framework.integratingOutGaugeFieldsProducesAt
        framework.selectedGaugeField framework.nonAbelianParentAction
          framework.nonAbelianDualAction framework.localNonAbelianRegime ∧
      framework.dualActionFormulaCalculatedAt
        framework.nonAbelianDualAction framework.dualBackground
          framework.localNonAbelianRegime ∧
        framework.EquationThreeTenPredualActionFormulaAt

/--
The source relation retains the nonabelian setup, parent path-integral
construction, and elimination calculation. It contains no established shared
reduction or global-equivalence conclusion.
-/
def DeLaOssaQuevedoParentActionDerivationObtains
    (framework : DeLaOssaQuevedoFramework T) :
    DeLaOssaQuevedoParentActionDerivation -> Prop
  | .nonAbelianParentPathIntegralEliminations =>
      framework.NonAbelianParentSetup ∧
        framework.NonAbelianParentConstruction ∧
          framework.NonAbelianParentCalculation

theorem nonabelian_parent_path_integral_yields_local_original_and_dual_reductions
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (construction : framework.NonAbelianParentConstruction)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.EstablishedNonAbelianParentDualReduction := by
  rcases construction setup with
    ⟨parent, curvatureFormula, multiplierFormula⟩
  rcases calculation setup parent with
    ⟨original, dual, dualFormula, predualFormula⟩
  exact
    ⟨setup, parent, curvatureFormula, multiplierFormula, original, dual,
      dualFormula, predualFormula⟩

theorem abelian_review_and_local_data_establish_nonabelian_parent_setup
    (framework : DeLaOssaQuevedoFramework T)
    (abelian : framework.EstablishedAbelianReview)
    (localSetup : framework.NonAbelianParentLocalSetup) :
    framework.NonAbelianParentSetup :=
  ⟨abelian, localSetup⟩

theorem parent_construction_applies_to_selected_nonabelian_setup
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (construction : framework.NonAbelianParentConstruction) :
    framework.parentPathIntegralConstructedAt
        framework.nonAbelianParentAction framework.selectedGaugeField
          framework.selectedMultiplier framework.localNonAbelianRegime ∧
      framework.EquationThreeThreeCurvatureFormulaAt ∧
        framework.EquationThreeTwoMultiplierConstraintFormulaAt :=
  construction setup

theorem parent_calculation_recovers_original_action
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (parent :
      framework.parentPathIntegralConstructedAt
        framework.nonAbelianParentAction framework.selectedGaugeField
          framework.selectedMultiplier framework.localNonAbelianRegime)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.integratingOutMultiplierRecoversAt
      framework.selectedMultiplier framework.nonAbelianParentAction
        framework.originalAction framework.localNonAbelianRegime :=
  (calculation setup parent).1

theorem parent_calculation_constructs_dual_action
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (parent :
      framework.parentPathIntegralConstructedAt
        framework.nonAbelianParentAction framework.selectedGaugeField
          framework.selectedMultiplier framework.localNonAbelianRegime)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.integratingOutGaugeFieldsProducesAt
        framework.selectedGaugeField framework.nonAbelianParentAction
          framework.nonAbelianDualAction framework.localNonAbelianRegime ∧
      framework.dualActionFormulaCalculatedAt
        framework.nonAbelianDualAction framework.dualBackground
          framework.localNonAbelianRegime ∧
        framework.EquationThreeTenPredualActionFormulaAt :=
  (calculation setup parent).2

theorem selected_parent_outputs_establish_local_dual_reduction
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (parent :
      framework.parentPathIntegralConstructedAt
          framework.nonAbelianParentAction framework.selectedGaugeField
            framework.selectedMultiplier framework.localNonAbelianRegime ∧
        framework.EquationThreeThreeCurvatureFormulaAt ∧
          framework.EquationThreeTwoMultiplierConstraintFormulaAt)
    (original :
      framework.integratingOutMultiplierRecoversAt
        framework.selectedMultiplier framework.nonAbelianParentAction
          framework.originalAction framework.localNonAbelianRegime)
    (dual :
      framework.integratingOutGaugeFieldsProducesAt
          framework.selectedGaugeField framework.nonAbelianParentAction
            framework.nonAbelianDualAction framework.localNonAbelianRegime ∧
        framework.dualActionFormulaCalculatedAt
          framework.nonAbelianDualAction framework.dualBackground
            framework.localNonAbelianRegime ∧
          framework.EquationThreeTenPredualActionFormulaAt) :
    framework.EstablishedNonAbelianParentDualReduction :=
  ⟨setup, parent.1, parent.2.1, parent.2.2, original, dual.1,
    dual.2.1, dual.2.2⟩

def MeasureAndDilatonLocalSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.validity.validAt
    framework.dualDescription framework.oneLoopRegime

def MeasureAndDilatonSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedNonAbelianParentDualReduction ∧
    framework.MeasureAndDilatonLocalSetup

def MeasureAndDilatonCalculation
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.MeasureAndDilatonSetup ->
    framework.fieldIntegrationDeterminantCalculatedAt
        framework.fieldDeterminant framework.selectedGaugeField
          framework.nonAbelianParentAction framework.oneLoopRegime ∧
      framework.gaugeFixingDeterminantCalculatedAt
        framework.fadeevPopovDeterminant framework.selectedSubgroup
          framework.nonAbelianParentAction framework.oneLoopRegime ∧
      framework.dualMeasureCalculatedAt
        framework.dualMeasure framework.fieldDeterminant
          framework.fadeevPopovDeterminant framework.oneLoopRegime ∧
      framework.dilatonShiftCalculatedAt
        framework.originalDilaton framework.dualDilaton
          framework.fieldDeterminant framework.oneLoopRegime ∧
      framework.leadingConformalInvarianceRetainedAt
        framework.nonAbelianDualAction framework.dualDilaton
          framework.oneLoopRegime ∧
        framework.EquationThreeFifteenDilatonShiftFormulaAt

def EstablishedMeasureAndDilaton
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.MeasureAndDilatonSetup ∧
    framework.fieldIntegrationDeterminantCalculatedAt
        framework.fieldDeterminant framework.selectedGaugeField
          framework.nonAbelianParentAction framework.oneLoopRegime ∧
      framework.gaugeFixingDeterminantCalculatedAt
        framework.fadeevPopovDeterminant framework.selectedSubgroup
          framework.nonAbelianParentAction framework.oneLoopRegime ∧
      framework.dualMeasureCalculatedAt
        framework.dualMeasure framework.fieldDeterminant
          framework.fadeevPopovDeterminant framework.oneLoopRegime ∧
      framework.dilatonShiftCalculatedAt
        framework.originalDilaton framework.dualDilaton
          framework.fieldDeterminant framework.oneLoopRegime ∧
      framework.leadingConformalInvarianceRetainedAt
        framework.nonAbelianDualAction framework.dualDilaton
          framework.oneLoopRegime ∧
        framework.EquationThreeFifteenDilatonShiftFormulaAt

theorem determinants_fix_dual_measure_and_leading_dilaton_shift
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.MeasureAndDilatonSetup)
    (calculation : framework.MeasureAndDilatonCalculation) :
    framework.EstablishedMeasureAndDilaton :=
  ⟨setup, calculation setup⟩

/--
The local parent reduction and one-loop measure route retain the source
curvature, multiplier, predual-action, and dilaton-shift formulas together.
-/
theorem parent_and_measure_retain_equations_three_two_three_ten_and_fifteen
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction)
    (measure : framework.EstablishedMeasureAndDilaton) :
    framework.EquationsThreeTwoThreeTenAndFifteenFormulaAt := by
  rcases parent with
    ⟨_setup, _pathIntegral, curvatureFormula, multiplierFormula, _original,
      _dual, _dualFormula, predualFormula⟩
  rcases measure with
    ⟨_measureSetup, _fieldDeterminant, _gaugeDeterminant, _dualMeasure,
      _dilatonShift, _conformal, dilatonFormula⟩
  exact
    ⟨curvatureFormula, multiplierFormula, predualFormula, dilatonFormula⟩

theorem parent_result_and_local_measure_data_establish_measure_setup
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction)
    (localSetup : framework.MeasureAndDilatonLocalSetup) :
    framework.MeasureAndDilatonSetup :=
  ⟨parent, localSetup⟩

def SONExampleLocalSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.soNIsometryAt
    framework.selectedIsometryGroup framework.sphericalGeometry
      framework.exampleRegime

def SONExampleSetup (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedNonAbelianParentDualReduction ∧
    framework.SONExampleLocalSetup

def SONExampleCalculation
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.SONExampleSetup ->
    framework.explicitSONDualCalculatedAt
        framework.sphericalGeometry framework.dualGeometry
          framework.nonAbelianDualAction framework.exampleRegime ∧
      framework.abelianCaseRecoversRadiusInversionAt
        framework.nonAbelianDualAction framework.exampleRegime ∧
      framework.originalIsometryLostInDualAt
        framework.selectedIsometryGroup framework.dualGeometry
          framework.exampleRegime ∧
      framework.dualMayHaveNoContinuousIsometryAt
        framework.dualGeometry framework.exampleRegime

def EstablishedSONExamples
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.SONExampleSetup ∧
    framework.explicitSONDualCalculatedAt
        framework.sphericalGeometry framework.dualGeometry
          framework.nonAbelianDualAction framework.exampleRegime ∧
      framework.abelianCaseRecoversRadiusInversionAt
        framework.nonAbelianDualAction framework.exampleRegime ∧
      framework.originalIsometryLostInDualAt
        framework.selectedIsometryGroup framework.dualGeometry
          framework.exampleRegime ∧
      framework.dualMayHaveNoContinuousIsometryAt
        framework.dualGeometry framework.exampleRegime

theorem son_examples_recover_abelian_limit_and_allow_isometry_loss
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.SONExampleSetup)
    (calculation : framework.SONExampleCalculation) :
    framework.EstablishedSONExamples :=
  ⟨setup, calculation setup⟩

theorem parent_result_and_local_example_data_establish_example_setup
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction)
    (localSetup : framework.SONExampleLocalSetup) :
    framework.SONExampleSetup :=
  ⟨parent, localSetup⟩

def BlackHoleApplicationLocalSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.backgroundSolvesAt
      framework.originalBackground framework.leadingStringEquations
        framework.blackHoleRegime ∧
    framework.smallCurvatureApproximationAt
      framework.originalBackground framework.blackHoleRegime

def BlackHoleApplicationSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedMeasureAndDilaton ∧
    framework.BlackHoleApplicationLocalSetup

def BlackHoleApplicationCalculation
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.BlackHoleApplicationSetup ->
    framework.dualBlackHoleBackgroundCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.dualGeometry framework.blackHoleRegime ∧
      framework.dualBackgroundSolvesLeadingEquationsAt
        framework.dualBackground framework.leadingStringEquations
          framework.blackHoleRegime ∧
      framework.dualBackgroundNotAsymptoticallyFlatAt
        framework.dualBackground framework.blackHoleRegime ∧
      framework.dualBackgroundHasNakedSingularityAt
        framework.dualBackground framework.blackHoleRegime ∧
      ¬framework.exactAllOrdersSolutionEstablishedAt
        framework.dualBackground framework.blackHoleRegime

def EstablishedBlackHoleApplications
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.BlackHoleApplicationSetup ∧
    framework.dualBlackHoleBackgroundCalculatedAt
        framework.originalBackground framework.dualBackground
          framework.dualGeometry framework.blackHoleRegime ∧
      framework.dualBackgroundSolvesLeadingEquationsAt
        framework.dualBackground framework.leadingStringEquations
          framework.blackHoleRegime ∧
      framework.dualBackgroundNotAsymptoticallyFlatAt
        framework.dualBackground framework.blackHoleRegime ∧
      framework.dualBackgroundHasNakedSingularityAt
        framework.dualBackground framework.blackHoleRegime ∧
      ¬framework.exactAllOrdersSolutionEstablishedAt
        framework.dualBackground framework.blackHoleRegime

theorem black_hole_duals_are_leading_order_solutions_with_qualified_scope
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.BlackHoleApplicationSetup)
    (calculation : framework.BlackHoleApplicationCalculation) :
    framework.EstablishedBlackHoleApplications :=
  ⟨setup, calculation setup⟩

theorem measure_result_and_local_black_hole_data_establish_application_setup
    (framework : DeLaOssaQuevedoFramework T)
    (measure : framework.EstablishedMeasureAndDilaton)
    (localSetup : framework.BlackHoleApplicationLocalSetup) :
    framework.BlackHoleApplicationSetup :=
  ⟨measure, localSetup⟩

def GlobalEquivalenceCaveatLocalSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.nontrivialWorldsheetConfigurationsAt
    framework.selectedSystem framework.globalRegime

def GlobalEquivalenceCaveatSetup
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedNonAbelianParentDualReduction ∧
    framework.GlobalEquivalenceCaveatLocalSetup

def GlobalOpenProblems
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  (¬framework.multiplierRangeKnownAt
      framework.selectedMultiplier framework.globalRegime) ∧
    (¬framework.globalCFTEquivalenceEstablishedAt
      framework.originalDescription framework.dualDescription
        framework.globalRegime) ∧
      ¬framework.fullDualityGroupKnownAt
        framework.selectedIsometryGroup framework.globalRegime

def OrbifoldAssessment
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.equivalenceNotNecessaryAt
      framework.originalDescription framework.dualDescription
        framework.globalRegime ∧
    framework.orbifoldRelationClaimedAt
      framework.originalDescription framework.dualDescription
        framework.globalRegime

def EstablishedGlobalEquivalenceCaveat
    (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.GlobalEquivalenceCaveatSetup ∧
    ¬framework.multiplierRangeKnownAt
        framework.selectedMultiplier framework.globalRegime ∧
      ¬framework.globalCFTEquivalenceEstablishedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime ∧
      framework.equivalenceNotNecessaryAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime ∧
      framework.orbifoldRelationClaimedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime ∧
      ¬framework.fullDualityGroupKnownAt
        framework.selectedIsometryGroup framework.globalRegime

theorem nonabelian_global_configurations_leave_equivalence_and_group_open
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.GlobalEquivalenceCaveatSetup)
    (unknownRange :
      ¬framework.multiplierRangeKnownAt
        framework.selectedMultiplier framework.globalRegime)
    (notEstablished :
      ¬framework.globalCFTEquivalenceEstablishedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime)
    (notNecessary :
      framework.equivalenceNotNecessaryAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime)
    (orbifold :
      framework.orbifoldRelationClaimedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime)
    (unknownGroup :
      ¬framework.fullDualityGroupKnownAt
        framework.selectedIsometryGroup framework.globalRegime) :
    framework.EstablishedGlobalEquivalenceCaveat :=
  ⟨setup, unknownRange, notEstablished, notNecessary, orbifold, unknownGroup⟩

theorem parent_result_and_local_global_data_establish_global_setup
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction)
    (localSetup : framework.GlobalEquivalenceCaveatLocalSetup) :
    framework.GlobalEquivalenceCaveatSetup :=
  ⟨parent, localSetup⟩

theorem selected_open_inputs_establish_global_open_problems
    (framework : DeLaOssaQuevedoFramework T)
    (unknownRange :
      ¬framework.multiplierRangeKnownAt
        framework.selectedMultiplier framework.globalRegime)
    (notEstablished :
      ¬framework.globalCFTEquivalenceEstablishedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime)
    (unknownGroup :
      ¬framework.fullDualityGroupKnownAt
        framework.selectedIsometryGroup framework.globalRegime) :
    framework.GlobalOpenProblems :=
  ⟨unknownRange, notEstablished, unknownGroup⟩

theorem selected_orbifold_inputs_establish_orbifold_assessment
    (framework : DeLaOssaQuevedoFramework T)
    (notNecessary :
      framework.equivalenceNotNecessaryAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime)
    (orbifold :
      framework.orbifoldRelationClaimedAt
        framework.originalDescription framework.dualDescription
          framework.globalRegime) :
    framework.OrbifoldAssessment :=
  ⟨notNecessary, orbifold⟩

theorem selected_global_outputs_establish_equivalence_caveat
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.GlobalEquivalenceCaveatSetup)
    (openProblems : framework.GlobalOpenProblems)
    (orbifoldAssessment : framework.OrbifoldAssessment) :
    framework.EstablishedGlobalEquivalenceCaveat :=
  ⟨setup, openProblems.1, openProblems.2.1,
    orbifoldAssessment.1, orbifoldAssessment.2, openProblems.2.2⟩

def CompletePaperResult (framework : DeLaOssaQuevedoFramework T) : Prop :=
  framework.EstablishedAbelianReview ∧
    framework.EstablishedNonAbelianParentDualReduction ∧
    framework.EstablishedMeasureAndDilaton ∧
    framework.EstablishedSONExamples ∧
    framework.EstablishedBlackHoleApplications ∧
    framework.EstablishedGlobalEquivalenceCaveat

theorem paper_conclusions_from_distinct_routes
    (framework : DeLaOssaQuevedoFramework T)
    (abelian : framework.EstablishedAbelianReview)
    (parent : framework.EstablishedNonAbelianParentDualReduction)
    (measure : framework.EstablishedMeasureAndDilaton)
    (examples : framework.EstablishedSONExamples)
    (blackHoles : framework.EstablishedBlackHoleApplications)
    (global : framework.EstablishedGlobalEquivalenceCaveat) :
    framework.CompletePaperResult :=
  ⟨abelian, parent, measure, examples, blackHoles, global⟩

/-! ## Shared parent-action dual-reduction adapter -/

def toSharedParentActionDualReductionContext
    (framework : DeLaOssaQuevedoFramework T) :
    ParentActionDualReductionContext
      T.Description T.System T.SymmetryGroup T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime where
  selectedDescription := framework.originalDescription
  selectedSystem := framework.selectedSystem
  selectedSymmetry := framework.selectedSubgroup
  selectedOriginalAction := framework.originalAction
  selectedParentAction := framework.nonAbelianParentAction
  selectedDualAction := framework.nonAbelianDualAction
  selectedAuxiliaryField := framework.selectedGaugeField
  selectedConstraintField := framework.selectedMultiplier
  selectedRegime := framework.localNonAbelianRegime
  validAt := fun description regime =>
    description = framework.originalDescription ∧
      regime = framework.localNonAbelianRegime ∧
        framework.validity.validAt description regime
  systemDescribedByAt := fun system description original regime =>
    system = framework.selectedSystem ∧
      description = framework.originalDescription ∧
        original = framework.originalAction ∧
          regime = framework.localNonAbelianRegime ∧
            framework.systemDescribedByAt system description original regime
  symmetryActsOnOriginalAt := fun subgroup action system regime =>
    subgroup = framework.selectedSubgroup ∧
      action = framework.originalAction ∧
        system = framework.selectedSystem ∧
          regime = framework.localNonAbelianRegime ∧
            framework.subgroupOfAt
              subgroup framework.selectedIsometryGroup regime ∧
              framework.nonAbelianIsometryGroupAt
                framework.selectedIsometryGroup action regime
  parentGaugesSymmetryAt := fun parent subgroup original regime =>
    parent = framework.nonAbelianParentAction ∧
      subgroup = framework.selectedSubgroup ∧
        original = framework.originalAction ∧
          regime = framework.localNonAbelianRegime ∧
            framework.parentActionGaugesSubgroupAt
              parent subgroup original regime
  constraintImposesAuxiliaryFlatnessAt :=
    fun constraint auxiliary parent regime =>
      constraint = framework.selectedMultiplier ∧
        auxiliary = framework.selectedGaugeField ∧
          parent = framework.nonAbelianParentAction ∧
            regime = framework.localNonAbelianRegime ∧
              framework.multiplierConstrainsNonAbelianFlatnessAt
                constraint auxiliary parent regime
  gaugeFixingAdmissibleAt := fun auxiliary subgroup parent regime =>
    auxiliary = framework.selectedGaugeField ∧
      subgroup = framework.selectedSubgroup ∧
        parent = framework.nonAbelianParentAction ∧
          regime = framework.localNonAbelianRegime ∧
            framework.gaugeFixingAdmissibleAt
              auxiliary subgroup parent regime
  constraintEliminationRecoversOriginalAt :=
    fun constraint parent original regime =>
      constraint = framework.selectedMultiplier ∧
        parent = framework.nonAbelianParentAction ∧
          original = framework.originalAction ∧
            regime = framework.localNonAbelianRegime ∧
              framework.integratingOutMultiplierRecoversAt
                constraint parent original regime
  auxiliaryEliminationProducesDualAt :=
    fun auxiliary parent dual regime =>
      auxiliary = framework.selectedGaugeField ∧
        parent = framework.nonAbelianParentAction ∧
          dual = framework.nonAbelianDualAction ∧
            regime = framework.localNonAbelianRegime ∧
              framework.integratingOutGaugeFieldsProducesAt
                auxiliary parent dual regime

def selectedParentActionDualReductionModel
    (framework : DeLaOssaQuevedoFramework T) :
    ParentActionDualReductionModel
      T.Description T.System T.SymmetryGroup T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime :=
  framework.toSharedParentActionDualReductionContext.modelAt

theorem shared_parent_action_model_retains_paper_semantics
    (framework : DeLaOssaQuevedoFramework T) :
    framework.toSharedParentActionDualReductionContext
      |>.SelectedParentActionSemanticsAt
        framework.selectedParentActionDualReductionModel :=
  rfl

/-- The raw nonabelian construction makes the shared local route usable. -/
theorem nonabelian_source_inputs_make_shared_parent_action_route_applicable
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (construction : framework.NonAbelianParentConstruction)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases construction setup with
    ⟨parentPathIntegral, _curvatureFormula, _multiplierFormula⟩
  rcases calculation setup parentPathIntegral with
    ⟨originalRecovery, dualProduction, _formula, _predualFormula⟩
  rcases setup with
    ⟨_abelian, valid, described, _sigma, group, subgroup, gauging, flatness,
      gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, subgroup, group⟩,
      ⟨rfl, rfl, rfl, rfl, gauging⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  have originalCalculation : context.OriginalReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, originalRecovery⟩
  have dualCalculation : context.DualReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, dualProduction⟩
  exact context.inputs_make_parent_action_route_applicable
    sharedSetup originalCalculation dualCalculation

/--
The nonabelian parent path integral directly realizes both local reductions
without consuming an established reduction or global-duality endpoint.
-/
theorem
    nonabelian_source_inputs_realize_both_parent_action_derivational_reductions
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (construction : framework.NonAbelianParentConstruction)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectSourceParentActionDualDerivationalReductionsAt
        framework.selectedParentActionDualReductionModel
        .nonAbelianParentPathIntegralEliminations
        framework.DeLaOssaQuevedoParentActionDerivationObtains := by
  have route :=
    framework
      |>.nonabelian_source_inputs_make_shared_parent_action_route_applicable
        setup construction calculation
  exact
    framework.toSharedParentActionDualReductionContext
      |>.source_derivation_and_applicable_route_realize_both_derivational_reductions
        framework.selectedParentActionDualReductionModel
        DeLaOssaQuevedoParentActionDerivation.nonAbelianParentPathIntegralEliminations
        framework.DeLaOssaQuevedoParentActionDerivationObtains
        ⟨setup, construction, calculation⟩ route

/--
The raw non-abelian parent construction structurally explains the paired local
original/dual output without consuming an established endpoint or
derivational reduction.
-/
theorem
    nonabelian_source_inputs_realize_structural_parent_action_dual_reduction_explanation
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup)
    (construction : framework.NonAbelianParentConstruction)
    (calculation : framework.NonAbelianParentCalculation) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectStructuralParentActionDualReductionExplanationAt
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.applicable_route_realizes_structural_parent_action_dual_reduction_explanation
      (framework
        |>.nonabelian_source_inputs_make_shared_parent_action_route_applicable
          setup construction calculation)

/--
The typed de la Ossa-Quevedo source reconstructs the raw shared parent-action
route rather than storing an established reduction or ordinary explanation.
-/
theorem
    nonabelian_source_derivation_makes_shared_parent_action_route_applicable
    (framework : DeLaOssaQuevedoFramework T)
    (source :
      framework.DeLaOssaQuevedoParentActionDerivationObtains
        .nonAbelianParentPathIntegralEliminations) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  rcases source with ⟨setup, construction, calculation⟩
  exact
    framework.nonabelian_source_inputs_make_shared_parent_action_route_applicable
      setup construction calculation

/--
The typed non-abelian source realizes the stronger source-sensitive
explanation without identifying it with Rocek-Verlinde's abelian route.
-/
theorem
    nonabelian_source_inputs_realize_source_structural_parent_action_dual_reduction_explanation
    (framework : DeLaOssaQuevedoFramework T)
    (source :
      framework.DeLaOssaQuevedoParentActionDerivationObtains
        .nonAbelianParentPathIntegralEliminations) :
    framework.toSharedParentActionDualReductionContext
      |>.DirectSourceStructuralParentActionDualReductionExplanationAt
        framework.selectedParentActionDualReductionModel
        .nonAbelianParentPathIntegralEliminations
        framework.DeLaOssaQuevedoParentActionDerivationObtains := by
  apply
    framework.toSharedParentActionDualReductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_parent_action_dual_reduction_explanation
        framework.selectedParentActionDualReductionModel
        .nonAbelianParentPathIntegralEliminations
        framework.DeLaOssaQuevedoParentActionDerivationObtains
  · exact source
  · exact
      framework.nonabelian_source_derivation_makes_shared_parent_action_route_applicable
        source

theorem nonabelian_inputs_make_shared_parent_action_route_applicable
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.ParentActionDualReductionRouteApplicableAt
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases parent with
    ⟨setup, _parentPathIntegral, _curvatureFormula, _multiplierFormula,
      originalRecovery, dualProduction, _formula, _predualFormula⟩
  rcases setup with
    ⟨_abelian, valid, described, _sigma, group, subgroup, gauging, flatness,
      gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, subgroup, group⟩,
      ⟨rfl, rfl, rfl, rfl, gauging⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  have originalCalculation : context.OriginalReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, originalRecovery⟩
  have dualCalculation : context.DualReductionCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, rfl, rfl, dualProduction⟩
  exact context.inputs_make_parent_action_route_applicable
    sharedSetup originalCalculation dualCalculation

theorem nonabelian_route_realizes_shared_parent_action_dual_reduction
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.EstablishedParentActionDualReductionAt
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.applicable_route_establishes_parent_action_dual_reduction
      (framework.nonabelian_inputs_make_shared_parent_action_route_applicable
        parent)

/-- The two local eliminations realize separate derivational reductions. -/
theorem nonabelian_parent_action_realizes_both_derivational_reductions
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction) :
    framework.selectedParentActionDualReductionModel
      |>.DirectParentActionDualDerivationalReductionsAt :=
  framework.toSharedParentActionDualReductionContext
    |>.established_parent_action_reduction_realizes_both_derivational_reductions
      (framework.nonabelian_route_realizes_shared_parent_action_dual_reduction
        parent)

theorem nonabelian_route_exhibits_nonvacuous_shared_parent_action_dual_reduction
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction) :
    framework.selectedParentActionDualReductionModel
      |>.NonvacuousParentActionDualReductionAt :=
  framework.toSharedParentActionDualReductionContext
    |>.established_parent_action_reduction_exhibits_nonvacuous_dual_reduction
      (framework.nonabelian_route_realizes_shared_parent_action_dual_reduction
        parent)

def toParentActionDualReductionInterpretation
    (framework : DeLaOssaQuevedoFramework T) :
    ParentActionDualReductionInterpretation
      DeLaOssaQuevedoTheory DeLaOssaQuevedoWorld
      T.Description T.System T.SymmetryGroup T.Action T.Action T.Action
        T.GaugeField T.Multiplier T.Regime where
  theoryUsesParentActionModel := fun theory model =>
    theory = .nonAbelianSigmaModelDuality ∧
      model = framework.selectedParentActionDualReductionModel
  parentActionModelRepresentsWorld := fun model world =>
    world = .selectedNonAbelianStringBackground ∧
      model = framework.selectedParentActionDualReductionModel
  theoryClaim := fun _ model claim =>
    framework.toSharedParentActionDualReductionContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedParentActionDualReductionContext.ClaimHoldsAt model claim

theorem parent_action_model_inputs_establish_theory_model_grounding
    (framework : DeLaOssaQuevedoFramework T)
    (setup : framework.NonAbelianParentSetup) :
    framework.toSharedParentActionDualReductionContext
      |>.TheoryModelGroundingAt
        framework.toParentActionDualReductionInterpretation
        .nonAbelianSigmaModelDuality .selectedNonAbelianStringBackground
        framework.selectedParentActionDualReductionModel := by
  let context := framework.toSharedParentActionDualReductionContext
  let model := framework.selectedParentActionDualReductionModel
  rcases setup with
    ⟨_abelian, valid, described, _sigma, group, subgroup, gauging, flatness,
      gaugeFixing⟩
  have selected : context.SelectedParentActionSemanticsAt model :=
    framework.shared_parent_action_model_retains_paper_semantics
  have sharedSetup : context.ParentActionReductionSetupAt model :=
    ⟨selected,
      ⟨rfl, rfl, valid⟩,
      ⟨rfl, rfl, rfl, rfl, described⟩,
      ⟨rfl, rfl, rfl, rfl, subgroup, group⟩,
      ⟨rfl, rfl, rfl, rfl, gauging⟩,
      ⟨rfl, rfl, rfl, rfl, flatness⟩,
      ⟨rfl, rfl, rfl, rfl, gaugeFixing⟩⟩
  apply framework.toSharedParentActionDualReductionContext
    |>.theory_model_inputs_establish_grounding
      framework.toParentActionDualReductionInterpretation
  · exact selected
  · exact sharedSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem nonabelian_route_establishes_grounded_shared_parent_action_result
    (framework : DeLaOssaQuevedoFramework T)
    (parent : framework.EstablishedNonAbelianParentDualReduction) :
    framework.toSharedParentActionDualReductionContext
      |>.TheoryModelGroundedParentActionDualReductionAt
        framework.toParentActionDualReductionInterpretation
        .nonAbelianSigmaModelDuality .selectedNonAbelianStringBackground
        framework.selectedParentActionDualReductionModel :=
  framework.toSharedParentActionDualReductionContext
    |>.established_and_grounding_establish_grounded_result
      (framework.nonabelian_route_realizes_shared_parent_action_dual_reduction
        parent)
      (framework.parent_action_model_inputs_establish_theory_model_grounding
        parent.1)

theorem grounded_parent_action_result_transfers_every_shared_claim
    (framework : DeLaOssaQuevedoFramework T)
    (grounded :
      framework.toSharedParentActionDualReductionContext
        |>.TheoryModelGroundedParentActionDualReductionAt
          framework.toParentActionDualReductionInterpretation
          .nonAbelianSigmaModelDuality .selectedNonAbelianStringBackground
          framework.selectedParentActionDualReductionModel) :
    forall claim,
      (framework.toSharedParentActionDualReductionContext
        |>.toTheoryModelContext
          framework.toParentActionDualReductionInterpretation
        |>.theoryEntails
          (ParentActionDualReductionContext.parentActionTheoryAt
            DeLaOssaQuevedoTheory.nonAbelianSigmaModelDuality
            framework.selectedParentActionDualReductionModel)
          claim ()) ∧
      (framework.toSharedParentActionDualReductionContext
        |>.toTheoryModelContext
          framework.toParentActionDualReductionInterpretation
        |>.trueIn
          (ParentActionDualReductionContext.parentActionWorldAt
            DeLaOssaQuevedoWorld.selectedNonAbelianStringBackground
            framework.selectedParentActionDualReductionModel)
          claim ()) :=
  framework.toSharedParentActionDualReductionContext
    |>.grounded_parent_action_reduction_transfers_all_claims grounded

end DeLaOssaQuevedoFramework

namespace Countermodels

structure ReducedNonAbelianIsometryReadout where
  originalKillingGeneratorCount : Nat
  dualKillingGeneratorCount : Nat

def ReducedNonAbelianIsometryReadout.HasOriginalNonAbelianIsometry
    (readout : ReducedNonAbelianIsometryReadout) : Prop :=
  1 < readout.originalKillingGeneratorCount

def ReducedNonAbelianIsometryReadout.RetainsDualIsometry
    (readout : ReducedNonAbelianIsometryReadout) : Prop :=
  0 < readout.dualKillingGeneratorCount

def nonAbelianIsometryWithoutDualKillingGenerator :
    ReducedNonAbelianIsometryReadout where
  originalKillingGeneratorCount := 3
  dualKillingGeneratorCount := 0

theorem nonabelian_isometry_does_not_force_dual_isometry :
    nonAbelianIsometryWithoutDualKillingGenerator.HasOriginalNonAbelianIsometry ∧
      ¬nonAbelianIsometryWithoutDualKillingGenerator.RetainsDualIsometry := by
  norm_num [ReducedNonAbelianIsometryReadout.HasOriginalNonAbelianIsometry,
    ReducedNonAbelianIsometryReadout.RetainsDualIsometry,
    nonAbelianIsometryWithoutDualKillingGenerator]

structure ReducedNonAbelianGlobalReductionReadout where
  localParentActionResidualValue : Real
  locallyControlledPatchCount : Nat
  globallyControlledSectorCount : Nat
  requiredGlobalSectorCount : Nat

def ReducedNonAbelianGlobalReductionReadout.HasLocalParentActionReduction
    (readout : ReducedNonAbelianGlobalReductionReadout) : Prop :=
  readout.localParentActionResidualValue = 0 ∧
    0 < readout.locallyControlledPatchCount

def ReducedNonAbelianGlobalReductionReadout.HasGlobalCFTEquivalence
    (readout : ReducedNonAbelianGlobalReductionReadout) : Prop :=
  readout.globallyControlledSectorCount =
    readout.requiredGlobalSectorCount

noncomputable def localParentReductionWithMissingGlobalSector :
    ReducedNonAbelianGlobalReductionReadout where
  localParentActionResidualValue := 0
  locallyControlledPatchCount := 1
  globallyControlledSectorCount := 1
  requiredGlobalSectorCount := 2

theorem local_parent_action_reduction_does_not_establish_global_cft_equivalence :
    localParentReductionWithMissingGlobalSector.HasLocalParentActionReduction ∧
      ¬localParentReductionWithMissingGlobalSector.HasGlobalCFTEquivalence := by
  norm_num [ReducedNonAbelianGlobalReductionReadout.HasLocalParentActionReduction,
    ReducedNonAbelianGlobalReductionReadout.HasGlobalCFTEquivalence,
    localParentReductionWithMissingGlobalSector]

structure ReducedStringBetaOrderReadout where
  leadingStringBetaResidualValue : Real
  higherOrderStringBetaResidualValue : Real

def ReducedStringBetaOrderReadout.HasLeadingOrderStringSolution
    (readout : ReducedStringBetaOrderReadout) : Prop :=
  readout.leadingStringBetaResidualValue = 0

def ReducedStringBetaOrderReadout.HasAllOrdersStringSolution
    (readout : ReducedStringBetaOrderReadout) : Prop :=
  readout.higherOrderStringBetaResidualValue = 0

noncomputable def leadingStringSolutionWithHigherOrderCorrection :
    ReducedStringBetaOrderReadout where
  leadingStringBetaResidualValue := 0
  higherOrderStringBetaResidualValue := 1

theorem leading_string_equations_do_not_establish_exact_all_orders_solution :
    leadingStringSolutionWithHigherOrderCorrection.HasLeadingOrderStringSolution ∧
      ¬leadingStringSolutionWithHigherOrderCorrection.HasAllOrdersStringSolution := by
  norm_num [ReducedStringBetaOrderReadout.HasLeadingOrderStringSolution,
    ReducedStringBetaOrderReadout.HasAllOrdersStringSolution,
    leadingStringSolutionWithHigherOrderCorrection]

structure ReducedOrbifoldSectorReadout where
  matchedLocalOrbifoldSectorCount : Nat
  unresolvedTwistedSectorCount : Nat

def ReducedOrbifoldSectorReadout.HasQualifiedLocalOrbifoldRelation
    (readout : ReducedOrbifoldSectorReadout) : Prop :=
  0 < readout.matchedLocalOrbifoldSectorCount

def ReducedOrbifoldSectorReadout.HasGloballyEquivalentOrbifoldSectors
    (readout : ReducedOrbifoldSectorReadout) : Prop :=
  readout.unresolvedTwistedSectorCount = 0

def localOrbifoldRelationWithUnresolvedTwistedSector :
    ReducedOrbifoldSectorReadout where
  matchedLocalOrbifoldSectorCount := 1
  unresolvedTwistedSectorCount := 1

theorem qualified_orbifold_relation_does_not_supply_global_equivalence :
    localOrbifoldRelationWithUnresolvedTwistedSector.HasQualifiedLocalOrbifoldRelation ∧
      ¬localOrbifoldRelationWithUnresolvedTwistedSector.HasGloballyEquivalentOrbifoldSectors := by
  norm_num [ReducedOrbifoldSectorReadout.HasQualifiedLocalOrbifoldRelation,
    ReducedOrbifoldSectorReadout.HasGloballyEquivalentOrbifoldSectors,
    localOrbifoldRelationWithUnresolvedTwistedSector]

end Countermodels

end PhysicsLogic.Papers.DeLaOssaQuevedo1992
