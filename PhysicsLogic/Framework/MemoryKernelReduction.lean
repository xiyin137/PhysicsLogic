import PhysicsLogic.Framework.StochasticStatePrediction
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Exact Memory-Kernel Reduction

Mori 1965 and Zwanzig 1973 independently obtain an exact equation for selected
variables by retaining the history-dependent influence of omitted degrees of
freedom and a residual force. They also relate a correlation of that residual
force to the memory kernel and only then introduce a short-memory approximation.

Their constructions remain distinct and are retained as actual selected data.
Mori uses an orthogonal projection in a temperature-dependent Hilbert space of
dynamical variables. Zwanzig selects a shifted quadratic coupling that makes a
harmonic bath explicitly solvable. This module shares the resulting
logical route, finite linear propagation of residual covariance and actual
initial-ensemble laws, and qualified
finite-history localization with separate history and coefficient errors. It contains
no source-specific Liouville operator, canonical ensemble,
oscillator spectrum, Debye density, transport coefficient, or particular
generalized Langevin equation. The finite covariance operation cannot by itself
supply an exact reduced equation or a short-memory approximation.
-/

set_option autoImplicit false


namespace PhysicsLogic.Framework

-- Keep generated numeral proofs in public data, before the counterexample fixtures.
namespace FiniteResidualCovariance

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

abbrev RealMatrix (rows columns : Nat) := Matrix (Fin rows) (Fin columns) Real

/-- A centered probability law realizing the matrix, not an assigned covariance alone. -/
def InitialMoments {dimension : Nat} (law : Measure (Fin dimension -> Real))
    (covariance : RealMatrix dimension dimension) : Prop :=
  IsProbabilityMeasure law ∧
    (∀ component, MemLp (fun initial => initial component) 2 law) ∧
    (∀ component, (∫ initial, initial component ∂law) = 0) ∧
    ∀ first second, cov[fun initial => initial first,
      fun initial => initial second; law] = covariance first second

end FiniteResidualCovariance

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uEnvironment uConstruction uVariables uDynamics uEquation uKernel
  uForce uRegime uTheory uWorld uDerivation

/-- The full-dynamics side of one selected exact reduction. -/
structure ExactMemoryMicrodescription
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Dynamics : Type uDynamics)
    (Regime : Type uRegime) where
  system : System
  environment : Environment
  construction : Construction
  dynamics : Dynamics
  regime : Regime

/-- The selected-variable equation obtained on the reduced side. -/
structure ExactMemoryMacrodescription
    (System : Type uSystem)
    (Variables : Type uVariables)
    (Equation : Type uEquation)
    (Regime : Type uRegime) where
  system : System
  selectedVariables : Variables
  equation : Equation
  regime : Regime

/-- The retained memory and residual-force content of the exact equation. -/
structure ExactMemoryReducedBehavior
    (Kernel : Type uKernel) (Force : Type uForce) where
  kernel : Kernel
  residualForce : Force

/-- Proof-free data selecting one exact memory-kernel reduction. -/
structure MemoryKernelReductionModel
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  system : System
  environment : Environment
  construction : Construction
  selectedVariables : Variables
  fullDynamics : Dynamics
  exactEquation : Equation
  localEquation : Equation
  memoryKernel : Kernel
  residualForce : Force
  exactRegime : Regime
  localRegime : Regime
  validAt : System -> Regime -> Prop
  fullDynamicsDescribesAt : Dynamics -> System -> Environment -> Regime -> Prop
  selectedVariablesAt : Variables -> System -> Regime -> Prop
  constructionAppliesAt :
    Construction -> System -> Environment -> Regime -> Prop
  exactReductionCalculatedAt :
    Variables -> Dynamics -> Equation -> Kernel -> Force -> Construction ->
      System -> Environment -> Regime -> Prop
  exactEquationHoldsAt : Equation -> Variables -> System -> Regime -> Prop
  memoryRepresentsEliminatedInfluenceAt :
    Kernel -> Equation -> Environment -> System -> Regime -> Prop
  residualForceConditionAt :
    Force -> Variables -> System -> Environment -> Regime -> Prop
  forceCorrelationCalculatedAt :
    Force -> Kernel -> System -> Environment -> Regime -> Prop
  noiseMemoryRelationAt :
    Force -> Kernel -> System -> Environment -> Regime -> Prop
  exactScopeQualifiedAt :
    Construction -> System -> Environment -> Regime -> Prop
  timeScaleSeparatedAt : Kernel -> Variables -> System -> Regime -> Prop
  memoryLocalizationCalculatedAt : Kernel -> System -> Regime -> Prop
  localEquationHoldsAt : Equation -> Variables -> System -> Regime -> Prop
  localApproximationQualifiedAt :
    Equation -> Construction -> System -> Regime -> Prop

/--
Proof-free ordinary constraint for one selected exact memory reduction. It
retains the physical indices shared by independent derivations but no proof
that the exact route applies and no exact-reduction output.
-/
structure ExactMemoryKernelConstraint
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  system : System
  environment : Environment
  construction : Construction
  selectedVariables : Variables
  fullDynamics : Dynamics
  exactEquation : Equation
  memoryKernel : Kernel
  residualForce : Force
  regime : Regime

/--
Proof-free source constraint for one paper-local exact memory derivation. It
retains the ordinary exact-memory constraint and derivation vocabulary but no
proof that the derivation obtains and no exact-reduction output.
-/
structure ExactMemoryKernelSourceConstraint
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  reductionConstraint :
    ExactMemoryKernelConstraint
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The selected exact history-dependent reduction phenomenon. -/
structure ExactMemoryKernelPhenomenon
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  system : System
  environment : Environment
  construction : Construction
  selectedVariables : Variables
  fullDynamics : Dynamics
  exactEquation : Equation
  memoryKernel : Kernel
  residualForce : Force
  regime : Regime

namespace MemoryKernelReductionModel

variable
  {System : Type uSystem}
  {Environment : Type uEnvironment}
  {Construction : Type uConstruction}
  {Variables : Type uVariables}
  {Dynamics : Type uDynamics}
  {Equation : Type uEquation}
  {Kernel : Type uKernel}
  {Force : Type uForce}
  {Regime : Type uRegime}
  (model :
    MemoryKernelReductionModel
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime)

/--
The actual exact-reduction setup carried by one proof-free model.

This is model-native rather than implication-valued: the selected system,
environment, variables, dynamics, construction, exact regime, and exact scope
really satisfy the premises needed before an exact memory calculation can be
used.
-/
def ExactReductionSetup : Prop :=
  model.validAt model.system model.exactRegime ∧
    model.fullDynamicsDescribesAt model.fullDynamics model.system
        model.environment model.exactRegime ∧
      model.selectedVariablesAt model.selectedVariables model.system
          model.exactRegime ∧
        model.constructionAppliesAt model.construction model.system
            model.environment model.exactRegime ∧
          model.exactScopeQualifiedAt model.construction model.system
            model.environment model.exactRegime

/--
The actual short-memory setup carried by one proof-free model.

The exact reduction is retained separately in the complete result below; this
predicate records the additional local-regime validity and time-scale
separation that license a localized-memory calculation.
-/
def LocalApproximationSetup : Prop :=
  model.validAt model.system model.localRegime ∧
    model.timeScaleSeparatedAt model.memoryKernel model.selectedVariables
      model.system model.localRegime

/-- The realized exact reduction and force-memory relation at one model. -/
def NonvacuousExactMemoryKernelReductionAt : Prop :=
  model.ExactReductionSetup ∧
    model.exactReductionCalculatedAt model.selectedVariables model.fullDynamics
        model.exactEquation model.memoryKernel model.residualForce
        model.construction model.system model.environment model.exactRegime ∧
      model.exactEquationHoldsAt model.exactEquation model.selectedVariables
          model.system model.exactRegime ∧
        model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
            model.exactEquation model.environment model.system
            model.exactRegime ∧
          model.residualForceConditionAt model.residualForce
              model.selectedVariables model.system model.environment
              model.exactRegime ∧
            model.forceCorrelationCalculatedAt model.residualForce
                model.memoryKernel model.system model.environment
                model.exactRegime ∧
              model.noiseMemoryRelationAt model.residualForce
                  model.memoryKernel model.system model.environment
                  model.exactRegime

/-- The selected full-dynamics description on the exact-reduction side. -/
def selectedExactMemoryMicrodescription :
    ExactMemoryMicrodescription
      System Environment Construction Dynamics Regime where
  system := model.system
  environment := model.environment
  construction := model.construction
  dynamics := model.fullDynamics
  regime := model.exactRegime

/-- The selected reduced equation and variables. -/
def selectedExactMemoryMacrodescription :
    ExactMemoryMacrodescription System Variables Equation Regime where
  system := model.system
  selectedVariables := model.selectedVariables
  equation := model.exactEquation
  regime := model.exactRegime

/-- The selected memory kernel and residual force retained in the reduction. -/
def selectedExactMemoryReducedBehavior :
    ExactMemoryReducedBehavior Kernel Force where
  kernel := model.memoryKernel
  residualForce := model.residualForce

/-- The shared physical indices constraining the selected exact route. -/
def selectedExactMemoryKernelConstraint :
    ExactMemoryKernelConstraint
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime where
  system := model.system
  environment := model.environment
  construction := model.construction
  selectedVariables := model.selectedVariables
  fullDynamics := model.fullDynamics
  exactEquation := model.exactEquation
  memoryKernel := model.memoryKernel
  residualForce := model.residualForce
  regime := model.exactRegime

/-- The exact model and typed paper derivation selected as source constraint. -/
def selectedExactMemoryKernelSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ExactMemoryKernelSourceConstraint
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime Derivation where
  reductionConstraint := model.selectedExactMemoryKernelConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact selected model indices retained by the explained phenomenon. -/
def selectedExactMemoryKernelPhenomenon :
    ExactMemoryKernelPhenomenon
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime where
  system := model.system
  environment := model.environment
  construction := model.construction
  selectedVariables := model.selectedVariables
  fullDynamics := model.fullDynamics
  exactEquation := model.exactEquation
  memoryKernel := model.memoryKernel
  residualForce := model.residualForce
  regime := model.exactRegime

/--
The direct exact memory phenomenon, without setup or implication-valued
calculation contracts.
-/
def SelectedExactMemoryKernelPhenomenonAt : Prop :=
  model.exactReductionCalculatedAt model.selectedVariables model.fullDynamics
      model.exactEquation model.memoryKernel model.residualForce
      model.construction model.system model.environment model.exactRegime ∧
    model.exactEquationHoldsAt model.exactEquation model.selectedVariables
        model.system model.exactRegime ∧
      model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
          model.exactEquation model.environment model.system
            model.exactRegime ∧
        model.residualForceConditionAt model.residualForce
            model.selectedVariables model.system model.environment
              model.exactRegime ∧
          model.forceCorrelationCalculatedAt model.residualForce
              model.memoryKernel model.system model.environment
                model.exactRegime ∧
            model.noiseMemoryRelationAt model.residualForce model.memoryKernel
              model.system model.environment model.exactRegime

/--
Derivational-reduction semantics for the exact memory-kernel stage. Realization
retains the full-dynamics setup, micro support retains the performed reduction
and memory/force calculations, and macro exhibition is the actual exact
reduced equation. The later short-memory approximation is absent.
-/
def toDerivationalReductionContext :
    RealizationContext
      (ExactMemoryMicrodescription
        System Environment Construction Dynamics Regime)
      (ExactMemoryMacrodescription System Variables Equation Regime)
      (ExactMemoryReducedBehavior Kernel Force) where
  realizes := fun micro macroDescription =>
    micro = model.selectedExactMemoryMicrodescription ∧
      macroDescription = model.selectedExactMemoryMacrodescription ∧
        model.ExactReductionSetup
  microSupports := fun micro behavior =>
    micro = model.selectedExactMemoryMicrodescription ∧
      behavior = model.selectedExactMemoryReducedBehavior ∧
        model.exactReductionCalculatedAt model.selectedVariables
            model.fullDynamics model.exactEquation model.memoryKernel
              model.residualForce model.construction model.system
                model.environment model.exactRegime ∧
          model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
              model.exactEquation model.environment model.system
                model.exactRegime ∧
            model.residualForceConditionAt model.residualForce
                model.selectedVariables model.system model.environment
                  model.exactRegime ∧
              model.forceCorrelationCalculatedAt model.residualForce
                  model.memoryKernel model.system model.environment
                    model.exactRegime ∧
                model.noiseMemoryRelationAt model.residualForce
                  model.memoryKernel model.system model.environment
                    model.exactRegime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedExactMemoryMacrodescription ∧
      behavior = model.selectedExactMemoryReducedBehavior ∧
        model.exactEquationHoldsAt model.exactEquation
          model.selectedVariables model.system model.exactRegime

/--
The nonvacuous derivational-reduction result. Besides the universal bridge, it
requires one actual selected realization, supported exact memory behavior,
and exhibited reduced equation.
-/
def DirectExactMemoryDerivationalReductionAt : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedExactMemoryMicrodescription
          model.selectedExactMemoryMacrodescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedExactMemoryMicrodescription
            model.selectedExactMemoryReducedBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedExactMemoryMacrodescription
            model.selectedExactMemoryReducedBehavior

/-!
The source-sensitive projection reuses `ExactMemoryKernelSourceConstraint` as
the micro side. It therefore retains the exact selected model, one typed paper
derivation, and the derivation relation already used by the structural
explanation. The reduced equation and memory behavior are unchanged, so a
common exact endpoint does not identify Mori's projection derivation with
Zwanzig's solvable-bath elimination.
-/
def toSourceSensitiveDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (ExactMemoryKernelSourceConstraint
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime Derivation)
      (ExactMemoryMacrodescription System Variables Equation Regime)
      (ExactMemoryReducedBehavior Kernel Force) where
  realizes := fun source macroDescription =>
    source =
        model.selectedExactMemoryKernelSourceConstraint
          sourceDerivation derivationObtains ∧
      macroDescription = model.selectedExactMemoryMacrodescription ∧
        model.ExactReductionSetup
  microSupports := fun source behavior =>
    source =
        model.selectedExactMemoryKernelSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedExactMemoryReducedBehavior ∧
        derivationObtains sourceDerivation ∧
          model.exactReductionCalculatedAt model.selectedVariables
              model.fullDynamics model.exactEquation model.memoryKernel
                model.residualForce model.construction model.system
                  model.environment model.exactRegime ∧
            model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
                model.exactEquation model.environment model.system
                  model.exactRegime ∧
              model.residualForceConditionAt model.residualForce
                  model.selectedVariables model.system model.environment
                    model.exactRegime ∧
                model.forceCorrelationCalculatedAt model.residualForce
                    model.memoryKernel model.system model.environment
                      model.exactRegime ∧
                  model.noiseMemoryRelationAt model.residualForce
                    model.memoryKernel model.system model.environment
                      model.exactRegime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedExactMemoryMacrodescription ∧
      behavior = model.selectedExactMemoryReducedBehavior ∧
        model.exactEquationHoldsAt model.exactEquation
          model.selectedVariables model.system model.exactRegime

/-- One source-sensitive exact memory-kernel derivational reduction. -/
def DirectSourceExactMemoryDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedExactMemoryKernelSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedExactMemoryMacrodescription ∧
      sourceContext.microSupports
          (model.selectedExactMemoryKernelSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedExactMemoryReducedBehavior ∧
        sourceContext.macroExhibits
          model.selectedExactMemoryMacrodescription
            model.selectedExactMemoryReducedBehavior

theorem nonvacuous_exact_memory_kernel_reduction_realizes_derivational_reduction
    (result : model.NonvacuousExactMemoryKernelReductionAt) :
    model.DirectExactMemoryDerivationalReductionAt := by
  rcases result with
    ⟨setup, reduction, equation, memory, residual, correlation, relation⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, equation⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, reduction, memory, residual, correlation, relation⟩
  · exact ⟨rfl, rfl, equation⟩

/-- The realized short-memory localization at one model. -/
def NonvacuousLocalMemoryApproximationAt : Prop :=
  model.LocalApproximationSetup ∧
    model.memoryLocalizationCalculatedAt model.memoryKernel
        model.system model.localRegime ∧
      model.localEquationHoldsAt model.localEquation
          model.selectedVariables model.system model.localRegime ∧
        model.localApproximationQualifiedAt
          model.localEquation model.construction model.system model.localRegime

/--
The complete realized exact-plus-local memory-kernel result at one proof-free
model. It conjoins the independently meaningful exact and local outputs and
contains no implication-valued calculation contract.
-/
def NonvacuousMemoryKernelReductionAt : Prop :=
  model.NonvacuousExactMemoryKernelReductionAt ∧
    model.NonvacuousLocalMemoryApproximationAt

end MemoryKernelReductionModel

structure MemoryKernelReductionTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    MemoryKernelReductionModel
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime

structure MemoryKernelReductionWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  world : World
  model :
    MemoryKernelReductionModel
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime

inductive MemoryKernelReductionClaim where
  | selectedMemoryKernelSemantics
  | selectedExactReductionSetup
  | exactReductionCalculation
  | exactReducedEquation
  | representedEliminatedInfluence
  | residualForceCondition
  | forceCorrelationCalculation
  | noiseMemoryRelation
  | exactRouteApplicable
  | establishedExactMemoryKernelReduction
  | nonvacuousExactMemoryKernelReduction
  | selectedLocalApproximationSetup
  | memoryLocalizationCalculation
  | localDampingEquation
  | qualifiedLocalApproximation
  | localRouteApplicable
  | establishedLocalMemoryApproximation
  | nonvacuousLocalMemoryApproximation
  | establishedMemoryKernelReduction
  | nonvacuousMemoryKernelReduction
deriving DecidableEq, Repr

structure MemoryKernelReductionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  theoryUsesMemoryKernelModel :
    Theory ->
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime -> Prop
  memoryKernelModelRepresentsWorld :
    MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      MemoryKernelReductionModel
          System Environment Construction Variables Dynamics Equation Kernel
            Force Regime ->
        MemoryKernelReductionClaim -> Prop
  physicalClaim :
    World ->
      MemoryKernelReductionModel
          System Environment Construction Variables Dynamics Equation Kernel
            Force Regime ->
        MemoryKernelReductionClaim -> Prop

structure MemoryKernelReductionContext
    (System : Type uSystem)
    (Environment : Type uEnvironment)
    (Construction : Type uConstruction)
    (Variables : Type uVariables)
    (Dynamics : Type uDynamics)
    (Equation : Type uEquation)
    (Kernel : Type uKernel)
    (Force : Type uForce)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedEnvironment : Environment
  selectedConstruction : Construction
  selectedVariables : Variables
  selectedFullDynamics : Dynamics
  selectedExactEquation : Equation
  selectedLocalEquation : Equation
  selectedMemoryKernel : Kernel
  selectedResidualForce : Force
  selectedExactRegime : Regime
  selectedLocalRegime : Regime
  validity : ValidityContext System Regime
  fullDynamicsDescribesAt : Dynamics -> System -> Environment -> Regime -> Prop
  selectedVariablesAt : Variables -> System -> Regime -> Prop
  constructionAppliesAt :
    Construction -> System -> Environment -> Regime -> Prop
  exactReductionCalculatedAt :
    Variables -> Dynamics -> Equation -> Kernel -> Force -> Construction ->
      System -> Environment -> Regime -> Prop
  exactEquationHoldsAt : Equation -> Variables -> System -> Regime -> Prop
  memoryRepresentsEliminatedInfluenceAt :
    Kernel -> Equation -> Environment -> System -> Regime -> Prop
  residualForceConditionAt :
    Force -> Variables -> System -> Environment -> Regime -> Prop
  forceCorrelationCalculatedAt :
    Force -> Kernel -> System -> Environment -> Regime -> Prop
  noiseMemoryRelationAt :
    Force -> Kernel -> System -> Environment -> Regime -> Prop
  exactScopeQualifiedAt :
    Construction -> System -> Environment -> Regime -> Prop
  timeScaleSeparatedAt : Kernel -> Variables -> System -> Regime -> Prop
  memoryLocalizationCalculatedAt : Kernel -> System -> Regime -> Prop
  localEquationHoldsAt : Equation -> Variables -> System -> Regime -> Prop
  localApproximationQualifiedAt :
    Equation -> Construction -> System -> Regime -> Prop

namespace MemoryKernelReductionContext

variable
  {System : Type uSystem}
  {Environment : Type uEnvironment}
  {Construction : Type uConstruction}
  {Variables : Type uVariables}
  {Dynamics : Type uDynamics}
  {Equation : Type uEquation}
  {Kernel : Type uKernel}
  {Force : Type uForce}
  {Regime : Type uRegime}
  (context :
    MemoryKernelReductionContext
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime)

def modelAt :
    MemoryKernelReductionModel
      System Environment Construction Variables Dynamics Equation Kernel Force
        Regime :=
  { system := context.selectedSystem
    environment := context.selectedEnvironment
    construction := context.selectedConstruction
    selectedVariables := context.selectedVariables
    fullDynamics := context.selectedFullDynamics
    exactEquation := context.selectedExactEquation
    localEquation := context.selectedLocalEquation
    memoryKernel := context.selectedMemoryKernel
    residualForce := context.selectedResidualForce
    exactRegime := context.selectedExactRegime
    localRegime := context.selectedLocalRegime
    validAt := context.validity.validAt
    fullDynamicsDescribesAt := context.fullDynamicsDescribesAt
    selectedVariablesAt := context.selectedVariablesAt
    constructionAppliesAt := context.constructionAppliesAt
    exactReductionCalculatedAt := context.exactReductionCalculatedAt
    exactEquationHoldsAt := context.exactEquationHoldsAt
    memoryRepresentsEliminatedInfluenceAt :=
      context.memoryRepresentsEliminatedInfluenceAt
    residualForceConditionAt := context.residualForceConditionAt
    forceCorrelationCalculatedAt := context.forceCorrelationCalculatedAt
    noiseMemoryRelationAt := context.noiseMemoryRelationAt
    exactScopeQualifiedAt := context.exactScopeQualifiedAt
    timeScaleSeparatedAt := context.timeScaleSeparatedAt
    memoryLocalizationCalculatedAt := context.memoryLocalizationCalculatedAt
    localEquationHoldsAt := context.localEquationHoldsAt
    localApproximationQualifiedAt := context.localApproximationQualifiedAt }

def SelectedMemoryKernelSemanticsAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  model = context.modelAt

def ExactReductionSetupDataAt
    (_context :
      MemoryKernelReductionContext
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  model.ExactReductionSetup

def SelectedExactReductionSetupAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedMemoryKernelSemanticsAt model ∧
    context.ExactReductionSetupDataAt model

/--
The exact selected model with both premise layers needed to interpret the
exact and localized equations. No reduction, correlation, localization, or
equation output is assumed.
-/
def SelectedMemoryKernelSetupAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedExactReductionSetupAt model ∧
    model.LocalApproximationSetup

def ExactReductionCalculationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedExactReductionSetupAt model ->
    model.exactReductionCalculatedAt model.selectedVariables model.fullDynamics
        model.exactEquation model.memoryKernel model.residualForce
        model.construction model.system model.environment model.exactRegime ∧
      model.exactEquationHoldsAt model.exactEquation model.selectedVariables
          model.system model.exactRegime ∧
        model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
            model.exactEquation model.environment model.system
            model.exactRegime ∧
          model.residualForceConditionAt model.residualForce
            model.selectedVariables model.system model.environment
            model.exactRegime

def ForceCorrelationCalculationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedExactReductionSetupAt model ->
    model.forceCorrelationCalculatedAt model.residualForce model.memoryKernel
        model.system model.environment model.exactRegime ∧
      model.noiseMemoryRelationAt model.residualForce model.memoryKernel
        model.system model.environment model.exactRegime

def ExactMemoryKernelRouteApplicableAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedExactReductionSetupAt model ∧
    context.ExactReductionCalculationAt model ∧
      context.ForceCorrelationCalculationAt model

/--
Ordinary structural semantics for the exact reduction. Satisfaction requires
the exact selected model, its shared physical constraint, and the complete
exact route, but it intentionally forgets which paper-local derivation
supplied that route.
-/
def toStructuralExplanationContext
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) :
    StructuralExplanationContext
      (MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
      (ExactMemoryKernelConstraint
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
      (ExactMemoryKernelPhenomenon
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedExactMemoryKernelConstraint ∧
        regime = model.exactRegime ∧
          context.ExactMemoryKernelRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedExactMemoryKernelPhenomenon ∧
        regime = model.exactRegime ∧
          candidate.SelectedExactMemoryKernelPhenomenonAt

/-- Ordinary structural explanation of the selected exact memory reduction. -/
def DirectStructuralExactMemoryKernelExplanationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model model.selectedExactMemoryKernelPhenomenon
      model.exactRegime

/--
Source-sensitive structural semantics for the exact reduction. It retains the
ordinary exact-memory constraint and phenomenon, while satisfaction
additionally requires a realized typed paper derivation.
-/
def toSourceStructuralExplanationContext
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
      (ExactMemoryKernelSourceConstraint
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime Derivation)
      (ExactMemoryKernelPhenomenon
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedExactMemoryKernelSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.exactRegime ∧
          derivationObtains sourceDerivation ∧
            context.ExactMemoryKernelRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedExactMemoryKernelPhenomenon ∧
        regime = model.exactRegime ∧
          candidate.SelectedExactMemoryKernelPhenomenonAt

/-- Source-sensitive explanation of the selected exact memory reduction. -/
def DirectSourceStructuralExactMemoryKernelExplanationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model model.selectedExactMemoryKernelPhenomenon
      model.exactRegime

def EstablishedExactMemoryKernelReductionAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedMemoryKernelSemanticsAt model ∧
    model.NonvacuousExactMemoryKernelReductionAt

def SelectedLocalApproximationSetupAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.EstablishedExactMemoryKernelReductionAt model ∧
    model.LocalApproximationSetup

def MemoryLocalizationCalculationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedLocalApproximationSetupAt model ->
    model.memoryLocalizationCalculatedAt model.memoryKernel model.system
        model.localRegime ∧
      model.localEquationHoldsAt model.localEquation model.selectedVariables
          model.system model.localRegime ∧
        model.localApproximationQualifiedAt model.localEquation
          model.construction model.system model.localRegime

def LocalMemoryApproximationRouteApplicableAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedLocalApproximationSetupAt model ∧
    context.MemoryLocalizationCalculationAt model

def EstablishedLocalMemoryApproximationAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.EstablishedExactMemoryKernelReductionAt model ∧
    model.NonvacuousLocalMemoryApproximationAt

def EstablishedMemoryKernelReductionAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) : Prop :=
  context.SelectedMemoryKernelSemanticsAt model ∧
    model.NonvacuousMemoryKernelReductionAt

def SharedClaimHoldsAt
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime) :
    MemoryKernelReductionClaim -> Prop
  | .selectedMemoryKernelSemantics =>
      context.SelectedMemoryKernelSemanticsAt model
  | .selectedExactReductionSetup =>
      context.SelectedExactReductionSetupAt model
  | .exactReductionCalculation => context.ExactReductionCalculationAt model
  | .exactReducedEquation =>
      model.exactEquationHoldsAt model.exactEquation model.selectedVariables
        model.system model.exactRegime
  | .representedEliminatedInfluence =>
      model.memoryRepresentsEliminatedInfluenceAt model.memoryKernel
        model.exactEquation model.environment model.system model.exactRegime
  | .residualForceCondition =>
      model.residualForceConditionAt model.residualForce model.selectedVariables
        model.system model.environment model.exactRegime
  | .forceCorrelationCalculation =>
      context.ForceCorrelationCalculationAt model
  | .noiseMemoryRelation =>
      model.noiseMemoryRelationAt model.residualForce model.memoryKernel
        model.system model.environment model.exactRegime
  | .exactRouteApplicable => context.ExactMemoryKernelRouteApplicableAt model
  | .establishedExactMemoryKernelReduction =>
      context.EstablishedExactMemoryKernelReductionAt model
  | .nonvacuousExactMemoryKernelReduction =>
      model.NonvacuousExactMemoryKernelReductionAt
  | .selectedLocalApproximationSetup =>
      context.SelectedLocalApproximationSetupAt model
  | .memoryLocalizationCalculation =>
      context.MemoryLocalizationCalculationAt model
  | .localDampingEquation =>
      model.localEquationHoldsAt model.localEquation model.selectedVariables
        model.system model.localRegime
  | .qualifiedLocalApproximation =>
      model.localApproximationQualifiedAt model.localEquation
        model.construction model.system model.localRegime
  | .localRouteApplicable =>
      context.LocalMemoryApproximationRouteApplicableAt model
  | .establishedLocalMemoryApproximation =>
      context.EstablishedLocalMemoryApproximationAt model
  | .nonvacuousLocalMemoryApproximation =>
      model.NonvacuousLocalMemoryApproximationAt
  | .establishedMemoryKernelReduction =>
      context.EstablishedMemoryKernelReductionAt model
  | .nonvacuousMemoryKernelReduction =>
      model.NonvacuousMemoryKernelReductionAt

def memoryKernelTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime) :
    MemoryKernelReductionTheory
      Theory System Environment Construction Variables Dynamics Equation Kernel Force Regime :=
  ⟨theory, model⟩

def memoryKernelWorldAt
    {World : Type uWorld} (world : World)
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime) :
    MemoryKernelReductionWorld
      World System Environment Construction Variables Dynamics Equation Kernel Force Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime) :
    TheoryModelContext
      (MemoryKernelReductionWorld
        World System Environment Construction Variables Dynamics Equation Kernel Force Regime)
      (MemoryKernelReductionTheory
        Theory System Environment Construction Variables Dynamics Equation Kernel Force Regime)
      (MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime)
      MemoryKernelReductionClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedMemoryKernelSetupAt model ∧
        interpretation.theoryUsesMemoryKernelModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedMemoryKernelSetupAt model ∧
        interpretation.memoryKernelModelRepresentsWorld model
          representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesMemoryKernelModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.memoryKernelModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    (theory : Theory) (world : World)
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime) : Prop :=
  let theoryUse := memoryKernelTheoryAt theory model
  let representedWorld := memoryKernelWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedMemoryKernelReductionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    (theory : Theory) (world : World)
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime) : Prop :=
  context.EstablishedMemoryKernelReductionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_exact_route_applicable
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (setup : context.SelectedExactReductionSetupAt model)
    (reduction : context.ExactReductionCalculationAt model)
    (correlation : context.ForceCorrelationCalculationAt model) :
    context.ExactMemoryKernelRouteApplicableAt model :=
  ⟨setup, reduction, correlation⟩

/-- The exact source route establishes the selected history-dependent phenomenon. -/
theorem applicable_exact_route_establishes_selected_exact_memory_kernel_phenomenon
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    model.SelectedExactMemoryKernelPhenomenonAt := by
  rcases applicable with
    ⟨selectedSetup, reductionCalculation, correlationCalculation⟩
  rcases reductionCalculation selectedSetup with
    ⟨reduction, equation, memory, residual⟩
  rcases correlationCalculation selectedSetup with ⟨correlation, relation⟩
  exact ⟨reduction, equation, memory, residual, correlation, relation⟩

/--
The complete exact route structurally explains the selected memory-kernel
phenomenon without naming a paper-local derivation or packaging a terminal
reduction bundle.
-/
theorem
    applicable_exact_route_realizes_structural_memory_kernel_explanation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    context.DirectStructuralExactMemoryKernelExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedExactMemoryKernelConstraint
    model.selectedExactMemoryKernelPhenomenon model.exactRegime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_exact_route_establishes_selected_exact_memory_kernel_phenomenon
            candidateRoute⟩

/--
A realized paper-local derivation and complete exact route structurally explain
the selected memory-kernel phenomenon without a terminal reduction bundle.
-/
theorem
    source_derivation_and_applicable_exact_route_realize_structural_memory_kernel_explanation
    (model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    context.DirectSourceStructuralExactMemoryKernelExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedExactMemoryKernelSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedExactMemoryKernelPhenomenon model.exactRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime,
        _sourceRealized, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_exact_route_establishes_selected_exact_memory_kernel_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_memory_kernel_explanation_exposes_derivation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactMemoryKernelExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary exact-memory
explanation. The selected physical constraint, complete exact route, and
history-dependent phenomenon remain fixed.
-/
theorem
    source_structural_memory_kernel_explanation_entails_ordinary_explanation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactMemoryKernelExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralExactMemoryKernelExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_exact_route_realizes_structural_memory_kernel_explanation
      satisfied.2.2.2.2

/-- A source-sensitive explanation entails its selected exact phenomenon. -/
theorem source_structural_memory_kernel_explanation_entails_phenomenon
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactMemoryKernelExplanationAt
        model sourceDerivation derivationObtains) :
    model.SelectedExactMemoryKernelPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model model.selectedExactMemoryKernelPhenomenon model.exactRegime
        explanation
  exact obtains.2.2.2

theorem applicable_exact_route_establishes_exact_memory_kernel_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    context.EstablishedExactMemoryKernelReductionAt model := by
  rcases applicable with
    ⟨⟨selected, setup⟩, reductionCalculation, correlationCalculation⟩
  have selectedSetup : context.SelectedExactReductionSetupAt model :=
    ⟨selected, setup⟩
  rcases reductionCalculation selectedSetup with
    ⟨reduction, equation, memory, residual⟩
  rcases correlationCalculation selectedSetup with ⟨correlation, relation⟩
  exact
    ⟨selected, setup, reduction, equation, memory, residual, correlation,
      relation⟩

/--
An applicable exact route realizes derivational reduction directly. The proof
applies both source calculations and constructs realization, micro support,
and macro exhibition before any established exact-reduction endpoint exists.
-/
theorem applicable_exact_route_realizes_exact_memory_derivational_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    model.DirectExactMemoryDerivationalReductionAt := by
  rcases applicable with
    ⟨selectedSetup, reductionCalculation, correlationCalculation⟩
  rcases reductionCalculation selectedSetup with
    ⟨reduction, equation, memory, residual⟩
  rcases correlationCalculation selectedSetup with ⟨correlation, relation⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, equation⟩
  · exact ⟨rfl, rfl, selectedSetup.2⟩
  · exact
      ⟨rfl, rfl, reduction, memory, residual, correlation, relation⟩
  · exact ⟨rfl, rfl, equation⟩

/--
A realized paper derivation and complete raw exact route establish the
source-sensitive derivational reduction without consuming the ordinary
reduction, structural explanation, or an established/nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_exact_route_realize_source_exact_memory_derivational_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ExactMemoryKernelRouteApplicableAt model) :
    model.DirectSourceExactMemoryDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases applicable with
    ⟨selectedSetup, reductionCalculation, correlationCalculation⟩
  rcases reductionCalculation selectedSetup with
    ⟨reduction, equation, memory, residual⟩
  rcases correlationCalculation selectedSetup with ⟨correlation, relation⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro source macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, equation⟩
  · exact ⟨rfl, rfl, selectedSetup.2⟩
  · exact
      ⟨rfl, rfl, sourceRealized, reduction, memory, residual, correlation,
        relation⟩
  · exact ⟨rfl, rfl, equation⟩

/-- A source-sensitive exact reduction exposes its paper-local derivation. -/
theorem source_exact_memory_derivational_reduction_exposes_source_derivation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceExactMemoryDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary exact
memory-kernel derivational reduction.
-/
theorem
    source_exact_memory_derivational_reduction_entails_ordinary_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceExactMemoryDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectExactMemoryDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized, reduction,
      memory, residual, correlation, relation⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, reduction, memory, residual, correlation, relation⟩,
      sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateReduction,
      candidateMemory, candidateResidual, candidateCorrelation,
      candidateRelation⟩
  exact
    sourceBridge
      (model.selectedExactMemoryKernelSourceConstraint
        sourceDerivation derivationObtains)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateReduction,
        candidateMemory, candidateResidual, candidateCorrelation,
        candidateRelation⟩

/-- A source-sensitive reduction exposes its selected exact equation. -/
theorem source_exact_memory_derivational_reduction_exposes_exact_equation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceExactMemoryDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.exactEquationHoldsAt model.exactEquation
      model.selectedVariables model.system model.exactRegime :=
  reduction.2.2.2.2.2

theorem established_exact_reduction_iff_selected_nonvacuous
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime} :
    context.EstablishedExactMemoryKernelReductionAt model ↔
      context.SelectedMemoryKernelSemanticsAt model ∧
        model.NonvacuousExactMemoryKernelReductionAt :=
  Iff.rfl

theorem established_exact_memory_kernel_reduction_realizes_derivational_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel
          Force Regime}
    (established : context.EstablishedExactMemoryKernelReductionAt model) :
    model.DirectExactMemoryDerivationalReductionAt :=
  model.nonvacuous_exact_memory_kernel_reduction_realizes_derivational_reduction
    established.2

theorem exact_result_and_local_inputs_make_local_route_applicable
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (setup : context.SelectedLocalApproximationSetupAt model)
    (localization : context.MemoryLocalizationCalculationAt model) :
    context.LocalMemoryApproximationRouteApplicableAt model :=
  ⟨setup, localization⟩

theorem applicable_local_route_establishes_local_memory_approximation
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (applicable : context.LocalMemoryApproximationRouteApplicableAt model) :
    context.EstablishedLocalMemoryApproximationAt model := by
  rcases applicable with ⟨setup, calculation⟩
  rcases calculation setup with ⟨localized, equation, qualified⟩
  exact ⟨setup.1, setup.2, localized, equation, qualified⟩

theorem established_local_approximation_iff_exact_and_nonvacuous
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime} :
    context.EstablishedLocalMemoryApproximationAt model ↔
      context.EstablishedExactMemoryKernelReductionAt model ∧
        model.NonvacuousLocalMemoryApproximationAt :=
  Iff.rfl

theorem established_reduction_iff_selected_nonvacuous
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime} :
    context.EstablishedMemoryKernelReductionAt model ↔
      context.SelectedMemoryKernelSemanticsAt model ∧
        model.NonvacuousMemoryKernelReductionAt :=
  Iff.rfl

theorem established_exact_reduction_exposes_complete_route
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedExactMemoryKernelReductionAt model) :
    context.ExactMemoryKernelRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, reduction, equation, memory, residual, correlation,
      relation⟩
  have selectedSetup : context.SelectedExactReductionSetupAt model :=
    ⟨selected, setup⟩
  exact
    ⟨selectedSetup,
      fun _ => ⟨reduction, equation, memory, residual⟩,
      fun _ => ⟨correlation, relation⟩⟩

theorem established_local_approximation_exposes_complete_route
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedLocalMemoryApproximationAt model) :
    context.LocalMemoryApproximationRouteApplicableAt model := by
  rcases established with
    ⟨exactEstablished, localSetup, localized, equation, qualified⟩
  have selectedLocal : context.SelectedLocalApproximationSetupAt model :=
    ⟨exactEstablished, localSetup⟩
  exact
    ⟨selectedLocal, fun _ => ⟨localized, equation, qualified⟩⟩

theorem established_reduction_exposes_exact_and_local_routes
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedMemoryKernelReductionAt model) :
    context.ExactMemoryKernelRouteApplicableAt model ∧
      context.LocalMemoryApproximationRouteApplicableAt model := by
  rcases established with ⟨selected, exactDirect, localDirect⟩
  have exactEstablished :
      context.EstablishedExactMemoryKernelReductionAt model :=
    ⟨selected, exactDirect⟩
  have localEstablished :
      context.EstablishedLocalMemoryApproximationAt model :=
    ⟨exactEstablished, localDirect⟩
  exact
    ⟨context.established_exact_reduction_exposes_complete_route
        exactEstablished,
      context.established_local_approximation_exposes_complete_route
        localEstablished⟩

theorem established_reduction_exhibits_nonvacuous_memory_kernel_reduction
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedMemoryKernelReductionAt model) :
    model.NonvacuousMemoryKernelReductionAt :=
  established.2

theorem established_memory_kernel_reduction_realizes_every_shared_claim
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedMemoryKernelReductionAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected,
      ⟨setup, reduction, exactEquation, memory, residual, correlation,
        relation⟩,
      ⟨localSetup, localization, localEquation, qualified⟩⟩
  have selectedExact : context.SelectedExactReductionSetupAt model :=
    ⟨selected, setup⟩
  have reductionCalculation : context.ExactReductionCalculationAt model :=
    fun _ => ⟨reduction, exactEquation, memory, residual⟩
  have correlationCalculation : context.ForceCorrelationCalculationAt model :=
    fun _ => ⟨correlation, relation⟩
  have exactApplicable : context.ExactMemoryKernelRouteApplicableAt model :=
    ⟨selectedExact, reductionCalculation, correlationCalculation⟩
  have exactEstablished :
      context.EstablishedExactMemoryKernelReductionAt model :=
    ⟨selected, setup, reduction, exactEquation, memory, residual, correlation,
      relation⟩
  have selectedLocal : context.SelectedLocalApproximationSetupAt model :=
    ⟨exactEstablished, localSetup⟩
  have localizationCalculation :
      context.MemoryLocalizationCalculationAt model :=
    fun _ => ⟨localization, localEquation, qualified⟩
  have localApplicable :
      context.LocalMemoryApproximationRouteApplicableAt model :=
    ⟨selectedLocal, localizationCalculation⟩
  have localEstablished :
      context.EstablishedLocalMemoryApproximationAt model :=
    ⟨exactEstablished, localSetup, localization, localEquation, qualified⟩
  intro claim
  cases claim with
  | selectedMemoryKernelSemantics => exact selected
  | selectedExactReductionSetup => exact selectedExact
  | exactReductionCalculation => exact reductionCalculation
  | exactReducedEquation => exact exactEquation
  | representedEliminatedInfluence => exact memory
  | residualForceCondition => exact residual
  | forceCorrelationCalculation => exact correlationCalculation
  | noiseMemoryRelation => exact relation
  | exactRouteApplicable => exact exactApplicable
  | establishedExactMemoryKernelReduction => exact exactEstablished
  | nonvacuousExactMemoryKernelReduction =>
      exact
        ⟨setup, reduction, exactEquation, memory, residual, correlation,
          relation⟩
  | selectedLocalApproximationSetup => exact selectedLocal
  | memoryLocalizationCalculation => exact localizationCalculation
  | localDampingEquation => exact localEquation
  | qualifiedLocalApproximation => exact qualified
  | localRouteApplicable => exact localApplicable
  | establishedLocalMemoryApproximation => exact localEstablished
  | nonvacuousLocalMemoryApproximation =>
      exact ⟨localSetup, localization, localEquation, qualified⟩
  | establishedMemoryKernelReduction =>
      exact
        ⟨selected,
          ⟨setup, reduction, exactEquation, memory, residual, correlation,
            relation⟩,
          ⟨localSetup, localization, localEquation, qualified⟩⟩
  | nonvacuousMemoryKernelReduction =>
      exact
        ⟨⟨setup, reduction, exactEquation, memory, residual, correlation,
            relation⟩,
          ⟨localSetup, localization, localEquation, qualified⟩⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {theory : Theory} {world : World}
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (selectedSetup : context.SelectedMemoryKernelSetupAt model)
    (theoryUse : interpretation.theoryUsesMemoryKernelModel theory model)
    (worldRepresentation :
      interpretation.memoryKernelModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (memoryKernelTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (memoryKernelWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {theory : Theory} {world : World}
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (established : context.EstablishedMemoryKernelReductionAt model)
    (grounding : context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedMemoryKernelReductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_memory_kernel_reduction_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      MemoryKernelReductionInterpretation
        Theory World System Environment Construction Variables Dynamics Equation Kernel
          Force Regime)
    {theory : Theory} {world : World}
    {model :
      MemoryKernelReductionModel
        System Environment Construction Variables Dynamics Equation Kernel Force Regime}
    (grounded :
      context.TheoryModelGroundedMemoryKernelReductionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (memoryKernelTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (memoryKernelWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_memory_kernel_reduction_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def completedContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedEnvironment := ()
  selectedConstruction := ()
  selectedVariables := ()
  selectedFullDynamics := ()
  selectedExactEquation := ()
  selectedLocalEquation := ()
  selectedMemoryKernel := ()
  selectedResidualForce := ()
  selectedExactRegime := ()
  selectedLocalRegime := ()
  validity := { validAt := fun _ _ => True }
  fullDynamicsDescribesAt := fun _ _ _ _ => True
  selectedVariablesAt := fun _ _ _ => True
  constructionAppliesAt := fun _ _ _ _ => True
  exactReductionCalculatedAt := fun _ _ _ _ _ _ _ _ _ => True
  exactEquationHoldsAt := fun _ _ _ _ => True
  memoryRepresentsEliminatedInfluenceAt := fun _ _ _ _ _ => True
  residualForceConditionAt := fun _ _ _ _ _ => True
  forceCorrelationCalculatedAt := fun _ _ _ _ _ => True
  noiseMemoryRelationAt := fun _ _ _ _ _ => True
  exactScopeQualifiedAt := fun _ _ _ _ => True
  timeScaleSeparatedAt := fun _ _ _ _ => True
  memoryLocalizationCalculatedAt := fun _ _ _ => True
  localEquationHoldsAt := fun _ _ _ _ => True
  localApproximationQualifiedAt := fun _ _ _ _ => True

def completedModel := completedContext.modelAt

def setupWithoutExactReductionContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      exactReductionCalculatedAt := fun _ _ _ _ _ _ _ _ _ => False }

def setupWithoutExactReductionModel :=
  setupWithoutExactReductionContext.modelAt

/--
Selected variables, full dynamics, and a valid construction do not themselves
perform the exact memory reduction. This finite model keeps the complete
exact-reduction setup while deleting only the reduction calculation.
-/
theorem selected_variables_and_dynamics_do_not_perform_exact_reduction :
    setupWithoutExactReductionContext.SelectedExactReductionSetupAt
        setupWithoutExactReductionModel ∧
      ¬setupWithoutExactReductionContext.ExactReductionCalculationAt
          setupWithoutExactReductionModel ∧
        ¬setupWithoutExactReductionContext.ExactMemoryKernelRouteApplicableAt
            setupWithoutExactReductionModel ∧
          ¬setupWithoutExactReductionContext.EstablishedExactMemoryKernelReductionAt
              setupWithoutExactReductionModel := by
  have setup :
      setupWithoutExactReductionContext.SelectedExactReductionSetupAt
        setupWithoutExactReductionModel := by
    simp [SelectedExactReductionSetupAt, SelectedMemoryKernelSemanticsAt,
      ExactReductionSetupDataAt,
      MemoryKernelReductionModel.ExactReductionSetup,
      setupWithoutExactReductionModel, setupWithoutExactReductionContext,
      completedContext, modelAt]
  have noCalculation :
      ¬setupWithoutExactReductionContext.ExactReductionCalculationAt
        setupWithoutExactReductionModel := by
    intro calculation
    exact (calculation setup).1
  have noRoute :
      ¬setupWithoutExactReductionContext.ExactMemoryKernelRouteApplicableAt
        setupWithoutExactReductionModel := by
    intro route
    exact noCalculation route.2.1
  refine ⟨setup, noCalculation, noRoute, ?_⟩
  intro established
  exact noRoute
    (setupWithoutExactReductionContext
      |>.established_exact_reduction_exposes_complete_route
        established)

def exactEquationWithoutCorrelationContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      forceCorrelationCalculatedAt := fun _ _ _ _ _ => False
      noiseMemoryRelationAt := fun _ _ _ _ _ => False }

def exactEquationWithoutCorrelationModel :=
  exactEquationWithoutCorrelationContext.modelAt

/--
A completed selected exact-equation calculation does not supply the separate
residual-force correlation and noise-memory relation. This finite model keeps
the exact reduction stage while deleting only the correlation stage.
-/
theorem exact_reduced_equation_does_not_supply_force_correlation :
    exactEquationWithoutCorrelationContext.SelectedExactReductionSetupAt
        exactEquationWithoutCorrelationModel ∧
      exactEquationWithoutCorrelationContext.ExactReductionCalculationAt
          exactEquationWithoutCorrelationModel ∧
        exactEquationWithoutCorrelationModel.exactEquationHoldsAt
          exactEquationWithoutCorrelationModel.exactEquation
            exactEquationWithoutCorrelationModel.selectedVariables
              exactEquationWithoutCorrelationModel.system
                exactEquationWithoutCorrelationModel.exactRegime ∧
          ¬exactEquationWithoutCorrelationContext.ForceCorrelationCalculationAt
              exactEquationWithoutCorrelationModel ∧
            ¬exactEquationWithoutCorrelationContext.ExactMemoryKernelRouteApplicableAt
                exactEquationWithoutCorrelationModel ∧
              ¬exactEquationWithoutCorrelationContext.EstablishedExactMemoryKernelReductionAt
                exactEquationWithoutCorrelationModel := by
  have setup :
      exactEquationWithoutCorrelationContext.SelectedExactReductionSetupAt
        exactEquationWithoutCorrelationModel := by
    simp [SelectedExactReductionSetupAt, SelectedMemoryKernelSemanticsAt,
      ExactReductionSetupDataAt,
      MemoryKernelReductionModel.ExactReductionSetup,
      exactEquationWithoutCorrelationModel,
      exactEquationWithoutCorrelationContext, completedContext, modelAt]
  have exactCalculation :
      exactEquationWithoutCorrelationContext.ExactReductionCalculationAt
        exactEquationWithoutCorrelationModel := by
    intro _setup
    exact ⟨trivial, trivial, trivial, trivial⟩
  have equation :
      exactEquationWithoutCorrelationModel.exactEquationHoldsAt
        exactEquationWithoutCorrelationModel.exactEquation
          exactEquationWithoutCorrelationModel.selectedVariables
            exactEquationWithoutCorrelationModel.system
              exactEquationWithoutCorrelationModel.exactRegime := by
    trivial
  have noCorrelation :
      ¬exactEquationWithoutCorrelationContext.ForceCorrelationCalculationAt
        exactEquationWithoutCorrelationModel := by
    intro correlation
    exact (correlation setup).1
  have noRoute :
      ¬exactEquationWithoutCorrelationContext.ExactMemoryKernelRouteApplicableAt
        exactEquationWithoutCorrelationModel := by
    intro route
    exact noCorrelation route.2.2
  refine ⟨setup, exactCalculation, equation, noCorrelation, noRoute, ?_⟩
  intro established
  exact noRoute
    (exactEquationWithoutCorrelationContext
      |>.established_exact_reduction_exposes_complete_route
        established)

def completedExactResult :
    completedContext.EstablishedExactMemoryKernelReductionAt completedModel :=
  completedContext.applicable_exact_route_establishes_exact_memory_kernel_reduction
    (completedContext.setup_and_calculations_make_exact_route_applicable
      (by
        simp [SelectedExactReductionSetupAt,
          SelectedMemoryKernelSemanticsAt, ExactReductionSetupDataAt,
          MemoryKernelReductionModel.ExactReductionSetup,
          completedModel, completedContext, modelAt])
      (by
        intro _
        exact ⟨trivial, trivial, trivial, trivial⟩)
      (by
        intro _
        exact ⟨trivial, trivial⟩))

def exactWithoutTimeScaleSeparationContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      timeScaleSeparatedAt := fun _ _ _ _ => False }

def exactWithoutTimeScaleSeparationModel :=
  exactWithoutTimeScaleSeparationContext.modelAt

def exactWithoutTimeScaleSeparationResult :
    exactWithoutTimeScaleSeparationContext
      |>.EstablishedExactMemoryKernelReductionAt
        exactWithoutTimeScaleSeparationModel :=
  exactWithoutTimeScaleSeparationContext
    |>.applicable_exact_route_establishes_exact_memory_kernel_reduction
      (exactWithoutTimeScaleSeparationContext
        |>.setup_and_calculations_make_exact_route_applicable
          (by
            simp [SelectedExactReductionSetupAt,
              SelectedMemoryKernelSemanticsAt, ExactReductionSetupDataAt,
              MemoryKernelReductionModel.ExactReductionSetup,
              exactWithoutTimeScaleSeparationModel,
              exactWithoutTimeScaleSeparationContext, completedContext,
              modelAt])
          (by
            intro _
            exact ⟨trivial, trivial, trivial, trivial⟩)
          (by
            intro _
            exact ⟨trivial, trivial⟩))

/--
The complete exact memory result and its noise-memory relation do not license
the local approximation when the shared time-scale-separation premise fails.
This is a model-native countermodel, not a pair of unrelated Boolean labels.
-/
theorem noise_memory_relation_does_not_supply_local_approximation :
    (exactWithoutTimeScaleSeparationContext
        |>.EstablishedExactMemoryKernelReductionAt
          exactWithoutTimeScaleSeparationModel) ∧
      exactWithoutTimeScaleSeparationModel.noiseMemoryRelationAt
        exactWithoutTimeScaleSeparationModel.residualForce
          exactWithoutTimeScaleSeparationModel.memoryKernel
            exactWithoutTimeScaleSeparationModel.system
              exactWithoutTimeScaleSeparationModel.environment
                exactWithoutTimeScaleSeparationModel.exactRegime ∧
        ¬exactWithoutTimeScaleSeparationModel.LocalApproximationSetup ∧
          ¬(exactWithoutTimeScaleSeparationContext
            |>.LocalMemoryApproximationRouteApplicableAt
              exactWithoutTimeScaleSeparationModel) ∧
            ¬(exactWithoutTimeScaleSeparationContext
              |>.EstablishedMemoryKernelReductionAt
                exactWithoutTimeScaleSeparationModel) := by
  refine
    ⟨exactWithoutTimeScaleSeparationResult, trivial, ?_, ?_, ?_⟩
  · intro localSetup
    exact localSetup.2
  · intro localRoute
    exact localRoute.1.2.2
  · intro combined
    exact combined.2.2.1.2

/--
Completed exact outputs, their reconstructed route, the ordinary explanation,
and the full selected phenomenon do not reconstruct an independent paper-local
derivation.
-/
theorem
    completed_exact_outputs_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedExactMemoryKernelReductionAt completedModel ∧
      ((completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedExactMemoryKernelPhenomenon
            completedModel.exactRegime) ∧
        completedContext.ExactMemoryKernelRouteApplicableAt completedModel ∧
          completedContext.DirectStructuralExactMemoryKernelExplanationAt
              completedModel ∧
            ¬(completedContext
              |>.DirectSourceStructuralExactMemoryKernelExplanationAt
                completedModel () (fun _ : Unit => False)) := by
  have route :
      completedContext.ExactMemoryKernelRouteApplicableAt completedModel :=
    completedContext.established_exact_reduction_exposes_complete_route
      completedExactResult
  have phenomenonAt :
      completedModel.SelectedExactMemoryKernelPhenomenonAt :=
    completedContext
      |>.applicable_exact_route_establishes_selected_exact_memory_kernel_phenomenon
        route
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedExactMemoryKernelPhenomenon
            completedModel.exactRegime :=
    ⟨rfl, rfl, rfl, phenomenonAt⟩
  have ordinaryExplanation :
      completedContext.DirectStructuralExactMemoryKernelExplanationAt
        completedModel :=
    completedContext
      |>.applicable_exact_route_realizes_structural_memory_kernel_explanation
        route
  have noExplanation :
      ¬(completedContext
        |>.DirectSourceStructuralExactMemoryKernelExplanationAt
          completedModel () (fun _ : Unit => False)) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.1
  exact
    ⟨completedExactResult, phenomenon, route, ordinaryExplanation,
      noExplanation⟩

/--
The same completed exact route realizes the ordinary derivational reduction
but cannot manufacture a paper-local source derivation.
-/
theorem
    completed_exact_outputs_and_route_without_source_derivation_have_no_source_derivational_reduction :
    completedContext.EstablishedExactMemoryKernelReductionAt completedModel ∧
      completedContext.ExactMemoryKernelRouteApplicableAt completedModel ∧
        completedModel.DirectExactMemoryDerivationalReductionAt ∧
          ¬completedModel.DirectSourceExactMemoryDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route :
      completedContext.ExactMemoryKernelRouteApplicableAt completedModel :=
    completedContext.established_exact_reduction_exposes_complete_route
      completedExactResult
  have ordinary :=
    completedContext
      |>.applicable_exact_route_realizes_exact_memory_derivational_reduction
        route
  refine ⟨completedExactResult, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

def completedLocalResult :
    completedContext.EstablishedLocalMemoryApproximationAt completedModel :=
  completedContext.applicable_local_route_establishes_local_memory_approximation
    (completedContext.exact_result_and_local_inputs_make_local_route_applicable
      (by
        exact ⟨completedExactResult, trivial, trivial⟩)
      (by
        intro _
        exact ⟨trivial, trivial, trivial⟩))

def completedResult :
    completedContext.EstablishedMemoryKernelReductionAt completedModel :=
  ⟨rfl, completedExactResult.2, completedLocalResult.2⟩

theorem completed_model_exhibits_nonvacuous_memory_kernel_reduction :
    completedModel.NonvacuousMemoryKernelReductionAt :=
  completedContext
    |>.established_reduction_exhibits_nonvacuous_memory_kernel_reduction
      completedResult

def rejectingInterpretation :
    MemoryKernelReductionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMemoryKernelModel := fun _ _ => False
  memoryKernelModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completedContext.EstablishedMemoryKernelReductionAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  have rejected := grounding.1.1
  simp [toTheoryModelContext, rejectingInterpretation,
    memoryKernelTheoryAt] at rejected

def groundingWithoutRouteContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      exactReductionCalculatedAt := fun _ _ _ _ _ _ _ _ _ => False
      exactEquationHoldsAt := fun _ _ _ _ => False
      memoryRepresentsEliminatedInfluenceAt := fun _ _ _ _ _ => False
      residualForceConditionAt := fun _ _ _ _ _ => False
      forceCorrelationCalculatedAt := fun _ _ _ _ _ => False
      noiseMemoryRelationAt := fun _ _ _ _ _ => False
      memoryLocalizationCalculatedAt := fun _ _ _ => False
      localEquationHoldsAt := fun _ _ _ _ => False
      localApproximationQualifiedAt := fun _ _ _ _ => False }

def groundingWithoutRouteModel := groundingWithoutRouteContext.modelAt

/--
The complete full-dynamics setup can realize the selected micro/macro pair
without supporting it through an actually performed exact reduction.
-/
theorem exact_setup_without_performed_reduction_does_not_realize_derivational_reduction :
    groundingWithoutRouteModel.toDerivationalReductionContext.realizes
        groundingWithoutRouteModel.selectedExactMemoryMicrodescription
          groundingWithoutRouteModel.selectedExactMemoryMacrodescription ∧
      ¬groundingWithoutRouteModel.DirectExactMemoryDerivationalReductionAt := by
  refine ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  intro reduction
  exact reduction.2.2.1.2.2.1

def reductionSupportWithoutExactEquationContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      exactEquationHoldsAt := fun _ _ _ _ => False }

def reductionSupportWithoutExactEquationModel :=
  reductionSupportWithoutExactEquationContext.modelAt

/--
A performed reduction with memory and residual-force support still needs the
selected exact reduced equation to exhibit the macro behavior.
-/
theorem reduction_support_without_exact_equation_does_not_realize_derivational_reduction :
    reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.realizes
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMicrodescription
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMacrodescription ∧
      reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.microSupports
          reductionSupportWithoutExactEquationModel.selectedExactMemoryMicrodescription
          reductionSupportWithoutExactEquationModel.selectedExactMemoryReducedBehavior ∧
        ¬(reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.macroExhibits
            reductionSupportWithoutExactEquationModel.selectedExactMemoryMacrodescription
            reductionSupportWithoutExactEquationModel.selectedExactMemoryReducedBehavior) ∧
          ¬reductionSupportWithoutExactEquationModel.DirectExactMemoryDerivationalReductionAt := by
  have realizes :
      reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.realizes
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMicrodescription
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMacrodescription :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
  have supports :
      reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.microSupports
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMicrodescription
        reductionSupportWithoutExactEquationModel.selectedExactMemoryReducedBehavior :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
  have noExhibition :
      ¬(reductionSupportWithoutExactEquationModel.toDerivationalReductionContext.macroExhibits
        reductionSupportWithoutExactEquationModel.selectedExactMemoryMacrodescription
        reductionSupportWithoutExactEquationModel.selectedExactMemoryReducedBehavior) := by
    intro exhibited
    exact exhibited.2.2
  refine ⟨realizes, supports, noExhibition, ?_⟩
  intro reduction
  exact noExhibition reduction.2.2.2

def acceptingInterpretation :
    MemoryKernelReductionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMemoryKernelModel := fun _ _ => True
  memoryKernelModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      acceptingInterpretation () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    acceptingInterpretation
      (by
        simp [SelectedMemoryKernelSetupAt, SelectedExactReductionSetupAt,
          SelectedMemoryKernelSemanticsAt, ExactReductionSetupDataAt,
          MemoryKernelReductionModel.ExactReductionSetup,
          MemoryKernelReductionModel.LocalApproximationSetup,
          groundingWithoutRouteModel, groundingWithoutRouteContext,
          completedContext, modelAt])
      trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_the_technical_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext.ExactMemoryKernelRouteApplicableAt
        groundingWithoutRouteModel) := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  simp [ExactMemoryKernelRouteApplicableAt,
    ExactReductionCalculationAt, ForceCorrelationCalculationAt,
    SelectedExactReductionSetupAt, ExactReductionSetupDataAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    groundingWithoutRouteModel, groundingWithoutRouteContext,
    completedContext, modelAt]

theorem
    theory_model_grounding_does_not_supply_direct_memory_kernel_reduction :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.EstablishedMemoryKernelReductionAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  simp [EstablishedMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
    groundingWithoutRouteModel, groundingWithoutRouteContext,
    completedContext, modelAt]

def vacuousCalculationContext :
    MemoryKernelReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with validity := { validAt := fun _ _ => False } }

def vacuousCalculationModel := vacuousCalculationContext.modelAt

theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_memory_kernel_reduction :
    vacuousCalculationContext.ExactReductionCalculationAt
        vacuousCalculationModel ∧
      vacuousCalculationContext.ForceCorrelationCalculationAt
          vacuousCalculationModel ∧
        vacuousCalculationContext.MemoryLocalizationCalculationAt
            vacuousCalculationModel ∧
          ¬vacuousCalculationModel.NonvacuousMemoryKernelReductionAt := by
  simp [ExactReductionCalculationAt, ForceCorrelationCalculationAt,
    MemoryLocalizationCalculationAt, SelectedExactReductionSetupAt,
    SelectedLocalApproximationSetupAt, EstablishedExactMemoryKernelReductionAt,
    ExactReductionSetupDataAt,
    MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    vacuousCalculationModel, vacuousCalculationContext, completedContext,
    modelAt]

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      acceptingInterpretation.theoryClaim
          () groundingWithoutRouteModel claim ∧
        acceptingInterpretation.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬(groundingWithoutRouteContext.ExactMemoryKernelRouteApplicableAt
        groundingWithoutRouteModel) := by
  exact
    ⟨fun _ => ⟨trivial, trivial⟩,
      theory_model_grounding_does_not_supply_the_technical_route.2⟩

def constructionActivityContext :
    MemoryKernelReductionContext
      Unit Unit Bool Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedEnvironment := ()
  selectedConstruction := false
  selectedVariables := ()
  selectedFullDynamics := ()
  selectedExactEquation := ()
  selectedLocalEquation := ()
  selectedMemoryKernel := ()
  selectedResidualForce := ()
  selectedExactRegime := ()
  selectedLocalRegime := ()
  validity := { validAt := fun _ _ => True }
  fullDynamicsDescribesAt := fun _ _ _ _ => True
  selectedVariablesAt := fun _ _ _ => True
  constructionAppliesAt :=
    fun construction _ _ _ => construction = false
  exactReductionCalculatedAt := fun _ _ _ _ _ _ _ _ _ => True
  exactEquationHoldsAt := fun _ _ _ _ => True
  memoryRepresentsEliminatedInfluenceAt := fun _ _ _ _ _ => True
  residualForceConditionAt := fun _ _ _ _ _ => True
  forceCorrelationCalculatedAt := fun _ _ _ _ _ => True
  noiseMemoryRelationAt := fun _ _ _ _ _ => True
  exactScopeQualifiedAt :=
    fun construction _ _ _ => construction = false
  timeScaleSeparatedAt := fun _ _ _ _ => True
  memoryLocalizationCalculatedAt := fun _ _ _ => True
  localEquationHoldsAt := fun _ _ _ _ => True
  localApproximationQualifiedAt :=
    fun _ construction _ _ => construction = false

def constructionActivityModel := constructionActivityContext.modelAt

def changedConstructionModel :
    MemoryKernelReductionModel
      Unit Unit Bool Unit Unit Unit Unit Unit Unit :=
  { constructionActivityModel with construction := true }

theorem selected_reduction_construction_is_semantically_active :
    constructionActivityContext.ExactReductionSetupDataAt
        constructionActivityModel ∧
      constructionActivityModel.localApproximationQualifiedAt
          constructionActivityModel.localEquation
          constructionActivityModel.construction
          constructionActivityModel.system
          constructionActivityModel.localRegime ∧
        ¬constructionActivityContext.ExactReductionSetupDataAt
          changedConstructionModel ∧
          ¬changedConstructionModel.localApproximationQualifiedAt
            changedConstructionModel.localEquation
            changedConstructionModel.construction
            changedConstructionModel.system
            changedConstructionModel.localRegime := by
  simp [ExactReductionSetupDataAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    constructionActivityModel,
    changedConstructionModel, constructionActivityContext, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    MemoryKernelReductionContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedEnvironment := false
  selectedConstruction := false
  selectedVariables := false
  selectedFullDynamics := false
  selectedExactEquation := false
  selectedLocalEquation := false
  selectedMemoryKernel := false
  selectedResidualForce := false
  selectedExactRegime := false
  selectedLocalRegime := false
  validity := {
    validAt := fun system regime =>
      system = false ∧ regime = false
  }
  fullDynamicsDescribesAt := fun dynamics system environment regime =>
    dynamics = false ∧ system = false ∧ environment = false ∧ regime = false
  selectedVariablesAt := fun selectedVars system regime =>
    selectedVars = false ∧ system = false ∧ regime = false
  constructionAppliesAt := fun construction system environment regime =>
    construction = false ∧ system = false ∧ environment = false ∧
      regime = false
  exactReductionCalculatedAt :=
    fun selectedVars dynamics equation kernel force construction system
        environment regime =>
      selectedVars = false ∧ dynamics = false ∧ equation = false ∧
        kernel = false ∧ force = false ∧ construction = false ∧
          system = false ∧ environment = false ∧ regime = false
  exactEquationHoldsAt := fun equation selectedVars system regime =>
    equation = false ∧ selectedVars = false ∧ system = false ∧ regime = false
  memoryRepresentsEliminatedInfluenceAt :=
    fun kernel equation environment system regime =>
      kernel = false ∧ equation = false ∧ environment = false ∧
        system = false ∧ regime = false
  residualForceConditionAt := fun force selectedVars system environment regime =>
    force = false ∧ selectedVars = false ∧ system = false ∧
      environment = false ∧ regime = false
  forceCorrelationCalculatedAt := fun force kernel system environment regime =>
    force = false ∧ kernel = false ∧ system = false ∧
      environment = false ∧ regime = false
  noiseMemoryRelationAt := fun force kernel system environment regime =>
    force = false ∧ kernel = false ∧ system = false ∧
      environment = false ∧ regime = false
  exactScopeQualifiedAt := fun construction system environment regime =>
    construction = false ∧ system = false ∧ environment = false ∧
      regime = false
  timeScaleSeparatedAt := fun kernel selectedVars system regime =>
    kernel = false ∧ selectedVars = false ∧ system = false ∧ regime = false
  memoryLocalizationCalculatedAt := fun kernel system regime =>
    kernel = false ∧ system = false ∧ regime = false
  localEquationHoldsAt := fun equation selectedVars system regime =>
    equation = false ∧ selectedVars = false ∧ system = false ∧ regime = false
  localApproximationQualifiedAt := fun equation construction system regime =>
    equation = false ∧ construction = false ∧ system = false ∧
      regime = false

def sensitivityModel := sensitivityContext.modelAt

inductive IndexMutation where
  | system
  | environment
  | construction
  | selectedVariables
  | fullDynamics
  | exactEquation
  | localEquation
  | memoryKernel
  | residualForce
  | exactRegime
  | localRegime
deriving DecidableEq, Repr

def mutateIndex : IndexMutation ->
    MemoryKernelReductionModel Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => { sensitivityModel with system := true }
  | .environment => { sensitivityModel with environment := true }
  | .construction => { sensitivityModel with construction := true }
  | .selectedVariables => { sensitivityModel with selectedVariables := true }
  | .fullDynamics => { sensitivityModel with fullDynamics := true }
  | .exactEquation => { sensitivityModel with exactEquation := true }
  | .localEquation => { sensitivityModel with localEquation := true }
  | .memoryKernel => { sensitivityModel with memoryKernel := true }
  | .residualForce => { sensitivityModel with residualForce := true }
  | .exactRegime => { sensitivityModel with exactRegime := true }
  | .localRegime => { sensitivityModel with localRegime := true }

theorem every_selected_index_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedMemoryKernelSemanticsAt
        (mutateIndex mutation) := by
  intro mutation selected
  change mutateIndex mutation = sensitivityModel at selected
  cases mutation with
  | system =>
      have h := congrArg MemoryKernelReductionModel.system selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | environment =>
      have h := congrArg MemoryKernelReductionModel.environment selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | construction =>
      have h := congrArg MemoryKernelReductionModel.construction selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | selectedVariables =>
      have h := congrArg MemoryKernelReductionModel.selectedVariables selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | fullDynamics =>
      have h := congrArg MemoryKernelReductionModel.fullDynamics selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | exactEquation =>
      have h := congrArg MemoryKernelReductionModel.exactEquation selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | localEquation =>
      have h := congrArg MemoryKernelReductionModel.localEquation selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | memoryKernel =>
      have h := congrArg MemoryKernelReductionModel.memoryKernel selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | residualForce =>
      have h := congrArg MemoryKernelReductionModel.residualForce selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | exactRegime =>
      have h := congrArg MemoryKernelReductionModel.exactRegime selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | localRegime =>
      have h := congrArg MemoryKernelReductionModel.localRegime selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h

inductive RelationMutation where
  | validAt
  | fullDynamicsDescribesAt
  | selectedVariablesAt
  | constructionAppliesAt
  | exactReductionCalculatedAt
  | exactEquationHoldsAt
  | memoryRepresentsEliminatedInfluenceAt
  | residualForceConditionAt
  | forceCorrelationCalculatedAt
  | noiseMemoryRelationAt
  | exactScopeQualifiedAt
  | timeScaleSeparatedAt
  | memoryLocalizationCalculatedAt
  | localEquationHoldsAt
  | localApproximationQualifiedAt
deriving DecidableEq, Repr

def mutateRelation : RelationMutation ->
    MemoryKernelReductionModel Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .validAt => { sensitivityModel with validAt := fun _ _ => False }
  | .fullDynamicsDescribesAt =>
      { sensitivityModel with fullDynamicsDescribesAt := fun _ _ _ _ => False }
  | .selectedVariablesAt =>
      { sensitivityModel with selectedVariablesAt := fun _ _ _ => False }
  | .constructionAppliesAt =>
      { sensitivityModel with constructionAppliesAt := fun _ _ _ _ => False }
  | .exactReductionCalculatedAt =>
      { sensitivityModel with
          exactReductionCalculatedAt := fun _ _ _ _ _ _ _ _ _ => False }
  | .exactEquationHoldsAt =>
      { sensitivityModel with exactEquationHoldsAt := fun _ _ _ _ => False }
  | .memoryRepresentsEliminatedInfluenceAt =>
      { sensitivityModel with
          memoryRepresentsEliminatedInfluenceAt := fun _ _ _ _ _ => False }
  | .residualForceConditionAt =>
      { sensitivityModel with residualForceConditionAt := fun _ _ _ _ _ => False }
  | .forceCorrelationCalculatedAt =>
      { sensitivityModel with
          forceCorrelationCalculatedAt := fun _ _ _ _ _ => False }
  | .noiseMemoryRelationAt =>
      { sensitivityModel with noiseMemoryRelationAt := fun _ _ _ _ _ => False }
  | .exactScopeQualifiedAt =>
      { sensitivityModel with exactScopeQualifiedAt := fun _ _ _ _ => False }
  | .timeScaleSeparatedAt =>
      { sensitivityModel with timeScaleSeparatedAt := fun _ _ _ _ => False }
  | .memoryLocalizationCalculatedAt =>
      { sensitivityModel with
          memoryLocalizationCalculatedAt := fun _ _ _ => False }
  | .localEquationHoldsAt =>
      { sensitivityModel with localEquationHoldsAt := fun _ _ _ _ => False }
  | .localApproximationQualifiedAt =>
      { sensitivityModel with
          localApproximationQualifiedAt := fun _ _ _ _ => False }

theorem sensitivity_model_exhibits_nonvacuous_memory_kernel_reduction :
    sensitivityModel.NonvacuousMemoryKernelReductionAt := by
  simp [
    MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousLocalMemoryApproximationAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    MemoryKernelReductionModel.LocalApproximationSetup,
    sensitivityModel, sensitivityContext, modelAt]

theorem
    every_selected_index_directly_changes_nonvacuous_memory_kernel_reduction :
    ∀ mutation,
      ¬(mutateIndex mutation).NonvacuousMemoryKernelReductionAt := by
  intro mutation
  cases mutation <;>
    simp [
      MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
      MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
      MemoryKernelReductionModel.NonvacuousLocalMemoryApproximationAt,
      MemoryKernelReductionModel.ExactReductionSetup,
      MemoryKernelReductionModel.LocalApproximationSetup,
      mutateIndex, sensitivityModel, sensitivityContext, modelAt]

theorem
    every_route_relation_directly_changes_nonvacuous_memory_kernel_reduction :
    ∀ mutation,
      ¬(mutateRelation mutation).NonvacuousMemoryKernelReductionAt := by
  intro mutation
  cases mutation <;>
    simp [
      MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
      MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
      MemoryKernelReductionModel.NonvacuousLocalMemoryApproximationAt,
      MemoryKernelReductionModel.ExactReductionSetup,
      MemoryKernelReductionModel.LocalApproximationSetup,
      mutateRelation, sensitivityModel, sensitivityContext, modelAt]

theorem every_route_relation_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedMemoryKernelSemanticsAt
        (mutateRelation mutation) := by
  intro mutation selected
  change mutateRelation mutation = sensitivityModel at selected
  cases mutation with
  | validAt =>
      have h := congrArg (fun model => model.validAt false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | fullDynamicsDescribesAt =>
      have h := congrArg
        (fun model => model.fullDynamicsDescribesAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | selectedVariablesAt =>
      have h := congrArg
        (fun model => model.selectedVariablesAt false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | constructionAppliesAt =>
      have h := congrArg
        (fun model => model.constructionAppliesAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | exactReductionCalculatedAt =>
      have h := congrArg
        (fun model => model.exactReductionCalculatedAt
          false false false false false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | exactEquationHoldsAt =>
      have h := congrArg
        (fun model => model.exactEquationHoldsAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | memoryRepresentsEliminatedInfluenceAt =>
      have h := congrArg
        (fun model => model.memoryRepresentsEliminatedInfluenceAt
          false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | residualForceConditionAt =>
      have h := congrArg
        (fun model => model.residualForceConditionAt
          false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | forceCorrelationCalculatedAt =>
      have h := congrArg
        (fun model => model.forceCorrelationCalculatedAt
          false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | noiseMemoryRelationAt =>
      have h := congrArg
        (fun model => model.noiseMemoryRelationAt
          false false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | exactScopeQualifiedAt =>
      have h := congrArg
        (fun model => model.exactScopeQualifiedAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | timeScaleSeparatedAt =>
      have h := congrArg
        (fun model => model.timeScaleSeparatedAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | memoryLocalizationCalculatedAt =>
      have h := congrArg
        (fun model => model.memoryLocalizationCalculatedAt false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | localEquationHoldsAt =>
      have h := congrArg
        (fun model => model.localEquationHoldsAt false false false false)
        selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | localApproximationQualifiedAt =>
      have h := congrArg
        (fun model => model.localApproximationQualifiedAt
          false false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h

end ModelSensitivity

inductive PhysicalMemorySource where
  | mori1965ProjectedCollectiveTransport
  | zwanzig1973NonlinearShiftedHarmonicBath
deriving DecidableEq, Repr

inductive PhysicalMemorySystem where
  | nearEquilibriumCollectiveManyBodyVariable
  | arbitrarilyNonlinearBrownianParticle
deriving DecidableEq, Repr

inductive PhysicalMemoryEnvironment where
  | orthogonalManyBodyDegreesOfFreedom
  | conditionallyCanonicalShiftedHarmonicOscillators
deriving DecidableEq, Repr

inductive PhysicalMemoryConstruction where
  | temperatureDependentOrthogonalLiouvilleProjection
  | exactShiftedQuadraticOscillatorElimination
  | unprojectedBareMechanicalForceControl
  | unshiftedUnconditionedBathControl
deriving DecidableEq, Repr

inductive PhysicalMemoryVariables where
  | selectedLinearCollectiveVariable
  | nonlinearParticlePositionAndMomentum
deriving DecidableEq, Repr

inductive PhysicalMemoryDynamics where
  | projectedComplementLiouvilleEvolution
  | coupledNonlinearSystemAndHarmonicBath
deriving DecidableEq, Repr

inductive PhysicalMemoryEquation where
  | moriExactProjectedGeneralizedLangevin
  | moriQualifiedShortMemoryTransport
  | zwanzigExactNonlinearNonMarkovianLangevin
  | zwanzigQualifiedDebyeMarkovApproximation
deriving DecidableEq, Repr

inductive PhysicalMemoryKernel where
  | covarianceNormalizedProjectedForceCorrelation
  | discreteOscillatorCosineMemory
  | continuumDebyeSincMemory
  | zeroMemoryControl
deriving DecidableEq, Repr

inductive PhysicalMemoryForce where
  | complementPropagatedOrthogonalRandomForce
  | conditionalGaussianShiftedBathNoise
  | unprojectedBareMechanicalForce
  | biasedUnconditionedBathNoise
deriving DecidableEq, Repr

inductive PhysicalMemoryRegime where
  | moriNearEquilibriumExactProjection
  | moriSeparatedMicroscopicMemory
  | zwanzigExactFiniteOscillatorBath
  | zwanzigDebyeContinuumSlowSystem
  | zwanzigContinuumWithoutSlowMotion
deriving DecidableEq, Repr

inductive PhysicalMemorySourceBridge where
  | moriTemperatureDependentDynamicalScalarProduct
  | moriProjectionComplementPropagatesRandomForce
  | moriForceOrthogonalToSelectedVariables
  | moriDampingUsesInverseVariableCovariance
  | moriBareForceCorrelationDoesNotResolvePlateau
  | moriThermalAftereffectDiffersFromMechanicalResponse
  | zwanzigArbitraryNonlinearSystemForce
  | zwanzigShiftedQuadraticHarmonicBath
  | zwanzigConditionalCanonicalInitialBathStatistics
  | zwanzigDiscreteCosineKernelRetainsFiniteBathRecurrences
  | zwanzigNoiseCorrelationEqualsBoltzmannTemperatureTimesKernel
  | zwanzigDebyeContinuumSuppressesLongRecurrences
  | zwanzigEqualScaledCouplingsProduceSincKernel
  | zwanzigMarkovLocalizationRequiresSlowSystemMotion
deriving DecidableEq, Repr

inductive PhysicalMemoryInterpretiveClaim where
  | selectedExactMemoryEquationEstablished
  | qualifiedShortMemoryApproximationEstablished
  | moriBareMechanicalForceCanReplaceProjectedRandomForce
  | moriThermalAftereffectEqualsMechanicalSusceptibility
  | zwanzigFiniteBathIsAutomaticallyMarkovian
  | zwanzigContinuumAloneLicensesDeltaMemory
  | zwanzigNonlinearConstructionAppliesToArbitraryBathCouplings
deriving DecidableEq, Repr

structure PhysicalMemorySourceReadout where
  source : PhysicalMemorySource
  temperature : Real
  boltzmannConstant : Real
  selectedVariableCovariance : Real
  projectedForceCovariance : Real
  bareMechanicalForceCovariance : Real
  memoryKernelAmplitude : Real
  forceVariableCorrelation : Real
  orthogonalPropagationResidual : Real
  bathSpringStiffness : Real
  conditionalBathMeanDisplacement : Real
  conditionalBathVariance : Real
  oscillatorFrequency : Real
  oscillatorCoupling : Real
  oscillatorModeCount : Nat
  finiteBathRecurrenceRetained : Bool
  continuumApproximationTaken : Bool
  debyeCutoffFrequency : Real
  bathMemoryTime : Real
  systemMotionTime : Real
  nonlinearSystemForceAmplitude : Real

def physicalMoriReadout : PhysicalMemorySourceReadout where
  source := .mori1965ProjectedCollectiveTransport
  temperature := 2
  boltzmannConstant := 1
  selectedVariableCovariance := 2
  projectedForceCovariance := 4
  bareMechanicalForceCovariance := 5
  memoryKernelAmplitude := 2
  forceVariableCorrelation := 0
  orthogonalPropagationResidual := 0
  bathSpringStiffness := 0
  conditionalBathMeanDisplacement := 0
  conditionalBathVariance := 0
  oscillatorFrequency := 0
  oscillatorCoupling := 0
  oscillatorModeCount := 0
  finiteBathRecurrenceRetained := false
  continuumApproximationTaken := false
  debyeCutoffFrequency := 0
  bathMemoryTime := 1
  systemMotionTime := 4
  nonlinearSystemForceAmplitude := 0

def physicalZwanzigReadout : PhysicalMemorySourceReadout where
  source := .zwanzig1973NonlinearShiftedHarmonicBath
  temperature := 2
  boltzmannConstant := 1
  selectedVariableCovariance := 2
  projectedForceCovariance := 2
  bareMechanicalForceCovariance := 0
  memoryKernelAmplitude := 1
  forceVariableCorrelation := 0
  orthogonalPropagationResidual := 0
  bathSpringStiffness := 2
  conditionalBathMeanDisplacement := 0
  conditionalBathVariance := 1
  oscillatorFrequency := 2
  oscillatorCoupling := 2
  oscillatorModeCount := 1024
  finiteBathRecurrenceRetained := true
  continuumApproximationTaken := true
  debyeCutoffFrequency := 2
  bathMemoryTime := 1
  systemMotionTime := 4
  nonlinearSystemForceAmplitude := 1

def physicalMemoryReadoutAt :
    PhysicalMemorySource → PhysicalMemorySourceReadout
  | .mori1965ProjectedCollectiveTransport => physicalMoriReadout
  | .zwanzig1973NonlinearShiftedHarmonicBath => physicalZwanzigReadout

def physicalMemorySystemAt : PhysicalMemorySource → PhysicalMemorySystem
  | .mori1965ProjectedCollectiveTransport =>
      .nearEquilibriumCollectiveManyBodyVariable
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .arbitrarilyNonlinearBrownianParticle

def physicalMemoryEnvironmentAt :
    PhysicalMemorySource → PhysicalMemoryEnvironment
  | .mori1965ProjectedCollectiveTransport =>
      .orthogonalManyBodyDegreesOfFreedom
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .conditionallyCanonicalShiftedHarmonicOscillators

def physicalMemoryConstructionAt :
    PhysicalMemorySource → PhysicalMemoryConstruction
  | .mori1965ProjectedCollectiveTransport =>
      .temperatureDependentOrthogonalLiouvilleProjection
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .exactShiftedQuadraticOscillatorElimination

def physicalMemoryVariablesAt :
    PhysicalMemorySource → PhysicalMemoryVariables
  | .mori1965ProjectedCollectiveTransport =>
      .selectedLinearCollectiveVariable
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .nonlinearParticlePositionAndMomentum

def physicalMemoryDynamicsAt : PhysicalMemorySource → PhysicalMemoryDynamics
  | .mori1965ProjectedCollectiveTransport =>
      .projectedComplementLiouvilleEvolution
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .coupledNonlinearSystemAndHarmonicBath

def physicalMemoryExactEquationAt :
    PhysicalMemorySource → PhysicalMemoryEquation
  | .mori1965ProjectedCollectiveTransport =>
      .moriExactProjectedGeneralizedLangevin
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .zwanzigExactNonlinearNonMarkovianLangevin

def physicalMemoryLocalEquationAt :
    PhysicalMemorySource → PhysicalMemoryEquation
  | .mori1965ProjectedCollectiveTransport =>
      .moriQualifiedShortMemoryTransport
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .zwanzigQualifiedDebyeMarkovApproximation

def physicalMemoryKernelAt : PhysicalMemorySource → PhysicalMemoryKernel
  | .mori1965ProjectedCollectiveTransport =>
      .covarianceNormalizedProjectedForceCorrelation
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .discreteOscillatorCosineMemory

def physicalMemoryForceAt : PhysicalMemorySource → PhysicalMemoryForce
  | .mori1965ProjectedCollectiveTransport =>
      .complementPropagatedOrthogonalRandomForce
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .conditionalGaussianShiftedBathNoise

def physicalMemoryExactRegimeAt :
    PhysicalMemorySource → PhysicalMemoryRegime
  | .mori1965ProjectedCollectiveTransport =>
      .moriNearEquilibriumExactProjection
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .zwanzigExactFiniteOscillatorBath

def physicalMemoryLocalRegimeAt :
    PhysicalMemorySource → PhysicalMemoryRegime
  | .mori1965ProjectedCollectiveTransport =>
      .moriSeparatedMicroscopicMemory
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      .zwanzigDebyeContinuumSlowSystem

def PhysicalMoriProjectedForceAt
    (readout : PhysicalMemorySourceReadout) : Prop :=
  readout.source = .mori1965ProjectedCollectiveTransport ∧
    0 < readout.temperature ∧
      0 < readout.selectedVariableCovariance ∧
        0 < readout.memoryKernelAmplitude ∧
          readout.projectedForceCovariance =
              readout.memoryKernelAmplitude * readout.selectedVariableCovariance ∧
            readout.forceVariableCorrelation = 0 ∧
              readout.orthogonalPropagationResidual = 0 ∧
                readout.bareMechanicalForceCovariance ≠
                  readout.projectedForceCovariance

def PhysicalZwanzigShiftedCanonicalBathAt
    (readout : PhysicalMemorySourceReadout) : Prop :=
  readout.source = .zwanzig1973NonlinearShiftedHarmonicBath ∧
    0 < readout.temperature ∧
      0 < readout.boltzmannConstant ∧
        0 < readout.bathSpringStiffness ∧
          readout.conditionalBathMeanDisplacement = 0 ∧
            readout.conditionalBathVariance =
                readout.boltzmannConstant * readout.temperature /
                  readout.bathSpringStiffness ∧
              0 < readout.oscillatorFrequency ∧
                1 < readout.oscillatorModeCount ∧
                  readout.memoryKernelAmplitude =
                      (readout.oscillatorCoupling /
                        readout.oscillatorFrequency) ^ 2 ∧
                    readout.projectedForceCovariance =
                        readout.boltzmannConstant * readout.temperature *
                          readout.memoryKernelAmplitude ∧
                      readout.finiteBathRecurrenceRetained = true ∧
                        readout.nonlinearSystemForceAmplitude ≠ 0

def PhysicalMemorySourceExactConstructionAt
    (source : PhysicalMemorySource)
    (readout : PhysicalMemorySourceReadout) : Prop :=
  (source = .mori1965ProjectedCollectiveTransport ∧
      PhysicalMoriProjectedForceAt readout) ∨
    (source = .zwanzig1973NonlinearShiftedHarmonicBath ∧
      PhysicalZwanzigShiftedCanonicalBathAt readout)

def PhysicalMemoryShortMemoryLicenseAt
    (source : PhysicalMemorySource)
    (readout : PhysicalMemorySourceReadout) : Prop :=
  0 < readout.bathMemoryTime ∧
    readout.bathMemoryTime < readout.systemMotionTime ∧
      ((source = .mori1965ProjectedCollectiveTransport ∧
          PhysicalMoriProjectedForceAt readout) ∨
        (source = .zwanzig1973NonlinearShiftedHarmonicBath ∧
          PhysicalZwanzigShiftedCanonicalBathAt readout ∧
            readout.continuumApproximationTaken = true ∧
              0 < readout.debyeCutoffFrequency))

def physicalMemoryValidity (source : PhysicalMemorySource) :
    ValidityContext PhysicalMemorySystem PhysicalMemoryRegime where
  validAt := fun system regime =>
    system = physicalMemorySystemAt source ∧
      (regime = physicalMemoryExactRegimeAt source ∨
        regime = physicalMemoryLocalRegimeAt source)

def physicalMemoryContextAt (source : PhysicalMemorySource) :
    MemoryKernelReductionContext
      PhysicalMemorySystem PhysicalMemoryEnvironment PhysicalMemoryConstruction
        PhysicalMemoryVariables PhysicalMemoryDynamics PhysicalMemoryEquation
          PhysicalMemoryKernel PhysicalMemoryForce PhysicalMemoryRegime where
  selectedSystem := physicalMemorySystemAt source
  selectedEnvironment := physicalMemoryEnvironmentAt source
  selectedConstruction := physicalMemoryConstructionAt source
  selectedVariables := physicalMemoryVariablesAt source
  selectedFullDynamics := physicalMemoryDynamicsAt source
  selectedExactEquation := physicalMemoryExactEquationAt source
  selectedLocalEquation := physicalMemoryLocalEquationAt source
  selectedMemoryKernel := physicalMemoryKernelAt source
  selectedResidualForce := physicalMemoryForceAt source
  selectedExactRegime := physicalMemoryExactRegimeAt source
  selectedLocalRegime := physicalMemoryLocalRegimeAt source
  validity := physicalMemoryValidity source
  fullDynamicsDescribesAt := fun dynamics system environment regime =>
    dynamics = physicalMemoryDynamicsAt source ∧
      system = physicalMemorySystemAt source ∧
        environment = physicalMemoryEnvironmentAt source ∧
          regime = physicalMemoryExactRegimeAt source
  selectedVariablesAt := fun selected system regime =>
    selected = physicalMemoryVariablesAt source ∧
      system = physicalMemorySystemAt source ∧
        (regime = physicalMemoryExactRegimeAt source ∨
          regime = physicalMemoryLocalRegimeAt source)
  constructionAppliesAt := fun construction system environment regime =>
    construction = physicalMemoryConstructionAt source ∧
      system = physicalMemorySystemAt source ∧
        environment = physicalMemoryEnvironmentAt source ∧
          regime = physicalMemoryExactRegimeAt source
  exactReductionCalculatedAt :=
    fun selected dynamics equation kernel force construction system
        environment regime =>
      selected = physicalMemoryVariablesAt source ∧
        dynamics = physicalMemoryDynamicsAt source ∧
          equation = physicalMemoryExactEquationAt source ∧
            kernel = physicalMemoryKernelAt source ∧
              force = physicalMemoryForceAt source ∧
                construction = physicalMemoryConstructionAt source ∧
                  system = physicalMemorySystemAt source ∧
                    environment = physicalMemoryEnvironmentAt source ∧
                      regime = physicalMemoryExactRegimeAt source ∧
                        PhysicalMemorySourceExactConstructionAt
                          source (physicalMemoryReadoutAt source)
  exactEquationHoldsAt := fun equation selected system regime =>
    equation = physicalMemoryExactEquationAt source ∧
      selected = physicalMemoryVariablesAt source ∧
        system = physicalMemorySystemAt source ∧
          regime = physicalMemoryExactRegimeAt source
  memoryRepresentsEliminatedInfluenceAt :=
    fun kernel equation environment system regime =>
      kernel = physicalMemoryKernelAt source ∧
        equation = physicalMemoryExactEquationAt source ∧
          environment = physicalMemoryEnvironmentAt source ∧
            system = physicalMemorySystemAt source ∧
              regime = physicalMemoryExactRegimeAt source ∧
                0 < (physicalMemoryReadoutAt source).memoryKernelAmplitude
  residualForceConditionAt := fun force selected system environment regime =>
    force = physicalMemoryForceAt source ∧
      selected = physicalMemoryVariablesAt source ∧
        system = physicalMemorySystemAt source ∧
          environment = physicalMemoryEnvironmentAt source ∧
            regime = physicalMemoryExactRegimeAt source ∧
              (physicalMemoryReadoutAt source).forceVariableCorrelation = 0
  forceCorrelationCalculatedAt :=
    fun force kernel system environment regime =>
      force = physicalMemoryForceAt source ∧
        kernel = physicalMemoryKernelAt source ∧
          system = physicalMemorySystemAt source ∧
            environment = physicalMemoryEnvironmentAt source ∧
              regime = physicalMemoryExactRegimeAt source ∧
                0 < (physicalMemoryReadoutAt source).projectedForceCovariance
  noiseMemoryRelationAt := fun force kernel system environment regime =>
    force = physicalMemoryForceAt source ∧
      kernel = physicalMemoryKernelAt source ∧
        system = physicalMemorySystemAt source ∧
          environment = physicalMemoryEnvironmentAt source ∧
            regime = physicalMemoryExactRegimeAt source ∧
              PhysicalMemorySourceExactConstructionAt
                source (physicalMemoryReadoutAt source)
  exactScopeQualifiedAt := fun construction system environment regime =>
    construction = physicalMemoryConstructionAt source ∧
      system = physicalMemorySystemAt source ∧
        environment = physicalMemoryEnvironmentAt source ∧
          regime = physicalMemoryExactRegimeAt source ∧
            PhysicalMemorySourceExactConstructionAt
              source (physicalMemoryReadoutAt source)
  timeScaleSeparatedAt := fun kernel selected system regime =>
    kernel = physicalMemoryKernelAt source ∧
      selected = physicalMemoryVariablesAt source ∧
        system = physicalMemorySystemAt source ∧
          regime = physicalMemoryLocalRegimeAt source ∧
            PhysicalMemoryShortMemoryLicenseAt
              source (physicalMemoryReadoutAt source)
  memoryLocalizationCalculatedAt := fun kernel system regime =>
    kernel = physicalMemoryKernelAt source ∧
      system = physicalMemorySystemAt source ∧
        regime = physicalMemoryLocalRegimeAt source ∧
          PhysicalMemoryShortMemoryLicenseAt
            source (physicalMemoryReadoutAt source)
  localEquationHoldsAt := fun equation selected system regime =>
    equation = physicalMemoryLocalEquationAt source ∧
      selected = physicalMemoryVariablesAt source ∧
        system = physicalMemorySystemAt source ∧
          regime = physicalMemoryLocalRegimeAt source
  localApproximationQualifiedAt := fun equation construction system regime =>
    equation = physicalMemoryLocalEquationAt source ∧
      construction = physicalMemoryConstructionAt source ∧
        system = physicalMemorySystemAt source ∧
          regime = physicalMemoryLocalRegimeAt source ∧
            PhysicalMemoryShortMemoryLicenseAt
              source (physicalMemoryReadoutAt source)

def physicalMoriContext :=
  physicalMemoryContextAt .mori1965ProjectedCollectiveTransport

def physicalZwanzigContext :=
  physicalMemoryContextAt .zwanzig1973NonlinearShiftedHarmonicBath

def physicalMemoryModelAt (source : PhysicalMemorySource) :
    MemoryKernelReductionModel
      PhysicalMemorySystem PhysicalMemoryEnvironment PhysicalMemoryConstruction
        PhysicalMemoryVariables PhysicalMemoryDynamics PhysicalMemoryEquation
          PhysicalMemoryKernel PhysicalMemoryForce PhysicalMemoryRegime :=
  (physicalMemoryContextAt source).modelAt

def physicalMoriModel :=
  physicalMemoryModelAt .mori1965ProjectedCollectiveTransport

def physicalZwanzigModel :=
  physicalMemoryModelAt .zwanzig1973NonlinearShiftedHarmonicBath

def PhysicalSourceMemoryReductionAt
    (source : PhysicalMemorySource)
    (readout : PhysicalMemorySourceReadout)
    (model : MemoryKernelReductionModel
      PhysicalMemorySystem PhysicalMemoryEnvironment PhysicalMemoryConstruction
        PhysicalMemoryVariables PhysicalMemoryDynamics PhysicalMemoryEquation
          PhysicalMemoryKernel PhysicalMemoryForce PhysicalMemoryRegime) : Prop :=
  model.system = physicalMemorySystemAt source ∧
    model.environment = physicalMemoryEnvironmentAt source ∧
      model.construction = physicalMemoryConstructionAt source ∧
        model.selectedVariables = physicalMemoryVariablesAt source ∧
          model.exactEquation = physicalMemoryExactEquationAt source ∧
            model.localEquation = physicalMemoryLocalEquationAt source ∧
              model.memoryKernel = physicalMemoryKernelAt source ∧
                model.residualForce = physicalMemoryForceAt source ∧
                  PhysicalMemorySourceExactConstructionAt source readout ∧
                    PhysicalMemoryShortMemoryLicenseAt source readout ∧
                      model.NonvacuousMemoryKernelReductionAt

def physicalMemorySourceBridges :
    PhysicalMemorySource → List PhysicalMemorySourceBridge
  | .mori1965ProjectedCollectiveTransport =>
      [.moriTemperatureDependentDynamicalScalarProduct,
        .moriProjectionComplementPropagatesRandomForce,
        .moriForceOrthogonalToSelectedVariables,
        .moriDampingUsesInverseVariableCovariance,
        .moriBareForceCorrelationDoesNotResolvePlateau,
        .moriThermalAftereffectDiffersFromMechanicalResponse]
  | .zwanzig1973NonlinearShiftedHarmonicBath =>
      [.zwanzigArbitraryNonlinearSystemForce,
        .zwanzigShiftedQuadraticHarmonicBath,
        .zwanzigConditionalCanonicalInitialBathStatistics,
        .zwanzigDiscreteCosineKernelRetainsFiniteBathRecurrences,
        .zwanzigNoiseCorrelationEqualsBoltzmannTemperatureTimesKernel,
        .zwanzigDebyeContinuumSuppressesLongRecurrences,
        .zwanzigEqualScaledCouplingsProduceSincKernel,
        .zwanzigMarkovLocalizationRequiresSlowSystemMotion]

def physicalMemorySourceBridgeAt
    (source : PhysicalMemorySource)
    (bridge : PhysicalMemorySourceBridge) : Prop :=
  bridge ∈ physicalMemorySourceBridges source

def physicalMemoryInterpretationPossibility :
    PossibilityStatusContext PhysicalMemoryInterpretiveClaim PhysicalMemorySource where
  consideredPossibleAt := fun claim source =>
    (claim = .moriBareMechanicalForceCanReplaceProjectedRandomForce ∧
        source = .mori1965ProjectedCollectiveTransport) ∨
      (claim = .moriThermalAftereffectEqualsMechanicalSusceptibility ∧
          source = .mori1965ProjectedCollectiveTransport) ∨
        (claim = .zwanzigFiniteBathIsAutomaticallyMarkovian ∧
            source = .zwanzig1973NonlinearShiftedHarmonicBath) ∨
          (claim = .zwanzigContinuumAloneLicensesDeltaMemory ∧
              source = .zwanzig1973NonlinearShiftedHarmonicBath) ∨
            (claim = .zwanzigNonlinearConstructionAppliesToArbitraryBathCouplings ∧
                source = .zwanzig1973NonlinearShiftedHarmonicBath)

def physicalMemoryInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalMemoryInterpretiveClaim PhysicalMemorySource where
  establishedAt := fun claim _source =>
    claim = .selectedExactMemoryEquationEstablished ∨
      claim = .qualifiedShortMemoryApproximationEstablished

theorem physical_mori_projected_force_and_memory_reduction_are_nonvacuous :
    PhysicalSourceMemoryReductionAt
      .mori1965ProjectedCollectiveTransport
        physicalMoriReadout physicalMoriModel := by
  norm_num [PhysicalSourceMemoryReductionAt,
    MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousLocalMemoryApproximationAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    MemoryKernelReductionModel.LocalApproximationSetup,
    physicalMoriModel, physicalMemoryModelAt, modelAt,
    physicalMemoryContextAt, physicalMemoryValidity,
    physicalMemoryReadoutAt, physicalMemorySystemAt,
    physicalMemoryEnvironmentAt, physicalMemoryConstructionAt,
    physicalMemoryVariablesAt, physicalMemoryDynamicsAt,
    physicalMemoryExactEquationAt, physicalMemoryLocalEquationAt,
    physicalMemoryKernelAt, physicalMemoryForceAt,
    physicalMemoryExactRegimeAt, physicalMemoryLocalRegimeAt,
    PhysicalMemorySourceExactConstructionAt,
    PhysicalMemoryShortMemoryLicenseAt,
    PhysicalMoriProjectedForceAt, physicalMoriReadout]

theorem physical_zwanzig_shifted_bath_and_memory_reduction_are_nonvacuous :
    PhysicalSourceMemoryReductionAt
      .zwanzig1973NonlinearShiftedHarmonicBath
        physicalZwanzigReadout physicalZwanzigModel := by
  norm_num [PhysicalSourceMemoryReductionAt,
    MemoryKernelReductionModel.NonvacuousMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousExactMemoryKernelReductionAt,
    MemoryKernelReductionModel.NonvacuousLocalMemoryApproximationAt,
    MemoryKernelReductionModel.ExactReductionSetup,
    MemoryKernelReductionModel.LocalApproximationSetup,
    physicalZwanzigModel, physicalMemoryModelAt, modelAt,
    physicalMemoryContextAt, physicalMemoryValidity,
    physicalMemoryReadoutAt, physicalMemorySystemAt,
    physicalMemoryEnvironmentAt, physicalMemoryConstructionAt,
    physicalMemoryVariablesAt, physicalMemoryDynamicsAt,
    physicalMemoryExactEquationAt, physicalMemoryLocalEquationAt,
    physicalMemoryKernelAt, physicalMemoryForceAt,
    physicalMemoryExactRegimeAt, physicalMemoryLocalRegimeAt,
    PhysicalMemorySourceExactConstructionAt,
    PhysicalMemoryShortMemoryLicenseAt,
    PhysicalZwanzigShiftedCanonicalBathAt, physicalZwanzigReadout]

def physicalMoriUnprojectedForceReadout :=
  { physicalMoriReadout with forceVariableCorrelation := 1 }

def physicalMoriBareForceSubstitution :=
  { physicalMoriReadout with
      projectedForceCovariance :=
        physicalMoriReadout.bareMechanicalForceCovariance }

def physicalMoriSingularVariableCovariance :=
  { physicalMoriReadout with selectedVariableCovariance := 0 }

def physicalZwanzigUnshiftedBathReadout :=
  { physicalZwanzigReadout with conditionalBathMeanDisplacement := 1 }

def physicalZwanzigWrongThermalNoiseReadout :=
  { physicalZwanzigReadout with projectedForceCovariance := 1 }

def physicalZwanzigSingleOscillatorReadout :=
  { physicalZwanzigReadout with oscillatorModeCount := 1 }

def physicalZwanzigNoContinuumReadout :=
  { physicalZwanzigReadout with continuumApproximationTaken := false }

def physicalZwanzigNoSlowMotionReadout :=
  { physicalZwanzigReadout with systemMotionTime := 1 }

def physicalZwanzigNoDebyeCutoffReadout :=
  { physicalZwanzigReadout with debyeCutoffFrequency := 0 }

def physicalZwanzigLinearizedSystemReadout :=
  { physicalZwanzigReadout with nonlinearSystemForceAmplitude := 0 }

theorem orthogonal_projection_cannot_be_replaced_by_bare_force_statistics :
    PhysicalMoriProjectedForceAt physicalMoriReadout ∧
      ¬PhysicalMoriProjectedForceAt physicalMoriUnprojectedForceReadout ∧
        ¬PhysicalMoriProjectedForceAt physicalMoriBareForceSubstitution ∧
          ¬PhysicalMoriProjectedForceAt
            physicalMoriSingularVariableCovariance := by
  norm_num [PhysicalMoriProjectedForceAt, physicalMoriReadout,
    physicalMoriUnprojectedForceReadout, physicalMoriBareForceSubstitution,
    physicalMoriSingularVariableCovariance]

theorem shifted_canonical_bath_noise_retains_mean_covariance_spectrum_and_nonlinearity :
    PhysicalZwanzigShiftedCanonicalBathAt physicalZwanzigReadout ∧
      ¬PhysicalZwanzigShiftedCanonicalBathAt
          physicalZwanzigUnshiftedBathReadout ∧
        ¬PhysicalZwanzigShiftedCanonicalBathAt
            physicalZwanzigWrongThermalNoiseReadout ∧
          ¬PhysicalZwanzigShiftedCanonicalBathAt
              physicalZwanzigSingleOscillatorReadout ∧
            ¬PhysicalZwanzigShiftedCanonicalBathAt
                physicalZwanzigLinearizedSystemReadout := by
  norm_num [PhysicalZwanzigShiftedCanonicalBathAt, physicalZwanzigReadout,
    physicalZwanzigUnshiftedBathReadout,
    physicalZwanzigWrongThermalNoiseReadout,
    physicalZwanzigSingleOscillatorReadout,
    physicalZwanzigLinearizedSystemReadout]

theorem finite_bath_continuum_and_slow_motion_are_independent_memory_stages :
    PhysicalZwanzigShiftedCanonicalBathAt physicalZwanzigNoContinuumReadout ∧
      ¬PhysicalMemoryShortMemoryLicenseAt
          .zwanzig1973NonlinearShiftedHarmonicBath
            physicalZwanzigNoContinuumReadout ∧
        PhysicalZwanzigShiftedCanonicalBathAt
            physicalZwanzigNoSlowMotionReadout ∧
          ¬PhysicalMemoryShortMemoryLicenseAt
              .zwanzig1973NonlinearShiftedHarmonicBath
                physicalZwanzigNoSlowMotionReadout ∧
            ¬PhysicalMemoryShortMemoryLicenseAt
                .zwanzig1973NonlinearShiftedHarmonicBath
                  physicalZwanzigNoDebyeCutoffReadout ∧
              PhysicalMemoryShortMemoryLicenseAt
                  .zwanzig1973NonlinearShiftedHarmonicBath
                    physicalZwanzigReadout := by
  norm_num [PhysicalZwanzigShiftedCanonicalBathAt,
    PhysicalMemoryShortMemoryLicenseAt,
    PhysicalMoriProjectedForceAt,
    physicalZwanzigReadout, physicalZwanzigNoContinuumReadout,
    physicalZwanzigNoSlowMotionReadout,
    physicalZwanzigNoDebyeCutoffReadout]
  decide

theorem memory_source_overclaims_remain_epistemically_open :
    physicalMemoryInterpretationPossibility.TentativeAt
          physicalMemoryInterpretationEstablishment
            .moriBareMechanicalForceCanReplaceProjectedRandomForce
              .mori1965ProjectedCollectiveTransport ∧
      physicalMemoryInterpretationPossibility.TentativeAt
          physicalMemoryInterpretationEstablishment
            .moriThermalAftereffectEqualsMechanicalSusceptibility
              .mori1965ProjectedCollectiveTransport ∧
        physicalMemoryInterpretationPossibility.TentativeAt
            physicalMemoryInterpretationEstablishment
              .zwanzigFiniteBathIsAutomaticallyMarkovian
                .zwanzig1973NonlinearShiftedHarmonicBath ∧
          physicalMemoryInterpretationPossibility.TentativeAt
              physicalMemoryInterpretationEstablishment
                .zwanzigContinuumAloneLicensesDeltaMemory
                  .zwanzig1973NonlinearShiftedHarmonicBath ∧
            physicalMemoryInterpretationPossibility.TentativeAt
                physicalMemoryInterpretationEstablishment
                  .zwanzigNonlinearConstructionAppliesToArbitraryBathCouplings
                    .zwanzig1973NonlinearShiftedHarmonicBath := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalMemoryInterpretationPossibility,
    physicalMemoryInterpretationEstablishment]

theorem memory_kernel_reduction_distinguishes_projected_forces_shifted_baths_thermal_noise_and_markov_scope :
    PhysicalSourceMemoryReductionAt
        .mori1965ProjectedCollectiveTransport
          physicalMoriReadout physicalMoriModel ∧
      PhysicalSourceMemoryReductionAt
          .zwanzig1973NonlinearShiftedHarmonicBath
            physicalZwanzigReadout physicalZwanzigModel ∧
        physicalMoriModel.construction ≠ physicalZwanzigModel.construction ∧
          physicalMoriModel.exactEquation ≠ physicalMoriModel.localEquation ∧
            physicalZwanzigModel.exactEquation ≠
                physicalZwanzigModel.localEquation ∧
              physicalMoriReadout.projectedForceCovariance =
                  physicalMoriReadout.memoryKernelAmplitude *
                    physicalMoriReadout.selectedVariableCovariance ∧
                physicalZwanzigReadout.projectedForceCovariance =
                    physicalZwanzigReadout.boltzmannConstant *
                      physicalZwanzigReadout.temperature *
                        physicalZwanzigReadout.memoryKernelAmplitude ∧
                  physicalMemorySourceBridgeAt
                      .mori1965ProjectedCollectiveTransport
                        .moriProjectionComplementPropagatesRandomForce ∧
                    ¬physicalMemorySourceBridgeAt
                        .mori1965ProjectedCollectiveTransport
                          .zwanzigShiftedQuadraticHarmonicBath ∧
                      physicalMemorySourceBridgeAt
                          .zwanzig1973NonlinearShiftedHarmonicBath
                            .zwanzigConditionalCanonicalInitialBathStatistics ∧
                        ¬PhysicalMoriProjectedForceAt
                            physicalMoriBareForceSubstitution ∧
                          ¬PhysicalZwanzigShiftedCanonicalBathAt
                              physicalZwanzigUnshiftedBathReadout ∧
                            ¬PhysicalMemoryShortMemoryLicenseAt
                                .zwanzig1973NonlinearShiftedHarmonicBath
                                  physicalZwanzigNoContinuumReadout ∧
                              ¬PhysicalMemoryShortMemoryLicenseAt
                                  .zwanzig1973NonlinearShiftedHarmonicBath
                                    physicalZwanzigNoSlowMotionReadout ∧
                                PhysicalMemoryShortMemoryLicenseAt
                                    .zwanzig1973NonlinearShiftedHarmonicBath
                                      physicalZwanzigReadout := by
  refine ⟨physical_mori_projected_force_and_memory_reduction_are_nonvacuous,
    physical_zwanzig_shifted_bath_and_memory_reduction_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · norm_num [physicalMoriReadout]
  · norm_num [physicalZwanzigReadout]
  · simp [physicalMemorySourceBridgeAt, physicalMemorySourceBridges]
  · simp [physicalMemorySourceBridgeAt, physicalMemorySourceBridges]
  · simp [physicalMemorySourceBridgeAt, physicalMemorySourceBridges]
  · exact orthogonal_projection_cannot_be_replaced_by_bare_force_statistics.2.2.1
  · exact shifted_canonical_bath_noise_retains_mean_covariance_spectrum_and_nonlinearity.2.1
  · exact finite_bath_continuum_and_slow_motion_are_independent_memory_stages.2.1
  · exact finite_bath_continuum_and_slow_motion_are_independent_memory_stages.2.2.2.1
  · exact finite_bath_continuum_and_slow_motion_are_independent_memory_stages.2.2.2.2.2

end Countermodels

end MemoryKernelReductionContext

/-!
Mori's orthogonally propagated force and Zwanzig's initial-bath force share
one concrete operation: linear propagation of initial covariance. This finite
real-sector implementation does not identify their generators or supply an
exact reduced equation, canonical ensemble, or short-memory approximation.
-/
namespace FiniteResidualCovariance

structure LinearResidualModel (dimension outputs : Nat) where
  initialCovariance : RealMatrix dimension dimension
  forceReadout : RealMatrix outputs dimension
  propagator : Real → RealMatrix dimension dimension

namespace LinearResidualModel

variable {dimension outputs : Nat}

def forceMap (model : LinearResidualModel dimension outputs) (time : Real) :
    RealMatrix outputs dimension :=
  model.forceReadout * model.propagator time

def force (model : LinearResidualModel dimension outputs)
    (initial : Fin dimension → Real) (time : Real) : Fin outputs → Real :=
  (model.forceMap time).mulVec initial

def twoTimeCovariance (model : LinearResidualModel dimension outputs)
    (firstTime secondTime : Real) : RealMatrix outputs outputs :=
  model.forceMap firstTime * model.initialCovariance *
    (model.forceMap secondTime).transpose

def lagCovariance (model : LinearResidualModel dimension outputs)
    (lag : Real) : RealMatrix outputs outputs :=
  model.forceReadout * (model.propagator lag * model.initialCovariance) *
    model.forceReadout.transpose

def StationaryPropagation (model : LinearResidualModel dimension outputs) : Prop :=
  ∀ firstTime secondTime,
    model.propagator firstTime * model.initialCovariance *
        (model.propagator secondTime).transpose =
      model.propagator (firstTime - secondTime) * model.initialCovariance

def NonvacuousStationaryResidualCovariance
    (model : LinearResidualModel dimension outputs) : Prop :=
  0 < dimension ∧ 0 < outputs ∧ model.initialCovariance.PosSemidef ∧
    model.StationaryPropagation ∧
      ∃ row, 0 < model.twoTimeCovariance 0 0 row row

theorem equal_time_covariance_is_positive_semidefinite
    (model : LinearResidualModel dimension outputs)
    (physical : model.initialCovariance.PosSemidef) (time : Real) :
    (model.twoTimeCovariance time time).PosSemidef := by
  simpa only [twoTimeCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
    physical.mul_mul_conjTranspose_same (model.forceMap time)

theorem stationary_propagation_gives_force_memory_covariance
    (model : LinearResidualModel dimension outputs)
    (stationary : model.StationaryPropagation) (firstTime secondTime : Real) :
    model.twoTimeCovariance firstTime secondTime =
      model.lagCovariance (firstTime - secondTime) := by
  unfold twoTimeCovariance forceMap lagCovariance
  rw [Matrix.transpose_mul]
  calc
    _ = model.forceReadout *
        (model.propagator firstTime * model.initialCovariance *
          (model.propagator secondTime).transpose) * model.forceReadout.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [stationary firstTime secondTime]

theorem physical_covariance_has_nonnegative_force_variance
    (model : LinearResidualModel dimension outputs)
    (physical : model.initialCovariance.PosSemidef) (time : Real) (row : Fin outputs) :
    0 ≤ model.twoTimeCovariance time time row row :=
  (model.equal_time_covariance_is_positive_semidefinite physical time).diag_nonneg

theorem same_initial_data_fix_the_residual_force
    (model : LinearResidualModel dimension outputs)
    (first second : Fin dimension → Real) (same : first = second) (time : Real) :
    model.force first time = model.force second time := by
  rw [same]

end LinearResidualModel

noncomputable def rotation (time : Real) : RealMatrix 2 2 :=
  !![Real.cos time, Real.sin time; -Real.sin time, Real.cos time]

theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]

theorem rotation_transpose (time : Real) :
    (rotation time).transpose = rotation (-time) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

theorem rotation_add (first second : Real) :
    rotation first * rotation second = rotation (first + second) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

noncomputable def oscillatingResidual : LinearResidualModel 2 1 where
  initialCovariance := 1
  forceReadout := !![1, 0]
  propagator := rotation

theorem oscillating_residual_is_stationary : oscillatingResidual.StationaryPropagation := by
  intro first second
  change rotation first * 1 * (rotation second).transpose = rotation (first - second) * 1
  rw [Matrix.mul_one, Matrix.mul_one, rotation_transpose, rotation_add, sub_eq_add_neg]

theorem oscillating_residual_covariance (first second : Real) :
    oscillatingResidual.twoTimeCovariance first second 0 0 = Real.cos (first - second) := by
  rw [oscillatingResidual.stationary_propagation_gives_force_memory_covariance
    oscillating_residual_is_stationary]
  simp [LinearResidualModel.lagCovariance, oscillatingResidual, rotation,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillating_residual_has_physical_nonzero_covariance :
    oscillatingResidual.NonvacuousStationaryResidualCovariance := by
  refine ⟨by decide, by decide, Matrix.PosSemidef.one,
    oscillating_residual_is_stationary, 0, ?_⟩
  rw [oscillating_residual_covariance]
  simp

theorem oscillating_covariance_is_not_white_noise :
    oscillatingResidual.NonvacuousStationaryResidualCovariance ∧
      oscillatingResidual.twoTimeCovariance (2 * Real.pi) 0 0 0 = 1 ∧
        (2 * Real.pi : Real) ≠ 0 := by
  refine ⟨oscillating_residual_has_physical_nonzero_covariance, ?_, ?_⟩
  · rw [oscillating_residual_covariance]
    simp
  · exact ne_of_gt (mul_pos (by norm_num) Real.pi_pos)

def constantResidual : LinearResidualModel 1 1 where
  initialCovariance := 1
  forceReadout := 1
  propagator := fun _ => 1

theorem constant_residual_covariance (first second : Real) :
    constantResidual.twoTimeCovariance first second = 1 := by
  simp [LinearResidualModel.twoTimeCovariance, LinearResidualModel.forceMap,
    constantResidual]

theorem constant_residual_has_physical_nonzero_covariance :
    constantResidual.NonvacuousStationaryResidualCovariance := by
  refine ⟨by decide, by decide, Matrix.PosSemidef.one, ?_, 0, ?_⟩
  · intro first second
    simp [constantResidual]
  · rw [constant_residual_covariance]
    norm_num

end FiniteResidualCovariance

end PhysicsLogic.Framework

/-!
Finite-history localization retains the source order of kernel and carrier.
Mori's rotating-frame comparison (pp. 431-433) and Zwanzig's coupled history
(pp. 217-220) separately supply the carrier, history, and coefficient estimate.
The resulting bounds concern an equation residual along the supplied history;
no global trajectory approximation or canonical ensemble is inferred.
-/
namespace PhysicsLogic.Framework.CausalMemoryLocalization

open Filter MeasureTheory Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]

def historyIntegrand (kernel : Real → E →L[Real] F) (history : Real → E)
    (time lag : Real) : F := kernel lag (history (time - lag))

def memory (kernel : Real → E →L[Real] F) (history : Real → E) (time : Real) : F :=
  ∫ lag in 0..time, historyIntegrand kernel history time lag

/-- The operator order is kernel followed on the right by the carrier. -/
def finiteCoefficient (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (time : Real) : E →L[Real] F :=
  ∫ lag in 0..time, (kernel lag).comp (carrier lag)

def variationIntegrand (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (history : Real → E) (time lag : Real) : F :=
  kernel lag (history (time - lag) - carrier lag (history time))

def weightedVariation (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (history : Real → E) (time lag : Real) : Real :=
  ‖kernel lag‖ * ‖history (time - lag) - carrier lag (history time)‖

def HistoryRegularityAt (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (history : Real → E) (time : Real) : Prop :=
  IntervalIntegrable (historyIntegrand kernel history time) volume 0 time ∧
    IntervalIntegrable (fun lag => (kernel lag).comp (carrier lag)) volume 0 time ∧
      IntervalIntegrable (weightedVariation kernel carrier history time) volume 0 time

def CoefficientErrorAt (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (localCoefficient : E →L[Real] F) (time error : Real) : Prop :=
  ‖finiteCoefficient kernel carrier time - localCoefficient‖ ≤ error

/-- A finite-time residual bound, not a statement that nearby trajectories exist. -/
def NonvacuousLocalizationAt (kernel : Real → E →L[Real] F)
    (history : Real → E) (localCoefficient : E →L[Real] F)
    (time error : Real) : Prop :=
  0 < time ∧ memory kernel history time ≠ 0 ∧
    localCoefficient (history time) ≠ 0 ∧
      ‖memory kernel history time - localCoefficient (history time)‖ ≤ error

/-- Ordinary finite-cutoff convergence is separate from Abel regularization. -/
def ImproperCoefficientLimit (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (localCoefficient : E →L[Real] F) : Prop :=
  (∀ time, 0 ≤ time →
    IntervalIntegrable (fun lag => (kernel lag).comp (carrier lag)) volume 0 time) ∧
  Tendsto (finiteCoefficient kernel carrier) atTop (nhds localCoefficient)

def abelCoefficient (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (regulator : Real) : E →L[Real] F :=
  ∫ lag in Ioi 0, Real.exp (-regulator * lag) • (kernel lag).comp (carrier lag)

def AbelCoefficientLimit (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E)
    (localCoefficient : E →L[Real] F) : Prop :=
  (∀ regulator, 0 < regulator → IntegrableOn
    (fun lag => Real.exp (-regulator * lag) • (kernel lag).comp (carrier lag)) (Ioi 0)) ∧
  Tendsto (abelCoefficient kernel carrier) (nhdsWithin 0 (Ioi 0)) (nhds localCoefficient)

theorem the_finite_coefficient_acts_on_the_actual_current_value
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (value : E) (time : Real)
    (regular : IntervalIntegrable
      (fun lag => (kernel lag).comp (carrier lag)) volume 0 time) :
    finiteCoefficient kernel carrier time value =
      ∫ lag in 0..time, kernel lag (carrier lag value) := by
  exact ContinuousLinearMap.intervalIntegral_apply regular value

theorem the_memory_defect_retains_history_and_coefficient_errors
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (history : Real → E)
    (localCoefficient : E →L[Real] F) (time : Real)
    (regular : HistoryRegularityAt kernel carrier history time) :
    memory kernel history time - localCoefficient (history time) =
      (∫ lag in 0..time, variationIntegrand kernel carrier history time lag) +
        (finiteCoefficient kernel carrier time - localCoefficient) (history time) := by
  have applied : IntervalIntegrable
      (fun lag => kernel lag (carrier lag (history time))) volume 0 time :=
    ⟨(ContinuousLinearMap.apply Real F (history time)).integrable_comp regular.2.1.1,
      (ContinuousLinearMap.apply Real F (history time)).integrable_comp regular.2.1.2⟩
  have variation : (∫ lag in 0..time, variationIntegrand kernel carrier history time lag) =
      memory kernel history time - finiteCoefficient kernel carrier time (history time) := by
    simp only [variationIntegrand, map_sub]
    change (∫ lag in 0..time, historyIntegrand kernel history time lag -
      kernel lag (carrier lag (history time))) = _
    rw [intervalIntegral.integral_sub regular.1 applied,
      ← the_finite_coefficient_acts_on_the_actual_current_value
        kernel carrier (history time) time regular.2.1]
    rfl
  rw [variation, ContinuousLinearMap.sub_apply]
  abel

theorem the_carrier_adjusted_history_budget_bounds_the_memory_variation
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (history : Real → E) (time : Real)
    (timeNonnegative : 0 ≤ time)
    (regular : IntervalIntegrable
      (weightedVariation kernel carrier history time) volume 0 time) :
    ‖∫ lag in 0..time, variationIntegrand kernel carrier history time lag‖ ≤
      ∫ lag in 0..time, weightedVariation kernel carrier history time lag := by
  apply intervalIntegral.norm_integral_le_of_norm_le timeNonnegative _ regular
  exact Filter.Eventually.of_forall fun lag _ =>
    (kernel lag).le_opNorm (history (time - lag) - carrier lag (history time))

theorem a_slow_carrier_adjusted_history_is_controlled_by_the_first_kernel_moment
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (history : Real → E) (time rate : Real)
    (timeNonnegative : 0 ≤ time)
    (variationRegular : IntervalIntegrable
      (weightedVariation kernel carrier history time) volume 0 time)
    (momentRegular : IntervalIntegrable (fun lag => ‖kernel lag‖ * lag) volume 0 time)
    (slowHistory : ∀ lag ∈ Icc 0 time,
      ‖history (time - lag) - carrier lag (history time)‖ ≤ rate * lag) :
    (∫ lag in 0..time, weightedVariation kernel carrier history time lag) ≤
      rate * ∫ lag in 0..time, ‖kernel lag‖ * lag := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on timeNonnegative variationRegular
    (momentRegular.const_mul rate)
  intro lag inside
  exact (mul_le_mul_of_nonneg_left (slowHistory lag inside) (norm_nonneg _)).trans_eq
    (by ring)

theorem separate_history_and_coefficient_budgets_control_localization
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (history : Real → E)
    (localCoefficient : E →L[Real] F) (time coefficientError : Real)
    (timeNonnegative : 0 ≤ time)
    (regular : HistoryRegularityAt kernel carrier history time)
    (coefficientBound : CoefficientErrorAt kernel carrier localCoefficient time coefficientError) :
    ‖memory kernel history time - localCoefficient (history time)‖ ≤
      (∫ lag in 0..time, weightedVariation kernel carrier history time lag) +
        coefficientError * ‖history time‖ := by
  rw [the_memory_defect_retains_history_and_coefficient_errors
    kernel carrier history localCoefficient time regular]
  exact (norm_add_le _ _).trans (add_le_add
    (the_carrier_adjusted_history_budget_bounds_the_memory_variation
      kernel carrier history time timeNonnegative regular.2.2)
    ((finiteCoefficient kernel carrier time - localCoefficient).le_of_opNorm_le
      coefficientBound (history time)))

theorem a_local_signal_above_the_error_resolves_actual_memory
    (kernel : Real → E →L[Real] F) (history : Real → E)
    (localCoefficient : E →L[Real] F) (time error : Real)
    (timePositive : 0 < time)
    (bound : ‖memory kernel history time - localCoefficient (history time)‖ ≤ error)
    (resolved : error < ‖localCoefficient (history time)‖) :
    NonvacuousLocalizationAt kernel history localCoefficient time error := by
  refine ⟨timePositive, ?_, ?_, bound⟩
  · intro zero
    simp only [zero, zero_sub, norm_neg] at bound
    exact (not_lt_of_ge bound) resolved
  · intro zero
    rw [zero, norm_zero] at resolved
    exact (not_lt_of_ge ((norm_nonneg _).trans bound)) resolved

theorem a_resolved_signal_gives_nonvacuous_localization
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (history : Real → E)
    (localCoefficient : E →L[Real] F) (time variationError coefficientError : Real)
    (timePositive : 0 < time)
    (regular : HistoryRegularityAt kernel carrier history time)
    (variationBound : (∫ lag in 0..time, weightedVariation kernel carrier history time lag) ≤
      variationError)
    (coefficientBound : CoefficientErrorAt kernel carrier localCoefficient time coefficientError)
    (resolved : variationError + coefficientError * ‖history time‖ <
      ‖localCoefficient (history time)‖) :
    NonvacuousLocalizationAt kernel history localCoefficient time
      (variationError + coefficientError * ‖history time‖) := by
  have bound := (separate_history_and_coefficient_budgets_control_localization
    kernel carrier history localCoefficient time coefficientError timePositive.le
    regular coefficientBound).trans (add_le_add variationBound le_rfl)
  exact a_local_signal_above_the_error_resolves_actual_memory kernel history localCoefficient
    time (variationError + coefficientError * ‖history time‖) timePositive bound resolved

theorem identical_past_histories_have_identical_memory
    (kernel : Real → E →L[Real] F) (first second : Real → E) (time : Real)
    (timeNonnegative : 0 ≤ time)
    (samePast : ∀ sourceTime ∈ Icc 0 time, first sourceTime = second sourceTime) :
    memory kernel first time = memory kernel second time := by
  apply intervalIntegral.integral_congr
  intro lag inside
  rw [uIcc_of_le timeNonnegative] at inside
  unfold historyIntegrand
  rw [samePast (time - lag) ⟨sub_nonneg.mpr inside.2, sub_le_self _ inside.1⟩]

theorem finite_history_memory_vanishes_at_the_initial_time
    (kernel : Real → E →L[Real] F) (history : Real → E) :
    memory kernel history 0 = 0 := by
  simp [memory]

theorem nonzero_local_drag_cannot_be_exact_at_the_initial_time
    (kernel : Real → E →L[Real] F) (history : Real → E)
    (localCoefficient : E →L[Real] F)
    (active : localCoefficient (history 0) ≠ 0) :
    memory kernel history 0 ≠ localCoefficient (history 0) := by
  rw [finite_history_memory_vanishes_at_the_initial_time]
  exact Ne.symm active

theorem an_improper_coefficient_limit_eventually_supplies_any_positive_error
    (kernel : Real → E →L[Real] F) (carrier : Real → E →L[Real] E) (localCoefficient : E →L[Real] F)
    (limit : ImproperCoefficientLimit kernel carrier localCoefficient)
    (error : Real) (positive : 0 < error) :
    ∀ᶠ time in atTop, CoefficientErrorAt kernel carrier localCoefficient time error := by
  have near := (Metric.tendsto_nhds.mp limit.2) error positive
  filter_upwards [near] with time close
  exact (by simpa only [dist_eq_norm] using close.le)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace Real G]

theorem the_present_coupling_map_acts_after_the_past_memory_integral
    [CompleteSpace F] [CompleteSpace G]
    (observed : F →L[Real] G) (kernel : Real → E →L[Real] F)
    (history : Real → E) (time : Real)
    (regular : IntervalIntegrable (historyIntegrand kernel history time) volume 0 time) :
    (∫ lag in 0..time, observed (kernel lag (history (time - lag)))) =
      observed (memory kernel history time) :=
  observed.intervalIntegral_comp_comm regular

theorem the_present_coupling_map_amplifies_the_localization_error
    (observed : F →L[Real] G) (kernel : Real → E →L[Real] F)
    (history : Real → E) (localCoefficient : E →L[Real] F) (time error : Real)
    (bound : ‖memory kernel history time - localCoefficient (history time)‖ ≤ error) :
    ‖observed (memory kernel history time) - observed (localCoefficient (history time))‖ ≤
      ‖observed‖ * error := by
  rw [← observed.map_sub]
  exact observed.le_opNorm_of_le bound

theorem an_exact_memory_equation_controls_the_local_equation_residual
    (observed : F →L[Real] G) (kernel : Real → E →L[Real] F)
    (drive : Real → E) (systemHistory : Real → G)
    (localCoefficient : E →L[Real] F) (drift force : G) (time error : Real)
    (equation : HasDerivAt systemHistory
      (drift + force + observed (memory kernel drive time)) time)
    (bound : ‖memory kernel drive time - localCoefficient (drive time)‖ ≤ error) :
    ‖deriv systemHistory time -
      (drift + force + observed (localCoefficient (drive time)))‖ ≤ ‖observed‖ * error := by
  rw [equation.deriv]
  have same : drift + force + observed (memory kernel drive time) -
      (drift + force + observed (localCoefficient (drive time))) =
      observed (memory kernel drive time) - observed (localCoefficient (drive time)) := by abel
  rw [same]
  exact the_present_coupling_map_amplifies_the_localization_error
    observed kernel drive localCoefficient time error bound

section ScalarChannels

variable {𝕜 : Type*} [RCLike 𝕜]

def scalarOperator (coefficient : 𝕜) : 𝕜 →L[Real] 𝕜 :=
  coefficient • ContinuousLinearMap.id Real 𝕜

theorem scalar_operator_acts_by_actual_multiplication (coefficient value : 𝕜) :
    scalarOperator coefficient value = coefficient * value := rfl

theorem scalar_operator_preserves_the_coefficient_norm (coefficient : 𝕜) :
    ‖scalarOperator coefficient‖ = ‖coefficient‖ := by
  simp [scalarOperator, norm_smul, ContinuousLinearMap.norm_id]

theorem scalar_operator_composition_keeps_the_coefficient_product (first second : 𝕜) :
    (scalarOperator first).comp (scalarOperator second) = scalarOperator (first * second) := by
  ext value
  simp only [ContinuousLinearMap.comp_apply, scalar_operator_acts_by_actual_multiplication,
    mul_assoc]

theorem the_scalar_finite_coefficient_is_the_actual_carrier_weighted_integral
    (kernel carrier : Real → 𝕜) (time : Real) :
    finiteCoefficient (fun lag => scalarOperator (kernel lag))
      (fun lag => scalarOperator (carrier lag)) time =
        scalarOperator (∫ lag in 0..time, kernel lag * carrier lag) := by
  unfold finiteCoefficient
  simp_rw [scalar_operator_composition_keeps_the_coefficient_product]
  simp only [scalarOperator, intervalIntegral.integral_smul_const]

theorem continuous_scalar_channels_have_integrable_finite_history
    (kernel carrier history : Real → 𝕜) (time : Real)
    (kernelContinuous : Continuous kernel) (carrierContinuous : Continuous carrier)
    (historyContinuous : Continuous history) :
    HistoryRegularityAt (fun lag => scalarOperator (kernel lag))
      (fun lag => scalarOperator (carrier lag)) history time := by
  have kernels : Continuous (fun lag => scalarOperator (kernel lag)) :=
    kernelContinuous.smul continuous_const
  have carriers : Continuous (fun lag => scalarOperator (carrier lag)) :=
    carrierContinuous.smul continuous_const
  have past : Continuous (fun lag => history (time - lag)) :=
    historyContinuous.comp (continuous_const.sub continuous_id)
  refine ⟨?_, ?_, ?_⟩
  · exact (kernels.clm_apply past).intervalIntegrable 0 time
  · exact (kernels.clm_comp carriers).intervalIntegrable 0 time
  · exact (kernels.norm.mul
      (past.sub (carriers.clm_apply continuous_const)).norm).intervalIntegrable 0 time

end ScalarChannels

end

end PhysicsLogic.Framework.CausalMemoryLocalization

/-!
Oscillatory kernels need not be absolutely integrable on the half-line.
The primitive route controls the finite-history error before taking norms,
preserving cancellation and the initial-time boundary term.
-/
namespace PhysicsLogic.Framework.CausalMemoryLocalization

open MeasureTheory Set

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

def KernelPrimitiveOn (kernel primitive : Real → E →L[Real] F) (time : Real) : Prop :=
  primitive 0 = 0 ∧ ∀ lag ∈ uIcc 0 time, HasDerivAt primitive (kernel lag) lag

theorem a_kernel_primitive_is_the_actual_finite_coefficient
    (kernel primitive : Real → E →L[Real] F) (time : Real)
    (primitiveDynamics : KernelPrimitiveOn kernel primitive time)
    (regular : IntervalIntegrable kernel volume 0 time) :
    primitive time = finiteCoefficient kernel (fun _ => ContinuousLinearMap.id Real E) time := by
  have computed := intervalIntegral.integral_eq_sub_of_hasDerivAt primitiveDynamics.2 regular
  rw [primitiveDynamics.1, sub_zero] at computed
  simpa only [finiteCoefficient, ContinuousLinearMap.comp_id] using computed.symm

theorem a_continuous_kernel_has_its_actual_finite_coefficient_as_primitive
    (kernel : Real → E →L[Real] F) (time : Real) (continuous : Continuous kernel) :
    KernelPrimitiveOn kernel
      (finiteCoefficient kernel (fun _ => ContinuousLinearMap.id Real E)) time := by
  refine ⟨?_, ?_⟩
  · simp [finiteCoefficient]
  · intro lag _inside
    simpa only [finiteCoefficient, ContinuousLinearMap.comp_id] using
      intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 lag)
        continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

/-- Cancellation remains inside the primitive; no half-line L1 assumption on K occurs. -/
theorem the_primitive_retains_the_boundary_and_history_derivative_errors
    (kernel primitive : Real → E →L[Real] F) (profile velocity : Real → E)
    (localCoefficient : E →L[Real] F) (time : Real)
    (primitiveDynamics : KernelPrimitiveOn kernel primitive time)
    (profileDynamics : ∀ lag ∈ uIcc 0 time, HasDerivAt profile (velocity lag) lag)
    (memoryRegular : IntervalIntegrable (fun lag => kernel lag (profile lag)) volume 0 time)
    (errorRegular : IntervalIntegrable
      (fun lag => (primitive lag - localCoefficient) (velocity lag)) volume 0 time) :
    (∫ lag in 0..time, kernel lag (profile lag)) - localCoefficient (profile 0) =
      (primitive time - localCoefficient) (profile time) -
        ∫ lag in 0..time, (primitive lag - localCoefficient) (velocity lag) := by
  have productDerivative : ∀ lag ∈ uIcc 0 time,
      HasDerivAt (fun s => (primitive s - localCoefficient) (profile s))
        (kernel lag (profile lag) + (primitive lag - localCoefficient) (velocity lag)) lag := by
    intro lag inside
    exact ((primitiveDynamics.2 lag inside).sub_const localCoefficient).clm_apply
      (profileDynamics lag inside)
  have integrated := intervalIntegral.integral_eq_sub_of_hasDerivAt productDerivative
    (memoryRegular.add errorRegular)
  rw [intervalIntegral.integral_add memoryRegular errorRegular, primitiveDynamics.1] at integrated
  simp only [zero_sub, ContinuousLinearMap.neg_apply, sub_neg_eq_add] at integrated
  calc
    _ = ((∫ lag in 0..time, kernel lag (profile lag)) +
        (∫ lag in 0..time, (primitive lag - localCoefficient) (velocity lag))) -
        (localCoefficient (profile 0) +
          ∫ lag in 0..time, (primitive lag - localCoefficient) (velocity lag)) := by abel
    _ = ((primitive time - localCoefficient) (profile time) + localCoefficient (profile 0)) -
        (localCoefficient (profile 0) +
          ∫ lag in 0..time, (primitive lag - localCoefficient) (velocity lag)) := by rw [integrated]
    _ = _ := by abel

theorem primitive_coefficient_control_bounds_an_oscillatory_memory
    (kernel primitive : Real → E →L[Real] F) (profile velocity : Real → E)
    (localCoefficient : E →L[Real] F) (time : Real) (timeNonnegative : 0 ≤ time)
    (primitiveDynamics : KernelPrimitiveOn kernel primitive time)
    (profileDynamics : ∀ lag ∈ uIcc 0 time, HasDerivAt profile (velocity lag) lag)
    (memoryRegular : IntervalIntegrable (fun lag => kernel lag (profile lag)) volume 0 time)
    (errorRegular : IntervalIntegrable
      (fun lag => (primitive lag - localCoefficient) (velocity lag)) volume 0 time)
    (weightedRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - localCoefficient‖ * ‖velocity lag‖) volume 0 time) :
    ‖(∫ lag in 0..time, kernel lag (profile lag)) - localCoefficient (profile 0)‖ ≤
      ‖primitive time - localCoefficient‖ * ‖profile time‖ +
        ∫ lag in 0..time, ‖primitive lag - localCoefficient‖ * ‖velocity lag‖ := by
  rw [the_primitive_retains_the_boundary_and_history_derivative_errors
    kernel primitive profile velocity localCoefficient time primitiveDynamics profileDynamics
      memoryRegular errorRegular]
  apply (norm_sub_le _ _).trans
  apply add_le_add ((primitive time - localCoefficient).le_opNorm (profile time))
  apply intervalIntegral.norm_integral_le_of_norm_le timeNonnegative _ weightedRegular
  exact Filter.Eventually.of_forall fun lag _ =>
    (primitive lag - localCoefficient).le_opNorm (velocity lag)

theorem a_slow_profile_and_primitive_budget_control_the_local_readout
    (kernel primitive : Real → E →L[Real] F) (profile velocity : Real → E)
    (localCoefficient : E →L[Real] F) (time rate endpointError integratedError : Real)
    (timeNonnegative : 0 ≤ time) (rateNonnegative : 0 ≤ rate)
    (primitiveDynamics : KernelPrimitiveOn kernel primitive time)
    (profileDynamics : ∀ lag ∈ uIcc 0 time, HasDerivAt profile (velocity lag) lag)
    (memoryRegular : IntervalIntegrable (fun lag => kernel lag (profile lag)) volume 0 time)
    (errorRegular : IntervalIntegrable
      (fun lag => (primitive lag - localCoefficient) (velocity lag)) volume 0 time)
    (weightedRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - localCoefficient‖ * ‖velocity lag‖) volume 0 time)
    (coefficientRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - localCoefficient‖) volume 0 time)
    (slowProfile : ∀ lag ∈ Icc 0 time, ‖velocity lag‖ ≤ rate)
    (endpointBound : ‖primitive time - localCoefficient‖ ≤ endpointError)
    (integratedBound : (∫ lag in 0..time, ‖primitive lag - localCoefficient‖) ≤ integratedError) :
    ‖(∫ lag in 0..time, kernel lag (profile lag)) - localCoefficient (profile 0)‖ ≤
      endpointError * ‖profile time‖ + rate * integratedError := by
  have variation : (∫ lag in 0..time, ‖primitive lag - localCoefficient‖ * ‖velocity lag‖) ≤
      rate * ∫ lag in 0..time, ‖primitive lag - localCoefficient‖ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on timeNonnegative weightedRegular
      (coefficientRegular.const_mul rate)
    intro lag inside
    exact (mul_le_mul_of_nonneg_left (slowProfile lag inside) (norm_nonneg _)).trans_eq
      (mul_comm _ _)
  exact (primitive_coefficient_control_bounds_an_oscillatory_memory
    kernel primitive profile velocity localCoefficient time timeNonnegative primitiveDynamics
    profileDynamics memoryRegular errorRegular weightedRegular).trans
      (add_le_add (mul_le_mul_of_nonneg_right endpointBound (norm_nonneg _))
        (variation.trans (mul_le_mul_of_nonneg_left integratedBound rateNonnegative)))

def matrixOperator {rows columns : Nat}
    (matrix : Matrix (Fin rows) (Fin columns) Real) :
    (Fin columns → Real) →L[Real] (Fin rows → Real) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' matrix)

theorem matrix_operator_applies_the_actual_coordinate_matrix {rows columns : Nat}
    (matrix : Matrix (Fin rows) (Fin columns) Real) (value : Fin columns → Real) :
    matrixOperator matrix value = matrix.mulVec value := rfl

theorem matrix_operator_composition_preserves_the_order {rows middle columns : Nat}
    (first : Matrix (Fin rows) (Fin middle) Real)
    (second : Matrix (Fin middle) (Fin columns) Real) :
    (matrixOperator first).comp (matrixOperator second) = matrixOperator (first * second) := by
  ext value
  simp only [ContinuousLinearMap.comp_apply, matrix_operator_applies_the_actual_coordinate_matrix,
    Matrix.mulVec_mulVec]

end

end PhysicsLogic.Framework.CausalMemoryLocalization

/-!
Actual initial-ensemble laws for the shared finite real-sector operation.
Mori's classical scalar product (4.1a) and Zwanzig's conditional bath
preparation (15)-(18) both require moments of the same initial sample, not
fresh independent samples at every time. Gaussianity is an additional
hypothesis; the quantum scalar product (4.1b) is not identified with this
classical probability interface.
-/


namespace PhysicsLogic.Framework.FiniteResidualCovariance

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {dimension outputs : Nat}

theorem a_linear_readout_of_centered_initial_data_has_zero_mean
    (law : Measure (Fin dimension -> Real))
    (covariance : RealMatrix dimension dimension) (moments : InitialMoments law covariance)
    (readout : RealMatrix outputs dimension) (row : Fin outputs) :
    (∫ initial, readout.mulVec initial row ∂law) = 0 := by
  letI := moments.1
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finset_sum _ (fun i _ =>
    ((moments.2.1 i).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul, moments.2.2.1, mul_zero, Finset.sum_const_zero]

theorem actual_initial_moments_give_the_matrix_cross_covariance
    {otherOutputs : Nat} (law : Measure (Fin dimension -> Real))
    (covariance : RealMatrix dimension dimension) (moments : InitialMoments law covariance)
    (first : RealMatrix outputs dimension) (second : RealMatrix otherOutputs dimension)
    (row : Fin outputs) (column : Fin otherOutputs) :
    cov[fun initial => first.mulVec initial row,
      fun initial => second.mulVec initial column; law] =
      (first * covariance * second.transpose) row column := by
  letI := moments.1
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum
    (fun i => (moments.2.1 i).const_mul _) (fun i => (moments.2.1 i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, moments.2.2.2,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem linear_pushforward_retains_the_actual_initial_moments
    (law : Measure (Fin dimension -> Real))
    (covariance : RealMatrix dimension dimension) (moments : InitialMoments law covariance)
    (readout : RealMatrix outputs dimension) :
    InitialMoments (law.map (CausalMemoryLocalization.matrixOperator readout))
      (readout * covariance * readout.transpose) := by
  letI := moments.1
  have base : MemLp (id : (Fin dimension -> Real) -> Fin dimension -> Real) 2 law :=
    MemLp.of_eval moments.2.1
  have transformed := (CausalMemoryLocalization.matrixOperator readout).comp_memLp' base
  refine ⟨Measure.isProbabilityMeasure_map (by fun_prop), ?_, ?_, ?_⟩
  · intro row
    exact (memLp_map_measure_iff (measurable_pi_apply row).aestronglyMeasurable
      (CausalMemoryLocalization.matrixOperator readout).measurable.aemeasurable).mpr
        (transformed.eval row)
  · intro row
    rw [integral_map (CausalMemoryLocalization.matrixOperator readout).measurable.aemeasurable
      (measurable_pi_apply row).aestronglyMeasurable]
    exact a_linear_readout_of_centered_initial_data_has_zero_mean law covariance moments readout row
  · intro row column
    rw [covariance_map_fun (measurable_pi_apply row).aestronglyMeasurable
      (measurable_pi_apply column).aestronglyMeasurable
      (CausalMemoryLocalization.matrixOperator readout).measurable.aemeasurable]
    exact actual_initial_moments_give_the_matrix_cross_covariance law covariance moments
      readout readout row column

theorem a_finite_dual_readout_uses_its_actual_coordinate_weights
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    (readout : (Index -> Real) →L[Real] Real)
    (values : Index -> Real) :
    readout values = ∑ index, readout (Pi.single index 1) * values index := by
  classical
  have expansion : values = ∑ index, values index • (Pi.single index 1 : Index -> Real) := by
    ext index
    simp [Pi.single_apply]
  calc
    readout values = readout (∑ index, values index • (Pi.single index 1 : Index -> Real)) :=
      congrArg readout expansion
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; simp_rw [mul_comm]

set_option backward.isDefEq.respectTransparency false in
theorem gaussian_coordinate_moments_determine_the_measure
    {Index : Type*} [Fintype Index] (first second : Measure (Index -> Real))
    (firstGaussian : IsGaussian first) (secondGaussian : IsGaussian second)
    (means : ∀ index, (∫ value, value index ∂first) = ∫ value, value index ∂second)
    (covariances : ∀ i j,
      cov[fun value => value i, fun value => value j; first] =
        cov[fun value => value i, fun value => value j; second]) : first = second := by
  classical
  letI := firstGaussian
  letI := secondGaussian
  apply IsGaussian.ext_covarianceBilinDual
  · ext index
    rw [eval_integral (fun i => IsGaussian.integrable_id.eval i),
      eval_integral (fun i => IsGaussian.integrable_id.eval i)]
    exact means index
  · ext left right
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    have leftExpansion : (left : (Index -> Real) -> Real) =
        fun value => ∑ i, left (Pi.single i 1) * value i :=
      funext (a_finite_dual_readout_uses_its_actual_coordinate_weights left)
    have rightExpansion : (right : (Index -> Real) -> Real) =
        fun value => ∑ i, right (Pi.single i 1) * value i :=
      funext (a_finite_dual_readout_uses_its_actual_coordinate_weights right)
    have firstLp (i : Index) : MemLp (fun value : Index -> Real => value i) 2 first :=
      IsGaussian.memLp_two_id.eval i
    have secondLp (i : Index) : MemLp (fun value : Index -> Real => value i) 2 second :=
      IsGaussian.memLp_two_id.eval i
    rw [leftExpansion, rightExpansion,
      covariance_fun_sum_fun_sum
        (fun i => (firstLp i).const_mul (left (Pi.single i 1)))
        (fun i => (firstLp i).const_mul (right (Pi.single i 1))),
      covariance_fun_sum_fun_sum
        (fun i => (secondLp i).const_mul (left (Pi.single i 1)))
        (fun i => (secondLp i).const_mul (right (Pi.single i 1)))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, covariances]

namespace LinearResidualModel

def process (model : LinearResidualModel dimension outputs)
    (time : Real) (initial : Fin dimension -> Real) : Fin outputs -> Real :=
  model.force initial time

def jointReadout {Index : Type*} [Fintype Index]
    (model : LinearResidualModel dimension outputs) (times : Index -> Real) :
    (Fin dimension -> Real) →L[Real] (Index -> Fin outputs -> Real) :=
  ContinuousLinearMap.pi (fun index =>
    CausalMemoryLocalization.matrixOperator (model.forceMap (times index)))

def jointLaw {Index : Type*} [Fintype Index]
    (model : LinearResidualModel dimension outputs)
    (law : Measure (Fin dimension -> Real)) (times : Index -> Real) :
    Measure (Index -> Fin outputs -> Real) :=
  law.map (model.jointReadout times)

theorem the_joint_readout_uses_the_same_initial_sample_at_every_time
    {Index : Type*} [Fintype Index] (model : LinearResidualModel dimension outputs)
    (times : Index -> Real) (initial : Fin dimension -> Real) (index : Index) :
    model.jointReadout times initial index = model.process (times index) initial := rfl

theorem normalized_initial_sampling_gives_a_normalized_joint_force_law
    {Index : Type*} [Fintype Index] (model : LinearResidualModel dimension outputs)
    (law : Measure (Fin dimension -> Real)) (normalized : IsProbabilityMeasure law)
    (times : Index -> Real) : IsProbabilityMeasure (model.jointLaw law times) := by
  letI := normalized
  exact Measure.isProbabilityMeasure_map (model.jointReadout times).measurable.aemeasurable

theorem selecting_observation_times_preserves_the_actual_joint_law
    {Index Selected : Type*} [Fintype Index] [Fintype Selected]
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (times : Index -> Real) (select : Selected -> Index) :
    (model.jointLaw law times).map (fun values index => values (select index)) =
      model.jointLaw law (times ∘ select) := by
  rw [jointLaw, jointLaw, Measure.map_map (by fun_prop)
    (model.jointReadout times).measurable]
  rfl

theorem fixing_all_initial_data_gives_a_dirac_joint_force_law
    {Index : Type*} [Fintype Index] (model : LinearResidualModel dimension outputs)
    (initial : Fin dimension -> Real) (times : Index -> Real) :
    model.jointLaw (Measure.dirac initial) times =
      Measure.dirac (fun index => model.process (times index) initial) :=
  Measure.map_dirac (model.jointReadout times).measurable initial

theorem the_joint_law_has_the_actual_force_marginal
    {Index : Type*} [Fintype Index] (model : LinearResidualModel dimension outputs)
    (law : Measure (Fin dimension -> Real)) (times : Index -> Real)
    (index : Index) (row : Fin outputs) :
    (model.jointLaw law times).map (fun values => values index row) =
      law.map (fun initial => model.process (times index) initial row) :=
  Measure.map_map
    ((measurable_pi_apply row).comp (measurable_pi_apply index))
    (model.jointReadout times).measurable

theorem actual_initial_second_moments_give_square_integrable_force
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance) (time : Real) (row : Fin outputs) :
    MemLp (fun initial => model.process time initial row) 2 law := by
  have base : MemLp (id : (Fin dimension -> Real) -> Fin dimension -> Real) 2 law :=
    MemLp.of_eval moments.2.1
  exact ((CausalMemoryLocalization.matrixOperator (model.forceMap time)).comp_memLp' base).eval row

theorem actual_centered_initial_sampling_gives_zero_mean_force
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance) (time : Real) (row : Fin outputs) :
    (∫ initial, model.process time initial row ∂law) = 0 :=
  a_linear_readout_of_centered_initial_data_has_zero_mean law model.initialCovariance
    moments (model.forceMap time) row

theorem the_two_time_matrix_is_the_actual_force_covariance
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance)
    (first second : Real) (row column : Fin outputs) :
    cov[fun initial => model.process first initial row,
      fun initial => model.process second initial column; law] =
      model.twoTimeCovariance first second row column :=
  actual_initial_moments_give_the_matrix_cross_covariance law model.initialCovariance
    moments (model.forceMap first) (model.forceMap second) row column

theorem nonzero_actual_force_covariance_rejects_independent_resampling
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance)
    (first second : Real) (row column : Fin outputs)
    (nonzero : model.twoTimeCovariance first second row column ≠ 0) :
    ¬IndepFun (fun initial => model.process first initial row)
      (fun initial => model.process second initial column) law := by
  intro independent
  apply nonzero
  rw [← model.the_two_time_matrix_is_the_actual_force_covariance law moments]
  exact independent.covariance_eq_zero
    (model.actual_initial_second_moments_give_square_integrable_force law moments first row)
    (model.actual_initial_second_moments_give_square_integrable_force law moments second column)

theorem gaussian_initial_sampling_gives_jointly_gaussian_forces
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (gaussian : IsGaussian law) : IsGaussianProcess model.process law := by
  letI := gaussian
  refine ⟨fun times => ?_⟩
  exact (IsGaussian.hasGaussianLaw_id (μ := law)).map (model.jointReadout (fun time : times => time.1))

theorem the_force_second_moment_is_the_actual_two_time_matrix
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance)
    (first second : Real) (row column : Fin outputs) :
    (∫ initial, model.process first initial row * model.process second initial column ∂law) =
      model.twoTimeCovariance first second row column := by
  letI := moments.1
  have covariance := model.the_two_time_matrix_is_the_actual_force_covariance law moments
    first second row column
  rwa [covariance_eq_sub
    (model.actual_initial_second_moments_give_square_integrable_force law moments first row)
    (model.actual_initial_second_moments_give_square_integrable_force law moments second column),
    model.actual_centered_initial_sampling_gives_zero_mean_force law moments first row,
    zero_mul, sub_zero] at covariance

/-- Stationarity is needed on the observed force, not on every ambient coordinate. -/
def StationaryReadoutCovariance (model : LinearResidualModel dimension outputs) : Prop :=
  ∀ first second, model.twoTimeCovariance first second = model.lagCovariance (first - second)

def StationaryJointLaws (model : LinearResidualModel dimension outputs)
    (law : Measure (Fin dimension -> Real)) : Prop :=
  ∀ count (times : Fin count -> Real) shift,
    model.jointLaw law (fun index => times index + shift) = model.jointLaw law times

set_option backward.isDefEq.respectTransparency false in
theorem gaussian_covariance_stationarity_preserves_every_joint_force_law
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance) (gaussian : IsGaussian law)
    (stationary : model.StationaryReadoutCovariance) : model.StationaryJointLaws law := by
  letI := gaussian
  intro count times shift
  let coordinates (selected : Fin count -> Real) :
      (Fin dimension -> Real) →L[Real] ((Fin count × Fin outputs) -> Real) :=
    ContinuousLinearMap.pi (fun index =>
      (ContinuousLinearMap.proj index.2).comp
        (CausalMemoryLocalization.matrixOperator (model.forceMap (selected index.1))))
  have meanZero (selected : Fin count -> Real) (index : Fin count × Fin outputs) :
      (∫ value, value index ∂law.map (coordinates selected)) = 0 := by
    calc
      _ = ∫ initial, coordinates selected initial index ∂law :=
        integral_map (coordinates selected).measurable.aemeasurable
          (measurable_pi_apply index).aestronglyMeasurable
      _ = 0 := model.actual_centered_initial_sampling_gives_zero_mean_force law moments
        (selected index.1) index.2
  have flat : law.map (coordinates (fun index => times index + shift)) =
      law.map (coordinates times) := by
    apply gaussian_coordinate_moments_determine_the_measure _ _ (by infer_instance) (by infer_instance)
    · intro index
      exact (meanZero (fun index => times index + shift) index).trans (meanZero times index).symm
    · intro first second
      rw [covariance_map_fun (measurable_pi_apply first).aestronglyMeasurable
          (measurable_pi_apply second).aestronglyMeasurable (by fun_prop),
        covariance_map_fun (measurable_pi_apply first).aestronglyMeasurable
          (measurable_pi_apply second).aestronglyMeasurable (by fun_prop)]
      change cov[fun initial => model.process (times first.1 + shift) initial first.2,
          fun initial => model.process (times second.1 + shift) initial second.2; law] =
        cov[fun initial => model.process (times first.1) initial first.2,
          fun initial => model.process (times second.1) initial second.2; law]
      rw [model.the_two_time_matrix_is_the_actual_force_covariance law moments,
        model.the_two_time_matrix_is_the_actual_force_covariance law moments,
        stationary, stationary]
      have sameLag : times first.1 + shift - (times second.1 + shift) =
          times first.1 - times second.1 := by ring
      rw [sameLag]
  have restore := congrArg
    (fun measure : Measure ((Fin count × Fin outputs) -> Real) => measure.map Function.curry) flat
  dsimp only at restore
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at restore
  exact restore

def NonvacuousEnsembleResidual (model : LinearResidualModel dimension outputs)
    (law : Measure (Fin dimension -> Real)) : Prop :=
  IsProbabilityMeasure law ∧
    (∀ time row, MemLp (fun initial => model.process time initial row) 2 law) ∧
    (∀ time row, (∫ initial, model.process time initial row ∂law) = 0) ∧
    (∀ first second row column,
      cov[fun initial => model.process first initial row,
        fun initial => model.process second initial column; law] =
        model.lagCovariance (first - second) row column) ∧
    ∃ row, 0 < cov[fun initial => model.process 0 initial row,
      fun initial => model.process 0 initial row; law]

theorem a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.initialCovariance)
    (stationary : model.StationaryReadoutCovariance)
    (signal : ∃ row, 0 < model.twoTimeCovariance 0 0 row row) :
    model.NonvacuousEnsembleResidual law := by
  refine ⟨moments.1,
    model.actual_initial_second_moments_give_square_integrable_force law moments,
    model.actual_centered_initial_sampling_gives_zero_mean_force law moments, ?_, ?_⟩
  · intro first second row column
    rw [model.the_two_time_matrix_is_the_actual_force_covariance law moments,
      stationary]
  · obtain ⟨row, positive⟩ := signal
    exact ⟨row, by rwa [model.the_two_time_matrix_is_the_actual_force_covariance law moments]⟩

theorem fixed_initial_data_do_not_have_nonzero_noise_variance
    (model : LinearResidualModel dimension outputs) (initial : Fin dimension -> Real) :
    ¬model.NonvacuousEnsembleResidual (Measure.dirac initial) := by
  rintro ⟨_, _, _, _, row, positive⟩
  simp [covariance] at positive

theorem exact_force_state_closure_gives_nonvacuous_markov_prediction
    (model : LinearResidualModel dimension outputs) (law : Measure (Fin dimension -> Real))
    (ensemble : model.NonvacuousEnsembleResidual law)
    (closed : InitialEnsemblePrediction.MeasurableStateClosureOn model.process (Set.Ici 0)) :
    InitialEnsemblePrediction.NonvacuousMarkovOn model.process law (Set.Ici 0) := by
  refine ⟨InitialEnsemblePrediction.measurable_state_closure_gives_the_actual_markov_prediction_property
    model.process law (Set.Ici 0) ensemble.1 ⟨0, by simp⟩
      (fun time _ => (CausalMemoryLocalization.matrixOperator (model.forceMap time)).measurable)
      closed, ?_⟩
  obtain ⟨row, positive⟩ := ensemble.2.2.2.2
  exact ⟨0, by simp, (fun state => state row), measurable_pi_apply row,
    ensemble.2.1 0 row, positive⟩

end LinearResidualModel

def standardInitialLaw (dimension : Nat) : Measure (Fin dimension -> Real) :=
  Measure.pi (fun _ => gaussianReal 0 1)

theorem the_standard_initial_coordinates_have_the_actual_normal_law
    (dimension : Nat) (component : Fin dimension) :
    HasLaw (fun initial : Fin dimension -> Real => initial component)
      (gaussianReal 0 1) (standardInitialLaw dimension) :=
  ⟨(measurable_pi_apply component).aemeasurable,
    (measurePreserving_eval (fun _ : Fin dimension => gaussianReal 0 1) component).map_eq⟩

theorem the_standard_initial_law_is_jointly_gaussian (dimension : Nat) :
    IsGaussian (standardInitialLaw dimension) := by
  have joint : HasGaussianLaw (id : (Fin dimension -> Real) -> Fin dimension -> Real)
      (standardInitialLaw dimension) :=
    iIndepFun.hasGaussianLaw
      (fun i => (the_standard_initial_coordinates_have_the_actual_normal_law dimension i).hasGaussianLaw)
      (iIndepFun_pi (fun _ : Fin dimension => aemeasurable_id))
  simpa only [Measure.map_id] using joint.isGaussian_map

theorem the_standard_initial_law_realizes_identity_covariance (dimension : Nat) :
    InitialMoments (standardInitialLaw dimension) 1 := by
  letI := the_standard_initial_law_is_jointly_gaussian dimension
  have coordinates i := the_standard_initial_coordinates_have_the_actual_normal_law dimension i
  refine ⟨inferInstance, fun i => (coordinates i).hasGaussianLaw.memLp_two, ?_, ?_⟩
  · intro i
    rw [(coordinates i).integral_eq, integral_id_gaussianReal]
  · intro i j
    by_cases same : i = j
    · subst j
      rw [covariance_self (coordinates i).aemeasurable, (coordinates i).variance_eq]
      norm_num [variance_id_gaussianReal, Matrix.one_apply]
    · rw [Matrix.one_apply, if_neg same]
      exact ((iIndepFun_pi (fun _ : Fin dimension => aemeasurable_id)).indepFun same).covariance_eq_zero
        ((coordinates i).hasGaussianLaw.memLp_two) ((coordinates j).hasGaussianLaw.memLp_two)

end

end PhysicsLogic.Framework.FiniteResidualCovariance

/-!
Four equally weighted points on a unit oscillator energy shell provide an
actual non-Gaussian ensemble with identity covariance. This is a control for
inferences from moments or orthogonality alone, not a canonical preparation.
-/

namespace PhysicsLogic.Framework.FiniteResidualCovariance.FourPhaseControl

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

def phaseLaw : Measure (Fin 4) := (1 / 4 : ENNReal) • Measure.count

def point (phase : Fin 4) : Fin 2 -> Real :=
  if phase = 0 then ![Real.sqrt 2, 0]
  else if phase = 1 then ![0, Real.sqrt 2]
  else if phase = 2 then ![-Real.sqrt 2, 0]
  else ![0, -Real.sqrt 2]

def law : Measure (Fin 2 -> Real) := phaseLaw.map point

theorem the_four_selected_phases_form_a_probability_law : IsProbabilityMeasure phaseLaw := by
  constructor
  norm_num [phaseLaw, Measure.smul_apply]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem the_four_phase_initial_law_is_normalized : IsProbabilityMeasure law := by
  letI := the_four_selected_phases_form_a_probability_law
  exact Measure.isProbabilityMeasure_map (measurable_of_finite point).aemeasurable

theorem the_four_phase_mean_is_the_actual_average
    (observable : (Fin 2 -> Real) -> Real) (measurable : Measurable observable) :
    (∫ initial, observable initial ∂law) =
      (observable (point 0) + observable (point 1) +
        observable (point 2) + observable (point 3)) / 4 := by
  rw [law, integral_map (measurable_of_finite point).aemeasurable
    measurable.aestronglyMeasurable]
  norm_num [phaseLaw, integral_smul_measure, integral_count, Fin.sum_univ_four]
  ring

theorem the_four_phase_initial_law_realizes_identity_covariance : InitialMoments law 1 := by
  letI := the_four_phase_initial_law_is_normalized
  letI := the_four_selected_phases_form_a_probability_law
  have coordinateLp (component : Fin 2) : MemLp (fun initial => initial component) 2 law := by
    apply (memLp_map_measure_iff (measurable_pi_apply component).aestronglyMeasurable
      (measurable_of_finite point).aemeasurable).mpr
    exact ⟨(measurable_of_finite _).aestronglyMeasurable, eLpNorm_lt_top_of_finite⟩
  have centered (component : Fin 2) : (∫ initial, initial component ∂law) = 0 := by
    rw [the_four_phase_mean_is_the_actual_average _ (measurable_pi_apply component)]
    fin_cases component <;> norm_num [point, Fin.ext_iff]
  refine ⟨inferInstance, coordinateLp, centered, ?_⟩
  intro first second
  rw [covariance_eq_sub (coordinateLp first) (coordinateLp second),
    centered first, centered second, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  rw [the_four_phase_mean_is_the_actual_average _
      ((measurable_pi_apply first).mul (measurable_pi_apply second))]
  fin_cases first <;> fin_cases second <;>
    norm_num [point, Matrix.one_apply, Fin.ext_iff]

theorem either_initial_coordinate_has_a_nonzero_atom_at_zero (component : Fin 2) :
    law {initial | initial component = 0} = 1 / 2 := by
  have nonzero : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [law, Measure.map_apply (measurable_of_finite point)
    (measurableSet_eq_fun (measurable_pi_apply component) measurable_const)]
  have zeros : point ⁻¹' {initial | initial component = 0} =
      if component = 0 then ({1, 3} : Set (Fin 4)) else {0, 2} := by
    fin_cases component
    · change point ⁻¹' {initial | initial 0 = 0} = ({1, 3} : Set (Fin 4))
      ext phase
      change point phase 0 = 0 ↔ phase = 1 ∨ phase = 3
      fin_cases phase <;> norm_num [point, nonzero, Fin.ext_iff]
    · change point ⁻¹' {initial | initial 1 = 0} = ({0, 2} : Set (Fin 4))
      ext phase
      change point phase 1 = 0 ↔ phase = 0 ∨ phase = 2
      fin_cases phase <;> norm_num [point, nonzero, Fin.ext_iff]
  have pairCount (first second : Fin 4) (distinct : first ≠ second) :
      Measure.count ({first, second} : Set (Fin 4)) = 2 := by
    simpa [distinct] using Measure.count_apply_finset ({first, second} : Finset (Fin 4))
  rw [zeros, phaseLaw, Measure.smul_apply]
  fin_cases component
  · change (1 / 4 : ENNReal) * Measure.count ({1, 3} : Set (Fin 4)) = 1 / 2
    rw [pairCount 1 3 (by decide)]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · change (1 / 4 : ENNReal) * Measure.count ({0, 2} : Set (Fin 4)) = 1 / 2
    rw [pairCount 0 2 (by decide)]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

theorem gaussian_initial_covariance_does_not_identify_the_initial_law :
    InitialMoments law 1 ∧ law ≠ standardInitialLaw 2 := by
  refine ⟨the_four_phase_initial_law_realizes_identity_covariance, ?_⟩
  intro identical
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have normalAtom : standardInitialLaw 2 {initial | initial (0 : Fin 2) = 0} = 0 := by
    exact Measure.pi_hyperplane (fun _ : Fin 2 => gaussianReal 0 1) 0 0
  rw [← identical, either_initial_coordinate_has_a_nonzero_atom_at_zero] at normalAtom
  norm_num at normalAtom

theorem an_identity_covariance_does_not_make_the_initial_law_gaussian :
    InitialMoments law 1 ∧ ¬IsGaussian law := by
  refine ⟨the_four_phase_initial_law_realizes_identity_covariance, ?_⟩
  intro gaussian
  apply gaussian_initial_covariance_does_not_identify_the_initial_law.2
  apply gaussian_coordinate_moments_determine_the_measure law (standardInitialLaw 2) gaussian
    (the_standard_initial_law_is_jointly_gaussian 2)
  · intro component
    rw [the_four_phase_initial_law_realizes_identity_covariance.2.2.1,
      (the_standard_initial_law_realizes_identity_covariance 2).2.2.1]
  · intro first second
    rw [the_four_phase_initial_law_realizes_identity_covariance.2.2.2,
      (the_standard_initial_law_realizes_identity_covariance 2).2.2.2]

theorem orthogonal_initial_coordinates_can_be_statistically_dependent :
    InitialMoments law 1 ∧
      ¬IndepFun (fun initial : Fin 2 -> Real => initial 0) (fun initial => initial 1) law := by
  refine ⟨the_four_phase_initial_law_realizes_identity_covariance, ?_⟩
  intro independent
  have independentSquares := independent.comp (φ := fun value : Real => value ^ 2)
    (ψ := fun value : Real => value ^ 2) (by fun_prop) (by fun_prop)
  have cross := independentSquares.integral_mul_eq_mul_integral
    (((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable)
    (((measurable_pi_apply 1).pow_const 2).aestronglyMeasurable)
  have square : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Function.comp_apply, Pi.mul_apply] at cross
  rw [the_four_phase_mean_is_the_actual_average (fun initial => initial 0 ^ 2 * initial 1 ^ 2)
      (by fun_prop),
    the_four_phase_mean_is_the_actual_average (fun initial => initial 0 ^ 2) (by fun_prop),
    the_four_phase_mean_is_the_actual_average (fun initial => initial 1 ^ 2) (by fun_prop)] at cross
  norm_num [point, square, Fin.ext_iff] at cross

end

end PhysicsLogic.Framework.FiniteResidualCovariance.FourPhaseControl
