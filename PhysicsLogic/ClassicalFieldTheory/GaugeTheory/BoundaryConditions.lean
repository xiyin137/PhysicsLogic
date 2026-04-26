import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Holonomy
import PhysicsLogic.MathSupport.Torus

/-!
# Gauge Boundary Conditions

Boundary conditions are framework data, not comments. In particular, ordinary
periodic sectors and twisted sectors carry different logical assumptions.
-/

set_option autoImplicit false

namespace PhysicsLogic.ClassicalFieldTheory.GaugeTheory

open PhysicsLogic.PaperLogic

inductive SpinBoundaryCondition where
  | periodic
  | antiperiodic
  | mixed
  | paperDefined
deriving DecidableEq, Repr

inductive GaugeBoundaryConditionKind where
  | periodic
  | fixedHolonomy
  | twistedByCenter
  | paperDefined
deriving DecidableEq, Repr

inductive TemporalFermionBoundaryRole where
  | notPartOfSetup
  | periodicForIndexTrace
  | antiperiodicThermal
  | paperDefined
deriving DecidableEq, Repr

structure TemporalFermionBoundarySupport where
  role : TemporalFermionBoundaryRole
  support : SupportId
  notes : String := ""
deriving Repr

inductive GaugeTwistBoundaryRole where
  | noTwist
  | fixedHolonomy
  | centerTwist
  | paperDefined
deriving DecidableEq, Repr

structure GaugeTwistBoundarySupport where
  role : GaugeTwistBoundaryRole
  support : SupportId
  notes : String := ""
deriving Repr

inductive BoundarySupersymmetryStatus where
  | notClaimed
  | preserved
  | broken
  | paperDefined
deriving DecidableEq, Repr

inductive BoundaryGaugeSymmetryStatus where
  | preserved
  | brokenByBoundaryCondition
  | reducedToBoundarySubgroup
  | paperDefined
deriving DecidableEq, Repr

structure BoundarySupersymmetrySupport where
  status : BoundarySupersymmetryStatus
  support : SupportId
  notes : String := ""
deriving Repr

structure GaugeBoundaryConditionData where
  id : String
  base : PhysicsLogic.MathSupport.TorusData
  spinCondition : SpinBoundaryCondition
  gaugeCondition : GaugeBoundaryConditionKind
  gaugeSymmetryStatus : BoundaryGaugeSymmetryStatus
  gaugeSymmetrySupport : SupportId
  support : SupportId
  caveats : List String := []
  notes : String := ""

structure ThreeTorusBoundaryCondition where
  id : String
  spatialSpinStructure : SpinBoundaryCondition
  fermionsPeriodicInSpace : SupportId
  temporalFermionBoundary : TemporalFermionBoundarySupport
  gaugeBoundaryCondition : GaugeBoundaryConditionKind
  gaugeTwistSupport : GaugeTwistBoundarySupport
  supersymmetrySupport : BoundarySupersymmetrySupport
  notes : String := ""
deriving Repr

end PhysicsLogic.ClassicalFieldTheory.GaugeTheory
