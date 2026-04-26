import PhysicsLogic.QFT.GaugeTheory.Instantons
import Mathlib.Data.Complex.Basic

/-!
# Theta Vacua

Theta-angle data is separated from instanton-sector data so papers can state
which sectors, phases, and convention choices they use.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x

structure ThetaAngleData where
  Angle : Type x
  periodicity : Angle -> Angle -> Prop
  periodicity_refl : ∀ theta, periodicity theta theta
  periodicity_symm : ∀ theta theta', periodicity theta theta' -> periodicity theta' theta
  periodicity_trans :
    ∀ theta₁ theta₂ theta₃,
      periodicity theta₁ theta₂ ->
      periodicity theta₂ theta₃ ->
        periodicity theta₁ theta₃
  zeroAngle : Angle
  support : SupportId
  notes : String := ""

structure ThetaVacuumData
    {theory : YangMillsTheoryData.{u, v, w, x}}
    (sectors : InstantonSectorData theory) where
  id : String
  theta : ThetaAngleData.{x}
  phaseWeight : theta.Angle -> sectors.Sector -> ℂ
  phaseWeight_periodic :
    ∀ angle angle' sector,
      theta.periodicity angle angle' ->
        phaseWeight angle sector = phaseWeight angle' sector
  superpositionSupport : SupportId
  conventionSupport : SupportId
  notes : String := ""

structure ThetaDependenceClaim
    {theory : YangMillsTheoryData.{u, v, w, x}}
    {sectors : InstantonSectorData theory}
    (thetaVacuum : ThetaVacuumData.{u, v, w, x} sectors) where
  Observable : Type x
  observable : Observable
  dependenceStatement : thetaVacuum.theta.Angle -> Observable -> Prop
  support : SupportId
  notes : String := ""

end PhysicsLogic.QFT.GaugeTheory
