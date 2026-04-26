import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles

/-!
# Connections And Flatness

Connection data is typed, while curvature equations and classification theorems
remain explicit propositions or support IDs.
-/

set_option autoImplicit false

namespace PhysicsLogic.ClassicalFieldTheory.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x y z a

structure ConnectionData
    {Base : Type u} {G : GaugeGroupData.{v, w, x, y}}
    (bundle : PrincipalBundleData.{u, v, w, x, y, z} Base G) where
  Connection : Type a
  Curvature : Type a
  curvature : Connection -> Curvature
  gaugeAction :
    GaugeTransformationData bundle -> Connection -> Connection
  curvatureGaugeAction :
    GaugeTransformationData bundle -> Curvature -> Curvature
  gaugeCovariance :
    ∀ (γ : GaugeTransformationData bundle) (A : Connection),
      curvature (gaugeAction γ A) = curvatureGaugeAction γ (curvature A)
  support : SupportId
  notes : String := ""

structure FlatConnectionData
    {Base : Type u} {G : GaugeGroupData.{v, w, x, y}}
    {bundle : PrincipalBundleData.{u, v, w, x, y, z} Base G}
    (connectionData : ConnectionData.{u, v, w, x, y, z, a} bundle) where
  connection : connectionData.Connection
  flatCurvature : connectionData.Curvature
  isFlat : connectionData.curvature connection = flatCurvature
  flatnessSupport : SupportId
  quotientByGaugeSupport : SupportId
  notes : String := ""

def FlatConnectionData.HasFlatConnection
    {Base : Type u} {G : GaugeGroupData.{v, w, x, y}}
    {bundle : PrincipalBundleData.{u, v, w, x, y, z} Base G}
    {connectionData : ConnectionData.{u, v, w, x, y, z, a} bundle}
    (data : FlatConnectionData connectionData) : Prop :=
  connectionData.curvature data.connection = data.flatCurvature

end PhysicsLogic.ClassicalFieldTheory.GaugeTheory
