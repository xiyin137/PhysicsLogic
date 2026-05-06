import PhysicsLogic.ClassicalMechanics.Variational

namespace PhysicsLogic.ClassicalMechanics

/-- Material-coordinate vector. -/
abbrev MaterialVector (dim : ℕ) := Fin dim → ℝ

/-- Spatial-coordinate vector. -/
abbrev SpatialVector (dim : ℕ) := Fin dim → ℝ

/-- Second-order tensor in a coordinate chart. -/
abbrev SecondOrderTensor (dim : ℕ) := Fin dim → Fin dim → ℝ

universe u v

/-- Continuum body with material points, reference placement, density, and
volume element. -/
structure ContinuumBody (MaterialPoint : Type u) (dim : ℕ) where
  /-- Reference placement of material points. -/
  referencePosition : MaterialPoint → MaterialVector dim
  /-- Mass density in the reference description. -/
  massDensity : MaterialPoint → DensityScale
  /-- Density is positive. -/
  massDensity_positive : ∀ X : MaterialPoint, 0 < (massDensity X).value
  /-- Reference volume element assigned to a material point. -/
  volumeElement : MaterialPoint → VolumeScale
  /-- Volume element is positive. -/
  volumeElement_positive : ∀ X : MaterialPoint, 0 < (volumeElement X).value

/-- Motion of a continuum body.  Velocity and acceleration are displayed as
time derivatives of the placement in coordinates. -/
structure Motion
    {MaterialPoint : Type u} {dim : ℕ}
    (body : ContinuumBody MaterialPoint dim) where
  /-- Spatial placement at time `t`. -/
  placement : ℝ → MaterialPoint → SpatialVector dim
  /-- Spatial velocity. -/
  velocity : ℝ → MaterialPoint → SpatialVector dim
  /-- Spatial acceleration. -/
  acceleration : ℝ → MaterialPoint → SpatialVector dim
  /-- Velocity is the time derivative of placement. -/
  velocity_law :
    ∀ (t : ℝ) (X : MaterialPoint) (i : Fin dim),
      velocity t X i = deriv (fun s => placement s X i) t
  /-- Acceleration is the time derivative of velocity. -/
  acceleration_law :
    ∀ (t : ℝ) (X : MaterialPoint) (i : Fin dim),
      acceleration t X i = deriv (fun s => velocity s X i) t

/-- Deformation-gradient data, with compatibility expressed by a residual
rather than an arbitrary admissibility predicate. -/
structure DeformationGradient
    {MaterialPoint : Type u} {dim : ℕ}
    {body : ContinuumBody MaterialPoint dim}
    (motion : Motion body) where
  /-- Deformation gradient. -/
  gradient : ℝ → MaterialPoint → SecondOrderTensor dim
  /-- Jacobian determinant or determinant boundary value. -/
  jacobian : ℝ → MaterialPoint → ℝ
  /-- Orientation-preserving local volume change. -/
  jacobian_positive : ∀ (t : ℝ) (X : MaterialPoint), 0 < jacobian t X
  /-- Curl-like compatibility residual for the displayed gradient. -/
  compatibilityResidual :
    ℝ → MaterialPoint → Fin dim → Fin dim → Fin dim → ℝ
  /-- Compatibility residual vanishes. -/
  compatibility_law :
    ∀ (t : ℝ) (X : MaterialPoint) (i j k : Fin dim),
      compatibilityResidual t X i j k = 0

/-- Objective strain measure associated with a displayed deformation gradient.
Frame indifference is recorded as a residual equation so it has a concrete
replacement target. -/
structure ObjectiveStrainMeasure
    {MaterialPoint : Type u} {dim : ℕ}
    {body : ContinuumBody MaterialPoint dim}
    {motion : Motion body}
    (defGrad : DeformationGradient motion) where
  /-- Strain tensor. -/
  strain : ℝ → MaterialPoint → SecondOrderTensor dim
  /-- Residual measuring failure of superposed-rigid-frame objectivity. -/
  frameIndifferenceResidual :
    ℝ → MaterialPoint → SecondOrderTensor dim
  /-- The displayed strain is objective. -/
  frame_indifferent :
    ∀ (t : ℝ) (X : MaterialPoint),
      frameIndifferenceResidual t X = 0

/-- Constitutive law taking objective strain to stress. -/
structure ConstitutiveLaw
    (MaterialPoint : Type u) (dim : ℕ) where
  /-- Stress obtained from strain at a material point. -/
  stressFromStrain :
    MaterialPoint → SecondOrderTensor dim → SecondOrderTensor dim
  /-- Residual for material frame indifference of the constitutive response. -/
  frameIndifferenceResidual :
    MaterialPoint → SecondOrderTensor dim → SecondOrderTensor dim
  /-- Constitutive response is frame indifferent in the displayed residual. -/
  frame_indifferent :
    ∀ (X : MaterialPoint) (strain : SecondOrderTensor dim),
      frameIndifferenceResidual X strain = 0
  /-- Residual for stress symmetry or angular-momentum balance. -/
  angularMomentumResidual :
    MaterialPoint → SecondOrderTensor dim → SecondOrderTensor dim
  /-- Stress response satisfies the displayed angular-momentum residual law. -/
  angular_momentum_balance :
    ∀ (X : MaterialPoint) (strain : SecondOrderTensor dim),
      angularMomentumResidual X strain = 0

/-- First Piola-Kirchhoff and Cauchy stress data linked by the deformation
gradient boundary. -/
structure StressMeasureBridge
    {MaterialPoint : Type u} {dim : ℕ}
    {body : ContinuumBody MaterialPoint dim}
    {motion : Motion body}
    (defGrad : DeformationGradient motion) where
  /-- First Piola-Kirchhoff stress. -/
  piolaStress : ℝ → MaterialPoint → SecondOrderTensor dim
  /-- Cauchy stress. -/
  cauchyStress : ℝ → MaterialPoint → SecondOrderTensor dim
  /-- Residual for the Piola-to-Cauchy stress transformation. -/
  piolaCauchyResidual :
    ℝ → MaterialPoint → SecondOrderTensor dim
  /-- The two stress measures satisfy the displayed bridge law. -/
  piola_cauchy_bridge :
    ∀ (t : ℝ) (X : MaterialPoint), piolaCauchyResidual t X = 0

/-- Weak balance law for a continuum motion, parameterized by a concrete test
field space. -/
structure WeakBalanceLaw
    {MaterialPoint : Type u} {dim : ℕ}
    {body : ContinuumBody MaterialPoint dim}
    (motion : Motion body) (TestField : Type v) where
  /-- Virtual power of inertia. -/
  inertialVirtualPower : TestField → ℝ
  /-- Internal virtual power. -/
  internalVirtualPower : TestField → ℝ
  /-- External virtual power. -/
  externalVirtualPower : TestField → ℝ
  /-- Weak balance of virtual powers. -/
  weak_balance :
    ∀ test : TestField,
      inertialVirtualPower test +
          internalVirtualPower test =
        externalVirtualPower test

/-- Material-frame gauge data for deforming-body descriptions. -/
structure MaterialFrameGauge (MaterialPoint : Type u) (dim : ℕ) where
  /-- Moving material frame. -/
  frame : MaterialPoint → SecondOrderTensor dim
  /-- Connection coefficients in the moving frame. -/
  connection :
    MaterialPoint → Fin dim → Fin dim → Fin dim → ℝ
  /-- Metric-compatibility residual. -/
  metricCompatibilityResidual :
    MaterialPoint → Fin dim → Fin dim → Fin dim → ℝ
  /-- Displayed material connection is metric compatible. -/
  metric_compatible :
    ∀ (X : MaterialPoint) (i j k : Fin dim),
      metricCompatibilityResidual X i j k = 0

/-- Curvature of a material-frame connection, represented as tensor data with a
named Bianchi residual. -/
structure DefectCurvature
    {MaterialPoint : Type u} {dim : ℕ}
    (gauge : MaterialFrameGauge MaterialPoint dim) where
  /-- Curvature tensor of the material connection. -/
  curvature :
    MaterialPoint → Fin dim → Fin dim → Fin dim → Fin dim → ℝ
  /-- Bianchi residual for the displayed curvature. -/
  bianchiResidual :
    MaterialPoint → Fin dim → Fin dim → Fin dim → Fin dim → ℝ
  /-- Bianchi residual vanishes. -/
  bianchi_identity :
    ∀ (X : MaterialPoint) (i j k l : Fin dim),
      bianchiResidual X i j k l = 0

/-- Torsion of a material-frame connection, used to represent distributed
defect density without encoding it as an arbitrary defect predicate. -/
structure DefectTorsion
    {MaterialPoint : Type u} {dim : ℕ}
    (gauge : MaterialFrameGauge MaterialPoint dim) where
  /-- Torsion tensor. -/
  torsion :
    MaterialPoint → Fin dim → Fin dim → Fin dim → ℝ
  /-- Compatibility residual between torsion and the moving material frame. -/
  torsionCompatibilityResidual :
    MaterialPoint → Fin dim → Fin dim → Fin dim → ℝ
  /-- The displayed torsion satisfies its compatibility law. -/
  torsion_compatible :
    ∀ (X : MaterialPoint) (i j k : Fin dim),
      torsionCompatibilityResidual X i j k = 0

end PhysicsLogic.ClassicalMechanics
