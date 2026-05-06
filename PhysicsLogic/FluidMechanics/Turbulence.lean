import PhysicsLogic.FluidMechanics.NavierStokes
import PhysicsLogic.FluidMechanics.Vorticity

namespace PhysicsLogic.FluidMechanics

open scoped BigOperators

set_option autoImplicit false

universe u

/-- Finite ensemble of fluid realizations, used for turbulence diagnostics and
finite sampling records before any continuum probability limit is invoked. -/
structure FiniteFlowEnsemble (Sample : Type u) [Fintype Sample] where
  /-- Probability weight of a sample. -/
  weight : Sample → ℝ
  /-- Sample weights are nonnegative. -/
  weight_nonnegative : ∀ sample : Sample, 0 ≤ weight sample
  /-- Sample weights are normalized. -/
  weight_normalized : (∑ sample : Sample, weight sample) = 1

namespace FiniteFlowEnsemble

/-- Weighted finite-ensemble average. -/
noncomputable def average {Sample : Type u} [Fintype Sample]
    (ensemble : FiniteFlowEnsemble Sample) (observable : Sample → ℝ) : ℝ :=
  ∑ sample : Sample, ensemble.weight sample * observable sample

end FiniteFlowEnsemble

/-- Reynolds transport theorem boundary for a displayed moving material
volume.  The integral, material-rate term, flux-divergence term, and derivative
are all explicit so localization to PDEs has a theorem-bearing replacement
target. -/
structure ReynoldsTransportBoundary (MovingVolume : Type u) where
  /-- Scalar density being transported. -/
  transportedScalar : ScalarField
  /-- Velocity carrying the material volume. -/
  velocity : VelocityField
  /-- Spatial region occupied by the material volume at time `t`. -/
  volumeAt : MovingVolume → ℝ → Set SpatialPoint
  /-- Integral of the transported scalar over the moving volume. -/
  volumeIntegral : MovingVolume → ℝ → ℝ
  /-- Integral of the material derivative over the moving volume. -/
  materialRateIntegral : MovingVolume → ℝ → ℝ
  /-- Integral of `f div u` over the moving volume. -/
  expansionIntegral : MovingVolume → ℝ → ℝ
  /-- Displayed time derivative of the volume integral. -/
  integralDerivative : MovingVolume → ℝ → ℝ
  /-- Reynolds transport identity for the displayed quantities. -/
  transport_identity :
    ∀ (volume : MovingVolume) (t : ℝ),
      integralDerivative volume t =
        materialRateIntegral volume t + expansionIntegral volume t

/-- Cauchy momentum balance before a constitutive law is imposed.  This record
keeps mass balance, momentum balance, and angular-momentum stress symmetry
separate from Navier-Stokes closure. -/
structure CauchyMomentumBalanceRecord where
  /-- Differential operators used by the local balance laws. -/
  ops : DifferentialOperators
  /-- Material derivative determined by the displayed operators. -/
  materialDerivative : MaterialDerivative ops
  /-- Mass density field. -/
  density : DensityField
  /-- Eulerian velocity field. -/
  velocity : VelocityField
  /-- Cauchy stress tensor. -/
  stress : StressTensor
  /-- Body force per current volume. -/
  bodyForce : VectorField3D
  /-- Local mass conservation. -/
  mass_balance : satisfiesContinuity ops materialDerivative density velocity
  /-- Local Cauchy momentum equation. -/
  momentum_balance :
    satisfiesMomentumEquation ops materialDerivative density velocity stress bodyForce
  /-- Residual measuring failure of stress symmetry. -/
  angularMomentumResidual :
    SpatialPoint → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Angular-momentum balance removes the displayed skew-stress residual. -/
  angular_momentum_balance :
    ∀ (x : SpatialPoint) (t : ℝ), angularMomentumResidual x t = 0

/-- Newtonian stress closure as a constitutive step.  This is intentionally
separate from the Cauchy balance law: changing this record changes the material
model rather than the balance principle. -/
structure NewtonianStressClosureRecord (ops : DifferentialOperators) where
  /-- Constitutive relations carrying the strain-rate tensor. -/
  constitutive : ConstitutiveRelations ops
  /-- Pressure field. -/
  pressure : PressureField
  /-- Velocity field used in the strain rate. -/
  velocity : VelocityField
  /-- Dynamic viscosity. -/
  dynamicViscosity : ℝ
  /-- Second viscosity coefficient. -/
  secondViscosity : ℝ
  /-- Dynamic viscosity is nonnegative. -/
  dynamicViscosity_nonnegative : 0 ≤ dynamicViscosity
  /-- Cauchy stress produced by the Newtonian closure. -/
  stress : StressTensor
  /-- The displayed stress is the Newtonian stress tensor. -/
  stress_eq_newtonian :
    stress =
      newtonianStressTensor constitutive pressure velocity
        dynamicViscosity secondViscosity
  /-- Residual for objectivity of the closure under superposed rigid rotations. -/
  objectivityResidual :
    SpatialPoint → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- The displayed closure is objective. -/
  objectivity_law :
    ∀ (x : SpatialPoint) (t : ℝ), objectivityResidual x t = 0

/-- Incompressible Navier-Stokes problem data: equation, initial data, and
boundary compatibility are packaged together rather than treating the PDE alone
as a complete model. -/
structure IncompressibleNavierStokesProblem where
  /-- Differential operators. -/
  ops : DifferentialOperators
  /-- Material derivative. -/
  materialDerivative : MaterialDerivative ops
  /-- Constant density. -/
  density : ℝ
  /-- Kinematic viscosity. -/
  viscosity : ℝ
  /-- Density is nonzero for the pressure-gradient coefficient. -/
  density_ne_zero : density ≠ 0
  /-- Viscosity is nonnegative. -/
  viscosity_nonnegative : 0 ≤ viscosity
  /-- Velocity field. -/
  velocity : VelocityField
  /-- Pressure field. -/
  pressure : PressureField
  /-- Body force. -/
  bodyForce : VectorField3D
  /-- Navier-Stokes equation and incompressibility. -/
  equations :
    NavierStokesIncompressible ops materialDerivative density viscosity
      velocity pressure bodyForce
  /-- Initial velocity. -/
  initialVelocity : SpatialPoint → Fin 3 → ℝ
  /-- Initial data agree with the velocity field at `t = 0`. -/
  initial_velocity_law :
    ∀ x : SpatialPoint, velocity x 0 = initialVelocity x
  /-- Initial velocity satisfies the divergence-free compatibility condition. -/
  initial_divergence_zero :
    ∀ x : SpatialPoint, ops.divergence (fun y _ => initialVelocity y) x 0 = 0

/-- Pressure projection record for incompressible flow.  Pressure is represented
as the multiplier that removes the non-divergence-free part of the acceleration,
with the Poisson and boundary residuals exposed as replacement targets. -/
structure PressureProjectionRecord (problem : IncompressibleNavierStokesProblem) where
  /-- Tentative acceleration before pressure projection. -/
  tentativeAcceleration : VectorField3D
  /-- Pressure Poisson residual. -/
  pressurePoissonResidual : ScalarField
  /-- Boundary residual for the normal pressure relation. -/
  normalBoundaryResidual : ScalarField
  /-- Pressure Poisson equation is satisfied. -/
  pressure_poisson_law :
    ∀ (x : SpatialPoint) (t : ℝ), pressurePoissonResidual x t = 0
  /-- Normal pressure boundary relation is satisfied. -/
  normal_boundary_law :
    ∀ (x : SpatialPoint) (t : ℝ), normalBoundaryResidual x t = 0
  /-- Gauge-shifted pressure family. -/
  pressureGaugeShift : ℝ → PressureField
  /-- In a closed incompressible domain pressure is determined up to a constant. -/
  pressure_gauge_shift_law :
    ∀ (constant : ℝ) (x : SpatialPoint) (t : ℝ),
      pressureGaugeShift constant x t = problem.pressure x t + constant

/-- Energy identity for a smooth incompressible Navier-Stokes solution under
boundary conditions that remove pressure and advective fluxes. -/
structure ViscousEnergyIdentityRecord (problem : IncompressibleNavierStokesProblem) where
  /-- Total kinetic energy. -/
  kineticEnergy : ℝ → ℝ
  /-- Viscous dissipation rate. -/
  dissipationRate : ℝ → ℝ
  /-- Boundary power not removed by the selected boundary conditions. -/
  boundaryPower : ℝ → ℝ
  /-- Dissipation is nonnegative. -/
  dissipation_nonnegative : ∀ t : ℝ, 0 ≤ dissipationRate t
  /-- Energy balance with explicit boundary power. -/
  energy_balance :
    ∀ t : ℝ,
      deriv kineticEnergy t = -dissipationRate t + boundaryPower t

/-- Velocity-increment diagnostic for a finite ensemble of turbulent
realizations. -/
structure VelocityIncrementDiagnostic
    {Sample : Type u} [Fintype Sample]
    (ensemble : FiniteFlowEnsemble Sample) where
  /-- Velocity field for each sample. -/
  velocity : Sample → VelocityField
  /-- Base point of the increment. -/
  basePoint : SpatialPoint
  /-- Separation vector. -/
  separation : SpatialPoint
  /-- Velocity component used in the increment. -/
  component : Fin 3
  /-- Displayed increment. -/
  increment : Sample → ℝ → ℝ
  /-- Increment is the velocity difference across the displayed separation. -/
  increment_law :
    ∀ (sample : Sample) (t : ℝ),
      increment sample t =
        velocity sample (basePoint + separation) t component -
          velocity sample basePoint t component

/-- Structure-function diagnostic built from a displayed velocity increment. -/
structure StructureFunctionDiagnostic
    {Sample : Type u} [Fintype Sample]
    {ensemble : FiniteFlowEnsemble Sample}
    (incrementDiagnostic : VelocityIncrementDiagnostic ensemble) where
  /-- Moment order. -/
  order : ℕ
  /-- Structure function at each time. -/
  structureFunction : ℝ → ℝ
  /-- Structure function is the finite-ensemble moment of the increment. -/
  structure_function_eq_average :
    ∀ t : ℝ,
      structureFunction t =
        ensemble.average
          (fun sample => |incrementDiagnostic.increment sample t| ^ order)

/-- Radial Karman-Howarth balance data before taking an inertial-range limit.
Each residual is displayed, so a Kolmogorov paper record can say exactly which
terms are derived, supplied, or sent to zero by a limit. -/
structure KarmanHowarthRadialBalanceRecord where
  /-- Second-order longitudinal structure function. -/
  secondOrderStructure : ℝ → ℝ
  /-- Third-order longitudinal structure function. -/
  thirdOrderLongitudinal : ℝ → ℝ
  /-- Mean dissipation rate. -/
  meanDissipation : ℝ
  /-- Kinematic viscosity. -/
  kinematicViscosity : ℝ
  /-- Physical separation radius associated with the radial coordinate. -/
  separationRadius : ℝ → ℝ
  /-- Positive radial coordinates correspond to positive physical separations. -/
  separationRadius_positive : ∀ r : ℝ, 0 < r → 0 < separationRadius r
  /-- Time-derivative residual. -/
  timeDerivativeResidual : ℝ → ℝ
  /-- Radial third-order flux residual. -/
  radialFluxResidual : ℝ → ℝ
  /-- Viscous residual. -/
  viscousResidual : ℝ → ℝ
  /-- Forcing residual. -/
  forcingResidual : ℝ → ℝ
  /-- Residual from anisotropy or inhomogeneity. -/
  anisotropyInhomogeneityResidual : ℝ → ℝ
  /-- Total radial balance residual. -/
  radialBalanceResidual : ℝ → ℝ
  /-- The total balance residual is the sum of displayed physical residuals. -/
  radial_balance_decomposition :
    ∀ r : ℝ,
      radialBalanceResidual r =
        timeDerivativeResidual r +
          radialFluxResidual r +
          viscousResidual r +
          forcingResidual r +
          anisotropyInhomogeneityResidual r

/-- Inertial-range limit record for a radial Karman-Howarth balance. -/
structure InertialRangeKarmanHowarthLimit
    (balance : KarmanHowarthRadialBalanceRecord) where
  /-- Lower edge of the inertial window. -/
  lowerScale : ℝ
  /-- Upper edge of the inertial window. -/
  upperScale : ℝ
  /-- The inertial window is ordered. -/
  scale_window_order : lowerScale < upperScale
  /-- High-Reynolds or vanishing-viscosity support boundary. -/
  highReynoldsBoundary : Type u
  /-- Statistical homogeneity/isotropy support boundary. -/
  homogeneityIsotropyBoundary : Type u
  /-- The time-derivative residual vanishes in the displayed inertial window. -/
  timeDerivativeResidual_zero :
    ∀ r : ℝ, lowerScale < r → r < upperScale →
      balance.timeDerivativeResidual r = 0
  /-- The viscous residual vanishes in the displayed inertial window. -/
  viscousResidual_zero :
    ∀ r : ℝ, lowerScale < r → r < upperScale →
      balance.viscousResidual r = 0
  /-- The forcing residual vanishes in the displayed inertial window. -/
  forcingResidual_zero :
    ∀ r : ℝ, lowerScale < r → r < upperScale →
      balance.forcingResidual r = 0
  /-- The anisotropy/inhomogeneity residual vanishes in the displayed window. -/
  anisotropyInhomogeneityResidual_zero :
    ∀ r : ℝ, lowerScale < r → r < upperScale →
      balance.anisotropyInhomogeneityResidual r = 0
  /-- Four-fifths residual for the reduced third-order law. -/
  fourFifthsResidual : ℝ → ℝ
  /-- The residual is the difference between the displayed third-order
  structure function and the normalized dissipation flux law. -/
  fourFifthsResidual_eq :
    ∀ r : ℝ,
      fourFifthsResidual r =
        balance.thirdOrderLongitudinal r +
          ((4 : ℝ) / 5) * balance.meanDissipation * r
  /-- The four-fifths residual vanishes in the inertial window. -/
  four_fifths_law :
    ∀ r : ℝ, lowerScale < r → r < upperScale →
      fourFifthsResidual r = 0

/-- Reusable fluid-domain boundary for reading a selected Karman-Howarth
radial flux balance into the four-fifths coefficient algebra.

Paper files should point to this record when they are using a displayed
Karman-Howarth flux identity and an inertial-window residual law, instead of
rebuilding the cancellation argument locally.  The record is still a boundary:
the Navier-Stokes radial reduction, dissipation normalization, inertial-window
selection, and residual law are supplied fields until a stronger fluid
formalization derives them. -/
structure KarmanHowarthFluxBalanceBoundary where
  /-- Fluid-domain radial balance carrying the displayed residuals. -/
  radialBalance : KarmanHowarthRadialBalanceRecord
  /-- Inertial-window limit for the displayed radial balance. -/
  inertialLimit : InertialRangeKarmanHowarthLimit radialBalance
  /-- Radius at which the coefficient equation is read. -/
  selectedRadius : ℝ
  /-- The selected radius lies in the inertial window. -/
  selectedRadius_in_window :
    inertialLimit.lowerScale < selectedRadius ∧
      selectedRadius < inertialLimit.upperScale
  /-- Unknown third-order longitudinal coefficient. -/
  coefficient : ℝ
  /-- Nonzero radial scale common to the coefficient equation. -/
  radialDissipationScale : ℝ
  /-- The common radial scale can be cancelled. -/
  radialDissipationScale_ne_zero : radialDissipationScale ≠ 0
  /-- Mean-dissipation flux contribution before normalization. -/
  meanDissipationFlux : ℝ
  /-- Residual for anisotropy or inhomogeneity in the radial reduction. -/
  anisotropyInhomogeneityResidual : ℝ
  /-- Viscous residual at the selected scale. -/
  viscousResidual : ℝ
  /-- Forcing or large-scale leakage residual at the selected scale. -/
  forcingResidual : ℝ
  /-- Integration constant from the radial integration. -/
  integrationConstant : ℝ
  /-- Karman-Howarth radial flux balance before dissipation normalization. -/
  navierStokes_radial_flux_balance :
    5 * coefficient * radialDissipationScale =
      meanDissipationFlux + anisotropyInhomogeneityResidual +
        viscousResidual + forcingResidual + integrationConstant
  /-- Mean-dissipation flux normalizes to the three-dimensional `-4 ε r`
  contribution at the selected scale. -/
  meanDissipationFlux_eq_radialDissipation :
    meanDissipationFlux = -4 * radialDissipationScale
  /-- The inertial-window four-fifths residual reads as the selected
  coefficient equation. -/
  fourFifthsResidual_eq_coefficient_balance :
    inertialLimit.fourFifthsResidual selectedRadius =
      (5 * coefficient + 4) * radialDissipationScale
  /-- Homogeneity/isotropy remove the corresponding residual. -/
  anisotropyInhomogeneityResidual_eq_zero :
    anisotropyInhomogeneityResidual = 0
  /-- Viscosity is negligible in the selected inertial-window limit. -/
  viscousResidual_eq_zero : viscousResidual = 0
  /-- Forcing is negligible at the selected inertial-window scale. -/
  forcingResidual_eq_zero : forcingResidual = 0
  /-- Regularity removes the radial integration constant. -/
  integrationConstant_eq_zero : integrationConstant = 0

namespace KarmanHowarthFluxBalanceBoundary

/-- Substituting the dissipation normalization into the displayed
Karman-Howarth flux identity gives the inertial radial balance with residuals. -/
theorem inertial_radial_balance
    (boundary : KarmanHowarthFluxBalanceBoundary) :
    5 * boundary.coefficient * boundary.radialDissipationScale =
      -4 * boundary.radialDissipationScale +
        boundary.anisotropyInhomogeneityResidual + boundary.viscousResidual +
        boundary.forcingResidual + boundary.integrationConstant := by
  simpa [boundary.meanDissipationFlux_eq_radialDissipation] using
    boundary.navierStokes_radial_flux_balance

/-- The selected radius inherits the vanishing four-fifths residual from the
inertial-window law. -/
theorem fourFifthsResidual_zero
    (boundary : KarmanHowarthFluxBalanceBoundary) :
    boundary.inertialLimit.fourFifthsResidual boundary.selectedRadius = 0 :=
  boundary.inertialLimit.four_fifths_law boundary.selectedRadius
    boundary.selectedRadius_in_window.1 boundary.selectedRadius_in_window.2

/-- The selected four-fifths residual equation cancels the common nonzero
radial scale and forces the normalized coefficient balance. -/
theorem coefficient_balance
    (boundary : KarmanHowarthFluxBalanceBoundary) :
    5 * boundary.coefficient = -4 := by
  have h_residual_zero :
      boundary.inertialLimit.fourFifthsResidual boundary.selectedRadius = 0 :=
    boundary.fourFifthsResidual_zero
  have h_scaled :
      (5 * boundary.coefficient + 4) * boundary.radialDissipationScale =
        0 * boundary.radialDissipationScale := by
    rw [← boundary.fourFifthsResidual_eq_coefficient_balance,
      h_residual_zero]
    ring
  have h_sum : 5 * boundary.coefficient + 4 = 0 :=
    mul_right_cancel₀ boundary.radialDissipationScale_ne_zero h_scaled
  linarith

/-- The forced normalized coefficient balance gives the four-fifths
coefficient. -/
theorem coefficient_eq_four_fifths
    (boundary : KarmanHowarthFluxBalanceBoundary) :
    boundary.coefficient = -(4 : ℝ) / 5 := by
  have h := boundary.coefficient_balance
  linarith

end KarmanHowarthFluxBalanceBoundary

/-- Orr-Sommerfeld eigenvalue problem data for a parallel shear flow. -/
structure OrrSommerfeldProblem where
  /-- Base streamwise velocity profile. -/
  baseVelocity : ℝ → ℝ
  /-- Reynolds number used by the nondimensional equation. -/
  reynoldsNumber : ℝ
  /-- Streamwise wavenumber. -/
  waveNumber : ℝ
  /-- Growth rate of the normal mode. -/
  growthRate : ℝ
  /-- Wall-normal mode shape. -/
  modeShape : ℝ → ℝ
  /-- Lower wall coordinate. -/
  lowerWall : ℝ
  /-- Upper wall coordinate. -/
  upperWall : ℝ
  /-- Orr-Sommerfeld residual. -/
  residual : ℝ → ℝ
  /-- No-penetration condition at the lower wall. -/
  lower_no_penetration : modeShape lowerWall = 0
  /-- No-penetration condition at the upper wall. -/
  upper_no_penetration : modeShape upperWall = 0
  /-- No-slip derivative condition at the lower wall. -/
  lower_no_slip : deriv modeShape lowerWall = 0
  /-- No-slip derivative condition at the upper wall. -/
  upper_no_slip : deriv modeShape upperWall = 0
  /-- The mode shape satisfies the displayed residual equation in the channel. -/
  residual_zero :
    ∀ y : ℝ, lowerWall < y → y < upperWall → residual y = 0

/-- Point-vortex Hamiltonian reduction of two-dimensional ideal-fluid motion. -/
structure PointVortexHamiltonianSystem (vortexCount : ℕ) where
  /-- Circulation of each point vortex. -/
  circulation : Fin vortexCount → ℝ
  /-- Circulations are nonzero, so the weighted symplectic form is nondegenerate
  in the displayed coordinates. -/
  circulation_ne_zero : ∀ i : Fin vortexCount, circulation i ≠ 0
  /-- x-coordinate of each vortex. -/
  positionX : ℝ → Fin vortexCount → ℝ
  /-- y-coordinate of each vortex. -/
  positionY : ℝ → Fin vortexCount → ℝ
  /-- Reduced Hamiltonian. -/
  hamiltonian :
    (Fin vortexCount → ℝ) → (Fin vortexCount → ℝ) → ℝ
  /-- Partial derivative of the Hamiltonian with respect to `x_i`. -/
  partialH_x :
    (Fin vortexCount → ℝ) → (Fin vortexCount → ℝ) → Fin vortexCount → ℝ
  /-- Partial derivative of the Hamiltonian with respect to `y_i`. -/
  partialH_y :
    (Fin vortexCount → ℝ) → (Fin vortexCount → ℝ) → Fin vortexCount → ℝ
  /-- Hamilton equation for the x-coordinate. -/
  x_hamilton_equation :
    ∀ (t : ℝ) (i : Fin vortexCount),
      circulation i * deriv (fun s => positionX s i) t =
        partialH_y (positionX t) (positionY t) i
  /-- Hamilton equation for the y-coordinate. -/
  y_hamilton_equation :
    ∀ (t : ℝ) (i : Fin vortexCount),
      circulation i * deriv (fun s => positionY s i) t =
        -partialH_x (positionX t) (positionY t) i

end PhysicsLogic.FluidMechanics
