import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Basic
import Mathlib.Order.Filter.Basic
import PhysicsLogic.Examples.PoiseuilleFlow
import PhysicsLogic.FluidMechanics

/-!
# Kolmogorov 1941 Source Boundaries

Paper-facing turbulence data, source-boundary records, and K41 boundary laws.
-/

set_option autoImplicit false

namespace PhysicsLogic.Turbulence

open FluidMechanics Real Filter

/- ═══════════════════════════════════════════════════════════════════════════
   KOLMOGOROV'S THEORY OF TURBULENCE (1941)

   Formalizes the K41 theory: dimensional analysis predictions for
   structure functions and energy spectra in fully developed turbulence.

   Reference: Kolmogorov, A.N. (1941). "The local structure of turbulence
   in incompressible viscous fluid for very large Reynolds numbers."
   Dokl. Akad. Nauk SSSR 30: 299-303.
   ═══════════════════════════════════════════════════════════════════════════ -/

/- ============= BASIC DEFINITIONS ============= -/

/-- Reynolds decomposition: v = v̄ + v'
    Note: This is a formal decomposition. In a full treatment, we would require
    that v̄ represents an ensemble/time average with ⟨v'⟩ = 0. -/
structure ReynoldsDecomposition (v : VelocityField) where
  mean : VelocityField
  fluctuation : VelocityField
  decomposition : ∀ x t i, v x t i = mean x t i + fluctuation x t i

/-- Turbulent kinetic energy: k = (1/2)⟨v'·v'⟩ -/
noncomputable def turbulentKineticEnergy
  (v : VelocityField)
  (decomp : ReynoldsDecomposition v) : ScalarField :=
  fun x t => (1/2) * (∑ i : Fin 3, decomp.fluctuation x t i * decomp.fluctuation x t i)

/- ============= KOLMOGOROV SCALES ============= -/

/-- Kolmogorov length scale: η = (ν³/ε)^(1/4)
    This is the scale where viscous dissipation becomes important.
    Note: By construction, Re_η = v_η·η/ν = 1. -/
noncomputable def kolmogorovLengthScale (ν : ℝ) (ε : ScalarField) (x : SpatialPoint) (t : ℝ) : ℝ :=
  (ν * ν * ν / ε x t) ^ (1/4)

/-- Kolmogorov time scale: τ_η = (ν/ε)^(1/2) -/
noncomputable def kolmogorovTimeScale (ν : ℝ) (ε : ScalarField) (x : SpatialPoint) (t : ℝ) : ℝ :=
  sqrt (ν / ε x t)

/-- Kolmogorov velocity scale: v_η = (νε)^(1/4) -/
noncomputable def kolmogorovVelocityScale (ν : ℝ) (ε : ScalarField) (x : SpatialPoint) (t : ℝ) : ℝ :=
  (ν * ε x t) ^ (1/4)

/- ============= REYNOLDS NUMBER ============= -/

/-- Integral scale Reynolds number: Re = UL/ν -/
noncomputable def integralReynolds (U L ν : ℝ) : ℝ := U * L / ν

/-- Taylor microscale: λ = √(10νk/ε), intermediate scale between η and L -/
noncomputable def taylorMicroscale
  (ν : ℝ)
  (k : ScalarField)
  (ε : ScalarField)
  (x : SpatialPoint)
  (t : ℝ) : ℝ :=
  sqrt (10 * ν * k x t / ε x t)

/-- Taylor Reynolds number: Re_λ = u'λ/ν -/
noncomputable def taylorReynolds
  (v_rms : ℝ)
  (lam : ℝ)
  (ν : ℝ) : ℝ :=
  v_rms * lam / ν

/- ============= EXPLICIT STRUCTURE FUNCTION ============= -/

/-- Second-order structure function (explicit definition): S₂(r) = ⟨[Δv∥(r)]²⟩ -/
noncomputable def structureFunction2
  (v : VelocityField)
  (r : ℝ)
  (x : SpatialPoint)
  (t : ℝ) : ℝ :=
  ∑ i : Fin 3, (v x t i - v (fun j => x j + r) t i) * (v x t i - v (fun j => x j + r) t i)

/- ============= INERTIAL RANGE ============= -/

/-- Data witnessing that a scale lies in the inertial range `η ≪ r ≪ L` via
explicit separation parameters. -/
structure InertialRangeWitness (r η L : ℝ) where
  c₁ : ℝ
  c₂ : ℝ
  c₁_gt_one : c₁ > 1
  c₂_gt_one : c₂ > 1
  lower_separation : r > c₁ * η
  upper_separation : L > c₂ * r

/-- Inertial range: scales `r` satisfying `η ≪ r ≪ L` with explicit separation
witnesses. -/
abbrev inInertialRange (r η L : ℝ) :=
  Nonempty (InertialRangeWitness r η L)

/- ============= DIMENSIONAL CORE ============= -/

/-- K41 dimensional analysis forces the second-order structure-function powers:
if `S₂` is modeled as `ε^a r^b`, matching velocity-squared dimensions gives
`a = b = 2/3`. -/
theorem k41_second_order_dimensional_exponents_unique
    {dissipationPower separationPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocitySquaredDimension) :
    dissipationPower = (2 : ℝ) / 3 ∧ separationPower = (2 : ℝ) / 3 :=
  k41_secondOrderStructureDimension_forces_two_thirds h_dim

/-- The dimensional part of the four-fifths law: a third-order longitudinal
structure function modeled as `ε^a r^b` must have linear powers `a = b = 1`.
This theorem derives the exponents, not the exact coefficient `-4/5`. -/
theorem k41_third_order_dimensional_exponents_unique
    {dissipationPower separationPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocityCubedDimension) :
    dissipationPower = 1 ∧ separationPower = 1 :=
  k41_thirdOrderStructureDimension_forces_linear_scaling h_dim

/-- K41 dimensional analysis for the energy spectrum: if `E(k)` is modeled as
`ε^a k^b`, matching the one-dimensional spectrum dimension gives
`a = 2/3` and `b = -5/3`. -/
theorem k41_energy_spectrum_dimensional_exponents_unique
    {dissipationPower wavenumberPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationWavenumberMonomialDimension dissipationPower wavenumberPower)
        energySpectrumDimension) :
    dissipationPower = (2 : ℝ) / 3 ∧ wavenumberPower = -(5 : ℝ) / 3 :=
  k41_energySpectrumDimension_forces_five_thirds h_dim

/- ═══════════════════════════════════════════════════════════════════════════
   TURBULENCE SETUP

   All turbulence observables, universal constants, scaling exponents,
   and physical laws are bundled in a single structure.
   ═══════════════════════════════════════════════════════════════════════════ -/

/-- Complete setup for Kolmogorov's theory of turbulence.

    Bundles the turbulent velocity field with all observables (structure functions,
    energy spectrum, energy flux), universal constants, anomalous scaling exponents,
    and the physical scaling laws. -/
structure TurbulenceSetup where
  -- Basic data
  /-- The turbulent velocity field -/
  v : VelocityField
  /-- Energy dissipation rate per unit mass: ε = 2ν⟨sᵢⱼsᵢⱼ⟩ -/
  dissipationRate : ScalarField

  -- Structure functions
  /-- nth-order longitudinal structure function: Sₙ(r) = ⟨[Δv∥(r)]ⁿ⟩ -/
  structureFunction : ℕ → ℝ → ScalarField
  /-- Consistency: structureFunction 2 agrees with explicit definition structureFunction2 -/
  structure_function_2_consistency : ∀ (r : ℝ) (x : SpatialPoint) (t : ℝ),
    structureFunction 2 r x t = structureFunction2 v r x t

  -- Energy spectrum and flux
  /-- Energy spectrum E(k) in wavenumber space -/
  energySpectrum : ℝ → ScalarField
  /-- Energy flux through wavenumber k: Π(k) -/
  energyFlux : ℝ → ℝ → ScalarField  -- ν, k → Π_ν(k)

  -- Universal constants
  /-- Kolmogorov constant C₂ for second-order structure function -/
  C2 : ℝ
  /-- Kolmogorov constant C_K for energy spectrum -/
  CK : ℝ
  /-- Reynolds scaling constant -/
  C_Re : ℝ
  C_Re_pos : C_Re > 0

  -- Anomalous scaling exponents
  /-- Anomalous scaling exponents ζₙ for structure functions:
      Sₙ(r) ~ (εr)^{ζₙ} in the inertial range -/
  anomalousExponents : ℕ → ℝ
  /-- Exact result: second-order exponent ζ₂ = 2/3 (K41 is exact for n=2) -/
  exact_second_order : anomalousExponents 2 = 2/3
  /-- Exact result: third-order exponent ζ₃ = 1 (Kolmogorov 4/5 law) -/
  exact_third_order : anomalousExponents 3 = 1

  -- Reynolds scaling law
  /-- Relationship between integral and Kolmogorov scales: η/L = C·Re^(-3/4)
      where C is a universal constant -/
  reynolds_scaling :
    ∀ (U L ν : ℝ),
      U > 0 → L > 0 → ν > 0 →
      ∀ (x : SpatialPoint) (t : ℝ), dissipationRate x t > 0 →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (Re_min : ℝ), ∀ (Re : ℝ),
          Re > Re_min →
          Re = integralReynolds U L ν →
          |kolmogorovLengthScale ν dissipationRate x t / L -
            C_Re * Re ^ (-(3/4 : ℝ))| <
            δ * C_Re * Re ^ (-(3/4 : ℝ))

  -- Inertial range growth
  /-- As Re → ∞, the inertial range widens -/
  inertial_range_widens :
    ∀ (U L : ℝ) (x : SpatialPoint) (t : ℝ),
      U > 0 → L > 0 → dissipationRate x t > 0 →
      ∀ (c₁ c₂ : ℝ), c₁ > 1 → c₂ > 1 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            ∃ (r : ℝ), inInertialRange r (kolmogorovLengthScale ν dissipationRate x t) L ∧
              r > c₁ * kolmogorovLengthScale ν dissipationRate x t ∧
              L > c₂ * r

  -- Kolmogorov -5/3 law
  /-- Kolmogorov -5/3 law: E(k) = C_K ε^(2/3) k^(-5/3) in the inertial range -/
  five_thirds_law :
    ∀ (x : SpatialPoint) (t : ℝ) (k k_η k_L : ℝ),
      k > 0 → dissipationRate x t > 0 → k > 10 * k_η → k_L > 10 * k →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |energySpectrum k x t - CK * (dissipationRate x t) ^ (2/3) * rpow k (-(5/3))| <
              δ * CK * (dissipationRate x t) ^ (2/3) * rpow k (-(5/3))

  -- Structure function scaling
  /-- Structure functions scale with anomalous exponents: Sₙ(r) = Cₙ(εr)^(ζₙ) -/
  structure_function_scaling :
    ∀ (n : ℕ) (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → dissipationRate x t > 0 → inInertialRange r η L →
      ∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction n r x t -
                C * (dissipationRate x t * r) ^ (anomalousExponents n)| <
                δ * C * (dissipationRate x t * r) ^ (anomalousExponents n)

/- ============= K41 HYPOTHESES (Structures) ============= -/

/-- K41 First hypothesis: At dissipation scales, statistics are determined by ν and ε
    through a universal dimensionless function.
    Dimensional analysis: S₂ has dimensions [L²/T²], and the dimensionally correct
    combination from ν and ε is (νε)^(1/2). -/
structure K41FirstHypothesis (s : TurbulenceSetup) (ν : ℝ) : Prop where
  universal_function : ∃ (F : ℝ → ℝ), ∀ (x : SpatialPoint) (t : ℝ),
    ν > 0 → s.dissipationRate x t > 0 →
    ∀ r, r > 0 →
      structureFunction2 s.v r x t =
        sqrt (ν * s.dissipationRate x t) * F (r / kolmogorovLengthScale ν s.dissipationRate x t)

/-- K41 Second hypothesis (2/3 law): In the inertial range, S₂(r) = C₂(εr)^(2/3). -/
structure K41SecondHypothesis (s : TurbulenceSetup) : Prop where
  two_thirds_law : ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          η = kolmogorovLengthScale ν s.dissipationRate x t →
          |structureFunction2 s.v r x t - s.C2 * (s.dissipationRate x t * r) ^ (2/3)| <
            δ * s.C2 * (s.dissipationRate x t * r) ^ (2/3)

/-- Energy cascade: In the inertial range, flux equals dissipation rate -/
structure EnergyCascade (s : TurbulenceSetup) : Prop where
  constant_flux : ∀ (x : SpatialPoint) (t : ℝ) (ν : ℝ),
    ν > 0 →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (k_min k_max : ℝ), k_min > 0 ∧ k_max > k_min ∧
        ∀ (k : ℝ), k_min < k → k < k_max →
          |s.energyFlux ν k x t - s.dissipationRate x t| < δ * s.dissipationRate x t

/- ============= DIMENSIONAL SIMILARITY LAWS ============= -/

/-- Source-facing second-order K41 similarity law with the powers left
unresolved.  The paper supplies the inertial-range scaling form; Lean solves
the exponent values from the dimension equation. -/
structure SecondOrderDimensionalScalingLaw (s : TurbulenceSetup) where
  /-- Dissipation-rate power in the second-order similarity ansatz. -/
  dissipationPower : ℝ
  /-- Separation-length power in the second-order similarity ansatz. -/
  separationPower : ℝ
  /-- The ansatz has velocity-squared dimensions. -/
  dimension_match :
    dimensionMatches
      (dissipationLengthMonomialDimension dissipationPower separationPower)
      velocitySquaredDimension
  /-- Inertial-range second-order similarity law before the powers are solved. -/
  scaling_law :
    ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
      ∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) dissipationPower *
                  rpow r separationPower| <
                δ * C * rpow (s.dissipationRate x t) dissipationPower *
                  rpow r separationPower

/-- Source-facing one-dimensional energy-spectrum similarity law with the
powers left unresolved. -/
structure EnergySpectrumDimensionalScalingLaw (s : TurbulenceSetup) where
  /-- Dissipation-rate power in the spectrum ansatz. -/
  dissipationPower : ℝ
  /-- Wavenumber power in the spectrum ansatz. -/
  wavenumberPower : ℝ
  /-- The ansatz has one-dimensional energy-spectrum dimensions. -/
  dimension_match :
    dimensionMatches
      (dissipationWavenumberMonomialDimension dissipationPower wavenumberPower)
      energySpectrumDimension
  /-- Inertial-range spectrum law before the powers are solved. -/
  scaling_law :
    ∀ (x : SpatialPoint) (t : ℝ) (k k_η k_L : ℝ),
      k > 0 → s.dissipationRate x t > 0 → k > 10 * k_η → k_L > 10 * k →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) dissipationPower *
                rpow k wavenumberPower| <
              δ * s.CK * rpow (s.dissipationRate x t) dissipationPower *
                rpow k wavenumberPower

/-- Source-facing Karman-Howarth radial flux balance before the inertial-limit
residual ledger.

This record separates two parts of the paper boundary that were previously
bundled together: the Navier-Stokes/Karman-Howarth radial flux identity and the
normalization of its mean-dissipation contribution.  The residual and
zero-residual fields are still source-boundary content, but the Lean interface
now shows how they feed the inertial radial balance used by the four-fifths
coefficient extraction. -/
structure ThirdOrderKarmanHowarthFluxBalance (s : TurbulenceSetup) where
  /-- Shared fluid-domain radial balance supporting this paper-local flux
  boundary. -/
  fluidRadialBalance : KarmanHowarthRadialBalanceRecord
  /-- Shared fluid-domain inertial-range limit supporting the four-fifths
  residual law. -/
  fluidInertialLimit : InertialRangeKarmanHowarthLimit fluidRadialBalance
  /-- Selected radius at which the paper-local coefficient equation is read. -/
  selectedRadius : ℝ
  /-- The selected radius lies in the displayed inertial window. -/
  selectedRadius_in_window :
    fluidInertialLimit.lowerScale < selectedRadius ∧
      selectedRadius < fluidInertialLimit.upperScale
  /-- Unknown coefficient in the longitudinal third-order similarity law. -/
  coefficient : ℝ
  /-- Nonzero scale carried by the radial balance before normalization. -/
  radialDissipationScale : ℝ
  /-- The radial balance is cancellable at the selected inertial-range scale. -/
  radialDissipationScale_ne_zero : radialDissipationScale ≠ 0
  /-- Mean-dissipation contribution in the integrated radial flux equation. -/
  meanDissipationFlux : ℝ
  /-- Residual for departures from homogeneity/isotropy in the radial reduction. -/
  anisotropyInhomogeneityResidual : ℝ
  /-- Residual from the viscous term before the high-Reynolds inertial limit. -/
  viscousResidual : ℝ
  /-- Residual from forcing/large-scale flux leakage at the selected scale. -/
  forcingResidual : ℝ
  /-- Integration constant left by the radial integration step. -/
  integrationConstant : ℝ
  /-- Karman-Howarth radial flux balance before substituting the dissipation
  normalization. -/
  navierStokes_radial_flux_balance :
    5 * coefficient * radialDissipationScale =
      meanDissipationFlux + anisotropyInhomogeneityResidual +
        viscousResidual + forcingResidual + integrationConstant
  /-- The mean-dissipation contribution normalizes to the three-dimensional
  `-4 ε r` term at the selected radial scale. -/
  meanDissipationFlux_eq_radialDissipation :
    meanDissipationFlux = -4 * radialDissipationScale
  /-- The shared fluid-domain four-fifths residual specializes to the
  paper-local coefficient equation at the selected radius. -/
  fluid_fourFifthsResidual_eq_coefficient_balance :
    fluidInertialLimit.fourFifthsResidual selectedRadius =
      (5 * coefficient + 4) * radialDissipationScale
  /-- Homogeneity/isotropy remove the corresponding residual in the paper limit. -/
  anisotropyInhomogeneityResidual_eq_zero :
    anisotropyInhomogeneityResidual = 0
  /-- The viscous residual vanishes in the inertial-range high-Reynolds limit. -/
  viscousResidual_eq_zero : viscousResidual = 0
  /-- Forcing is negligible at the inertial-range separation represented here. -/
  forcingResidual_eq_zero : forcingResidual = 0
  /-- Regularity at the origin removes the radial integration constant. -/
  integrationConstant_eq_zero : integrationConstant = 0
  /-- Third-order longitudinal inertial-range similarity before solving the
  coefficient. -/
  third_order_similarity :
    ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t - coefficient * s.dissipationRate x t * r| <
              δ * |coefficient * s.dissipationRate x t * r|

/-- The paper-local Karman-Howarth flux boundary as a reusable fluid-domain
boundary.  This conversion keeps the Kolmogorov paper file responsible for
paper-specific support and argument maps, while the fluid module owns the
generic flux-residual algebra. -/
def ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary
    {s : TurbulenceSetup}
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
    KarmanHowarthFluxBalanceBoundary where
  radialBalance := kh.fluidRadialBalance
  inertialLimit := kh.fluidInertialLimit
  selectedRadius := kh.selectedRadius
  selectedRadius_in_window := kh.selectedRadius_in_window
  coefficient := kh.coefficient
  radialDissipationScale := kh.radialDissipationScale
  radialDissipationScale_ne_zero := kh.radialDissipationScale_ne_zero
  meanDissipationFlux := kh.meanDissipationFlux
  anisotropyInhomogeneityResidual := kh.anisotropyInhomogeneityResidual
  viscousResidual := kh.viscousResidual
  forcingResidual := kh.forcingResidual
  integrationConstant := kh.integrationConstant
  navierStokes_radial_flux_balance := kh.navierStokes_radial_flux_balance
  meanDissipationFlux_eq_radialDissipation :=
    kh.meanDissipationFlux_eq_radialDissipation
  fourFifthsResidual_eq_coefficient_balance :=
    kh.fluid_fourFifthsResidual_eq_coefficient_balance
  anisotropyInhomogeneityResidual_eq_zero :=
    kh.anisotropyInhomogeneityResidual_eq_zero
  viscousResidual_eq_zero := kh.viscousResidual_eq_zero
  forcingResidual_eq_zero := kh.forcingResidual_eq_zero
  integrationConstant_eq_zero := kh.integrationConstant_eq_zero

/-- Source-facing inertial-limit Karman-Howarth residual decomposition behind
the K41 four-fifths law.

The paper's analytic/statistical work is not collapsed into the final radial
equation here.  The balance is exposed with residual terms for
anisotropy/inhomogeneity, viscosity, forcing, and the integration constant, and
with separate source-boundary fields asserting that each term vanishes in the
idealized inertial-range limit. -/
structure ThirdOrderKarmanHowarthInertialLimit (s : TurbulenceSetup) where
  /-- Unknown coefficient in the longitudinal third-order similarity law. -/
  coefficient : ℝ
  /-- Nonzero scale carried by the radial balance before normalization. -/
  radialDissipationScale : ℝ
  /-- The radial balance is cancellable at the selected inertial-range scale. -/
  radialDissipationScale_ne_zero : radialDissipationScale ≠ 0
  /-- Residual for departures from homogeneity/isotropy in the radial reduction. -/
  anisotropyInhomogeneityResidual : ℝ
  /-- Residual from the viscous term before the high-Reynolds inertial limit. -/
  viscousResidual : ℝ
  /-- Residual from forcing/large-scale flux leakage at the selected scale. -/
  forcingResidual : ℝ
  /-- Integration constant left by the radial integration step. -/
  integrationConstant : ℝ
  /-- Homogeneity/isotropy remove the corresponding residual in the paper limit. -/
  anisotropyInhomogeneityResidual_eq_zero :
    anisotropyInhomogeneityResidual = 0
  /-- The viscous residual vanishes in the inertial-range high-Reynolds limit. -/
  viscousResidual_eq_zero : viscousResidual = 0
  /-- Forcing is negligible at the inertial-range separation represented here. -/
  forcingResidual_eq_zero : forcingResidual = 0
  /-- Regularity at the origin removes the radial integration constant. -/
  integrationConstant_eq_zero : integrationConstant = 0
  /-- Integrated radial-balance equation before the residual terms are removed. -/
  inertial_radial_balance :
    5 * coefficient * radialDissipationScale =
      -4 * radialDissipationScale + anisotropyInhomogeneityResidual +
        viscousResidual + forcingResidual + integrationConstant
  /-- Third-order longitudinal inertial-range similarity before solving the
  coefficient. -/
  third_order_similarity :
    ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t - coefficient * s.dissipationRate x t * r| <
              δ * |coefficient * s.dissipationRate x t * r|

/-- Source-facing radial Karman-Howarth balance behind the K41 four-fifths
law.

The hard analytic/statistical step is the Karman-Howarth inertial-range
balance, including isotropy/homogeneity, the inertial-range limit, and the
regularity condition that removes the integration constant.  This record keeps
that as a source boundary, but does not ask the source to provide the already
normalized equation `5 * coefficient = -4`.  Instead it provides a displayed
radial balance with an explicit nonzero scale that Lean cancels. -/
structure ThirdOrderKarmanHowarthRadialBalance (s : TurbulenceSetup) where
  /-- Unknown coefficient in the longitudinal third-order similarity law. -/
  coefficient : ℝ
  /-- Nonzero scale carried by the radial balance before normalization. -/
  radialDissipationScale : ℝ
  /-- The radial balance is cancellable at the selected inertial-range scale. -/
  radialDissipationScale_ne_zero : radialDissipationScale ≠ 0
  /-- Integrated radial-balance equation before cancelling the common scale. -/
  radial_balance : 5 * coefficient * radialDissipationScale =
    -4 * radialDissipationScale
  /-- Third-order longitudinal inertial-range similarity before solving the
  coefficient. -/
  third_order_similarity :
    ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t - coefficient * s.dissipationRate x t * r| <
              δ * |coefficient * s.dissipationRate x t * r|

/-- Normalized source-facing inertial-range balance behind the K41
four-fifths law.

The hard analytic/statistical step is the Kármán-Howarth inertial-range
balance and the regularity condition that removes the integration constant.
This record is retained as a normalized intermediate API; the active paper
reader path below now derives it from
`ThirdOrderKarmanHowarthRadialBalance`. -/
structure ThirdOrderKarmanHowarthBalance (s : TurbulenceSetup) where
  /-- Unknown coefficient in the longitudinal third-order similarity law. -/
  coefficient : ℝ
  /-- Integrated radial-balance normalization in three spatial dimensions. -/
  coefficient_balance : 5 * coefficient = -4
  /-- Third-order longitudinal inertial-range similarity before solving the
  coefficient. -/
  third_order_similarity :
    ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
      r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t - coefficient * s.dissipationRate x t * r| <
              δ * |coefficient * s.dissipationRate x t * r|

/- ============= PROVEN RESULT ============= -/

end PhysicsLogic.Turbulence
