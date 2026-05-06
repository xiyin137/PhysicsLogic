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
import PhysicsLogic.PaperLogic

namespace PhysicsLogic.Turbulence

open FluidMechanics Real Filter

set_option autoImplicit false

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

/-- The second-order K41 law with free similarity powers implies the
two-thirds law once the dimension equation is solved.  The statistical
similarity law is still a source boundary; the exponent computation is local
Lean arithmetic. -/
theorem second_order_two_thirds_law_from_dimensional_similarity
    (s : TurbulenceSetup)
    (law : SecondOrderDimensionalScalingLaw s) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |structureFunction2 s.v r x t -
              C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow r ((2 : ℝ) / 3)| <
              δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow r ((2 : ℝ) / 3) := by
  intro x t r η L hr hε h_inertial
  rcases k41_second_order_dimensional_exponents_unique law.dimension_match with
    ⟨h_dissipation, h_separation⟩
  obtain ⟨C, hC_pos, hC⟩ := law.scaling_law x t r η L hr hε h_inertial
  use C, hC_pos
  intro δ hδ
  obtain ⟨ν_max, hν_max, hν⟩ := hC δ hδ
  use ν_max, hν_max
  intro ν hν_pos hν_small
  specialize hν ν hν_pos hν_small
  simpa [h_dissipation, h_separation] using hν

/-- The K41 energy-spectrum law with free similarity powers implies the
five-thirds spectrum law once the dimension equation is solved. -/
theorem energy_spectrum_five_thirds_law_from_dimensional_similarity
    (s : TurbulenceSetup)
    (law : EnergySpectrumDimensionalScalingLaw s) :
  ∀ (x : SpatialPoint) (t : ℝ) (k k_η k_L : ℝ),
    k > 0 → s.dissipationRate x t > 0 → k > 10 * k_η → k_L > 10 * k →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          |s.energySpectrum k x t -
            s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
              rpow k (-(5 : ℝ) / 3)| <
            δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
              rpow k (-(5 : ℝ) / 3) := by
  intro x t k k_η k_L hk hε hk_η hk_L δ hδ
  rcases k41_energy_spectrum_dimensional_exponents_unique law.dimension_match with
    ⟨h_dissipation, h_wavenumber⟩
  obtain ⟨ν_max, hν_max, hν⟩ :=
    law.scaling_law x t k k_η k_L hk hε hk_η hk_L δ hδ
  use ν_max, hν_max
  intro ν hν_pos hν_small
  specialize hν ν hν_pos hν_small
  simpa [h_dissipation, h_wavenumber] using hν

/-- Substituting the mean-dissipation normalization into the Karman-Howarth
radial flux balance gives the inertial radial balance with residual terms. -/
theorem inertial_radial_balance_from_karman_howarth_flux_balance
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
    5 * kh.coefficient * kh.radialDissipationScale =
      -4 * kh.radialDissipationScale +
        kh.anisotropyInhomogeneityResidual + kh.viscousResidual +
        kh.forcingResidual + kh.integrationConstant := by
  simpa [ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary] using
    kh.toFluidFluxBoundary.inertial_radial_balance

/-- The source-facing radial flux balance induces the inertial-limit residual
ledger used by the active four-fifths-law derivation. -/
def ThirdOrderKarmanHowarthFluxBalance.toInertialLimit
    {s : TurbulenceSetup}
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
    ThirdOrderKarmanHowarthInertialLimit s where
  coefficient := kh.coefficient
  radialDissipationScale := kh.radialDissipationScale
  radialDissipationScale_ne_zero := kh.radialDissipationScale_ne_zero
  anisotropyInhomogeneityResidual := kh.anisotropyInhomogeneityResidual
  viscousResidual := kh.viscousResidual
  forcingResidual := kh.forcingResidual
  integrationConstant := kh.integrationConstant
  anisotropyInhomogeneityResidual_eq_zero :=
    kh.anisotropyInhomogeneityResidual_eq_zero
  viscousResidual_eq_zero := kh.viscousResidual_eq_zero
  forcingResidual_eq_zero := kh.forcingResidual_eq_zero
  integrationConstant_eq_zero := kh.integrationConstant_eq_zero
  inertial_radial_balance :=
    inertial_radial_balance_from_karman_howarth_flux_balance s kh
  third_order_similarity := kh.third_order_similarity

/-- Removing the inertial-limit residual terms gives the displayed radial
Karman-Howarth balance. -/
theorem radial_balance_from_karman_howarth_inertial_limit
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthInertialLimit s) :
    5 * kh.coefficient * kh.radialDissipationScale =
      -4 * kh.radialDissipationScale := by
  simpa [kh.anisotropyInhomogeneityResidual_eq_zero,
    kh.viscousResidual_eq_zero, kh.forcingResidual_eq_zero,
    kh.integrationConstant_eq_zero] using kh.inertial_radial_balance

/-- The inertial-limit residual ledger induces the radial Karman-Howarth
balance record used by the normalized coefficient-extraction APIs. -/
def ThirdOrderKarmanHowarthInertialLimit.toRadialBalance
    {s : TurbulenceSetup}
    (kh : ThirdOrderKarmanHowarthInertialLimit s) :
    ThirdOrderKarmanHowarthRadialBalance s where
  coefficient := kh.coefficient
  radialDissipationScale := kh.radialDissipationScale
  radialDissipationScale_ne_zero := kh.radialDissipationScale_ne_zero
  radial_balance := radial_balance_from_karman_howarth_inertial_limit s kh
  third_order_similarity := kh.third_order_similarity

/-- Cancelling the nonzero radial Karman-Howarth scale produces the normalized
coefficient equation. -/
theorem coefficient_balance_from_karman_howarth_radial_balance
    (s : TurbulenceSetup)
    (radial : ThirdOrderKarmanHowarthRadialBalance s) :
    5 * radial.coefficient = -4 := by
  exact mul_right_cancel₀ radial.radialDissipationScale_ne_zero
    radial.radial_balance

/-- The radial Karman-Howarth source boundary induces the normalized balance
record used by older coefficient-extraction APIs. -/
def ThirdOrderKarmanHowarthRadialBalance.toBalance
    {s : TurbulenceSetup}
    (radial : ThirdOrderKarmanHowarthRadialBalance s) :
    ThirdOrderKarmanHowarthBalance s where
  coefficient := radial.coefficient
  coefficient_balance :=
    coefficient_balance_from_karman_howarth_radial_balance s radial
  third_order_similarity := radial.third_order_similarity

/-- The inertial-limit residual ledger gives the normalized coefficient
equation after first removing the residual terms and then cancelling the
nonzero radial scale. -/
theorem coefficient_balance_from_karman_howarth_inertial_limit
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthInertialLimit s) :
    5 * kh.coefficient = -4 := by
  simpa [ThirdOrderKarmanHowarthInertialLimit.toRadialBalance] using
    coefficient_balance_from_karman_howarth_radial_balance s
      kh.toRadialBalance

/-- The source-facing radial flux balance gives the normalized coefficient
equation after its mean-dissipation term is substituted, residuals are removed,
and the nonzero radial scale is cancelled. -/
theorem coefficient_balance_from_karman_howarth_flux_balance
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
    5 * kh.coefficient = -4 := by
  simpa [ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary] using
    kh.toFluidFluxBoundary.coefficient_balance

/-- The coefficient in the K41 four-fifths law is forced by the typed
Kármán-Howarth radial-balance normalization. -/
theorem four_fifths_coefficient_from_karman_howarth_balance
    (s : TurbulenceSetup)
    (balance : ThirdOrderKarmanHowarthBalance s) :
    balance.coefficient = -(4 : ℝ) / 5 := by
  have h := balance.coefficient_balance
  linarith

/-- The coefficient in the K41 four-fifths law is forced after Lean cancels the
nonzero radial Karman-Howarth scale. -/
theorem four_fifths_coefficient_from_karman_howarth_radial_balance
    (s : TurbulenceSetup)
    (radial : ThirdOrderKarmanHowarthRadialBalance s) :
    radial.coefficient = -(4 : ℝ) / 5 := by
  simpa [ThirdOrderKarmanHowarthRadialBalance.toBalance] using
    four_fifths_coefficient_from_karman_howarth_balance s radial.toBalance

/-- The coefficient in the K41 four-fifths law is forced by the inertial-limit
Karman-Howarth residual ledger. -/
theorem four_fifths_coefficient_from_karman_howarth_inertial_limit
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthInertialLimit s) :
    kh.coefficient = -(4 : ℝ) / 5 := by
  simpa [ThirdOrderKarmanHowarthInertialLimit.toRadialBalance] using
    four_fifths_coefficient_from_karman_howarth_radial_balance s
      kh.toRadialBalance

/-- The coefficient in the K41 four-fifths law is forced from the
source-facing radial flux balance. -/
theorem four_fifths_coefficient_from_karman_howarth_flux_balance
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
    kh.coefficient = -(4 : ℝ) / 5 := by
  simpa [ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary] using
    kh.toFluidFluxBoundary.coefficient_eq_four_fifths

/-- The third-order K41 four-fifths law follows from the typed inertial-range
balance plus the algebraic coefficient extraction above.  The Kármán-Howarth
balance remains the source boundary; the coefficient rewrite is local Lean
content. -/
theorem third_order_four_fifths_law_from_karman_howarth_balance
    (s : TurbulenceSetup)
    (balance : ThirdOrderKarmanHowarthBalance s) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          |s.structureFunction 3 r x t -
            (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
            δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r| := by
  intro x t r η L hr hε h_inertial δ hδ
  have h_coefficient :=
    four_fifths_coefficient_from_karman_howarth_balance s balance
  obtain ⟨ν_max, hν_max, hν⟩ :=
    balance.third_order_similarity x t r η L hr hε h_inertial δ hδ
  use ν_max, hν_max
  intro ν hν_pos hν_small
  specialize hν ν hν_pos hν_small
  simpa [h_coefficient] using hν

/-- The third-order K41 four-fifths law follows from the radial
Karman-Howarth source boundary once Lean cancels the nonzero radial scale and
extracts the coefficient. -/
theorem third_order_four_fifths_law_from_karman_howarth_radial_balance
    (s : TurbulenceSetup)
    (radial : ThirdOrderKarmanHowarthRadialBalance s) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          |s.structureFunction 3 r x t -
            (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
            δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r| := by
  simpa [ThirdOrderKarmanHowarthRadialBalance.toBalance] using
    third_order_four_fifths_law_from_karman_howarth_balance s radial.toBalance

/-- The K41 four-fifths law follows from the inertial-limit residual ledger
once the residuals are removed and the nonzero radial scale is cancelled. -/
theorem third_order_four_fifths_law_from_karman_howarth_inertial_limit
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthInertialLimit s) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          |s.structureFunction 3 r x t -
            (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
            δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r| := by
  simpa [ThirdOrderKarmanHowarthInertialLimit.toRadialBalance] using
    third_order_four_fifths_law_from_karman_howarth_radial_balance
      s kh.toRadialBalance

/-- The K41 four-fifths law follows from the source-facing radial flux balance
once the mean-dissipation normalization, residual removals, and radial-scale
cancellation are made explicit. -/
theorem third_order_four_fifths_law_from_karman_howarth_flux_balance
    (s : TurbulenceSetup)
    (kh : ThirdOrderKarmanHowarthFluxBalance s) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∀ (δ : ℝ), δ > 0 →
      ∃ (ν_max : ℝ), ν_max > 0 ∧
        ∀ (ν : ℝ), 0 < ν → ν < ν_max →
          |s.structureFunction 3 r x t -
            (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
            δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r| := by
  intro x t r η L hr hε h_inertial δ hδ
  have h_coefficient :=
    four_fifths_coefficient_from_karman_howarth_flux_balance s kh
  obtain ⟨ν_max, hν_max, hν⟩ :=
    kh.third_order_similarity x t r η L hr hε h_inertial δ hδ
  use ν_max, hν_max
  intro ν hν_pos hν_small
  specialize hν ν hν_pos hν_small
  simpa [h_coefficient] using hν

/-- Second-order structure function satisfies 2/3 law.

    Derivation: From the general scaling law Sₙ(r) ~ Cₙ(εr)^{ζₙ}
    applied at n = 2, with the exact result ζ₂ = 2/3. -/
theorem second_order_two_thirds_law (s : TurbulenceSetup) :
  ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
    r > 0 → s.dissipationRate x t > 0 → inInertialRange r η L →
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |structureFunction2 s.v r x t - C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3)| <
              δ * C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3) := by
  intro x t r η L hr hε h_inertial
  -- Apply general scaling law for n = 2
  have h_scaling := s.structure_function_scaling 2 x t r η L hr hε h_inertial
  obtain ⟨C, hC_pos, hC⟩ := h_scaling
  use C, hC_pos
  intro δ hδ
  obtain ⟨ν_max, hν_max, hν⟩ := hC δ hδ
  use ν_max, hν_max
  intro ν hν_pos hν_small
  -- Use exact_second_order and consistency
  have h_exp := s.exact_second_order
  have h_cons := s.structure_function_2_consistency r x t
  rw [h_exp] at hν
  rw [← h_cons]
  exact hν ν hν_pos hν_small

/-- Main Lean-visible derivation for the Kolmogorov 1941 K41 benchmark.

The theorem names the dimensional-similarity inputs for the second-order
structure function and one-dimensional energy spectrum, then composes them with
the inertial-range scaling setup to expose the two-thirds structure-function
law and the five-thirds spectrum exponent result in one reader-facing object. -/
theorem kolmogorov1941MainDerivation
    (s : TurbulenceSetup)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    {secondDissipationPower secondSeparationPower : ℝ}
    (h_second_dim :
      dimensionMatches
        (dissipationLengthMonomialDimension
          secondDissipationPower secondSeparationPower)
        velocitySquaredDimension)
    {spectrumDissipationPower spectrumWavenumberPower : ℝ}
    (h_spectrum_dim :
      dimensionMatches
        (dissipationWavenumberMonomialDimension
          spectrumDissipationPower spectrumWavenumberPower)
        energySpectrumDimension) :
    (secondDissipationPower = (2 : ℝ) / 3 ∧
      secondSeparationPower = (2 : ℝ) / 3) ∧
      (spectrumDissipationPower = (2 : ℝ) / 3 ∧
        spectrumWavenumberPower = -(5 : ℝ) / 3) ∧
      ∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3)| <
                δ * C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3) := by
  have secondOrderDimensionalPowers :=
    k41_second_order_dimensional_exponents_unique h_second_dim
  have spectrumDimensionalPowers :=
    k41_energy_spectrum_dimensional_exponents_unique h_spectrum_dim
  have inertialRangeScaling :=
    second_order_two_thirds_law s x t r η L hr hε h_inertial
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    inertialRangeScaling⟩

/-- Main derivation variant that keeps the K41 similarity exponents free until
Lean solves the dimension equations.

Compared with `kolmogorov1941MainDerivation`, this active paper-facing theorem
does not require a setup field asserting `ζ₂ = 2/3` or a spectrum law already
written with exponent `-5/3`.  The source boundary is the weaker similarity
ansatz with unknown powers; the exponent values are derived by the dimensional
theorems above. -/
theorem kolmogorov1941MainDerivationFromDimensionalSimilarity
    (s : TurbulenceSetup)
    (secondLaw : SecondOrderDimensionalScalingLaw s)
    (spectrumLaw : EnergySpectrumDimensionalScalingLaw s)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    (k k_η k_L : ℝ)
    (hk : k > 0)
    (hk_η : k > 10 * k_η)
    (hk_L : k_L > 10 * k) :
    (secondLaw.dissipationPower = (2 : ℝ) / 3 ∧
      secondLaw.separationPower = (2 : ℝ) / 3) ∧
      (spectrumLaw.dissipationPower = (2 : ℝ) / 3 ∧
        spectrumLaw.wavenumberPower = -(5 : ℝ) / 3) ∧
      (∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)| <
                δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)| <
              δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)) := by
  have secondOrderDimensionalPowers :=
    k41_second_order_dimensional_exponents_unique secondLaw.dimension_match
  have spectrumDimensionalPowers :=
    k41_energy_spectrum_dimensional_exponents_unique spectrumLaw.dimension_match
  have secondOrderScaling :=
    second_order_two_thirds_law_from_dimensional_similarity
      s secondLaw x t r η L hr hε h_inertial
  have spectrumScaling :=
    energy_spectrum_five_thirds_law_from_dimensional_similarity
      s spectrumLaw x t k k_η k_L hk hε hk_η hk_L
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    secondOrderScaling, spectrumScaling⟩

/-- Active K41 reader-facing derivation with the dimensional exponent
computations and the four-fifths coefficient algebra both visible.

The theorem still treats inertial-range similarity and the Kármán-Howarth
balance as source boundaries.  What is local content is the arithmetic solving:
dimension equations force `2/3` and `-5/3`, while the radial balance
normalization forces the four-fifths coefficient. -/
theorem kolmogorov1941MainDerivationWithFourFifthsBalance
    (s : TurbulenceSetup)
    (secondLaw : SecondOrderDimensionalScalingLaw s)
    (spectrumLaw : EnergySpectrumDimensionalScalingLaw s)
    (fourFifthsBalance : ThirdOrderKarmanHowarthBalance s)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    (k k_η k_L : ℝ)
    (hk : k > 0)
    (hk_η : k > 10 * k_η)
    (hk_L : k_L > 10 * k) :
    (secondLaw.dissipationPower = (2 : ℝ) / 3 ∧
      secondLaw.separationPower = (2 : ℝ) / 3) ∧
      (spectrumLaw.dissipationPower = (2 : ℝ) / 3 ∧
        spectrumLaw.wavenumberPower = -(5 : ℝ) / 3) ∧
      fourFifthsBalance.coefficient = -(4 : ℝ) / 5 ∧
      (∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)| <
                δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)| <
              δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t -
              (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
              δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r|) := by
  have dimensionalDerivation :=
    kolmogorov1941MainDerivationFromDimensionalSimilarity
      s secondLaw spectrumLaw x t r η L hr hε h_inertial k k_η k_L
      hk hk_η hk_L
  rcases dimensionalDerivation with
    ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
      secondOrderScaling, spectrumScaling⟩
  have fourFifthsCoefficient :=
    four_fifths_coefficient_from_karman_howarth_balance s fourFifthsBalance
  have fourFifthsScaling :=
    third_order_four_fifths_law_from_karman_howarth_balance
      s fourFifthsBalance x t r η L hr hε h_inertial
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    fourFifthsCoefficient, secondOrderScaling, spectrumScaling,
    fourFifthsScaling⟩

/-- Active K41 reader-facing derivation with the dimensional exponent
computations and four-fifths coefficient extraction both visible from a
less-normalized radial Karman-Howarth source boundary. -/
theorem kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance
    (s : TurbulenceSetup)
    (secondLaw : SecondOrderDimensionalScalingLaw s)
    (spectrumLaw : EnergySpectrumDimensionalScalingLaw s)
    (radialBalance : ThirdOrderKarmanHowarthRadialBalance s)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    (k k_η k_L : ℝ)
    (hk : k > 0)
    (hk_η : k > 10 * k_η)
    (hk_L : k_L > 10 * k) :
    (secondLaw.dissipationPower = (2 : ℝ) / 3 ∧
      secondLaw.separationPower = (2 : ℝ) / 3) ∧
      (spectrumLaw.dissipationPower = (2 : ℝ) / 3 ∧
        spectrumLaw.wavenumberPower = -(5 : ℝ) / 3) ∧
      radialBalance.coefficient = -(4 : ℝ) / 5 ∧
      (∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)| <
                δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)| <
              δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t -
              (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
              δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r|) := by
  have dimensionalDerivation :=
    kolmogorov1941MainDerivationFromDimensionalSimilarity
      s secondLaw spectrumLaw x t r η L hr hε h_inertial k k_η k_L
      hk hk_η hk_L
  rcases dimensionalDerivation with
    ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
      secondOrderScaling, spectrumScaling⟩
  have fourFifthsCoefficient :=
    four_fifths_coefficient_from_karman_howarth_radial_balance
      s radialBalance
  have fourFifthsScaling :=
    third_order_four_fifths_law_from_karman_howarth_radial_balance
      s radialBalance x t r η L hr hε h_inertial
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    fourFifthsCoefficient, secondOrderScaling, spectrumScaling,
    fourFifthsScaling⟩

/-- Active K41 reader-facing derivation with the dimensional exponent
computations and four-fifths coefficient extraction both visible from an
explicit inertial-limit Karman-Howarth residual ledger. -/
theorem kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit
    (s : TurbulenceSetup)
    (secondLaw : SecondOrderDimensionalScalingLaw s)
    (spectrumLaw : EnergySpectrumDimensionalScalingLaw s)
    (kh : ThirdOrderKarmanHowarthInertialLimit s)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    (k k_η k_L : ℝ)
    (hk : k > 0)
    (hk_η : k > 10 * k_η)
    (hk_L : k_L > 10 * k) :
    (secondLaw.dissipationPower = (2 : ℝ) / 3 ∧
      secondLaw.separationPower = (2 : ℝ) / 3) ∧
      (spectrumLaw.dissipationPower = (2 : ℝ) / 3 ∧
        spectrumLaw.wavenumberPower = -(5 : ℝ) / 3) ∧
      kh.coefficient = -(4 : ℝ) / 5 ∧
      (∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)| <
                δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)| <
              δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t -
              (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
              δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r|) := by
  have dimensionalDerivation :=
    kolmogorov1941MainDerivationFromDimensionalSimilarity
      s secondLaw spectrumLaw x t r η L hr hε h_inertial k k_η k_L
      hk hk_η hk_L
  rcases dimensionalDerivation with
    ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
      secondOrderScaling, spectrumScaling⟩
  have fourFifthsCoefficient :=
    four_fifths_coefficient_from_karman_howarth_inertial_limit s kh
  have fourFifthsScaling :=
    third_order_four_fifths_law_from_karman_howarth_inertial_limit
      s kh x t r η L hr hε h_inertial
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    fourFifthsCoefficient, secondOrderScaling, spectrumScaling,
    fourFifthsScaling⟩

/-- Active K41 reader-facing derivation with the dimensional exponent
computations and four-fifths coefficient extraction both visible from the
source-facing Karman-Howarth radial flux balance. -/
theorem kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance
    (s : TurbulenceSetup)
    (secondLaw : SecondOrderDimensionalScalingLaw s)
    (spectrumLaw : EnergySpectrumDimensionalScalingLaw s)
    (kh : ThirdOrderKarmanHowarthFluxBalance s)
    (x : SpatialPoint) (t : ℝ) (r η L : ℝ)
    (hr : r > 0)
    (hε : s.dissipationRate x t > 0)
    (h_inertial : inInertialRange r η L)
    (k k_η k_L : ℝ)
    (hk : k > 0)
    (hk_η : k > 10 * k_η)
    (hk_L : k_L > 10 * k) :
    (secondLaw.dissipationPower = (2 : ℝ) / 3 ∧
      secondLaw.separationPower = (2 : ℝ) / 3) ∧
      (spectrumLaw.dissipationPower = (2 : ℝ) / 3 ∧
        spectrumLaw.wavenumberPower = -(5 : ℝ) / 3) ∧
      kh.coefficient = -(4 : ℝ) / 5 ∧
      (∃ (C : ℝ), C > 0 ∧
        ∀ (δ : ℝ), δ > 0 →
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν → ν < ν_max →
              |structureFunction2 s.v r x t -
                C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)| <
                δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow r ((2 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.energySpectrum k x t -
              s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)| <
              δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                rpow k (-(5 : ℝ) / 3)) ∧
      (∀ (δ : ℝ), δ > 0 →
        ∃ (ν_max : ℝ), ν_max > 0 ∧
          ∀ (ν : ℝ), 0 < ν → ν < ν_max →
            |s.structureFunction 3 r x t -
              (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
              δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r|) := by
  have dimensionalDerivation :=
    kolmogorov1941MainDerivationFromDimensionalSimilarity
      s secondLaw spectrumLaw x t r η L hr hε h_inertial k k_η k_L
      hk hk_η hk_L
  rcases dimensionalDerivation with
    ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
      secondOrderScaling, spectrumScaling⟩
  have fourFifthsCoefficient :=
    four_fifths_coefficient_from_karman_howarth_flux_balance s kh
  have fourFifthsScaling :=
    third_order_four_fifths_law_from_karman_howarth_flux_balance
      s kh x t r η L hr hε h_inertial
  exact ⟨secondOrderDimensionalPowers, spectrumDimensionalPowers,
    fourFifthsCoefficient, secondOrderScaling, spectrumScaling,
    fourFifthsScaling⟩

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId := mkPaperId "paper.kolmogorov.1941.local_structure"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Kolmogorov1941LocalStructure" }
    title :=
      "The local structure of turbulence in incompressible viscous fluid for very large Reynolds numbers"
    authors := ["A. N. Kolmogorov"]
    year := 1941
    summary :=
      "Benchmark source for K41 inertial-range scaling, dimensional exponent constraints, and the two-thirds structure-function law." }

def dimensionalLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "dimensional similarity argument"
    "The Lean substrate proves the exponent constraints forced by assigning length-time dimensions to dissipation, separation, and wavenumber monomials."

def inertialRangeLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "inertial-range structure functions"
    "The source K41 scaling law is represented as typed inertial-range and structure-function data; the full statistical construction remains a reconstruction gap."

def dimensionalSupport : SupportHeader :=
  { id := mkSupportId "support.kolmogorov_1941.dimensional_similarity"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some dimensionalLocator
    frameworks :=
      [ mkAdhocFrameworkId
          "framework.fluid.turbulence.k41"
          "K41 turbulence is not yet a canonical framework id, but this paper benchmark needs a traceable fluid-mechanics framework tag."
          "Kolmogorov1941LocalStructure" ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .emergenceEffective ]
    summary :=
      "Dimensional analysis fixes the K41 powers once the candidate monomial and target dimensions are supplied." }

def inertialRangeSupport : SupportHeader :=
  { id := mkSupportId "support.kolmogorov_1941.inertial_range_statistics"
    origin := SupportOrigin.sourcePremise
    status := SupportStatus.provisional
    source := some inertialRangeLocator
    frameworks :=
      [ mkAdhocFrameworkId
          "framework.fluid.turbulence.k41"
          "K41 turbulence is not yet a canonical framework id, but this paper benchmark needs a traceable fluid-mechanics framework tag."
          "Kolmogorov1941LocalStructure" ]
    paradigms :=
      [ mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .thermodynamicLimit ]
    summary :=
      "The incompressible high-Reynolds-number limit, ensemble statistics, inertial-range separation, and universality assumptions are exposed as typed setup fields rather than derived here." }

def secondOrderDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.second_order_dimensional_exponents"
        "The K41 second-order dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A second-order structure-function monomial in dissipation and separation has powers 2/3 and 2/3." }

def thirdOrderDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.third_order_dimensional_exponents"
        "The K41 third-order dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A third-order longitudinal structure-function monomial in dissipation and separation has linear powers." }

def spectrumDimensionalHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.energy_spectrum_dimensional_exponents"
        "The K41 energy-spectrum dimensional exponent result is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := dimensionalLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := dimensionalSupport.paradigms
    supports := [dimensionalSupport.id]
    summary :=
      "A one-dimensional energy-spectrum monomial in dissipation and wavenumber has powers 2/3 and -5/3." }

def twoThirdsHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.second_order_two_thirds_law"
        "The K41 second-order two-thirds law is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := inertialRangeLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := inertialRangeSupport.paradigms
    supports := [dimensionalSupport.id, inertialRangeSupport.id]
    dependencies := [secondOrderDimensionalHeader.id]
    summary :=
      "Given an inertial-range similarity law with dimension-matched powers, the second-order structure function obeys 2/3 scaling." }

def fourFifthsHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.kolmogorov_1941.third_order_four_fifths_law"
        "The K41 third-order four-fifths law is paper-specific and not yet canonical."
        "Kolmogorov1941LocalStructure"
    paper := paperId
    source := inertialRangeLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [dimensionalSupport.frameworks.headD (mkFrameworkId "framework.fluid.turbulence.k41")]
    paradigms := inertialRangeSupport.paradigms
    supports := [dimensionalSupport.id, inertialRangeSupport.id]
    dependencies := [thirdOrderDimensionalHeader.id]
    summary :=
      "Given the typed Karman-Howarth inertial-range balance, Lean solves the radial normalization coefficient as -4/5 and rewrites the third-order law." }

def secondOrderDimensionalClaim :
    FormalClaim
      (∀ {dissipationPower separationPower : ℝ},
        dimensionMatches
          (dissipationLengthMonomialDimension dissipationPower separationPower)
          velocitySquaredDimension ->
        dissipationPower = (2 : ℝ) / 3 ∧
          separationPower = (2 : ℝ) / 3) :=
  { header := secondOrderDimensionalHeader
    statementAnchor :=
      ⟨`PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
        by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def thirdOrderDimensionalClaim :
    FormalClaim
      (∀ {dissipationPower separationPower : ℝ},
        dimensionMatches
          (dissipationLengthMonomialDimension dissipationPower separationPower)
          velocityCubedDimension ->
        dissipationPower = 1 ∧ separationPower = 1) :=
  { header := thirdOrderDimensionalHeader
    statementAnchor :=
      ⟨`PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique,
        by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def spectrumDimensionalClaim :
    FormalClaim
      (∀ {dissipationPower wavenumberPower : ℝ},
        dimensionMatches
          (dissipationWavenumberMonomialDimension dissipationPower wavenumberPower)
          energySpectrumDimension ->
        dissipationPower = (2 : ℝ) / 3 ∧
          wavenumberPower = -(5 : ℝ) / 3) :=
  { header := spectrumDimensionalHeader
    statementAnchor :=
      ⟨`PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
        by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def twoThirdsClaim :
    FormalClaim
      (∀ s : TurbulenceSetup,
        ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
          r > 0 -> s.dissipationRate x t > 0 -> inInertialRange r η L ->
          ∃ (C : ℝ), C > 0 ∧
            ∀ (δ : ℝ), δ > 0 ->
              ∃ (ν_max : ℝ), ν_max > 0 ∧
                ∀ (ν : ℝ), 0 < ν -> ν < ν_max ->
                  |structureFunction2 s.v r x t -
                    C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3)| <
                    δ * C * (s.dissipationRate x t * r) ^ ((2 : ℝ) / 3)) :=
  { header := twoThirdsHeader
    statementAnchor :=
      ⟨`PhysicsLogic.Turbulence.second_order_two_thirds_law, by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def claimHeaders : List ClaimHeader :=
  [ secondOrderDimensionalHeader,
    thirdOrderDimensionalHeader,
    spectrumDimensionalHeader,
    twoThirdsHeader,
    fourFifthsHeader ]

def theoremNames : List Lean.Name :=
  [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
    `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique,
    `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
    `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
    `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
    `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance,
    `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.fourFifthsResidual_zero,
    `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance,
    `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths,
    `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
    `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
    `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit,
    `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
    `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance,
    `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance,
    `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit,
    `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
    `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance,
    `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_balance,
    `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance,
    `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit,
    `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance,
    `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_balance,
    `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance,
    `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit,
    `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance,
    `PhysicsLogic.Turbulence.second_order_two_thirds_law,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationWithFourFifthsBalance,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromDimensionalSimilarity,
    `PhysicsLogic.Turbulence.kolmogorov1941MainDerivation ]

def dimensionalAnalysisFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique
    source := paperId
    paperLocation := "K41 dimensional similarity argument"
    paperHypotheses :=
      [ { description := "Candidate structure-function and spectrum laws are monomials in dissipation, scale separation, or wavenumber."
          leanParameter := `PhysicsLogic.FluidMechanics.dissipationLengthMonomialDimension
          paperLocation := "Dimensional similarity setup"
          support := some dimensionalSupport.id },
        { description := "Velocity increments and one-dimensional energy spectra are compared by length-time dimensions."
          leanParameter := `PhysicsLogic.FluidMechanics.dimensionMatches
          paperLocation := "Dimensional similarity setup"
          support := some dimensionalSupport.id } ]
    paperGaps :=
      [ { description := "Dimensional analysis determines exponents but not universal amplitudes or the statistical existence of an inertial range."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique
          paperLocation := "Dimensional similarity conclusion"
          closedBy :=
            some
              `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique } ]
    associatedMisconceptions := []
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique
          kind := SiblingKind.corollary } ] }

def twoThirdsFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity
    source := paperId
    paperLocation := "K41 inertial-range second-order structure function"
    paperHypotheses :=
      [ { description := "The turbulent velocity field and dissipation-rate field are supplied as setup data."
          leanParameter := `PhysicsLogic.Turbulence.TurbulenceSetup.v
          paperLocation := "Turbulence setup"
          support := some inertialRangeSupport.id },
        { description := "The second-order similarity powers are part of the source scaling ansatz, not fixed in advance."
          leanParameter :=
            `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match
          paperLocation := "Dimensional similarity setup"
          support := some dimensionalSupport.id },
        { description := "The inertial-range second-order similarity law is supplied with free powers."
          leanParameter :=
            `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law
          paperLocation := "Inertial-range scaling law"
          support := some inertialRangeSupport.id } ]
    paperGaps :=
      [ { description := "The setup assumes the statistical construction of structure functions and the existence of an inertial-range similarity law."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law
          paperLocation := "Inertial-range scaling law"
          closedBy := none },
        { description := "The Karman-Howarth balance and regularity input for the third-order law is source-boundary content; Lean only solves the exposed coefficient equation."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.third_order_similarity
          paperLocation := "Third-order four-fifths-law boundary"
          closedBy := none } ]
    associatedMisconceptions := []
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique
          kind := SiblingKind.corollary },
        { theoremName := `PhysicsLogic.Turbulence.second_order_two_thirds_law
          kind := SiblingKind.corollary } ] }

def fourFifthsFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance
    source := paperId
    paperLocation := "K41 third-order four-fifths law"
    paperHypotheses :=
      [ { description := "The shared fluid-domain radial balance and inertial-limit records expose the Karman-Howarth residual law used by the paper-local coefficient extraction."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit
          paperLocation := "Karman-Howarth fluid-domain residual boundary"
          support := some inertialRangeSupport.id },
        { description := "The selected radius is inside the domain-level inertial window where the four-fifths residual vanishes."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window
          paperLocation := "Karman-Howarth inertial-range window"
          support := some inertialRangeSupport.id },
        { description := "The domain-level four-fifths residual is identified with the paper-local coefficient balance at the selected radius."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance
          paperLocation := "Karman-Howarth coefficient normalization"
          support := some inertialRangeSupport.id },
        { description := "The Karman-Howarth radial flux balance supplies a nonzero radial scale before normalization."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero
          paperLocation := "Karman-Howarth inertial-range balance"
          support := some inertialRangeSupport.id },
        { description := "The Navier-Stokes/Karman-Howarth radial flux identity is exposed before the mean-dissipation term is normalized."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance
          paperLocation := "Karman-Howarth radial flux balance"
          support := some inertialRangeSupport.id },
        { description := "The mean-dissipation contribution is normalized to the three-dimensional `-4 ε r` radial term."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation
          paperLocation := "Karman-Howarth dissipation normalization"
          support := some inertialRangeSupport.id },
        { description := "The paper limit supplies the vanishing residual equations used to recover the radial coefficient balance."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero
          paperLocation := "Karman-Howarth inertial-range balance"
          support := some inertialRangeSupport.id },
        { description := "The third-order longitudinal similarity law is supplied before the coefficient is solved."
          leanParameter :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity
          paperLocation := "Third-order longitudinal structure function"
          support := some inertialRangeSupport.id } ]
    paperGaps :=
      [ { description := "The Navier-Stokes/Karman-Howarth derivation of the radial flux balance is still source-boundary content."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance
          paperLocation := "Karman-Howarth derivation boundary"
          closedBy := none },
        { description := "The normalization of the mean-dissipation flux to the `-4` radial term is still a source-boundary input."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation
          paperLocation := "Karman-Howarth dissipation normalization"
          closedBy := none },
        { description := "The inertial-limit vanishing of anisotropy/inhomogeneity, viscosity, forcing, and integration-constant residuals is not derived here."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero
          paperLocation := "Karman-Howarth derivation boundary"
          closedBy := none } ]
    associatedMisconceptions := []
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique
          kind := SiblingKind.corollary } ] }

/-- Reader-reconstruction status for the Kolmogorov turbulence benchmark.

The K41 dimensional exponent computations are now theorem-bearing in the
FluidMechanics substrate and exposed here.  The active derivation keeps the
second-order structure-function and one-dimensional spectrum exponents free in
the source similarity laws, solves the dimension equations in Lean, and also
solves the four-fifths coefficient by deriving the inertial radial balance from
a Karman-Howarth radial flux equation, substituting the mean-dissipation
normalization, removing explicitly named residuals, and then cancelling a
nonzero radial scale.  The incompressible-turbulence construction, statistical
existence of the similarity laws, Karman-Howarth flux-balance derivation,
mean-dissipation normalization, and residual-vanishing limits are still source
boundaries. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance
    status := ReaderReconstructionStatus.partiallyReconstructible
    argumentChain :=
      [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
        `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique,
        `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
        `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match,
        `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law,
        `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
        `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.dimension_match,
        `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law,
        `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance,
        `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero,
        `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance,
        `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.coefficient_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.third_order_similarity,
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.fourFifthsResidual_zero,
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance,
        `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance,
        `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit,
        `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths,
        `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance,
        `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit,
        `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance,
        `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance,
        `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit,
        `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance ]
    argumentLedger :=
      [ { step := `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique
          kind := .theorem
          produces :=
            [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique ]
          supports := [dimensionalSupport.id] },
        { step := `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique
          kind := .theorem
          produces :=
            [ `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique ]
          supports := [dimensionalSupport.id] },
        { step := `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique
          kind := .theorem
          produces :=
            [ `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique ]
          supports := [dimensionalSupport.id] },
        { step := `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match ]
          supports := [dimensionalSupport.id] },
        { step := `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match ]
          produces := [ `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.dimension_match,
              `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ]
          produces :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity ] },
        { step := `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.dimension_match
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.dimension_match ]
          supports := [dimensionalSupport.id] },
        { step := `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.dimension_match ]
          produces :=
            [ `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.dimension_match,
              `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ]
          produces :=
            [ `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity ] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary ] },
        { step :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation ]
          produces :=
            [ `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit ] },
        { step :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.fourFifthsResidual_zero,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit ] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance ] },
        { step :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit ] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero
          kind := .hypothesis
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ]
          supports := [inertialRangeSupport.id] },
        { step :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.coefficient_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance ] },
        { step := `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity
          kind := .hypothesis
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id] },
        { step := `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance
          kind := .bridge
          dependsOn :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.coefficient_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance ] },
        { step :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ]
          produces :=
            [ `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ] },
        { step :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ]
          produces :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance ]
          produces :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit ] },
        { step :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit ] },
        { step :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance ]
          produces :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance
          kind := .theorem
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
          produces :=
            [ `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance ]
          supports := [inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance ] },
        { step :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance
          kind := .derivation
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance ] },
        { step :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit
          kind := .derivation
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit ]
          produces :=
            [ `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit ] },
        { step := `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance
          kind := .derivation
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance ]
          produces :=
            [ `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          closes :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance ] } ]
    mainConclusionTheorem :=
      some `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance
    derivationTheorems :=
      [ `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationWithFourFifthsBalance,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromDimensionalSimilarity,
        `PhysicsLogic.Turbulence.kolmogorov1941MainDerivation ]
    contentBoundaries :=
      [ { item := `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique
          kind := .derivedInLean
          supports := [dimensionalSupport.id] },
        { item := `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique
          kind := .derivedInLean
          supports := [dimensionalSupport.id] },
        { item := `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique ]
          supports := [dimensionalSupport.id] },
        { item := `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law
          kind := .physicsAssumption
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ] },
        { item := `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law
          kind := .physicsAssumption
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero ] },
        { item := `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ] },
        { item := `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity
          kind := .sourceBoundary
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law ] },
        { item :=
            `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary ] },
        { item :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.inertial_radial_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toInertialLimit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance ] },
        { item :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_flux_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit ] },
        { item :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit ] },
        { item :=
            `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ] },
        { item :=
            `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.FluidMechanics.KarmanHowarthFluxBalanceBoundary.coefficient_eq_four_fifths ] },
        { item :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.toRadialBalance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.radial_balance_from_karman_howarth_inertial_limit ] },
        { item :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_inertial_limit,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.coefficient_balance_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.toBalance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_radial_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.coefficient_balance ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.coefficient_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_balance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_balance,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.third_order_similarity ]
          supports := [inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthBalance.third_order_similarity ] },
        { item :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromDimensionalSimilarity
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity ] },
        { item := `PhysicsLogic.Turbulence.kolmogorov1941MainDerivation
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.second_order_two_thirds_law ] },
        { item :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationWithFourFifthsBalance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthFluxBalance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ] },
        { item :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromKarmanHowarthInertialLimit
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_inertial_limit ] },
        { item :=
            `PhysicsLogic.Turbulence.kolmogorov1941MainDerivationFromRadialKarmanHowarthBalance
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance ] } ]
    theoremInventory := theoremNames
    blockingGaps :=
      [ `PhysicsLogic.Turbulence.TurbulenceSetup.structureFunction,
        `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law,
        `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance,
        `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
    blockingGapCaptures :=
      [ .theoremBoundary
          `PhysicsLogic.Turbulence.TurbulenceSetup.structureFunction,
        .theoremBoundary
          `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law,
        .theoremBoundary
          `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidRadialBalance,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluidInertialLimit,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.selectedRadius_in_window,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.fluid_fourFifthsResidual_eq_coefficient_balance,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.radialDissipationScale_ne_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.navierStokes_radial_flux_balance,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.meanDissipationFlux_eq_radialDissipation,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.anisotropyInhomogeneityResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.viscousResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.forcingResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.integrationConstant_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.radialDissipationScale_ne_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.inertial_radial_balance,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.anisotropyInhomogeneityResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.viscousResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.forcingResidual_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.integrationConstant_eq_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthInertialLimit.third_order_similarity,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radialDissipationScale_ne_zero,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.radial_balance,
        .theoremBoundary
          `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthRadialBalance.third_order_similarity ]
    requiredLedgers :=
      [ `PhysicsLogic.Turbulence.Meta.dimensionalAnalysisFaithfulnessLedger,
        `PhysicsLogic.Turbulence.Meta.twoThirdsFaithfulnessLedger,
        `PhysicsLogic.Turbulence.Meta.fourFifthsFaithfulnessLedger ] }

end Meta

end PhysicsLogic.Turbulence
