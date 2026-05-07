import PhysicsLogic.Papers.Kolmogorov.SourceBoundaries

/-!
# Kolmogorov 1941 Logic

Proof-bearing K41 dimensional-analysis and Karman-Howarth argument composition.
-/

set_option autoImplicit false

namespace PhysicsLogic.Turbulence

open FluidMechanics Real Filter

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

/-- Compact reader-facing spine of the K41 argument.

The detailed reader reconstruction in `Kolmogorov.Ledgers` keeps the full
audit ledger.  This record is the short paper argument: dimensional analysis
fixes the second-order and spectrum exponents, source inertial-range laws feed
those exponent results, the Karman-Howarth flux boundary is normalized to the
four-fifths coefficient, and the active main theorem composes those steps. -/
structure KolmogorovPaperArgument where
  secondOrderDimensionalExponents :
    ∀ {dissipationPower separationPower : ℝ},
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocitySquaredDimension ->
      dissipationPower = (2 : ℝ) / 3 ∧
        separationPower = (2 : ℝ) / 3
  thirdOrderDimensionalExponents :
    ∀ {dissipationPower separationPower : ℝ},
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocityCubedDimension ->
      dissipationPower = 1 ∧ separationPower = 1
  spectrumDimensionalExponents :
    ∀ {dissipationPower wavenumberPower : ℝ},
      dimensionMatches
        (dissipationWavenumberMonomialDimension dissipationPower wavenumberPower)
        energySpectrumDimension ->
      dissipationPower = (2 : ℝ) / 3 ∧
        wavenumberPower = -(5 : ℝ) / 3
  secondOrderLawFromSimilarity :
    ∀ (s : TurbulenceSetup) (_law : SecondOrderDimensionalScalingLaw s),
      ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
        r > 0 -> s.dissipationRate x t > 0 -> inInertialRange r η L ->
        ∃ (C : ℝ), C > 0 ∧
          ∀ (δ : ℝ), δ > 0 ->
            ∃ (ν_max : ℝ), ν_max > 0 ∧
              ∀ (ν : ℝ), 0 < ν -> ν < ν_max ->
                |structureFunction2 s.v r x t -
                  C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                    rpow r ((2 : ℝ) / 3)| <
                  δ * C * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                    rpow r ((2 : ℝ) / 3)
  spectrumLawFromSimilarity :
    ∀ (s : TurbulenceSetup) (_law : EnergySpectrumDimensionalScalingLaw s),
      ∀ (x : SpatialPoint) (t : ℝ) (k k_η k_L : ℝ),
        k > 0 -> s.dissipationRate x t > 0 -> k > 10 * k_η -> k_L > 10 * k ->
        ∀ (δ : ℝ), δ > 0 ->
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν -> ν < ν_max ->
              |s.energySpectrum k x t -
                s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow k (-(5 : ℝ) / 3)| <
                δ * s.CK * rpow (s.dissipationRate x t) ((2 : ℝ) / 3) *
                  rpow k (-(5 : ℝ) / 3)
  fluxBoundaryToDomainBoundary :
    ∀ {s : TurbulenceSetup},
      ThirdOrderKarmanHowarthFluxBalance s ->
        KarmanHowarthFluxBalanceBoundary
  inertialRadialBalanceFromFlux :
    ∀ (s : TurbulenceSetup) (kh : ThirdOrderKarmanHowarthFluxBalance s),
      5 * kh.coefficient * kh.radialDissipationScale =
        -4 * kh.radialDissipationScale +
          kh.anisotropyInhomogeneityResidual + kh.viscousResidual +
          kh.forcingResidual + kh.integrationConstant
  fourFifthsCoefficientFromFlux :
    ∀ (s : TurbulenceSetup) (kh : ThirdOrderKarmanHowarthFluxBalance s),
      kh.coefficient = -(4 : ℝ) / 5
  fourFifthsLawFromFlux :
    ∀ (s : TurbulenceSetup) (_kh : ThirdOrderKarmanHowarthFluxBalance s),
      ∀ (x : SpatialPoint) (t : ℝ) (r η L : ℝ),
        r > 0 -> s.dissipationRate x t > 0 -> inInertialRange r η L ->
        ∀ (δ : ℝ), δ > 0 ->
          ∃ (ν_max : ℝ), ν_max > 0 ∧
            ∀ (ν : ℝ), 0 < ν -> ν < ν_max ->
              |s.structureFunction 3 r x t -
                (-(4 : ℝ) / 5) * s.dissipationRate x t * r| <
                δ * |(-(4 : ℝ) / 5) * s.dissipationRate x t * r|

noncomputable def kolmogorovPaperArgument : KolmogorovPaperArgument :=
  { secondOrderDimensionalExponents :=
      @k41_second_order_dimensional_exponents_unique
    thirdOrderDimensionalExponents :=
      @k41_third_order_dimensional_exponents_unique
    spectrumDimensionalExponents :=
      @k41_energy_spectrum_dimensional_exponents_unique
    secondOrderLawFromSimilarity :=
      second_order_two_thirds_law_from_dimensional_similarity
    spectrumLawFromSimilarity :=
      energy_spectrum_five_thirds_law_from_dimensional_similarity
    fluxBoundaryToDomainBoundary :=
      ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary
    inertialRadialBalanceFromFlux :=
      inertial_radial_balance_from_karman_howarth_flux_balance
    fourFifthsCoefficientFromFlux :=
      four_fifths_coefficient_from_karman_howarth_flux_balance
    fourFifthsLawFromFlux :=
      third_order_four_fifths_law_from_karman_howarth_flux_balance }

end PhysicsLogic.Turbulence
