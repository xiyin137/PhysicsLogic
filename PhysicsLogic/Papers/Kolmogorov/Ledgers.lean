import PhysicsLogic.Papers.Kolmogorov.Supports
import PhysicsLogic.Papers.Kolmogorov.Logic

/-!
# Kolmogorov 1941 Ledgers

Faithfulness ledgers and reader-reconstruction metadata for the K41 benchmark.
-/

set_option autoImplicit false

namespace PhysicsLogic.Turbulence

open FluidMechanics Real Filter

namespace Meta

open PhysicsLogic.PaperLogic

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

def theoremNames : List Lean.Name :=
  [ `PhysicsLogic.Turbulence.KolmogorovPaperArgument,
    `PhysicsLogic.Turbulence.kolmogorovPaperArgument,
    `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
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
    benchmark := `PhysicsLogic.Turbulence.kolmogorovPaperArgument
    status := ReaderReconstructionStatus.partiallyReconstructible
    argumentChain :=
      [ `PhysicsLogic.Turbulence.KolmogorovPaperArgument,
        `PhysicsLogic.Turbulence.kolmogorovPaperArgument,
        `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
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
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_radial_balance ] },
        { item := `PhysicsLogic.Turbulence.kolmogorovPaperArgument
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Turbulence.KolmogorovPaperArgument,
              `PhysicsLogic.Turbulence.k41_second_order_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.k41_third_order_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.k41_energy_spectrum_dimensional_exponents_unique,
              `PhysicsLogic.Turbulence.second_order_two_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.energy_spectrum_five_thirds_law_from_dimensional_similarity,
              `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.toFluidFluxBoundary,
              `PhysicsLogic.Turbulence.inertial_radial_balance_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.four_fifths_coefficient_from_karman_howarth_flux_balance,
              `PhysicsLogic.Turbulence.third_order_four_fifths_law_from_karman_howarth_flux_balance ]
          supports := [dimensionalSupport.id, inertialRangeSupport.id]
          captures :=
            [ .theoremBoundary
                `PhysicsLogic.Turbulence.SecondOrderDimensionalScalingLaw.scaling_law,
              .theoremBoundary
                `PhysicsLogic.Turbulence.EnergySpectrumDimensionalScalingLaw.scaling_law,
              .theoremBoundary
                `PhysicsLogic.Turbulence.ThirdOrderKarmanHowarthFluxBalance.third_order_similarity ] } ]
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
