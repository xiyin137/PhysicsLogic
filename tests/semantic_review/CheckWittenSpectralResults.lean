import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
open PhysicsLogic.Framework.SupersymmetricOperator

variable {L H : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H]
variable {spectrum : PairedSpectralData L}

example : ∀ (d : SpectralOperatorData spectrum H), d.RepresentsSpectrumAt →
    ∀ beta : Real, spectrum.HeatTraceDefinedAt beta → spectrum.supertrace beta ≠ 0 →
      ∃ s : d.domain, d.operators.energyData.NonvacuousUnbrokenChargeVacuumAt s :=
  SpectralOperatorData.a_nonzero_convergent_supertrace_supplies_an_actual_normalizable_vacuum

example : ∀ (d : SpectralOperatorData spectrum H), d.RepresentsSpectrumAt ↔
    (∀ l, 0 < spectrum.pairEnergy l) ∧
    (d.operators.charge.IsSymmetric ∧ d.operators.grading.IsSymmetric ∧
      d.operators.grading * d.operators.grading = 1 ∧
      d.operators.grading * d.operators.charge = -(d.operators.charge * d.operators.grading)) ∧
    (∀ l, (d.state l : H) = d.basis l) ∧
    (∀ l, d.operators.charge (d.operators.charge (d.state l)) =
      (spectrum.energy l : Complex) • d.state l) ∧
    (∀ l, d.operators.grading (d.state l) = (spectrum.parity l : Complex) • d.state l) :=
  SpectralOperatorData.represents_spectrum_iff_explicit_basis_and_operators

example : ∀ (d : SpectralOperatorData spectrum H), d.RepresentsSpectrumAt →
    ∀ l : L, d.operators.NonvacuousPositivePairAt (spectrum.pairEnergy l) (d.state (.inr (.inl l))) :=
  SpectralOperatorData.a_represented_positive_level_realizes_an_actual_supersymmetric_pair

example : ∀ (d : PairedSpectralData L) (b : Real), d.HeatTraceDefinedAt b →
    d.supertrace b = (d.index : Real) :=
  PairedSpectralData.regulated_supertrace_is_the_unnormalized_integer_index

example : ∀ (d : PairedSpectralData L) (b c : Real), d.HeatTraceDefinedAt b →
    d.HeatTraceDefinedAt c → d.supertrace b = d.supertrace c :=
  PairedSpectralData.the_regulated_supertrace_is_beta_independent_on_its_convergence_domain

example : ∀ d : PairedSpectralData L, d.AllPositiveBetaTracesDefinedAt → d.BetaIndependentRegularizationAt :=
  PairedSpectralData.all_positive_beta_convergence_supplies_beta_independent_regularization

example [Infinite L] : ∀ d : PairedSpectralData L,
    (∀ l, d.parity (.inr (.inl l)) + d.parity (.inr (.inr l)) = 0) ∧ ¬Summable d.parity :=
  fun d => d.infinitely_many_parity_pairs_do_not_define_an_unregulated_trace

open SpectralTraceCountermodels
example : ∀ b : Real, logarithmicTower.HeatTraceDefinedAt b ↔ 1 < b :=
  logarithmic_tower_heat_trace_exists_exactly_above_beta_one
example : logarithmicTower.PositivePairsAt ∧ logarithmicTower.FiniteEnergySublevelsAt ∧
    logarithmicTower.index = 1 ∧ ¬logarithmicTower.HeatTraceDefinedAt 1 :=
  finite_energy_sublevels_and_positive_pairing_do_not_supply_every_heat_trace
example : oneVacuumAndOnePair.supertrace (Real.log 2) = 1 ∧
    oneVacuumAndOnePair.supertrace (2 * Real.log 2) = 1 ∧
    oneVacuumAndOnePair.normalizedThermalParity (Real.log 2) = 1 / 2 ∧
    oneVacuumAndOnePair.normalizedThermalParity (2 * Real.log 2) = 2 / 3 :=
  a_normalized_thermal_parity_expectation_is_not_the_regulated_index

example : ZeroIndexBrokenAlternative 0 0 ∧
    ∃ n, n ≠ 0 ∧ ZeroIndexUnbrokenAlternative n n := zero_index_is_logically_inconclusive

open GroundAttainmentCountermodels
example : accumulatingPairs.AlgebraAt ∧
    (∀ s : State, NormalizedAt s → 0 < accumulatingPairs.energyData.energy s) ∧
    (∀ e : Real, 0 < e → ∃ s : State, NormalizedAt s ∧
      0 < accumulatingPairs.energyData.energy s ∧ accumulatingPairs.energyData.energy s < e) ∧
    ¬∃ e : Real, accumulatingPairs.energyData.AttainedGroundEnergyAt e :=
  actual_supersymmetry_and_zero_lower_bound_do_not_supply_an_attained_ground_state

variable {C S : Type} [Fintype C] [NormedAddCommGroup S] [InnerProductSpace Complex S]
example : ∀ (d : ChargeEnergyData C S) (s : S), d.NonvacuousUnbrokenChargeVacuumAt s ↔
    0 < d.normalization ∧ (∀ c, (d.charge c).IsSymmetric) ∧ ‖s‖ = 1 ∧ ∀ c, d.charge c s = 0 :=
  ChargeEnergyData.nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel

variable {V R M P : Type} [NormedAddCommGroup P] [InnerProductSpace Complex P]
example : ∀ (system : IndexSystem V R Real) (regime : R)
    (full : JointEnergyMomentumData M P) (spectrum : PairedSpectralData L)
    (reduced : SpectralOperatorData spectrum H) (sector : RestSectorData full reduced)
    (family : NOneRestChargeFamily reduced.domain),
    full.RepresentsJointSpectrumAt → full.RelativisticSpectralBoundAt →
    sector.RepresentsRestSectorAt → sector.rotation.SpinCoverAt →
    sector.FourChargeSourceSpectrumAt family → ∀ beta : Real,
    system.SelectedRegulatedSpectralIndexAt regime spectrum beta → spectrum.HeatTraceDefinedAt beta →
    system.SelectedPhysicalGroundEnergyInfimumAt regime full → system.index regime ≠ 0 →
      system.IndexRealizedAt regime ∧
      (∃ s : reduced.domain, sector.FourChargePhysicalVacuumAt family s) ∧
      system.groundStateEnergy regime = system.zeroEnergy ∧
      (system.finiteVolumeVacuumEnergyModel regime).NonvacuousUnbrokenZeroEnergyVacuumAt :=
  IndexSystem.four_charge_source_index_establishes_a_full_supersymmetric_vacuum
