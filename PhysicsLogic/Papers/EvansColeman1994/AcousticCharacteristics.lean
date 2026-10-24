import PhysicsLogic.Papers.EvansColeman1994.Similarity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Evans-Coleman Fluid Characteristics

The original gr-qc/9402041v1 author TeX identifies xi=1 with the limiting
incoming acoustic characteristic. The subsequent printed fluid equations
use U=a U^r, W=sqrt(1+U^2), and p=rho/3.

This module derives the two-by-two fluid principal block from derivatives
of the same constitutive flux functions used in Similarity.EnergyEquationAt
and Similarity.MomentumEquationAt. Columns are density and orthonormal
velocity perturbations. Metric coefficients are frozen at a spacetime
point; spherical-divergence and metric-derivative terms are lower order in
this fluid block. The pressure times volume-derivative term in the first
equation and the separate pressure gradient in the second are retained.

The determinant gives two acoustic roots and a nonzero principal amplitude.
They are distinct and lie within the radial metric null cone. The xi=1
alignment selects the incoming branch, not an arbitrary determinant zero.
These are checked reconstructions, not matrix formulas printed in the Letter.
No full gauge-coupled Einstein principal symbol, global wave solution,
regular sonic crossing, or nonlinear similarity eigenvalue is proved here.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.EvansColeman1994.AcousticCharacteristics
noncomputable section
open Similarity

structure FluidState where
  lapse : Real
  radialMetric : Real
  density : Real
  velocity : Real

def lorentz (velocity : Real) : Real := Real.sqrt (1 + velocity ^ 2)

theorem lorentz_positive (velocity : Real) : 0 < lorentz velocity :=
  Real.sqrt_pos.2 (by positivity)

theorem lorentz_squared (velocity : Real) : lorentz velocity ^ 2 = 1 + velocity ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem lorentz_derivative (velocity : Real) :
    HasDerivAt lorentz (velocity / lorentz velocity) velocity := by
  have derivative := ((hasDerivAt_id velocity).pow 2).const_add 1
  have root := derivative.sqrt (show 1 + id velocity ^ 2 ≠ 0 by dsimp; positivity)
  convert root using 1
  dsimp [lorentz]
  field_simp [(lorentz_positive velocity).ne']

namespace FluidState

def Admissible (state : FluidState) : Prop :=
  0 < state.lapse /\ 0 < state.radialMetric /\ 0 < state.density

def pressure (state : FluidState) : Real := state.density / 3
def enthalpy (state : FluidState) : Real := state.density + state.pressure

def energyContent (state : FluidState) (density velocity : Real) : Real :=
  FluidFlux.energyContent state.radialMetric density (lorentz velocity)
def volumeContent (state : FluidState) (_density velocity : Real) : Real :=
  FluidFlux.volumeContent state.radialMetric (lorentz velocity)
def momentumContent (state : FluidState) (density velocity : Real) : Real :=
  FluidFlux.momentumContent state.radialMetric density (density / 3) (lorentz velocity) velocity
def energyFlux (state : FluidState) (density velocity : Real) : Real :=
  FluidFlux.energyFlux state.lapse density velocity
def volumeFlux (state : FluidState) (_density velocity : Real) : Real :=
  FluidFlux.volumeFlux state.lapse velocity
def momentumFlux (state : FluidState) (density velocity : Real) : Real :=
  FluidFlux.momentumFlux state.lapse state.radialMetric density (density / 3) velocity
def pressureField (_state : FluidState) (density _velocity : Real) : Real := density / 3

def densityDerivative (state : FluidState) (field : Real -> Real -> Real) : Real :=
  deriv (fun density => field density state.velocity) state.density
def velocityDerivative (state : FluidState) (field : Real -> Real -> Real) : Real :=
  deriv (field state.density) state.velocity

def timeJacobian (state : FluidState) : Matrix (Fin 2) (Fin 2) Real :=
  !![state.densityDerivative state.energyContent + state.pressure * state.densityDerivative state.volumeContent,
      state.velocityDerivative state.energyContent + state.pressure * state.velocityDerivative state.volumeContent;
    state.densityDerivative state.momentumContent, state.velocityDerivative state.momentumContent]

def radialJacobian (state : FluidState) : Matrix (Fin 2) (Fin 2) Real :=
  !![state.densityDerivative state.energyFlux + state.pressure * state.densityDerivative state.volumeFlux,
      state.velocityDerivative state.energyFlux + state.pressure * state.velocityDerivative state.volumeFlux;
    state.densityDerivative state.momentumFlux +
        state.lapse * state.radialMetric * state.densityDerivative state.pressureField,
      state.velocityDerivative state.momentumFlux +
        state.lapse * state.radialMetric * state.velocityDerivative state.pressureField]

def principalSymbol (state : FluidState) (coordinateSpeed : Real) : Matrix (Fin 2) (Fin 2) Real :=
  state.radialJacobian - coordinateSpeed • state.timeJacobian

def CharacteristicAt (state : FluidState) (coordinateSpeed : Real) : Prop :=
  (state.principalSymbol coordinateSpeed).det = 0

def HasNonzeroPrincipalAmplitudeAt (state : FluidState) (coordinateSpeed : Real) : Prop :=
  ∃ amplitude : Fin 2 -> Real, amplitude ≠ 0 /\
    (state.principalSymbol coordinateSpeed).mulVec amplitude = 0

theorem characteristic_iff_a_nonzero_fluid_principal_amplitude
    (state : FluidState) (speed : Real) :
    state.CharacteristicAt speed ↔ state.HasNonzeroPrincipalAmplitudeAt speed :=
  Matrix.exists_mulVec_eq_zero_iff.symm

theorem time_jacobian_is_the_derivative_of_the_printed_fluxes (state : FluidState) :
    state.timeJacobian =
      !![state.radialMetric * lorentz state.velocity,
          state.radialMetric * state.enthalpy * state.velocity / lorentz state.velocity;
        state.radialMetric ^ 2 * (4 / 3) * lorentz state.velocity * state.velocity,
          state.radialMetric ^ 2 * state.enthalpy *
            (lorentz state.velocity + state.velocity ^ 2 / lorentz state.velocity)] := by
  have root := lorentz_derivative state.velocity
  have enthalpyDerivative : HasDerivAt (fun density : Real => density + density / 3)
      (4 / 3) state.density := by
    convert (hasDerivAt_id state.density).add ((hasDerivAt_id state.density).div_const 3) using 1
    norm_num
  have energyDensity : state.densityDerivative state.energyContent =
      state.radialMetric * lorentz state.velocity := by
    simpa only [mul_one] using (((hasDerivAt_id state.density).const_mul state.radialMetric).mul_const
      (lorentz state.velocity)).deriv
  have energyVelocity : state.velocityDerivative state.energyContent =
      state.radialMetric * state.density * (state.velocity / lorentz state.velocity) :=
    (root.const_mul (state.radialMetric * state.density)).deriv
  have volumeDensity : state.densityDerivative state.volumeContent = 0 := by
    simp [densityDerivative, volumeContent, FluidFlux.volumeContent]
  have volumeVelocity : state.velocityDerivative state.volumeContent =
      state.radialMetric * (state.velocity / lorentz state.velocity) :=
    (root.const_mul state.radialMetric).deriv
  have momentumDensity : state.densityDerivative state.momentumContent =
      state.radialMetric ^ 2 * (4 / 3) * lorentz state.velocity * state.velocity :=
    (((enthalpyDerivative.const_mul (state.radialMetric ^ 2)).mul_const
      (lorentz state.velocity)).mul_const state.velocity).deriv
  have momentumVelocity : state.velocityDerivative state.momentumContent =
      state.radialMetric ^ 2 * state.enthalpy *
        (lorentz state.velocity + state.velocity ^ 2 / lorentz state.velocity) := by
    have derivative := (root.const_mul (state.radialMetric ^ 2 * state.enthalpy)).mul
      (hasDerivAt_id state.velocity)
    convert derivative.deriv using 1
    dsimp [velocityDerivative, momentumContent,
      FluidFlux.momentumContent, enthalpy, pressure]
    ring
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [timeJacobian, energyDensity, energyVelocity, volumeDensity, volumeVelocity,
      momentumDensity, momentumVelocity, enthalpy]
  ring

theorem radial_jacobian_is_the_derivative_of_the_printed_fluxes (state : FluidState) :
    state.radialJacobian =
      !![state.lapse * state.velocity, state.lapse * state.enthalpy;
        state.lapse * state.radialMetric * ((4 / 3) * state.velocity ^ 2 + 1 / 3),
          2 * state.lapse * state.radialMetric * state.enthalpy * state.velocity] := by
  have enthalpyDerivative : HasDerivAt (fun density : Real => density + density / 3)
      (4 / 3) state.density := by
    convert (hasDerivAt_id state.density).add ((hasDerivAt_id state.density).div_const 3) using 1
    norm_num
  have energyDensity : state.densityDerivative state.energyFlux = state.lapse * state.velocity := by
    simpa only [mul_one] using (((hasDerivAt_id state.density).const_mul state.lapse).mul_const state.velocity).deriv
  have energyVelocity : state.velocityDerivative state.energyFlux = state.lapse * state.density := by
    simpa only [mul_one] using ((hasDerivAt_id state.velocity).const_mul (state.lapse * state.density)).deriv
  have volumeDensity : state.densityDerivative state.volumeFlux = 0 := by
    simp [densityDerivative, volumeFlux, FluidFlux.volumeFlux]
  have volumeVelocity : state.velocityDerivative state.volumeFlux = state.lapse := by
    simpa only [mul_one] using ((hasDerivAt_id state.velocity).const_mul state.lapse).deriv
  have momentumDensity : state.densityDerivative state.momentumFlux =
      state.lapse * state.radialMetric * (4 / 3) * state.velocity ^ 2 :=
    ((enthalpyDerivative.const_mul (state.lapse * state.radialMetric)).mul_const (state.velocity ^ 2)).deriv
  have momentumVelocity : state.velocityDerivative state.momentumFlux =
      2 * state.lapse * state.radialMetric * state.enthalpy * state.velocity := by
    have derivative := ((hasDerivAt_id state.velocity).pow 2).const_mul
      (state.lapse * state.radialMetric * state.enthalpy)
    convert derivative.deriv using 1
    dsimp [velocityDerivative, momentumFlux,
      FluidFlux.momentumFlux, enthalpy, pressure]
    ring
  have pressureDensity : state.densityDerivative state.pressureField = 1 / 3 :=
    ((hasDerivAt_id state.density).div_const 3).deriv
  have pressureVelocity : state.velocityDerivative state.pressureField = 0 := by
    change deriv (fun _ : Real => state.density / 3) state.velocity = 0
    exact deriv_const state.velocity (state.density / 3)
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [radialJacobian, energyDensity, energyVelocity, volumeDensity, volumeVelocity,
      momentumDensity, momentumVelocity, pressureDensity, pressureVelocity, enthalpy]
  all_goals ring

theorem determinant_of_the_actual_fluid_principal_symbol (state : FluidState) (speed : Real) :
    (state.principalSymbol speed).det = state.radialMetric * state.enthalpy *
      ((state.radialMetric * speed * lorentz state.velocity - state.lapse * state.velocity) ^ 2 -
        (1 / 3) * (state.lapse * lorentz state.velocity - state.radialMetric * speed * state.velocity) ^ 2) := by
  rw [principalSymbol, time_jacobian_is_the_derivative_of_the_printed_fluxes,
    radial_jacobian_is_the_derivative_of_the_printed_fluxes, Matrix.det_fin_two]
  dsimp
  calc
    _ = state.radialMetric * state.enthalpy *
        ((state.radialMetric * speed * lorentz state.velocity - state.lapse * state.velocity) ^ 2 -
          (1 / 3) * (state.lapse * lorentz state.velocity - state.radialMetric * speed * state.velocity) ^ 2) +
        state.radialMetric * state.enthalpy / 3 * state.lapse *
          (state.lapse * lorentz state.velocity - state.radialMetric * speed * state.velocity) /
          lorentz state.velocity * (lorentz state.velocity ^ 2 - state.velocity ^ 2 - 1) := by
      field_simp [(lorentz_positive state.velocity).ne']
      ring
    _ = _ := by
      rw [lorentz_squared]
      ring

def ingoingFactor (state : FluidState) (speed : Real) : Real :=
  state.radialMetric * speed * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) -
    state.lapse * (state.velocity - Profile.radiationSoundSpeed * lorentz state.velocity)

def outgoingFactor (state : FluidState) (speed : Real) : Real :=
  state.radialMetric * speed * (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity) -
    state.lapse * (state.velocity + Profile.radiationSoundSpeed * lorentz state.velocity)

theorem the_actual_principal_determinant_has_two_acoustic_factors (state : FluidState) (speed : Real) :
    (state.principalSymbol speed).det =
      state.radialMetric * state.enthalpy * state.ingoingFactor speed * state.outgoingFactor speed := by
  rw [determinant_of_the_actual_fluid_principal_symbol]
  have soundSquared : Profile.radiationSoundSpeed ^ 2 = (1 / 3 : Real) := Real.sq_sqrt (by norm_num)
  rw [← soundSquared]
  unfold ingoingFactor outgoingFactor
  ring

theorem acoustic_denominators_are_positive (state : FluidState) :
    0 < lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity /\
      0 < lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity := by
  have soundSquared : Profile.radiationSoundSpeed ^ 2 = (1 / 3 : Real) := Real.sq_sqrt (by norm_num)
  have gap : (Profile.radiationSoundSpeed * state.velocity) ^ 2 < lorentz state.velocity ^ 2 := by
    rw [mul_pow, soundSquared, lorentz_squared]
    nlinarith [sq_nonneg state.velocity]
  have bounds := abs_lt_of_sq_lt_sq' gap (lorentz_positive state.velocity).le
  exact ⟨sub_pos.mpr bounds.2, by linarith [bounds.1]⟩

def ingoingSpeed (state : FluidState) : Real :=
  state.lapse * (state.velocity - Profile.radiationSoundSpeed * lorentz state.velocity) /
    (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity))

def outgoingSpeed (state : FluidState) : Real :=
  state.lapse * (state.velocity + Profile.radiationSoundSpeed * lorentz state.velocity) /
    (state.radialMetric * (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity))

theorem a_positive_radiation_fluid_has_exactly_the_two_acoustic_characteristics
    (state : FluidState) (physical : state.Admissible) (speed : Real) :
    state.CharacteristicAt speed ↔ speed = state.ingoingSpeed ∨ speed = state.outgoingSpeed := by
  have enthalpyPositive : 0 < state.enthalpy := by
    dsimp [enthalpy, pressure]
    linarith [physical.2.2]
  have minusNonzero := (mul_pos physical.2.1 state.acoustic_denominators_are_positive.1).ne'
  have plusNonzero := (mul_pos physical.2.1 state.acoustic_denominators_are_positive.2).ne'
  have ingoing : state.ingoingFactor speed = 0 ↔ speed = state.ingoingSpeed := by
    rw [ingoingFactor, sub_eq_zero, ingoingSpeed, eq_div_iff minusNonzero]
    constructor <;> intro h <;> nlinarith [h]
  have outgoing : state.outgoingFactor speed = 0 ↔ speed = state.outgoingSpeed := by
    rw [outgoingFactor, sub_eq_zero, outgoingSpeed, eq_div_iff plusNonzero]
    constructor <;> intro h <;> nlinarith [h]
  unfold CharacteristicAt
  rw [the_actual_principal_determinant_has_two_acoustic_factors]
  simp only [mul_eq_zero, physical.2.1.ne', enthalpyPositive.ne', false_or, ingoing, outgoing]

theorem acoustic_characteristics_are_distinct_and_inside_the_metric_light_cone
    (state : FluidState) (physical : state.Admissible) :
    -state.lapse / state.radialMetric < state.ingoingSpeed /\
      state.ingoingSpeed < state.outgoingSpeed /\
      state.outgoingSpeed < state.lapse / state.radialMetric := by
  have sound := Profile.the_radiation_sound_speed_is_positive_and_subluminal
  have rootBound := abs_lt_of_sq_lt_sq'
    (show state.velocity ^ 2 < lorentz state.velocity ^ 2 by rw [lorentz_squared]; linarith)
    (lorentz_positive state.velocity).le
  have rootPlus : 0 < lorentz state.velocity + state.velocity := by linarith [rootBound.1]
  have rootMinus : 0 < lorentz state.velocity - state.velocity := sub_pos.mpr rootBound.2
  have minusPositive := mul_pos physical.2.1 state.acoustic_denominators_are_positive.1
  have plusPositive := mul_pos physical.2.1 state.acoustic_denominators_are_positive.2
  have lowerDifference : state.ingoingSpeed + state.lapse / state.radialMetric =
      state.lapse * (1 - Profile.radiationSoundSpeed) * (lorentz state.velocity + state.velocity) /
        (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity)) := by
    apply (eq_div_iff minusPositive.ne').mpr
    rw [add_mul, ingoingSpeed, div_mul_cancel₀ _ minusPositive.ne']
    field_simp [physical.2.1.ne']
    ring
  have upperDifference : state.lapse / state.radialMetric - state.outgoingSpeed =
      state.lapse * (1 - Profile.radiationSoundSpeed) * (lorentz state.velocity - state.velocity) /
        (state.radialMetric * (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) := by
    apply (eq_div_iff plusPositive.ne').mpr
    rw [sub_mul, outgoingSpeed, div_mul_cancel₀ _ plusPositive.ne']
    field_simp [physical.2.1.ne']
    ring
  have branchDifference : state.outgoingSpeed - state.ingoingSpeed =
      2 * state.lapse * Profile.radiationSoundSpeed /
        (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) *
          (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) := by
    calc
      _ = 2 * state.lapse * Profile.radiationSoundSpeed * (lorentz state.velocity ^ 2 - state.velocity ^ 2) /
          (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) *
            (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) := by
        have outgoingProduct : state.outgoingSpeed *
            (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) *
              (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) =
            state.lapse * (state.velocity + Profile.radiationSoundSpeed * lorentz state.velocity) *
              (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) := by
          have swap : state.radialMetric *
              (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) *
              (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity) =
              (state.radialMetric * (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) *
                (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) := by ring
          rw [swap, outgoingSpeed, ← mul_assoc, div_mul_cancel₀ _ plusPositive.ne']
        have ingoingProduct : state.ingoingSpeed *
            (state.radialMetric * (lorentz state.velocity - Profile.radiationSoundSpeed * state.velocity) *
              (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity)) =
            state.lapse * (state.velocity - Profile.radiationSoundSpeed * lorentz state.velocity) *
              (lorentz state.velocity + Profile.radiationSoundSpeed * state.velocity) := by
          rw [ingoingSpeed, ← mul_assoc, div_mul_cancel₀ _ minusPositive.ne']
        apply (eq_div_iff (mul_ne_zero minusPositive.ne'
          state.acoustic_denominators_are_positive.2.ne')).mpr
        rw [sub_mul, outgoingProduct, ingoingProduct]
        ring
      _ = _ := by rw [lorentz_squared]; ring
  have lowerPositive := div_pos
    (mul_pos (mul_pos physical.1 (sub_pos.mpr sound.2)) rootPlus) minusPositive
  have upperPositive := div_pos
    (mul_pos (mul_pos physical.1 (sub_pos.mpr sound.2)) rootMinus) plusPositive
  have branchesPositive := div_pos (mul_pos (mul_pos (by norm_num : (0 : Real) < 2) physical.1) sound.1)
    (mul_pos minusPositive state.acoustic_denominators_are_positive.2)
  rw [← lowerDifference] at lowerPositive
  rw [← upperDifference] at upperPositive
  rw [← branchDifference] at branchesPositive
  rw [neg_div]
  exact ⟨by linarith, by linarith, by linarith⟩

end FluidState

def profileState (profile : Profile) (time radius : Real) : FluidState where
  lapse := profile.lapse time radius
  radialMetric := profile.radialField time radius
  density := profile.density time radius
  velocity := profile.velocityField time radius

theorem the_selected_profile_supplies_the_actual_local_fluid_state
    (profile : Profile) (parameters : profile.ParameterDomain) (fields : profile.PositiveFields)
    (time radius : Real) (point : Profile.CollapsePoint time radius) :
    (profileState profile time radius).Admissible := by
  have positive := profile.positive_profile_fields_give_positive_density_and_lapse
    parameters fields time radius point
  exact ⟨positive.2,
    (fields _ (profile.collapse_coordinates_are_positive parameters time radius point)).1,
    positive.1⟩

theorem the_flux_characteristic_agrees_with_the_profile_velocity_addition
    (profile : Profile) (time radius : Real) (radialNonzero : profile.radialField time radius ≠ 0) :
    (profileState profile time radius).ingoingSpeed = profile.ingoingAcousticVelocity time radius := by
  have rootNonzero := (lorentz_positive (profile.velocityField time radius)).ne'
  have denominator := (profileState profile time radius).acoustic_denominators_are_positive.1.ne'
  have frameDenominator := (profile.the_ingoing_acoustic_velocity_denominator_is_positive
    (profile.coordinate time radius)).ne'
  dsimp [FluidState.ingoingSpeed, profileState, Profile.ingoingAcousticVelocity,
    Profile.threeVelocity, Profile.lorentzFactor, Profile.velocityField, lorentz]
  field_simp [radialNonzero, rootNonzero, denominator, frameDenominator]

def SonicPrincipalAtOne (profile : Profile) : Prop :=
  (∃ time radius, Profile.CollapsePoint time radius /\ profile.coordinate time radius = 1) /\
    ∀ time radius, Profile.CollapsePoint time radius -> profile.coordinate time radius = 1 ->
      (profileState profile time radius).Admissible /\
      (profileState profile time radius).CharacteristicAt (profile.index * radius / time) /\
      (profileState profile time radius).HasNonzeroPrincipalAmplitudeAt (profile.index * radius / time) /\
      profile.index * radius / time = (profileState profile time radius).ingoingSpeed

theorem the_sonic_similarity_surface_is_an_actual_ingoing_fluid_characteristic
    (profile : Profile) (parameters : profile.ParameterDomain) (fields : profile.PositiveFields)
    (sonic : profile.SonicAtOne) : SonicPrincipalAtOne profile := by
  constructor
  · refine ⟨-1, profile.scale, ⟨by norm_num, parameters.2⟩, ?_⟩
    simp [Profile.coordinate, parameters.2.ne']
  · intro time radius point selected
    have physical := the_selected_profile_supplies_the_actual_local_fluid_state
      profile parameters fields time radius point
    have aligned := profile.the_sonic_condition_matches_the_similarity_surface_velocity
      fields sonic time radius point selected
    have velocity := the_flux_characteristic_agrees_with_the_profile_velocity_addition
      profile time radius physical.2.1.ne'
    have selectedSpeed : profile.index * radius / time =
        (profileState profile time radius).ingoingSpeed := aligned.symm.trans velocity.symm
    have characteristic := ((profileState profile time radius)
      |>.a_positive_radiation_fluid_has_exactly_the_two_acoustic_characteristics physical
        (profile.index * radius / time)).mpr (Or.inl selectedSpeed)
    exact ⟨physical, characteristic,
      ((profileState profile time radius).characteristic_iff_a_nonzero_fluid_principal_amplitude _).mp
        characteristic, selectedSpeed⟩

namespace Countermodels

def nonunitRestRadiation : FluidState where
  lapse := 3
  radialMetric := 2
  density := 5
  velocity := 0

theorem the_rest_radiation_state_is_physical : nonunitRestRadiation.Admissible := by
  norm_num [FluidState.Admissible, nonunitRestRadiation]

theorem an_outgoing_characteristic_does_not_select_the_ingoing_branch :
    nonunitRestRadiation.Admissible /\
      nonunitRestRadiation.CharacteristicAt nonunitRestRadiation.outgoingSpeed /\
      nonunitRestRadiation.outgoingSpeed ≠ nonunitRestRadiation.ingoingSpeed := by
  refine ⟨the_rest_radiation_state_is_physical,
    (nonunitRestRadiation.a_positive_radiation_fluid_has_exactly_the_two_acoustic_characteristics
      the_rest_radiation_state_is_physical _).mpr (Or.inr rfl), ?_⟩
  intro equal
  have positive := Profile.the_radiation_sound_speed_is_positive_and_subluminal.1
  norm_num [FluidState.outgoingSpeed, FluidState.ingoingSpeed, nonunitRestRadiation, lorentz] at equal
  linarith

theorem proper_sound_speed_is_not_a_coordinate_characteristic :
    nonunitRestRadiation.Admissible /\
      (nonunitRestRadiation.principalSymbol Profile.radiationSoundSpeed).det = -(200 / 9) /\
      ¬ nonunitRestRadiation.CharacteristicAt Profile.radiationSoundSpeed := by
  have determinant : (nonunitRestRadiation.principalSymbol Profile.radiationSoundSpeed).det = -(200 / 9) := by
    rw [FluidState.determinant_of_the_actual_fluid_principal_symbol]
    have soundSquared : Profile.radiationSoundSpeed ^ 2 = (1 / 3 : Real) := Real.sq_sqrt (by norm_num)
    norm_num [nonunitRestRadiation, FluidState.enthalpy, FluidState.pressure, lorentz]
    change (40 / 3 : Real) * ((2 * Profile.radiationSoundSpeed) ^ 2 - 3) = -(200 / 9)
    rw [mul_pow, soundSquared]
    norm_num
  refine ⟨the_rest_radiation_state_is_physical, determinant, ?_⟩
  unfold FluidState.CharacteristicAt
  rw [determinant]
  norm_num

def vacuumState : FluidState where
  lapse := 1
  radialMetric := 1
  density := 0
  velocity := 0

theorem a_vacuum_determinant_does_not_identify_an_acoustic_speed :
    0 < vacuumState.lapse /\ 0 < vacuumState.radialMetric /\ vacuumState.density = 0 /\
      (∀ speed, vacuumState.CharacteristicAt speed) /\
      ¬ (0 = vacuumState.ingoingSpeed ∨ 0 = vacuumState.outgoingSpeed) := by
  refine ⟨by norm_num [vacuumState], by norm_num [vacuumState], rfl, ?_, ?_⟩
  · intro speed
    rw [FluidState.CharacteristicAt, FluidState.determinant_of_the_actual_fluid_principal_symbol]
    norm_num [vacuumState, FluidState.enthalpy, FluidState.pressure]
  · have positive := Profile.the_radiation_sound_speed_is_positive_and_subluminal.1
    norm_num [FluidState.ingoingSpeed, FluidState.outgoingSpeed, vacuumState, lorentz]
    constructor <;> intro equal <;> linarith

end Countermodels
end
end PhysicsLogic.Papers.EvansColeman1994.AcousticCharacteristics
