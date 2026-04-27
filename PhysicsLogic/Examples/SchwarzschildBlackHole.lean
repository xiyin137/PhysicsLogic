import PhysicsLogic.GeneralRelativity.BlackHoles

/-!
# Schwarzschild Black-Hole Validation Example

This module connects the abstract `BlackHole` structure to the existing
Schwarzschild spacetime data.  It does not reprove the Schwarzschild solution:
the imported `SchwarzschildTheory` supplies the vacuum Einstein-equation proof,
and this file verifies that the black-hole interface consumes that proof in a
physically faithful way.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.SchwarzschildBlackHole

open PhysicsLogic.GeneralRelativity
open PhysicsLogic.SpaceTime
open PhysicsLogic.ClassicalFieldTheory

/-- A Schwarzschild spacetime with positive mass gives a black-hole package.
The stress tensor used in `satisfies_efe` is the zero tensor, justified by the
vacuum Einstein-equation field of `SchwarzschildTheory`. -/
noncomputable def SchwarzschildTheory.toBlackHole
    {consts : GRConstants} {M : MassScale} {hM : M > 0}
    (st : SchwarzschildTheory consts M hM)
    (asymp :
      AsymptoticStructure
        (schwarzschildMetric consts M hM st.metric_well_formed))
    (h_horizon_nonempty : ∃ x, x ∈ CausalEventHorizon st.connection asymp) :
    BlackHole consts where
  metric := schwarzschildMetric consts M hM st.metric_well_formed
  connection := st.connection
  curvature := st.curvature
  mass := M
  mass_pos := hM
  satisfies_efe := by
    refine ⟨fun _ _ _ => 0, ?_⟩
    intro x μ ν
    dsimp [satisfiesEFE]
    rw [st.solves_vacuum_efe x μ ν]
    simp
  asymptoticStructure := asymp
  eventHorizon := CausalEventHorizon st.connection asymp
  eventHorizon_eq_causal := rfl
  eventHorizon_nonempty := h_horizon_nonempty

theorem SchwarzschildTheory.toBlackHole_mass
    {consts : GRConstants} {M : MassScale} {hM : M > 0}
    (st : SchwarzschildTheory consts M hM)
    (asymp :
      AsymptoticStructure
        (schwarzschildMetric consts M hM st.metric_well_formed))
    (h_horizon_nonempty : ∃ x, x ∈ CausalEventHorizon st.connection asymp) :
    (SchwarzschildTheory.toBlackHole st asymp h_horizon_nonempty).mass = M :=
  rfl

theorem photonSphereRadius_is_three_halves_horizon
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildPhotonSphereRadius consts M).value =
      (3 / 2 : ℝ) * (schwarzschildRadius consts M).value :=
  schwarzschildPhotonSphereRadius_value_eq_three_halves_radius consts M

theorem iscoRadius_is_three_horizon
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildISCORadius consts M).value =
      3 * (schwarzschildRadius consts M).value :=
  schwarzschildISCORadius_value_eq_three_radius consts M

theorem iscoRadius_is_two_photonSphere
    (consts : GRConstants) (M : MassScale) :
    (schwarzschildISCORadius consts M).value =
      2 * (schwarzschildPhotonSphereRadius consts M).value :=
  schwarzschildISCORadius_value_eq_two_photonSphereRadius consts M

end PhysicsLogic.Examples.SchwarzschildBlackHole
