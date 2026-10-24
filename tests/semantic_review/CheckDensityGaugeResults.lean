import PhysicsLogicConsumer.CondensedMatter.DensityVariational

/- Independent signatures pin the physical scope, not human approval. -/
set_option autoImplicit false
open PhysicsLogicConsumer.CondensedMatter.DensityVariational
open scoped BigOperators

example : potentialDetermination.ReducedClassifiesFullUpToAt () :=
  the_philosophy_library_classifies_actual_ground_potentials_up_to_gauge

example : potentialDetermination.EquivalenceLawsAt () :=
  gauge_equivalence_laws_follow_from_the_actual_density_classification

example (V : Fin 3 -> Real) (c : Real) (wave : Wave) (norm : NormalizedAt wave) :
    totalEnergy (fun site => V site + c) wave = totalEnergy V wave + c :=
  constant_potential_shifts_change_normalized_energies_by_the_same_constant V c wave norm

example (V W : Fin 3 -> Real) (E F : Real) (left right : Wave)
    (hV : NondegenerateGroundAt V E left) (hW : NondegenerateGroundAt W F right)
    (same : density left = density right) : GlobalPhaseEquivalent left right :=
  the_variational_comparisons_force_equal_density_ground_states_into_one_ray V W E F left right hV hW same

example (V W : Fin 3 -> Real) (E F : Real) (left right : Wave)
    (hV : LocalPotentialEigenstateAt V E left) (hW : LocalPotentialEigenstateAt W F right)
    (support : ∀ site, left site ≠ 0) (ray : GlobalPhaseEquivalent left right) :
    ∀ site, W site = V site + (F - E) :=
  one_fully_supported_eigenstate_ray_fixes_the_potential_difference V W E F left right hV hW support ray

example (V W : Fin 3 -> Real) (E F : Real) (left right : Wave)
    (hV : NondegenerateGroundAt V E left) (hW : NondegenerateGroundAt W F right)
    (gauge : ConstantShiftEquivalent V W) : density left = density right :=
  constant_shift_equivalent_ground_potentials_have_the_same_density V W E F left right hV hW gauge

example (V W : Fin 3 -> Real) (E F : Real) (left right : Wave)
    (hV : NondegenerateGroundAt V E left) (hW : NondegenerateGroundAt W F right) :
    density left = density right ↔ ConstantShiftEquivalent V W :=
  ground_density_equality_iff_constant_potential_shift V W E F left right hV hW

example (V : Fin 3 -> Real) (E : Real) (wave : Wave) (ground : NondegenerateGroundAt V E wave) :
    ∀ site, wave site ≠ 0 := a_nondegenerate_ground_state_has_full_site_support V E wave ground

example : ∀ state : PotentialState, potentialDetermination.admissible state () ↔
    NondegenerateGroundAt state.potential state.energy state.wave ∧ ∀ site, state.wave site ≠ 0 :=
  the_ground_domain_is_equivalent_to_the_explicitly_supported_domain

example : NondegenerateGroundAt (fun _ => 0) 0 uniformWave ∧ ∀ site, uniformWave site ≠ 0 :=
  the_uniform_state_is_a_fully_supported_nondegenerate_ground_state

example : NormalizedAt uniformWave ∧ NormalizedAt phaseChangedWave ∧
    LocalPotentialEigenstateAt (fun _ => 0) 0 uniformWave ∧
      LocalPotentialEigenstateAt excitedPotential 0 phaseChangedWave ∧
        density uniformWave = density phaseChangedWave ∧
          ¬ConstantShiftEquivalent (fun _ => 0) excitedPotential ∧
            totalEnergy excitedPotential phaseChangedWave = 0 ∧
              totalEnergy excitedPotential uniformWave = -8 / 3 ∧
                ¬NondegenerateGroundAt excitedPotential 0 phaseChangedWave :=
  arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials

example : ∀ (V : Fin 3 -> Real) (E : Real) (wave : Wave),
    NondegenerateGroundAt V E wave ↔
      (∑ site, Complex.normSq (wave site)) = 1 ∧
        (∀ site, (∑ other, kineticMatrix site other * wave other) +
          (V site : Complex) * wave site = (E : Complex) * wave site) ∧
        ∀ candidate : Wave, (∑ site, Complex.normSq (candidate site)) = 1 ->
          kineticEnergy wave + (∑ site, V site * Complex.normSq (wave site)) ≤
            kineticEnergy candidate + (∑ site, V site * Complex.normSq (candidate site)) ∧
          (kineticEnergy wave + (∑ site, V site * Complex.normSq (wave site)) =
              kineticEnergy candidate + (∑ site, V site * Complex.normSq (candidate site)) ->
            ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ site, candidate site = phase * wave site) :=
  nondegenerate_ground_state_iff_explicit_normalization_eigenstate_and_variation

example (V : Fin 3 -> Real) (E c : Real) (wave : Wave) (ground : NondegenerateGroundAt V E wave) :
    NondegenerateGroundAt (fun site => V site + c) (E + c) wave :=
  constant_shift_preserves_the_actual_ground_state V E c wave ground

example : ∀ (c : Real), c ≠ 0 ->
    NondegenerateGroundAt (fun _ => 0) 0 uniformWave ∧
      NondegenerateGroundAt (fun _ => c) c uniformWave ∧
        (fun _ : Fin 3 => (0 : Real)) ≠ (fun _ => c) ∧
          ConstantShiftEquivalent (fun _ => 0) (fun _ => c) ∧ density uniformWave = uniformDensity :=
  unequal_constant_potentials_share_the_actual_ground_density

example :
    let wave : Wave := ![(Real.sqrt (1 / 2) : Complex), -(Real.sqrt (1 / 2) : Complex), 0]
    let potential : Fin 3 -> Real := ![0, 0, 1]
    NormalizedAt wave ∧ LocalPotentialEigenstateAt (fun _ => 0) 3 wave ∧
      LocalPotentialEigenstateAt potential 3 wave ∧ wave 2 = 0 ∧
        GlobalPhaseEquivalent wave wave ∧ ¬ConstantShiftEquivalent (fun _ => 0) potential ∧
          ¬NondegenerateGroundAt (fun _ => 0) 3 wave :=
  a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials
