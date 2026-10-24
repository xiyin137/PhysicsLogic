import PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching

set_option backward.isDefEq.respectTransparency false

example : forall (g k : Nat -> Real) (last : Nat) (mu inverseLength : Real),
    (forall n, n <= last ->
      PowerSeries.coeff n
        (PowerSeries.mk g * (PowerSeries.C (inverseLength - mu) -
          PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
        PowerSeries.coeff n (1 : PowerSeries Real)) ↔
    ((inverseLength - mu) * g 0 = 1 ∧
      forall n, n < last -> (inverseLength - mu) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_inverse_amplitude_jet_iff_matching

-- Matching through z^1 leaves a nonzero z^2 defect. k_0 is arbitrary.
-- The finite matching input must not become an all-orders identity.
example (unused : Real) :
    let g : Nat -> Real := fun n => if n = 0 then -2 else if n = 1 then 2 else 0
    let k : Nat -> Real := fun n => if n = 0 then unused else if n = 1 then 1 / 2 else 0
    let product := PowerSeries.mk g * (PowerSeries.C ((1 / 2 : Real) - 1) -
      PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))
    (forall n, n <= 1 -> PowerSeries.coeff n product =
      PowerSeries.coeff n (1 : PowerSeries Real)) ∧
      PowerSeries.coeff 2 product = -1 ∧ product ≠ 1 := by
  dsimp
  have finiteJet :=
    (PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_inverse_amplitude_jet_iff_matching
      (fun n => if n = 0 then -2 else if n = 1 then 2 else 0)
      (fun n => if n = 0 then unused else if n = 1 then 1 / 2 else 0) 1 1 (1 / 2)).mpr
      ⟨by norm_num, by
        intro n retained
        have : n = 0 := by omega
        subst n
        norm_num⟩
  refine ⟨finiteJet, ?_, ?_⟩
  · norm_num [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  · intro exactIdentity
    have second := congrArg (PowerSeries.coeff 2) exactIdentity
    norm_num [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at second

-- With last=0 only g_0 is constrained, including arbitrary tails and k_0.
example (g k : Nat -> Real) (leading : g 0 = -2) :
    forall n, n <= 0 ->
      PowerSeries.coeff n (PowerSeries.mk g * (PowerSeries.C (-1 / 2 : Real) -
        PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
      PowerSeries.coeff n (1 : PowerSeries Real) := by
  simpa only [sub_zero] using
    (PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_inverse_amplitude_jet_iff_matching
      g k 0 0 (-1 / 2)).mpr
      ⟨by norm_num [leading], by intro n impossible; omega⟩

example : forall (b h : Nat -> Real) (last : Nat) (epsilon eta rho bound : Real),
    0 <= epsilon -> epsilon <= 1 -> |eta| <= rho -> rho < 1 -> 0 <= bound ->
    (eta - 1) * b 0 = 1 ->
    (forall n, n < last -> (eta - 1) * b (n + 1) =
      (Finset.range (n + 1)).sum (fun j => h (n + 1 - j) * epsilon ^ (n - j) * b j)) ->
    (forall j, 0 < j -> j <= last -> |h j| <= bound) ->
    forall n, n <= last -> |b n| <=
      (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_matching_jet_bounds_normalized_contacts

example : forall (g k : Nat -> Real) (last : Nat) (mu cutoff inverseLength : Real),
    Ne mu 0 -> Ne cutoff 0 -> (inverseLength - mu) * g 0 = 1 ->
    (forall n, n < last -> (inverseLength - mu) * g (n + 1) =
      (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) ->
    (inverseLength / mu - 1) * (cutoff ^ 0 * mu ^ 1 * g 0) = 1 /\
      forall n, n < last ->
        (inverseLength / mu - 1) * (cutoff ^ (n + 1) * mu ^ (n + 2) * g (n + 1)) =
          (Finset.range (n + 1)).sum (fun j =>
            (cutoff ^ (2 * (n + 1 - j) - 1) * k (n + 1 - j)) *
              (mu / cutoff) ^ (n - j) * (cutoff ^ j * mu ^ (j + 1) * g j)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.matching_rescales_to_dimensionless_recurrence

example : forall (g k : Nat -> Real) (last : Nat) (mu cutoff inverseLength rho bound : Real),
    0 < mu -> 0 < cutoff -> mu <= cutoff -> |inverseLength| <= rho * mu -> rho < 1 ->
    0 <= bound -> (inverseLength - mu) * g 0 = 1 ->
    (forall n, n < last -> (inverseLength - mu) * g (n + 1) =
      (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) ->
    (forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound) ->
    forall n, n <= last -> |cutoff ^ n * mu ^ (n + 1) * g n| <=
      (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds

example : forall (g : Real -> Nat -> Real) (k : Nat -> Real) (last : Nat)
    (cutoff inverseLength rho bound : Real),
    0 < cutoff -> |inverseLength| <= rho * cutoff -> rho < 1 -> 0 <= bound ->
    (forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound) ->
    (forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      (inverseLength - mu) * g mu 0 = 1) ->
    (forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      forall n, n < last -> (inverseLength - mu) * g mu (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g mu j)) ->
    (exists mu : Real, 0 < mu /\ mu <= cutoff /\ |inverseLength| <= rho * mu) /\
      forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
        forall n, n <= last -> |cutoff ^ n * mu ^ (n + 1) * g mu n| <=
          (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.a_fixed_matching_jet_controls_a_nonempty_scale_window

example : forall (d r g0 g1 : Real), Ne d 0 ->
    ((d * g0 = 1 /\ d * g1 = r * g0) <->
      (g0 = 1 / d /\ g1 = r / d ^ 2)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.first_two_matching_equations_iff_values

example : forall (bound : Real), 0 <= bound -> exists g k : Nat -> Real,
    g 0 = -2 /\ g 1 = 2 /\ k 1 = 1 / 2 /\ (-1 / 2 : Real) * g 0 = 1 /\
    (forall n, n < 2 -> (-1 / 2 : Real) * g (n + 1) =
      (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) /\ bound < |g 2| :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.first_two_contacts_do_not_bound_the_next_contact

-- An inhabited finite-a matching family for every finite cutoff, including zero.
-- Vanishing effective-range coefficients permit exactly vanishing higher contacts.
example (last : Nat) :
    let g : Nat -> Real := fun n => if n = 0 then -2 else 0
    let k : Nat -> Real := fun _ => 0
    (1 / 2 - 1 : Real) * g 0 = 1 /\
      (forall n, n < last -> (1 / 2 - 1 : Real) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) /\
      (forall j, 0 < j -> j <= last -> |(2 : Real) ^ (2 * j - 1) * k j| <= 0) /\
      (forall n, n <= last -> |(2 : Real) ^ n * 1 ^ (n + 1) * g n| <= 2) /\
      (forall n, 0 < n -> g n = 0) := by
  dsimp
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro n _; simp
  · intro j _ _; simp
  · intro n _; by_cases zero : n = 0 <;> simp [zero]
  · intro n positive; simp [Nat.ne_of_gt positive]

-- Signed effective ranges and exact nonzero first corrections both satisfy matching.
example (rangeCoefficient : Real) :
    let g : Nat -> Real := fun n => if n = 0 then -2 else 4 * rangeCoefficient
    (-1 / 2 : Real) * g 0 = 1 /\
      (-1 / 2 : Real) * g 1 = rangeCoefficient * g 0 := by
  dsimp
  norm_num
  ring

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.finite_inverse_amplitude_jet_iff_matching
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching.first_two_contacts_do_not_bound_the_next_contact
