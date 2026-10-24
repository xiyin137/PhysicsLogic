import HKQuotientChallenges

/- Independent signatures and primitive readouts, not human review. -/
set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.HohenbergKohn1964
open GroundStateQuotient HKQuotientChallenges
universe u v w z
variable {P : Type u} {S : Type v} {D : Type w} {A : Type z}
variable (f : DensityFunctionalFramework P S D A) (r : Setoid S) (h : Invariant f r)

example : ∀ (selected : S) (number : Nat),
    f.NondegenerateGroundStateAtParticleNumber selected number → NonconstantSeparationUpTo f r →
      f.GroundStateEnergyEquation → f.PotentialEnergyDifferenceEquation → StrictVariationUpTo f r →
        f.ConstantShiftPreservesGroundStates → NondegenerateUniquenessUpTo f r →
          (onClasses f r h).toDeterminationContext.ReducedDeterminesFullAt number :=
  class_density_determination_is_nonvacuous f r h

example : ∀ (left right : S) (number : Nat),
    f.NondegenerateGroundStateAtParticleNumber left number →
      f.NondegenerateGroundStateAtParticleNumber right number → f.densityOf left = f.densityOf right →
        NonconstantSeparationUpTo f r → f.GroundStateEnergyEquation → f.PotentialEnergyDifferenceEquation →
          StrictVariationUpTo f r → f.ConstantShiftPreservesGroundStates → NondegenerateUniquenessUpTo f r →
            r.r left right := density_determines_ground_state_up_to_equivalence f r h

example : ∀ (state : S) (potential : P),
    (onClasses f r h).densityOf (Quotient.mk r state) = f.densityOf state ∧
      (onClasses f r h).StateEnergyUnder potential (Quotient.mk r state) = f.StateEnergyUnder potential state ∧
      ((onClasses f r h).groundStateFor (Quotient.mk r state) potential ↔ f.groundStateFor state potential) ∧
      ((onClasses f r h).nondegenerateGroundStateFor (Quotient.mk r state) potential ↔ f.nondegenerateGroundStateFor state potential) :=
  representative_readouts_are_preserved f r h

example : ∀ (density : D) (number : Nat),
    (onClasses f r h).DensityRepresentableAtParticleNumber density number ↔ f.DensityRepresentableAtParticleNumber density number :=
  density_representability_is_unchanged f r h

example : ∀ (correct : S) (potential : P) (number : Nat),
    f.groundStateFor correct potential → f.nondegenerateGroundStateFor correct potential →
      f.particleNumber (f.densityOf correct) = number → f.GroundStateEnergyAt correct potential →
        f.UniversalFunctionalConstructionAtParticleNumber number → f.WavefunctionVariationalPrinciple →
          (onClasses f r h).GroundDensityVariationalPrinciple (Quotient.mk r correct) potential number :=
  class_ground_density_realizes_variational_principle f r h

example {Configuration : Type v} (domain : (Configuration → Complex) → Prop)
    (left right : {wave // domain wave}) :
    Quotient.mk (phaseSetoid domain) left = Quotient.mk (phaseSetoid domain) right ↔
      ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ configuration, right.val configuration = phase * left.val configuration :=
  phase_class_equality_iff_global_phase domain left right

example {Configuration : Type v} (domain : (Configuration → Complex) → Prop)
    (left right : {wave // domain wave}) :
    (phaseSetoid domain).r left right ↔ GlobalPhase left.val right.val := Iff.rfl

example {Configuration : Type v} (left right : Configuration → Complex) :
    GlobalPhase left right ↔ ∃ phase : Complex, Complex.normSq phase = 1 ∧
      ∀ configuration, right configuration = phase * left configuration := Iff.rfl

example : Normalized first ∧ Normalized negative ∧ first ≠ negative ∧
    probabilities first = probabilities negative ∧ firstClass = negativeClass :=
  global_sign_changes_the_vector_but_not_the_physical_class

example : Normalized first ∧ Normalized localSign ∧ probabilities first = probabilities localSign ∧
    firstClass ≠ localSignClass := site_probabilities_do_not_determine_the_physical_class

example : Wave = (Bool → Complex) := rfl
example (wave : Wave) : Normalized wave ↔ Complex.normSq (wave false) + Complex.normSq (wave true) = 1 := Iff.rfl
example : first = fun site => if site then (4 / 5 : Complex) else 3 / 5 := rfl
example : negative = fun site => -first site := rfl
example : localSign = fun site => if site then (-4 / 5 : Complex) else 3 / 5 := rfl
example (wave : Wave) : probabilities wave = fun site => Complex.normSq (wave site) := rfl
example : firstClass = Quotient.mk (phaseSetoid Normalized) ⟨first, first_normalized⟩ := rfl
example : negativeClass = Quotient.mk (phaseSetoid Normalized) ⟨negative, negative_normalized⟩ := rfl
example : localSignClass = Quotient.mk (phaseSetoid Normalized) ⟨localSign, local_sign_normalized⟩ := rfl
