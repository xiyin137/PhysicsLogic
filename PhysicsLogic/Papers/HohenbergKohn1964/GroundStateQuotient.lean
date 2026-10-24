import PhysicsLogic.Papers.HohenbergKohn1964

/-!
# Ground-State Representatives and Physical Classes

HK, B865, equations (5)-(13), uses nondegeneracy and strict variation for
physical states. This adapter transports the complete paper framework to an
actual quotient. Invariance and the representative-level variational inputs
remain explicit; neither literal representative uniqueness nor the density
determination conclusion is assumed. Choosing physical global-phase
equivalence, and a normalized state domain, are separate interpretation duties.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient

universe u v w z
variable {Potential : Type u} {State : Type v} {Density : Type w} {Approximation : Type z}

/-- A single unit-modulus scalar, shared by every configuration. -/
def GlobalPhase {Configuration : Type v} (left right : Configuration → Complex) : Prop :=
  ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ configuration, right configuration = phase * left configuration

theorem global_phase_is_an_equivalence (Configuration : Type v) :
    Equivalence (@GlobalPhase Configuration) := by
  refine ⟨?_, ?_, ?_⟩
  · intro wave
    exact ⟨1, by simp, fun _ => by simp⟩
  · intro left right same
    rcases same with ⟨phase, unit, phaseAt⟩
    have nonzero : phase ≠ 0 := by
      intro zero
      simp [zero] at unit
    refine ⟨phase⁻¹, by simp [unit], ?_⟩
    intro configuration
    rw [phaseAt configuration, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  · intro first second third firstSecond secondThird
    rcases firstSecond with ⟨firstPhase, firstUnit, firstAt⟩
    rcases secondThird with ⟨secondPhase, secondUnit, secondAt⟩
    refine ⟨secondPhase * firstPhase, by simp [Complex.normSq_mul, firstUnit, secondUnit], ?_⟩
    intro configuration
    rw [secondAt configuration, firstAt configuration, mul_assoc]

/-- Restriction to the supplied domain, for example normalized fixed-number
wavefunctions. No preservation or physical adequacy of that domain is inferred. -/
def phaseSetoid {Configuration : Type v} (domain : (Configuration → Complex) → Prop) :
    Setoid {wave // domain wave} where
  r := fun left right => GlobalPhase left.val right.val
  iseqv := ⟨fun wave => (global_phase_is_an_equivalence Configuration).refl wave.val,
    fun same => (global_phase_is_an_equivalence Configuration).symm same,
    fun first second => (global_phase_is_an_equivalence Configuration).trans first second⟩

theorem phase_class_equality_iff_global_phase
    {Configuration : Type v} (domain : (Configuration → Complex) → Prop)
    (left right : {wave // domain wave}) :
    Quotient.mk (phaseSetoid domain) left = Quotient.mk (phaseSetoid domain) right ↔
      ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ configuration, right.val configuration = phase * left.val configuration := by
  constructor
  · exact Quotient.exact
  · intro same
    apply Quotient.sound
    exact same

/-- Exactly the state-dependent readouts needed to descend the whole model.
The density-only and potential-only fields need no additional invariance law. -/
def Invariant (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) : Prop :=
  ∀ left right, relation.r left right →
    framework.densityOf left = framework.densityOf right ∧
      framework.kineticEnergy left = framework.kineticEnergy right ∧
        framework.coulombRepulsionEnergy left = framework.coulombRepulsionEnergy right ∧
          ∀ potential,
            (framework.groundStateFor left potential ↔ framework.groundStateFor right potential) ∧
              (framework.nondegenerateGroundStateFor left potential ↔
                framework.nondegenerateGroundStateFor right potential)

def onClasses (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation) :
    DensityFunctionalFramework Potential (Quotient relation) Density Approximation where
  densityOf := Quotient.lift framework.densityOf (fun left right same => (invariant left right same).1)
  particleNumber := framework.particleNumber
  groundEnergy := framework.groundEnergy
  kineticEnergy := Quotient.lift framework.kineticEnergy (fun left right same => (invariant left right same).2.1)
  coulombRepulsionEnergy := Quotient.lift framework.coulombRepulsionEnergy
    (fun left right same => (invariant left right same).2.2.1)
  potentialEnergy := framework.potentialEnergy
  potentialDifferenceIntegral := framework.potentialDifferenceIntegral
  universalFunctional := framework.universalFunctional
  hartreeEnergy := framework.hartreeEnergy
  residualFunctional := framework.residualFunctional
  nearlyUniformExpansionValue := framework.nearlyUniformExpansionValue
  slowlyVaryingGradientExpansionValue := framework.slowlyVaryingGradientExpansionValue
  gradientSeriesAt := framework.gradientSeriesAt
  gradientExpansionScale := framework.gradientExpansionScale
  gradientDensityFamily := framework.gradientDensityFamily
  equationSixtyThree := framework.equationSixtyThree
  partialSummationValue := framework.partialSummationValue
  equationEightyThree := framework.equationEightyThree
  responseAsymptotics := framework.responseAsymptotics
  fermiMomentum := framework.fermiMomentum
  densityGradientOverDensityWavenumber := framework.densityGradientOverDensityWavenumber
  densityCurvatureOverGradientWavenumber := framework.densityCurvatureOverGradientWavenumber
  parametricallySmallerThan := framework.parametricallySmallerThan
  parametricallySmallerThanImpliesStrictOrder := framework.parametricallySmallerThanImpliesStrictOrder
  electronicPolarizability := framework.electronicPolarizability
  exactMomentumKernel := framework.exactMomentumKernel
  exactPositionKernel := framework.exactPositionKernel
  finiteGradientMomentumKernel := framework.finiteGradientMomentumKernel
  finiteGradientPositionKernel := framework.finiteGradientPositionKernel
  groundStateFor := fun state potential => Quotient.lift
    (fun representative => framework.groundStateFor representative potential)
    (fun left right same => propext ((invariant left right same).2.2.2 potential).1) state
  nondegenerateGroundStateFor := fun state potential => Quotient.lift
    (fun representative => framework.nondegenerateGroundStateFor representative potential)
    (fun left right same => propext ((invariant left right same).2.2.2 potential).2) state
  potentialsDifferOnlyByConstant := framework.potentialsDifferOnlyByConstant
  positiveNormalizedDensity := framework.positiveNormalizedDensity
  firstOrderPerturbationOfNormalizedUniformDensityAt := framework.firstOrderPerturbationOfNormalizedUniformDensityAt
  externallyRealizableToFirstOrderAt := framework.externallyRealizableToFirstOrderAt
  nonpathologicalDensity := framework.nonpathologicalDensity
  nearlyUniformDensity := framework.nearlyUniformDensity
  zeroMeanDensityPerturbation := framework.zeroMeanDensityPerturbation
  exactUniformGasResponseData := framework.exactUniformGasResponseData
  finiteGradientApproximation := framework.finiteGradientApproximation
  slowlyVaryingDensity := framework.slowlyVaryingDensity
  allowsSubstantialDensityVariation := framework.allowsSubstantialDensityVariation
  gradientExpansionAssumed := framework.gradientExpansionAssumed
  rotationallyInvariantEnergyDensity := framework.rotationallyInvariantEnergyDensity
  divergenceEquivalentEnergyDensities := framework.divergenceEquivalentEnergyDensities
  uniformLinearAndNonlinearResponseData := framework.uniformLinearAndNonlinearResponseData
  gradientCoefficientsDeterminedByResponses := framework.gradientCoefficientsDeterminedByResponses
  partialSummation := framework.partialSummation
  testedOnActualPhysicalSystems := framework.testedOnActualPhysicalSystems
  predictsFiniteNuclearDensity := framework.predictsFiniteNuclearDensity
  predictsAtomicShellOscillations := framework.predictsAtomicShellOscillations

theorem representative_readouts_are_preserved
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (state : State) (potential : Potential) :
    (onClasses framework relation invariant).densityOf (Quotient.mk relation state) = framework.densityOf state ∧
      (onClasses framework relation invariant).StateEnergyUnder potential (Quotient.mk relation state) =
        framework.StateEnergyUnder potential state ∧
      ((onClasses framework relation invariant).groundStateFor (Quotient.mk relation state) potential ↔
        framework.groundStateFor state potential) ∧
      ((onClasses framework relation invariant).nondegenerateGroundStateFor (Quotient.mk relation state) potential ↔
        framework.nondegenerateGroundStateFor state potential) :=
  ⟨rfl, rfl, Iff.rfl, Iff.rfl⟩

theorem density_representability_is_unchanged
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (density : Density) (number : Nat) :
    (onClasses framework relation invariant).DensityRepresentableAtParticleNumber density number ↔
      framework.DensityRepresentableAtParticleNumber density number := by
  constructor
  · rintro ⟨state, potential, ground, nondegenerate, sameDensity, particleNumber⟩
    induction state using Quotient.inductionOn with
    | h state => exact ⟨state, potential, ground, nondegenerate, sameDensity, particleNumber⟩
  · rintro ⟨state, potential, ground, nondegenerate, sameDensity, particleNumber⟩
    exact ⟨Quotient.mk relation state, potential, ground, nondegenerate, sameDensity, particleNumber⟩

def StrictVariationUpTo (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) : Prop :=
  ∀ correct candidate potential,
    framework.groundStateFor correct potential →
      framework.nondegenerateGroundStateFor correct potential →
        framework.particleNumber (framework.densityOf correct) = framework.particleNumber (framework.densityOf candidate) →
          ¬relation.r correct candidate → framework.groundEnergy potential < framework.StateEnergyUnder potential candidate

def NonconstantSeparationUpTo (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) : Prop :=
  ∀ left right leftPotential rightPotential,
    framework.groundStateFor left leftPotential → framework.groundStateFor right rightPotential →
      ¬framework.potentialsDifferOnlyByConstant leftPotential rightPotential → ¬relation.r left right

def NondegenerateUniquenessUpTo (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) : Prop :=
  ∀ correct candidate potential,
    framework.groundStateFor correct potential → framework.nondegenerateGroundStateFor correct potential →
      framework.groundStateFor candidate potential → relation.r correct candidate

theorem class_energy_equation
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (equation : framework.GroundStateEnergyEquation) :
    (onClasses framework relation invariant).GroundStateEnergyEquation := by
  intro state
  induction state using Quotient.inductionOn with
  | h state => exact equation state

theorem class_strict_variation
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (variation : StrictVariationUpTo framework relation) :
    (onClasses framework relation invariant).StrictNondegenerateVariationalPrinciple := by
  intro correct candidate
  induction correct using Quotient.inductionOn with
  | h correct =>
    induction candidate using Quotient.inductionOn with
    | h candidate =>
      intro potential ground nondegenerate number distinct
      exact variation correct candidate potential ground nondegenerate number (fun same => distinct (Quotient.sound same))

theorem class_nonconstant_separation
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (separation : NonconstantSeparationUpTo framework relation) :
    (onClasses framework relation invariant).NonconstantPotentialsGiveDistinctGroundStates := by
  intro left right
  induction left using Quotient.inductionOn with
  | h left =>
    induction right using Quotient.inductionOn with
    | h right =>
      intro leftPotential rightPotential leftGround rightGround nonconstant same
      exact separation left right leftPotential rightPotential leftGround rightGround nonconstant (Quotient.exact same)

theorem class_nondegenerate_uniqueness
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (unique : NondegenerateUniquenessUpTo framework relation) :
    (onClasses framework relation invariant).NondegenerateGroundStateUniqueness := by
  intro correct candidate
  induction correct using Quotient.inductionOn with
  | h correct =>
    induction candidate using Quotient.inductionOn with
    | h candidate =>
      intro potential ground nondegenerate candidateGround
      exact Quotient.sound (unique correct candidate potential ground nondegenerate candidateGround)

theorem class_constant_shift_preserves_ground_states
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (preserves : framework.ConstantShiftPreservesGroundStates) :
    (onClasses framework relation invariant).ConstantShiftPreservesGroundStates := by
  intro state
  induction state using Quotient.inductionOn with
  | h state => exact preserves state

/-- Apply the original strict-variational argument to actual classes, then
read its equality back as the declared relation on representatives. -/
theorem density_determines_ground_state_up_to_equivalence
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (left right : State) (particleNumber : Nat)
    (leftAdmissible : framework.NondegenerateGroundStateAtParticleNumber left particleNumber)
    (rightAdmissible : framework.NondegenerateGroundStateAtParticleNumber right particleNumber)
    (sameDensity : framework.densityOf left = framework.densityOf right)
    (separation : NonconstantSeparationUpTo framework relation)
    (energyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation : framework.PotentialEnergyDifferenceEquation)
    (variation : StrictVariationUpTo framework relation)
    (shiftPreserves : framework.ConstantShiftPreservesGroundStates)
    (unique : NondegenerateUniquenessUpTo framework relation) : relation.r left right := by
  apply Quotient.exact
  exact (onClasses framework relation invariant).same_density_determines_nondegenerate_ground_state
    (Quotient.mk relation left) (Quotient.mk relation right) particleNumber
    leftAdmissible rightAdmissible sameDensity
    (class_nonconstant_separation framework relation invariant separation)
    (class_energy_equation framework relation invariant energyEquation) differenceEquation
    (class_strict_variation framework relation invariant variation)
    (class_constant_shift_preserves_ground_states framework relation invariant shiftPreserves)
    (class_nondegenerate_uniqueness framework relation invariant unique)

theorem class_density_determination_is_nonvacuous
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (selected : State) (particleNumber : Nat)
    (admissible : framework.NondegenerateGroundStateAtParticleNumber selected particleNumber)
    (separation : NonconstantSeparationUpTo framework relation)
    (energyEquation : framework.GroundStateEnergyEquation)
    (differenceEquation : framework.PotentialEnergyDifferenceEquation)
    (variation : StrictVariationUpTo framework relation)
    (shiftPreserves : framework.ConstantShiftPreservesGroundStates)
    (unique : NondegenerateUniquenessUpTo framework relation) :
    (onClasses framework relation invariant).toDeterminationContext.ReducedDeterminesFullAt particleNumber :=
  (onClasses framework relation invariant).nondegenerate_density_uniqueness_realizes_restricted_determination
    particleNumber (Quotient.mk relation selected) admissible
    (class_nonconstant_separation framework relation invariant separation)
    (class_energy_equation framework relation invariant energyEquation) differenceEquation
    (class_strict_variation framework relation invariant variation)
    (class_constant_shift_preserves_ground_states framework relation invariant shiftPreserves)
    (class_nondegenerate_uniqueness framework relation invariant unique)

theorem class_universal_functional
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation) (number : Nat)
    (universal : framework.UniversalFunctionalConstructionAtParticleNumber number) :
    (onClasses framework relation invariant).UniversalFunctionalConstructionAtParticleNumber number := by
  intro state
  induction state using Quotient.inductionOn with
  | h state => exact universal state

theorem class_wavefunction_variation
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (variation : framework.WavefunctionVariationalPrinciple) :
    (onClasses framework relation invariant).WavefunctionVariationalPrinciple := by
  intro correct candidate
  induction correct using Quotient.inductionOn with
  | h correct =>
    induction candidate using Quotient.inductionOn with
    | h candidate => exact variation correct candidate

theorem class_ground_density_realizes_variational_principle
    (framework : DensityFunctionalFramework Potential State Density Approximation)
    (relation : Setoid State) (invariant : Invariant framework relation)
    (correct : State) (potential : Potential) (number : Nat)
    (ground : framework.groundStateFor correct potential)
    (nondegenerate : framework.nondegenerateGroundStateFor correct potential)
    (particleNumber : framework.particleNumber (framework.densityOf correct) = number)
    (energy : framework.GroundStateEnergyAt correct potential)
    (universal : framework.UniversalFunctionalConstructionAtParticleNumber number)
    (variation : framework.WavefunctionVariationalPrinciple) :
    (onClasses framework relation invariant).GroundDensityVariationalPrinciple
      (Quotient.mk relation correct) potential number :=
  (onClasses framework relation invariant).ground_density_realizes_variational_principle
    (Quotient.mk relation correct) potential number ground nondegenerate particleNumber energy
    (class_universal_functional framework relation invariant number universal)
    (class_wavefunction_variation framework relation invariant variation)

end PhysicsLogic.Papers.HohenbergKohn1964.GroundStateQuotient
