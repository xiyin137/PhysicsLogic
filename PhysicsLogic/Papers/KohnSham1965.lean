import PhysicsLogic.Framework.DensityFunctional
import PhysicsLogic.Framework.CanonicalGibbsNormalization
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Kohn and Sham's 1965 Self-Consistent Equations

This file formalizes the logical content of the original six-page Physical
Review paper. The exact Hohenberg-Kohn variational input is separated from the
local-density approximation, the Hartree-Fock-like nonlocal alternative, the
finite-temperature and spin extensions, the gradient and rapid-oscillation
analyses, and the exact formulation stated in the note added in proof.

The finite-N ground-state realization uses complex spin orbitals, actual
Coulomb integrals, weak kinetic-domain conditions, density functional
variations, and separately qualified local and nonlocal functionals. The
local orbital equations and energy accounting are derived from lower
calculus and noninteracting-reference inputs. Analytic existence,
representability, uniform-gas inputs, response kernels, and asymptotic
estimates remain explicit hypotheses; infinite-system limits are not proved.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.KohnSham1965

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology

namespace OrbitalPhysics

abbrev Position := EuclideanSpace Real (Fin 3)
abbrev Density := Position → Real
abbrev SpinOrbital := Fin 2 → Position → Complex

def laplacian (wave : Position → Complex) (position : Position) : Complex :=
  ∑ component : Fin 3,
    fderiv Real (fun point => fderiv Real wave point (EuclideanSpace.single component 1))
      position (EuclideanSpace.single component 1)

def kineticAction (wave : SpinOrbital) (spin : Fin 2) (position : Position) : Complex :=
  -(1 / 2 : Complex) * laplacian (wave spin) position

def orbitalDensity (wave : SpinOrbital) (position : Position) : Real :=
  ∑ spin : Fin 2, Complex.normSq (wave spin position)

def normMass (wave : SpinOrbital) : Real := ∫ position, orbitalDensity wave position

def overlapDensity (left right : SpinOrbital) (position : Position) : Complex :=
  ∑ spin : Fin 2, conj (left spin position) * right spin position

def overlap (left right : SpinOrbital) : Complex := ∫ position, overlapDensity left right position

def kineticDensity (wave : SpinOrbital) (position : Position) : Real :=
  ∑ spin : Fin 2, (conj (wave spin position) * kineticAction wave spin position).re

def kineticEnergy (wave : SpinOrbital) : Real := ∫ position, kineticDensity wave position

/-- A domain condition, not merely the totalized value of a second derivative. -/
def WeakKineticDomainAt (wave : SpinOrbital) : Prop :=
  ∀ spin,
    Integrable (fun position => Complex.normSq (wave spin position)) ∧
      Integrable (fun position => Complex.normSq (kineticAction wave spin position)) ∧
        ∀ test : Position → Complex, ContDiff Real ⊤ test → HasCompactSupport test →
          Integrable (fun position => conj (test position) * kineticAction wave spin position) ∧
            Integrable (fun position => conj (-(1 / 2 : Complex) * laplacian test position) * wave spin position) ∧
              (∫ position, conj (test position) * kineticAction wave spin position) =
                ∫ position, conj (-(1 / 2 : Complex) * laplacian test position) * wave spin position

def potentialEnergy (potential density : Density) : Real := ∫ position, potential position * density position

def hartreePotential (density : Density) (position : Position) : Real :=
  ∫ other, density other / ‖position - other‖

def hartreeEnergy (density : Density) : Real := (1 / 2) * potentialEnergy (hartreePotential density) density

def localExchangeCorrelationEnergy (perParticle : Real → Real) (density : Density) : Real :=
  ∫ position, density position * perParticle (density position)

def localChemicalPotential (perParticle : Real → Real) (density : Real) : Real :=
  deriv (fun value => value * perParticle value) density

def effectivePotential (external density correction : Density) : Density :=
  fun position => external position + hartreePotential density position + correction position

def totalEnergy (external density : Density) (kinetic exchangeCorrelation : Real) : Real :=
  potentialEnergy external density + hartreeEnergy density + kinetic + exchangeCorrelation

structure Family where
  count : Nat
  wave : Fin count → SpinOrbital

namespace Family

def density (family : Family) : Density := fun position => ∑ orbital, orbitalDensity (family.wave orbital) position

def kinetic (family : Family) : Real := ∑ orbital, kineticEnergy (family.wave orbital)

def densityMatrix (family : Family) (leftSpin : Fin 2) (left : Position) (rightSpin : Fin 2) (right : Position) : Complex :=
  ∑ orbital, family.wave orbital leftSpin left * conj (family.wave orbital rightSpin right)

def exchangeAction (family : Family) (wave : SpinOrbital) (spin : Fin 2) (position : Position) : Complex :=
  -∫ other, ∑ otherSpin : Fin 2,
    family.densityMatrix spin position otherSpin other * wave otherSpin other / (‖position - other‖ : Complex)

def exchangeEnergy (family : Family) : Real :=
  -(1 / 2) * ∫ position, ∫ other, (∑ spin : Fin 2, ∑ otherSpin : Fin 2,
    Complex.normSq (family.densityMatrix spin position otherSpin other)) / ‖position - other‖

def actionEnergy (family : Family) (action : Fin family.count → SpinOrbital) : Real :=
  ∑ orbital, ∫ position, ∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re

def HamiltonianEquationsAt (family : Family) (action : Fin family.count → SpinOrbital)
    (potential : Density) (energy : Fin family.count → Real) : Prop :=
  ∀ orbital spin, ∀ᵐ position,
    action orbital spin position + (potential position : Complex) * family.wave orbital spin position =
      (energy orbital : Complex) * family.wave orbital spin position

def ActionIntegrableAt (family : Family) (action : Fin family.count → SpinOrbital) (potential : Density) : Prop :=
  ∀ orbital,
    Integrable (fun position => ∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) ∧
      Integrable (fun position => potential position * orbitalDensity (family.wave orbital) position)

def nonlocalKineticAction (family : Family) (orbital : Fin family.count) : SpinOrbital :=
  fun spin position => kineticAction (family.wave orbital) spin position + family.exchangeAction (family.wave orbital) spin position

def FockIntegrableAt (family : Family) : Prop :=
  (∀ orbital spin, ∀ᵐ position, Integrable (fun other => ∑ otherSpin : Fin 2,
    family.densityMatrix spin position otherSpin other * family.wave orbital otherSpin other / (‖position - other‖ : Complex))) ∧
      Integrable (fun position => ∫ other, (∑ spin : Fin 2, ∑ otherSpin : Fin 2,
        Complex.normSq (family.densityMatrix spin position otherSpin other)) / ‖position - other‖) ∧
        (∀ᵐ position, Integrable (fun other => (∑ spin : Fin 2, ∑ otherSpin : Fin 2,
          Complex.normSq (family.densityMatrix spin position otherSpin other)) / ‖position - other‖))

def FockContractionAt (family : Family) : Prop :=
  family.FockIntegrableAt ∧
    family.actionEnergy family.nonlocalKineticAction = family.kinetic + 2 * family.exchangeEnergy

def NormalizedAt (family : Family) : Prop :=
  0 < family.count ∧ ∀ orbital, Integrable (orbitalDensity (family.wave orbital)) ∧ normMass (family.wave orbital) = 1

def OrthonormalAt (family : Family) : Prop :=
  family.NormalizedAt ∧ ∀ left right, left ≠ right →
    Integrable (overlapDensity (family.wave left) (family.wave right)) ∧
      overlap (family.wave left) (family.wave right) = 0

def SchrodingerEquationsAt (family : Family) (potential : Density) (energy : Fin family.count → Real) : Prop :=
  ∀ orbital spin, ∀ᵐ position,
    kineticAction (family.wave orbital) spin position + (potential position : Complex) * family.wave orbital spin position =
      (energy orbital : Complex) * family.wave orbital spin position

def EnergyIntegrableAt (family : Family) (potential : Density) : Prop :=
  ∀ orbital, Integrable (kineticDensity (family.wave orbital)) ∧
    Integrable (fun position => potential position * orbitalDensity (family.wave orbital) position)

theorem density_is_nonnegative (family : Family) (position : Position) : 0 ≤ family.density position := by
  apply Finset.sum_nonneg
  intro orbital _
  apply Finset.sum_nonneg
  intro spin _
  exact Complex.normSq_nonneg _

theorem normalization_gives_the_actual_electron_count (family : Family) (normalized : family.NormalizedAt) :
    Integrable family.density ∧ (∫ position, family.density position) = family.count := by
  have integrable := integrable_finset_sum Finset.univ (fun orbital _ => (normalized.2 orbital).1)
  refine ⟨integrable, ?_⟩
  unfold density
  calc
    _ = ∑ orbital, normMass (family.wave orbital) :=
      integral_finset_sum Finset.univ (fun orbital _ => (normalized.2 orbital).1)
    _ = ∑ _orbital : Fin family.count, (1 : Real) := Finset.sum_congr rfl (fun orbital _ => (normalized.2 orbital).2)
    _ = _ := by simp

theorem a_constant_potential_shift_preserves_the_orbitals
    (family : Family) (potential : Density) (energy : Fin family.count → Real) (shift : Real)
    (equations : family.SchrodingerEquationsAt potential energy) :
    family.SchrodingerEquationsAt (fun position => potential position + shift) (fun orbital => energy orbital + shift) := by
  intro orbital spin
  filter_upwards [equations orbital spin] with position equation
  push_cast
  linear_combination equation

theorem the_orbital_equation_has_an_actual_density_weighted_identity
    (family : Family) (potential : Density) (energy : Fin family.count → Real)
    (equations : family.SchrodingerEquationsAt potential energy) (orbital : Fin family.count) :
    ∀ᵐ position, kineticDensity (family.wave orbital) position + potential position * orbitalDensity (family.wave orbital) position =
      energy orbital * orbitalDensity (family.wave orbital) position := by
  have allSpin := (Filter.eventually_all.mpr (equations orbital))
  filter_upwards [allSpin] with position equation
  have scalar (value : Real) (wave : Complex) :
      (conj wave * ((value : Complex) * wave)).re = value * Complex.normSq wave := by
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  have single (spin : Fin 2) :
      (conj (family.wave orbital spin position) * kineticAction (family.wave orbital) spin position).re +
        potential position * Complex.normSq (family.wave orbital spin position) =
          energy orbital * Complex.normSq (family.wave orbital spin position) := by
    have multiplied := congrArg (fun value : Complex => (conj (family.wave orbital spin position) * value).re)
      (equation spin)
    simpa only [mul_add, Complex.add_re, scalar] using multiplied
  simpa only [kineticDensity, orbitalDensity, Finset.sum_add_distrib, Finset.mul_sum] using
    Finset.sum_congr rfl (fun spin _ => single spin)

theorem a_normalized_orbital_energy_is_its_hamiltonian_expectation
    (family : Family) (potential : Density) (energy : Fin family.count → Real)
    (normalized : family.NormalizedAt) (integrable : family.EnergyIntegrableAt potential)
    (equations : family.SchrodingerEquationsAt potential energy) (orbital : Fin family.count) :
    energy orbital = kineticEnergy (family.wave orbital) + potentialEnergy potential (orbitalDensity (family.wave orbital)) := by
  have equality := family.the_orbital_equation_has_an_actual_density_weighted_identity potential energy equations orbital
  have integrated := integral_congr_ae equality
  have expectation : kineticEnergy (family.wave orbital) + potentialEnergy potential (orbitalDensity (family.wave orbital)) =
      energy orbital * normMass (family.wave orbital) := by
    calc
      _ = ∫ position, kineticDensity (family.wave orbital) position +
          potential position * orbitalDensity (family.wave orbital) position :=
        (integral_add (integrable orbital).1 (integrable orbital).2).symm
      _ = ∫ position, energy orbital * orbitalDensity (family.wave orbital) position := integrated
      _ = _ := integral_const_mul _ _
  rw [(normalized.2 orbital).2, mul_one] at expectation
  exact expectation.symm

theorem the_eigenvalue_sum_counts_the_full_effective_potential
    (family : Family) (potential : Density) (energy : Fin family.count → Real)
    (normalized : family.NormalizedAt) (integrable : family.EnergyIntegrableAt potential)
    (equations : family.SchrodingerEquationsAt potential energy) :
    (∑ orbital, energy orbital) = family.kinetic + potentialEnergy potential family.density := by
  have summed : (∑ orbital, energy orbital) =
      ∑ orbital, (kineticEnergy (family.wave orbital) + potentialEnergy potential (orbitalDensity (family.wave orbital))) :=
    Finset.sum_congr rfl (fun orbital _ =>
      family.a_normalized_orbital_energy_is_its_hamiltonian_expectation potential energy normalized integrable equations orbital)
  rw [Finset.sum_add_distrib] at summed
  have potentialSum : potentialEnergy potential family.density =
      ∑ orbital, potentialEnergy potential (orbitalDensity (family.wave orbital)) := by
    unfold potentialEnergy density
    simp_rw [Finset.mul_sum]
    exact integral_finset_sum Finset.univ (fun orbital _ => (integrable orbital).2)
  simpa only [kinetic, potentialSum] using summed

theorem the_actual_density_matrix_is_hermitian (family : Family)
    (leftSpin : Fin 2) (left : Position) (rightSpin : Fin 2) (right : Position) :
    conj (family.densityMatrix leftSpin left rightSpin right) = family.densityMatrix rightSpin right leftSpin left := by
  simp [densityMatrix, map_sum, map_mul, mul_comm]

theorem a_general_normalized_orbital_energy_is_its_actual_hamiltonian_expectation
    (family : Family) (action : Fin family.count → SpinOrbital)
    (potential : Density) (energy : Fin family.count → Real)
    (normalized : family.NormalizedAt) (integrable : family.ActionIntegrableAt action potential)
    (equations : family.HamiltonianEquationsAt action potential energy) :
    (∑ orbital, energy orbital) = family.actionEnergy action + potentialEnergy potential family.density := by
  have individual (orbital : Fin family.count) : energy orbital =
      (∫ position, ∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) +
        potentialEnergy potential (orbitalDensity (family.wave orbital)) := by
    have pointwise : ∀ᵐ position,
        (∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) +
          potential position * orbitalDensity (family.wave orbital) position =
            energy orbital * orbitalDensity (family.wave orbital) position := by
      filter_upwards [Filter.eventually_all.mpr (equations orbital)] with position equation
      have scalar (value : Real) (wave : Complex) :
          (conj wave * ((value : Complex) * wave)).re = value * Complex.normSq wave := by
        simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
        ring
      have single (spin : Fin 2) : (conj (family.wave orbital spin position) * action orbital spin position).re +
          potential position * Complex.normSq (family.wave orbital spin position) =
            energy orbital * Complex.normSq (family.wave orbital spin position) := by
        have multiplied := congrArg (fun value : Complex => (conj (family.wave orbital spin position) * value).re) (equation spin)
        simpa only [mul_add, Complex.add_re, scalar] using multiplied
      simpa only [orbitalDensity, Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_congr rfl (fun spin _ => single spin)
    have expectation :
        (∫ position, ∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) +
          potentialEnergy potential (orbitalDensity (family.wave orbital)) = energy orbital * normMass (family.wave orbital) := by
      calc
        _ = ∫ position, (∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) +
            potential position * orbitalDensity (family.wave orbital) position := (integral_add (integrable orbital).1 (integrable orbital).2).symm
        _ = ∫ position, energy orbital * orbitalDensity (family.wave orbital) position := integral_congr_ae pointwise
        _ = _ := integral_const_mul _ _
    rw [(normalized.2 orbital).2, mul_one] at expectation
    exact expectation.symm
  have summed : (∑ orbital, energy orbital) =
      ∑ orbital, ((∫ position, ∑ spin : Fin 2, (conj (family.wave orbital spin position) * action orbital spin position).re) +
        potentialEnergy potential (orbitalDensity (family.wave orbital))) := Finset.sum_congr rfl (fun orbital _ => individual orbital)
  rw [Finset.sum_add_distrib] at summed
  have potentialSum : potentialEnergy potential family.density = ∑ orbital, potentialEnergy potential (orbitalDensity (family.wave orbital)) := by
    unfold potentialEnergy density
    simp_rw [Finset.mul_sum]
    exact integral_finset_sum Finset.univ (fun orbital _ => (integrable orbital).2)
  simpa only [actionEnergy, potentialSum] using summed

theorem the_total_energy_removes_hartree_and_correction_double_counting
    (family : Family) (external correction : Density) (energy : Fin family.count → Real)
    (exchangeCorrelation : Real) (normalized : family.NormalizedAt)
    (integrable : family.EnergyIntegrableAt (effectivePotential external family.density correction))
    (externalIntegrable : Integrable (fun position => external position * family.density position))
    (hartreeIntegrable : Integrable (fun position => hartreePotential family.density position * family.density position))
    (correctionIntegrable : Integrable (fun position => correction position * family.density position))
    (equations : family.SchrodingerEquationsAt (effectivePotential external family.density correction) energy) :
    totalEnergy external family.density family.kinetic exchangeCorrelation =
      (∑ orbital, energy orbital) - hartreeEnergy family.density + exchangeCorrelation - potentialEnergy correction family.density := by
  have sumEquation := family.the_eigenvalue_sum_counts_the_full_effective_potential
    (effectivePotential external family.density correction) energy normalized integrable equations
  have split : potentialEnergy (effectivePotential external family.density correction) family.density =
      potentialEnergy external family.density + potentialEnergy (hartreePotential family.density) family.density +
        potentialEnergy correction family.density := by
    unfold potentialEnergy effectivePotential
    simp_rw [add_mul]
    calc
      _ = (∫ position, external position * family.density position +
          hartreePotential family.density position * family.density position) +
            ∫ position, correction position * family.density position :=
        integral_add (externalIntegrable.add hartreeIntegrable) correctionIntegrable
      _ = _ := by rw [integral_add externalIntegrable hartreeIntegrable]
  rw [split] at sumEquation
  dsimp [totalEnergy, hartreeEnergy]
  linarith

end Family

theorem local_chemical_potential_is_not_just_the_energy_per_particle
    (perParticle : Real → Real) (density : Real) (differentiable : DifferentiableAt Real perParticle density) :
    localChemicalPotential perParticle density = perParticle density + density * deriv perParticle density := by
  have derivative := (hasDerivAt_id density).mul differentiable.hasDerivAt
  simpa only [localChemicalPotential, one_mul] using derivative.deriv

theorem the_hartree_mean_is_twice_the_hartree_energy (density : Density) :
    potentialEnergy (hartreePotential density) density = 2 * hartreeEnergy density := by
  unfold hartreeEnergy
  ring

theorem a_potential_gauge_shift_changes_energy_by_charge
    (external density : Density) (shift : Real)
    (integrable : Integrable density)
    (externalIntegrable : Integrable (fun position => external position * density position)) :
    potentialEnergy (fun position => external position + shift) density =
      potentialEnergy external density + shift * ∫ position, density position := by
  unfold potentialEnergy
  simp_rw [add_mul]
  rw [integral_add externalIntegrable (integrable.const_mul shift), integral_const_mul]

def NumberDensityAt (density : Density) (number : Nat) : Prop :=
  Integrable density ∧ (∀ᵐ position, 0 ≤ density position) ∧ (∫ position, density position) = number

def densityVariation (density direction : Density) (parameter : Real) : Density :=
  fun position => density position + parameter * direction position

def AdmissibleDirectionAt (density : Density) (number : Nat) (representable : Density → Prop)
    (direction : Density) : Prop :=
  Integrable direction ∧ (∫ position, direction position) = 0 ∧
    ∃ radius : Real, 0 < radius ∧ ∀ parameter : Real, |parameter| < radius →
      NumberDensityAt (densityVariation density direction parameter) number ∧
        representable (densityVariation density direction parameter)

def StationaryFunctionalAt (functional : Density → Real) (density : Density) (number : Nat)
    (representable : Density → Prop) : Prop :=
  ∀ direction, AdmissibleDirectionAt density number representable direction →
    HasDerivAt (fun parameter => functional (densityVariation density direction parameter)) 0 0

/-- These physical energy integrals must exist, not merely have totalized values. -/
def LocalPotentialEnergyDomainAt (external : Density) (perParticle : Real → Real) (density : Density) : Prop :=
  Integrable (fun position => external position * density position) ∧
    (∀ᵐ position, Integrable (fun other => density other / ‖position - other‖)) ∧
      Integrable (fun position => hartreePotential density position * density position) ∧
        Integrable (fun position => density position * perParticle (density position))

/-- Energy integrals exist along admitted paths near zero; the scalar
potential is a genuine derivative at the selected density. -/
def LocalFunctionalDomainAt (external : Density) (perParticle : Real → Real)
    (density : Density) (number : Nat) (representable : Density → Prop) : Prop :=
  LocalPotentialEnergyDomainAt external perParticle density ∧
    (∀ᵐ position, HasDerivAt (fun value => value * perParticle value)
      (localChemicalPotential perParticle (density position)) (density position)) ∧
    ∀ direction, AdmissibleDirectionAt density number representable direction →
      ∃ radius : Real, 0 < radius ∧ ∀ parameter : Real, |parameter| < radius →
        LocalPotentialEnergyDomainAt external perParticle (densityVariation density direction parameter)

structure Reference where
  family : Family
  potential : Density
  energy : Fin family.count → Real

/-- Ground occupation is a variational condition on actual fermionic orbital
families; solving eigenvalue equations and counting orbitals is insufficient. -/
def Reference.LowestOccupiedAt (reference : Reference) : Prop :=
  ∀ candidate : Family, candidate.count = reference.family.count → candidate.OrthonormalAt →
    (∀ orbital, WeakKineticDomainAt (candidate.wave orbital)) → candidate.EnergyIntegrableAt reference.potential →
      reference.family.kinetic + potentialEnergy reference.potential reference.family.density ≤
        candidate.kinetic + potentialEnergy reference.potential candidate.density

def Reference.RealizesDensityAt (reference : Reference) (density : Density) (kinetic : Real) : Prop :=
  reference.family.OrthonormalAt ∧
    (∀ orbital, WeakKineticDomainAt (reference.family.wave orbital)) ∧
      reference.family.density = density ∧
        reference.family.SchrodingerEquationsAt reference.potential reference.energy ∧
          reference.family.kinetic = kinetic ∧ reference.family.EnergyIntegrableAt reference.potential ∧
            reference.LowestOccupiedAt

theorem Reference.a_realized_density_has_the_normalized_particle_number
    (reference : Reference) (density : Density) (kinetic : Real)
    (realization : reference.RealizesDensityAt density kinetic) :
    NumberDensityAt density reference.family.count := by
  have normalized := reference.family.normalization_gives_the_actual_electron_count realization.1.1
  rw [← realization.2.2.1]
  exact ⟨normalized.1, Filter.Eventually.of_forall reference.family.density_is_nonnegative, normalized.2⟩

structure VariationData where
  density : Density
  number : Nat
  external : Density
  referencePotential : Density
  correctionFunctional : Density → Real
  correctionPotential : Density
  kineticFunctional : Density → Real
  kineticDerivative : Density
  representable : Density → Prop

namespace VariationData

def localPotential (data : VariationData) : Density :=
  effectivePotential data.external data.density data.correctionPotential

def localEnergy (data : VariationData) (density : Density) : Real :=
  totalEnergy data.external density (data.kineticFunctional density) (data.correctionFunctional density)

def AdmissibleDirectionAt (data : VariationData) (direction : Density) : Prop :=
  OrbitalPhysics.AdmissibleDirectionAt data.density data.number data.representable direction

def StationaryAt (data : VariationData) : Prop :=
  StationaryFunctionalAt data.localEnergy data.density data.number data.representable

def LocalFirstVariationAt (data : VariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    HasDerivAt (fun parameter => data.localEnergy (densityVariation data.density direction parameter))
      (∫ position, direction position * (data.kineticDerivative position + data.localPotential position)) 0

def FunctionalDerivativeAt (data : VariationData) (functional : Density → Real) (coefficient : Density) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    Integrable (fun position => direction position * coefficient position) ∧
      HasDerivAt (fun parameter => functional (densityVariation data.density direction parameter))
        (∫ position, direction position * coefficient position) 0

def ComponentVariationsAt (data : VariationData) : Prop :=
  data.FunctionalDerivativeAt (potentialEnergy data.external) data.external ∧
    data.FunctionalDerivativeAt hartreeEnergy (hartreePotential data.density) ∧
      data.FunctionalDerivativeAt data.kineticFunctional data.kineticDerivative ∧
        data.FunctionalDerivativeAt data.correctionFunctional data.correctionPotential

theorem separate_functional_derivatives_give_the_actual_total_energy_variation
    (data : VariationData) (components : data.ComponentVariationsAt) : data.LocalFirstVariationAt := by
  intro direction admitted
  have external := components.1 direction admitted
  have hartree := components.2.1 direction admitted
  have kinetic := components.2.2.1 direction admitted
  have correction := components.2.2.2 direction admitted
  have combined := ((external.2.add hartree.2).add kinetic.2).add correction.2
  have integralValue :
      (∫ position, direction position * (data.kineticDerivative position + data.localPotential position)) =
        ((∫ position, direction position * data.external position) +
          (∫ position, direction position * hartreePotential data.density position) +
          (∫ position, direction position * data.kineticDerivative position) +
          (∫ position, direction position * data.correctionPotential position)) := by
    calc
      _ = ∫ position, ((direction position * data.external position +
          direction position * hartreePotential data.density position) +
          direction position * data.kineticDerivative position) + direction position * data.correctionPotential position :=
        integral_congr_ae (Filter.Eventually.of_forall (fun position => by dsimp [localPotential, effectivePotential]; ring))
      _ = (∫ position, (direction position * data.external position +
          direction position * hartreePotential data.density position) + direction position * data.kineticDerivative position) +
          ∫ position, direction position * data.correctionPotential position :=
        integral_add ((external.1.add hartree.1).add kinetic.1) correction.1
      _ = ((∫ position, direction position * data.external position +
          direction position * hartreePotential data.density position) +
          (∫ position, direction position * data.kineticDerivative position)) +
          ∫ position, direction position * data.correctionPotential position :=
        congrArg (fun value : Real => value + ∫ position, direction position * data.correctionPotential position)
          (integral_add (external.1.add hartree.1) kinetic.1)
      _ = _ := congrArg (fun value : Real => (value + (∫ position, direction position * data.kineticDerivative position)) +
          (∫ position, direction position * data.correctionPotential position)) (integral_add external.1 hartree.1)
  change HasDerivAt (fun parameter => data.localEnergy (densityVariation data.density direction parameter)) _ 0 at combined
  rw [← integralValue] at combined
  exact combined

def ReferenceEulerAt (data : VariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    (∫ position, direction position * (data.kineticDerivative position + data.referencePotential position)) = 0

def VariationIntegrableAt (data : VariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    Integrable (fun position => direction position * (data.kineticDerivative position + data.localPotential position)) ∧
      Integrable (fun position => direction position * (data.kineticDerivative position + data.referencePotential position))

/-- The constrained fundamental lemma is an explicit mathematical input.
It concerns the actual admitted density variations, not a named conclusion. -/
def FixedNumberSeparationAt (data : VariationData) : Prop :=
  ∀ difference : Density, LocallyIntegrable difference volume →
    (∀ direction, data.AdmissibleDirectionAt direction → (∫ position, direction position * difference position) = 0) →
      ∃ constant : Real, difference =ᵐ[volume] fun _ => constant

def potentialShift (data : VariationData) : Real :=
  potentialEnergy (fun position => data.localPotential position - data.referencePotential position) data.density / data.number

theorem an_actual_constrained_minimum_gives_stationarity_only_with_differentiability
    (data : VariationData)
    (minimum : ∀ candidate, NumberDensityAt candidate data.number → data.representable candidate →
      data.localEnergy data.density ≤ data.localEnergy candidate)
    (variation : data.LocalFirstVariationAt) : data.StationaryAt := by
  intro direction admitted
  obtain ⟨radius, positive, domain⟩ := admitted.2.2
  have localMinimum : IsLocalMin (fun parameter => data.localEnergy (densityVariation data.density direction parameter)) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Real) positive] with parameter near
    have small : |parameter| < radius := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using near
    have valid := domain parameter small
    have atZero : densityVariation data.density direction 0 = data.density := by
      funext position
      simp [densityVariation]
    rw [atZero]
    exact minimum _ valid.1 valid.2
  have derivative := variation direction admitted
  have zero := localMinimum.hasDerivAt_eq_zero derivative
  simpa only [zero] using derivative

theorem the_actual_stationary_derivative_gives_the_local_euler_integral
    (data : VariationData) (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt) :
    ∀ direction, data.AdmissibleDirectionAt direction →
      (∫ position, direction position * (data.kineticDerivative position + data.localPotential position)) = 0 := by
  intro direction admitted
  exact (variation direction admitted).unique (stationary direction admitted)

theorem comparing_the_two_euler_integrals_retains_fixed_number_variations
    (data : VariationData) (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt) :
    ∀ direction, data.AdmissibleDirectionAt direction →
      (∫ position, direction position * (data.localPotential position - data.referencePotential position)) = 0 := by
  intro direction admitted
  have localEquation := data.the_actual_stationary_derivative_gives_the_local_euler_integral stationary variation direction admitted
  have external := reference direction admitted
  calc
    _ = ∫ position, (direction position * (data.kineticDerivative position + data.localPotential position) -
        direction position * (data.kineticDerivative position + data.referencePotential position)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun position => by ring))
    _ = (∫ position, direction position * (data.kineticDerivative position + data.localPotential position)) -
        ∫ position, direction position * (data.kineticDerivative position + data.referencePotential position) :=
      integral_sub (integrable direction admitted).1 (integrable direction admitted).2
    _ = 0 := by rw [localEquation, external]; ring

theorem fixed_number_stationarity_determines_a_potential_only_up_to_a_constant
    (data : VariationData) (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt)
    (separation : data.FixedNumberSeparationAt)
    (locallyIntegrable : LocallyIntegrable (fun position => data.localPotential position - data.referencePotential position) volume) :
    ∃ constant : Real, data.localPotential =ᵐ[volume] fun position => data.referencePotential position + constant := by
  obtain ⟨constant, equal⟩ := separation _ locallyIntegrable
    (data.comparing_the_two_euler_integrals_retains_fixed_number_variations stationary variation reference integrable)
  refine ⟨constant, ?_⟩
  filter_upwards [equal] with position equality
  linarith

theorem the_potential_gauge_constant_is_fixed_by_the_density_mean
    (data : VariationData) (positive : 0 < data.number) (density : NumberDensityAt data.density data.number)
    (constant : Real) (equal : data.localPotential =ᵐ[volume] fun position => data.referencePotential position + constant) :
    data.potentialShift = constant := by
  have pointwise : (fun position => (data.localPotential position - data.referencePotential position) * data.density position) =ᵐ[volume]
      fun position => constant * data.density position := by
    filter_upwards [equal] with position equality
    rw [equality]
    ring
  have integrated : potentialEnergy (fun position => data.localPotential position - data.referencePotential position) data.density =
      constant * data.number := by
    calc
      _ = ∫ position, constant * data.density position := integral_congr_ae pointwise
      _ = constant * ∫ position, data.density position := integral_const_mul _ _
      _ = _ := by rw [density.2.2]
  unfold potentialShift
  rw [integrated]
  have nonzero : (data.number : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  field_simp [nonzero]

theorem the_normalized_stationary_density_identifies_the_selected_gauge_shift
    (data : VariationData) (positive : 0 < data.number) (density : NumberDensityAt data.density data.number)
    (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt)
    (separation : data.FixedNumberSeparationAt)
    (locallyIntegrable : LocallyIntegrable (fun position => data.localPotential position - data.referencePotential position) volume) :
    data.localPotential =ᵐ[volume] fun position => data.referencePotential position + data.potentialShift := by
  obtain ⟨constant, equal⟩ := data.fixed_number_stationarity_determines_a_potential_only_up_to_a_constant
    stationary variation reference integrable separation locallyIntegrable
  rw [data.the_potential_gauge_constant_is_fixed_by_the_density_mean positive density constant equal]
  exact equal

theorem the_noninteracting_reference_transfers_to_the_self_consistent_local_equations
    (data : VariationData) (family : Family) (energy : Fin family.count → Real)
    (referenceEquations : family.SchrodingerEquationsAt data.referencePotential energy)
    (positive : 0 < data.number) (density : NumberDensityAt data.density data.number)
    (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt)
    (separation : data.FixedNumberSeparationAt)
    (locallyIntegrable : LocallyIntegrable (fun position => data.localPotential position - data.referencePotential position) volume) :
    family.SchrodingerEquationsAt data.localPotential (fun orbital => energy orbital + data.potentialShift) := by
  have potential := data.the_normalized_stationary_density_identifies_the_selected_gauge_shift positive density
    stationary variation reference integrable separation locallyIntegrable
  have equations := family.a_constant_potential_shift_preserves_the_orbitals data.referencePotential energy data.potentialShift referenceEquations
  intro orbital spin
  filter_upwards [potential, equations orbital spin] with position equality equation
  simpa only [equality] using equation

end VariationData

end OrbitalPhysics

universe
  uPotential uGroundState uDensity uPosition uOrbital uRegime
  uTemperature uField uMagnetization

/-- Typed token for Kohn and Sham's imported exact density-minimum input. -/
inductive KohnShamGroundDensitySource where
  | importedHohenbergKohnVariationalFoundation
deriving DecidableEq, Repr

/--
Paper-local ground-state data with actual three-dimensional complex spin
orbitals. Exact and approximate functionals have separate definitions, and
all Coulomb and density readouts are computed from the selected functions.
-/
structure GroundStateFramework
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity)
    (Regime : Type uRegime) where
  densityOf : GroundState → Density
  particleNumber : Density → Nat
  groundEnergy : Potential → Real
  densityAt : Density → OrbitalPhysics.Density
  externalPotentialAt : Potential → OrbitalPhysics.Density
  universalDensityFunctional : OrbitalPhysics.Density → Real
  kineticDensityFunctional : OrbitalPhysics.Density → Real
  exchangeDensityFunctional : OrbitalPhysics.Density → Real
  uniformGasExchangePerParticle : Real → Real
  uniformGasCorrelationPerParticle : Real → Real
  exactExchangeCorrelationPotentialAt : Density → OrbitalPhysics.Density
  kineticFunctionalDerivativeAt : Density → OrbitalPhysics.Density
  referenceFor : Density → OrbitalPhysics.Reference
  nonlocalFamily : Potential → Density → OrbitalPhysics.Family
  nonlocalOrbitalEnergy : (potential : Potential) → (density : Density) →
    Fin (nonlocalFamily potential density).count → Real
  interactingRepresentableAt : OrbitalPhysics.Density → Nat → Prop
  approximateDensityFor : Potential → Density
  regimeOf : Potential → Density → Regime
  groundStateFor : GroundState → Potential → Prop
  nondegenerateGroundStateFor : GroundState → Potential → Prop
  slowlyVaryingDensity : Density → Prop
  highDensity : Density → Prop
  finiteElectronicSystem : Potential → Prop
  boundaryEffectsNegligible : Potential → Prop
  rapidDensityVariation : Density → Prop
  surfaceOrOverlapRegion : OrbitalPhysics.Position → Prop
  largeGapInsulatorRegime : Potential → Prop
  explicitExactExchangeCorrelationPotentialKnownFor : (Density → OrbitalPhysics.Density) → Prop
  densityCorrectThroughSecondGradientOrder : Potential → Density → Prop
  exchangeCorrelationErrorNegligibleRelativeToKinetic : Potential → Density → Prop
  localApproximationReliableAt : Potential → Density → Prop
  nonlocalExchangeSurfaceBehaviorImproved : Potential → Density → Prop
  localCorrelationSurfaceDescriptionReliable : Potential → Density → Prop

/-- The physical ground-state system represented by one exact-density model. -/
structure KohnShamGroundSystem
    (Potential : Type uPotential)
    (GroundState : Type uGroundState) where
  state : GroundState
  potential : Potential
  particleNumber : Nat

namespace GroundStateFramework

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}
  {Regime : Type uRegime}

def potentialEnergy (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Real :=
  OrbitalPhysics.potentialEnergy (framework.externalPotentialAt potential) (framework.densityAt density)

def hartreeEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  OrbitalPhysics.hartreeEnergy (framework.densityAt density)

def universalFunctional (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  framework.universalDensityFunctional (framework.densityAt density)

def noninteractingKineticEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  framework.kineticDensityFunctional (framework.densityAt density)

def exactExchangeCorrelationEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  framework.universalFunctional density - framework.noninteractingKineticEnergy density

def uniformGasExchangeCorrelationPerParticle (framework : GroundStateFramework Potential GroundState Density Regime) : Real → Real :=
  fun density => framework.uniformGasExchangePerParticle density + framework.uniformGasCorrelationPerParticle density

def localExchangeCorrelationEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  OrbitalPhysics.localExchangeCorrelationEnergy framework.uniformGasExchangeCorrelationPerParticle (framework.densityAt density)

def uniformGasExchangeCorrelationIntegral (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  OrbitalPhysics.localExchangeCorrelationEnergy framework.uniformGasExchangeCorrelationPerParticle (framework.densityAt density)

def exactExchangeEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  framework.exchangeDensityFunctional (framework.densityAt density)

def localCorrelationEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  OrbitalPhysics.localExchangeCorrelationEnergy framework.uniformGasCorrelationPerParticle (framework.densityAt density)

def hartreePotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : OrbitalPhysics.Density :=
  OrbitalPhysics.hartreePotential (framework.densityAt density)

def exchangeCorrelationChemicalPotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : OrbitalPhysics.Density :=
  fun position => OrbitalPhysics.localChemicalPotential framework.uniformGasExchangeCorrelationPerParticle (framework.densityAt density position)

def correlationChemicalPotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : OrbitalPhysics.Density :=
  fun position => OrbitalPhysics.localChemicalPotential framework.uniformGasCorrelationPerParticle (framework.densityAt density position)

def localEffectivePotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : OrbitalPhysics.Density :=
  OrbitalPhysics.effectivePotential (framework.externalPotentialAt potential) (framework.densityAt density)
    (framework.exchangeCorrelationChemicalPotentialAt density)

def exactEffectivePotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : OrbitalPhysics.Density :=
  OrbitalPhysics.effectivePotential (framework.externalPotentialAt potential) (framework.densityAt density)
    (framework.exactExchangeCorrelationPotentialAt density)

def nonlocalMultiplicationPotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : OrbitalPhysics.Density :=
  OrbitalPhysics.effectivePotential (framework.externalPotentialAt potential) (framework.densityAt density)
    (framework.correlationChemicalPotentialAt density)

def exchangeCorrelationDoubleCountingCorrection (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Real :=
  OrbitalPhysics.potentialEnergy (framework.exchangeCorrelationChemicalPotentialAt density) (framework.densityAt density) -
    framework.localExchangeCorrelationEnergy density

def densityRepresentableAtParticleNumber (framework : GroundStateFramework Potential GroundState Density Regime)
    (density : Density) (number : Nat) : Prop :=
  framework.particleNumber density = number ∧ OrbitalPhysics.NumberDensityAt (framework.densityAt density) number ∧
    framework.interactingRepresentableAt (framework.densityAt density) number

def localVariationData (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : OrbitalPhysics.VariationData where
  density := framework.densityAt density
  number := framework.particleNumber density
  external := framework.externalPotentialAt potential
  referencePotential := (framework.referenceFor density).potential
  correctionFunctional := OrbitalPhysics.localExchangeCorrelationEnergy framework.uniformGasExchangeCorrelationPerParticle
  correctionPotential := framework.exchangeCorrelationChemicalPotentialAt density
  kineticFunctional := framework.kineticDensityFunctional
  kineticDerivative := framework.kineticFunctionalDerivativeAt density
  representable := fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density)

def exactVariationData (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : OrbitalPhysics.VariationData where
  density := framework.densityAt density
  number := framework.particleNumber density
  external := framework.externalPotentialAt potential
  referencePotential := (framework.referenceFor density).potential
  correctionFunctional := fun candidate => framework.universalDensityFunctional candidate - framework.kineticDensityFunctional candidate
  correctionPotential := framework.exactExchangeCorrelationPotentialAt density
  kineticFunctional := framework.kineticDensityFunctional
  kineticDerivative := framework.kineticFunctionalDerivativeAt density
  representable := fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density)

def localApproximateStationaryAt (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : Prop :=
  (framework.localVariationData potential density).StationaryAt

def nonlocalRawEnergy (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : OrbitalPhysics.Density) : Real :=
  OrbitalPhysics.totalEnergy (framework.externalPotentialAt potential) density (framework.kineticDensityFunctional density)
    (framework.exchangeDensityFunctional density + OrbitalPhysics.localExchangeCorrelationEnergy framework.uniformGasCorrelationPerParticle density)

def nonlocalApproximateStationaryAt (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density) : Prop :=
  OrbitalPhysics.StationaryFunctionalAt (framework.nonlocalRawEnergy potential) (framework.densityAt density)
    (framework.particleNumber density) (fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density))

def occupiedFamily (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : OrbitalPhysics.Family :=
  (framework.referenceFor density).family

def orbitalEnergy (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) (orbital : Fin (framework.occupiedFamily density).count) : Real :=
  (framework.referenceFor density).energy orbital + (framework.localVariationData potential density).potentialShift

def exactOrbitalEnergy (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) (orbital : Fin (framework.occupiedFamily density).count) : Real :=
  (framework.referenceFor density).energy orbital + (framework.exactVariationData potential density).potentialShift

def fermiMomentumAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) (position : OrbitalPhysics.Position) : Real :=
  Real.rpow (3 * Real.pi ^ 2 * framework.densityAt density position) (1 / 3 : Real)

def slaterExchangePotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) (position : OrbitalPhysics.Position) : Real :=
  -(3 / (2 * Real.pi)) * framework.fermiMomentumAt density position

def kohnShamExchangePotentialAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) (position : OrbitalPhysics.Position) : Real :=
  OrbitalPhysics.localChemicalPotential framework.uniformGasExchangePerParticle (framework.densityAt density position)

/-- The note's formal potential is a derivative of the same exact functional,
on the admitted fixed-number density variations. No evaluation algorithm is asserted. -/
def ExactFunctionalDerivativeAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.exactVariationData potential density).FunctionalDerivativeAt
    (fun candidate => framework.universalDensityFunctional candidate - framework.kineticDensityFunctional candidate)
    (framework.exactExchangeCorrelationPotentialAt density)

def ExactKineticAndCoulombVariationsAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  let data := framework.exactVariationData potential density
  data.FunctionalDerivativeAt (OrbitalPhysics.potentialEnergy data.external) data.external ∧
    data.FunctionalDerivativeAt OrbitalPhysics.hartreeEnergy (OrbitalPhysics.hartreePotential data.density) ∧
      data.FunctionalDerivativeAt data.kineticFunctional data.kineticDerivative

def ExplicitExactExchangeCorrelationPotentialKnown
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime) : Prop :=
  framework.explicitExactExchangeCorrelationPotentialKnownFor
    framework.exactExchangeCorrelationPotentialAt

def ExactTotalEnergy
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Real :=
  framework.potentialEnergy potential density +
    (framework.hartreeEnergy density +
      framework.universalFunctional density)

def LocalApproximateTotalEnergy
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Real :=
  framework.potentialEnergy potential density +
    (framework.hartreeEnergy density +
      (framework.noninteractingKineticEnergy density +
        framework.localExchangeCorrelationEnergy density))

/-- Equation (2.2), before the local approximation is made. -/
def ExactUniversalDecomposition
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime) : Prop :=
  ∀ density,
    framework.universalFunctional density =
      framework.noninteractingKineticEnergy density +
        framework.exactExchangeCorrelationEnergy density

/-- Equation (2.3), as the selected local approximation formula. -/
def LocalExchangeCorrelationFormula
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime) : Prop :=
  ∀ density,
    framework.localExchangeCorrelationEnergy density =
      framework.uniformGasExchangeCorrelationIntegral density

/--
The exact Hohenberg-Kohn input quoted at equation (2.1): the correct density
attains the physical ground energy and minimizes the exact functional over the
paper's declared representable fixed-particle-number domain.
-/
def HohenbergKohnVariationalFoundation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime) : Prop :=
  ∀ state potential particleNumber,
    framework.groundStateFor state potential →
      framework.nondegenerateGroundStateFor state potential →
        framework.particleNumber (framework.densityOf state) =
            particleNumber →
          framework.densityRepresentableAtParticleNumber
              (framework.densityOf state) particleNumber ∧
            framework.ExactTotalEnergy potential (framework.densityOf state) =
                framework.groundEnergy potential ∧
              ∀ candidateDensity,
                framework.densityRepresentableAtParticleNumber
                    candidateDensity particleNumber →
                  framework.ExactTotalEnergy
                      potential (framework.densityOf state) ≤
                    framework.ExactTotalEnergy potential candidateDensity

/--
Raw source premises interpreting Kohn and Sham's exact density-minimum token.
Equation (2.1) is retained explicitly as an imported Hohenberg-Kohn
foundation together with the selected ground-state setup; no independent
Kohn-Sham derivation or established shared endpoint is inserted.
-/
def KohnShamGroundDensitySourceObtains
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    KohnShamGroundDensitySource -> Prop
  | .importedHohenbergKohnVariationalFoundation =>
      framework.groundStateFor state potential ∧
        framework.nondegenerateGroundStateFor state potential ∧
          framework.particleNumber (framework.densityOf state) =
              particleNumber ∧
            framework.HohenbergKohnVariationalFoundation

def toSharedDensityFunctionalContext
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    PhysicsLogic.Framework.DensityFunctionalContext
      Potential GroundState Density where
  selectedState := selectedState
  selectedPotential := selectedPotential
  selectedParticleNumber := selectedParticleNumber
  densityOf := framework.densityOf
  particleNumber := framework.particleNumber
  groundStateAt := fun state potential particleNumber =>
    framework.groundStateFor state potential ∧
      framework.nondegenerateGroundStateFor state potential ∧
        framework.particleNumber (framework.densityOf state) =
          particleNumber
  admissibleDensityAt :=
    framework.densityRepresentableAtParticleNumber
  externalPotentialEnergy := framework.potentialEnergy
  universalInternalEnergy := fun density =>
    framework.hartreeEnergy density +
      framework.universalFunctional density
  physicalGroundEnergy := framework.groundEnergy

/-- The exact interacting ground-density model selected at equation (2.1). -/
def sharedGroundDensityModel
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    PhysicsLogic.Framework.GroundDensityModel
      Potential GroundState Density :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber).selectedModel

/--
The Kohn-Sham adapter retains the exact Hohenberg-Kohn semantics before any
orbital construction or local exchange-correlation approximation is added.
-/
theorem shared_ground_density_model_retains_exact_semantics
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.SelectedGroundDensitySemanticsAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) :=
  rfl

/--
The paper-local premises needed to ground the exact Hohenberg-Kohn input before
using energy attainment, minimization, or the later Kohn-Sham orbital route.
-/
def SharedGroundDensityGroundingSetup
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat) : Prop :=
  framework.groundStateFor state potential ∧
    framework.nondegenerateGroundStateFor state potential ∧
      framework.particleNumber (framework.densityOf state) = particleNumber ∧
        framework.densityRepresentableAtParticleNumber
          (framework.densityOf state) particleNumber

theorem paper_setup_realizes_shared_selected_ground_density_setup
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        state potential particleNumber) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.SelectedGroundDensitySetupAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) := by
  rcases groundingSetup with
    ⟨ground, nondegenerate, fixedParticleNumber, admissible⟩
  exact
    ⟨framework.shared_ground_density_model_retains_exact_semantics
        state potential particleNumber,
      ⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
        rfl, fixedParticleNumber, admissible⟩⟩

/-- Paper-local realization of every shared exact variational claim. -/
def SharedVariationalClaimAt
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (model :
      PhysicsLogic.Framework.GroundDensityModel
        Potential GroundState Density) :
    PhysicsLogic.Framework.GroundDensityVariationalClaim → Prop
  | claim =>
      (framework.toSharedDensityFunctionalContext
        selectedState selectedPotential selectedParticleNumber)
        |>.ClaimHoldsAt model claim

/--
The Kohn-Sham ground-state framework is the theory object. The represented
world records the interacting ground state, external potential, and fixed
particle-number sector to which the exact variational input applies.
-/
def toGroundDensityInterpretation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat) :
    PhysicsLogic.Framework.GroundDensityInterpretation
      (GroundStateFramework
        Potential GroundState Density Regime)
      (KohnShamGroundSystem Potential GroundState)
      Potential GroundState Density where
  theoryUsesGroundDensityModel := fun theory _model =>
    theory = framework
  groundDensityModelRepresentsWorld := fun model world =>
    model.state = world.state ∧
      model.potential = world.potential ∧
        model.particleNumber = world.particleNumber ∧
          ((framework.toSharedDensityFunctionalContext
            selectedState selectedPotential selectedParticleNumber)
            |>.GroundDensitySetupAt model)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.SharedVariationalClaimAt
        selectedState selectedPotential selectedParticleNumber model claim
  physicalClaim := fun world model claim =>
    model.state = world.state ∧
      model.potential = world.potential ∧
        model.particleNumber = world.particleNumber ∧
          framework.SharedVariationalClaimAt
            selectedState selectedPotential selectedParticleNumber model claim

theorem hohenberg_kohn_foundation_realizes_shared_variational_bridge
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (selectedState : GroundState) (selectedPotential : Potential)
    (selectedParticleNumber : Nat)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    PhysicsLogic.Framework.DensityFunctionalContext.GroundDensityVariationalBridge
      (framework.toSharedDensityFunctionalContext
        selectedState selectedPotential selectedParticleNumber) := by
  intro state potential particleNumber
  dsimp
  intro setup
  rcases setup with
    ⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
      _selectedDensity, _selectedParticleNumber, _selectedAdmissible⟩
  have result :=
    foundation state potential particleNumber
      ground nondegenerate fixedParticleNumber
  exact result.2

/--
Kohn-Sham imports the Hohenberg-Kohn result and instantiates it only at the
selected exact interacting model.
-/
theorem hohenberg_kohn_foundation_realizes_selected_variational_calculation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.VariationalCalculationAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber)
    |>.variational_bridge_realizes_calculation_at
      (framework
        |>.hohenberg_kohn_foundation_realizes_shared_variational_bridge
          state potential particleNumber foundation)
      state potential particleNumber

theorem exact_ground_density_makes_shared_variational_route_applicable
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.GroundDensityVariationalRouteApplicableAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) := by
  let shared :=
    framework.toSharedDensityFunctionalContext
      state potential particleNumber
  exact
    shared.setup_and_calculation_make_ground_density_route_applicable
      (framework.shared_ground_density_model_retains_exact_semantics
        state potential particleNumber)
      ⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
        rfl, fixedParticleNumber,
        (foundation state potential particleNumber
          ground nondegenerate fixedParticleNumber).1⟩
      (framework
        |>.hohenberg_kohn_foundation_realizes_selected_variational_calculation
          state potential particleNumber foundation)

/--
Physical Review A1133, equation (2.1): the exact Hohenberg-Kohn input used by
Kohn-Sham directly realizes the structural explanation of ground-density
energy attainment and fixed-particle-number minimization. The later local
exchange-correlation approximation and auxiliary orbital equations are not
part of this shared explanation.
-/
theorem
    exact_ground_density_inputs_realize_structural_ground_density_variational_explanation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.DirectStructuralGroundDensityVariationalExplanationAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber)
    |>.applicable_route_realizes_structural_ground_density_variational_explanation
      (framework
        |>.exact_ground_density_makes_shared_variational_route_applicable
          state potential particleNumber ground nondegenerate
            fixedParticleNumber foundation)

/-
Source: original Physical Review 140 A1133, equation (2.1). Kohn and Sham say
that Hohenberg and Kohn have shown the exact functional is minimized by the
correct density; their self-consistent construction begins only after this
imported foundation is supplied.
-/
theorem
    kohn_sham_imported_foundation_realizes_source_structural_ground_density_variational_explanation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.SourceStructuralGroundDensityVariationalExplanationAt
        (framework.sharedGroundDensityModel
          state potential particleNumber)
        .importedHohenbergKohnVariationalFoundation
        (framework.KohnShamGroundDensitySourceObtains
          state potential particleNumber) := by
  have applicable :=
    framework.exact_ground_density_makes_shared_variational_route_applicable
      state potential particleNumber ground nondegenerate
        fixedParticleNumber foundation
  exact
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.source_derivation_and_applicable_route_realize_source_structural_ground_density_variational_explanation
        .importedHohenbergKohnVariationalFoundation
        (framework.KohnShamGroundDensitySourceObtains
          state potential particleNumber)
        ⟨ground, nondegenerate, fixedParticleNumber, foundation⟩
        applicable

theorem exact_ground_density_establishes_shared_variational_result
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.EstablishedGroundDensityVariationalAt
        (framework.sharedGroundDensityModel
          state potential particleNumber) :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber)
    |>.applicable_route_establishes_ground_density_variational_principle
      (framework
        |>.exact_ground_density_makes_shared_variational_route_applicable
          state potential particleNumber ground nondegenerate
            fixedParticleNumber foundation)

/--
Physical Review A1133, equation (2.1): the exact Hohenberg-Kohn input used by
Kohn-Sham keeps the correct density inside its selected admissible domain,
attaining and minimizing the exact functional before orbital approximations.
-/
theorem
    exact_ground_density_exhibits_nonvacuous_shared_variational_principle
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    framework.sharedGroundDensityModel state potential particleNumber
      |>.NonvacuousGroundDensityVariationalAt :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber)
    |>.established_variational_principle_exhibits_nonvacuous_ground_density_variational
      (framework.exact_ground_density_establishes_shared_variational_result
        state potential particleNumber ground nondegenerate
          fixedParticleNumber foundation)

/-- The selected exact ground density is a physically sound representation. -/
theorem exact_ground_density_setup_realizes_physically_sound_shared_representation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        state potential particleNumber) :
    framework.sharedGroundDensityModel state potential particleNumber
      |>.DirectPhysicallySoundGroundDensityRepresentationAt :=
  (framework.toSharedDensityFunctionalContext
    state potential particleNumber)
    |>.selected_context_ground_density_setup_realizes_physically_sound_representation
      (framework.paper_setup_realizes_shared_selected_ground_density_setup
        state potential particleNumber groundingSetup)

/--
The exact imported Hohenberg-Kohn functional covers its declared
representable-density domain before Kohn and Sham introduce orbital or
local-density approximations. This is not completeness on arbitrary positive
normalized densities.
-/
theorem exact_ground_density_realizes_scoped_descriptive_completeness
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        state potential particleNumber) :
    (framework.sharedGroundDensityModel state potential particleNumber)
      |>.toAdmissibleDensityCompletenessContext.CompleteAt
        (framework.sharedGroundDensityModel state potential particleNumber)
          particleNumber :=
  (framework.sharedGroundDensityModel state potential particleNumber)
    |>.selected_ground_density_setup_establishes_scoped_descriptive_completeness
      (framework.paper_setup_realizes_shared_selected_ground_density_setup
        state potential particleNumber groundingSetup).2

theorem exact_ground_density_model_inputs_establish_theory_model_grounding
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (groundingSetup :
      framework.SharedGroundDensityGroundingSetup
        state potential particleNumber) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.TheoryModelGroundingAt
        (framework.toGroundDensityInterpretation
          state potential particleNumber)
        framework
        ⟨state, potential, particleNumber⟩
        (framework.sharedGroundDensityModel
          state potential particleNumber) := by
  let model :=
    framework.sharedGroundDensityModel
      state potential particleNumber
  have selectedSetup :
      (framework.toSharedDensityFunctionalContext
        state potential particleNumber)
        |>.SelectedGroundDensitySetupAt model :=
    framework.paper_setup_realizes_shared_selected_ground_density_setup
      state potential particleNumber groundingSetup
  have theoryUses :
      (framework.toGroundDensityInterpretation
        state potential particleNumber)
        |>.theoryUsesGroundDensityModel framework model :=
    rfl
  have represents :
      (framework.toGroundDensityInterpretation
        state potential particleNumber)
        |>.groundDensityModelRepresentsWorld
          model ⟨state, potential, particleNumber⟩ :=
    ⟨rfl, rfl, rfl, selectedSetup.2⟩
  apply
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.theory_model_inputs_establish_grounding
        (framework.toGroundDensityInterpretation
          state potential particleNumber)
  · exact selectedSetup
  · exact theoryUses
  · exact represents
  · intro claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro claim modelConclusion
    exact ⟨rfl, rfl, rfl, modelConclusion⟩

theorem exact_ground_density_establishes_theory_model_grounded_variational_result
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.TheoryModelGroundedGroundDensityVariationalAt
        (framework.toGroundDensityInterpretation
          state potential particleNumber)
        framework
        ⟨state, potential, particleNumber⟩
        (framework.sharedGroundDensityModel
          state potential particleNumber) := by
  have established :=
    framework.exact_ground_density_establishes_shared_variational_result
      state potential particleNumber ground nondegenerate
        fixedParticleNumber foundation
  exact
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.established_variational_and_grounding_establish_theory_model_grounded_variational_principle
        (framework.toGroundDensityInterpretation
          state potential particleNumber)
        established
        (framework
          |>.exact_ground_density_model_inputs_establish_theory_model_grounding
            state potential particleNumber
            ⟨ground, nondegenerate, fixedParticleNumber,
              (foundation state potential particleNumber
                ground nondegenerate fixedParticleNumber).1⟩)

/--
The complete Kohn-Sham exact variational route transfers every shared claim to
the 1965 theory and represented interacting ground system.
-/
theorem exact_ground_density_route_transfers_every_shared_claim
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation)
    (claim : PhysicsLogic.Framework.GroundDensityVariationalClaim) :
    ((framework.toSharedDensityFunctionalContext
      state potential particleNumber).toTheoryModelContext
        (framework.toGroundDensityInterpretation
          state potential particleNumber)).theoryEntails
        (PhysicsLogic.Framework.DensityFunctionalContext.groundDensityTheoryAt
          framework
          (framework.sharedGroundDensityModel
            state potential particleNumber))
        claim () ∧
      ((framework.toSharedDensityFunctionalContext
        state potential particleNumber).toTheoryModelContext
          (framework.toGroundDensityInterpretation
            state potential particleNumber)).trueIn
          (PhysicsLogic.Framework.DensityFunctionalContext.groundDensityWorldAt
            ⟨state, potential, particleNumber⟩
            (framework.sharedGroundDensityModel
              state potential particleNumber))
          claim () := by
  have grounded :=
    framework
      |>.exact_ground_density_establishes_theory_model_grounded_variational_result
        state potential particleNumber ground nondegenerate
          fixedParticleNumber foundation
  exact
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber)
      |>.grounded_variational_principle_transfers_every_shared_claim
        grounded claim

theorem exact_ground_density_realizes_shared_variational_principle
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential)
    (particleNumber : Nat)
    (ground : framework.groundStateFor state potential)
    (nondegenerate :
      framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      framework.particleNumber (framework.densityOf state) =
        particleNumber)
    (foundation : framework.HohenbergKohnVariationalFoundation) :
    (framework.toSharedDensityFunctionalContext
      state potential particleNumber).GroundDensityVariationalAt
      (framework.sharedGroundDensityModel
        state potential particleNumber) := by
  let shared :=
    framework.toSharedDensityFunctionalContext
      state potential particleNumber
  have established :=
    framework.exact_ground_density_establishes_shared_variational_result
      state potential particleNumber ground nondegenerate
        fixedParticleNumber foundation
  exact
    ⟨⟨⟨ground, nondegenerate, fixedParticleNumber⟩,
        rfl, fixedParticleNumber,
        (foundation state potential particleNumber
          ground nondegenerate fixedParticleNumber).1⟩,
      shared.established_ground_density_attains_physical_energy established,
      shared.established_ground_density_minimizes_on_declared_domain
        established⟩

/-- Equations (2.6)-(2.7), with the same density and the actual density derivative. -/
def LocalEffectivePotentialEquation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  ∀ position, framework.localEffectivePotentialAt potential density position =
    framework.externalPotentialAt potential position + framework.hartreePotentialAt density position +
      framework.exchangeCorrelationChemicalPotentialAt density position

def LocalOneElectronEquations (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.occupiedFamily density).SchrodingerEquationsAt (framework.localEffectivePotentialAt potential density)
    (framework.orbitalEnergy potential density)

/-- Selected representatives of equation (2.9); the spin sum is explicit. -/
def DensityFromOccupiedOrbitals (framework : GroundStateFramework Potential GroundState Density Regime)
    (_potential : Potential) (density : Density) : Prop :=
  framework.densityAt density = (framework.occupiedFamily density).density

def OccupiedCountMatchesParticleNumber (framework : GroundStateFramework Potential GroundState Density Regime)
    (_potential : Potential) (density : Density) : Prop :=
  (framework.occupiedFamily density).count = framework.particleNumber density

def SelectedOrbitalAdmissibilityAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Prop :=
  (framework.referenceFor density).RealizesDensityAt (framework.densityAt density) (framework.noninteractingKineticEnergy density)

def LocalOrbitalAdmissibilityAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.SelectedOrbitalAdmissibilityAt density ∧
    OrbitalPhysics.LocalFunctionalDomainAt (framework.externalPotentialAt potential)
      framework.uniformGasExchangeCorrelationPerParticle (framework.densityAt density)
      (framework.particleNumber density)
      (fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density))

def LocalReferenceGaugeAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.localEffectivePotentialAt potential density =ᵐ[volume] fun position =>
    (framework.referenceFor density).potential position + (framework.localVariationData potential density).potentialShift

def LocalSelfConsistentSolution (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalEffectivePotentialEquation potential density ∧
    framework.LocalOneElectronEquations potential density ∧ framework.DensityFromOccupiedOrbitals potential density ∧
      framework.OccupiedCountMatchesParticleNumber potential density ∧ framework.LocalOrbitalAdmissibilityAt potential density ∧
        framework.LocalReferenceGaugeAt potential density

def LocalTotalEnergyFormula (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalApproximateTotalEnergy potential density =
    (∑ orbital, framework.orbitalEnergy potential density orbital) - framework.hartreeEnergy density -
      framework.exchangeCorrelationDoubleCountingCorrection density

def LocalOrbitalInputsAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalOrbitalAdmissibilityAt potential density ∧
    (framework.localVariationData potential density).ComponentVariationsAt ∧
      (framework.localVariationData potential density).ReferenceEulerAt ∧
        (framework.localVariationData potential density).VariationIntegrableAt ∧
          (framework.localVariationData potential density).FixedNumberSeparationAt ∧
            LocallyIntegrable (fun position => framework.localEffectivePotentialAt potential density position -
              (framework.referenceFor density).potential position) volume

/-- Calculus and a noninteracting density realization are lower inputs.
No self-consistent orbital equation or total-energy conclusion is stored here. -/
def LocalStationarityCalculation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.HohenbergKohnVariationalFoundation → framework.ExactUniversalDecomposition →
    framework.LocalExchangeCorrelationFormula → framework.LocalOrbitalInputsAt potential density

def OrbitalEnergyIntegrationAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) (correction : OrbitalPhysics.Density) : Prop :=
  (framework.occupiedFamily density).EnergyIntegrableAt
      (OrbitalPhysics.effectivePotential (framework.externalPotentialAt potential) (framework.densityAt density) correction) ∧
    Integrable (fun position => framework.externalPotentialAt potential position * framework.densityAt density position) ∧
      Integrable (fun position => framework.hartreePotentialAt density position * framework.densityAt density position) ∧
        Integrable (fun position => correction position * framework.densityAt density position)

def LocalEnergyCalculation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalSelfConsistentSolution potential density →
    framework.OrbitalEnergyIntegrationAt potential density (framework.exchangeCorrelationChemicalPotentialAt density)

theorem local_density_stationarity_yields_self_consistent_equations
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (foundation : framework.HohenbergKohnVariationalFoundation) (decomposition : framework.ExactUniversalDecomposition)
    (localFormula : framework.LocalExchangeCorrelationFormula) (stationary : framework.localApproximateStationaryAt potential density)
    (occupiedCount : framework.OccupiedCountMatchesParticleNumber potential density)
    (calculation : framework.LocalStationarityCalculation potential density) : framework.LocalSelfConsistentSolution potential density := by
  rcases calculation foundation decomposition localFormula with ⟨admissible, components, reference, integrable, separation, localIntegrability⟩
  have realization := admissible.1
  have variation := (framework.localVariationData potential density).separate_functional_derivatives_give_the_actual_total_energy_variation components
  have numberDensity := (framework.referenceFor density).a_realized_density_has_the_normalized_particle_number
    (framework.densityAt density) (framework.noninteractingKineticEnergy density) realization
  change (framework.referenceFor density).family.count = framework.particleNumber density at occupiedCount
  rw [occupiedCount] at numberDensity
  have positive : 0 < framework.particleNumber density := occupiedCount ▸ realization.1.1.1
  have equations := (framework.localVariationData potential density).the_noninteracting_reference_transfers_to_the_self_consistent_local_equations
    (framework.occupiedFamily density) (framework.referenceFor density).energy realization.2.2.2.1 positive numberDensity
    stationary variation reference integrable separation localIntegrability
  have gauge := (framework.localVariationData potential density).the_normalized_stationary_density_identifies_the_selected_gauge_shift
    positive numberDensity stationary variation reference integrable separation localIntegrability
  exact ⟨fun _ => rfl, equations, realization.2.2.1.symm, occupiedCount, admissible, gauge⟩

theorem local_self_consistency_retains_the_actual_functional_domain
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.LocalSelfConsistentSolution potential density) :
    OrbitalPhysics.LocalFunctionalDomainAt (framework.externalPotentialAt potential)
      framework.uniformGasExchangeCorrelationPerParticle (framework.densityAt density)
      (framework.particleNumber density)
      (fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density)) :=
  solution.2.2.2.2.1.2

theorem the_selected_orbital_representation_has_actual_positive_electron_number
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.LocalSelfConsistentSolution potential density) :
    0 < framework.particleNumber density ∧ OrbitalPhysics.NumberDensityAt (framework.densityAt density) (framework.particleNumber density) := by
  have count := solution.2.2.2.1
  have admissible := solution.2.2.2.2.1.1
  have normalized := (framework.occupiedFamily density).normalization_gives_the_actual_electron_count admissible.1.1
  have positive : 0 < framework.particleNumber density := count ▸ admissible.1.1.1
  refine ⟨positive, ?_⟩
  rw [solution.2.2.1]
  exact ⟨normalized.1, Filter.Eventually.of_forall (framework.occupiedFamily density).density_is_nonnegative,
    normalized.2.trans (by rw [count])⟩

theorem selected_orbital_energy_accounting_uses_the_actual_correction_mean
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (correction : OrbitalPhysics.Density) (energy : Fin (framework.occupiedFamily density).count → Real) (correctionEnergy : Real)
    (densityEquation : framework.DensityFromOccupiedOrbitals potential density)
    (admissible : framework.SelectedOrbitalAdmissibilityAt density)
    (integration : framework.OrbitalEnergyIntegrationAt potential density correction)
    (equations : (framework.occupiedFamily density).SchrodingerEquationsAt
      (OrbitalPhysics.effectivePotential (framework.externalPotentialAt potential) (framework.densityAt density) correction) energy) :
    OrbitalPhysics.totalEnergy (framework.externalPotentialAt potential) (framework.densityAt density)
        (framework.noninteractingKineticEnergy density) correctionEnergy =
      (∑ orbital, energy orbital) - framework.hartreeEnergy density + correctionEnergy -
        OrbitalPhysics.potentialEnergy correction (framework.densityAt density) := by
  rcases integration with ⟨energyIntegrable, externalIntegrable, hartreeIntegrable, correctionIntegrable⟩
  change framework.densityAt density = (framework.occupiedFamily density).density at densityEquation
  change Integrable (fun position => OrbitalPhysics.hartreePotential (framework.densityAt density) position *
    framework.densityAt density position) at hartreeIntegrable
  rw [densityEquation] at energyIntegrable externalIntegrable hartreeIntegrable correctionIntegrable equations
  have result := (framework.occupiedFamily density).the_total_energy_removes_hartree_and_correction_double_counting
    (framework.externalPotentialAt potential) correction energy correctionEnergy admissible.1.1
    energyIntegrable externalIntegrable hartreeIntegrable correctionIntegrable equations
  have kinetic := admissible.2.2.2.2.1
  change (framework.occupiedFamily density).kinetic = framework.noninteractingKineticEnergy density at kinetic
  rw [← densityEquation, kinetic] at result
  exact result

theorem local_self_consistent_route_yields_energy_formula
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.LocalSelfConsistentSolution potential density)
    (calculation : framework.LocalEnergyCalculation potential density) : framework.LocalTotalEnergyFormula potential density := by
  have result := framework.selected_orbital_energy_accounting_uses_the_actual_correction_mean potential density
    (framework.exchangeCorrelationChemicalPotentialAt density) (framework.orbitalEnergy potential density)
    (framework.localExchangeCorrelationEnergy density) solution.2.2.1 solution.2.2.2.2.1.1 (calculation solution) solution.2.1
  dsimp [LocalTotalEnergyFormula, LocalApproximateTotalEnergy, potentialEnergy, hartreeEnergy,
    exchangeCorrelationDoubleCountingCorrection, OrbitalPhysics.totalEnergy] at *
  linarith

/-- Equations (2.18)-(2.19); the Fermi momentum is computed from the density. -/
def SlaterExchangeComparison (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Prop :=
  ∀ position, framework.kohnShamExchangePotentialAt density position = (2 / 3) * framework.slaterExchangePotentialAt density position

/-- The uniform-gas exchange derivative is a source calculation, not the final ratio. -/
def SlaterExchangeCalculation (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Prop :=
  ∀ position, OrbitalPhysics.localChemicalPotential framework.uniformGasExchangePerParticle (framework.densityAt density position) =
    -(1 / Real.pi) * framework.fermiMomentumAt density position

theorem exchange_only_local_potential_is_two_thirds_of_slater
    (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density)
    (calculation : framework.SlaterExchangeCalculation density) : framework.SlaterExchangeComparison density := by
  intro position
  change OrbitalPhysics.localChemicalPotential framework.uniformGasExchangePerParticle (framework.densityAt density position) = _
  rw [calculation position]
  unfold slaterExchangePotentialAt
  ring

def SlowVariationAccuracyCalculation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalSelfConsistentSolution potential density →
    framework.slowlyVaryingDensity density →
      framework.densityCorrectThroughSecondGradientOrder
        potential density

def HighDensityAccuracyCalculation
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.LocalSelfConsistentSolution potential density →
    framework.highDensity density →
      framework.exchangeCorrelationErrorNegligibleRelativeToKinetic
        potential density ∧
        framework.localApproximationReliableAt potential density

/--
Physical Review A1134 and Appendix I: the slowly varying branch has its own
controlled density-accuracy conclusion.  It does not require the separate
high-density premise from A1135.
-/
theorem slowly_varying_local_scheme_retains_second_gradient_accuracy
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density)
    (solution : framework.LocalSelfConsistentSolution potential density)
    (slow : framework.slowlyVaryingDensity density)
    (slowCalculation :
      framework.SlowVariationAccuracyCalculation potential density) :
    framework.densityCorrectThroughSecondGradientOrder potential density :=
  slowCalculation solution slow

/--
Physical Review A1135: the high-density branch has its own relative-error
and reliability conclusion.  It does not require slow spatial variation.
-/
theorem high_density_local_scheme_retains_reliability
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density)
    (solution : framework.LocalSelfConsistentSolution potential density)
    (high : framework.highDensity density)
    (highCalculation :
      framework.HighDensityAccuracyCalculation potential density) :
    framework.exchangeCorrelationErrorNegligibleRelativeToKinetic
        potential density ∧
      framework.localApproximationReliableAt potential density :=
  highCalculation solution high

def SurfaceLimitationAssessment
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.finiteElectronicSystem potential →
    framework.rapidDensityVariation density →
      (∃ position, framework.surfaceOrOverlapRegion position) →
        ¬framework.localApproximationReliableAt potential density

def LargeGapLimitationAssessment
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.largeGapInsulatorRegime potential →
    ¬framework.localApproximationReliableAt potential density

theorem local_density_approximation_retains_surface_and_large_gap_limits
    (framework :
      GroundStateFramework
        Potential GroundState Density Regime)
    (potential : Potential) (density : Density)
    (finiteSystem : framework.finiteElectronicSystem potential)
    (rapid : framework.rapidDensityVariation density)
    (surface :
      ∃ position, framework.surfaceOrOverlapRegion position)
    (largeGap : framework.largeGapInsulatorRegime potential)
    (surfaceAssessment :
      framework.SurfaceLimitationAssessment potential density)
    (largeGapAssessment :
      framework.LargeGapLimitationAssessment potential density) :
    (¬framework.localApproximationReliableAt potential density) ∧
      ¬framework.localApproximationReliableAt potential density :=
  ⟨surfaceAssessment finiteSystem rapid surface,
    largeGapAssessment largeGap⟩

/-- Equation (2.21) defines an alternative approximate functional, not the
exact universal functional. Exact Fock exchange does not make local correlation exact. -/
def NonlocalApproximateTotalEnergy (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Real :=
  framework.nonlocalRawEnergy potential (framework.densityAt density)

def NonlocalExchangeDecomposition (framework : GroundStateFramework Potential GroundState Density Regime) : Prop :=
  ∀ potential density, framework.NonlocalApproximateTotalEnergy potential density =
    framework.potentialEnergy potential density + framework.hartreeEnergy density +
      framework.noninteractingKineticEnergy density + framework.exactExchangeEnergy density + framework.localCorrelationEnergy density

def NonlocalOneElectronEquations (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.nonlocalFamily potential density).HamiltonianEquationsAt (framework.nonlocalFamily potential density).nonlocalKineticAction
    (framework.nonlocalMultiplicationPotentialAt potential density) (framework.nonlocalOrbitalEnergy potential density)

def NonlocalDensityFromOccupiedOrbitals (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.densityAt density = (framework.nonlocalFamily potential density).density

def NonlocalOccupiedCountMatchesParticleNumber (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.nonlocalFamily potential density).count = framework.particleNumber density

/-- These are selected-reference identifications. Equality of densities alone
does not identify the kinetic energy of arbitrary Slater determinants. -/
def NonlocalDensityEnergyIdentificationAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.nonlocalFamily potential density).kinetic = framework.noninteractingKineticEnergy density ∧
    (framework.nonlocalFamily potential density).exchangeEnergy = framework.exactExchangeEnergy density

def NonlocalOrbitalAdmissibilityAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.nonlocalFamily potential density).OrthonormalAt ∧
    (∀ orbital, OrbitalPhysics.WeakKineticDomainAt ((framework.nonlocalFamily potential density).wave orbital)) ∧
      framework.NonlocalDensityEnergyIdentificationAt potential density ∧
        OrbitalPhysics.LocalFunctionalDomainAt (framework.externalPotentialAt potential)
          framework.uniformGasCorrelationPerParticle (framework.densityAt density)
          (framework.particleNumber density)
          (fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density)) ∧
          (framework.nonlocalFamily potential density).FockIntegrableAt

def NonlocalSelfConsistentSolution (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.NonlocalOneElectronEquations potential density ∧ framework.NonlocalDensityFromOccupiedOrbitals potential density ∧
    framework.NonlocalOccupiedCountMatchesParticleNumber potential density ∧ framework.NonlocalOrbitalAdmissibilityAt potential density

theorem nonlocal_self_consistency_retains_the_actual_correlation_domain
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.NonlocalSelfConsistentSolution potential density) :
    OrbitalPhysics.LocalFunctionalDomainAt (framework.externalPotentialAt potential)
      framework.uniformGasCorrelationPerParticle (framework.densityAt density)
      (framework.particleNumber density)
      (fun candidate => framework.interactingRepresentableAt candidate (framework.particleNumber density)) :=
  solution.2.2.2.2.2.2.1

theorem nonlocal_self_consistency_retains_the_actual_fock_domain
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.NonlocalSelfConsistentSolution potential density) :
    (framework.nonlocalFamily potential density).FockIntegrableAt :=
  solution.2.2.2.2.2.2.2

/-- The nonlocal variational calculation includes its density-to-orbital
identification; it is not inferred merely from density reconstruction. -/
def NonlocalStationarityCalculation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.HohenbergKohnVariationalFoundation → framework.NonlocalExchangeDecomposition →
    framework.nonlocalApproximateStationaryAt potential density → framework.NonlocalOccupiedCountMatchesParticleNumber potential density →
      framework.NonlocalOneElectronEquations potential density ∧ framework.NonlocalDensityFromOccupiedOrbitals potential density ∧
        framework.NonlocalOrbitalAdmissibilityAt potential density

def NonlocalSurfaceAssessment (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.NonlocalSelfConsistentSolution potential density →
    framework.nonlocalExchangeSurfaceBehaviorImproved potential density ∧ ¬framework.localCorrelationSurfaceDescriptionReliable potential density

theorem exact_exchange_route_yields_hartree_fock_like_system_with_caveat
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (foundation : framework.HohenbergKohnVariationalFoundation) (decomposition : framework.NonlocalExchangeDecomposition)
    (stationary : framework.nonlocalApproximateStationaryAt potential density)
    (occupiedCount : framework.NonlocalOccupiedCountMatchesParticleNumber potential density)
    (calculation : framework.NonlocalStationarityCalculation potential density) (assessment : framework.NonlocalSurfaceAssessment potential density) :
    framework.NonlocalSelfConsistentSolution potential density ∧ framework.nonlocalExchangeSurfaceBehaviorImproved potential density ∧
      ¬framework.localCorrelationSurfaceDescriptionReliable potential density := by
  rcases calculation foundation decomposition stationary occupiedCount with ⟨equations, densityEquation, admissible⟩
  have solution : framework.NonlocalSelfConsistentSolution potential density := ⟨equations, densityEquation, occupiedCount, admissible⟩
  exact ⟨solution, assessment solution⟩

def NonlocalEnergyCalculation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.NonlocalSelfConsistentSolution potential density →
    (framework.nonlocalFamily potential density).FockContractionAt ∧
      (framework.nonlocalFamily potential density).ActionIntegrableAt (framework.nonlocalFamily potential density).nonlocalKineticAction
        (framework.nonlocalMultiplicationPotentialAt potential density) ∧
      Integrable (fun position => framework.externalPotentialAt potential position * framework.densityAt density position) ∧
        Integrable (fun position => framework.hartreePotentialAt density position * framework.densityAt density position) ∧
          Integrable (fun position => framework.correlationChemicalPotentialAt density position * framework.densityAt density position)

def NonlocalTotalEnergyFormula (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.NonlocalApproximateTotalEnergy potential density =
    (∑ orbital, framework.nonlocalOrbitalEnergy potential density orbital) - framework.hartreeEnergy density -
      framework.exactExchangeEnergy density + framework.localCorrelationEnergy density -
        OrbitalPhysics.potentialEnergy (framework.correlationChemicalPotentialAt density) (framework.densityAt density)

theorem nonlocal_self_consistency_retains_the_exchange_contraction_in_its_energy
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (density : Density)
    (solution : framework.NonlocalSelfConsistentSolution potential density) (calculation : framework.NonlocalEnergyCalculation potential density) :
    framework.NonlocalTotalEnergyFormula potential density := by
  rcases calculation solution with ⟨contraction, integrable, externalIntegrable, hartreeIntegrable, correctionIntegrable⟩
  have sumEquation := (framework.nonlocalFamily potential density).a_general_normalized_orbital_energy_is_its_actual_hamiltonian_expectation
    (framework.nonlocalFamily potential density).nonlocalKineticAction (framework.nonlocalMultiplicationPotentialAt potential density)
    (framework.nonlocalOrbitalEnergy potential density) solution.2.2.2.1.1 integrable solution.1
  have densityEquation := solution.2.1
  change framework.densityAt density = (framework.nonlocalFamily potential density).density at densityEquation
  rw [contraction.2, ← densityEquation, solution.2.2.2.2.2.1.1, solution.2.2.2.2.2.1.2] at sumEquation
  have split : OrbitalPhysics.potentialEnergy (framework.nonlocalMultiplicationPotentialAt potential density) (framework.densityAt density) =
      framework.potentialEnergy potential density + 2 * framework.hartreeEnergy density +
        OrbitalPhysics.potentialEnergy (framework.correlationChemicalPotentialAt density) (framework.densityAt density) := by
    change (∫ position, (framework.externalPotentialAt potential position + framework.hartreePotentialAt density position +
        framework.correlationChemicalPotentialAt density position) * framework.densityAt density position) = _
    simp_rw [add_mul]
    have first : (∫ position, (framework.externalPotentialAt potential position * framework.densityAt density position +
        framework.hartreePotentialAt density position * framework.densityAt density position) +
        framework.correlationChemicalPotentialAt density position * framework.densityAt density position) =
          (∫ position, framework.externalPotentialAt potential position * framework.densityAt density position +
            framework.hartreePotentialAt density position * framework.densityAt density position) +
          (∫ position, framework.correlationChemicalPotentialAt density position * framework.densityAt density position) :=
      integral_add (externalIntegrable.add hartreeIntegrable) correctionIntegrable
    rw [first, integral_add externalIntegrable hartreeIntegrable]
    dsimp [potentialEnergy, hartreeEnergy, OrbitalPhysics.hartreeEnergy, OrbitalPhysics.potentialEnergy, hartreePotentialAt]
    ring
  rw [split] at sumEquation
  dsimp [NonlocalTotalEnergyFormula, NonlocalApproximateTotalEnergy, nonlocalRawEnergy, OrbitalPhysics.totalEnergy,
    potentialEnergy, hartreeEnergy, noninteractingKineticEnergy, exactExchangeEnergy, localCorrelationEnergy] at *
  linarith

def ExactEffectivePotentialEquation (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  ∀ position, framework.exactEffectivePotentialAt potential density position =
    framework.externalPotentialAt potential position + framework.hartreePotentialAt density position +
      framework.exactExchangeCorrelationPotentialAt density position

def ExactOneElectronEquations (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  (framework.occupiedFamily density).SchrodingerEquationsAt (framework.exactEffectivePotentialAt potential density)
    (framework.exactOrbitalEnergy potential density)

def ExactReferenceGaugeAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.exactEffectivePotentialAt potential density =ᵐ[volume] fun position =>
    (framework.referenceFor density).potential position + (framework.exactVariationData potential density).potentialShift

def ExactTotalEnergyFormula (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.ExactTotalEnergy potential density =
    (∑ orbital, framework.exactOrbitalEnergy potential density orbital) - framework.hartreeEnergy density +
      framework.exactExchangeCorrelationEnergy density -
        OrbitalPhysics.potentialEnergy (framework.exactExchangeCorrelationPotentialAt density) (framework.densityAt density)

/-- The vocabulary must represent the actual density variations to which the
imported Hohenberg-Kohn minimum is applied. -/
def ExactDensityDomainRepresentationAt (framework : GroundStateFramework Potential GroundState Density Regime) (density : Density) : Prop :=
  ∀ candidate : OrbitalPhysics.Density, OrbitalPhysics.NumberDensityAt candidate (framework.particleNumber density) →
    framework.interactingRepresentableAt candidate (framework.particleNumber density) →
      ∃ label : Density, framework.densityAt label = candidate ∧ framework.particleNumber label = framework.particleNumber density

def ExactOrbitalInputsAt (framework : GroundStateFramework Potential GroundState Density Regime)
    (potential : Potential) (density : Density) : Prop :=
  framework.SelectedOrbitalAdmissibilityAt density ∧ framework.OccupiedCountMatchesParticleNumber potential density ∧
    framework.ExactKineticAndCoulombVariationsAt potential density ∧
      (framework.exactVariationData potential density).ReferenceEulerAt ∧
        (framework.exactVariationData potential density).VariationIntegrableAt ∧
          (framework.exactVariationData potential density).FixedNumberSeparationAt ∧
            LocallyIntegrable (fun position => framework.exactEffectivePotentialAt potential density position -
              (framework.referenceFor density).potential position) volume ∧
              framework.ExactDensityDomainRepresentationAt density ∧
                framework.OrbitalEnergyIntegrationAt potential density (framework.exactExchangeCorrelationPotentialAt density)

def ExactOneParticleFormulation (framework : GroundStateFramework Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential) : Prop :=
  let density := framework.densityOf state
  framework.ExactEffectivePotentialEquation potential density ∧ framework.ExactOneElectronEquations potential density ∧
    framework.DensityFromOccupiedOrbitals potential density ∧ framework.OccupiedCountMatchesParticleNumber potential density ∧
      framework.SelectedOrbitalAdmissibilityAt density ∧ framework.ExactTotalEnergy potential density = framework.groundEnergy potential ∧
        framework.ExactTotalEnergyFormula potential density ∧ framework.ExactReferenceGaugeAt potential density

/-- Noninteracting representability and analytic/domain bridges remain explicit.
Formal existence does not require an explicitly usable exchange-correlation formula. -/
def ExactOneParticleCalculation (framework : GroundStateFramework Potential GroundState Density Regime)
    (state : GroundState) (potential : Potential) (number : Nat) : Prop :=
  framework.HohenbergKohnVariationalFoundation → framework.ExactUniversalDecomposition → framework.groundStateFor state potential →
    framework.nondegenerateGroundStateFor state potential → framework.particleNumber (framework.densityOf state) = number →
      framework.ExactOrbitalInputsAt potential (framework.densityOf state)

theorem the_exact_variation_energy_is_the_same_exact_density_functional
    (framework : GroundStateFramework Potential GroundState Density Regime) (potential : Potential) (base candidate : Density) :
    (framework.exactVariationData potential base).localEnergy (framework.densityAt candidate) = framework.ExactTotalEnergy potential candidate := by
  dsimp [exactVariationData, OrbitalPhysics.VariationData.localEnergy, OrbitalPhysics.totalEnergy, ExactTotalEnergy,
    potentialEnergy, hartreeEnergy, universalFunctional]
  ring

theorem the_imported_exact_minimum_controls_the_actual_admitted_density_variations
    (framework : GroundStateFramework Potential GroundState Density Regime) (state : GroundState) (potential : Potential)
    (foundation : framework.HohenbergKohnVariationalFoundation) (ground : framework.groundStateFor state potential)
    (nondegenerate : framework.nondegenerateGroundStateFor state potential)
    (domain : framework.ExactDensityDomainRepresentationAt (framework.densityOf state)) :
    ∀ candidate : OrbitalPhysics.Density, OrbitalPhysics.NumberDensityAt candidate (framework.particleNumber (framework.densityOf state)) →
      framework.interactingRepresentableAt candidate (framework.particleNumber (framework.densityOf state)) →
        (framework.exactVariationData potential (framework.densityOf state)).localEnergy (framework.densityAt (framework.densityOf state)) ≤
          (framework.exactVariationData potential (framework.densityOf state)).localEnergy candidate := by
  intro candidate numberDensity representable
  obtain ⟨label, meaning, number⟩ := domain candidate numberDensity representable
  have admissible : framework.densityRepresentableAtParticleNumber label (framework.particleNumber (framework.densityOf state)) := by
    refine ⟨number, ?_, ?_⟩
    · simpa only [meaning] using numberDensity
    · simpa only [meaning] using representable
  have minimum := (foundation state potential (framework.particleNumber (framework.densityOf state)) ground nondegenerate rfl).2.2 label admissible
  calc
    _ = framework.ExactTotalEnergy potential (framework.densityOf state) :=
      framework.the_exact_variation_energy_is_the_same_exact_density_functional potential (framework.densityOf state) (framework.densityOf state)
    _ ≤ framework.ExactTotalEnergy potential label := minimum
    _ = (framework.exactVariationData potential (framework.densityOf state)).localEnergy (framework.densityAt label) :=
      (framework.the_exact_variation_energy_is_the_same_exact_density_functional potential (framework.densityOf state) label).symm
    _ = _ := by rw [meaning]

theorem exact_functional_yields_exact_one_particle_formulation
    (framework : GroundStateFramework Potential GroundState Density Regime) (state : GroundState) (potential : Potential) (particleNumber : Nat)
    (foundation : framework.HohenbergKohnVariationalFoundation) (decomposition : framework.ExactUniversalDecomposition)
    (ground : framework.groundStateFor state potential) (nondegenerate : framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber : framework.particleNumber (framework.densityOf state) = particleNumber)
    (exactDerivative : framework.ExactFunctionalDerivativeAt potential (framework.densityOf state))
    (calculation : framework.ExactOneParticleCalculation state potential particleNumber) : framework.ExactOneParticleFormulation state potential := by
  rcases calculation foundation decomposition ground nondegenerate fixedParticleNumber with
    ⟨realization, count, components, reference, integrable, separation, localIntegrability, domain, energyIntegration⟩
  let density := framework.densityOf state
  let data := framework.exactVariationData potential density
  have derivatives : data.ComponentVariationsAt :=
    ⟨components.1, components.2.1, components.2.2, exactDerivative⟩
  have variation := data.separate_functional_derivatives_give_the_actual_total_energy_variation derivatives
  have minimum := framework.the_imported_exact_minimum_controls_the_actual_admitted_density_variations state potential foundation ground nondegenerate domain
  have stationary := data.an_actual_constrained_minimum_gives_stationarity_only_with_differentiability minimum variation
  have numberDensity := (framework.referenceFor density).a_realized_density_has_the_normalized_particle_number
    (framework.densityAt density) (framework.noninteractingKineticEnergy density) realization
  change (framework.referenceFor density).family.count = framework.particleNumber density at count
  rw [count] at numberDensity
  have positive : 0 < framework.particleNumber density := count ▸ realization.1.1.1
  have equations := data.the_noninteracting_reference_transfers_to_the_self_consistent_local_equations
    (framework.occupiedFamily density) (framework.referenceFor density).energy realization.2.2.2.1 positive numberDensity
    stationary variation reference integrable separation localIntegrability
  have gauge := data.the_normalized_stationary_density_identifies_the_selected_gauge_shift positive numberDensity
    stationary variation reference integrable separation localIntegrability
  have energyIdentity := framework.selected_orbital_energy_accounting_uses_the_actual_correction_mean potential density
    (framework.exactExchangeCorrelationPotentialAt density) (framework.exactOrbitalEnergy potential density)
    (framework.exactExchangeCorrelationEnergy density) realization.2.2.1.symm realization energyIntegration equations
  have energyFormula : framework.ExactTotalEnergyFormula potential density := by
    dsimp [ExactTotalEnergyFormula, ExactTotalEnergy, exactExchangeCorrelationEnergy, universalFunctional,
      noninteractingKineticEnergy, potentialEnergy, hartreeEnergy, OrbitalPhysics.totalEnergy] at *
    linarith
  exact ⟨fun _ => rfl, equations, realization.2.2.1.symm, count, realization,
    (foundation state potential particleNumber ground nondegenerate fixedParticleNumber).2.1, energyFormula, gauge⟩

theorem formal_exact_formulation_retains_explicit_potential_obligation
    (framework : GroundStateFramework Potential GroundState Density Regime) (state : GroundState) (potential : Potential)
    (formulation : framework.ExactOneParticleFormulation state potential)
    (notExplicit : ¬framework.ExplicitExactExchangeCorrelationPotentialKnown) :
    framework.ExactOneParticleFormulation state potential ∧ ¬framework.ExplicitExactExchangeCorrelationPotentialKnown :=
  ⟨formulation, notExplicit⟩

end GroundStateFramework

namespace ThermalPhysics

set_option backward.isDefEq.respectTransparency false

/-!
Section III, A1136-A1137, equations (3.1)-(3.17). The Gibbs-mode realization
uses the fermionic occupation/entropy input also explicit in BCS 1957,
equations (3.15) and (3.25). The spectral index is not the mean particle
number. Continuum kinetic domains, completeness, convergence, functional
calculus, and the resolved/bulk density-of-states approximation are explicit
inputs; no finite box is silently assigned a Sommerfeld limit.

The literal signs of printed (3.13) and (3.15) are represented separately
from the thermodynamic reconstruction. Their compatibility is tested, not
assumed, and no author-approved correction is claimed.
-/

open MeasureTheory Filter Set
open scoped BigOperators Topology

structure FermionMode where
  boltzmannConstant : Real
  temperature : Real
  energy : Real
  chemicalPotential : Real

namespace FermionMode

def PhysicalDomainAt (mode : FermionMode) : Prop :=
  0 < mode.boltzmannConstant ∧ 0 < mode.temperature

def inverseTemperature (mode : FermionMode) : Real :=
  1 / (mode.boltzmannConstant * mode.temperature)

def particleNumber (occupied : Bool) : Real := if occupied then 1 else 0

def grandEnergy (mode : FermionMode) (occupied : Bool) : Real :=
  (mode.energy - mode.chemicalPotential) * particleNumber occupied

def ensemble (mode : FermionMode) : PhysicsLogic.Framework.FiniteCanonicalData Bool where
  beta := mode.inverseTemperature
  energy := mode.grandEnergy

def occupation (mode : FermionMode) : Real := mode.ensemble.probability true

def emptyProbability (mode : FermionMode) : Real := mode.ensemble.probability false

def meanNumber (mode : FermionMode) : Real :=
  ∑ occupied : Bool, mode.ensemble.probability occupied * particleNumber occupied

def meanEnergy (mode : FermionMode) : Real :=
  ∑ occupied : Bool, mode.ensemble.probability occupied * (mode.energy * particleNumber occupied)

def numberVariance (mode : FermionMode) : Real :=
  ∑ occupied : Bool, mode.ensemble.probability occupied * (particleNumber occupied - mode.meanNumber) ^ 2

def entropy (mode : FermionMode) : Real :=
  -mode.boltzmannConstant * ∑ occupied : Bool,
    mode.ensemble.probability occupied * Real.log (mode.ensemble.probability occupied)

def grandPotential (mode : FermionMode) : Real :=
  -mode.boltzmannConstant * mode.temperature * Real.log mode.ensemble.partition

def trialGrandFreeEnergy (mode : FermionMode) (probability : Real) : Real :=
  (mode.energy - mode.chemicalPotential) * probability + mode.boltzmannConstant * mode.temperature *
    (probability * Real.log probability + (1 - probability) * Real.log (1 - probability))

theorem the_public_canonical_api_normalizes_the_two_occupation_states (mode : FermionMode) :
    mode.ensemble.NonvacuousFiniteCanonicalWeightsAt :=
  mode.ensemble.computed_finite_weights_realize_nonvacuous_canonical_normalization

theorem the_partition_is_computed_from_zero_or_one_fermion (mode : FermionMode) :
    mode.ensemble.partition = 1 + Real.exp (-mode.inverseTemperature * (mode.energy - mode.chemicalPotential)) := by
  simp [ensemble, PhysicsLogic.Framework.FiniteCanonicalData.partition,
    PhysicsLogic.Framework.FiniteCanonicalData.boltzmannWeight, grandEnergy, particleNumber, add_comm]

theorem empty_and_occupied_probabilities_sum_to_one (mode : FermionMode) :
    mode.emptyProbability + mode.occupation = 1 := by
  have normalized := mode.the_public_canonical_api_normalizes_the_two_occupation_states.2.2
  simpa [emptyProbability, occupation, Fintype.sum_bool, add_comm] using normalized

theorem the_computed_occupation_is_the_fermi_dirac_law (mode : FermionMode) :
    mode.occupation = 1 / (Real.exp (mode.inverseTemperature * (mode.energy - mode.chemicalPotential)) + 1) := by
  unfold occupation PhysicsLogic.Framework.FiniteCanonicalData.probability
  rw [mode.the_partition_is_computed_from_zero_or_one_fermion]
  simp only [ensemble, PhysicsLogic.Framework.FiniteCanonicalData.boltzmannWeight,
    grandEnergy, particleNumber, if_true, mul_one]
  rw [neg_mul, Real.exp_neg]
  have positive := Real.exp_pos (mode.inverseTemperature * (mode.energy - mode.chemicalPotential))
  field_simp

theorem both_occupation_probabilities_are_strictly_between_zero_and_one (mode : FermionMode) :
    0 < mode.occupation ∧ mode.occupation < 1 ∧ 0 < mode.emptyProbability ∧ mode.emptyProbability < 1 := by
  have occupied := mode.ensemble.finite_canonical_probability_is_positive true
  have empty := mode.ensemble.finite_canonical_probability_is_positive false
  change 0 < mode.occupation at occupied
  change 0 < mode.emptyProbability at empty
  have normalized := mode.empty_and_occupied_probabilities_sum_to_one
  exact ⟨occupied, by linarith, empty, by linarith⟩

theorem the_mean_number_and_energy_are_actual_gibbs_averages (mode : FermionMode) :
    mode.meanNumber = mode.occupation ∧ mode.meanEnergy = mode.energy * mode.occupation := by
  simp [meanNumber, meanEnergy, occupation, particleNumber, mul_comm]

theorem the_number_variance_is_the_actual_bernoulli_variance (mode : FermionMode) :
    mode.numberVariance = mode.occupation * (1 - mode.occupation) := by
  have empty : mode.emptyProbability = 1 - mode.occupation := by
    linarith [mode.empty_and_occupied_probabilities_sum_to_one]
  rw [numberVariance, mode.the_mean_number_and_energy_are_actual_gibbs_averages.1]
  simp only [Fintype.sum_bool, particleNumber, if_true, Bool.false_eq_true, if_false]
  change mode.occupation * (1 - mode.occupation) ^ 2 + mode.emptyProbability * (0 - mode.occupation) ^ 2 = _
  rw [empty]
  ring

theorem a_thermal_fermion_mode_has_nonzero_number_fluctuations (mode : FermionMode) :
    0 < mode.numberVariance := by
  rw [mode.the_number_variance_is_the_actual_bernoulli_variance]
  exact mul_pos mode.both_occupation_probabilities_are_strictly_between_zero_and_one.1
    (sub_pos.mpr mode.both_occupation_probabilities_are_strictly_between_zero_and_one.2.1)

theorem the_entropy_is_the_fermionic_occupation_entropy (mode : FermionMode) :
    mode.entropy = -mode.boltzmannConstant *
      (mode.occupation * Real.log mode.occupation + (1 - mode.occupation) * Real.log (1 - mode.occupation)) := by
  have empty : mode.emptyProbability = 1 - mode.occupation := by
    linarith [mode.empty_and_occupied_probabilities_sum_to_one]
  simp only [entropy, Fintype.sum_bool]
  change -mode.boltzmannConstant *
    (mode.occupation * Real.log mode.occupation + mode.emptyProbability * Real.log mode.emptyProbability) = _
  rw [empty]

theorem the_entropy_retains_energy_and_partition (mode : FermionMode) :
    mode.entropy = mode.boltzmannConstant * mode.inverseTemperature *
      (mode.energy - mode.chemicalPotential) * mode.occupation +
      mode.boltzmannConstant * Real.log mode.ensemble.partition := by
  have occupiedLog := mode.ensemble.finite_canonical_log_probability_is_energy_and_partition true
  have emptyLog := mode.ensemble.finite_canonical_log_probability_is_energy_and_partition false
  change Real.log mode.occupation = -mode.inverseTemperature * mode.grandEnergy true - Real.log mode.ensemble.partition at occupiedLog
  change Real.log mode.emptyProbability = -mode.inverseTemperature * mode.grandEnergy false - Real.log mode.ensemble.partition at emptyLog
  simp [grandEnergy, particleNumber] at occupiedLog emptyLog
  have empty : mode.emptyProbability = 1 - mode.occupation := by
    linarith [mode.empty_and_occupied_probabilities_sum_to_one]
  simp only [entropy, Fintype.sum_bool]
  change -mode.boltzmannConstant *
    (mode.occupation * Real.log mode.occupation + mode.emptyProbability * Real.log mode.emptyProbability) = _
  rw [occupiedLog, emptyLog, empty]
  ring

theorem the_gibbs_averages_give_the_actual_grand_free_energy
    (mode : FermionMode) (physical : mode.PhysicalDomainAt) :
    mode.meanEnergy - mode.temperature * mode.entropy - mode.chemicalPotential * mode.meanNumber =
      mode.grandPotential := by
  rw [mode.the_mean_number_and_energy_are_actual_gibbs_averages.1,
    mode.the_mean_number_and_energy_are_actual_gibbs_averages.2,
    mode.the_entropy_retains_energy_and_partition]
  dsimp [grandPotential, inverseTemperature]
  field_simp [ne_of_gt physical.1, ne_of_gt physical.2]
  ring

theorem the_occupation_free_energy_has_the_same_gibbs_value
    (mode : FermionMode) (physical : mode.PhysicalDomainAt) :
    mode.trialGrandFreeEnergy mode.occupation = mode.grandPotential := by
  have value := mode.the_gibbs_averages_give_the_actual_grand_free_energy physical
  rw [mode.the_mean_number_and_energy_are_actual_gibbs_averages.1,
    mode.the_mean_number_and_energy_are_actual_gibbs_averages.2,
    mode.the_entropy_is_the_fermionic_occupation_entropy] at value
  dsimp [trialGrandFreeEnergy]
  linarith

def shifted (mode : FermionMode) (constant : Real) : FermionMode :=
  { mode with energy := mode.energy + constant, chemicalPotential := mode.chemicalPotential + constant }

theorem a_common_energy_and_chemical_potential_shift_preserves_occupation
    (mode : FermionMode) (constant : Real) :
    (mode.shifted constant).occupation = mode.occupation := by
  rw [(mode.shifted constant).the_computed_occupation_is_the_fermi_dirac_law,
    mode.the_computed_occupation_is_the_fermi_dirac_law]
  simp [shifted, inverseTemperature]

theorem a_common_grand_energy_shift_preserves_the_actual_mode_entropy
    (mode : FermionMode) (constant : Real) : (mode.shifted constant).entropy = mode.entropy := by
  rw [(mode.shifted constant).the_entropy_is_the_fermionic_occupation_entropy,
    mode.the_entropy_is_the_fermionic_occupation_entropy,
    mode.a_common_energy_and_chemical_potential_shift_preserves_occupation]
  rfl

theorem zero_grand_energy_has_half_occupation (mode : FermionMode) (zero : mode.energy = mode.chemicalPotential) :
    mode.occupation = 1 / 2 := by
  rw [mode.the_computed_occupation_is_the_fermi_dirac_law, zero]
  norm_num

theorem totalized_zero_temperature_substitution_gives_half_occupation
    (mode : FermionMode) (zero : mode.temperature = 0) : mode.occupation = 1 / 2 := by
  rw [mode.the_computed_occupation_is_the_fermi_dirac_law]
  norm_num [inverseTemperature, zero]

theorem the_actual_occupation_log_odds_are_the_grand_energy
    (mode : FermionMode) :
    Real.log mode.occupation - Real.log (1 - mode.occupation) =
      -mode.inverseTemperature * (mode.energy - mode.chemicalPotential) := by
  have occupiedLog := mode.ensemble.finite_canonical_log_probability_is_energy_and_partition true
  have emptyLog := mode.ensemble.finite_canonical_log_probability_is_energy_and_partition false
  have empty : mode.emptyProbability = 1 - mode.occupation := by
    linarith [mode.empty_and_occupied_probabilities_sum_to_one]
  change Real.log mode.occupation = _ at occupiedLog
  change Real.log mode.emptyProbability = _ at emptyLog
  simp [ensemble, grandEnergy, particleNumber, empty] at occupiedLog emptyLog
  linarith

theorem the_fermionic_free_energy_has_the_actual_occupation_derivative
    (mode : FermionMode) (probability : Real) (interior : 0 < probability ∧ probability < 1) :
    HasDerivAt mode.trialGrandFreeEnergy
      (mode.energy - mode.chemicalPotential + mode.boltzmannConstant * mode.temperature *
        (Real.log probability - Real.log (1 - probability))) probability := by
  have occupied := Real.hasDerivAt_mul_log interior.1.ne'
  have empty := (Real.hasDerivAt_mul_log (sub_pos.mpr interior.2).ne').comp probability
    ((hasDerivAt_const probability (1 : Real)).sub (hasDerivAt_id probability))
  have linear := (hasDerivAt_id probability).const_mul (mode.energy - mode.chemicalPotential)
  convert linear.add ((occupied.add empty).const_mul (mode.boltzmannConstant * mode.temperature)) using 1
  dsimp [trialGrandFreeEnergy]
  ring

theorem the_computed_fermi_occupation_is_a_stationary_grand_free_energy
    (mode : FermionMode) (physical : mode.PhysicalDomainAt) :
    HasDerivAt mode.trialGrandFreeEnergy 0 mode.occupation := by
  have derivative := mode.the_fermionic_free_energy_has_the_actual_occupation_derivative mode.occupation
    ⟨mode.both_occupation_probabilities_are_strictly_between_zero_and_one.1,
      mode.both_occupation_probabilities_are_strictly_between_zero_and_one.2.1⟩
  rw [mode.the_actual_occupation_log_odds_are_the_grand_energy] at derivative
  have zero : mode.energy - mode.chemicalPotential + mode.boltzmannConstant * mode.temperature *
      (-mode.inverseTemperature * (mode.energy - mode.chemicalPotential)) = 0 := by
    dsimp [inverseTemperature]
    field_simp [physical.1.ne', physical.2.ne']
    ring
  rwa [zero] at derivative

def atTemperature (mode : FermionMode) (temperature : Real) : FermionMode :=
  { mode with temperature := temperature }

theorem an_above_chemical_potential_mode_empties_in_the_actual_zero_temperature_limit
    (mode : FermionMode) (constantPositive : 0 < mode.boltzmannConstant)
    (above : mode.chemicalPotential < mode.energy) :
    Tendsto (fun temperature => (mode.atTemperature temperature).occupation) (𝓝[>] 0) (𝓝 0) := by
  have exponent : Tendsto (fun temperature : Real =>
      ((mode.energy - mode.chemicalPotential) / mode.boltzmannConstant) * temperature⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos (sub_pos.mpr above) constantPositive)
  have exponential := Real.tendsto_exp_atTop.comp exponent
  have denominator := tendsto_atTop_add_const_right (𝓝[>] (0 : Real)) 1 exponential
  have inverse := tendsto_inv_atTop_zero.comp denominator
  convert inverse using 1
  funext temperature
  rw [(mode.atTemperature temperature).the_computed_occupation_is_the_fermi_dirac_law]
  simp [atTemperature, inverseTemperature, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem direct_zero_temperature_substitution_disagrees_with_the_physical_limit
    (mode : FermionMode) (constantPositive : 0 < mode.boltzmannConstant)
    (above : mode.chemicalPotential < mode.energy) :
    (mode.atTemperature 0).occupation = 1 / 2 ∧
      Tendsto (fun temperature => (mode.atTemperature temperature).occupation) (𝓝[>] 0) (𝓝 0) ∧
        ¬ContinuousWithinAt (fun temperature => (mode.atTemperature temperature).occupation) (Ioi 0) 0 := by
  have substituted := (mode.atTemperature 0).totalized_zero_temperature_substitution_gives_half_occupation rfl
  have limiting := mode.an_above_chemical_potential_mode_empties_in_the_actual_zero_temperature_limit constantPositive above
  refine ⟨substituted, limiting, ?_⟩
  intro continuous
  have impossible := tendsto_nhds_unique limiting continuous
  change 0 = (mode.atTemperature 0).occupation at impossible
  rw [substituted] at impossible
  norm_num at impossible

def NonvacuousThermalFermionAt (mode : FermionMode) : Prop :=
  mode.PhysicalDomainAt ∧ mode.ensemble.NonvacuousFiniteCanonicalWeightsAt ∧
    (0 < mode.occupation ∧ mode.occupation < 1) ∧
      mode.meanNumber = mode.occupation ∧
        mode.meanEnergy - mode.temperature * mode.entropy - mode.chemicalPotential * mode.meanNumber = mode.grandPotential ∧
          HasDerivAt mode.trialGrandFreeEnergy 0 mode.occupation

theorem a_positive_temperature_fermion_realizes_the_thermal_gibbs_logic
    (mode : FermionMode) (physical : mode.PhysicalDomainAt) : mode.NonvacuousThermalFermionAt :=
  ⟨physical, mode.the_public_canonical_api_normalizes_the_two_occupation_states,
    ⟨mode.both_occupation_probabilities_are_strictly_between_zero_and_one.1,
      mode.both_occupation_probabilities_are_strictly_between_zero_and_one.2.1⟩,
    mode.the_mean_number_and_energy_are_actual_gibbs_averages.1,
    mode.the_gibbs_averages_give_the_actual_grand_free_energy physical,
    mode.the_computed_fermi_occupation_is_a_stationary_grand_free_energy physical⟩

end FermionMode

open OrbitalPhysics

universe uMode

/-- The state index is a spectral index, not the mean electron number. -/
structure Spectrum (Mode : Type uMode) where
  boltzmannConstant : Real
  temperature : Real
  chemicalPotential : Real
  potential : Density
  energy : Mode → Real
  wave : Mode → SpinOrbital

namespace Spectrum

variable {Mode : Type uMode}

def mode (spectrum : Spectrum Mode) (index : Mode) : FermionMode where
  boltzmannConstant := spectrum.boltzmannConstant
  temperature := spectrum.temperature
  chemicalPotential := spectrum.chemicalPotential
  energy := spectrum.energy index

def occupation (spectrum : Spectrum Mode) (index : Mode) : Real :=
  (spectrum.mode index).occupation

def density (spectrum : Spectrum Mode) : Density :=
  fun position => ∑' index, spectrum.occupation index * orbitalDensity (spectrum.wave index) position

def meanNumber (spectrum : Spectrum Mode) : Real := ∑' index, spectrum.occupation index

def kinetic (spectrum : Spectrum Mode) : Real :=
  ∑' index, spectrum.occupation index * kineticEnergy (spectrum.wave index)

def entropy (spectrum : Spectrum Mode) : Real := ∑' index, (spectrum.mode index).entropy

def internalFreeEnergy (spectrum : Spectrum Mode) : Real :=
  spectrum.kinetic - spectrum.temperature * spectrum.entropy

def occupationLaw (spectrum : Spectrum Mode) : Measure (Mode → Bool) :=
  Measure.infinitePi (fun index => (spectrum.mode index).ensemble.law)

local instance individualOccupationLaw_isProbabilityMeasure (spectrum : Spectrum Mode) (index : Mode) :
    IsProbabilityMeasure (spectrum.mode index).ensemble.law :=
  (spectrum.mode index).ensemble.finite_canonical_probability_law_is_normalized

instance occupationLaw_isProbabilityMeasure (spectrum : Spectrum Mode) : IsProbabilityMeasure spectrum.occupationLaw := by
  unfold occupationLaw
  infer_instance

theorem the_noninteracting_mode_law_is_the_actual_product_of_gibbs_distributions
    (spectrum : Spectrum Mode) :
    ProbabilityTheory.iIndepFun (fun index (configuration : Mode → Bool) => configuration index) spectrum.occupationLaw := by
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun index => (spectrum.mode index).ensemble.law)
    (X := fun _ value => value) (fun _ => measurable_id)

theorem each_mode_marginal_is_its_actual_binary_gibbs_law
    (spectrum : Spectrum Mode) (index : Mode) :
    Measure.map (fun configuration : Mode → Bool => configuration index) spectrum.occupationLaw =
      (spectrum.mode index).ensemble.law :=
  Measure.infinitePi_map_eval (fun index => (spectrum.mode index).ensemble.law) index

theorem the_joint_law_has_the_computed_fermi_occupation_probability
    (spectrum : Spectrum Mode) (index : Mode) :
    (spectrum.occupationLaw {configuration | configuration index = true}).toReal = spectrum.occupation index := by
  have marginal := spectrum.each_mode_marginal_is_its_actual_binary_gibbs_law index
  have event := congrArg (fun law : Measure Bool => (law {true}).toReal) marginal
  dsimp only at event
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton true)] at event
  change (spectrum.occupationLaw {configuration | configuration index = true}).toReal = _ at event
  rw [PhysicsLogic.Framework.FiniteCanonicalData.law,
    PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
    PhysicsLogic.Framework.FiniteCanonicalData.finite_canonical_pmf_has_the_computed_probability] at event
  exact event

def PhysicalDomainAt (spectrum : Spectrum Mode) : Prop :=
  0 < spectrum.boltzmannConstant ∧ 0 < spectrum.temperature

def OrthonormalAt (spectrum : Spectrum Mode) : Prop :=
  (∀ index, Integrable (orbitalDensity (spectrum.wave index)) ∧ normMass (spectrum.wave index) = 1) ∧
    ∀ left right, left ≠ right →
      Integrable (overlapDensity (spectrum.wave left) (spectrum.wave right)) ∧
        overlap (spectrum.wave left) (spectrum.wave right) = 0

/-- Completeness is a substantive Hilbert-space input, not a finite occupied list. -/
def CompleteAt (spectrum : Spectrum Mode) : Prop :=
  ∀ test : SpinOrbital, (∀ spin, Integrable (fun position => Complex.normSq (test spin position))) →
    (∀ index, Integrable (overlapDensity (spectrum.wave index) test) ∧ overlap (spectrum.wave index) test = 0) →
      ∀ spin, test spin =ᵐ[volume] 0

def SchrodingerEquationsAt (spectrum : Spectrum Mode) : Prop :=
  ∀ index spin, ∀ᵐ position,
    kineticAction (spectrum.wave index) spin position +
      (spectrum.potential position : Complex) * spectrum.wave index spin position =
        (spectrum.energy index : Complex) * spectrum.wave index spin position

def SummabilityDomainAt (spectrum : Spectrum Mode) : Prop :=
  Summable spectrum.occupation ∧ Integrable spectrum.density ∧
    Summable (fun index => spectrum.occupation index * kineticEnergy (spectrum.wave index)) ∧
      Summable (fun index => (spectrum.mode index).entropy)

def ReferenceAt (spectrum : Spectrum Mode) : Prop :=
  Countable Mode ∧ Nonempty Mode ∧ spectrum.PhysicalDomainAt ∧ spectrum.OrthonormalAt ∧
    spectrum.CompleteAt ∧ (∀ index, WeakKineticDomainAt (spectrum.wave index)) ∧
      spectrum.SchrodingerEquationsAt ∧ spectrum.SummabilityDomainAt

theorem each_spectral_mode_has_the_computed_fermi_dirac_occupation
    (spectrum : Spectrum Mode) (index : Mode) :
    spectrum.occupation index =
      1 / (Real.exp ((spectrum.energy index - spectrum.chemicalPotential) /
        (spectrum.boltzmannConstant * spectrum.temperature)) + 1) := by
  rw [occupation, FermionMode.the_computed_occupation_is_the_fermi_dirac_law]
  simp [FermionMode.inverseTemperature, mode, div_eq_mul_inv, mul_comm]

theorem the_weighted_orbital_density_is_nonnegative (spectrum : Spectrum Mode) (position : Position) :
    0 ≤ spectrum.density position := by
  apply tsum_nonneg
  intro index
  apply mul_nonneg (spectrum.mode index).both_occupation_probabilities_are_strictly_between_zero_and_one.1.le
  exact Finset.sum_nonneg (fun spin _ => Complex.normSq_nonneg _)

theorem integrating_each_normalized_weighted_orbital_gives_its_mean_occupation
    (spectrum : Spectrum Mode) (normalized : spectrum.OrthonormalAt) (index : Mode) :
    (∫ position, spectrum.occupation index * orbitalDensity (spectrum.wave index) position) =
      spectrum.occupation index := by
  rw [integral_const_mul]
  change spectrum.occupation index * normMass (spectrum.wave index) = _
  rw [(normalized.1 index).2, mul_one]

theorem spectral_summability_controls_the_actual_weighted_density_integrals
    (spectrum : Spectrum Mode) (normalized : spectrum.OrthonormalAt)
    (summable : Summable spectrum.occupation) :
    Summable (fun index => ∫ position,
      ‖spectrum.occupation index * orbitalDensity (spectrum.wave index) position‖) := by
  convert summable using 1
  funext index
  have nonnegative (position : Position) :
      0 ≤ spectrum.occupation index * orbitalDensity (spectrum.wave index) position :=
    mul_nonneg (spectrum.mode index).both_occupation_probabilities_are_strictly_between_zero_and_one.1.le
      (Finset.sum_nonneg (fun spin _ => Complex.normSq_nonneg _))
  simp_rw [Real.norm_of_nonneg (nonnegative _)]
  exact spectrum.integrating_each_normalized_weighted_orbital_gives_its_mean_occupation normalized index

theorem the_integrated_thermal_density_is_the_mean_number_not_a_state_count
    [Countable Mode] (spectrum : Spectrum Mode) (normalized : spectrum.OrthonormalAt)
    (summable : Summable spectrum.occupation) :
    (∫ position, spectrum.density position) = spectrum.meanNumber := by
  have exchanged := integral_tsum_of_summable_integral_norm
    (fun index => (normalized.1 index).1.const_mul (spectrum.occupation index))
    (spectrum.spectral_summability_controls_the_actual_weighted_density_integrals normalized summable)
  change (∫ position, ∑' index, spectrum.occupation index * orbitalDensity (spectrum.wave index) position) =
    ∑' index, spectrum.occupation index
  rw [← exchanged]
  exact tsum_congr (spectrum.integrating_each_normalized_weighted_orbital_gives_its_mean_occupation normalized)

theorem a_finite_available_spectrum_cannot_have_every_mode_filled
    [Fintype Mode] [Nonempty Mode] (spectrum : Spectrum Mode) :
    spectrum.meanNumber < Fintype.card Mode := by
  rw [meanNumber, tsum_fintype]
  calc
    _ < ∑ _index : Mode, (1 : Real) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun index _ => (spectrum.mode index).both_occupation_probabilities_are_strictly_between_zero_and_one.2.1)
    _ = _ := by simp

theorem finite_mode_count_calibration_requires_more_modes_than_mean_particles
    [Fintype Mode] [Nonempty Mode] (spectrum : Spectrum Mode) (number : Real)
    (calibrated : spectrum.meanNumber = number) : number < Fintype.card Mode := by
  rw [← calibrated]
  exact spectrum.a_finite_available_spectrum_cannot_have_every_mode_filled

def shifted (spectrum : Spectrum Mode) (constant : Real) : Spectrum Mode :=
  { spectrum with
    chemicalPotential := spectrum.chemicalPotential + constant
    potential := fun position => spectrum.potential position + constant
    energy := fun index => spectrum.energy index + constant }

theorem the_thermal_potential_gauge_shifts_the_energy_and_chemical_potential_together
    (spectrum : Spectrum Mode) (constant : Real) :
    (spectrum.shifted constant).occupation = spectrum.occupation ∧
      (spectrum.shifted constant).density = spectrum.density ∧
        (spectrum.shifted constant).meanNumber = spectrum.meanNumber := by
  have occupations : (spectrum.shifted constant).occupation = spectrum.occupation := by
    funext index
    exact (spectrum.mode index).a_common_energy_and_chemical_potential_shift_preserves_occupation constant
  refine ⟨occupations, ?_, ?_⟩
  · funext position
    change (∑' index, (spectrum.shifted constant).occupation index * orbitalDensity (spectrum.wave index) position) = _
    rw [occupations]
    rfl
  · simp only [meanNumber, occupations]

theorem the_actual_schrodinger_equations_survive_a_common_thermal_gauge_shift
    (spectrum : Spectrum Mode) (constant : Real) (equations : spectrum.SchrodingerEquationsAt) :
    (spectrum.shifted constant).SchrodingerEquationsAt := by
  intro index spin
  filter_upwards [equations index spin] with position equation
  dsimp [shifted]
  push_cast
  linear_combination equation

theorem the_common_thermal_gauge_shift_preserves_kinetic_energy_and_entropy
    (spectrum : Spectrum Mode) (constant : Real) :
    (spectrum.shifted constant).kinetic = spectrum.kinetic ∧
      (spectrum.shifted constant).entropy = spectrum.entropy := by
  have occupations := (spectrum.the_thermal_potential_gauge_shifts_the_energy_and_chemical_potential_together constant).1
  constructor
  · unfold kinetic
    rw [occupations]
    rfl
  · apply tsum_congr
    intro index
    exact (spectrum.mode index).a_common_grand_energy_shift_preserves_the_actual_mode_entropy constant

theorem a_common_thermal_gauge_shift_preserves_the_complete_reference_domain
    (spectrum : Spectrum Mode) (constant : Real) (reference : spectrum.ReferenceAt) :
    (spectrum.shifted constant).ReferenceAt := by
  have occupations := spectrum.the_thermal_potential_gauge_shifts_the_energy_and_chemical_potential_together constant
  have entropyEquality (index : Mode) : ((spectrum.shifted constant).mode index).entropy = (spectrum.mode index).entropy :=
    (spectrum.mode index).a_common_grand_energy_shift_preserves_the_actual_mode_entropy constant
  have domain := reference.2.2.2.2.2.2.2
  refine ⟨reference.1, reference.2.1, reference.2.2.1, reference.2.2.2.1,
    reference.2.2.2.2.1, reference.2.2.2.2.2.1,
    spectrum.the_actual_schrodinger_equations_survive_a_common_thermal_gauge_shift constant reference.2.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · rw [occupations.1]
    exact domain.1
  · rw [occupations.2.1]
    exact domain.2.1
  · rw [occupations.1]
    exact domain.2.2.1
  · simpa only [entropyEquality] using domain.2.2.2

def RealizesDensityAt (spectrum : Spectrum Mode) (density : Density) (kinetic entropy : Real) : Prop :=
  spectrum.ReferenceAt ∧ spectrum.density = density ∧ spectrum.kinetic = kinetic ∧ spectrum.entropy = entropy

theorem a_thermal_reference_realizes_a_positive_normalized_mean_particle_number
    (spectrum : Spectrum Mode) (reference : spectrum.ReferenceAt) :
    Integrable spectrum.density ∧
      (∀ position, 0 ≤ spectrum.density position) ∧
        (∫ position, spectrum.density position) = spectrum.meanNumber ∧ 0 < spectrum.meanNumber := by
  letI := reference.1
  letI := reference.2.1
  have domain := reference.2.2.2.2.2.2.2
  refine ⟨domain.2.1, spectrum.the_weighted_orbital_density_is_nonnegative,
    spectrum.the_integrated_thermal_density_is_the_mean_number_not_a_state_count reference.2.2.2.1 domain.1, ?_⟩
  obtain ⟨index⟩ := (inferInstance : Nonempty Mode)
  exact lt_of_lt_of_le (spectrum.mode index).both_occupation_probabilities_are_strictly_between_zero_and_one.1
    (Summable.le_tsum domain.1 index (fun _ _ =>
      (spectrum.mode _).both_occupation_probabilities_are_strictly_between_zero_and_one.1.le))

end Spectrum

/-- Density variations at fixed T and chemical potential may change the mean number. -/
structure GrandVariationData where
  density : Density
  external : Density
  referencePotential : Density
  chemicalPotential : Real
  referenceChemicalPotential : Real
  internalFreeEnergy : Density → Real
  internalDerivative : Density
  correctionFunctional : Density → Real
  correctionPotential : Density
  representable : Density → Prop

namespace GrandVariationData

def localPotential (data : GrandVariationData) : Density :=
  effectivePotential data.external data.density data.correctionPotential

def grandPotential (data : GrandVariationData) (density : Density) : Real :=
  potentialEnergy data.external density + hartreeEnergy density + data.internalFreeEnergy density +
    data.correctionFunctional density - data.chemicalPotential * ∫ position, density position

def DensityDomainAt (data : GrandVariationData) (candidate : Density) : Prop :=
  Integrable candidate ∧ (∀ᵐ position, 0 ≤ candidate position) ∧ data.representable candidate

def AdmissibleDirectionAt (data : GrandVariationData) (direction : Density) : Prop :=
  Integrable direction ∧ ∃ radius : Real, 0 < radius ∧ ∀ parameter, |parameter| < radius →
    data.DensityDomainAt (densityVariation data.density direction parameter)

def StationaryAt (data : GrandVariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    HasDerivAt (fun parameter => data.grandPotential (densityVariation data.density direction parameter)) 0 0

def FunctionalDerivativeAt (data : GrandVariationData) (functional : Density → Real) (coefficient : Density) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    Integrable (fun position => direction position * coefficient position) ∧
      HasDerivAt (fun parameter => functional (densityVariation data.density direction parameter))
        (∫ position, direction position * coefficient position) 0

def ComponentVariationsAt (data : GrandVariationData) : Prop :=
  data.FunctionalDerivativeAt (potentialEnergy data.external) data.external ∧
    data.FunctionalDerivativeAt hartreeEnergy (hartreePotential data.density) ∧
      data.FunctionalDerivativeAt data.internalFreeEnergy data.internalDerivative ∧
        data.FunctionalDerivativeAt data.correctionFunctional data.correctionPotential ∧
          data.FunctionalDerivativeAt (fun candidate => data.chemicalPotential * ∫ position, candidate position)
            (fun _ => data.chemicalPotential)

def ReferenceEulerAt (data : GrandVariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    (∫ position, direction position *
      (data.internalDerivative position + data.referencePotential position - data.referenceChemicalPotential)) = 0

def VariationIntegrableAt (data : GrandVariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    Integrable (fun position => direction position *
      (data.internalDerivative position + data.localPotential position - data.chemicalPotential)) ∧
      Integrable (fun position => direction position *
        (data.internalDerivative position + data.referencePotential position - data.referenceChemicalPotential))

/-- Unlike the fixed-number fundamental lemma, unrestricted variations detect constants. -/
def UnconstrainedSeparationAt (data : GrandVariationData) : Prop :=
  ∀ difference : Density, LocallyIntegrable difference volume →
    (∀ direction, data.AdmissibleDirectionAt direction → (∫ position, direction position * difference position) = 0) →
      difference =ᵐ[volume] 0

def LocalFirstVariationAt (data : GrandVariationData) : Prop :=
  ∀ direction, data.AdmissibleDirectionAt direction →
    HasDerivAt (fun parameter => data.grandPotential (densityVariation data.density direction parameter))
      (∫ position, direction position *
        (data.internalDerivative position + data.localPotential position - data.chemicalPotential)) 0

theorem the_grand_potential_variation_retains_the_chemical_number_term
    (data : GrandVariationData) (components : data.ComponentVariationsAt) : data.LocalFirstVariationAt := by
  intro direction admitted
  have external := components.1 direction admitted
  have hartree := components.2.1 direction admitted
  have internal := components.2.2.1 direction admitted
  have correction := components.2.2.2.1 direction admitted
  have number := components.2.2.2.2 direction admitted
  have combined := (((external.2.add hartree.2).add internal.2).add correction.2).sub number.2
  have integralValue :
      (∫ position, direction position *
        (data.internalDerivative position + data.localPotential position - data.chemicalPotential)) =
      (∫ position, direction position * data.external position) +
        (∫ position, direction position * hartreePotential data.density position) +
        (∫ position, direction position * data.internalDerivative position) +
        (∫ position, direction position * data.correctionPotential position) -
        ∫ position, direction position * data.chemicalPotential := by
    calc
      _ = ∫ position, (((direction position * data.external position +
          direction position * hartreePotential data.density position) +
          direction position * data.internalDerivative position) +
          direction position * data.correctionPotential position) - direction position * data.chemicalPotential :=
        integral_congr_ae (Filter.Eventually.of_forall (fun position => by dsimp [localPotential, effectivePotential]; ring))
      _ = _ := by
        have combinedIntegrable : Integrable (fun position =>
            ((direction position * data.external position + direction position * hartreePotential data.density position) +
              direction position * data.internalDerivative position) + direction position * data.correctionPotential position) :=
          ((external.1.add hartree.1).add internal.1).add correction.1
        have numberIntegrable : Integrable (fun position => direction position * data.chemicalPotential) := number.1
        calc
          _ = (∫ position, ((direction position * data.external position +
              direction position * hartreePotential data.density position) +
              direction position * data.internalDerivative position) + direction position * data.correctionPotential position) -
              ∫ position, direction position * data.chemicalPotential :=
            integral_sub combinedIntegrable numberIntegrable
          _ = _ := by
            congr 1
            calc
              _ = (∫ position, (direction position * data.external position +
                  direction position * hartreePotential data.density position) +
                  direction position * data.internalDerivative position) +
                  ∫ position, direction position * data.correctionPotential position :=
                integral_add ((external.1.add hartree.1).add internal.1) correction.1
              _ = _ := by
                congr 1
                calc
                  _ = (∫ position, direction position * data.external position +
                      direction position * hartreePotential data.density position) +
                      ∫ position, direction position * data.internalDerivative position :=
                    integral_add (external.1.add hartree.1) internal.1
                  _ = _ := by rw [integral_add external.1 hartree.1]
  change HasDerivAt (fun parameter => data.grandPotential (densityVariation data.density direction parameter)) _ 0 at combined
  rw [← integralValue] at combined
  exact combined

theorem a_grand_canonical_minimum_requires_its_actual_differentiable_domain
    (data : GrandVariationData)
    (minimum : ∀ candidate, data.DensityDomainAt candidate → data.grandPotential data.density ≤ data.grandPotential candidate)
    (variation : data.LocalFirstVariationAt) : data.StationaryAt := by
  intro direction admitted
  obtain ⟨radius, positive, domain⟩ := admitted.2
  have localMinimum : IsLocalMin (fun parameter => data.grandPotential (densityVariation data.density direction parameter)) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Real) positive] with parameter near
    have small : |parameter| < radius := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using near
    have atZero : densityVariation data.density direction 0 = data.density := by
      funext position
      simp [densityVariation]
    rw [atZero]
    exact minimum _ (domain parameter small)
  have derivative := variation direction admitted
  simpa only [localMinimum.hasDerivAt_eq_zero derivative] using derivative

theorem grand_stationarity_compares_the_potentials_relative_to_their_chemical_potentials
    (data : GrandVariationData) (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt) :
    ∀ direction, data.AdmissibleDirectionAt direction →
      (∫ position, direction position *
        (data.localPotential position - data.referencePotential position -
          (data.chemicalPotential - data.referenceChemicalPotential))) = 0 := by
  intro direction admitted
  have localEquation := (variation direction admitted).unique (stationary direction admitted)
  have referenceEquation := reference direction admitted
  calc
    _ = ∫ position, direction position *
        (data.internalDerivative position + data.localPotential position - data.chemicalPotential) -
      direction position * (data.internalDerivative position + data.referencePotential position - data.referenceChemicalPotential) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun position => by ring))
    _ = _ := integral_sub (integrable direction admitted).1 (integrable direction admitted).2
    _ = 0 := by rw [localEquation, referenceEquation]; ring

theorem unrestricted_thermal_variations_fix_the_gauge_shift_to_the_chemical_potential_difference
    (data : GrandVariationData) (stationary : data.StationaryAt) (variation : data.LocalFirstVariationAt)
    (reference : data.ReferenceEulerAt) (integrable : data.VariationIntegrableAt)
    (separation : data.UnconstrainedSeparationAt)
    (locallyIntegrable : LocallyIntegrable (fun position => data.localPotential position -
      data.referencePotential position - (data.chemicalPotential - data.referenceChemicalPotential)) volume) :
    data.localPotential =ᵐ[volume] fun position =>
      data.referencePotential position + (data.chemicalPotential - data.referenceChemicalPotential) := by
  have equality := separation _ locallyIntegrable
    (data.grand_stationarity_compares_the_potentials_relative_to_their_chemical_potentials
      stationary variation reference integrable)
  filter_upwards [equality] with position equal
  change data.localPotential position - data.referencePotential position -
    (data.chemicalPotential - data.referenceChemicalPotential) = 0 at equal
  linarith

end GrandVariationData

/-- A fixed-volume temperature path. Number conservation is a separate condition. -/
structure CaloricPath where
  number : Nat
  external : Density
  density : Real → Density
  chemicalPotential : Real → Real
  kineticFunctional : Real → Density → Real
  entropyFunctional : Real → Density → Real
  internalDensityDerivative : Real → Density → Density
  uniformInteractingFreeEnergy : Real → Real → Real
  uniformNoninteractingFreeEnergy : Real → Real → Real

namespace CaloricPath

def noninteractingFreeEnergy (path : CaloricPath) (temperature : Real) (density : Density) : Real :=
  path.kineticFunctional temperature density - temperature * path.entropyFunctional temperature density

def exchangeCorrelationPerParticle (path : CaloricPath) (temperature density : Real) : Real :=
  path.uniformInteractingFreeEnergy temperature density - path.uniformNoninteractingFreeEnergy temperature density

def exchangeCorrelationFreeEnergy (path : CaloricPath) (temperature : Real) (density : Density) : Real :=
  localExchangeCorrelationEnergy (path.exchangeCorrelationPerParticle temperature) density

def localInternalFreeEnergy (path : CaloricPath) (temperature : Real) (density : Density) : Real :=
  path.noninteractingFreeEnergy temperature density + path.exchangeCorrelationFreeEnergy temperature density

def freeEnergy (path : CaloricPath) (temperature : Real) : Real :=
  potentialEnergy path.external (path.density temperature) + hartreeEnergy (path.density temperature) +
    path.localInternalFreeEnergy temperature (path.density temperature)

def grandPotential (path : CaloricPath) (temperature : Real) : Real :=
  path.freeEnergy temperature - path.chemicalPotential temperature * ∫ position, path.density temperature position

def negativeFreeEnergySlope (path : CaloricPath) (temperature : Real) : Real := -deriv path.freeEnergy temperature

def entropy (path : CaloricPath) (temperature : Real) : Real :=
  -deriv (fun value => path.localInternalFreeEnergy value (path.density temperature)) temperature

def heatCapacity (path : CaloricPath) (temperature : Real) : Real := temperature * deriv path.entropy temperature

def densitySlope (path : CaloricPath) (temperature : Real) : Density :=
  fun position => deriv (fun value => path.density value position) temperature

def exchangeCorrelationPotential (path : CaloricPath) (temperature : Real) : Density :=
  fun position => localChemicalPotential (path.exchangeCorrelationPerParticle temperature) (path.density temperature position)

def effectivePotential (path : CaloricPath) (temperature : Real) : Density :=
  OrbitalPhysics.effectivePotential path.external (path.density temperature) (path.exchangeCorrelationPotential temperature)

def noninteractingPartialTemperatureDerivative (path : CaloricPath) (temperature : Real) : Real :=
  deriv (fun value => path.noninteractingFreeEnergy value (path.density temperature)) temperature

def exchangeCorrelationTemperatureDerivative (path : CaloricPath) (temperature density : Real) : Real :=
  deriv (fun value => path.exchangeCorrelationPerParticle value density) temperature

def exchangeCorrelationEntropyCorrection (path : CaloricPath) (temperature : Real) : Real :=
  ∫ position, path.density temperature position *
    path.exchangeCorrelationTemperatureDerivative temperature (path.density temperature position)

def numberSlope (path : CaloricPath) (temperature : Real) : Real := ∫ position, path.densitySlope temperature position

def densityWork (path : CaloricPath) (temperature : Real) : Real :=
  ∫ position, path.densitySlope temperature position *
    (path.internalDensityDerivative temperature (path.density temperature) position + path.effectivePotential temperature position)

def FixedNumberNearAt (path : CaloricPath) (temperature : Real) : Prop :=
  ∀ᶠ value in 𝓝 temperature, (∫ position, path.density value position) = path.number

def TemperatureCalculusAt (path : CaloricPath) (temperature : Real) : Prop :=
  (∀ᵐ position, HasDerivAt (fun value => path.density value position) (path.densitySlope temperature position) temperature) ∧
    Integrable (path.densitySlope temperature) ∧
    HasDerivAt (fun value => ∫ position, path.density value position) (path.numberSlope temperature) temperature ∧
    HasDerivAt path.freeEnergy (path.densityWork temperature + path.noninteractingPartialTemperatureDerivative temperature +
      path.exchangeCorrelationEntropyCorrection temperature) temperature ∧
    HasDerivAt (fun value => path.noninteractingFreeEnergy value (path.density temperature))
      (-path.entropyFunctional temperature (path.density temperature)) temperature ∧
    HasDerivAt (fun value => path.exchangeCorrelationFreeEnergy value (path.density temperature))
      (path.exchangeCorrelationEntropyCorrection temperature) temperature ∧
    (∀ᵐ position, HasDerivAt (fun value => path.exchangeCorrelationPerParticle value (path.density temperature position))
      (path.exchangeCorrelationTemperatureDerivative temperature (path.density temperature position)) temperature) ∧
    Integrable (fun position => path.density temperature position *
      path.exchangeCorrelationTemperatureDerivative temperature (path.density temperature position))

/-- Equation (3.6) contracted with the actual temperature derivative of the density. -/
def EulerAlongDensityPathAt (path : CaloricPath) (temperature : Real) : Prop :=
  Integrable (fun position => path.densitySlope temperature position *
    (path.internalDensityDerivative temperature (path.density temperature) position + path.effectivePotential temperature position)) ∧
    (∫ position, path.densitySlope temperature position *
      (path.internalDensityDerivative temperature (path.density temperature) position +
        path.effectivePotential temperature position - path.chemicalPotential temperature)) = 0

theorem a_fixed_mean_number_makes_the_actual_number_derivative_zero
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature)
    (fixed : path.FixedNumberNearAt temperature) : path.numberSlope temperature = 0 := by
  have constantDerivative := (hasDerivAt_const temperature (path.number : Real)).congr_of_eventuallyEq fixed
  exact calculus.2.2.1.unique constantDerivative

theorem the_density_path_term_is_chemical_work_until_number_conservation_is_used
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature)
    (euler : path.EulerAlongDensityPathAt temperature) :
    path.densityWork temperature = path.chemicalPotential temperature * path.numberSlope temperature := by
  have difference :
      (∫ position, path.densitySlope temperature position *
        (path.internalDensityDerivative temperature (path.density temperature) position +
          path.effectivePotential temperature position - path.chemicalPotential temperature)) =
      path.densityWork temperature - path.chemicalPotential temperature * path.numberSlope temperature := by
    calc
      _ = ∫ position, path.densitySlope temperature position *
          (path.internalDensityDerivative temperature (path.density temperature) position + path.effectivePotential temperature position) -
          path.chemicalPotential temperature * path.densitySlope temperature position :=
        integral_congr_ae (Filter.Eventually.of_forall (fun _ => by ring))
      _ = (∫ position, path.densitySlope temperature position *
          (path.internalDensityDerivative temperature (path.density temperature) position + path.effectivePotential temperature position)) -
          ∫ position, path.chemicalPotential temperature * path.densitySlope temperature position :=
        integral_sub euler.1 (calculus.2.1.const_mul _)
      _ = _ := by rw [integral_const_mul]; rfl
  rw [euler.2] at difference
  linarith

theorem differentiating_the_actual_free_energy_retains_the_chemical_work_correction
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature)
    (euler : path.EulerAlongDensityPathAt temperature) :
    path.negativeFreeEnergySlope temperature = path.entropyFunctional temperature (path.density temperature) -
      path.exchangeCorrelationEntropyCorrection temperature - path.chemicalPotential temperature * path.numberSlope temperature := by
  have partialDerivative := calculus.2.2.2.2.1.deriv
  change path.noninteractingPartialTemperatureDerivative temperature =
    -path.entropyFunctional temperature (path.density temperature) at partialDerivative
  rw [negativeFreeEnergySlope, calculus.2.2.2.1.deriv,
    path.the_density_path_term_is_chemical_work_until_number_conservation_is_used temperature calculus euler, partialDerivative]
  ring

theorem the_fixed_density_partial_derivative_defines_the_actual_thermal_entropy
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature) :
    path.entropy temperature = path.entropyFunctional temperature (path.density temperature) -
      path.exchangeCorrelationEntropyCorrection temperature := by
  have partialDerivative := calculus.2.2.2.2.1.add calculus.2.2.2.2.2.1
  change HasDerivAt (fun value => path.localInternalFreeEnergy value (path.density temperature)) _ temperature at partialDerivative
  rw [entropy, partialDerivative.deriv]
  ring

theorem fixed_number_thermodynamics_identifies_entropy_with_the_total_free_energy_slope
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature)
    (euler : path.EulerAlongDensityPathAt temperature) (fixed : path.FixedNumberNearAt temperature) :
    path.negativeFreeEnergySlope temperature = path.entropy temperature ∧
      path.entropy temperature = path.entropyFunctional temperature (path.density temperature) -
        path.exchangeCorrelationEntropyCorrection temperature := by
  have entropyValue := path.the_fixed_density_partial_derivative_defines_the_actual_thermal_entropy temperature calculus
  refine ⟨?_, entropyValue⟩
  rw [path.differentiating_the_actual_free_energy_retains_the_chemical_work_correction temperature calculus euler,
    path.a_fixed_mean_number_makes_the_actual_number_derivative_zero temperature calculus fixed, entropyValue]
  ring

/-- Literal plus sign in printed (3.13), kept distinct from the derived thermodynamic identity. -/
def PrintedEquationThirteenAt (path : CaloricPath) (temperature : Real) : Prop :=
  path.entropy temperature = path.entropyFunctional temperature (path.density temperature) +
    path.exchangeCorrelationEntropyCorrection temperature

theorem the_printed_entropy_plus_sign_agrees_with_free_energy_thermodynamics_only_when_its_correction_vanishes
    (path : CaloricPath) (temperature : Real) (calculus : path.TemperatureCalculusAt temperature) :
    path.PrintedEquationThirteenAt temperature ↔ path.exchangeCorrelationEntropyCorrection temperature = 0 := by
  have thermodynamic := path.the_fixed_density_partial_derivative_defines_the_actual_thermal_entropy temperature calculus
  unfold PrintedEquationThirteenAt
  constructor <;> intro hypothesis <;> linarith

theorem differentiating_the_uniform_free_energy_difference_fixes_its_temperature_sign
    (path : CaloricPath) (temperature density : Real)
    (interacting : DifferentiableAt Real (fun value => path.uniformInteractingFreeEnergy value density) temperature)
    (noninteracting : DifferentiableAt Real (fun value => path.uniformNoninteractingFreeEnergy value density) temperature) :
    path.exchangeCorrelationTemperatureDerivative temperature density =
      -((-deriv (fun value => path.uniformInteractingFreeEnergy value density) temperature) -
        (-deriv (fun value => path.uniformNoninteractingFreeEnergy value density) temperature)) := by
  have derivative := interacting.hasDerivAt.sub noninteracting.hasDerivAt
  change HasDerivAt (fun value => path.exchangeCorrelationPerParticle value density) _ temperature at derivative
  rw [exchangeCorrelationTemperatureDerivative, derivative.deriv]
  ring

theorem the_actual_helmholtz_energy_is_grand_potential_plus_chemical_mean_number
    (path : CaloricPath) (temperature : Real) :
    path.freeEnergy temperature = path.grandPotential temperature + path.chemicalPotential temperature *
      ∫ position, path.density temperature position := by
  unfold grandPotential
  ring

end CaloricPath

/-- A density of states is a derivative of a normalized energy-counting measure.
Its smooth bulk or resolved-level interpretation remains an analytic input. -/
structure SpectralDensityOfStates where
  energyStates : Measure Real
  lowerEnergy : Real
  chemicalPotential : Real
  normalization : Real

namespace SpectralDensityOfStates

def cumulative (data : SpectralDensityOfStates) (energy : Real) : Real :=
  (data.energyStates (Ioc data.lowerEnergy energy)).toReal / data.normalization

def value (data : SpectralDensityOfStates) : Real := deriv data.cumulative data.chemicalPotential

def RegularAt (data : SpectralDensityOfStates) : Prop :=
  0 < data.normalization ∧ data.lowerEnergy < data.chemicalPotential ∧
    (∀ energy, data.energyStates (Ioc data.lowerEnergy energy) ≠ ⊤) ∧
      HasDerivAt data.cumulative data.value data.chemicalPotential ∧ 0 ≤ data.value

theorem a_regular_density_of_states_is_the_actual_local_state_count_derivative
    (data : SpectralDensityOfStates) (regular : data.RegularAt) :
    HasDerivAt (fun energy => (data.energyStates (Ioc data.lowerEnergy energy)).toReal / data.normalization)
      data.value data.chemicalPotential := regular.2.2.2.1

end SpectralDensityOfStates

structure LowTemperatureData where
  path : CaloricPath
  boltzmannConstant : Real
  effectiveDOS : SpectralDensityOfStates
  uniformInteractingDOS : Real → SpectralDensityOfStates
  uniformNoninteractingDOS : Real → SpectralDensityOfStates
  noninteractingError : Real → Real
  exchangeCorrelationError : Real → Real

namespace LowTemperatureData

def thermalConstant (data : LowTemperatureData) : Real := Real.pi ^ 2 * data.boltzmannConstant ^ 2 / 3

def densityOfStatesCorrection (data : LowTemperatureData) : Real :=
  ∫ position, data.path.density 0 position *
    ((data.uniformInteractingDOS (data.path.density 0 position)).value -
      (data.uniformNoninteractingDOS (data.path.density 0 position)).value)

def noninteractingCoefficient (data : LowTemperatureData) : Real :=
  data.thermalConstant * data.path.number * data.effectiveDOS.value

def exchangeCorrelationCoefficient (data : LowTemperatureData) : Real :=
  data.thermalConstant * data.densityOfStatesCorrection

def gamma (data : LowTemperatureData) : Real :=
  data.thermalConstant * (data.path.number * data.effectiveDOS.value + data.densityOfStatesCorrection)

def noninteractingRemainder (data : LowTemperatureData) (temperature : Real) : Real :=
  data.path.entropyFunctional temperature (data.path.density temperature) - data.noninteractingCoefficient * temperature

/-- The plus here subtracts the thermodynamic leading value, which is negative. -/
def exchangeCorrelationRemainder (data : LowTemperatureData) (temperature : Real) : Real :=
  data.path.exchangeCorrelationEntropyCorrection temperature + data.exchangeCorrelationCoefficient * temperature

def DensityOfStatesDomainAt (data : LowTemperatureData) : Prop :=
  OrbitalPhysics.NumberDensityAt (data.path.density 0) data.path.number ∧ data.effectiveDOS.RegularAt ∧
    data.effectiveDOS.normalization = data.path.number ∧
    (∀ᵐ position, (data.uniformInteractingDOS (data.path.density 0 position)).RegularAt ∧
      (data.uniformNoninteractingDOS (data.path.density 0 position)).RegularAt) ∧
    Integrable (fun position => data.path.density 0 position *
      ((data.uniformInteractingDOS (data.path.density 0 position)).value -
        (data.uniformNoninteractingDOS (data.path.density 0 position)).value))

/-- Controlled Sommerfeld inputs, not an assertion that every finite box has a bulk T-linear heat law. -/
def RegimeAt (data : LowTemperatureData) (temperature : Real) : Prop :=
  0 < temperature ∧ 0 < data.boltzmannConstant ∧ 0 < data.path.number ∧ data.DensityOfStatesDomainAt ∧
    0 ≤ data.noninteractingError temperature ∧ 0 ≤ data.exchangeCorrelationError temperature ∧
    |data.noninteractingRemainder temperature| ≤ data.noninteractingError temperature * temperature ∧
    |data.exchangeCorrelationRemainder temperature| ≤ data.exchangeCorrelationError temperature * temperature ∧
    |deriv data.noninteractingRemainder temperature| ≤ data.noninteractingError temperature ∧
    |deriv data.exchangeCorrelationRemainder temperature| ≤ data.exchangeCorrelationError temperature

def CalculationAt (data : LowTemperatureData) (temperature : Real) : Prop :=
  (∀ᶠ value in 𝓝 temperature, data.path.TemperatureCalculusAt value ∧
    data.path.EulerAlongDensityPathAt value ∧ data.path.FixedNumberNearAt value) ∧
    HasDerivAt data.noninteractingRemainder (deriv data.noninteractingRemainder temperature) temperature ∧
      HasDerivAt data.exchangeCorrelationRemainder (deriv data.exchangeCorrelationRemainder temperature) temperature

theorem the_displayed_gamma_is_the_sum_of_two_distinct_spectral_contributions
    (data : LowTemperatureData) :
    data.gamma = data.noninteractingCoefficient + data.exchangeCorrelationCoefficient := by
  unfold gamma noninteractingCoefficient exchangeCorrelationCoefficient
  ring

theorem the_entropy_identity_retains_both_actual_component_remainders
    (data : LowTemperatureData) (temperature : Real) (calculus : data.path.TemperatureCalculusAt temperature) :
    data.path.entropy temperature = data.gamma * temperature +
      data.noninteractingRemainder temperature - data.exchangeCorrelationRemainder temperature := by
  rw [data.path.the_fixed_density_partial_derivative_defines_the_actual_thermal_entropy temperature calculus,
    data.the_displayed_gamma_is_the_sum_of_two_distinct_spectral_contributions]
  unfold noninteractingRemainder exchangeCorrelationRemainder
  ring

theorem differentiating_the_caloric_argument_requires_the_actual_remainder_derivatives
    (data : LowTemperatureData) (temperature : Real) (calculation : data.CalculationAt temperature) :
    HasDerivAt data.path.entropy
      (data.gamma + deriv data.noninteractingRemainder temperature -
        deriv data.exchangeCorrelationRemainder temperature) temperature := by
  have derivative := (((hasDerivAt_id temperature).const_mul data.gamma).add calculation.2.1).sub calculation.2.2
  have equality : data.path.entropy =ᶠ[𝓝 temperature] fun value =>
      data.gamma * value + data.noninteractingRemainder value - data.exchangeCorrelationRemainder value := by
    filter_upwards [calculation.1] with value inputs
    exact data.the_entropy_identity_retains_both_actual_component_remainders value inputs.1
  simpa only [mul_one] using derivative.congr_of_eventuallyEq equality

theorem the_actual_specific_heat_retains_the_slope_corrections
    (data : LowTemperatureData) (temperature : Real) (positive : 0 < temperature)
    (calculation : data.CalculationAt temperature) :
    data.path.heatCapacity temperature / temperature = data.gamma +
      deriv data.noninteractingRemainder temperature - deriv data.exchangeCorrelationRemainder temperature := by
  rw [CaloricPath.heatCapacity,
    (data.differentiating_the_caloric_argument_requires_the_actual_remainder_derivatives temperature calculation).deriv]
  field_simp

def ControlledSpecificHeatFormulaAt (data : LowTemperatureData) (temperature : Real) : Prop :=
  data.path.negativeFreeEnergySlope temperature = data.path.entropy temperature ∧
    HasDerivAt data.path.entropy
      (data.gamma + deriv data.noninteractingRemainder temperature - deriv data.exchangeCorrelationRemainder temperature) temperature ∧
    |data.path.entropy temperature / temperature - data.gamma| ≤
      data.noninteractingError temperature + data.exchangeCorrelationError temperature ∧
    |data.path.heatCapacity temperature / temperature - data.gamma| ≤
      data.noninteractingError temperature + data.exchangeCorrelationError temperature

theorem the_low_temperature_caloric_route_produces_an_actual_controlled_heat_formula
    (data : LowTemperatureData) (temperature : Real) (regime : data.RegimeAt temperature)
    (calculation : data.CalculationAt temperature) : data.ControlledSpecificHeatFormulaAt temperature := by
  have atTemperature := Filter.Eventually.self_of_nhds calculation.1
  have noninteractingBound := regime.2.2.2.2.2.2.1
  have exchangeCorrelationBound := regime.2.2.2.2.2.2.2.1
  have noninteractingSlopeBound := regime.2.2.2.2.2.2.2.2.1
  have exchangeCorrelationSlopeBound := regime.2.2.2.2.2.2.2.2.2
  refine ⟨(data.path.fixed_number_thermodynamics_identifies_entropy_with_the_total_free_energy_slope
    temperature atTemperature.1 atTemperature.2.1 atTemperature.2.2).1,
    data.differentiating_the_caloric_argument_requires_the_actual_remainder_derivatives temperature calculation, ?_, ?_⟩
  · rw [data.the_entropy_identity_retains_both_actual_component_remainders temperature atTemperature.1]
    have quotient : (data.gamma * temperature + data.noninteractingRemainder temperature -
        data.exchangeCorrelationRemainder temperature) / temperature - data.gamma =
        (data.noninteractingRemainder temperature - data.exchangeCorrelationRemainder temperature) / temperature := by
      field_simp [regime.1.ne']
      ring
    rw [quotient, abs_div, abs_of_pos regime.1]
    apply (div_le_iff₀ regime.1).mpr
    calc
      _ ≤ |data.noninteractingRemainder temperature| + |data.exchangeCorrelationRemainder temperature| := abs_sub _ _
      _ ≤ _ := by nlinarith
  · rw [data.the_actual_specific_heat_retains_the_slope_corrections temperature regime.1 calculation]
    have difference : data.gamma + deriv data.noninteractingRemainder temperature -
        deriv data.exchangeCorrelationRemainder temperature - data.gamma =
        deriv data.noninteractingRemainder temperature - deriv data.exchangeCorrelationRemainder temperature := by ring
    rw [difference]
    exact (abs_sub _ _).trans (add_le_add noninteractingSlopeBound exchangeCorrelationSlopeBound)

theorem vanishing_component_error_budgets_give_the_leading_heat_coefficient
    (data : LowTemperatureData)
    (regime : ∀ᶠ temperature in 𝓝[>] (0 : Real), data.RegimeAt temperature)
    (calculation : ∀ᶠ temperature in 𝓝[>] (0 : Real), data.CalculationAt temperature)
    (noninteractingLimit : Tendsto data.noninteractingError (𝓝[>] 0) (𝓝 0))
    (exchangeCorrelationLimit : Tendsto data.exchangeCorrelationError (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun temperature => data.path.heatCapacity temperature / temperature) (𝓝[>] 0) (𝓝 data.gamma) := by
  have errors : Tendsto (fun temperature => data.noninteractingError temperature + data.exchangeCorrelationError temperature)
      (𝓝[>] 0) (𝓝 0) := by simpa using noninteractingLimit.add exchangeCorrelationLimit
  have lower : Tendsto (fun temperature => data.gamma -
      (data.noninteractingError temperature + data.exchangeCorrelationError temperature)) (𝓝[>] 0) (𝓝 data.gamma) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := data.gamma)).sub errors
  have upper : Tendsto (fun temperature => data.gamma +
      (data.noninteractingError temperature + data.exchangeCorrelationError temperature)) (𝓝[>] 0) (𝓝 data.gamma) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := data.gamma)).add errors
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [regime, calculation] with temperature valid supplied
    have bounds := (abs_le.mp (data.the_low_temperature_caloric_route_produces_an_actual_controlled_heat_formula
      temperature valid supplied).2.2.2).1
    linarith
  · filter_upwards [regime, calculation] with temperature valid supplied
    have bounds := (abs_le.mp (data.the_low_temperature_caloric_route_produces_an_actual_controlled_heat_formula
      temperature valid supplied).2.2.2).2
    linarith

/-- Literal leading plus sign from (3.15), not a hypothesis of the thermodynamic route. -/
def PrintedEquationFifteenAt (data : LowTemperatureData) (temperature density : Real) : Prop :=
  data.path.exchangeCorrelationTemperatureDerivative temperature density = data.thermalConstant * temperature *
    ((data.uniformInteractingDOS density).value - (data.uniformNoninteractingDOS density).value)

def UniformGasEntropyDifferenceAt (data : LowTemperatureData) (temperature density : Real) : Prop :=
  (-deriv (fun value => data.path.uniformInteractingFreeEnergy value density) temperature) -
    (-deriv (fun value => data.path.uniformNoninteractingFreeEnergy value density) temperature) =
      data.thermalConstant * temperature *
        ((data.uniformInteractingDOS density).value - (data.uniformNoninteractingDOS density).value)

theorem the_uniform_gas_entropy_input_gives_the_opposite_sign_to_printed_equation_fifteen
    (data : LowTemperatureData) (temperature density : Real)
    (interacting : DifferentiableAt Real (fun value => data.path.uniformInteractingFreeEnergy value density) temperature)
    (noninteracting : DifferentiableAt Real (fun value => data.path.uniformNoninteractingFreeEnergy value density) temperature)
    (entropyDifference : data.UniformGasEntropyDifferenceAt temperature density) :
    data.path.exchangeCorrelationTemperatureDerivative temperature density =
      -(data.thermalConstant * temperature *
        ((data.uniformInteractingDOS density).value - (data.uniformNoninteractingDOS density).value)) := by
  rw [data.path.differentiating_the_uniform_free_energy_difference_fixes_its_temperature_sign
    temperature density interacting noninteracting, entropyDifference]

theorem the_two_printed_sign_changes_cancel_in_the_displayed_leading_coefficient
    (data : LowTemperatureData) (temperature : Real) :
    data.noninteractingCoefficient * temperature + data.exchangeCorrelationCoefficient * temperature =
      data.noninteractingCoefficient * temperature - (-data.exchangeCorrelationCoefficient * temperature) ∧
    data.noninteractingCoefficient * temperature - (-data.exchangeCorrelationCoefficient * temperature) =
      data.gamma * temperature := by
  rw [data.the_displayed_gamma_is_the_sum_of_two_distinct_spectral_contributions]
  constructor <;> ring

end LowTemperatureData

end ThermalPhysics

universe uThermalDensity uThermalMode uThermalTemperature

/-- Section III keeps the exact Mermin density distinct from the selected local approximation. -/
structure ThermalFramework (DensityLabel : Type uThermalDensity) (Mode : Type uThermalMode)
    (TemperatureLabel : Type uThermalTemperature) where
  densityAt : DensityLabel → OrbitalPhysics.Density
  exactDensityAtTemperature : Real → DensityLabel
  localDensityAtTemperature : Real → DensityLabel
  temperatureValue : TemperatureLabel → Real
  boltzmannConstant : Real
  chemicalPotential : Real → Real
  particleNumber : Nat
  externalPotentialAt : OrbitalPhysics.Density
  exactInternalFreeEnergy : Real → OrbitalPhysics.Density → Real
  kineticDensityFunctional : Real → OrbitalPhysics.Density → Real
  entropyDensityFunctional : Real → OrbitalPhysics.Density → Real
  noninteractingDensityDerivative : Real → OrbitalPhysics.Density → OrbitalPhysics.Density
  uniformInteractingFreeEnergyPerParticle : Real → Real → Real
  uniformNoninteractingFreeEnergyPerParticle : Real → Real → Real
  referenceFor : Real → DensityLabel → ThermalPhysics.Spectrum Mode
  interactingRepresentableAt : Real → OrbitalPhysics.Density → Prop
  effectiveDensityOfStates : ThermalPhysics.SpectralDensityOfStates
  uniformInteractingDensityOfStates : Real → ThermalPhysics.SpectralDensityOfStates
  uniformNoninteractingDensityOfStates : Real → ThermalPhysics.SpectralDensityOfStates
  noninteractingLowTemperatureError : Real → Real
  exchangeCorrelationLowTemperatureError : Real → Real

namespace ThermalFramework

open ThermalPhysics OrbitalPhysics
set_option backward.isDefEq.respectTransparency false

variable {DensityLabel : Type uThermalDensity} {Mode : Type uThermalMode} {TemperatureLabel : Type uThermalTemperature}

def thermalDensity (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) : DensityLabel :=
  framework.localDensityAtTemperature (framework.temperatureValue temperature)

def caloricPath (framework : ThermalFramework DensityLabel Mode TemperatureLabel) : CaloricPath where
  number := framework.particleNumber
  external := framework.externalPotentialAt
  density := fun temperature => framework.densityAt (framework.localDensityAtTemperature temperature)
  chemicalPotential := framework.chemicalPotential
  kineticFunctional := framework.kineticDensityFunctional
  entropyFunctional := framework.entropyDensityFunctional
  internalDensityDerivative := framework.noninteractingDensityDerivative
  uniformInteractingFreeEnergy := framework.uniformInteractingFreeEnergyPerParticle
  uniformNoninteractingFreeEnergy := framework.uniformNoninteractingFreeEnergyPerParticle

def caloricData (framework : ThermalFramework DensityLabel Mode TemperatureLabel) : LowTemperatureData where
  path := framework.caloricPath
  boltzmannConstant := framework.boltzmannConstant
  effectiveDOS := framework.effectiveDensityOfStates
  uniformInteractingDOS := framework.uniformInteractingDensityOfStates
  uniformNoninteractingDOS := framework.uniformNoninteractingDensityOfStates
  noninteractingError := framework.noninteractingLowTemperatureError
  exchangeCorrelationError := framework.exchangeCorrelationLowTemperatureError

def noninteractingInternalFreeEnergy (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Real :=
  framework.caloricPath.noninteractingFreeEnergy (framework.temperatureValue temperature) (framework.densityAt density)

def exactThermalExchangeCorrelationFunctional (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Real :=
  framework.exactInternalFreeEnergy (framework.temperatureValue temperature) (framework.densityAt density) -
    framework.noninteractingInternalFreeEnergy temperature density

def localThermalExchangeCorrelationFunctional (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Real :=
  framework.caloricPath.exchangeCorrelationFreeEnergy (framework.temperatureValue temperature) (framework.densityAt density)

def exactGrandPotentialAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real)
    (density : OrbitalPhysics.Density) : Real :=
  potentialEnergy framework.externalPotentialAt density + hartreeEnergy density + framework.exactInternalFreeEnergy temperature density -
    framework.chemicalPotential temperature * ∫ position, density position

def ExactDensityDomainAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real)
    (density : OrbitalPhysics.Density) : Prop :=
  Integrable density ∧ (∀ᵐ position, 0 ≤ density position) ∧ framework.interactingRepresentableAt temperature density ∧
    OrbitalPhysics.LocalPotentialEnergyDomainAt framework.externalPotentialAt (fun _ => 0) density

def finiteTemperatureVariationalFoundation (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) : Prop :=
  let value := framework.temperatureValue temperature
  let exactDensity := framework.densityAt (framework.exactDensityAtTemperature value)
  0 < framework.boltzmannConstant ∧ 0 < value ∧ framework.ExactDensityDomainAt value exactDensity ∧
    ∀ candidate, framework.ExactDensityDomainAt value candidate →
      framework.exactGrandPotentialAt value exactDensity ≤ framework.exactGrandPotentialAt value candidate

/-- Equation (3.2) decomposes internal free energy, not the entire grand potential. -/
def ExactThermalDecomposition (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) : Prop :=
  ∀ density, framework.exactInternalFreeEnergy (framework.temperatureValue temperature) (framework.densityAt density) =
    framework.noninteractingInternalFreeEnergy temperature density + framework.exactThermalExchangeCorrelationFunctional temperature density

theorem the_exact_thermal_decomposition_retains_the_internal_free_energy_functional
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) :
    framework.ExactThermalDecomposition temperature := by
  intro density
  unfold exactThermalExchangeCorrelationFunctional
  ring

def LocalThermalExchangeCorrelationFormula (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) : Prop :=
  ∀ density, framework.localThermalExchangeCorrelationFunctional temperature density =
    ∫ position, framework.densityAt density position *
      (framework.uniformInteractingFreeEnergyPerParticle (framework.temperatureValue temperature) (framework.densityAt density position) -
        framework.uniformNoninteractingFreeEnergyPerParticle (framework.temperatureValue temperature) (framework.densityAt density position))

theorem the_local_thermal_functional_is_the_actual_uniform_gas_free_energy_integral
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) :
    framework.LocalThermalExchangeCorrelationFormula temperature := by
  intro density
  rfl

def LocalDensityDomainAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real)
    (density : OrbitalPhysics.Density) : Prop :=
  framework.ExactDensityDomainAt temperature density ∧
    OrbitalPhysics.LocalPotentialEnergyDomainAt framework.externalPotentialAt
      (framework.caloricPath.exchangeCorrelationPerParticle temperature) density ∧
    (∀ᵐ position, HasDerivAt (fun value => value * framework.caloricPath.exchangeCorrelationPerParticle temperature value)
      (localChemicalPotential (framework.caloricPath.exchangeCorrelationPerParticle temperature) (density position)) (density position))

def variationDataAtTemperature (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real)
    (density : DensityLabel) : GrandVariationData where
  density := framework.densityAt density
  external := framework.externalPotentialAt
  referencePotential := (framework.referenceFor temperature density).potential
  chemicalPotential := framework.chemicalPotential temperature
  referenceChemicalPotential := (framework.referenceFor temperature density).chemicalPotential
  internalFreeEnergy := framework.caloricPath.noninteractingFreeEnergy temperature
  internalDerivative := framework.noninteractingDensityDerivative temperature (framework.densityAt density)
  correctionFunctional := framework.caloricPath.exchangeCorrelationFreeEnergy temperature
  correctionPotential := fun position => localChemicalPotential
    (framework.caloricPath.exchangeCorrelationPerParticle temperature) (framework.densityAt density position)
  representable := framework.LocalDensityDomainAt temperature

def variationData (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel)
    (density : DensityLabel) : GrandVariationData :=
  framework.variationDataAtTemperature (framework.temperatureValue temperature) density

def thermalLocalStationaryAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  (framework.variationData temperature density).StationaryAt

def thermalEffectivePotentialAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : OrbitalPhysics.Density :=
  (framework.variationData temperature density).localPotential

def selectedSpectrum (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Spectrum Mode :=
  (framework.referenceFor (framework.temperatureValue temperature) density).shifted
    (framework.chemicalPotential (framework.temperatureValue temperature) -
      (framework.referenceFor (framework.temperatureValue temperature) density).chemicalPotential)

def ReferenceRealizationAtTemperature (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (value : Real) (density : DensityLabel) : Prop :=
  let reference := framework.referenceFor value density
  reference.RealizesDensityAt (framework.densityAt density)
    (framework.kineticDensityFunctional value (framework.densityAt density))
    (framework.entropyDensityFunctional value (framework.densityAt density)) ∧
    reference.boltzmannConstant = framework.boltzmannConstant ∧ reference.temperature = value

def ReferenceRealizationAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  framework.ReferenceRealizationAtTemperature (framework.temperatureValue temperature) density

/-- Analytic inputs below concern functional derivatives and the reference system, not the target equations. -/
def ThermalStationarityCalculation (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  let variation := framework.variationData temperature density
  framework.ReferenceRealizationAt temperature density ∧
    (∫ position, framework.densityAt density position) = framework.particleNumber ∧
    framework.LocalDensityDomainAt (framework.temperatureValue temperature) (framework.densityAt density) ∧
    variation.ComponentVariationsAt ∧ variation.ReferenceEulerAt ∧ variation.VariationIntegrableAt ∧
    variation.UnconstrainedSeparationAt ∧
    LocallyIntegrable (fun position => variation.localPotential position - variation.referencePotential position -
      (variation.chemicalPotential - variation.referenceChemicalPotential)) volume

def ThermalEffectivePotentialEquation (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  (framework.selectedSpectrum temperature density).potential =ᵐ[volume]
    framework.thermalEffectivePotentialAt temperature density

def ThermalOneElectronEquations (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  ∀ index spin, ∀ᵐ position,
    kineticAction ((framework.selectedSpectrum temperature density).wave index) spin position +
      (framework.thermalEffectivePotentialAt temperature density position : Complex) *
        (framework.selectedSpectrum temperature density).wave index spin position =
      ((framework.selectedSpectrum temperature density).energy index : Complex) *
        (framework.selectedSpectrum temperature density).wave index spin position

def ThermalOccupationAndDensityEquations (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  (∀ index, (framework.selectedSpectrum temperature density).occupation index =
    1 / (Real.exp (((framework.selectedSpectrum temperature density).energy index -
      framework.chemicalPotential (framework.temperatureValue temperature)) /
      (framework.boltzmannConstant * framework.temperatureValue temperature)) + 1)) ∧
    (framework.selectedSpectrum temperature density).density = framework.densityAt density

def ThermalMeanNumberCalibration (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  (framework.selectedSpectrum temperature density).meanNumber = framework.particleNumber ∧
    (∫ position, framework.densityAt density position) = framework.particleNumber ∧ 0 < framework.particleNumber

def ThermalSelfConsistentSolution (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) (density : DensityLabel) : Prop :=
  framework.ThermalEffectivePotentialEquation temperature density ∧
    framework.ThermalOneElectronEquations temperature density ∧
    framework.ThermalOccupationAndDensityEquations temperature density ∧
    framework.ThermalMeanNumberCalibration temperature density ∧
    (framework.selectedSpectrum temperature density).ReferenceAt ∧
    (framework.selectedSpectrum temperature density).internalFreeEnergy =
      framework.noninteractingInternalFreeEnergy temperature density

theorem the_thermal_reference_shift_is_fixed_by_actual_grand_potential_variations
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) (density : DensityLabel)
    (stationary : framework.thermalLocalStationaryAt temperature density)
    (calculation : framework.ThermalStationarityCalculation temperature density) :
    framework.ThermalEffectivePotentialEquation temperature density := by
  let variation := framework.variationData temperature density
  have equality := variation.unrestricted_thermal_variations_fix_the_gauge_shift_to_the_chemical_potential_difference
    stationary (variation.the_grand_potential_variation_retains_the_chemical_number_term calculation.2.2.2.1)
    calculation.2.2.2.2.1 calculation.2.2.2.2.2.1 calculation.2.2.2.2.2.2.1 calculation.2.2.2.2.2.2.2
  exact equality.symm

theorem the_selected_thermal_equations_have_actual_complex_orbitals
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) (density : DensityLabel)
    (reference : framework.ReferenceRealizationAt temperature density)
    (potential : framework.ThermalEffectivePotentialEquation temperature density) :
    framework.ThermalOneElectronEquations temperature density := by
  have shifted := (framework.referenceFor (framework.temperatureValue temperature) density).the_actual_schrodinger_equations_survive_a_common_thermal_gauge_shift
      (framework.chemicalPotential (framework.temperatureValue temperature) -
        (framework.referenceFor (framework.temperatureValue temperature) density).chemicalPotential)
      reference.1.1.2.2.2.2.2.2.1
  change (framework.selectedSpectrum temperature density).SchrodingerEquationsAt at shifted
  intro index spin
  filter_upwards [shifted index spin, potential] with position equation agrees
  rw [agrees] at equation
  exact equation

theorem the_selected_density_has_actual_fermi_occupations_and_the_calibrated_mean_number
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) (density : DensityLabel)
    (reference : framework.ReferenceRealizationAt temperature density)
    (calibrated : (∫ position, framework.densityAt density position) = framework.particleNumber) :
    framework.ThermalOccupationAndDensityEquations temperature density ∧
      framework.ThermalMeanNumberCalibration temperature density := by
  let spectrum := framework.referenceFor (framework.temperatureValue temperature) density
  let shift := framework.chemicalPotential (framework.temperatureValue temperature) - spectrum.chemicalPotential
  have preserved := spectrum.the_thermal_potential_gauge_shifts_the_energy_and_chemical_potential_together shift
  have normalized := spectrum.a_thermal_reference_realizes_a_positive_normalized_mean_particle_number reference.1.1
  have densityEquality : (framework.selectedSpectrum temperature density).density = framework.densityAt density :=
    preserved.2.1.trans reference.1.2.1
  have numberEquality : (framework.selectedSpectrum temperature density).meanNumber = framework.particleNumber := by
    change (spectrum.shifted shift).meanNumber = _
    rw [preserved.2.2, ← normalized.2.2.1, reference.1.2.1, calibrated]
  refine ⟨⟨?_, densityEquality⟩, numberEquality, calibrated, ?_⟩
  · intro index
    rw [(framework.selectedSpectrum temperature density).each_spectral_mode_has_the_computed_fermi_dirac_occupation]
    have chemical : (framework.selectedSpectrum temperature density).chemicalPotential =
        framework.chemicalPotential (framework.temperatureValue temperature) := by
      dsimp [selectedSpectrum, Spectrum.shifted]
      ring
    rw [chemical]
    change 1 / (Real.exp (((framework.selectedSpectrum temperature density).energy index -
        framework.chemicalPotential (framework.temperatureValue temperature)) /
        (spectrum.boltzmannConstant * spectrum.temperature)) + 1) = _
    rw [reference.2.1, reference.2.2]
  · have positive : (0 : Real) < framework.particleNumber := by
      rw [← calibrated, ← reference.1.2.1, normalized.2.2.1]
      exact normalized.2.2.2
    exact_mod_cast positive

theorem finite_temperature_variational_route_yields_thermal_equations
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) (density : DensityLabel)
    (stationary : framework.thermalLocalStationaryAt temperature density)
    (calculation : framework.ThermalStationarityCalculation temperature density) :
    framework.ThermalSelfConsistentSolution temperature density := by
  have potential := framework.the_thermal_reference_shift_is_fixed_by_actual_grand_potential_variations
    temperature density stationary calculation
  have densityAndNumber := framework.the_selected_density_has_actual_fermi_occupations_and_the_calibrated_mean_number
    temperature density calculation.1 calculation.2.1
  let spectrum := framework.referenceFor (framework.temperatureValue temperature) density
  let shift := framework.chemicalPotential (framework.temperatureValue temperature) - spectrum.chemicalPotential
  have preserved := spectrum.the_common_thermal_gauge_shift_preserves_kinetic_energy_and_entropy shift
  refine ⟨potential, framework.the_selected_thermal_equations_have_actual_complex_orbitals
    temperature density calculation.1 potential, densityAndNumber.1, densityAndNumber.2,
    spectrum.a_common_thermal_gauge_shift_preserves_the_complete_reference_domain shift calculation.1.1.1, ?_⟩
  change (spectrum.shifted shift).kinetic - (spectrum.shifted shift).temperature * (spectrum.shifted shift).entropy = _
  rw [preserved.1, preserved.2]
  change spectrum.kinetic - spectrum.temperature * spectrum.entropy = _
  rw [calculation.1.1.2.2.1, calculation.1.1.2.2.2, calculation.1.2.2]
  rfl

def lowTemperatureRegime (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel) : Prop :=
  framework.caloricData.RegimeAt (framework.temperatureValue temperature)

def TemperaturePathInputsAt (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real) : Prop :=
  let density := framework.localDensityAtTemperature temperature
  let variation := framework.variationDataAtTemperature temperature density
  framework.ReferenceRealizationAtTemperature temperature density ∧
    framework.LocalDensityDomainAt temperature (framework.densityAt density) ∧
    framework.caloricPath.TemperatureCalculusAt temperature ∧ framework.caloricPath.FixedNumberNearAt temperature ∧
    variation.StationaryAt ∧ variation.ComponentVariationsAt ∧
    variation.AdmissibleDirectionAt (framework.caloricPath.densitySlope temperature)

theorem stationarity_and_admissible_temperature_variations_supply_the_actual_caloric_euler_contraction
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : Real)
    (inputs : framework.TemperaturePathInputsAt temperature) : framework.caloricPath.EulerAlongDensityPathAt temperature := by
  let variation := framework.variationDataAtTemperature temperature (framework.localDensityAtTemperature temperature)
  let direction := framework.caloricPath.densitySlope temperature
  have components : variation.ComponentVariationsAt := inputs.2.2.2.2.2.1
  have admitted : variation.AdmissibleDirectionAt direction := inputs.2.2.2.2.2.2
  have stationary : variation.StationaryAt := inputs.2.2.2.2.1
  have derivative := variation.the_grand_potential_variation_retains_the_chemical_number_term components direction admitted
  have zero := derivative.unique (stationary direction admitted)
  refine ⟨?_, zero⟩
  have integrable := (components.2.2.1 direction admitted).1.add
    (((components.1 direction admitted).1.add (components.2.1 direction admitted).1).add
      (components.2.2.2.1 direction admitted).1)
  convert integrable using 1
  funext position
  dsimp [variation, direction, variationDataAtTemperature, caloricPath, CaloricPath.effectivePotential,
    OrbitalPhysics.effectivePotential, CaloricPath.exchangeCorrelationPotential]
  ring

def LowTemperatureSpecificHeatCalculation (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) : Prop :=
  (∀ᶠ value in 𝓝 (framework.temperatureValue temperature), framework.TemperaturePathInputsAt value) ∧
    HasDerivAt framework.caloricData.noninteractingRemainder
      (deriv framework.caloricData.noninteractingRemainder (framework.temperatureValue temperature))
      (framework.temperatureValue temperature) ∧
    HasDerivAt framework.caloricData.exchangeCorrelationRemainder
      (deriv framework.caloricData.exchangeCorrelationRemainder (framework.temperatureValue temperature))
      (framework.temperatureValue temperature)

theorem the_temperature_path_inputs_supply_the_differentiable_caloric_argument
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel)
    (calculation : framework.LowTemperatureSpecificHeatCalculation temperature) :
    framework.caloricData.CalculationAt (framework.temperatureValue temperature) := by
  refine ⟨?_, calculation.2.1, calculation.2.2⟩
  filter_upwards [calculation.1] with value inputs
  exact ⟨inputs.2.2.1,
    framework.stationarity_and_admissible_temperature_variations_supply_the_actual_caloric_euler_contraction value inputs,
    inputs.2.2.2.1⟩

def LowTemperatureSpecificHeatFormula (framework : ThermalFramework DensityLabel Mode TemperatureLabel)
    (temperature : TemperatureLabel) : Prop :=
  framework.caloricData.ControlledSpecificHeatFormulaAt (framework.temperatureValue temperature) ∧
    framework.ReferenceRealizationAt temperature (framework.thermalDensity temperature) ∧
    OrbitalPhysics.NumberDensityAt (framework.densityAt (framework.thermalDensity temperature)) framework.particleNumber

theorem low_temperature_route_yields_specific_heat_formula
    (framework : ThermalFramework DensityLabel Mode TemperatureLabel) (temperature : TemperatureLabel)
    (lowTemperature : framework.lowTemperatureRegime temperature)
    (calculation : framework.LowTemperatureSpecificHeatCalculation temperature) :
    framework.LowTemperatureSpecificHeatFormula temperature := by
  have inputs := Filter.Eventually.self_of_nhds calculation.1
  have reference := inputs.1
  have normalized := (framework.referenceFor (framework.temperatureValue temperature) (framework.thermalDensity temperature)).a_thermal_reference_realizes_a_positive_normalized_mean_particle_number reference.1.1
  have densityEquality := reference.1.2.1
  change (framework.referenceFor (framework.temperatureValue temperature) (framework.thermalDensity temperature)).density =
    framework.densityAt (framework.thermalDensity temperature) at densityEquality
  have number := Filter.Eventually.self_of_nhds inputs.2.2.2.1
  refine ⟨framework.caloricData.the_low_temperature_caloric_route_produces_an_actual_controlled_heat_formula
    (framework.temperatureValue temperature) lowTemperature
    (framework.the_temperature_path_inputs_supply_the_differentiable_caloric_argument temperature calculation), reference,
    ?_, ?_, number⟩
  · have integrable := normalized.1
    rwa [densityEquality] at integrable
  · exact Filter.Eventually.of_forall (fun position => by
      rw [← densityEquality]
      exact normalized.2.1 position)

end ThermalFramework

/-- Paper-local spin-paramagnetic extension from section IV. -/
structure SpinFramework
    (Density : Type uDensity)
    (Position : Type uPosition)
    (Field : Type uField)
    (Magnetization : Type uMagnetization) where
  densityAt : Density → Position → Real
  fieldAt : Field → Position → Real
  magnetizationAt : Magnetization → Position → Real
  spinKernelActionAt :
    Density → Magnetization → Position → Real
  inverseSpinKernelIntegral : Density → Real
  susceptibility : Density → Real
  localSpinKernelValue : Density → Position → Real
  uniformInteractingSusceptibility : Density → Position → Real
  uniformNoninteractingSusceptibility : Density → Position → Real

  zeroFieldDensity : Density → Prop
  weakMagneticField : Field → Prop
  smallMagnetization : Magnetization → Prop
  paramagneticReferenceState : Density → Prop

namespace SpinFramework

variable
  {Density : Type uDensity}
  {Position : Type uPosition}
  {Field : Type uField}
  {Magnetization : Type uMagnetization}

/-- Equation (4.4), the linearized magnetic Euler equation. -/
def LinearizedSpinResponseEquation
    (framework :
      SpinFramework Density Position Field Magnetization)
    (density : Density) (field : Field)
    (magnetization : Magnetization) : Prop :=
  ∀ position,
    -framework.fieldAt field position +
      framework.spinKernelActionAt
        density magnetization position = 0

/-- Equations (4.5)-(4.6), susceptibility from the inverse response kernel. -/
def SusceptibilityFromInverseKernel
    (framework :
      SpinFramework Density Position Field Magnetization)
    (density : Density) : Prop :=
  framework.susceptibility density =
    framework.inverseSpinKernelIntegral density

/-- Equations (4.8)-(4.9), the local uniform-gas spin-kernel approximation. -/
def LocalSpinKernelApproximation
    (framework :
      SpinFramework Density Position Field Magnetization)
    (density : Density) : Prop :=
  ∀ position,
    framework.localSpinKernelValue density position =
      (framework.uniformInteractingSusceptibility density position)⁻¹ -
        (framework.uniformNoninteractingSusceptibility
          density position)⁻¹

def SpinResponseCalculation
    (framework :
      SpinFramework Density Position Field Magnetization)
    (density : Density) (field : Field)
    (magnetization : Magnetization) : Prop :=
  framework.zeroFieldDensity density →
    framework.paramagneticReferenceState density →
      framework.weakMagneticField field →
        framework.smallMagnetization magnetization →
          framework.LinearizedSpinResponseEquation
              density field magnetization ∧
            framework.SusceptibilityFromInverseKernel density ∧
              framework.LocalSpinKernelApproximation density

theorem weak_field_expansion_yields_spin_response_and_local_kernel
    (framework :
      SpinFramework Density Position Field Magnetization)
    (density : Density) (field : Field)
    (magnetization : Magnetization)
    (zeroField : framework.zeroFieldDensity density)
    (paramagnetic :
      framework.paramagneticReferenceState density)
    (weakField : framework.weakMagneticField field)
    (smallMagnetization :
      framework.smallMagnetization magnetization)
    (calculation :
      framework.SpinResponseCalculation
        density field magnetization) :
    framework.LinearizedSpinResponseEquation
        density field magnetization ∧
      framework.SusceptibilityFromInverseKernel density ∧
        framework.LocalSpinKernelApproximation density :=
  calculation zeroField paramagnetic weakField smallMagnetization

end SpinFramework

/-- Appendix-II correction for short-wavelength density oscillations. -/
structure RapidOscillationFramework
    (Density : Type uDensity)
    (Position : Type uPosition) where
  localExchangeCorrelationEnergy : Density → Real
  correctedExchangeCorrelationEnergy : Density → Real
  kernelCorrectionValue : Density → Real
  densityValueAt : Density → Position → Real
  exchangeCorrelationKernelAt :
    Density → Position → Position → Real
  doubleSpatialIntegral : (Position → Position → Real) → Real
  baseEffectivePotentialAt : Density → Position → Real
  rapidOscillationCorrectionPotentialAt :
    Density → Position → Real
  correctedEffectivePotentialAt : Density → Position → Real
  baseTotalEnergy : Density → Real
  correctedTotalEnergy : Density → Real
  firstOrderEnergyCorrection : Density → Real

  infiniteElectronicSystem : Density → Prop
  rapidQuantumDensityOscillations : Density → Prop
  densityModificationSmall : Density → Prop
  reliableBeyondRPAKernelAvailable : Density → Prop

namespace RapidOscillationFramework

variable
  {Density : Type uDensity}
  {Position : Type uPosition}

/-- The squared two-point density difference displayed in equation (A2.2). -/
def RapidOscillationDensityDifferenceSquaredAt
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) (position otherPosition : Position) : Real :=
  (framework.densityValueAt density position -
    framework.densityValueAt density otherPosition) ^ 2

/--
The equation-(A2.2) kernel term, retaining the factor one-half and the
corrected squared density difference. Kohn and Sham explicitly note that the
corresponding second term in Hohenberg-Kohn equation (83) was in error.
-/
def ExchangeCorrelationKernelCorrectionFormula
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  framework.kernelCorrectionValue density =
    (1 / 2 : Real) *
      framework.doubleSpatialIntegral
        (fun position otherPosition =>
          framework.exchangeCorrelationKernelAt
              density position otherPosition *
            framework.RapidOscillationDensityDifferenceSquaredAt
              density position otherPosition)

/-- Equation (A2.2), the partially summed exchange-correlation correction. -/
def CorrectedExchangeCorrelationEquation
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  framework.ExchangeCorrelationKernelCorrectionFormula density ∧
    framework.correctedExchangeCorrelationEnergy density =
      framework.localExchangeCorrelationEnergy density -
        framework.kernelCorrectionValue density

/-- Equation (A2.2) exposes its corrected squared-difference kernel term. -/
theorem corrected_exchange_correlation_equation_retains_a2_two_kernel_formula
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density)
    (equation : framework.CorrectedExchangeCorrelationEquation density) :
    framework.ExchangeCorrelationKernelCorrectionFormula density :=
  equation.1

/-- Equation (A2.3), the additional nonlocal effective-potential term. -/
def CorrectedPotentialEquation
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  ∀ position,
    framework.correctedEffectivePotentialAt density position =
      framework.baseEffectivePotentialAt density position +
        framework.rapidOscillationCorrectionPotentialAt
          density position

def RapidOscillationCorrectionCalculation
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  framework.infiniteElectronicSystem density →
    framework.rapidQuantumDensityOscillations density →
      framework.CorrectedExchangeCorrelationEquation density ∧
        framework.CorrectedPotentialEquation density

/--
The stationary-property argument after equation (A2.3): when the density
change is small, evaluate the energy correction on the unmodified density.
-/
def FirstOrderEnergyCorrectionEquation
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  framework.correctedTotalEnergy density =
    framework.baseTotalEnergy density +
      framework.firstOrderEnergyCorrection density

def FirstOrderEnergyCorrectionCalculation
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density) : Prop :=
  framework.CorrectedExchangeCorrelationEquation density →
    framework.densityModificationSmall density →
      framework.FirstOrderEnergyCorrectionEquation density

theorem rapid_oscillation_route_yields_formal_correction_with_kernel_caveat
    (framework :
      RapidOscillationFramework Density Position)
    (density : Density)
    (infiniteSystem :
      framework.infiniteElectronicSystem density)
    (rapid :
      framework.rapidQuantumDensityOscillations density)
    (smallModification :
      framework.densityModificationSmall density)
    (kernelUnavailable :
      ¬framework.reliableBeyondRPAKernelAvailable density)
    (correctionCalculation :
      framework.RapidOscillationCorrectionCalculation density)
    (energyCalculation :
      framework.FirstOrderEnergyCorrectionCalculation density) :
    framework.CorrectedExchangeCorrelationEquation density ∧
      framework.CorrectedPotentialEquation density ∧
      framework.FirstOrderEnergyCorrectionEquation density ∧
      ¬framework.reliableBeyondRPAKernelAvailable density := by
  rcases correctionCalculation infiniteSystem rapid with
    ⟨energyCorrection, potentialCorrection⟩
  exact
    ⟨energyCorrection, potentialCorrection,
      energyCalculation energyCorrection smallModification,
      kernelUnavailable⟩

end RapidOscillationFramework

namespace Countermodels

/-!
Finite two-site diagnostics use normalized complex states and actual Hermitian
Hamiltonians. They test orbital admissibility, variational minima, and
self-consistent energy accounting; they are not continuum Coulomb solutions
or claims that the original paper derives a convergent iteration algorithm.
-/

namespace OrbitalDiagnostics

set_option backward.isDefEq.respectTransparency false

open Matrix

abbrev Wave := Fin 2 -> Complex
abbrev Operator := Matrix (Fin 2) (Fin 2) Complex

def density (wave : Wave) : Fin 2 -> Real := fun site => Complex.normSq (wave site)
def mass (wave : Wave) : Real := ∑ site, density wave site
def NormalizedAt (wave : Wave) : Prop := mass wave = 1
def overlap (left right : Wave) : Complex := ∑ site, star (left site) * right site
def energy (hamiltonian : Operator) (wave : Wave) : Real :=
  (∑ site, star (wave site) * hamiltonian.mulVec wave site).re

def EigenvectorAt (hamiltonian : Operator) (wave : Wave) (eigenvalue : Real) : Prop :=
  ∀ site, hamiltonian.mulVec wave site = (eigenvalue : Complex) * wave site

def MinimizesAt (hamiltonian : Operator) (wave : Wave) : Prop :=
  NormalizedAt wave ∧ ∀ candidate, NormalizedAt candidate -> energy hamiltonian wave ≤ energy hamiltonian candidate

def realWave (first second : Real) : Wave := ![(first : Complex), (second : Complex)]
def siteZero : Wave := realWave 1 0
def siteOne : Wave := realWave 0 1
def phaseSiteZero : Wave := ![Complex.I, 0]
def equalPhase : Wave := realWave (1 / Real.sqrt 2) (1 / Real.sqrt 2)
def oppositePhase : Wave := realWave (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))

def exactHamiltonian : Operator := !![0, 0; 0, 1]
def approximateHamiltonian : Operator := !![1, 0; 0, 0]
def graphKinetic : Operator := !![1, -1; -1, 1]

theorem the_real_wave_has_its_actual_density (first second : Real) :
    density (realWave first second) = ![first ^ 2, second ^ 2] := by
  funext site
  fin_cases site <;> simp [density, realWave, Complex.normSq_apply, pow_two]

theorem the_real_wave_has_its_actual_norm (first second : Real) :
    mass (realWave first second) = first ^ 2 + second ^ 2 := by
  simp [mass, the_real_wave_has_its_actual_density, Fin.sum_univ_two]

theorem both_site_states_are_normalized : NormalizedAt siteZero ∧ NormalizedAt siteOne := by
  norm_num [NormalizedAt, siteZero, siteOne, the_real_wave_has_its_actual_norm]

theorem the_two_test_hamiltonians_are_hermitian :
    exactHamiltonian.IsHermitian ∧ approximateHamiltonian.IsHermitian ∧ graphKinetic.IsHermitian := by
  constructor
  · ext first second
    fin_cases first <;> fin_cases second <;> norm_num [exactHamiltonian, conjTranspose]
  constructor
  · ext first second
    fin_cases first <;> fin_cases second <;> norm_num [approximateHamiltonian, conjTranspose]
  · ext first second
    fin_cases first <;> fin_cases second <;> norm_num [graphKinetic, conjTranspose]

theorem diagonal_energies_are_computed_from_the_wave (wave : Wave) :
    energy exactHamiltonian wave = density wave 1 ∧ energy approximateHamiltonian wave = density wave 0 := by
  constructor <;>
    simp [energy, exactHamiltonian, approximateHamiltonian, mulVec, dotProduct, Fin.sum_univ_two,
      density, Complex.mul_re, Complex.normSq_apply]

theorem an_approximate_ground_state_need_not_be_an_exact_ground_state :
    approximateHamiltonian.IsHermitian ∧ exactHamiltonian.IsHermitian ∧
      MinimizesAt approximateHamiltonian siteOne ∧ ¬MinimizesAt exactHamiltonian siteOne := by
  refine ⟨the_two_test_hamiltonians_are_hermitian.2.1, the_two_test_hamiltonians_are_hermitian.1,
    ⟨both_site_states_are_normalized.2, ?_⟩, ?_⟩
  · intro candidate _normalized
    rw [(diagonal_energies_are_computed_from_the_wave _).2, (diagonal_energies_are_computed_from_the_wave _).2]
    norm_num [siteOne, the_real_wave_has_its_actual_density]
    exact Complex.normSq_nonneg _
  · intro minimum
    have comparison := minimum.2 siteZero both_site_states_are_normalized.1
    rw [(diagonal_energies_are_computed_from_the_wave _).1, (diagonal_energies_are_computed_from_the_wave _).1] at comparison
    norm_num [siteZero, siteOne, the_real_wave_has_its_actual_density] at comparison

theorem a_global_complex_phase_preserves_density_but_not_the_literal_square :
    NormalizedAt siteZero ∧ NormalizedAt phaseSiteZero ∧ density phaseSiteZero = density siteZero ∧
      (phaseSiteZero 0) ^ 2 ≠ (siteZero 0) ^ 2 := by
  refine ⟨both_site_states_are_normalized.1, ?_, ?_, ?_⟩
  · norm_num [NormalizedAt, mass, density, phaseSiteZero, Fin.sum_univ_two, Complex.normSq_apply]
  · funext site
    fin_cases site <;> norm_num [density, phaseSiteZero, siteZero, realWave, Complex.normSq_apply]
  · norm_num [phaseSiteZero, siteZero, realWave]

def repeatedOrbitals : Fin 2 -> Wave := fun _ => siteZero

def OrthonormalPairAt (family : Fin 2 -> Wave) : Prop :=
  ∀ first second, overlap (family first) (family second) = if first = second then 1 else 0

theorem two_normalized_occupied_slots_do_not_supply_orthogonality :
    (∀ orbital, NormalizedAt (repeatedOrbitals orbital)) ∧
      (∑ site, ∑ orbital, density (repeatedOrbitals orbital) site) = 2 ∧
      ¬OrthonormalPairAt repeatedOrbitals := by
  refine ⟨fun _ => both_site_states_are_normalized.1, ?_, ?_⟩
  · norm_num [repeatedOrbitals, siteZero, the_real_wave_has_its_actual_density, Fin.sum_univ_two]
  · intro orthogonal
    have offDiagonal := orthogonal 0 1
    norm_num [repeatedOrbitals, overlap, siteZero, realWave, Fin.sum_univ_two] at offDiagonal

theorem a_normalized_reconstructed_density_does_not_supply_an_eigenvector :
    NormalizedAt siteZero ∧ density siteZero = ![1, 0] ∧ ¬EigenvectorAt graphKinetic siteZero 0 := by
  refine ⟨both_site_states_are_normalized.1, ?_, ?_⟩
  · norm_num [siteZero, the_real_wave_has_its_actual_density]
  · intro equation
    have first := equation 0
    norm_num [graphKinetic, siteZero, realWave, mulVec, dotProduct, Fin.sum_univ_two] at first

theorem the_graph_kinetic_energy_is_a_positive_square (wave : Wave) :
    energy graphKinetic wave = Complex.normSq (wave 0 - wave 1) := by
  simp [energy, graphKinetic, mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.normSq_apply]
  ring

theorem both_phases_have_the_same_normalized_density :
    NormalizedAt equalPhase ∧ NormalizedAt oppositePhase ∧
      density equalPhase = ![1 / 2, 1 / 2] ∧ density oppositePhase = density equalPhase := by
  have square : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have plus : density equalPhase = ![1 / 2, 1 / 2] := by
    rw [equalPhase, the_real_wave_has_its_actual_density]
    norm_num [div_pow, square]
  have same : density oppositePhase = density equalPhase := by
    rw [oppositePhase, equalPhase, the_real_wave_has_its_actual_density, the_real_wave_has_its_actual_density]
    simp
  refine ⟨?_, ?_, plus, same⟩
  · norm_num [NormalizedAt, mass, plus, Fin.sum_univ_two]
  · norm_num [NormalizedAt, mass, same, plus, Fin.sum_univ_two]

theorem the_same_density_does_not_fix_the_kinetic_energy_of_arbitrary_states :
    NormalizedAt equalPhase ∧ NormalizedAt oppositePhase ∧ density oppositePhase = density equalPhase ∧
      energy graphKinetic equalPhase = 0 ∧ energy graphKinetic oppositePhase = 2 := by
  refine ⟨both_phases_have_the_same_normalized_density.1,
    both_phases_have_the_same_normalized_density.2.1,
    both_phases_have_the_same_normalized_density.2.2.2, ?_, ?_⟩
  · rw [the_graph_kinetic_energy_is_a_positive_square]
    simp [equalPhase, realWave]
  · rw [the_graph_kinetic_energy_is_a_positive_square]
    norm_num [oppositePhase, realWave, Complex.normSq_apply]

def waveVariation (wave direction : Wave) (parameter : Real) : Wave :=
  fun site => wave site + (parameter : Complex) * direction site

def rayleighEnergy (hamiltonian : Operator) (wave : Wave) : Real := energy hamiltonian wave / mass wave

def RayleighStationaryAt (hamiltonian : Operator) (wave : Wave) : Prop :=
  ∀ direction, HasDerivAt (fun parameter => rayleighEnergy hamiltonian (waveVariation wave direction parameter)) 0 0

theorem a_stationary_normalized_state_need_not_minimize_the_energy :
    NormalizedAt siteOne ∧ RayleighStationaryAt exactHamiltonian siteOne ∧
      ¬MinimizesAt exactHamiltonian siteOne := by
  refine ⟨both_site_states_are_normalized.2, ?_,
    an_approximate_ground_state_need_not_be_an_exact_ground_state.2.2.2⟩
  intro direction
  have numerator (parameter : Real) :
      energy exactHamiltonian (waveVariation siteOne direction parameter) =
        (1 + parameter * (direction 1).re) ^ 2 + (parameter * (direction 1).im) ^ 2 := by
    rw [(diagonal_energies_are_computed_from_the_wave _).1]
    simp [density, waveVariation, siteOne, realWave, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have denominator (parameter : Real) : mass (waveVariation siteOne direction parameter) =
      (parameter * (direction 0).re) ^ 2 + (parameter * (direction 0).im) ^ 2 +
        ((1 + parameter * (direction 1).re) ^ 2 + (parameter * (direction 1).im) ^ 2) := by
    simp [mass, density, waveVariation, siteOne, realWave, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have firstReal := (hasDerivAt_id (0 : Real)).mul_const (direction 0).re
  have firstImag := (hasDerivAt_id (0 : Real)).mul_const (direction 0).im
  have secondReal := ((hasDerivAt_id (0 : Real)).mul_const (direction 1).re).const_add 1
  have secondImag := (hasDerivAt_id (0 : Real)).mul_const (direction 1).im
  have numeratorDerivative := (secondReal.pow 2).add (secondImag.pow 2)
  have denominatorDerivative := ((firstReal.pow 2).add (firstImag.pow 2)).add numeratorDerivative
  unfold rayleighEnergy
  simp_rw [numerator, denominator]
  simpa using numeratorDerivative.div denominatorDerivative (by norm_num)

/-! A finite repulsive Hartree model tests self-consistency, not the continuum
Coulomb equation or the accuracy of an exchange-correlation approximation. -/

def interaction : Matrix (Fin 2) (Fin 2) Real := !![6, 1; 1, 6]
def hartreePotential (charge : Fin 2 -> Real) : Fin 2 -> Real := interaction.mulVec charge
def hartreeEnergy (charge : Fin 2 -> Real) : Real :=
  (1 / 2) * ∑ site, charge site * hartreePotential charge site
def hartreeKinetic : Operator := !![3 / 2, -(3 / 2); -(3 / 2), 3 / 2]
def hartreeHamiltonian (charge : Fin 2 -> Real) : Operator :=
  hartreeKinetic + diagonal (fun site => (hartreePotential charge site : Complex))
def totalEnergy (wave : Wave) : Real := energy hartreeKinetic wave + hartreeEnergy (density wave)

def leftHeavy : Wave := realWave (3 / Real.sqrt 10) (1 / Real.sqrt 10)
def rightHeavy : Wave := realWave (1 / Real.sqrt 10) (3 / Real.sqrt 10)

theorem the_finite_hartree_potential_is_the_actual_energy_derivative
    (charge direction : Fin 2 -> Real) :
    HasDerivAt (fun parameter => hartreeEnergy (fun site => charge site + parameter * direction site))
      (∑ site, direction site * hartreePotential charge site) 0 := by
  have quadratic (parameter : Real) :
      hartreeEnergy (fun site => charge site + parameter * direction site) =
        3 * (charge 0 + parameter * direction 0) ^ 2 +
          (charge 0 + parameter * direction 0) * (charge 1 + parameter * direction 1) +
          3 * (charge 1 + parameter * direction 1) ^ 2 := by
    simp [hartreeEnergy, hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [quadratic]
  have first := ((hasDerivAt_id (0 : Real)).mul_const (direction 0)).const_add (charge 0)
  have second := ((hasDerivAt_id (0 : Real)).mul_const (direction 1)).const_add (charge 1)
  convert ((first.pow 2).const_mul 3 |>.add (first.mul second)).add ((second.pow 2).const_mul 3) using 1
  simp [hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem the_repulsive_hartree_kinetic_energy_is_nonnegative (wave : Wave) :
    energy hartreeKinetic wave = (3 / 2) * Complex.normSq (wave 0 - wave 1) := by
  simp [energy, hartreeKinetic, mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.normSq_apply]
  ring

theorem the_hartree_hamiltonian_is_hermitian (charge : Fin 2 -> Real) :
    (hartreeHamiltonian charge).IsHermitian := by
  ext first second
  fin_cases first <;> fin_cases second <;>
    norm_num [hartreeHamiltonian, hartreeKinetic, hartreePotential, interaction,
      mulVec, dotProduct, Fin.sum_univ_two, conjTranspose, Complex.ext_iff,
      map_ofNat, Complex.div_re, Complex.div_im]

theorem the_trial_charge_profiles_are_computed :
    density leftHeavy = ![9 / 10, 1 / 10] ∧ density rightHeavy = ![1 / 10, 9 / 10] := by
  have square : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [leftHeavy, the_real_wave_has_its_actual_density]
    norm_num [div_pow, square]
  · rw [rightHeavy, the_real_wave_has_its_actual_density]
    norm_num [div_pow, square]

theorem both_trial_waves_are_normalized : NormalizedAt leftHeavy ∧ NormalizedAt rightHeavy := by
  constructor <;> norm_num [NormalizedAt, mass, the_trial_charge_profiles_are_computed.1,
    the_trial_charge_profiles_are_computed.2, Fin.sum_univ_two]

theorem the_selected_hartree_hamiltonians_are_computed :
    hartreeHamiltonian (density leftHeavy) = !![7, -(3 / 2); -(3 / 2), 3] ∧
      hartreeHamiltonian (density rightHeavy) = !![3, -(3 / 2); -(3 / 2), 7] ∧
      hartreeHamiltonian (density equalPhase) = !![5, -(3 / 2); -(3 / 2), 5] := by
  rw [the_trial_charge_profiles_are_computed.1, the_trial_charge_profiles_are_computed.2,
    both_phases_have_the_same_normalized_density.2.2.1]
  constructor
  · ext first second
    fin_cases first <;> fin_cases second <;>
      norm_num [hartreeHamiltonian, hartreeKinetic, hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> ext first second <;> fin_cases first <;> fin_cases second <;>
    norm_num [hartreeHamiltonian, hartreeKinetic, hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]

theorem the_two_updates_and_the_fixed_point_solve_the_actual_eigenproblems :
    EigenvectorAt (hartreeHamiltonian (density leftHeavy)) rightHeavy (5 / 2) ∧
      EigenvectorAt (hartreeHamiltonian (density rightHeavy)) leftHeavy (5 / 2) ∧
      EigenvectorAt (hartreeHamiltonian (density equalPhase)) equalPhase (7 / 2) := by
  rw [the_selected_hartree_hamiltonians_are_computed.1,
    the_selected_hartree_hamiltonians_are_computed.2.1,
    the_selected_hartree_hamiltonians_are_computed.2.2]
  constructor
  · intro site
    fin_cases site <;> simp [rightHeavy, realWave, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  constructor <;> intro site <;> fin_cases site <;>
    simp [leftHeavy, equalPhase, realWave, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem the_three_hamiltonian_lower_bounds_are_actual_squares (wave : Wave) :
    energy (hartreeHamiltonian (density leftHeavy)) wave - (5 / 2) * mass wave =
        (1 / 2) * Complex.normSq (3 * wave 0 - wave 1) ∧
      energy (hartreeHamiltonian (density rightHeavy)) wave - (5 / 2) * mass wave =
        (1 / 2) * Complex.normSq (wave 0 - 3 * wave 1) ∧
      energy (hartreeHamiltonian (density equalPhase)) wave - (7 / 2) * mass wave =
        (3 / 2) * Complex.normSq (wave 0 - wave 1) := by
  rw [the_selected_hartree_hamiltonians_are_computed.1,
    the_selected_hartree_hamiltonians_are_computed.2.1,
    the_selected_hartree_hamiltonians_are_computed.2.2]
  constructor
  · simp [energy, mass, density, mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply]
    ring
  constructor <;>
    simp [energy, mass, density, mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply] <;> ring

theorem a_normalized_eigenvector_has_its_actual_eigenvalue_energy
    (hamiltonian : Operator) (wave : Wave) (eigenvalue : Real)
    (normalized : NormalizedAt wave) (eigen : EigenvectorAt hamiltonian wave eigenvalue) :
    energy hamiltonian wave = eigenvalue := by
  have identity : energy hamiltonian wave = eigenvalue * mass wave := by
    unfold energy
    rw [Fin.sum_univ_two, eigen 0, eigen 1]
    simp [mass, density, Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply]
    ring
  rw [identity, normalized, mul_one]

theorem each_update_really_selects_a_ground_state :
    MinimizesAt (hartreeHamiltonian (density leftHeavy)) rightHeavy ∧
      MinimizesAt (hartreeHamiltonian (density rightHeavy)) leftHeavy ∧
      MinimizesAt (hartreeHamiltonian (density equalPhase)) equalPhase := by
  have equations := the_two_updates_and_the_fixed_point_solve_the_actual_eigenproblems
  constructor
  · refine ⟨both_trial_waves_are_normalized.2, ?_⟩
    intro candidate normalized
    rw [a_normalized_eigenvector_has_its_actual_eigenvalue_energy _ _ _ both_trial_waves_are_normalized.2 equations.1]
    have lower := (the_three_hamiltonian_lower_bounds_are_actual_squares candidate).1
    rw [normalized] at lower
    nlinarith [Complex.normSq_nonneg (3 * candidate 0 - candidate 1)]
  constructor
  · refine ⟨both_trial_waves_are_normalized.1, ?_⟩
    intro candidate normalized
    rw [a_normalized_eigenvector_has_its_actual_eigenvalue_energy _ _ _ both_trial_waves_are_normalized.1 equations.2.1]
    have lower := (the_three_hamiltonian_lower_bounds_are_actual_squares candidate).2.1
    rw [normalized] at lower
    nlinarith [Complex.normSq_nonneg (candidate 0 - 3 * candidate 1)]
  · refine ⟨both_phases_have_the_same_normalized_density.1, ?_⟩
    intro candidate normalized
    rw [a_normalized_eigenvector_has_its_actual_eigenvalue_energy _ _ _ both_phases_have_the_same_normalized_density.1 equations.2.2]
    have lower := (the_three_hamiltonian_lower_bounds_are_actual_squares candidate).2.2
    rw [normalized] at lower
    nlinarith [Complex.normSq_nonneg (candidate 0 - candidate 1)]

def SelfConsistentAt (wave : Wave) : Prop :=
  MinimizesAt (hartreeHamiltonian (density wave)) wave

theorem a_ground_eigenproblem_update_need_not_be_self_consistent :
    MinimizesAt (hartreeHamiltonian (density leftHeavy)) rightHeavy ∧
      density rightHeavy ≠ density leftHeavy ∧ ¬SelfConsistentAt rightHeavy := by
  refine ⟨each_update_really_selects_a_ground_state.1, ?_, ?_⟩
  · intro same
    have first := congrFun same 0
    rw [the_trial_charge_profiles_are_computed.1, the_trial_charge_profiles_are_computed.2] at first
    norm_num at first
  · intro selfConsistent
    have comparison := selfConsistent.2 leftHeavy both_trial_waves_are_normalized.1
    have minimum := a_normalized_eigenvector_has_its_actual_eigenvalue_energy _ _ _
      both_trial_waves_are_normalized.1 the_two_updates_and_the_fixed_point_solve_the_actual_eigenproblems.2.1
    rw [minimum] at comparison
    have excess := (the_three_hamiltonian_lower_bounds_are_actual_squares rightHeavy).2.1
    rw [both_trial_waves_are_normalized.2] at excess
    have square : Complex.normSq (rightHeavy 0 - 3 * rightHeavy 1) = 32 / 5 := by
      norm_num [rightHeavy, realWave, Complex.normSq_apply]
      have nonzero : Real.sqrt 10 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      have root : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    rw [square] at excess
    linarith

theorem the_total_hartree_energy_has_its_actual_minimum_identity
    (wave : Wave) (normalized : NormalizedAt wave) :
    totalEnergy wave - 7 / 4 = (3 / 2) * Complex.normSq (wave 0 - wave 1) +
      (5 / 4) * (density wave 0 - density wave 1) ^ 2 := by
  have chargeSum : density wave 0 + density wave 1 = 1 := by
    simpa only [NormalizedAt, mass, Fin.sum_univ_two] using normalized
  have chargeSquare := congrArg (fun value : Real => value ^ 2) chargeSum
  have coulomb : hartreeEnergy (density wave) =
      3 * density wave 0 ^ 2 + density wave 0 * density wave 1 + 3 * density wave 1 ^ 2 := by
    simp [hartreeEnergy, hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  unfold totalEnergy
  rw [the_repulsive_hartree_kinetic_energy_is_nonnegative, coulomb]
  nlinarith

theorem the_trial_total_energies_and_hartree_means_are_computed :
    totalEnergy leftHeavy = 63 / 20 ∧ totalEnergy rightHeavy = 63 / 20 ∧
      totalEnergy equalPhase = 7 / 4 ∧ hartreeEnergy (density leftHeavy) = 51 / 20 ∧
        hartreeEnergy (density equalPhase) = 7 / 4 := by
  have kineticLeft : energy hartreeKinetic leftHeavy = 3 / 5 := by
    rw [the_repulsive_hartree_kinetic_energy_is_nonnegative]
    norm_num [leftHeavy, realWave, Complex.normSq_apply]
    have nonzero : Real.sqrt 10 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have root : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have kineticRight : energy hartreeKinetic rightHeavy = 3 / 5 := by
    rw [the_repulsive_hartree_kinetic_energy_is_nonnegative]
    norm_num [rightHeavy, realWave, Complex.normSq_apply]
    have nonzero : Real.sqrt 10 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have root : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have kineticEqual : energy hartreeKinetic equalPhase = 0 := by
    rw [the_repulsive_hartree_kinetic_energy_is_nonnegative]
    simp [equalPhase, realWave]
  norm_num [totalEnergy, kineticLeft, kineticRight, kineticEqual,
    the_trial_charge_profiles_are_computed.1, the_trial_charge_profiles_are_computed.2,
    both_phases_have_the_same_normalized_density.2.2.1, hartreeEnergy, hartreePotential,
    interaction, mulVec, dotProduct, Fin.sum_univ_two]

theorem the_balanced_fixed_point_minimizes_the_actual_total_energy :
    SelfConsistentAt equalPhase ∧ NormalizedAt equalPhase ∧
      ∀ candidate, NormalizedAt candidate -> totalEnergy equalPhase ≤ totalEnergy candidate := by
  refine ⟨each_update_really_selects_a_ground_state.2.2,
    both_phases_have_the_same_normalized_density.1, ?_⟩
  intro candidate normalized
  rw [the_trial_total_energies_and_hartree_means_are_computed.2.2.1]
  have identity := the_total_hartree_energy_has_its_actual_minimum_identity candidate normalized
  nlinarith [Complex.normSq_nonneg (candidate 0 - candidate 1),
    sq_nonneg (density candidate 0 - density candidate 1)]

def iteration (step : Nat) : Wave := if step % 2 = 0 then leftHeavy else rightHeavy

theorem every_step_of_the_cycle_solves_the_actual_ground_eigenproblem (step : Nat) :
    MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1)) := by
  have parity := Nat.mod_lt step (by norm_num : 0 < 2)
  by_cases even : step % 2 = 0
  · have next : (step + 1) % 2 ≠ 0 := by omega
    simpa [iteration, even, next] using each_update_really_selects_a_ground_state.1
  · have next : (step + 1) % 2 = 0 := by omega
    simpa [iteration, even, next] using each_update_really_selects_a_ground_state.2.1

theorem the_iterated_density_stays_a_fixed_distance_from_the_fixed_point (step : Nat) :
    |density (iteration step) 0 - density equalPhase 0| = 2 / 5 := by
  by_cases even : step % 2 = 0 <;>
    norm_num [iteration, even, the_trial_charge_profiles_are_computed.1,
      the_trial_charge_profiles_are_computed.2, both_phases_have_the_same_normalized_density.2.2.1]

theorem correct_ground_state_updates_do_not_establish_self_consistent_convergence :
    SelfConsistentAt equalPhase ∧
      (∀ step, MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1))) ∧
      ¬Filter.Tendsto (fun step => density (iteration step) 0) Filter.atTop (nhds (density equalPhase 0)) := by
  refine ⟨the_balanced_fixed_point_minimizes_the_actual_total_energy.1,
    every_step_of_the_cycle_solves_the_actual_ground_eigenproblem, ?_⟩
  intro converges
  have distance : Filter.Tendsto (fun step => |density (iteration step) 0 - density equalPhase 0|)
      Filter.atTop (nhds 0) := by
    simpa using (converges.sub_const (density equalPhase 0)).abs
  simp_rw [the_iterated_density_stays_a_fixed_distance_from_the_fixed_point] at distance
  have impossible := tendsto_nhds_unique distance tendsto_const_nhds
  norm_num at impossible

theorem the_exact_ground_update_cycle_has_no_density_limit :
    (∀ step, MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1))) ∧
      ∀ limit : Real, ¬Filter.Tendsto (fun step => density (iteration step) 0) Filter.atTop (nhds limit) := by
  refine ⟨every_step_of_the_cycle_solves_the_actual_ground_eigenproblem, ?_⟩
  intro limit converges
  have jump (step : Nat) : |density (iteration (step + 1)) 0 - density (iteration step) 0| = 4 / 5 := by
    have parity := Nat.mod_lt step (by norm_num : 0 < 2)
    by_cases even : step % 2 = 0
    · have next : (step + 1) % 2 ≠ 0 := by omega
      norm_num [iteration, even, next, the_trial_charge_profiles_are_computed.1,
        the_trial_charge_profiles_are_computed.2]
    · have next : (step + 1) % 2 = 0 := by omega
      norm_num [iteration, even, next, the_trial_charge_profiles_are_computed.1,
        the_trial_charge_profiles_are_computed.2]
  have difference : Filter.Tendsto
      (fun step => |density (iteration (step + 1)) 0 - density (iteration step) 0|) Filter.atTop (nhds 0) := by
    simpa using ((converges.comp (Filter.tendsto_add_atTop_nat 1)).sub converges).abs
  simp_rw [jump] at difference
  have impossible := tendsto_nhds_unique difference tendsto_const_nhds
  norm_num at impossible

theorem the_nonselfconsistent_eigenvalue_cannot_be_used_in_the_total_energy_formula :
    EigenvectorAt (hartreeHamiltonian (density leftHeavy)) rightHeavy (5 / 2) ∧
      (5 / 2 : Real) - hartreeEnergy (density leftHeavy) = -(1 / 20) ∧
      totalEnergy rightHeavy = 63 / 20 ∧
      (5 / 2 : Real) - hartreeEnergy (density leftHeavy) ≠ totalEnergy rightHeavy := by
  refine ⟨the_two_updates_and_the_fixed_point_solve_the_actual_eigenproblems.1, ?_,
    the_trial_total_energies_and_hartree_means_are_computed.2.1, ?_⟩
  all_goals rw [the_trial_total_energies_and_hartree_means_are_computed.2.2.2.1]
  · norm_num
  · rw [the_trial_total_energies_and_hartree_means_are_computed.2.1]
    norm_num

theorem the_selfconsistent_total_energy_removes_the_actual_hartree_double_count :
    SelfConsistentAt equalPhase ∧ totalEnergy equalPhase =
      (7 / 2 : Real) - hartreeEnergy (density equalPhase) ∧ totalEnergy equalPhase ≠ (7 / 2 : Real) := by
  refine ⟨the_balanced_fixed_point_minimizes_the_actual_total_energy.1, ?_, ?_⟩
  all_goals rw [the_trial_total_energies_and_hartree_means_are_computed.2.2.1]
  · rw [the_trial_total_energies_and_hartree_means_are_computed.2.2.2.2]
    norm_num
  · norm_num

/-- The selected interaction is positive definite on every real charge
variation. This finite identity is not a claim about arbitrary XC functionals. -/
theorem the_hartree_quadratic_form_separates_number_and_imbalance
    (charge : Fin 2 -> Real) :
    hartreeEnergy charge = (7 / 4) * (charge 0 + charge 1) ^ 2 +
      (5 / 4) * (charge 0 - charge 1) ^ 2 := by
  simp [hartreeEnergy, hartreePotential, interaction, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Equation (2.10)'s Hartree double-counting subtraction uses one density.
For a frozen input and a different output the missing term is explicit here. -/
theorem a_frozen_density_eigenpair_has_an_exact_total_energy_defect
    (charge : Fin 2 -> Real) (wave : Wave) (eigenvalue : Real)
    (normalized : NormalizedAt wave)
    (eigen : EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue) :
    totalEnergy wave - (eigenvalue - hartreeEnergy charge) =
      hartreeEnergy (fun site => density wave site - charge site) := by
  rw [← a_normalized_eigenvector_has_its_actual_eigenvalue_energy
    (hartreeHamiltonian charge) wave eigenvalue normalized eigen]
  simp [totalEnergy, energy, hartreeHamiltonian, hartreeKinetic, hartreeEnergy,
    hartreePotential, interaction, density, mulVec, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.normSq_apply]
  ring

theorem the_hartree_energy_correction_is_exact_iff_the_input_density_is_reproduced
    (charge : Fin 2 -> Real) (wave : Wave) (eigenvalue : Real)
    (normalized : NormalizedAt wave)
    (eigen : EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue) :
    totalEnergy wave = eigenvalue - hartreeEnergy charge ↔ density wave = charge := by
  have defect := a_frozen_density_eigenpair_has_an_exact_total_energy_defect
    charge wave eigenvalue normalized eigen
  rw [the_hartree_quadratic_form_separates_number_and_imbalance
    (fun site => density wave site - charge site)] at defect
  constructor
  · intro exactEnergy
    have sumZero : density wave 0 - charge 0 + (density wave 1 - charge 1) = 0 := by
      nlinarith [sq_nonneg (density wave 0 - charge 0 + (density wave 1 - charge 1)),
        sq_nonneg (density wave 0 - charge 0 - (density wave 1 - charge 1))]
    have differenceZero : density wave 0 - charge 0 - (density wave 1 - charge 1) = 0 := by
      nlinarith [sq_nonneg (density wave 0 - charge 0 - (density wave 1 - charge 1))]
    funext site
    fin_cases site <;> dsimp <;> linarith
  · intro reproduced
    rw [reproduced] at defect
    norm_num at defect
    linarith

theorem fixed_number_energy_defect_is_five_times_the_site_density_residual_squared
    (charge : Fin 2 -> Real) (wave : Wave) (eigenvalue : Real)
    (inputNumber : charge 0 + charge 1 = 1)
    (normalized : NormalizedAt wave)
    (eigen : EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue) :
    totalEnergy wave - (eigenvalue - hartreeEnergy charge) =
      5 * (density wave 0 - charge 0) ^ 2 := by
  have outputNumber : density wave 0 + density wave 1 = 1 := by
    simpa only [NormalizedAt, mass, Fin.sum_univ_two] using normalized
  rw [a_frozen_density_eigenpair_has_an_exact_total_energy_defect charge wave eigenvalue normalized eigen,
    the_hartree_quadratic_form_separates_number_and_imbalance]
  have residual : density wave 1 - charge 1 = -(density wave 0 - charge 0) := by linarith
  rw [residual]
  ring

theorem a_density_residual_bound_controls_the_total_energy_defect
    (charge : Fin 2 -> Real) (wave : Wave) (eigenvalue tolerance : Real)
    (inputNumber : charge 0 + charge 1 = 1)
    (normalized : NormalizedAt wave)
    (eigen : EigenvectorAt (hartreeHamiltonian charge) wave eigenvalue)
    (residual : |density wave 0 - charge 0| ≤ tolerance) :
    0 ≤ totalEnergy wave - (eigenvalue - hartreeEnergy charge) ∧
      totalEnergy wave - (eigenvalue - hartreeEnergy charge) ≤ 5 * tolerance ^ 2 := by
  rw [fixed_number_energy_defect_is_five_times_the_site_density_residual_squared
    charge wave eigenvalue inputNumber normalized eigen]
  constructor
  · positivity
  · have nonnegative : 0 ≤ tolerance := (abs_nonneg _).trans residual
    have squared := (sq_le_sq₀ (abs_nonneg (density wave 0 - charge 0)) nonnegative).2 residual
    rw [sq_abs] at squared
    linarith

/-- Equal successive energy values are not a convergence certificate. All
updates below are genuine normalized ground states of their frozen operator. -/
theorem zero_energy_changes_do_not_certify_self_consistency :
    (∀ step, NormalizedAt (iteration step)) ∧
      (∀ step, MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1))) ∧
      (∀ step, totalEnergy (iteration (step + 1)) = totalEnergy (iteration step)) ∧
      (∀ step, |density (iteration (step + 1)) 0 - density (iteration step) 0| = 4 / 5) ∧
      (∀ step, totalEnergy (iteration step) - totalEnergy equalPhase = 7 / 5) ∧
      ∀ limit : Real, ¬Filter.Tendsto (fun step => density (iteration step) 0) Filter.atTop (nhds limit) := by
  refine ⟨?_, every_step_of_the_cycle_solves_the_actual_ground_eigenproblem, ?_, ?_, ?_,
    the_exact_ground_update_cycle_has_no_density_limit.2⟩
  · intro step
    by_cases even : step % 2 = 0 <;> simp [iteration, even, both_trial_waves_are_normalized]
  · intro step
    by_cases even : step % 2 = 0 <;> by_cases next : (step + 1) % 2 = 0 <;>
      simp [iteration, even, next, the_trial_total_energies_and_hartree_means_are_computed.1,
        the_trial_total_energies_and_hartree_means_are_computed.2.1]
  · intro step
    have parity := Nat.mod_lt step (by norm_num : 0 < 2)
    by_cases even : step % 2 = 0
    · have next : (step + 1) % 2 ≠ 0 := by omega
      norm_num [iteration, even, next, the_trial_charge_profiles_are_computed.1,
        the_trial_charge_profiles_are_computed.2]
    · have next : (step + 1) % 2 = 0 := by omega
      norm_num [iteration, even, next, the_trial_charge_profiles_are_computed.1,
        the_trial_charge_profiles_are_computed.2]
  · intro step
    by_cases even : step % 2 = 0 <;>
      norm_num [iteration, even, the_trial_total_energies_and_hartree_means_are_computed.1,
        the_trial_total_energies_and_hartree_means_are_computed.2.1,
        the_trial_total_energies_and_hartree_means_are_computed.2.2.1]

theorem the_local_energy_per_particle_does_not_equal_its_potential :
    (fun number : Real => number ^ 2) 2 = 4 ∧
      OrbitalPhysics.localChemicalPotential (fun number => number ^ 2) 2 = 12 := by
  have derivative : HasDerivAt (fun number : Real => number * number ^ 2) 12 2 := by
    convert (hasDerivAt_id (2 : Real)).mul ((hasDerivAt_id (2 : Real)).pow 2) using 1
    norm_num
  exact ⟨by norm_num, derivative.deriv⟩

def diagonalDensityEnergy (hamiltonian : Operator) (charge : Fin 2 -> Real) : Real :=
  ∑ site, (hamiltonian site site).re * charge site

def populationDensity (population : Real) : Fin 2 -> Real := ![population, 1 - population]

def relativePotential (hamiltonian : Operator) : Real :=
  deriv (fun population => diagonalDensityEnergy hamiltonian (populationDensity population)) (1 / 2)

theorem the_diagonal_density_functionals_are_actual_state_energies (wave : Wave) :
    diagonalDensityEnergy exactHamiltonian (density wave) = energy exactHamiltonian wave ∧
      diagonalDensityEnergy approximateHamiltonian (density wave) = energy approximateHamiltonian wave := by
  rw [(diagonal_energies_are_computed_from_the_wave wave).1,
    (diagonal_energies_are_computed_from_the_wave wave).2]
  simp [diagonalDensityEnergy, exactHamiltonian, approximateHamiltonian, Fin.sum_univ_two]

theorem the_two_fixed_number_functional_derivatives_are_computed :
    HasDerivAt (fun population => diagonalDensityEnergy exactHamiltonian (populationDensity population)) (-1) (1 / 2) ∧
      HasDerivAt (fun population => diagonalDensityEnergy approximateHamiltonian (populationDensity population)) 1 (1 / 2) := by
  constructor
  · simpa [diagonalDensityEnergy, exactHamiltonian, populationDensity, Fin.sum_univ_two] using
      (hasDerivAt_id (1 / 2 : Real)).const_sub 1
  · simpa [diagonalDensityEnergy, approximateHamiltonian, populationDensity, Fin.sum_univ_two] using
      hasDerivAt_id (1 / 2 : Real)

theorem one_energy_value_does_not_identify_a_functional_derivative :
    NormalizedAt equalPhase ∧
      diagonalDensityEnergy exactHamiltonian (density equalPhase) =
        diagonalDensityEnergy approximateHamiltonian (density equalPhase) ∧
      relativePotential exactHamiltonian ≠ relativePotential approximateHamiltonian := by
  refine ⟨both_phases_have_the_same_normalized_density.1, ?_, ?_⟩
  · rw [both_phases_have_the_same_normalized_density.2.2.1]
    norm_num [diagonalDensityEnergy, exactHamiltonian, approximateHamiltonian, Fin.sum_univ_two]
  · unfold relativePotential
    rw [the_two_fixed_number_functional_derivatives_are_computed.1.deriv,
      the_two_fixed_number_functional_derivatives_are_computed.2.deriv]
    norm_num

def shiftedHamiltonian : Operator := exactHamiltonian + diagonal (fun _ => (2 : Complex))

theorem a_constant_potential_shift_has_its_actual_charge_weight (wave : Wave) :
    energy shiftedHamiltonian wave = energy exactHamiltonian wave + 2 * mass wave := by
  simp [energy, shiftedHamiltonian, exactHamiltonian, mass, density, mulVec, dotProduct,
    Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply]
  ring

theorem fixed_number_variations_do_not_fix_the_absolute_potential :
    (∀ direction : Fin 2 -> Real, (∑ site, direction site) = 0 ->
      (∑ site, direction site * (2 : Real)) = 0) ∧
      EigenvectorAt exactHamiltonian siteZero 0 ∧ EigenvectorAt shiftedHamiltonian siteZero 2 ∧
      energy exactHamiltonian siteZero = 0 ∧ energy shiftedHamiltonian siteZero = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro direction zeroMass
    rw [← Finset.sum_mul, zeroMass, zero_mul]
  · intro site
    fin_cases site <;> norm_num [exactHamiltonian, siteZero, realWave, mulVec, dotProduct, Fin.sum_univ_two]
  · intro site
    fin_cases site <;> norm_num [shiftedHamiltonian, exactHamiltonian, siteZero, realWave, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [(diagonal_energies_are_computed_from_the_wave _).1]
    norm_num [siteZero, the_real_wave_has_its_actual_density]
  · rw [a_constant_potential_shift_has_its_actual_charge_weight,
      (diagonal_energies_are_computed_from_the_wave _).1, both_site_states_are_normalized.1]
    norm_num [siteZero, the_real_wave_has_its_actual_density]

end OrbitalDiagnostics

open OrbitalDiagnostics in
theorem local_functional_minimizer_need_not_minimize_exact_functional :
    MinimizesAt approximateHamiltonian siteOne ∧ ¬MinimizesAt exactHamiltonian siteOne :=
  an_approximate_ground_state_need_not_be_an_exact_ground_state.2.2

structure ReducedLocalAccuracyRegime where
  relativeGradientWaveNumberValue : Nat
  localFermiWaveNumberValue : Nat
  densityParameterValue : Nat
  highDensityBoundValue : Nat
  localEnergyErrorValue : Int

def localSchemeAccurate (regime : ReducedLocalAccuracyRegime) : Prop :=
  regime.localEnergyErrorValue = 0

def slowlyVaryingTestRegime
    (regime : ReducedLocalAccuracyRegime) : Prop :=
  regime.relativeGradientWaveNumberValue <
    regime.localFermiWaveNumberValue

def highDensityTestRegime
    (regime : ReducedLocalAccuracyRegime) : Prop :=
  regime.densityParameterValue < regime.highDensityBoundValue

def slowlyVaryingAccuracyRegime : ReducedLocalAccuracyRegime :=
  { relativeGradientWaveNumberValue := 1
    localFermiWaveNumberValue := 2
    densityParameterValue := 2
    highDensityBoundValue := 1
    localEnergyErrorValue := 0 }

def highDensityAccuracyRegime : ReducedLocalAccuracyRegime :=
  { relativeGradientWaveNumberValue := 3
    localFermiWaveNumberValue := 2
    densityParameterValue := 0
    highDensityBoundValue := 1
    localEnergyErrorValue := 0 }

def surfaceFailureRegime : ReducedLocalAccuracyRegime :=
  { relativeGradientWaveNumberValue := 3
    localFermiWaveNumberValue := 2
    densityParameterValue := 2
    highDensityBoundValue := 1
    localEnergyErrorValue := 1 }

/--
The two exact limiting cases are alternatives in the paper, not a single
joint hypothesis that must hold before either accuracy branch is available.
-/
theorem limiting_accuracy_regimes_are_not_joint_requirements :
    (slowlyVaryingTestRegime slowlyVaryingAccuracyRegime ∧
      ¬highDensityTestRegime slowlyVaryingAccuracyRegime) ∧
      (highDensityTestRegime highDensityAccuracyRegime ∧
        ¬slowlyVaryingTestRegime highDensityAccuracyRegime) := by
  norm_num [slowlyVaryingTestRegime, highDensityTestRegime,
    slowlyVaryingAccuracyRegime, highDensityAccuracyRegime]

theorem accuracy_in_two_limits_does_not_imply_global_accuracy :
    localSchemeAccurate slowlyVaryingAccuracyRegime ∧
      localSchemeAccurate highDensityAccuracyRegime ∧
      ¬(∀ regime, localSchemeAccurate regime) := by
  refine ⟨by rfl, by rfl, ?_⟩
  intro global
  have impossible := global surfaceFailureRegime
  norm_num [localSchemeAccurate, surfaceFailureRegime] at impossible

open OrbitalDiagnostics in
theorem density_reconstruction_does_not_supply_orbital_equation :
    NormalizedAt siteZero ∧ density siteZero = ![1, 0] ∧ ¬EigenvectorAt graphKinetic siteZero 0 :=
  a_normalized_reconstructed_density_does_not_supply_an_eigenvector

open OrbitalDiagnostics in
/-- This is an information boundary for one actual energy readout, not a
claim that a specified full differentiable functional has no derivative. -/
theorem one_energy_readout_does_not_supply_a_functional_derivative :
    NormalizedAt equalPhase ∧
      diagonalDensityEnergy exactHamiltonian (density equalPhase) =
        diagonalDensityEnergy approximateHamiltonian (density equalPhase) ∧
      relativePotential exactHamiltonian ≠ relativePotential approximateHamiltonian :=
  one_energy_value_does_not_identify_a_functional_derivative

structure ReducedRapidKernelFormulaModel where
  firstDensityValue : Real
  secondDensityValue : Real
  exchangeCorrelationKernelValue : Real
  reportedKernelCorrectionValue : Real

def hasNamedRapidKernelCorrection
    (model : ReducedRapidKernelFormulaModel) : Prop :=
  model.firstDensityValue ≠ model.secondDensityValue ∧
    model.exchangeCorrelationKernelValue ≠ 0

def retainsEquationA2TwoKernelTerm
    (model : ReducedRapidKernelFormulaModel) : Prop :=
  model.reportedKernelCorrectionValue =
    (1 / 2 : Real) * model.exchangeCorrelationKernelValue *
      (model.firstDensityValue - model.secondDensityValue) ^ 2

def inconsistentRapidKernelFormula : ReducedRapidKernelFormulaModel :=
  { firstDensityValue := 3
    secondDensityValue := 1
    exchangeCorrelationKernelValue := 1
    reportedKernelCorrectionValue := 0 }

/-- A nonzero kernel and density contrast do not supply equation (A2.2). -/
theorem named_rapid_kernel_correction_does_not_supply_equation_a2_two :
    hasNamedRapidKernelCorrection inconsistentRapidKernelFormula ∧
      ¬retainsEquationA2TwoKernelTerm inconsistentRapidKernelFormula := by
  constructor
  · change (3 : Real) ≠ 1 ∧ (1 : Real) ≠ 0
    norm_num
  · change (0 : Real) ≠ (1 / 2 : Real) * 1 * (3 - 1) ^ 2
    have positive :
        (0 : Real) < (1 / 2 : Real) * 1 * (3 - 1) ^ 2 := by
      norm_num
    exact ne_of_lt positive

structure ReducedRapidOscillationCorrectionModel where
  kernelCorrectionSuppliedCount : Nat
  densityModificationMagnitudeValue : Nat
  smallModificationBoundValue : Nat
  correctedEnergyValue : Real
  firstOrderEstimateValue : Real

def densityModificationSmall
    (model : ReducedRapidOscillationCorrectionModel) : Prop :=
  model.densityModificationMagnitudeValue <
    model.smallModificationBoundValue

def formalKernelCorrectionAvailable
    (model : ReducedRapidOscillationCorrectionModel) : Prop :=
  0 < model.kernelCorrectionSuppliedCount

def correctionWithLargeDensityChange :
    ReducedRapidOscillationCorrectionModel :=
  { kernelCorrectionSuppliedCount := 1
    densityModificationMagnitudeValue := 2
    smallModificationBoundValue := 1
    correctedEnergyValue := 2
    firstOrderEstimateValue := 1 }

theorem formal_kernel_correction_without_small_density_change_does_not_fix_energy :
    formalKernelCorrectionAvailable correctionWithLargeDensityChange ∧
      ¬densityModificationSmall correctionWithLargeDensityChange ∧
        correctionWithLargeDensityChange.correctedEnergyValue ≠
          correctionWithLargeDensityChange.firstOrderEstimateValue := by
  norm_num [formalKernelCorrectionAvailable, densityModificationSmall,
    correctionWithLargeDensityChange]

namespace ThermalDiagnostics

set_option backward.isDefEq.respectTransparency false

/-!
Independent inference tests for section III, A1136-A1137. The two-mode
Gibbs and fixed-number ensembles are actual finite fermionic statistics.
The normalized-density quadratic free energies and the oscillatory caloric
path diagnose thermodynamic signs and derivative scope, not microscopic
materials or an additional calculation attributed to the original authors.
-/

open ThermalPhysics PhysicsLogic.Framework MeasureTheory Filter Set
open scoped BigOperators Topology

def degenerateMode : FermionMode where
  boltzmannConstant := 1
  temperature := 1
  energy := 0
  chemicalPotential := 0

def aboveChemicalPotentialMode : FermionMode := { degenerateMode with energy := 1 }

def grandEnsemble : FiniteCanonicalData (Bool × Bool) where
  beta := 1
  energy := fun _ => 0

def canonicalSector : FiniteCanonicalData Bool where
  beta := 1
  energy := fun _ => 0

def grandNumber (configuration : Bool × Bool) : Real :=
  FermionMode.particleNumber configuration.1 + FermionMode.particleNumber configuration.2

def canonicalNumber (_configuration : Bool) : Real := 1

def grandSiteOccupation (site : Bool) (configuration : Bool × Bool) : Real :=
  FermionMode.particleNumber (if site then configuration.1 else configuration.2)

def canonicalSiteOccupation (site configuration : Bool) : Real := if site = configuration then 1 else 0

def entropy {State : Type} [Fintype State] [Nonempty State] (ensemble : FiniteCanonicalData State) : Real :=
  -∑ state, ensemble.probability state * Real.log (ensemble.probability state)

theorem both_occupation_ensembles_have_computed_normalized_gibbs_weights :
    grandEnsemble.NonvacuousFiniteCanonicalWeightsAt ∧ canonicalSector.NonvacuousFiniteCanonicalWeightsAt :=
  ⟨grandEnsemble.computed_finite_weights_realize_nonvacuous_canonical_normalization,
    canonicalSector.computed_finite_weights_realize_nonvacuous_canonical_normalization⟩

theorem the_two_grand_canonical_modes_are_actual_half_occupied_fermions :
    degenerateMode.NonvacuousThermalFermionAt ∧ degenerateMode.occupation = 1 / 2 :=
  ⟨degenerateMode.a_positive_temperature_fermion_realizes_the_thermal_gibbs_logic (by norm_num [FermionMode.PhysicalDomainAt, degenerateMode]),
    degenerateMode.zero_grand_energy_has_half_occupation rfl⟩

theorem every_grand_configuration_has_probability_one_quarter (configuration : Bool × Bool) :
    grandEnsemble.probability configuration = 1 / 4 := by
  norm_num [FiniteCanonicalData.probability, FiniteCanonicalData.partition, FiniteCanonicalData.boltzmannWeight,
    grandEnsemble, Fintype.sum_prod_type, Fintype.sum_bool]

theorem every_fixed_one_particle_configuration_has_probability_one_half (configuration : Bool) :
    canonicalSector.probability configuration = 1 / 2 := by
  norm_num [FiniteCanonicalData.probability, FiniteCanonicalData.partition, FiniteCanonicalData.boltzmannWeight,
    canonicalSector, Fintype.sum_bool]

theorem the_grand_number_is_a_mean_one_with_nonzero_actual_variance :
    (∫ configuration, grandNumber configuration ∂grandEnsemble.law) = 1 ∧
      (∫ configuration, (grandNumber configuration - 1) ^ 2 ∂grandEnsemble.law) = 1 / 2 := by
  constructor <;> rw [FiniteCanonicalData.finite_canonical_mean_is_the_actual_weighted_state_sum]
  all_goals simp_rw [every_grand_configuration_has_probability_one_quarter]
  all_goals norm_num [grandNumber, FermionMode.particleNumber, Fintype.sum_prod_type, Fintype.sum_bool]

theorem the_canonical_number_is_sharply_one_with_zero_actual_variance :
    (∫ configuration, canonicalNumber configuration ∂canonicalSector.law) = 1 ∧
      (∫ configuration, (canonicalNumber configuration - 1) ^ 2 ∂canonicalSector.law) = 0 := by
  constructor <;> rw [FiniteCanonicalData.finite_canonical_mean_is_the_actual_weighted_state_sum]
  all_goals simp_rw [every_fixed_one_particle_configuration_has_probability_one_half]
  all_goals norm_num [canonicalNumber, Fintype.sum_bool]

theorem the_two_different_ensembles_have_the_same_actual_one_particle_density (site : Bool) :
    (∫ configuration, grandSiteOccupation site configuration ∂grandEnsemble.law) = 1 / 2 ∧
      (∫ configuration, canonicalSiteOccupation site configuration ∂canonicalSector.law) = 1 / 2 := by
  constructor <;> rw [FiniteCanonicalData.finite_canonical_mean_is_the_actual_weighted_state_sum]
  · simp_rw [every_grand_configuration_has_probability_one_quarter]
    cases site <;> norm_num [grandSiteOccupation, FermionMode.particleNumber, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp_rw [every_fixed_one_particle_configuration_has_probability_one_half]
    cases site <;> norm_num [canonicalSiteOccupation, Fintype.sum_bool]

theorem the_actual_ensemble_entropies_are_different :
    entropy grandEnsemble = 2 * Real.log 2 ∧ entropy canonicalSector = Real.log 2 := by
  have logFour : Real.log (4 : Real) = 2 * Real.log 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  constructor <;> unfold entropy
  · simp_rw [every_grand_configuration_has_probability_one_quarter]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Real.log_div, logFour]
    ring
  · simp_rw [every_fixed_one_particle_configuration_has_probability_one_half]
    norm_num [Fintype.sum_bool, Real.log_div]
    ring

theorem equal_density_and_mean_number_do_not_identify_canonical_and_grand_canonical_entropy :
    ((∀ site, (∫ configuration, grandSiteOccupation site configuration ∂grandEnsemble.law) =
      ∫ configuration, canonicalSiteOccupation site configuration ∂canonicalSector.law) ∧
      (∫ configuration, grandNumber configuration ∂grandEnsemble.law) =
        ∫ configuration, canonicalNumber configuration ∂canonicalSector.law) ∧
    entropy grandEnsemble ≠ entropy canonicalSector := by
  refine ⟨⟨fun site => (the_two_different_ensembles_have_the_same_actual_one_particle_density site).1.trans
    (the_two_different_ensembles_have_the_same_actual_one_particle_density site).2.symm, ?_⟩, ?_⟩
  · rw [the_grand_number_is_a_mean_one_with_nonzero_actual_variance.1,
      the_canonical_number_is_sharply_one_with_zero_actual_variance.1]
  · rw [the_actual_ensemble_entropies_are_different.1, the_actual_ensemble_entropies_are_different.2]
    have positive := Real.log_pos (by norm_num : (1 : Real) < 2)
    linarith

theorem calibrating_one_mean_particle_does_not_remove_particle_number_fluctuations :
    (∫ configuration, grandNumber configuration ∂grandEnsemble.law) = 1 ∧
      ¬(∫ configuration, (grandNumber configuration - 1) ^ 2 ∂grandEnsemble.law) = 0 := by
  refine ⟨the_grand_number_is_a_mean_one_with_nonzero_actual_variance.1, ?_⟩
  rw [the_grand_number_is_a_mean_one_with_nonzero_actual_variance.2]
  norm_num

theorem two_available_fermionic_modes_do_not_supply_two_thermal_particles :
    degenerateMode.NonvacuousThermalFermionAt ∧
      ¬(∫ configuration, grandNumber configuration ∂grandEnsemble.law) = 2 := by
  refine ⟨the_two_grand_canonical_modes_are_actual_half_occupied_fermions.1, ?_⟩
  rw [the_grand_number_is_a_mean_one_with_nonzero_actual_variance.1]
  norm_num

theorem an_actual_thermal_mode_separates_zero_substitution_from_the_one_sided_limit :
    aboveChemicalPotentialMode.NonvacuousThermalFermionAt ∧
      (aboveChemicalPotentialMode.atTemperature 0).occupation = 1 / 2 ∧
      Tendsto (fun temperature => (aboveChemicalPotentialMode.atTemperature temperature).occupation) (𝓝[>] 0) (𝓝 0) ∧
      ¬ContinuousWithinAt (fun temperature => (aboveChemicalPotentialMode.atTemperature temperature).occupation) (Ioi 0) 0 := by
  exact ⟨aboveChemicalPotentialMode.a_positive_temperature_fermion_realizes_the_thermal_gibbs_logic
    (by norm_num [FermionMode.PhysicalDomainAt, aboveChemicalPotentialMode, degenerateMode]),
    aboveChemicalPotentialMode.direct_zero_temperature_substitution_disagrees_with_the_physical_limit
      (by norm_num [aboveChemicalPotentialMode, degenerateMode]) (by norm_num [aboveChemicalPotentialMode, degenerateMode])⟩

def fixedChemicalPotentialMode (temperature : Real) : FermionMode where
  boltzmannConstant := 1
  temperature := temperature
  energy := 2
  chemicalPotential := 1

def finiteHelmholtzFreeEnergy (temperature : Real) : Real :=
  (fixedChemicalPotentialMode temperature).meanEnergy - temperature * (fixedChemicalPotentialMode temperature).entropy

theorem the_fixed_chemical_potential_occupation_is_computed_from_the_binary_partition (temperature : Real) :
    (fixedChemicalPotentialMode temperature).occupation = Real.exp (-temperature⁻¹) / (1 + Real.exp (-temperature⁻¹)) := by
  unfold FermionMode.occupation FiniteCanonicalData.probability
  rw [FermionMode.the_partition_is_computed_from_zero_or_one_fermion]
  norm_num [FermionMode.ensemble, FiniteCanonicalData.boltzmannWeight, FermionMode.grandEnergy,
    FermionMode.particleNumber, FermionMode.inverseTemperature, fixedChemicalPotentialMode, one_div]

theorem the_fixed_chemical_potential_grand_potential_is_the_actual_log_partition (temperature : Real) :
    (fixedChemicalPotentialMode temperature).grandPotential = -temperature * Real.log (1 + Real.exp (-temperature⁻¹)) := by
  rw [FermionMode.grandPotential, FermionMode.the_partition_is_computed_from_zero_or_one_fermion]
  norm_num [FermionMode.inverseTemperature, fixedChemicalPotentialMode, one_div]

theorem the_growing_mean_occupation_has_a_strictly_positive_temperature_derivative :
    HasDerivAt (fun temperature => (fixedChemicalPotentialMode temperature).occupation)
      (Real.exp (-1) / (1 + Real.exp (-1)) ^ 2) 1 := by
  have exponential : HasDerivAt (fun temperature : Real => Real.exp (-temperature⁻¹)) (Real.exp (-1)) 1 := by
    simpa using ((hasDerivAt_inv (by norm_num : (1 : Real) ≠ 0)).neg).exp
  have denominator : HasDerivAt (fun temperature : Real => 1 + Real.exp (-temperature⁻¹)) (Real.exp (-1)) 1 := by
    simpa only [Pi.add_apply, zero_add] using (hasDerivAt_const (1 : Real) (1 : Real)).add exponential
  have nonzero : (1 : Real) + Real.exp (-1) ≠ 0 := by positivity
  have derivative := exponential.div denominator (by simpa only [inv_one] using nonzero)
  have equality := funext the_fixed_chemical_potential_occupation_is_computed_from_the_binary_partition
  rw [equality]
  convert derivative using 1
  norm_num
  ring

theorem the_grand_potential_derivative_is_minus_the_actual_gibbs_entropy :
    HasDerivAt (fun temperature => (fixedChemicalPotentialMode temperature).grandPotential)
      (-(fixedChemicalPotentialMode 1).entropy) 1 := by
  have exponential : HasDerivAt (fun temperature : Real => Real.exp (-temperature⁻¹)) (Real.exp (-1)) 1 := by
    simpa using ((hasDerivAt_inv (by norm_num : (1 : Real) ≠ 0)).neg).exp
  have denominator : HasDerivAt (fun temperature : Real => 1 + Real.exp (-temperature⁻¹)) (Real.exp (-1)) 1 := by
    simpa only [Pi.add_apply, zero_add] using (hasDerivAt_const (1 : Real) (1 : Real)).add exponential
  have nonzero : (1 : Real) + Real.exp (-1) ≠ 0 := by positivity
  have logarithm := denominator.log (by simpa only [inv_one] using nonzero)
  have derivative := (hasDerivAt_id (1 : Real)).neg.mul logarithm
  have entropyValue := (fixedChemicalPotentialMode 1).the_entropy_retains_energy_and_partition
  rw [FermionMode.the_partition_is_computed_from_zero_or_one_fermion,
    the_fixed_chemical_potential_occupation_is_computed_from_the_binary_partition] at entropyValue
  norm_num [FermionMode.inverseTemperature, fixedChemicalPotentialMode] at entropyValue
  change (fixedChemicalPotentialMode 1).entropy = Real.exp (-1) / (1 + Real.exp (-1)) +
    Real.log (1 + Real.exp (-1)) at entropyValue
  have equality := funext the_fixed_chemical_potential_grand_potential_is_the_actual_log_partition
  rw [equality]
  convert derivative using 1
  norm_num
  linarith

theorem the_actual_helmholtz_slope_retains_chemical_work_for_a_changing_mean_number :
    HasDerivAt finiteHelmholtzFreeEnergy
      (-(fixedChemicalPotentialMode 1).entropy + Real.exp (-1) / (1 + Real.exp (-1)) ^ 2) 1 := by
  have derivative := the_grand_potential_derivative_is_minus_the_actual_gibbs_entropy.add
    the_growing_mean_occupation_has_a_strictly_positive_temperature_derivative
  apply derivative.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : Real) < 1 by norm_num)] with temperature positive
  have identity := (fixedChemicalPotentialMode temperature).the_gibbs_averages_give_the_actual_grand_free_energy
    (by simpa [FermionMode.PhysicalDomainAt, fixedChemicalPotentialMode] using positive)
  rw [(fixedChemicalPotentialMode temperature).the_mean_number_and_energy_are_actual_gibbs_averages.1] at identity
  change (fixedChemicalPotentialMode temperature).meanEnergy - temperature * (fixedChemicalPotentialMode temperature).entropy -
    1 * (fixedChemicalPotentialMode temperature).occupation = (fixedChemicalPotentialMode temperature).grandPotential at identity
  change finiteHelmholtzFreeEnergy temperature = _
  dsimp [finiteHelmholtzFreeEnergy]
  linarith

theorem actual_grand_canonical_stationarity_does_not_identify_entropy_with_the_helmholtz_path_slope :
    ((fixedChemicalPotentialMode 1).NonvacuousThermalFermionAt ∧
      HasDerivAt (fixedChemicalPotentialMode 1).trialGrandFreeEnergy 0 (fixedChemicalPotentialMode 1).occupation ∧
      HasDerivAt (fun temperature => (fixedChemicalPotentialMode temperature).occupation)
        (Real.exp (-1) / (1 + Real.exp (-1)) ^ 2) 1 ∧
      0 < Real.exp (-1) / (1 + Real.exp (-1)) ^ 2) ∧
    -deriv finiteHelmholtzFreeEnergy 1 ≠ (fixedChemicalPotentialMode 1).entropy := by
  have physical : (fixedChemicalPotentialMode 1).PhysicalDomainAt := by
    norm_num [FermionMode.PhysicalDomainAt, fixedChemicalPotentialMode]
  have positive : 0 < Real.exp (-1) / (1 + Real.exp (-1)) ^ 2 := by positivity
  refine ⟨⟨(fixedChemicalPotentialMode 1).a_positive_temperature_fermion_realizes_the_thermal_gibbs_logic physical,
    (fixedChemicalPotentialMode 1).the_computed_fermi_occupation_is_a_stationary_grand_free_energy physical,
    the_growing_mean_occupation_has_a_strictly_positive_temperature_derivative, positive⟩, ?_⟩
  rw [the_actual_helmholtz_slope_retains_chemical_work_for_a_changing_mean_number.deriv]
  linarith

/-- A normalized continuum density and stable quadratic internal free energies
test the printed signs. This is a thermodynamic diagnostic, not a microscopic material model. -/
def gaussianDensity : OrbitalPhysics.Density := fun position => Real.exp (-Real.pi * ‖position‖ ^ 2)

theorem the_control_density_is_an_actual_normalized_positive_continuum_density :
    OrbitalPhysics.NumberDensityAt gaussianDensity 1 := by
  have integralValue : (∫ position : OrbitalPhysics.Position, gaussianDensity position) = 1 := by
    simpa [gaussianDensity, Real.pi_ne_zero] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := OrbitalPhysics.Position) Real.pi_pos
  refine ⟨?_, Filter.Eventually.of_forall (fun position => (Real.exp_pos _).le), by simpa using integralValue⟩
  by_contra nonintegrable
  have zero := integral_undef nonintegrable
  rw [integralValue] at zero
  norm_num at zero

def quadraticFreeEnergyPath : CaloricPath where
  number := 1
  external := fun _ => 0
  density := fun _ => gaussianDensity
  chemicalPotential := fun temperature => -2 * temperature ^ 2
  kineticFunctional := fun temperature density => temperature ^ 2 * ∫ position, density position
  entropyFunctional := fun temperature density => 2 * temperature * ∫ position, density position
  internalDensityDerivative := fun temperature _ _ => -temperature ^ 2
  uniformInteractingFreeEnergy := fun temperature _ => -2 * temperature ^ 2
  uniformNoninteractingFreeEnergy := fun temperature _ => -temperature ^ 2

theorem the_uniform_exchange_correlation_free_energy_is_the_actual_difference
    (temperature density : Real) :
    quadraticFreeEnergyPath.exchangeCorrelationPerParticle temperature density = -temperature ^ 2 := by
  dsimp [CaloricPath.exchangeCorrelationPerParticle, quadraticFreeEnergyPath]
  ring

theorem the_quadratic_exchange_correlation_temperature_derivative_is_negative
    (temperature density : Real) :
    HasDerivAt (fun value => quadraticFreeEnergyPath.exchangeCorrelationPerParticle value density) (-2 * temperature) temperature := by
  have derivative := ((hasDerivAt_id temperature).pow 2).neg
  simpa [the_uniform_exchange_correlation_free_energy_is_the_actual_difference, neg_mul] using derivative

theorem the_quadratic_local_internal_free_energy_is_computed_from_the_density_integral (temperature : Real) :
    quadraticFreeEnergyPath.localInternalFreeEnergy temperature gaussianDensity = -2 * temperature ^ 2 := by
  have normalized := the_control_density_is_an_actual_normalized_positive_continuum_density.2.2
  have exchange : quadraticFreeEnergyPath.exchangeCorrelationFreeEnergy temperature gaussianDensity = -temperature ^ 2 := by
    unfold CaloricPath.exchangeCorrelationFreeEnergy OrbitalPhysics.localExchangeCorrelationEnergy
    simp_rw [the_uniform_exchange_correlation_free_energy_is_the_actual_difference]
    rw [integral_mul_const, normalized]
    norm_num
  rw [CaloricPath.localInternalFreeEnergy, exchange]
  dsimp [CaloricPath.noninteractingFreeEnergy, quadraticFreeEnergyPath]
  rw [normalized]
  norm_num
  ring

theorem the_quadratic_entropy_is_the_actual_partial_free_energy_derivative (temperature : Real) :
    quadraticFreeEnergyPath.entropy temperature = 4 * temperature := by
  have functionEquality : (fun value => quadraticFreeEnergyPath.localInternalFreeEnergy value gaussianDensity) =
      fun value => -2 * value ^ 2 := funext the_quadratic_local_internal_free_energy_is_computed_from_the_density_integral
  have derivative : HasDerivAt (fun value : Real => -2 * value ^ 2) (-4 * temperature) temperature := by
    convert ((hasDerivAt_id temperature).pow 2).const_mul (-2) using 1
    dsimp
    ring
  unfold CaloricPath.entropy
  change -deriv (fun value => quadraticFreeEnergyPath.localInternalFreeEnergy value gaussianDensity) temperature = _
  rw [functionEquality, derivative.deriv]
  ring

theorem the_actual_quadratic_entropy_correction_is_minus_two_temperature (temperature : Real) :
    quadraticFreeEnergyPath.exchangeCorrelationEntropyCorrection temperature = -2 * temperature := by
  have normalized := the_control_density_is_an_actual_normalized_positive_continuum_density.2.2
  unfold CaloricPath.exchangeCorrelationEntropyCorrection CaloricPath.exchangeCorrelationTemperatureDerivative
  simp_rw [(the_quadratic_exchange_correlation_temperature_derivative_is_negative temperature _).deriv]
  change (∫ position, gaussianDensity position * (-2 * temperature)) = _
  rw [integral_mul_const, normalized]
  norm_num

theorem the_quadratic_heat_capacity_is_positive_and_linear (temperature : Real) :
    quadraticFreeEnergyPath.heatCapacity temperature = 4 * temperature := by
  have entropyEquality := funext the_quadratic_entropy_is_the_actual_partial_free_energy_derivative
  have derivative : HasDerivAt (fun value : Real => 4 * value) 4 temperature := by
    simpa using (hasDerivAt_id temperature).const_mul 4
  rw [CaloricPath.heatCapacity, entropyEquality, derivative.deriv]
  ring

theorem positive_entropy_and_heat_do_not_validate_the_printed_entropy_plus_sign
    (temperature : Real) (positive : 0 < temperature) :
    (OrbitalPhysics.NumberDensityAt gaussianDensity 1 ∧
      quadraticFreeEnergyPath.entropy temperature = 4 * temperature ∧
      quadraticFreeEnergyPath.heatCapacity temperature = 4 * temperature ∧
      0 < quadraticFreeEnergyPath.entropy temperature ∧ 0 < quadraticFreeEnergyPath.heatCapacity temperature) ∧
      ¬quadraticFreeEnergyPath.PrintedEquationThirteenAt temperature := by
  have entropyValue := the_quadratic_entropy_is_the_actual_partial_free_energy_derivative temperature
  have heatValue := the_quadratic_heat_capacity_is_positive_and_linear temperature
  refine ⟨⟨the_control_density_is_an_actual_normalized_positive_continuum_density, entropyValue, heatValue,
    by rw [entropyValue]; positivity, by rw [heatValue]; positivity⟩, ?_⟩
  intro printed
  change quadraticFreeEnergyPath.entropy temperature =
    2 * temperature * (∫ position, gaussianDensity position) + quadraticFreeEnergyPath.exchangeCorrelationEntropyCorrection temperature at printed
  rw [entropyValue, the_actual_quadratic_entropy_correction_is_minus_two_temperature,
    the_control_density_is_an_actual_normalized_positive_continuum_density.2.2] at printed
  norm_num at printed
  linarith

theorem the_actual_uniform_entropy_difference_has_the_opposite_free_energy_derivative_sign
    (temperature density : Real) (positive : 0 < temperature) :
    ((-deriv (fun value => quadraticFreeEnergyPath.uniformInteractingFreeEnergy value density) temperature) -
      (-deriv (fun value => quadraticFreeEnergyPath.uniformNoninteractingFreeEnergy value density) temperature) = 2 * temperature ∧
      quadraticFreeEnergyPath.exchangeCorrelationTemperatureDerivative temperature density = -2 * temperature) ∧
      quadraticFreeEnergyPath.exchangeCorrelationTemperatureDerivative temperature density ≠ 2 * temperature := by
  have interacting : HasDerivAt (fun value => quadraticFreeEnergyPath.uniformInteractingFreeEnergy value density)
      (-4 * temperature) temperature := by
    convert ((hasDerivAt_id temperature).pow 2).const_mul (-2) using 1
    dsimp
    ring
  have noninteracting : HasDerivAt (fun value => quadraticFreeEnergyPath.uniformNoninteractingFreeEnergy value density)
      (-2 * temperature) temperature := by
    convert ((hasDerivAt_id temperature).pow 2).neg using 1
    dsimp
    ring
  have correction : quadraticFreeEnergyPath.exchangeCorrelationTemperatureDerivative temperature density = -2 * temperature :=
    (the_quadratic_exchange_correlation_temperature_derivative_is_negative temperature density).deriv
  refine ⟨⟨?_, correction⟩, ?_⟩
  · rw [interacting.deriv, noninteracting.deriv]
    ring
  · rw [correction]
    linarith

/-- Positive thermodynamic functions can have a small entropy remainder with
a non-small derivative. This is not a proposed microscopic metal spectrum. -/
def oscillatingEntropy (temperature : Real) : Real :=
  3 * temperature + temperature ^ 2 * Real.sin temperature⁻¹

def oscillatingHeat (temperature : Real) : Real := temperature * deriv oscillatingEntropy temperature

def oscillatingFreeEnergy (temperature : Real) : Real := -∫ value in 0..temperature, oscillatingEntropy value

def oscillatingRemainderRatio (temperature : Real) : Real := temperature * Real.sin temperature⁻¹

theorem the_entropy_remainder_ratio_has_a_genuine_zero_limit :
    Tendsto oscillatingRemainderRatio (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun temperature : Real => ‖temperature‖)
  · intro temperature
    rw [oscillatingRemainderRatio, norm_mul]
    calc
      _ ≤ ‖temperature‖ * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one temperature⁻¹) (norm_nonneg _)
      _ = _ := mul_one _
  · simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : Real))).tendsto

theorem the_oscillating_thermodynamic_entropy_is_continuous : Continuous oscillatingEntropy := by
  have ratioContinuous : Continuous oscillatingRemainderRatio := by
    rw [continuous_iff_continuousAt]
    intro temperature
    by_cases zero : temperature = 0
    · subst temperature
      simpa [ContinuousAt, oscillatingRemainderRatio] using the_entropy_remainder_ratio_has_a_genuine_zero_limit
    · unfold oscillatingRemainderRatio
      exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_id.inv₀ zero))
  have combined : Continuous (fun temperature : Real => 3 * temperature + temperature * oscillatingRemainderRatio temperature) := by
    fun_prop
  convert combined using 1
  funext temperature
  dsimp [oscillatingEntropy, oscillatingRemainderRatio]
  ring

theorem the_oscillating_entropy_is_an_actual_free_energy_derivative (temperature : Real) :
    HasDerivAt oscillatingFreeEnergy (-oscillatingEntropy temperature) temperature := by
  exact (intervalIntegral.integral_hasDerivAt_right
    (the_oscillating_thermodynamic_entropy_is_continuous.intervalIntegrable 0 temperature)
    (the_oscillating_thermodynamic_entropy_is_continuous.stronglyMeasurableAtFilter _ _)
    the_oscillating_thermodynamic_entropy_is_continuous.continuousAt).neg

theorem the_actual_oscillating_entropy_derivative_keeps_the_cosine_term
    (temperature : Real) (nonzero : temperature ≠ 0) :
    HasDerivAt oscillatingEntropy
      (3 + 2 * temperature * Real.sin temperature⁻¹ - Real.cos temperature⁻¹) temperature := by
  have derivative := ((hasDerivAt_id temperature).const_mul 3).add
    (((hasDerivAt_id temperature).pow 2).mul (hasDerivAt_inv nonzero).sin)
  convert derivative using 1
  dsimp
  field_simp [nonzero]
  ring

theorem the_oscillating_entropy_and_heat_are_positive_in_a_nonempty_low_temperature_interval
    (temperature : Real) (positive : 0 < temperature) (small : temperature < 1 / 4) :
    0 < oscillatingEntropy temperature ∧ 0 < oscillatingHeat temperature := by
  have sineLower := Real.neg_one_le_sin temperature⁻¹
  have cosineUpper := Real.cos_le_one temperature⁻¹
  have weightedSine := mul_nonneg (sq_nonneg temperature) (by linarith : 0 ≤ Real.sin temperature⁻¹ + 1)
  have slopeSine := mul_nonneg positive.le (by linarith : 0 ≤ Real.sin temperature⁻¹ + 1)
  constructor
  · unfold oscillatingEntropy
    nlinarith
  · rw [oscillatingHeat, (the_actual_oscillating_entropy_derivative_keeps_the_cosine_term temperature positive.ne').deriv]
    apply mul_pos positive
    nlinarith

theorem the_actual_entropy_has_leading_coefficient_three :
    Tendsto (fun temperature => oscillatingEntropy temperature / temperature) (𝓝[>] 0) (𝓝 3) := by
  have limiting : Tendsto (fun temperature => 3 + oscillatingRemainderRatio temperature) (𝓝[>] 0) (𝓝 3) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (3 : Real))).add
      (the_entropy_remainder_ratio_has_a_genuine_zero_limit.mono_left inf_le_left)
  apply limiting.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  have nonzero : temperature ≠ 0 := (show 0 < temperature from positive).ne'
  dsimp [oscillatingEntropy, oscillatingRemainderRatio]
  field_simp

def temperatureSequence (index : Nat) : Real := (2 * Real.pi * ((index : Real) + 1))⁻¹

theorem the_resolving_temperature_sequence_is_strictly_positive (index : Nat) : 0 < temperatureSequence index := by
  unfold temperatureSequence
  positivity

theorem the_resolving_temperature_sequence_approaches_zero_from_above :
    Tendsto temperatureSequence atTop (𝓝[>] 0) := by
  have growing : Tendsto (fun index : Nat => (index : Real) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_nhdsGT_zero.comp (growing.const_mul_atTop (by positivity : 0 < 2 * Real.pi))

theorem the_actual_heat_coefficient_is_two_along_the_resolving_sequence (index : Nat) :
    oscillatingHeat (temperatureSequence index) / temperatureSequence index = 2 := by
  have positive := the_resolving_temperature_sequence_is_strictly_positive index
  have angle : 2 * Real.pi * ((index : Real) + 1) = ((2 * (index + 1) : Nat) : Real) * Real.pi := by
    push_cast
    ring
  have sine : Real.sin (temperatureSequence index)⁻¹ = 0 := by
    rw [temperatureSequence, inv_inv, angle, Real.sin_nat_mul_pi]
  have cosine : Real.cos (temperatureSequence index)⁻¹ = 1 := by
    rw [temperatureSequence, inv_inv]
    have angleTwo : 2 * Real.pi * ((index : Real) + 1) = ((index + 1 : Nat) : Real) * (2 * Real.pi) := by
      push_cast
      ring
    rw [angleTwo, Real.cos_nat_mul_two_pi]
  rw [oscillatingHeat,
    (the_actual_oscillating_entropy_derivative_keeps_the_cosine_term _ positive.ne').deriv, sine, cosine]
  field_simp
  ring

theorem the_entropy_asymptotic_does_not_supply_the_same_specific_heat_asymptotic :
    (Tendsto (fun temperature => oscillatingEntropy temperature / temperature) (𝓝[>] 0) (𝓝 3) ∧
      (∀ temperature, 0 < temperature → temperature < 1 / 4 →
        0 < oscillatingEntropy temperature ∧ 0 < oscillatingHeat temperature) ∧
      ∀ temperature, HasDerivAt oscillatingFreeEnergy (-oscillatingEntropy temperature) temperature) ∧
    ¬Tendsto (fun temperature => oscillatingHeat temperature / temperature) (𝓝[>] 0) (𝓝 3) := by
  refine ⟨⟨the_actual_entropy_has_leading_coefficient_three,
    the_oscillating_entropy_and_heat_are_positive_in_a_nonempty_low_temperature_interval,
    the_oscillating_entropy_is_an_actual_free_energy_derivative⟩, ?_⟩
  intro incorrectLimit
  have alongSequence := incorrectLimit.comp the_resolving_temperature_sequence_approaches_zero_from_above
  have constantLimit : Tendsto (fun index => oscillatingHeat (temperatureSequence index) / temperatureSequence index) atTop (𝓝 2) := by
    simpa only [the_actual_heat_coefficient_is_two_along_the_resolving_sequence] using
      (tendsto_const_nhds (x := (2 : Real)) (f := (atTop : Filter Nat)))
  have impossible := tendsto_nhds_unique alongSequence constantLimit
  norm_num at impossible

end ThermalDiagnostics

end Countermodels

end PhysicsLogic.Papers.KohnSham1965
