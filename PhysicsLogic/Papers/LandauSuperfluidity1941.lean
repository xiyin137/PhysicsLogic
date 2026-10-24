import PhysicsLogic.Framework.SubthresholdExcitationStability
import PhysicsLogic.Framework.EquilibriumExcitationResponse
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Formal Logic of Landau 1941

This module parses L. Landau, *Theory of the Superfluidity of Helium II*,
Physical Review 60 (1941), 356-358.

Printed commutator identities, a chosen microscopic interpretation, domain
and limiting conditions, spectral assertions, phase-space moments,
rotating-vessel equilibrium, and hydrodynamic modeling remain explicit inputs.
Lean derives zero-vorticity preservation from actual operator closure and
Hamiltonian/propagator limits; this does not supply stationary states or a gap.
The source's extra energy-separation inference and its physical ordering
supposition remain distinct. The joint microscopic representation is not
constructed. Lean also derives thermal responses, thresholds, and qualified
sound estimates and limits. Sound modes use actual free-energy
derivatives and linearized wave equations; microscopic and nonlinear
justifications are not supplied by those deductions. The scope retains:

* the ordering of the potential- and vortex-motion spectra is a supposition;
* the phonon-roton gas treatment is a low-excitation approximation;
* the attained roton critical-velocity threshold is derived from its gapped
  quadratic excitation spectrum;
* frictionless flow is concluded for velocities that cannot create the
  selected elementary excitations;
* the two-fluid language describes two simultaneous motions, not two literal
  species of helium atoms;
* viscosity terms of the normal component are omitted from the displayed
  hydrodynamic equations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauSuperfluidity1941

open PhysicsLogic.Framework
open MeasureTheory

universe u

namespace MicroscopicMotion

noncomputable section

open MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv

abbrev SpatialPoint := EuclideanSpace Real (Fin 3)
abbrev SpatialTest := SchwartzMap SpatialPoint Real

def axisVector (axis : Fin 3) : SpatialPoint :=
  WithLp.toLp 2 (Pi.single axis 1)

def spatialDerivative (axis : Fin 3) : SpatialTest →L[Real] SpatialTest :=
  LineDeriv.lineDerivOpCLM Real SpatialTest (axisVector axis)

def testProduct (first second : SpatialTest) : SpatialTest :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul Real Real) second.hasTemperateGrowth first

theorem the_test_product_is_pointwise_multiplication (first second : SpatialTest) (point : SpatialPoint) :
    testProduct first second point = first point * second point := rfl

theorem the_test_derivative_is_the_actual_spatial_derivative
    (axis : Fin 3) (test : SpatialTest) (point : SpatialPoint) :
    spatialDerivative axis test point = fderiv Real test point (axisVector axis) := rfl

def commutator {Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (left right : Module.End Complex Space) : Module.End Complex Space :=
  left * right - right * left

theorem commutator_sub_left {Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (first second right : Module.End Complex Space) :
    commutator (first - second) right = commutator first right - commutator second right := by
  simp only [commutator, sub_mul, mul_sub]
  abel

theorem commutator_smul_left {Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (scalar : Complex) (left right : Module.End Complex Space) :
    commutator (scalar • left) right = scalar • commutator left right := by
  apply LinearMap.ext
  intro state
  simp [commutator, Module.End.mul_apply, smul_sub]

def symmetrizedVelocity {Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (inverseDensity current : Module.End Complex Space) : Module.End Complex Space :=
  (1 / 2 : Complex) • (inverseDensity * current + current * inverseDensity)

universe uSpace

/-- Microscopic particle operators on a common invariant complex-linear domain.
The wavefunction interpretation is a separate mathematical obligation. -/
structure ParticleOperatorData (Space : Type uSpace)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  particleCount : Nat
  hbar : Real
  particleMass : Fin particleCount -> Real
  localization : Fin particleCount -> SpatialTest →ₗ[Real] Module.End Complex Space
  particleGradient : Fin particleCount -> Fin 3 -> Module.End Complex Space
  wavefunction : Space →ₗ[Complex] ((Fin particleCount -> SpatialPoint) -> Complex)

namespace ParticleOperatorData

variable {Space : Type uSpace} [NormedAddCommGroup Space] [InnerProductSpace Complex Space]

def PhysicalConstantsAt (data : ParticleOperatorData Space) : Prop :=
  0 < data.particleCount /\ 0 < data.hbar /\ ∀ particle, 0 < data.particleMass particle

def momentum (data : ParticleOperatorData Space) (particle : Fin data.particleCount) (axis : Fin 3) :
    Module.End Complex Space :=
  ((data.hbar : Complex) / Complex.I) • data.particleGradient particle axis

def density (data : ParticleOperatorData Space) : SpatialTest →ₗ[Real] Module.End Complex Space :=
  ∑ particle, data.particleMass particle • data.localization particle

def current (data : ParticleOperatorData Space) (axis : Fin 3) (test : SpatialTest) :
    Module.End Complex Space :=
  (1 / 2 : Complex) • ∑ particle,
    (data.momentum particle axis * data.localization particle test +
      data.localization particle test * data.momentum particle axis)

def configurationDirection (data : ParticleOperatorData Space)
    (particle : Fin data.particleCount) (axis : Fin 3) : Fin data.particleCount -> SpatialPoint :=
  Pi.single particle (axisVector axis)

/-- The particle position and differentiation symbols act on the same
whole-system wavefunction, rather than on statistical mean fields. -/
def WavefunctionRepresentationAt (data : ParticleOperatorData Space) : Prop :=
  Function.Injective data.wavefunction /\
    (∀ state configuration, DifferentiableAt Real (data.wavefunction state) configuration) /\
    (∀ particle test state configuration,
      data.wavefunction (data.localization particle test state) configuration =
        (test (configuration particle) : Complex) * data.wavefunction state configuration) /\
    (∀ particle axis state configuration,
      data.wavefunction (data.particleGradient particle axis state) configuration =
        fderiv Real (data.wavefunction state) configuration (data.configurationDirection particle axis)) /\
    (∀ state, MemLp (data.wavefunction state) 2 volume) /\
    (∀ bra ket, inner Complex bra ket =
      ∫ configuration, star (data.wavefunction bra configuration) * data.wavefunction ket configuration)

def DensityCommutatorsAt (data : ParticleOperatorData Space) : Prop :=
  ∀ first second, commutator (data.density first) (data.density second) = 0

def CanonicalProductRuleAt (data : ParticleOperatorData Space) : Prop :=
  ∀ particle axis test state,
    data.particleGradient particle axis (data.localization particle test state) =
      data.localization particle test (data.particleGradient particle axis state) +
        data.localization particle (spatialDerivative axis test) state

theorem the_density_uses_the_same_particle_masses_and_localization_operators
    (data : ParticleOperatorData Space) (test : SpatialTest) :
    data.density test = ∑ particle, data.particleMass particle • data.localization particle test := by
  simp [density]

theorem canonical_differentiation_derives_the_actual_momentum_localization_commutator
    (data : ParticleOperatorData Space) (rule : data.CanonicalProductRuleAt)
    (particle : Fin data.particleCount) (axis : Fin 3) (test : SpatialTest) :
    commutator (data.momentum particle axis) (data.localization particle test) =
      ((data.hbar : Complex) / Complex.I) • data.localization particle (spatialDerivative axis test) := by
  apply LinearMap.ext
  intro state
  simp only [commutator, momentum, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, map_smul]
  rw [rule particle axis test state, smul_add]
  abel

theorem a_faithful_wavefunction_representation_separates_actual_operator_states
    (data : ParticleOperatorData Space) (representation : data.WavefunctionRepresentationAt)
    (first second : Space)
    (sameWavefunction : ∀ configuration, data.wavefunction first configuration = data.wavefunction second configuration) :
    first = second :=
  representation.1 (funext sameWavefunction)

end ParticleOperatorData

/-- Equation (1) is reconstructed before taking matrix elements.
Inverse density is local and regulated, never the inverse of an expectation. -/
structure VelocityReconstruction {Space : Type uSpace}
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space]
    (particles : ParticleOperatorData Space) where
  localizationKernel : Nat -> SpatialPoint -> SpatialTest
  inverseDensity : Nat -> SpatialPoint -> Module.End Complex Space
  velocity : Fin 3 -> SpatialTest →ₗ[Real] Module.End Complex Space
  inverseDensityCurl : Fin 3 -> Fin 3 -> SpatialTest →ₗ[Real] Module.End Complex Space

namespace VelocityReconstruction

variable {Space : Type uSpace} [NormedAddCommGroup Space] [InnerProductSpace Complex Space]
  {particles : ParticleOperatorData Space}

def localDensity (data : VelocityReconstruction particles) (regulator : Nat) (point : SpatialPoint) :
    Module.End Complex Space :=
  particles.density (data.localizationKernel regulator point)

def localCurrent (data : VelocityReconstruction particles) (regulator : Nat)
    (point : SpatialPoint) (axis : Fin 3) : Module.End Complex Space :=
  particles.current axis (data.localizationKernel regulator point)

def localVelocity (data : VelocityReconstruction particles) (regulator : Nat)
    (point : SpatialPoint) (axis : Fin 3) : Module.End Complex Space :=
  symmetrizedVelocity (data.inverseDensity regulator point) (data.localCurrent regulator point axis)

def InverseDensityDomainAt (data : VelocityReconstruction particles) : Prop :=
  ∀ regulator point,
    data.inverseDensity regulator point * data.localDensity regulator point = 1 /\
      data.localDensity regulator point * data.inverseDensity regulator point = 1

def DeltaKernelLimitAt (data : VelocityReconstruction particles) : Prop :=
  ∀ (point : SpatialPoint) (test : SpatialTest), Tendsto
    (fun regulator => ∫ position, data.localizationKernel regulator point position * test position)
      atTop (nhds (test point))

def VelocityDistributionLimitAt (data : VelocityReconstruction particles) : Prop :=
  (∀ (regulator : Nat) (axis : Fin 3) (test : SpatialTest) (bra ket : Space),
    Integrable (fun point => (test point : Complex) *
      inner Complex bra (data.localVelocity regulator point axis ket))) /\
  ∀ (axis : Fin 3) (test : SpatialTest) (bra ket : Space), Tendsto
    (fun regulator => ∫ point, (test point : Complex) *
      inner Complex bra (data.localVelocity regulator point axis ket))
    atTop (nhds (inner Complex bra (data.velocity axis test ket)))

def DensityDistributionLimitAt (data : VelocityReconstruction particles) : Prop :=
  (∀ (regulator : Nat) (test : SpatialTest) (bra ket : Space),
    Integrable (fun point => (test point : Complex) *
      inner Complex bra (data.localDensity regulator point ket))) /\
  ∀ (test : SpatialTest) (bra ket : Space), Tendsto
    (fun regulator => ∫ point, (test point : Complex) *
      inner Complex bra (data.localDensity regulator point ket))
    atTop (nhds (inner Complex bra (particles.density test ket)))

def CurrentDistributionLimitAt (data : VelocityReconstruction particles) : Prop :=
  (∀ (regulator : Nat) (axis : Fin 3) (test : SpatialTest) (bra ket : Space),
    Integrable (fun point => (test point : Complex) *
      inner Complex bra (data.localCurrent regulator point axis ket))) /\
  ∀ (axis : Fin 3) (test : SpatialTest) (bra ket : Space), Tendsto
    (fun regulator => ∫ point, (test point : Complex) *
      inner Complex bra (data.localCurrent regulator point axis ket))
    atTop (nhds (inner Complex bra (particles.current axis test ket)))

def localCurlApplied (data : VelocityReconstruction particles) (regulator : Nat)
    (point : SpatialPoint) (first second : Fin 3) (state : Space) : Space :=
  fderiv Real (fun position => data.localVelocity regulator position second state) point (axisVector first) -
    fderiv Real (fun position => data.localVelocity regulator position first state) point (axisVector second)

def LocalVelocityDifferentiabilityAt (data : VelocityReconstruction particles) : Prop :=
  ∀ (regulator : Nat) (axis : Fin 3) (state : Space) (point : SpatialPoint),
    DifferentiableAt Real (fun position => data.localVelocity regulator position axis state) point

def InverseCurlDistributionLimitAt (data : VelocityReconstruction particles) : Prop :=
  (∀ (regulator : Nat) (first second : Fin 3) (test : SpatialTest) (bra ket : Space),
    Integrable (fun point => (test point : Complex) *
      inner Complex bra (data.inverseDensity regulator point
        (data.localCurlApplied regulator point first second ket)))) /\
  ∀ (first second : Fin 3) (test : SpatialTest) (bra ket : Space), Tendsto
    (fun regulator => ∫ point, (test point : Complex) *
      inner Complex bra (data.inverseDensity regulator point
        (data.localCurlApplied regulator point first second ket)))
    atTop (nhds (inner Complex bra (data.inverseDensityCurl first second test ket)))

/-- An optional sufficient interpretation of the formal distributional
products. The original short paper does not establish this construction. -/
def RegulatedMicroscopicInterpretationAt (data : VelocityReconstruction particles) : Prop :=
  particles.PhysicalConstantsAt /\ particles.WavefunctionRepresentationAt /\
    data.InverseDensityDomainAt /\ data.DeltaKernelLimitAt /\
    data.DensityDistributionLimitAt /\ data.CurrentDistributionLimitAt /\
    data.VelocityDistributionLimitAt /\ data.LocalVelocityDifferentiabilityAt /\
    data.InverseCurlDistributionLimitAt

def vorticity (data : VelocityReconstruction particles) (test : SpatialTest) (first second : Fin 3) :
    Module.End Complex Space :=
  data.velocity first (spatialDerivative second test) - data.velocity second (spatialDerivative first test)

theorem the_curl_operator_retains_the_distributional_derivative_sign
    (data : VelocityReconstruction particles) (test : SpatialTest) (first second : Fin 3) :
    data.vorticity test first second =
      -(data.velocity second (spatialDerivative first test)) + data.velocity first (spatialDerivative second test) := by
  simp [vorticity, sub_eq_add_neg, add_comm]

theorem the_actual_curl_is_antisymmetric
    (data : VelocityReconstruction particles) (test : SpatialTest) (first second : Fin 3) :
    data.vorticity test first second = -data.vorticity test second first := by
  simp [vorticity]

theorem the_diagonal_curl_component_vanishes
    (data : VelocityReconstruction particles) (test : SpatialTest) (axis : Fin 3) :
    data.vorticity test axis axis = 0 := by
  simp [vorticity]

def VelocityDensityCommutatorsAt (data : VelocityReconstruction particles) : Prop :=
  ∀ axis first second, commutator (data.velocity axis first) (particles.density second) =
    (((particles.hbar : Complex) / Complex.I) *
      (∫ point, first point * spatialDerivative axis second point : Real)) •
        (1 : Module.End Complex Space)

def VelocityVelocityCommutatorsAt (data : VelocityReconstruction particles) : Prop :=
  ∀ (first second : Fin 3) (left right : SpatialTest),
    commutator (data.velocity first left) (data.velocity second right) =
      ((particles.hbar : Complex) / Complex.I) •
        data.inverseDensityCurl first second (testProduct left right)

def PrintedEqualTimeAlgebraAt (data : VelocityReconstruction particles) : Prop :=
  particles.DensityCommutatorsAt /\ data.VelocityDensityCommutatorsAt /\
    data.VelocityVelocityCommutatorsAt

/-- Integration by parts and commuting mixed derivatives, not a new
physical commutator premise. -/
def CurlPairingIdentityAt : Prop :=
  ∀ (first second : SpatialTest) (axis other : Fin 3),
    (∫ point, spatialDerivative other first point * spatialDerivative axis second point) =
      ∫ point, spatialDerivative axis first point * spatialDerivative other second point

theorem the_velocity_density_algebra_derives_density_curl_commutation
    (data : VelocityReconstruction particles)
    (commutators : data.VelocityDensityCommutatorsAt) (pairing : CurlPairingIdentityAt)
    (test densityTest : SpatialTest) (first second : Fin 3) :
    commutator (data.vorticity test first second) (particles.density densityTest) = 0 := by
  rw [vorticity, commutator_sub_left, commutators, commutators, pairing test densityTest first second]
  simp

end VelocityReconstruction

/-- Finite algebraic combinations are distinguished from the actual
Hamiltonian and propagator, whose limiting representations remain inputs. -/
inductive FieldPolynomial (Generator : Type*) where
  | scalar : Complex -> FieldPolynomial Generator
  | field : Generator -> FieldPolynomial Generator
  | add : FieldPolynomial Generator -> FieldPolynomial Generator -> FieldPolynomial Generator
  | mul : FieldPolynomial Generator -> FieldPolynomial Generator -> FieldPolynomial Generator

namespace FieldPolynomial

def eval {Generator Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (operators : Generator -> Module.End Complex Space) : FieldPolynomial Generator -> Module.End Complex Space
  | .scalar value => value • 1
  | .field generator => operators generator
  | .add first second => eval operators first + eval operators second
  | .mul first second => eval operators first * eval operators second

end FieldPolynomial

structure RightCurlCombination (Probe Space : Type*) [AddCommGroup Space] [Module Complex Space] where
  count : Nat
  probe : Fin count -> Probe
  coefficient : Fin count -> Module.End Complex Space

def RightCurlCombination.eval {Probe Space : Type*} [AddCommGroup Space] [Module Complex Space]
    (combination : RightCurlCombination Probe Space) (vorticity : Probe -> Module.End Complex Space) :
    Module.End Complex Space :=
  ∑ index, combination.coefficient index * vorticity (combination.probe index)

structure SectorDynamics (Probe Generator Space : Type*)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  hbar : Real
  vorticity : Probe -> Module.End Complex Space
  fieldOperator : Generator -> Module.End Complex Space
  hamiltonian : Module.End Complex Space
  hamiltonianApproximation : Nat -> FieldPolynomial Generator
  evolution : Real -> Module.End Complex Space

namespace SectorDynamics

variable {Probe Generator Space : Type*}
  [NormedAddCommGroup Space] [InnerProductSpace Complex Space]

def potentialSector (data : SectorDynamics Probe Generator Space) : Submodule Complex Space where
  carrier := {state | ∀ probe, data.vorticity probe state = 0}
  zero_mem' := by simp
  add_mem' := by
    intro first second firstZero secondZero probe
    simp [map_add, firstZero probe, secondZero probe]
  smul_mem' := by
    intro scalar state zero probe
    simp [map_smul, zero probe]

def NormalizedPotentialStateAt (data : SectorDynamics Probe Generator Space) (state : Space) : Prop :=
  ‖state‖ = 1 /\ state ∈ data.potentialSector

def StationaryAt (data : SectorDynamics Probe Generator Space) (energy : Real) (state : Space) : Prop :=
  ‖state‖ = 1 /\ data.hamiltonian state = (energy : Complex) • state

theorem a_normalized_stationary_state_has_its_actual_energy_expectation
    (data : SectorDynamics Probe Generator Space) (energy : Real) (state : Space)
    (stationary : data.StationaryAt energy state) :
    (inner Complex state (data.hamiltonian state)).re = energy := by
  rw [stationary.2, inner_smul_right, inner_self_eq_one_of_norm_eq_one stationary.1]
  simp

def VortexStateAt (data : SectorDynamics Probe Generator Space) (state : Space) : Prop :=
  ‖state‖ = 1 /\ state ∉ data.potentialSector

/-- Weak limits allow the source calculation to involve distributed curl
factors. The approximation acts on every bra and ket, not just the zero sector. -/
def CurlCommutatorClosureAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∀ probe generator, ∃ approximation : Nat -> RightCurlCombination Probe Space,
    ∀ bra ket, Tendsto
      (fun order => inner Complex bra ((approximation order).eval data.vorticity ket))
      atTop (nhds (inner Complex bra
        (commutator (data.vorticity probe) (data.fieldOperator generator) ket)))

def ClosedPotentialSectorAt (data : SectorDynamics Probe Generator Space) : Prop :=
  IsClosed (data.potentialSector : Set Space)

def HamiltonianApproximationAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∀ state, Tendsto
    (fun order => (data.hamiltonianApproximation order).eval data.fieldOperator state)
    atTop (nhds (data.hamiltonian state))

def timeTaylorCoefficient (data : SectorDynamics Probe Generator Space) (time : Real) (order : Nat) : Complex :=
  (-Complex.I * (time : Complex) / (data.hbar : Complex)) ^ order / (Nat.factorial order : Complex)

def timeTaylorSum (data : SectorDynamics Probe Generator Space) (time : Real) (order : Nat) (state : Space) : Space :=
  ∑ index ∈ Finset.range (order + 1), data.timeTaylorCoefficient time index • (data.hamiltonian ^ index) state

/-- This is an explicit analytic-vector/core implementation condition, not
an automatic consequence of a formal unbounded-operator commutator. -/
def TimeEvolutionApproximationAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∀ time state, Tendsto (fun order => data.timeTaylorSum time order state)
    atTop (nhds (data.evolution time state))

def EvolutionGroupAt (data : SectorDynamics Probe Generator Space) : Prop :=
  data.evolution 0 = 1 /\ ∀ first second, data.evolution (first + second) =
    data.evolution first * data.evolution second

def NormPreservingEvolutionAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∀ time state, ‖data.evolution time state‖ = ‖state‖

def PreservesPotentialMotionAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∀ time state, data.NormalizedPotentialStateAt state ->
    data.NormalizedPotentialStateAt (data.evolution time state)

def PotentialToVortexEvolutionExistsAt (data : SectorDynamics Probe Generator Space) : Prop :=
  ∃ time state, data.NormalizedPotentialStateAt state /\
    data.evolution time state ∉ data.potentialSector

theorem the_curl_commutator_closure_preserves_the_actual_joint_kernel
    (data : SectorDynamics Probe Generator Space) (closure : data.CurlCommutatorClosureAt)
    (generator : Generator) (state : Space) (zero : state ∈ data.potentialSector) :
    data.fieldOperator generator state ∈ data.potentialSector := by
  intro probe
  obtain ⟨approximation, relation⟩ := closure probe generator
  have zeroCurl : ∀ probe, data.vorticity probe state = 0 := zero
  have killed (order : Nat) : (approximation order).eval data.vorticity state = 0 := by
    simp [RightCurlCombination.eval, LinearMap.sum_apply, Module.End.mul_apply, zeroCurl]
  have weakZero (bra : Space) :
      inner Complex bra (commutator (data.vorticity probe) (data.fieldOperator generator) state) = 0 := by
    have constant : Tendsto
        (fun order => inner Complex bra ((approximation order).eval data.vorticity state))
        atTop (nhds (0 : Complex)) := by
      simpa only [killed, inner_zero_right] using (tendsto_const_nhds (x := (0 : Complex)))
    exact tendsto_nhds_unique (relation bra state) constant
  have acting := inner_self_eq_zero.mp
    (weakZero (commutator (data.vorticity probe) (data.fieldOperator generator) state))
  simpa [commutator, Module.End.mul_apply, zeroCurl] using acting

theorem field_polynomials_preserve_the_same_zero_vorticity_sector
    (data : SectorDynamics Probe Generator Space) (closure : data.CurlCommutatorClosureAt)
    (polynomial : FieldPolynomial Generator) (state : Space) (zero : state ∈ data.potentialSector) :
    polynomial.eval data.fieldOperator state ∈ data.potentialSector := by
  induction polynomial generalizing state with
  | scalar value =>
      change value • state ∈ data.potentialSector
      exact data.potentialSector.smul_mem value zero
  | field generator =>
      exact data.the_curl_commutator_closure_preserves_the_actual_joint_kernel closure generator state zero
  | add first second firstPreserves secondPreserves =>
      exact data.potentialSector.add_mem (firstPreserves state zero) (secondPreserves state zero)
  | mul first second firstPreserves secondPreserves =>
      exact firstPreserves (second.eval data.fieldOperator state) (secondPreserves state zero)

theorem closure_and_actual_hamiltonian_limits_preserve_zero_vorticity
    (data : SectorDynamics Probe Generator Space) (closure : data.CurlCommutatorClosureAt)
    (closed : data.ClosedPotentialSectorAt) (approximation : data.HamiltonianApproximationAt)
    (state : Space) (zero : state ∈ data.potentialSector) :
    data.hamiltonian state ∈ data.potentialSector := by
  apply closed.mem_of_tendsto (approximation state)
  exact Filter.Eventually.of_forall fun order =>
    data.field_polynomials_preserve_the_same_zero_vorticity_sector closure _ state zero

theorem hamiltonian_powers_preserve_the_actual_potential_sector
    (data : SectorDynamics Probe Generator Space)
    (preserves : ∀ state, state ∈ data.potentialSector -> data.hamiltonian state ∈ data.potentialSector)
    (order : Nat) (state : Space) (zero : state ∈ data.potentialSector) :
    (data.hamiltonian ^ order) state ∈ data.potentialSector := by
  induction order with
  | zero => simpa using zero
  | succ order hypothesis =>
      simpa [pow_succ', Module.End.mul_apply] using preserves _ hypothesis

theorem the_schrodinger_partial_sums_preserve_the_actual_potential_sector
    (data : SectorDynamics Probe Generator Space)
    (preserves : ∀ state, state ∈ data.potentialSector -> data.hamiltonian state ∈ data.potentialSector)
    (time : Real) (order : Nat) (state : Space) (zero : state ∈ data.potentialSector) :
    data.timeTaylorSum time order state ∈ data.potentialSector := by
  apply data.potentialSector.sum_mem
  intro index _member
  exact data.potentialSector.smul_mem _
    (data.hamiltonian_powers_preserve_the_actual_potential_sector preserves index state zero)

theorem actual_hamiltonian_and_propagator_limits_derive_potential_motion_conservation
    (data : SectorDynamics Probe Generator Space) (closure : data.CurlCommutatorClosureAt)
    (closed : data.ClosedPotentialSectorAt) (hamiltonian : data.HamiltonianApproximationAt)
    (propagator : data.TimeEvolutionApproximationAt) (normalization : data.NormPreservingEvolutionAt) :
    data.PreservesPotentialMotionAt := by
  intro time state potential
  refine ⟨(normalization time state).trans potential.1, ?_⟩
  apply closed.mem_of_tendsto (propagator time state)
  exact Filter.Eventually.of_forall fun order =>
    data.the_schrodinger_partial_sums_preserve_the_actual_potential_sector
      (data.closure_and_actual_hamiltonian_limits_preserve_zero_vorticity closure closed hamiltonian)
      time order state potential.2

theorem conservation_excludes_an_actual_potential_to_vortex_time_evolution
    (data : SectorDynamics Probe Generator Space) (conserved : data.PreservesPotentialMotionAt) :
    ¬data.PotentialToVortexEvolutionExistsAt := by
  rintro ⟨time, state, potential, vortex⟩
  exact vortex (conserved time state potential).2

theorem the_hamiltonian_commutator_annihilates_each_actual_potential_state
    (data : SectorDynamics Probe Generator Space)
    (preserves : ∀ state, state ∈ data.potentialSector -> data.hamiltonian state ∈ data.potentialSector)
    (probe : Probe) (state : Space) (zero : state ∈ data.potentialSector) :
    commutator (data.vorticity probe) data.hamiltonian state = 0 := by
  have current := preserves state zero probe
  have initial := zero probe
  simp [commutator, Module.End.mul_apply, current, initial]

theorem a_normalized_potential_state_is_a_nonzero_vector
    (data : SectorDynamics Probe Generator Space) (state : Space)
    (potential : data.NormalizedPotentialStateAt state) : state ≠ 0 := by
  intro zero
  have norm := potential.1
  rw [zero, norm_zero] at norm
  norm_num at norm

/-- The short source does not specify a mathematical state domain for its
"arbitrarily small" assertion. The reading is explicit, never silently
strengthened from stationary sectors to every normalized superposition. -/
inductive VorticityStateScope where
  | normalizedStates
  | stationaryEigenstates
  | pureMotionSectors
deriving DecidableEq, Repr

def StateInScopeAt (data : SectorDynamics Probe Generator Space)
    (scope : VorticityStateScope) (state : Space) : Prop :=
  match scope with
  | .normalizedStates => ‖state‖ = 1
  | .stationaryEigenstates => ∃ energy, data.StationaryAt energy state
  | .pureMotionSectors => ‖state‖ = 1 /\
      (state ∈ data.potentialSector ∨ state ∈ data.potentialSectorᗮ)

def UniformlySmallVorticityAt (data : SectorDynamics Probe Generator Space)
    (probeSize : Probe -> Real) (bound : Real) (state : Space) : Prop :=
  ∀ probe, probeSize probe ≤ 1 -> ‖data.vorticity probe state‖ < bound

def SeparatedVorticityStatesAt (data : SectorDynamics Probe Generator Space)
    (scope : VorticityStateScope) (probeSize : Probe -> Real) : Prop :=
  ∃ bound, 0 < bound /\ ∀ state, data.StateInScopeAt scope state ->
    state ∉ data.potentialSector -> ¬data.UniformlySmallVorticityAt probeSize bound state

def ArbitrarilyWeakVortexStatesAt (data : SectorDynamics Probe Generator Space)
    (scope : VorticityStateScope) (probeSize : Probe -> Real) : Prop :=
  ∀ bound, 0 < bound -> ∃ state, data.StateInScopeAt scope state /\
    state ∉ data.potentialSector /\ data.UniformlySmallVorticityAt probeSize bound state

theorem a_selected_vorticity_separation_excludes_arbitrarily_weak_states_in_that_scope
    (data : SectorDynamics Probe Generator Space) (scope : VorticityStateScope)
    (probeSize : Probe -> Real) (separation : data.SeparatedVorticityStatesAt scope probeSize) :
    ¬data.ArbitrarilyWeakVortexStatesAt scope probeSize := by
  intro weak
  obtain ⟨bound, positive, excludes⟩ := separation
  obtain ⟨state, inScope, vortex, small⟩ := weak bound positive
  exact excludes state inScope vortex small

end SectorDynamics

structure SectorLevels {Probe Generator Space : Type*}
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space]
    (dynamics : SectorDynamics Probe Generator Space) where
  potentialState : Space
  vortexState : Space
  potentialEnergy : Real
  vortexEnergy : Real

namespace SectorLevels

variable {Probe Generator Space : Type*}
  [NormedAddCommGroup Space] [InnerProductSpace Complex Space]
  {dynamics : SectorDynamics Probe Generator Space}

def ActualLowestStationaryLevelsAt (levels : SectorLevels dynamics) : Prop :=
  dynamics.NormalizedPotentialStateAt levels.potentialState /\
    dynamics.StationaryAt levels.potentialEnergy levels.potentialState /\
    dynamics.VortexStateAt levels.vortexState /\
    dynamics.StationaryAt levels.vortexEnergy levels.vortexState /\
    (∀ energy state, dynamics.StationaryAt energy state -> state ∈ dynamics.potentialSector ->
      levels.potentialEnergy ≤ energy) /\
    (∀ energy state, dynamics.StationaryAt energy state -> state ∉ dynamics.potentialSector ->
      levels.vortexEnergy ≤ energy)

/-- Energy minima in the two pure sectors, not just an ordering assigned to
two numbers or a lower bound over a possibly incomplete list of eigenstates. -/
def ActualSectorGroundStatesAt (levels : SectorLevels dynamics) : Prop :=
  levels.ActualLowestStationaryLevelsAt /\
    levels.vortexState ∈ dynamics.potentialSectorᗮ /\
    (∀ state, dynamics.NormalizedPotentialStateAt state ->
      levels.potentialEnergy ≤ (inner Complex state (dynamics.hamiltonian state)).re) /\
    (∀ state, ‖state‖ = 1 -> state ∈ dynamics.potentialSectorᗮ ->
      levels.vortexEnergy ≤ (inner Complex state (dynamics.hamiltonian state)).re)

def NonzeroEnergyIntervalAt (levels : SectorLevels dynamics) : Prop :=
  levels.potentialEnergy ≠ levels.vortexEnergy

def PotentialLevelBelowVortexAt (levels : SectorLevels dynamics) : Prop :=
  levels.potentialEnergy < levels.vortexEnergy

def excitationGap (levels : SectorLevels dynamics) : Real :=
  levels.vortexEnergy - levels.potentialEnergy

theorem the_ordering_supposition_fixes_the_sign_of_the_actual_sector_gap
    (levels : SectorLevels dynamics) (ordering : levels.PotentialLevelBelowVortexAt) :
    0 < levels.excitationGap := sub_pos.mpr ordering

theorem actual_lowest_levels_include_nonzero_stationary_states_in_both_sectors
    (levels : SectorLevels dynamics) (realized : levels.ActualLowestStationaryLevelsAt) :
    levels.potentialState ≠ 0 /\ levels.vortexState ≠ 0 /\
      dynamics.hamiltonian levels.potentialState = (levels.potentialEnergy : Complex) • levels.potentialState /\
      dynamics.hamiltonian levels.vortexState = (levels.vortexEnergy : Complex) • levels.vortexState := by
  refine ⟨dynamics.a_normalized_potential_state_is_a_nonzero_vector _ realized.1, ?_,
    realized.2.1.2, realized.2.2.2.1.2⟩
  intro zero
  have normalized := realized.2.2.1.1
  rw [zero, norm_zero] at normalized
  norm_num at normalized

end SectorLevels

abbrev CurlProbe := SpatialTest × Fin 3 × Fin 3

inductive HydrodynamicGenerator where
  | density : SpatialTest -> HydrodynamicGenerator
  | velocity : Fin 3 -> SpatialTest -> HydrodynamicGenerator

inductive MotionSector where
  | potential
  | vortex
deriving DecidableEq, Repr

/-- All microscopic and spectral data belong to one liquid description.
No field asserts commutation, sector preservation, or a spectral conclusion. -/
structure MicroscopicLiquidData (Space : Type uSpace)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  particles : ParticleOperatorData Space
  velocity : VelocityReconstruction particles
  hamiltonian : Module.End Complex Space
  hamiltonianApproximation : Nat -> FieldPolynomial HydrodynamicGenerator
  evolution : Real -> Module.End Complex Space
  potentialState : Space
  vortexState : Space
  potentialEnergy : Real
  vortexEnergy : Real
  vorticityStateScope : SectorDynamics.VorticityStateScope

namespace MicroscopicLiquidData

variable {Space : Type uSpace} [NormedAddCommGroup Space] [InnerProductSpace Complex Space]

def dynamics (data : MicroscopicLiquidData Space) : SectorDynamics CurlProbe HydrodynamicGenerator Space where
  hbar := data.particles.hbar
  vorticity := fun probe => data.velocity.vorticity probe.1 probe.2.1 probe.2.2
  fieldOperator
    | .density test => data.particles.density test
    | .velocity axis test => data.velocity.velocity axis test
  hamiltonian := data.hamiltonian
  hamiltonianApproximation := data.hamiltonianApproximation
  evolution := data.evolution

def levels (data : MicroscopicLiquidData Space) : SectorLevels data.dynamics where
  potentialState := data.potentialState
  vortexState := data.vortexState
  potentialEnergy := data.potentialEnergy
  vortexEnergy := data.vortexEnergy

/-- A fixed test normalization is needed; allowing arbitrary rescalings of a
probe would turn "small everywhere" into a spurious zero-operator requirement. -/
def probeSize (probe : CurlProbe) : Real := ∫ point, |probe.1 point|

def OperatorCalculationAt (data : MicroscopicLiquidData Space) : Prop :=
  data.particles.CanonicalProductRuleAt /\ data.velocity.PrintedEqualTimeAlgebraAt /\
    VelocityReconstruction.CurlPairingIdentityAt /\ data.dynamics.CurlCommutatorClosureAt

/-- Sufficient mathematical implementation conditions. Landau's short paper
does not prove a common core, these limits, or a joint representation. -/
def HamiltonianImplementationAt (data : MicroscopicLiquidData Space) : Prop :=
  data.hamiltonian.IsSymmetric /\ data.dynamics.ClosedPotentialSectorAt /\
    data.dynamics.HamiltonianApproximationAt /\ data.dynamics.TimeEvolutionApproximationAt /\
      data.dynamics.EvolutionGroupAt /\ data.dynamics.NormPreservingEvolutionAt

/-- This is the exact additional inference claimed in the source, not a
theorem following from abstract sector separation. -/
def EnergySeparationInferenceAt (data : MicroscopicLiquidData Space) : Prop :=
  data.levels.ActualSectorGroundStatesAt ->
    data.dynamics.SeparatedVorticityStatesAt data.vorticityStateScope probeSize ->
      data.levels.NonzeroEnergyIntervalAt

/-- State existence and vorticity separation remain explicit spectral
inputs. The source's further energy-separation inference is an open input. -/
def SpectralSectorInputsAt (data : MicroscopicLiquidData Space) : Prop :=
  data.levels.ActualSectorGroundStatesAt /\
    data.dynamics.SeparatedVorticityStatesAt data.vorticityStateScope probeSize /\
      data.EnergySeparationInferenceAt

theorem the_source_energy_interval_step_consumes_its_explicit_extra_inference
    (data : MicroscopicLiquidData Space) (spectral : data.SpectralSectorInputsAt) :
    data.levels.NonzeroEnergyIntervalAt :=
  spectral.2.2 spectral.1 spectral.2.1

def ZeroVorticityHamiltonianCommutationAt (data : MicroscopicLiquidData Space) : Prop :=
  ∀ probe state, state ∈ data.dynamics.potentialSector ->
    commutator (data.dynamics.vorticity probe) data.hamiltonian state = 0

def DensityCurlCommutationAt (data : MicroscopicLiquidData Space) : Prop :=
  ∀ (probe : CurlProbe) (densityTest : SpatialTest),
    commutator (data.dynamics.vorticity probe) (data.particles.density densityTest) = 0

def OperatorConsequencesAt (data : MicroscopicLiquidData Space) : Prop :=
  (∀ particle axis test,
    commutator (data.particles.momentum particle axis) (data.particles.localization particle test) =
      ((data.particles.hbar : Complex) / Complex.I) •
        data.particles.localization particle (spatialDerivative axis test)) /\
    data.DensityCurlCommutationAt /\ data.ZeroVorticityHamiltonianCommutationAt /\
      data.dynamics.PreservesPotentialMotionAt /\
        ¬data.dynamics.PotentialToVortexEvolutionExistsAt

theorem the_microscopic_curl_is_built_from_the_same_velocity_distribution
    (data : MicroscopicLiquidData Space) (probe : CurlProbe) :
    data.dynamics.vorticity probe =
      data.velocity.velocity probe.2.1 (spatialDerivative probe.2.2 probe.1) -
        data.velocity.velocity probe.2.2 (spatialDerivative probe.2.1 probe.1) := rfl

theorem the_hamiltonian_generators_are_the_same_particle_density_and_velocity
    (data : MicroscopicLiquidData Space) (test : SpatialTest) (axis : Fin 3) :
    data.dynamics.fieldOperator (.density test) = data.particles.density test /\
      data.dynamics.fieldOperator (.velocity axis test) = data.velocity.velocity axis test :=
  ⟨rfl, rfl⟩

theorem explicit_operator_and_domain_inputs_derive_potential_motion_conservation
    (data : MicroscopicLiquidData Space)
    (calculation : data.OperatorCalculationAt) (implementation : data.HamiltonianImplementationAt) :
    data.OperatorConsequencesAt := by
  rcases calculation with ⟨productRule, printedAlgebra, pairing, closure⟩
  rcases implementation with ⟨_symmetric, closed, hamiltonianLimit, evolutionLimit, _group, normalization⟩
  have preservesH :=
    data.dynamics.closure_and_actual_hamiltonian_limits_preserve_zero_vorticity
      closure closed hamiltonianLimit
  have conserved :=
    data.dynamics.actual_hamiltonian_and_propagator_limits_derive_potential_motion_conservation
      closure closed hamiltonianLimit evolutionLimit normalization
  refine ⟨data.particles.canonical_differentiation_derives_the_actual_momentum_localization_commutator
    productRule, ?_, ?_, conserved,
    data.dynamics.conservation_excludes_an_actual_potential_to_vortex_time_evolution conserved⟩
  · intro probe densityTest
    exact data.velocity.the_velocity_density_algebra_derives_density_curl_commutation
      printedAlgebra.2.1 pairing probe.1 densityTest probe.2.1 probe.2.2
  · intro probe state potential
    exact data.dynamics.the_hamiltonian_commutator_annihilates_each_actual_potential_state
      preservesH probe state potential

theorem spectral_separation_excludes_weak_vorticity_only_in_the_selected_state_domain
    (data : MicroscopicLiquidData Space) (spectral : data.SpectralSectorInputsAt) :
    ¬data.dynamics.ArbitrarilyWeakVortexStatesAt data.vorticityStateScope probeSize :=
  data.dynamics.a_selected_vorticity_separation_excludes_arbitrarily_weak_states_in_that_scope
    data.vorticityStateScope probeSize spectral.2.1

theorem actual_sector_ground_states_inhabit_the_selected_vorticity_state_domain
    (data : MicroscopicLiquidData Space) (spectral : data.SpectralSectorInputsAt) :
    data.dynamics.StateInScopeAt data.vorticityStateScope data.potentialState /\
      data.dynamics.StateInScopeAt data.vorticityStateScope data.vortexState := by
  have ground := spectral.1.1
  cases scope : data.vorticityStateScope with
  | normalizedStates => exact ⟨ground.1.1, ground.2.2.1.1⟩
  | stationaryEigenstates => exact ⟨⟨data.potentialEnergy, ground.2.1⟩,
      ⟨data.vortexEnergy, ground.2.2.2.1⟩⟩
  | pureMotionSectors => exact ⟨⟨ground.1.1, Or.inl ground.1.2⟩,
      ⟨ground.2.2.1.1, Or.inr spectral.1.2.1⟩⟩

end MicroscopicLiquidData

namespace FiniteDiagonalModel

variable {Index : Type*} [Fintype Index]

abbrev State (Index : Type*) [Fintype Index] := EuclideanSpace Complex Index

def diagonal (weight : Index -> Complex) : Module.End Complex (State Index) where
  toFun state := WithLp.toLp 2 (fun index => weight index * state index)
  map_add' first second := by
    apply PiLp.ext
    intro index
    exact mul_add _ _ _
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    change weight index * (scalar * state index) = scalar * (weight index * state index)
    ring

@[simp]
theorem diagonal_coordinate (weight : Index -> Complex) (state : State Index) (index : Index) :
    diagonal weight state index = weight index * state index := rfl

def ket [DecidableEq Index] (index : Index) : State Index := EuclideanSpace.single index 1

theorem each_basis_ket_is_an_actual_normalized_state [DecidableEq Index] (index : Index) : ‖ket index‖ = 1 := by
  simp [ket]

theorem the_diagonal_operator_has_its_actual_basis_eigenvectors [DecidableEq Index] (weight : Index -> Complex) (index : Index) :
    diagonal weight (ket index) = weight index • ket index := by
  apply PiLp.ext
  intro coordinate
  by_cases same : coordinate = index
  · subst coordinate
    simp [ket, diagonal]
  · simp [ket, diagonal, EuclideanSpace.single_apply, same]

theorem diagonal_operators_commute (first second : Index -> Complex) :
    commutator (diagonal first) (diagonal second) = 0 := by
  apply LinearMap.ext
  intro state
  apply PiLp.ext
  intro index
  change first index * (second index * state index) - second index * (first index * state index) = 0
  ring

theorem powers_of_the_actual_diagonal_operator_act_coordinatewise
    (weight : Index -> Complex) (order : Nat) (state : State Index) (index : Index) :
    ((diagonal weight) ^ order) state index = weight index ^ order * state index := by
  induction order with
  | zero => simp
  | succ order hypothesis =>
      simp only [pow_succ', Module.End.mul_apply, diagonal_coordinate, hypothesis]
      ring

def energyOperator (energy : Index -> Real) : Module.End Complex (State Index) :=
  diagonal (fun index => (energy index : Complex))

def phaseEvolution (energy : Index -> Real) (time : Real) : Module.End Complex (State Index) :=
  diagonal (fun index => Complex.exp (-Complex.I * (time : Complex) * (energy index : Complex)))

omit [Fintype Index] in
theorem the_actual_phase_factors_have_unit_norm (energy : Index -> Real) (time : Real) (index : Index) :
    ‖Complex.exp (-Complex.I * (time : Complex) * (energy index : Complex))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem the_actual_phase_evolution_preserves_the_state_norm (energy : Index -> Real) (time : Real)
    (state : State Index) : ‖phaseEvolution energy time state‖ = ‖state‖ := by
  simp only [PiLp.norm_eq_of_L2, phaseEvolution, diagonal_coordinate,
    norm_mul, the_actual_phase_factors_have_unit_norm, one_mul]

theorem the_actual_phase_evolution_has_the_group_law (energy : Index -> Real) :
    phaseEvolution energy 0 = 1 /\ ∀ first second,
      phaseEvolution energy (first + second) = phaseEvolution energy first * phaseEvolution energy second := by
  constructor
  · apply LinearMap.ext
    intro state
    apply PiLp.ext
    intro index
    simp [phaseEvolution]
  · intro first second
    apply LinearMap.ext
    intro state
    apply PiLp.ext
    intro index
    simp only [phaseEvolution, Module.End.mul_apply, diagonal_coordinate]
    rw [Complex.ofReal_add]
    have exponent : -Complex.I * ((first : Complex) + second) * energy index =
        (-Complex.I * first * energy index) + (-Complex.I * second * energy index) := by ring
    rw [exponent, Complex.exp_add]
    ring

def emptyCurlCombination : RightCurlCombination Unit (State Index) where
  count := 0
  probe := Fin.elim0
  coefficient := Fin.elim0

/-- A finite stationary-sector diagnostic, not a representation of the
full local density/velocity commutator algebra of the source liquid. -/
def diagonalDynamics (energy curl : Index -> Real) : SectorDynamics Unit Unit (State Index) where
  hbar := 1
  vorticity := fun _ => diagonal (fun index => (curl index : Complex))
  fieldOperator := fun _ => energyOperator energy
  hamiltonian := energyOperator energy
  hamiltonianApproximation := fun _ => .field ()
  evolution := phaseEvolution energy

theorem the_diagonal_models_have_actual_curl_commutator_closure (energy curl : Index -> Real) :
    (diagonalDynamics energy curl).CurlCommutatorClosureAt := by
  intro probe generator
  refine ⟨fun _ => emptyCurlCombination, ?_⟩
  intro bra ket
  simp [emptyCurlCombination, RightCurlCombination.eval, diagonalDynamics,
    energyOperator, diagonal_operators_commute]

theorem the_diagonal_model_uses_its_actual_hamiltonian (energy curl : Index -> Real) :
    (diagonalDynamics energy curl).HamiltonianApproximationAt := by
  intro state
  exact tendsto_const_nhds

theorem the_actual_finite_zero_vorticity_sector_is_closed (energy curl : Index -> Real) :
    (diagonalDynamics energy curl).ClosedPotentialSectorAt :=
  (diagonalDynamics energy curl).potentialSector.closed_of_finiteDimensional

theorem the_finite_schrodinger_series_converges_to_the_actual_phase_evolution
    (energy curl : Index -> Real) :
    (diagonalDynamics energy curl).TimeEvolutionApproximationAt := by
  intro time state
  have coordinateLimits : ∀ index, Tendsto
      (fun order => ∑ term ∈ Finset.range (order + 1),
        ((-Complex.I * (time : Complex) * (energy index : Complex)) ^ term /
          (Nat.factorial term : Complex)) * state index)
      atTop (nhds (Complex.exp (-Complex.I * (time : Complex) * (energy index : Complex)) * state index)) := by
    intro index
    have series : HasSum
        (fun term => (-Complex.I * (time : Complex) * (energy index : Complex)) ^ term /
          (Nat.factorial term : Complex))
        (Complex.exp (-Complex.I * (time : Complex) * (energy index : Complex))) := by
      simpa only [Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (time : Complex) * (energy index : Complex)))
    simpa only [Function.comp_apply, Finset.sum_mul] using
      (series.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).mul_const (state index)
  have vectors := (PiLp.continuous_toLp 2 (fun _ : Index => Complex)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr coordinateLimits)
  convert vectors using 1
  ext order index
  simp only [SectorDynamics.timeTaylorSum, diagonalDynamics, SectorDynamics.timeTaylorCoefficient,
    energyOperator, Complex.ofReal_one, div_one, Function.comp_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul,
    powers_of_the_actual_diagonal_operator_act_coordinatewise]
  apply Finset.sum_congr rfl
  intro term _member
  rw [mul_pow]
  ring

theorem the_actual_finite_operator_models_preserve_potential_motion (energy curl : Index -> Real) :
    (diagonalDynamics energy curl).PreservesPotentialMotionAt :=
  (diagonalDynamics energy curl).actual_hamiltonian_and_propagator_limits_derive_potential_motion_conservation
    (the_diagonal_models_have_actual_curl_commutator_closure energy curl)
    (the_actual_finite_zero_vorticity_sector_is_closed energy curl)
    (the_diagonal_model_uses_its_actual_hamiltonian energy curl)
    (the_finite_schrodinger_series_converges_to_the_actual_phase_evolution energy curl)
    (the_actual_phase_evolution_preserves_the_state_norm energy)

theorem the_actual_real_diagonal_hamiltonian_is_symmetric (energy : Index -> Real) :
    (energyOperator energy).IsSymmetric := by
  intro first second
  simp only [energyOperator, PiLp.inner_apply, diagonal_coordinate, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro index _member
  ring

theorem the_actual_basis_states_are_stationary [DecidableEq Index]
    (energy curl : Index -> Real) (index : Index) :
    (diagonalDynamics energy curl).StationaryAt (energy index) (ket index) :=
  ⟨each_basis_ket_is_an_actual_normalized_state index,
    the_diagonal_operator_has_its_actual_basis_eigenvectors _ index⟩

theorem an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
    (energy curl : Index -> Real) (value : Real) (state : State Index)
    (stationary : (diagonalDynamics energy curl).StationaryAt value state)
    (index : Index) (nonzero : state index ≠ 0) : energy index = value := by
  have coordinate := congrArg (fun vector : State Index => vector index) stationary.2
  change (energy index : Complex) * state index = (value : Complex) * state index at coordinate
  exact Complex.ofReal_injective (mul_right_cancel₀ nonzero coordinate)

end FiniteDiagonalModel

namespace OperatorCountermodels

open FiniteDiagonalModel

def twoLevelDynamics (potentialEnergy vortexEnergy : Real) :
    SectorDynamics Unit Unit (State (Fin 2)) :=
  diagonalDynamics ![potentialEnergy, vortexEnergy] ![0, 1]

def twoLevelLevels (potentialEnergy vortexEnergy : Real) :
    SectorLevels (twoLevelDynamics potentialEnergy vortexEnergy) where
  potentialState := ket 0
  vortexState := ket 1
  potentialEnergy := potentialEnergy
  vortexEnergy := vortexEnergy

theorem the_two_level_potential_sector_is_the_actual_zero_curl_kernel
    (potentialEnergy vortexEnergy : Real) (state : State (Fin 2)) :
    state ∈ (twoLevelDynamics potentialEnergy vortexEnergy).potentialSector ↔ state 1 = 0 := by
  change (∀ _ : Unit,
    diagonal (fun index => ((![0, 1] : Fin 2 -> Real) index : Complex)) state = 0) ↔ state 1 = 0
  constructor
  · intro zero
    simpa using congrArg (fun vector : State (Fin 2) => vector 1) (zero ())
  · intro zero _probe
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [zero]


theorem a_normalized_two_level_potential_state_has_nonzero_potential_coordinate
    (potentialEnergy vortexEnergy : Real) (state : State (Fin 2))
    (potential : (twoLevelDynamics potentialEnergy vortexEnergy).NormalizedPotentialStateAt state) :
    state 0 ≠ 0 := by
  intro zero
  have vortexZero :=
    (the_two_level_potential_sector_is_the_actual_zero_curl_kernel _ _ state).mp potential.2
  have vectorZero : state = 0 := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [zero, vortexZero]
  exact (twoLevelDynamics potentialEnergy vortexEnergy).a_normalized_potential_state_is_a_nonzero_vector
    state potential vectorZero

theorem the_two_level_ground_states_realize_both_actual_sector_minima
    (potentialEnergy vortexEnergy : Real) :
    (twoLevelLevels potentialEnergy vortexEnergy).ActualLowestStationaryLevelsAt := by
  have potential : (twoLevelDynamics potentialEnergy vortexEnergy).NormalizedPotentialStateAt (ket 0) := by
    refine ⟨each_basis_ket_is_an_actual_normalized_state 0, ?_⟩
    rw [the_two_level_potential_sector_is_the_actual_zero_curl_kernel]
    simp [ket, EuclideanSpace.single_apply]
  have vortex : (twoLevelDynamics potentialEnergy vortexEnergy).VortexStateAt (ket 1) := by
    refine ⟨each_basis_ket_is_an_actual_normalized_state 1, ?_⟩
    rw [the_two_level_potential_sector_is_the_actual_zero_curl_kernel]
    simp [ket]
  refine ⟨potential, the_actual_basis_states_are_stationary _ _ 0,
    vortex, the_actual_basis_states_are_stationary _ _ 1, ?_, ?_⟩
  · intro energy state stationary zero
    have nonzero := a_normalized_two_level_potential_state_has_nonzero_potential_coordinate
      potentialEnergy vortexEnergy state ⟨stationary.1, zero⟩
    exact le_of_eq (an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
      ![potentialEnergy, vortexEnergy] ![0, 1] energy state stationary 0 nonzero)
  · intro energy state stationary nonzero
    have coordinate : state 1 ≠ 0 := by
      simpa only [the_two_level_potential_sector_is_the_actual_zero_curl_kernel] using nonzero
    exact le_of_eq (an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
      ![potentialEnergy, vortexEnergy] ![0, 1] energy state stationary 1 coordinate)

theorem the_two_level_pure_vortex_sector_is_orthogonal_to_potential_motion
    (potentialEnergy vortexEnergy : Real) (state : State (Fin 2)) :
    state ∈ (twoLevelDynamics potentialEnergy vortexEnergy).potentialSectorᗮ ↔ state 0 = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro orthogonal
    have potential : ket 0 ∈ (twoLevelDynamics potentialEnergy vortexEnergy).potentialSector := by
      rw [the_two_level_potential_sector_is_the_actual_zero_curl_kernel]
      simp [ket, EuclideanSpace.single_apply]
    simpa [ket, EuclideanSpace.inner_single_left] using orthogonal (ket 0) potential
  · intro zero vector potential
    have vectorZero :=
      (the_two_level_potential_sector_is_the_actual_zero_curl_kernel _ _ vector).mp potential
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, zero, vectorZero]

theorem the_normalized_two_level_potential_state_has_the_actual_potential_energy
    (potentialEnergy vortexEnergy : Real) (state : State (Fin 2))
    (potential : (twoLevelDynamics potentialEnergy vortexEnergy).NormalizedPotentialStateAt state) :
    (inner Complex state ((twoLevelDynamics potentialEnergy vortexEnergy).hamiltonian state)).re =
      potentialEnergy := by
  have zero :=
    (the_two_level_potential_sector_is_the_actual_zero_curl_kernel _ _ state).mp potential.2
  have eigenstate : (twoLevelDynamics potentialEnergy vortexEnergy).hamiltonian state =
      (potentialEnergy : Complex) • state := by
    apply PiLp.ext
    intro index
    change ((![potentialEnergy, vortexEnergy] : Fin 2 -> Real) index : Complex) * state index =
      (potentialEnergy : Complex) * state index
    fin_cases index <;> simp [zero]
  rw [eigenstate, inner_smul_right, inner_self_eq_one_of_norm_eq_one potential.1]
  simp

theorem the_normalized_two_level_vortex_state_has_the_actual_vortex_energy
    (potentialEnergy vortexEnergy : Real) (state : State (Fin 2))
    (normalized : ‖state‖ = 1)
    (vortex : state ∈ (twoLevelDynamics potentialEnergy vortexEnergy).potentialSectorᗮ) :
    (inner Complex state ((twoLevelDynamics potentialEnergy vortexEnergy).hamiltonian state)).re =
      vortexEnergy := by
  have zero :=
    (the_two_level_pure_vortex_sector_is_orthogonal_to_potential_motion _ _ state).mp vortex
  have eigenstate : (twoLevelDynamics potentialEnergy vortexEnergy).hamiltonian state =
      (vortexEnergy : Complex) • state := by
    apply PiLp.ext
    intro index
    change ((![potentialEnergy, vortexEnergy] : Fin 2 -> Real) index : Complex) * state index =
      (vortexEnergy : Complex) * state index
    fin_cases index <;> simp [zero]
  rw [eigenstate, inner_smul_right, inner_self_eq_one_of_norm_eq_one normalized]
  simp

theorem the_two_level_minima_bound_all_normalized_states_in_each_pure_sector
    (potentialEnergy vortexEnergy : Real) :
    (twoLevelLevels potentialEnergy vortexEnergy).ActualSectorGroundStatesAt := by
  refine ⟨the_two_level_ground_states_realize_both_actual_sector_minima _ _, ?_, ?_, ?_⟩
  · rw [the_two_level_pure_vortex_sector_is_orthogonal_to_potential_motion]
    simp [twoLevelLevels, ket, EuclideanSpace.single_apply]
  · intro state potential
    exact le_of_eq (the_normalized_two_level_potential_state_has_the_actual_potential_energy
      potentialEnergy vortexEnergy state potential).symm
  · intro state normalized vortex
    exact le_of_eq (the_normalized_two_level_vortex_state_has_the_actual_vortex_energy
      potentialEnergy vortexEnergy state normalized vortex).symm

def ConservedStationarySectorModelAt {Probe Generator Space : Type*}
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space]
    {dynamics : SectorDynamics Probe Generator Space} (levels : SectorLevels dynamics) : Prop :=
  dynamics.hamiltonian.IsSymmetric /\ levels.ActualSectorGroundStatesAt /\
    dynamics.CurlCommutatorClosureAt /\ dynamics.PreservesPotentialMotionAt /\
      dynamics.EvolutionGroupAt /\ dynamics.NormPreservingEvolutionAt

theorem the_two_level_models_have_actual_conservation_and_stationary_sectors
    (potentialEnergy vortexEnergy : Real) :
    ConservedStationarySectorModelAt (twoLevelLevels potentialEnergy vortexEnergy) :=
  ⟨the_actual_real_diagonal_hamiltonian_is_symmetric _,
    the_two_level_minima_bound_all_normalized_states_in_each_pure_sector _ _,
    the_diagonal_models_have_actual_curl_commutator_closure _ _,
    the_actual_finite_operator_models_preserve_potential_motion _ _,
    the_actual_phase_evolution_has_the_group_law _,
    the_actual_phase_evolution_preserves_the_state_norm _⟩

/-- These are countermodels to isolated inferences, not finite-dimensional
representations of Landau's distributional equal-time algebra. -/
def reversedSectorLevels := twoLevelLevels 2 0

def coincidentSectorLevels := twoLevelLevels 0 0

theorem a_nonzero_interval_does_not_select_the_potential_level_as_lower :
    ConservedStationarySectorModelAt reversedSectorLevels /\
      reversedSectorLevels.NonzeroEnergyIntervalAt /\
        ¬reversedSectorLevels.PotentialLevelBelowVortexAt := by
  refine ⟨the_two_level_models_have_actual_conservation_and_stationary_sectors 2 0, ?_, ?_⟩ <;>
    norm_num [reversedSectorLevels, twoLevelLevels, SectorLevels.NonzeroEnergyIntervalAt,
      SectorLevels.PotentialLevelBelowVortexAt]

theorem actual_conservation_and_both_stationary_sectors_do_not_supply_an_energy_interval :
    ConservedStationarySectorModelAt coincidentSectorLevels /\
      ¬coincidentSectorLevels.NonzeroEnergyIntervalAt := by
  refine ⟨the_two_level_models_have_actual_conservation_and_stationary_sectors 0 0, ?_⟩
  simp [coincidentSectorLevels, twoLevelLevels, SectorLevels.NonzeroEnergyIntervalAt]

def emptyPotentialDynamics : SectorDynamics Unit Unit (State (Fin 1)) :=
  diagonalDynamics (fun _ => 0) (fun _ => 1)

theorem actual_commutation_and_conservation_do_not_supply_a_potential_state :
    emptyPotentialDynamics.CurlCommutatorClosureAt /\
      emptyPotentialDynamics.PreservesPotentialMotionAt /\
        emptyPotentialDynamics.StationaryAt 0 (ket 0) /\
        ¬∃ state, emptyPotentialDynamics.NormalizedPotentialStateAt state := by
  refine ⟨the_diagonal_models_have_actual_curl_commutator_closure _ _,
    the_actual_finite_operator_models_preserve_potential_motion _ _,
    the_actual_basis_states_are_stationary _ _ 0, ?_⟩
  rintro ⟨state, potential⟩
  have zero : state = 0 := by
    have annihilated := potential.2 ()
    apply PiLp.ext
    intro index
    simpa [emptyPotentialDynamics, diagonalDynamics] using
      congrArg (fun vector : State (Fin 1) => vector index) annihilated
  exact emptyPotentialDynamics.a_normalized_potential_state_is_a_nonzero_vector state potential zero

theorem commutation_with_the_hamiltonian_does_not_imply_zero_vorticity :
    (twoLevelDynamics 0 1).StationaryAt 1 (ket 1) /\
      commutator ((twoLevelDynamics 0 1).vorticity ()) (twoLevelDynamics 0 1).hamiltonian = 0 /\
        ket 1 ∉ (twoLevelDynamics 0 1).potentialSector := by
  refine ⟨the_actual_basis_states_are_stationary _ _ 1, diagonal_operators_commute _ _, ?_⟩
  rw [the_two_level_potential_sector_is_the_actual_zero_curl_kernel]
  simp [ket]

def balancedCurlDynamics : SectorDynamics Unit Unit (State (Fin 3)) :=
  diagonalDynamics ![0, 1, 1] ![0, 16, -9]

def balancedCurlState : State (Fin 3) := WithLp.toLp 2 ![0, 3 / 5, 4 / 5]

theorem the_balanced_curl_state_is_normalized_and_stationary :
    balancedCurlDynamics.StationaryAt 1 balancedCurlState := by
  constructor
  · norm_num [balancedCurlState, PiLp.norm_eq_of_L2, Fin.sum_univ_succ, norm_div]
    change ‖(0 : Complex)‖ ^ 2 + 1 = 1
    norm_num
  · apply PiLp.ext
    intro index
    fin_cases index <;> norm_num [balancedCurlDynamics, diagonalDynamics, energyOperator, balancedCurlState]

theorem a_zero_vorticity_expectation_does_not_put_the_state_in_the_potential_sector :
    balancedCurlDynamics.StationaryAt 1 balancedCurlState /\
      inner Complex balancedCurlState (balancedCurlDynamics.vorticity () balancedCurlState) = 0 /\
        balancedCurlState ∉ balancedCurlDynamics.potentialSector := by
  refine ⟨the_balanced_curl_state_is_normalized_and_stationary, ?_, ?_⟩
  · norm_num [balancedCurlDynamics, diagonalDynamics, balancedCurlState,
      PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ, map_div, map_ofNat]
  · intro zero
    have coordinate := congrArg (fun vector : State (Fin 3) => vector 1) (zero ())
    norm_num [balancedCurlDynamics, diagonalDynamics, balancedCurlState] at coordinate

theorem every_stationary_vortex_state_in_the_distinct_two_level_model_has_unit_curl
    (state : State (Fin 2)) (energy : Real)
    (stationary : (twoLevelDynamics 0 1).StationaryAt energy state)
    (vortex : state ∉ (twoLevelDynamics 0 1).potentialSector) :
    ‖(twoLevelDynamics 0 1).vorticity () state‖ = 1 := by
  have vortexCoordinate : state 1 ≠ 0 := by
    simpa only [the_two_level_potential_sector_is_the_actual_zero_curl_kernel] using vortex
  have energyOne : energy = 1 := (an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
    ![0, 1] ![0, 1] energy state stationary 1 vortexCoordinate).symm
  have potentialCoordinate := congrArg (fun vector : State (Fin 2) => vector 0) stationary.2
  have zero : state 0 = 0 := by
    simpa [twoLevelDynamics, diagonalDynamics, energyOperator, energyOne] using potentialCoordinate.symm
  have same : (twoLevelDynamics 0 1).vorticity () state = state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [twoLevelDynamics, diagonalDynamics, zero]
  rw [same, stationary.1]

theorem the_two_level_stationary_vortex_sector_has_an_actual_vorticity_separation :
    (twoLevelDynamics 0 1).SeparatedVorticityStatesAt .stationaryEigenstates (fun _ => 1) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rintro state ⟨energy, stationary⟩ vortex small
  have bound := small () (le_refl 1)
  rw [every_stationary_vortex_state_in_the_distinct_two_level_model_has_unit_curl
    state energy stationary vortex] at bound
  exact (lt_irrefl 1) bound

def weakCurlState (amplitude : Real) : State (Fin 2) :=
  WithLp.toLp 2 ![((1 - amplitude ^ 2) / (1 + amplitude ^ 2) : Real),
    (2 * amplitude / (1 + amplitude ^ 2) : Real)]

theorem the_weak_curl_superpositions_are_actual_normalized_vectors (amplitude : Real) :
    ‖weakCurlState amplitude‖ = 1 := by
  have denominator : (1 + amplitude ^ 2) ≠ 0 := by positivity
  have identity : ((1 - amplitude ^ 2) / (1 + amplitude ^ 2)) ^ 2 +
      (2 * amplitude / (1 + amplitude ^ 2)) ^ 2 = 1 := by
    field_simp
    ring
  have squared := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => Complex) (weakCurlState amplitude)
  rw [Fin.sum_univ_two] at squared
  change ‖weakCurlState amplitude‖ ^ 2 =
    ‖(((1 - amplitude ^ 2) / (1 + amplitude ^ 2) : Real) : Complex)‖ ^ 2 +
      ‖((2 * amplitude / (1 + amplitude ^ 2) : Real) : Complex)‖ ^ 2 at squared
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, identity] at squared
  nlinarith [norm_nonneg (weakCurlState amplitude)]

theorem the_weak_curl_superpositions_have_their_actual_vortex_amplitude
    (amplitude : Real) :
    (twoLevelDynamics 0 1).vorticity () (weakCurlState amplitude) =
      ((2 * amplitude / (1 + amplitude ^ 2) : Real) : Complex) • ket 1 := by
  apply PiLp.ext
  intro index
  fin_cases index <;> simp [twoLevelDynamics, diagonalDynamics, weakCurlState,
    ket, EuclideanSpace.single_apply]

theorem the_actual_weak_curl_superposition_is_not_stationary
    (amplitude : Real) (positive : 0 < amplitude) (small : amplitude < 1) :
    ¬(twoLevelDynamics 0 1).StateInScopeAt .stationaryEigenstates (weakCurlState amplitude) := by
  rintro ⟨energy, stationary⟩
  have denominator : 0 < 1 + amplitude ^ 2 := by positivity
  have firstPositive : 0 < (1 - amplitude ^ 2) / (1 + amplitude ^ 2) := by
    apply div_pos _ denominator
    nlinarith
  have secondPositive : 0 < 2 * amplitude / (1 + amplitude ^ 2) := by positivity
  have first : weakCurlState amplitude 0 ≠ 0 := by
    change (((1 - amplitude ^ 2) / (1 + amplitude ^ 2) : Real) : Complex) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt firstPositive)
  have second : weakCurlState amplitude 1 ≠ 0 := by
    change ((2 * amplitude / (1 + amplitude ^ 2) : Real) : Complex) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt secondPositive)
  have firstEnergy := an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
    ![0, 1] ![0, 1] energy _ stationary 0 first
  have secondEnergy := an_actual_nonzero_eigenstate_coordinate_fixes_the_energy
    ![0, 1] ![0, 1] energy _ stationary 1 second
  norm_num at firstEnergy secondEnergy
  linarith

theorem the_same_two_level_model_has_arbitrarily_weak_normalized_vortex_superpositions :
    (twoLevelDynamics 0 1).ArbitrarilyWeakVortexStatesAt .normalizedStates (fun _ => 1) := by
  intro bound positiveBound
  let amplitude := min (bound / 4) (1 / 4)
  have positive : 0 < amplitude := lt_min (by positivity) (by norm_num)
  have atMostBound : amplitude ≤ bound / 4 := min_le_left _ _
  have denominator : 1 ≤ 1 + amplitude ^ 2 := by nlinarith [sq_nonneg amplitude]
  have componentPositive : 0 < 2 * amplitude / (1 + amplitude ^ 2) := by positivity
  have componentBound : 2 * amplitude / (1 + amplitude ^ 2) < bound := by
    calc
      2 * amplitude / (1 + amplitude ^ 2) ≤ 2 * amplitude := div_le_self (by positivity) denominator
      _ < bound := by linarith
  refine ⟨weakCurlState amplitude, the_weak_curl_superpositions_are_actual_normalized_vectors amplitude, ?_, ?_⟩
  · rw [the_two_level_potential_sector_is_the_actual_zero_curl_kernel]
    change ((2 * amplitude / (1 + amplitude ^ 2) : Real) : Complex) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt componentPositive)
  · intro probe _normalized
    cases probe
    rw [the_weak_curl_superpositions_have_their_actual_vortex_amplitude, norm_smul,
      each_basis_ket_is_an_actual_normalized_state, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos componentPositive]
    exact componentBound

theorem stationary_vorticity_separation_does_not_exclude_arbitrary_quantum_superpositions :
    ConservedStationarySectorModelAt (twoLevelLevels 0 1) /\
      (twoLevelDynamics 0 1).SeparatedVorticityStatesAt .stationaryEigenstates (fun _ => 1) /\
        ¬(twoLevelDynamics 0 1).SeparatedVorticityStatesAt .normalizedStates (fun _ => 1) := by
  refine ⟨the_two_level_models_have_actual_conservation_and_stationary_sectors 0 1,
    the_two_level_stationary_vortex_sector_has_an_actual_vorticity_separation, ?_⟩
  intro separation
  exact (twoLevelDynamics 0 1).a_selected_vorticity_separation_excludes_arbitrarily_weak_states_in_that_scope
    .normalizedStates (fun _ => 1) separation
      the_same_two_level_model_has_arbitrarily_weak_normalized_vortex_superpositions

theorem the_two_level_pure_motion_sectors_have_actual_vorticity_separation
    (potentialEnergy vortexEnergy : Real) :
    (twoLevelDynamics potentialEnergy vortexEnergy).SeparatedVorticityStatesAt .pureMotionSectors (fun _ => 1) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rintro state ⟨normalized, pure⟩ nonzero small
  have orthogonal := pure.resolve_left nonzero
  have zero := (the_two_level_pure_vortex_sector_is_orthogonal_to_potential_motion
    potentialEnergy vortexEnergy state).mp orthogonal
  have same : (twoLevelDynamics potentialEnergy vortexEnergy).vorticity () state = state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [twoLevelDynamics, diagonalDynamics, zero]
  have bound := small () (le_refl 1)
  rw [same, normalized] at bound
  exact (lt_irrefl 1) bound

theorem conserved_separated_motion_sectors_do_not_supply_an_energy_interval :
    ConservedStationarySectorModelAt coincidentSectorLevels /\
      (twoLevelDynamics 0 0).SeparatedVorticityStatesAt .pureMotionSectors (fun _ => 1) /\
        ¬coincidentSectorLevels.NonzeroEnergyIntervalAt := by
  refine ⟨the_two_level_models_have_actual_conservation_and_stationary_sectors 0 0,
    the_two_level_pure_motion_sectors_have_actual_vorticity_separation 0 0, ?_⟩
  simp [coincidentSectorLevels, twoLevelLevels, SectorLevels.NonzeroEnergyIntervalAt]

def positionDensity : Module.End Complex (State (Fin 2)) := diagonal ![1, 2]

def positionInverseDensity : Module.End Complex (State (Fin 2)) := diagonal ![1, 1 / 2]

def exchangeMomentum : Module.End Complex (State (Fin 2)) where
  toFun state := WithLp.toLp 2 ![state 1, state 0]
  map_add' first second := by
    apply PiLp.ext
    intro index
    fin_cases index <;> rfl
  map_smul' scalar state := by
    apply PiLp.ext
    intro index
    fin_cases index <;> rfl

def positionCurrent : Module.End Complex (State (Fin 2)) :=
  (1 / 2 : Complex) • (exchangeMomentum * positionDensity + positionDensity * exchangeMomentum)

def positionVelocity : Module.End Complex (State (Fin 2)) :=
  symmetrizedVelocity positionInverseDensity positionCurrent

theorem the_position_control_has_an_actual_two_sided_density_inverse :
    positionInverseDensity * positionDensity = 1 /\ positionDensity * positionInverseDensity = 1 := by
  constructor <;> apply LinearMap.ext <;> intro state <;> apply PiLp.ext <;> intro index
  all_goals fin_cases index
  all_goals norm_num [positionDensity, positionInverseDensity, Module.End.mul_apply]
  all_goals ring

theorem the_symmetrized_velocity_is_not_the_one_sided_density_quotient :
    (positionInverseDensity * positionDensity = 1 /\ positionDensity * positionInverseDensity = 1) /\
      positionVelocity ≠ positionInverseDensity * positionCurrent := by
  refine ⟨the_position_control_has_an_actual_two_sided_density_inverse, ?_⟩
  intro same
  have coordinate := congrArg
    (fun operator : Module.End Complex (State (Fin 2)) => operator (ket 0) 1) same
  norm_num [positionVelocity, symmetrizedVelocity, positionCurrent, positionDensity,
    positionInverseDensity, exchangeMomentum, Module.End.mul_apply, ket,
    EuclideanSpace.single_apply] at coordinate
  norm_num [Complex.ext_iff] at coordinate
  have bad := coordinate.1
  change (3 / 8 : Real) + (1 / 4 + 1 / 2 * 1) = 3 / 4 at bad
  norm_num at bad

def expectationDensity : Module.End Complex (State (Fin 2)) := diagonal ![1, 4]

def expectationInverseDensity : Module.End Complex (State (Fin 2)) := diagonal ![1, 1 / 4]

def expectationMomentum : Module.End Complex (State (Fin 2)) := diagonal ![2, 1]

def expectationCurrent : Module.End Complex (State (Fin 2)) :=
  (1 / 2 : Complex) •
    (expectationMomentum * expectationDensity + expectationDensity * expectationMomentum)

def expectationVelocity : Module.End Complex (State (Fin 2)) :=
  symmetrizedVelocity expectationInverseDensity expectationCurrent

def expectationState : State (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]

def observableExpectation (state : State (Fin 2))
    (operator : Module.End Complex (State (Fin 2))) : Real :=
  (inner Complex state (operator state)).re

theorem the_expectation_control_is_an_actual_normalized_state :
    ‖expectationState‖ = 1 := by
  norm_num [expectationState, PiLp.norm_eq_of_L2, Fin.sum_univ_two, norm_div]
  rfl

theorem the_expectation_control_has_an_actual_two_sided_density_inverse :
    expectationInverseDensity * expectationDensity = 1 /\
      expectationDensity * expectationInverseDensity = 1 := by
  constructor <;> apply LinearMap.ext <;> intro state <;> apply PiLp.ext <;> intro index
  all_goals fin_cases index
  all_goals norm_num [expectationDensity, expectationInverseDensity, Module.End.mul_apply]
  all_goals ring

theorem the_density_current_and_velocity_expectations_are_computed_from_the_same_state :
    observableExpectation expectationState expectationDensity = 73 / 25 /\
      observableExpectation expectationState expectationCurrent = 82 / 25 /\
        observableExpectation expectationState expectationVelocity = 34 / 25 := by
  norm_num [observableExpectation, expectationState, expectationDensity, expectationCurrent,
    expectationVelocity, expectationInverseDensity, expectationMomentum, symmetrizedVelocity,
    PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, map_div, map_ofNat,
    Module.End.mul_apply, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.div_im]

theorem microscopic_velocity_does_not_mean_current_divided_by_mean_density :
    ‖expectationState‖ = 1 /\
      (expectationInverseDensity * expectationDensity = 1 /\
        expectationDensity * expectationInverseDensity = 1) /\
      0 < observableExpectation expectationState expectationDensity /\
        observableExpectation expectationState expectationVelocity ≠
          observableExpectation expectationState expectationCurrent /
            observableExpectation expectationState expectationDensity := by
  obtain ⟨density, current, velocity⟩ :=
    the_density_current_and_velocity_expectations_are_computed_from_the_same_state
  refine ⟨the_expectation_control_is_an_actual_normalized_state,
    the_expectation_control_has_an_actual_two_sided_density_inverse, ?_, ?_⟩
  · rw [density]
    norm_num
  · rw [density, current, velocity]
    norm_num

end OperatorCountermodels

end

end MicroscopicMotion

structure LandauTypes where
  Description : Type u
  Liquid : Type u
  Motion : Type u
  Spectrum : Type u
  ExcitationClass : Type u
  EnergyScale : Type u
  EffectiveMass : Type u
  Velocity : Type u
  Density : Type u
  EquationSystem : Type u
  Regime : Type u
  MicroscopicState : Type u
  [microscopicNormed : NormedAddCommGroup MicroscopicState]
  [microscopicInner : InnerProductSpace Complex MicroscopicState]

attribute [instance] LandauTypes.microscopicNormed LandauTypes.microscopicInner

/-- Fixed-parameter, three-dimensional ideal-excitation reconstruction.
The selected multiplicity and phase-space measure are explicit model data. -/
structure PhononRotonThermalParameters where
  boltzmannConstant : Real
  soundSpeed : Real
  rotonGap : Real
  rotonEffectiveMass : Real
  hbar : Real
  massDensity : Real
  rotonMultiplicity : Nat

namespace PhononRotonThermalParameters

def PhysicalDomainAt (parameters : PhononRotonThermalParameters) : Prop :=
  0 < parameters.boltzmannConstant /\ 0 < parameters.soundSpeed /\
    0 < parameters.rotonGap /\ 0 < parameters.rotonEffectiveMass /\
      0 < parameters.hbar /\ 0 < parameters.massDensity /\ 0 < parameters.rotonMultiplicity

noncomputable def phononEnergyCoefficient (parameters : PhononRotonThermalParameters) : Real :=
  Real.pi ^ 2 * parameters.boltzmannConstant ^ 4 /
    (30 * parameters.hbar ^ 3 * parameters.soundSpeed ^ 3 * parameters.massDensity)

noncomputable def rotonPopulationPrefactor (parameters : PhononRotonThermalParameters) : Real :=
  parameters.rotonMultiplicity * (Real.sqrt (2 * Real.pi *
    parameters.rotonEffectiveMass * parameters.boltzmannConstant)) ^ 3 /
      ((2 * Real.pi * parameters.hbar) ^ 3 * parameters.massDensity)

noncomputable def gapTemperature (parameters : PhononRotonThermalParameters) : Real :=
  parameters.rotonGap / parameters.boltzmannConstant

noncomputable def activationFactor (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  Real.exp (-parameters.gapTemperature / temperature)

noncomputable def phononSpecificEnergy (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  parameters.phononEnergyCoefficient * temperature ^ 4

noncomputable def classicalRotonNumberPerMass
    (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  parameters.rotonPopulationPrefactor * (temperature * Real.sqrt temperature) *
    parameters.activationFactor temperature

noncomputable def classicalRotonSpecificEnergy
    (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  parameters.classicalRotonNumberPerMass temperature *
    (parameters.rotonGap + (3 / 2 : Real) * parameters.boltzmannConstant * temperature)

noncomputable def phononSpecificHeat (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  deriv parameters.phononSpecificEnergy temperature

noncomputable def classicalRotonSpecificHeat
    (parameters : PhononRotonThermalParameters) (temperature : Real) : Real :=
  deriv parameters.classicalRotonSpecificEnergy temperature

theorem both_thermal_normalizations_are_positive
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    0 < parameters.phononEnergyCoefficient /\ 0 < parameters.rotonPopulationPrefactor := by
  rcases domain with ⟨hk, hc, hgap, hm, hh, hd, hg⟩
  constructor
  · dsimp [phononEnergyCoefficient]
    positivity
  · dsimp [rotonPopulationPrefactor]
    positivity

theorem phonon_energy_has_the_cubic_temperature_derivative
    (parameters : PhononRotonThermalParameters) (temperature : Real) :
    HasDerivAt parameters.phononSpecificEnergy
      (4 * parameters.phononEnergyCoefficient * temperature ^ 3) temperature := by
  convert ((hasDerivAt_id temperature).pow 4).const_mul parameters.phononEnergyCoefficient using 1
  dsimp [phononSpecificEnergy]
  ring

theorem the_phonon_heat_is_the_derivative_of_the_same_energy
    (parameters : PhononRotonThermalParameters) (temperature : Real) :
    parameters.phononSpecificHeat temperature =
      4 * parameters.phononEnergyCoefficient * temperature ^ 3 :=
  (parameters.phonon_energy_has_the_cubic_temperature_derivative temperature).deriv

theorem activation_has_the_actual_temperature_derivative
    (parameters : PhononRotonThermalParameters) (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt parameters.activationFactor
      (parameters.activationFactor temperature * parameters.gapTemperature / temperature ^ 2) temperature := by
  have reciprocal := (hasDerivAt_id temperature).inv (ne_of_gt positiveTemperature)
  have calculation := (Real.hasDerivAt_exp _).comp temperature (reciprocal.const_mul (-parameters.gapTemperature))
  convert calculation using 1
  dsimp [activationFactor]
  field_simp [ne_of_gt positiveTemperature]

theorem the_three_dimensional_temperature_prefactor_has_its_actual_derivative
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt (fun value : Real => value * Real.sqrt value)
      ((3 / 2 : Real) * Real.sqrt temperature) temperature := by
  have calculation := (hasDerivAt_id temperature).mul (Real.hasDerivAt_sqrt (ne_of_gt positiveTemperature))
  convert calculation using 1
  have positiveRoot := Real.sqrt_pos.mpr positiveTemperature
  have square := Real.sq_sqrt (le_of_lt positiveTemperature)
  simp only [id_eq]
  field_simp [ne_of_gt positiveRoot]
  nlinarith

theorem classical_roton_number_has_the_actual_temperature_derivative
    (parameters : PhononRotonThermalParameters) (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt parameters.classicalRotonNumberPerMass
      (parameters.classicalRotonNumberPerMass temperature *
        (3 / (2 * temperature) + parameters.gapTemperature / temperature ^ 2)) temperature := by
  have phaseSpace := (the_three_dimensional_temperature_prefactor_has_its_actual_derivative
    temperature positiveTemperature).const_mul parameters.rotonPopulationPrefactor
  have calculation := phaseSpace.mul (parameters.activation_has_the_actual_temperature_derivative
    temperature positiveTemperature)
  convert calculation using 1
  dsimp [classicalRotonNumberPerMass]
  field_simp [ne_of_gt positiveTemperature]

theorem classical_roton_energy_has_the_actual_temperature_derivative
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt parameters.classicalRotonSpecificEnergy
      (parameters.classicalRotonNumberPerMass temperature * parameters.boltzmannConstant *
        ((parameters.gapTemperature / temperature) ^ 2 +
          3 * (parameters.gapTemperature / temperature) + 15 / 4)) temperature := by
  have singleEnergy := (((hasDerivAt_id temperature).const_mul parameters.boltzmannConstant).const_mul
    (3 / 2 : Real)).const_add parameters.rotonGap
  have calculation := (parameters.classical_roton_number_has_the_actual_temperature_derivative
    temperature positiveTemperature).mul singleEnergy
  convert calculation using 1
  · funext value
    dsimp [classicalRotonSpecificEnergy]
    ring
  · dsimp [gapTemperature]
    field_simp [ne_of_gt positiveTemperature, ne_of_gt domain.1]
    ring

theorem the_roton_heat_retains_the_temperature_prefactors
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    parameters.classicalRotonSpecificHeat temperature =
      parameters.classicalRotonNumberPerMass temperature * parameters.boltzmannConstant *
        ((parameters.gapTemperature / temperature) ^ 2 +
          3 * (parameters.gapTemperature / temperature) + 15 / 4) :=
  (parameters.classical_roton_energy_has_the_actual_temperature_derivative
    domain temperature positiveTemperature).deriv

/-- The printed quartic heat-capacity law and the derivative of the stated
quartic energy law cannot share a temperature-independent coefficient. -/
theorem the_literal_quartic_heat_law_cannot_match_at_two_temperature_scales
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) (coefficient : Real) :
    Not (parameters.phononSpecificHeat temperature = coefficient * temperature ^ 4 /\
      parameters.phononSpecificHeat (2 * temperature) = coefficient * (2 * temperature) ^ 4) := by
  intro equalities
  have first := parameters.the_phonon_heat_is_the_derivative_of_the_same_energy temperature
  have second := parameters.the_phonon_heat_is_the_derivative_of_the_same_energy (2 * temperature)
  have positive := mul_pos (parameters.both_thermal_normalizations_are_positive domain).1
    (pow_pos positiveTemperature 3)
  rw [first, second] at equalities
  nlinarith [equalities.1, equalities.2]

end PhononRotonThermalParameters

namespace OriginalStatisticsApproximation

open PhysicsLogic.Framework.ExcitationStatistics

theorem a_gap_bound_controls_the_statistics_denominator
    (statistics : ExcitationStatistics) (weight gapBound : Real)
    (positiveWeight : 0 < weight) (belowGap : weight ≤ gapBound) (smallGapWeight : gapBound < 1) :
    |statistics.shift * weight| ≤ gapBound /\
      1 - gapBound ≤ 1 - statistics.shift * weight /\
        0 < 1 - statistics.shift * weight /\
          1 - statistics.shift * weight ≤ 1 + gapBound := by
  have absoluteShift : |statistics.shift| ≤ 1 := by
    cases statistics <;> norm_num [shift]
  have absolute : |statistics.shift * weight| ≤ gapBound := by
    rw [abs_mul, abs_of_pos positiveWeight]
    calc
      _ ≤ weight := by nlinarith
      _ ≤ _ := belowGap
  have signed := abs_le.mp absolute
  exact ⟨absolute, by linarith, by linarith, by linarith⟩

private theorem scaled_inverse_difference (weight denominator : Real) (nonzero : denominator ≠ 0) :
    weight / denominator - weight = ((1 - denominator) / denominator) * weight := by
  field_simp [nonzero]

theorem the_occupation_error_is_controlled_uniformly_by_the_gap
    (statistics : ExcitationStatistics) (weight gapBound : Real)
    (positiveWeight : 0 < weight) (belowGap : weight ≤ gapBound) (smallGapWeight : gapBound < 1) :
    |weight / (1 - statistics.shift * weight) - weight| ≤
      (gapBound / (1 - gapBound)) * weight := by
  have bounds := a_gap_bound_controls_the_statistics_denominator statistics
    weight gapBound positiveWeight belowGap smallGapWeight
  have positiveGap : 0 < gapBound := lt_of_lt_of_le positiveWeight belowGap
  have identity : weight / (1 - statistics.shift * weight) - weight =
      (statistics.shift * weight / (1 - statistics.shift * weight)) * weight := by
    simpa using scaled_inverse_difference weight (1 - statistics.shift * weight)
      (ne_of_gt bounds.2.2.1)
  rw [identity, abs_mul, abs_of_pos positiveWeight]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt positiveWeight)
  rw [abs_div, abs_of_pos bounds.2.2.1]
  apply (div_le_div_iff₀ bounds.2.2.1 (sub_pos.mpr smallGapWeight)).2
  calc
    _ ≤ gapBound * (1 - gapBound) :=
      mul_le_mul_of_nonneg_right bounds.1 (le_of_lt (sub_pos.mpr smallGapWeight))
    _ ≤ _ := mul_le_mul_of_nonneg_left bounds.2.1 (le_of_lt positiveGap)

theorem the_current_response_error_has_its_own_gap_bound
    (statistics : ExcitationStatistics) (weight gapBound : Real)
    (positiveWeight : 0 < weight) (belowGap : weight ≤ gapBound) (smallGapWeight : gapBound < 1) :
    |weight / (1 - statistics.shift * weight) ^ 2 - weight| ≤
      (gapBound * (2 + gapBound) / (1 - gapBound) ^ 2) * weight := by
  have bounds := a_gap_bound_controls_the_statistics_denominator statistics
    weight gapBound positiveWeight belowGap smallGapWeight
  have positiveGap : 0 < gapBound := lt_of_lt_of_le positiveWeight belowGap
  have positiveFloor : 0 < 1 - gapBound := sub_pos.mpr smallGapWeight
  have signed := abs_le.mp bounds.1
  have factor : 1 - (1 - statistics.shift * weight) ^ 2 =
      (statistics.shift * weight) * (2 - statistics.shift * weight) := by ring
  have positiveSecond : 0 ≤ 2 - statistics.shift * weight := by linarith
  have numeratorBound : |1 - (1 - statistics.shift * weight) ^ 2| ≤ gapBound * (2 + gapBound) := by
    rw [factor, abs_mul, abs_of_nonneg positiveSecond]
    exact mul_le_mul bounds.1 (by linarith) positiveSecond (le_of_lt positiveGap)
  have squareBound : (1 - gapBound) ^ 2 ≤ (1 - statistics.shift * weight) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bounds.2.1)
      (add_nonneg (le_of_lt bounds.2.2.1) (le_of_lt positiveFloor))]
  have identity : weight / (1 - statistics.shift * weight) ^ 2 - weight =
      ((1 - (1 - statistics.shift * weight) ^ 2) /
        (1 - statistics.shift * weight) ^ 2) * weight :=
    scaled_inverse_difference weight ((1 - statistics.shift * weight) ^ 2)
      (pow_ne_zero 2 (ne_of_gt bounds.2.2.1))
  rw [identity, abs_mul, abs_of_pos positiveWeight]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt positiveWeight)
  rw [abs_div, abs_of_pos (sq_pos_of_pos bounds.2.2.1)]
  apply (div_le_div_iff₀ (sq_pos_of_pos bounds.2.2.1) (sq_pos_of_pos positiveFloor)).2
  calc
    _ ≤ (gapBound * (2 + gapBound)) * (1 - gapBound) ^ 2 :=
      mul_le_mul_of_nonneg_right numeratorBound (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left squareBound (by positivity)

end OriginalStatisticsApproximation

namespace OriginalExcitationActivation

open PhysicsLogic.Framework.EquilibriumExcitationData

variable {Momentum : Type u} [MeasurableSpace Momentum]

noncomputable def boltzmannWeight (data : EquilibriumExcitationData Momentum) (p : Momentum) : Real :=
  Real.exp (-data.inverseTemperature * data.excitationEnergy p)

theorem the_actual_occupation_is_the_activation_ratio
    (data : EquilibriumExcitationData Momentum) (p : Momentum)
    (positiveBeta : 0 < data.inverseTemperature) (positiveEnergy : 0 < data.excitationEnergy p) :
    data.occupation p =
      boltzmannWeight data p / (1 - data.statistics.shift * boltzmannWeight data p) := by
  have exponentialPositive : 1 < Real.exp (data.inverseTemperature * data.excitationEnergy p) :=
    Real.one_lt_exp_iff.mpr (mul_pos positiveBeta positiveEnergy)
  have denominator :
      Real.exp (data.inverseTemperature * data.excitationEnergy p) - data.statistics.shift ≠ 0 :=
    ne_of_gt (sub_pos.mpr (lt_of_le_of_lt data.statistics.shift_le_one exponentialPositive))
  have nonzero : Real.exp (data.inverseTemperature * data.excitationEnergy p) ≠ 0 := Real.exp_ne_zero _
  have ratio : 1 - data.statistics.shift * (Real.exp (data.inverseTemperature * data.excitationEnergy p))⁻¹ =
      (Real.exp (data.inverseTemperature * data.excitationEnergy p) - data.statistics.shift) /
        Real.exp (data.inverseTemperature * data.excitationEnergy p) := by
    field_simp [nonzero]
  dsimp [occupation, boltzmannWeight]
  rw [neg_mul, Real.exp_neg, ratio]
  field_simp [denominator, nonzero]

theorem the_actual_response_weight_is_the_squared_activation_ratio
    (data : EquilibriumExcitationData Momentum) (p : Momentum)
    (positiveBeta : 0 < data.inverseTemperature) (positiveEnergy : 0 < data.excitationEnergy p) :
    data.responseWeight p =
      boltzmannWeight data p / (1 - data.statistics.shift * boltzmannWeight data p) ^ 2 := by
  have inverse : Real.exp (data.inverseTemperature * data.excitationEnergy p) *
      boltzmannWeight data p = 1 := by
    dsimp [boltzmannWeight]
    rw [neg_mul, ← Real.exp_add]
    simp
  dsimp [responseWeight]
  rw [the_actual_occupation_is_the_activation_ratio data p positiveBeta positiveEnergy]
  calc
    _ = (Real.exp (data.inverseTemperature * data.excitationEnergy p) * boltzmannWeight data p) *
        boltzmannWeight data p / (1 - data.statistics.shift * boltzmannWeight data p) ^ 2 := by
      rw [div_pow]
      ring
    _ = _ := by rw [inverse, one_mul]

end OriginalExcitationActivation

/-- One momentum measure and coordinate map feed both excitation branches.
Roton multiplicity scales its measure, not its energy or effective mass. -/
structure PhononRotonGasData (Momentum : Type u) [MeasurableSpace Momentum] where
  parameters : PhononRotonThermalParameters
  momentumMeasure : Measure Momentum
  momentumComponent : Fin 3 -> Momentum -> Real

namespace PhononRotonGasData

variable {Momentum : Type u} [MeasurableSpace Momentum]

noncomputable def phaseSpaceNormalization (gas : PhononRotonGasData Momentum) : Real :=
  (2 * Real.pi * gas.parameters.hbar) ^ 3

def momentumSquared (gas : PhononRotonGasData Momentum) (p : Momentum) : Real :=
  ∑ axis, gas.momentumComponent axis p ^ 2

noncomputable def phononEnergy (gas : PhononRotonGasData Momentum) (p : Momentum) : Real :=
  gas.parameters.soundSpeed * Real.sqrt (gas.momentumSquared p)

noncomputable def rotonEnergy (gas : PhononRotonGasData Momentum) (p : Momentum) : Real :=
  gas.parameters.rotonGap + gas.momentumSquared p / (2 * gas.parameters.rotonEffectiveMass)

noncomputable def phononData
    (gas : PhononRotonGasData Momentum) (temperature : Real) : EquilibriumExcitationData Momentum where
  statistics := .bose
  inverseTemperature := 1 / (gas.parameters.boltzmannConstant * temperature)
  currentNormalization := gas.phaseSpaceNormalization
  momentumMeasure := gas.momentumMeasure
  excitationEnergy := gas.phononEnergy
  momentumComponent := gas.momentumComponent

noncomputable def rotonData
    (gas : PhononRotonGasData Momentum) (temperature : Real) : EquilibriumExcitationData Momentum where
  statistics := .boltzmann
  inverseTemperature := 1 / (gas.parameters.boltzmannConstant * temperature)
  currentNormalization := gas.phaseSpaceNormalization
  momentumMeasure := (gas.parameters.rotonMultiplicity : ENNReal) • gas.momentumMeasure
  excitationEnergy := gas.rotonEnergy
  momentumComponent := gas.momentumComponent

def ThreeDimensionalPhaseSpaceAt (gas : PhononRotonGasData Momentum) : Prop :=
  ∃ coordinates : Momentum ≃ᵐ (Fin 3 -> Real),
    MeasurePreserving coordinates gas.momentumMeasure volume /\
      ∀ axis p, gas.momentumComponent axis p = coordinates p axis

noncomputable def phononSpecificEnergy
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Real :=
  (∫ p, gas.phononEnergy p * (gas.phononData temperature).occupation p
    ∂gas.momentumMeasure) / (gas.phaseSpaceNormalization * gas.parameters.massDensity)

noncomputable def rotonNumberPerMass
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Real :=
  (∫ p, (gas.rotonData temperature).occupation p ∂(gas.rotonData temperature).momentumMeasure) /
    (gas.phaseSpaceNormalization * gas.parameters.massDensity)

noncomputable def rotonSpecificEnergy
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Real :=
  (∫ p, gas.rotonEnergy p * (gas.rotonData temperature).occupation p
    ∂(gas.rotonData temperature).momentumMeasure) /
      (gas.phaseSpaceNormalization * gas.parameters.massDensity)

noncomputable def massCurrent
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (axis driftAxis : Fin 3) (velocity : Real) : Real :=
  (gas.phononData temperature).current axis driftAxis velocity +
    (gas.rotonData temperature).current axis driftAxis velocity

noncomputable def normalMassFraction
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Real :=
  ((gas.phononData temperature).responseDensity + (gas.rotonData temperature).responseDensity) /
    gas.parameters.massDensity

/-- The unproved radial integration by parts retains the actual Bose
distribution, energy, momentum, and common measure. -/
def PhononRadialMomentCalculationAt
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Prop :=
  (gas.phononData temperature).inverseTemperature * (gas.phononData temperature).weightedMomentumMoment =
    4 * (∫ p, gas.phononEnergy p * (gas.phononData temperature).occupation p
      ∂gas.momentumMeasure) / gas.parameters.soundSpeed ^ 2

/-- The three-dimensional quadratic Gaussian moment belongs to the
classical roton distribution. It is not a premise about a normal fraction. -/
def RotonQuadraticMomentCalculationAt
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Prop :=
  (gas.rotonData temperature).inverseTemperature * (gas.rotonData temperature).weightedMomentumMoment =
    3 * gas.parameters.rotonEffectiveMass *
      ∫ p, (gas.rotonData temperature).occupation p ∂(gas.rotonData temperature).momentumMeasure

def ResponseCalculationAt
    (gas : PhononRotonGasData Momentum) (temperature : Real) : Prop :=
  gas.parameters.PhysicalDomainAt /\ 0 < temperature /\
    (gas.phononData temperature).NonvacuousCalculationInputsAt /\
      (gas.rotonData temperature).NonvacuousCalculationInputsAt /\
        gas.PhononRadialMomentCalculationAt temperature /\
          gas.RotonQuadraticMomentCalculationAt temperature

/-- Explicit mathematical evaluations of the same three-dimensional
momentum integrals. These identities are not assumed physical validity
of the ideal gas at every positive temperature. -/
def ThermalIntegralEvaluationAt (gas : PhononRotonGasData Momentum) : Prop :=
  gas.ThreeDimensionalPhaseSpaceAt /\
    ∀ temperature, 0 < temperature ->
      gas.phononSpecificEnergy temperature = gas.parameters.phononSpecificEnergy temperature /\
        gas.rotonNumberPerMass temperature = gas.parameters.classicalRotonNumberPerMass temperature /\
          gas.rotonSpecificEnergy temperature = gas.parameters.classicalRotonSpecificEnergy temperature

theorem the_phase_space_normalization_is_positive
    (gas : PhononRotonGasData Momentum) (domain : gas.parameters.PhysicalDomainAt) :
    0 < gas.phaseSpaceNormalization := by
  have hbarPositive := domain.2.2.2.2.1
  dsimp [phaseSpaceNormalization]
  positivity

theorem the_phonon_moment_calculation_gives_its_specific_energy_response
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (domain : gas.parameters.PhysicalDomainAt)
    (moment : gas.PhononRadialMomentCalculationAt temperature) :
    (gas.phononData temperature).responseDensity / gas.parameters.massDensity =
      (4 / 3 : Real) * gas.phononSpecificEnergy temperature / gas.parameters.soundSpeed ^ 2 := by
  have phase := gas.the_phase_space_normalization_is_positive domain
  have densityPositive := domain.2.2.2.2.2.1
  have soundPositive := domain.2.1
  calc
    _ = ((gas.phononData temperature).inverseTemperature *
        (gas.phononData temperature).weightedMomentumMoment) /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity) := by
      dsimp [EquilibriumExcitationData.responseDensity, phononData]
      ring
    _ = (4 * (∫ p, gas.phononEnergy p * (gas.phononData temperature).occupation p
        ∂gas.momentumMeasure) / gas.parameters.soundSpeed ^ 2) /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity) := by rw [moment]
    _ = _ := by
      dsimp [phononSpecificEnergy]
      field_simp [ne_of_gt phase, ne_of_gt densityPositive, ne_of_gt soundPositive]

theorem the_roton_moment_calculation_gives_its_specific_particle_response
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (domain : gas.parameters.PhysicalDomainAt)
    (moment : gas.RotonQuadraticMomentCalculationAt temperature) :
    (gas.rotonData temperature).responseDensity / gas.parameters.massDensity =
      gas.parameters.rotonEffectiveMass * gas.rotonNumberPerMass temperature := by
  have phase := gas.the_phase_space_normalization_is_positive domain
  have densityPositive := domain.2.2.2.2.2.1
  calc
    _ = ((gas.rotonData temperature).inverseTemperature *
        (gas.rotonData temperature).weightedMomentumMoment) /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity) := by
      dsimp [EquilibriumExcitationData.responseDensity, rotonData]
      ring
    _ = (3 * gas.parameters.rotonEffectiveMass *
        ∫ p, (gas.rotonData temperature).occupation p ∂(gas.rotonData temperature).momentumMeasure) /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity) := by rw [moment]
    _ = _ := by
      dsimp [rotonNumberPerMass]
      field_simp [ne_of_gt phase, ne_of_gt densityPositive]

theorem the_two_moment_calculations_derive_the_original_normal_fraction
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (calculation : gas.ResponseCalculationAt temperature) :
    gas.normalMassFraction temperature =
      (4 / 3 : Real) * gas.phononSpecificEnergy temperature / gas.parameters.soundSpeed ^ 2 +
        gas.parameters.rotonEffectiveMass * gas.rotonNumberPerMass temperature := by
  dsimp [normalMassFraction]
  rw [add_div,
    gas.the_phonon_moment_calculation_gives_its_specific_energy_response temperature calculation.1
      calculation.2.2.2.2.1,
    gas.the_roton_moment_calculation_gives_its_specific_particle_response temperature calculation.1
      calculation.2.2.2.2.2]

theorem the_same_excitation_gases_supply_the_actual_mass_current_derivative
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (calculation : gas.ResponseCalculationAt temperature) :
    (gas.phononData temperature).NonvacuousEquilibriumExcitationResponse /\
      (gas.rotonData temperature).NonvacuousEquilibriumExcitationResponse /\
        ∀ axis driftAxis, HasDerivAt (gas.massCurrent temperature axis driftAxis)
          (if axis = driftAxis then
            (gas.phononData temperature).responseDensity + (gas.rotonData temperature).responseDensity
          else 0) 0 := by
  have phonon := (gas.phononData temperature).the_momentum_calculation_realizes_a_nonvacuous_response
    calculation.2.2.1
  have roton := (gas.rotonData temperature).the_momentum_calculation_realizes_a_nonvacuous_response
    calculation.2.2.2.1
  refine ⟨phonon, roton, ?_⟩
  intro axis driftAxis
  have derivative := (phonon.2.2 axis driftAxis).add (roton.2.2 axis driftAxis)
  convert derivative using 1
  split_ifs <;> simp

noncomputable def quantumRotonData (gas : PhononRotonGasData Momentum)
    (statistics : ExcitationStatistics) (temperature : Real) : EquilibriumExcitationData Momentum :=
  { gas.rotonData temperature with statistics := statistics }

theorem momentum_squared_is_nonnegative (gas : PhononRotonGasData Momentum) (p : Momentum) :
    0 ≤ gas.momentumSquared p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem the_original_roton_energy_is_bounded_below_by_its_gap
    (gas : PhononRotonGasData Momentum) (domain : gas.parameters.PhysicalDomainAt) (p : Momentum) :
    gas.parameters.rotonGap ≤ gas.rotonEnergy p := by
  have massPositive := domain.2.2.2.1
  have kinetic : 0 ≤ gas.momentumSquared p / (2 * gas.parameters.rotonEffectiveMass) :=
    div_nonneg (gas.momentum_squared_is_nonnegative p) (by positivity)
  dsimp [rotonEnergy]
  linarith

theorem the_gap_controls_the_actual_roton_activation_weight
    (gas : PhononRotonGasData Momentum) (domain : gas.parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature)
    (statistics : ExcitationStatistics) (p : Momentum) :
    OriginalExcitationActivation.boltzmannWeight (gas.quantumRotonData statistics temperature) p ≤
      gas.parameters.activationFactor temperature := by
  apply Real.exp_le_exp.mpr
  change -(1 / (gas.parameters.boltzmannConstant * temperature)) * gas.rotonEnergy p ≤
    -(gas.parameters.rotonGap / gas.parameters.boltzmannConstant) / temperature
  have inversePositive : 0 < 1 / (gas.parameters.boltzmannConstant * temperature) := by
    exact div_pos zero_lt_one (mul_pos domain.1 positiveTemperature)
  calc
    _ ≤ -(1 / (gas.parameters.boltzmannConstant * temperature)) * gas.parameters.rotonGap :=
      mul_le_mul_of_nonpos_left
        (gas.the_original_roton_energy_is_bounded_below_by_its_gap domain p) (le_of_lt (neg_neg_of_pos inversePositive))
    _ = _ := by
      field_simp [ne_of_gt domain.1, ne_of_gt positiveTemperature]

theorem the_classical_roton_occupation_is_the_same_activation_weight
    (gas : PhononRotonGasData Momentum) (statistics : ExcitationStatistics)
    (temperature : Real) (p : Momentum) :
    (gas.rotonData temperature).occupation p =
      OriginalExcitationActivation.boltzmannWeight (gas.quantumRotonData statistics temperature) p := by
  change (Real.exp ((1 / (gas.parameters.boltzmannConstant * temperature)) * gas.rotonEnergy p) - 0)⁻¹ =
    Real.exp (-(1 / (gas.parameters.boltzmannConstant * temperature)) * gas.rotonEnergy p)
  rw [sub_zero, neg_mul, Real.exp_neg]

theorem the_classical_roton_response_weight_equals_its_occupation
    (gas : PhononRotonGasData Momentum) (temperature : Real) (p : Momentum) :
    (gas.rotonData temperature).responseWeight p = (gas.rotonData temperature).occupation p := by
  rw [(gas.rotonData temperature).the_response_weight_retains_the_statistics]
  change (gas.rotonData temperature).occupation p *
    (1 + (0 : Real) * (gas.rotonData temperature).occupation p) = (gas.rotonData temperature).occupation p
  ring

theorem the_gap_bounds_the_actual_roton_occupation_and_response
    (gas : PhononRotonGasData Momentum) (domain : gas.parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature)
    (statistics : ExcitationStatistics) (p : Momentum) :
    |(gas.quantumRotonData statistics temperature).occupation p - (gas.rotonData temperature).occupation p| ≤
      (gas.parameters.activationFactor temperature / (1 - gas.parameters.activationFactor temperature)) *
        (gas.rotonData temperature).occupation p /\
    |(gas.quantumRotonData statistics temperature).responseWeight p - (gas.rotonData temperature).responseWeight p| ≤
      (gas.parameters.activationFactor temperature * (2 + gas.parameters.activationFactor temperature) /
        (1 - gas.parameters.activationFactor temperature) ^ 2) * (gas.rotonData temperature).responseWeight p := by
  have positiveBeta : 0 < (gas.quantumRotonData statistics temperature).inverseTemperature :=
    div_pos zero_lt_one (mul_pos domain.1 positiveTemperature)
  have positiveEnergy : 0 < (gas.quantumRotonData statistics temperature).excitationEnergy p :=
    lt_of_lt_of_le domain.2.2.1 (gas.the_original_roton_energy_is_bounded_below_by_its_gap domain p)
  have positiveWeight :
      0 < OriginalExcitationActivation.boltzmannWeight (gas.quantumRotonData statistics temperature) p := Real.exp_pos _
  have belowGap := gas.the_gap_controls_the_actual_roton_activation_weight domain temperature positiveTemperature statistics p
  have smallGapWeight : gas.parameters.activationFactor temperature < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos domain.2.2.1 domain.1)) positiveTemperature
  constructor
  · rw [OriginalExcitationActivation.the_actual_occupation_is_the_activation_ratio
      (gas.quantumRotonData statistics temperature) p positiveBeta positiveEnergy,
      gas.the_classical_roton_occupation_is_the_same_activation_weight statistics temperature p]
    exact OriginalStatisticsApproximation.the_occupation_error_is_controlled_uniformly_by_the_gap
      statistics _ _ positiveWeight belowGap smallGapWeight
  · rw [OriginalExcitationActivation.the_actual_response_weight_is_the_squared_activation_ratio
      (gas.quantumRotonData statistics temperature) p positiveBeta positiveEnergy,
      gas.the_classical_roton_response_weight_equals_its_occupation temperature p,
      gas.the_classical_roton_occupation_is_the_same_activation_weight statistics temperature p]
    exact OriginalStatisticsApproximation.the_current_response_error_has_its_own_gap_bound
      statistics _ _ positiveWeight belowGap smallGapWeight

noncomputable def rotonStatisticsErrorFactor (gas : PhononRotonGasData Momentum) (temperature : Real) : Real :=
  gas.parameters.activationFactor temperature * (2 + gas.parameters.activationFactor temperature) /
    (1 - gas.parameters.activationFactor temperature) ^ 2

noncomputable def quantumNormalMassFraction (gas : PhononRotonGasData Momentum)
    (statistics : ExcitationStatistics) (temperature : Real) : Real :=
  ((gas.phononData temperature).responseDensity + (gas.quantumRotonData statistics temperature).responseDensity) /
    gas.parameters.massDensity

theorem the_actual_momentum_moment_has_the_same_relative_statistics_error
    (gas : PhononRotonGasData Momentum) (domain : gas.parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) (statistics : ExcitationStatistics)
    (classicalIntegrable : Integrable
      (fun p => gas.momentumSquared p * (gas.rotonData temperature).responseWeight p)
      (gas.rotonData temperature).momentumMeasure)
    (quantumIntegrable : Integrable
      (fun p => gas.momentumSquared p * (gas.quantumRotonData statistics temperature).responseWeight p)
      (gas.rotonData temperature).momentumMeasure) :
    |(gas.quantumRotonData statistics temperature).weightedMomentumMoment -
      (gas.rotonData temperature).weightedMomentumMoment| ≤
      gas.rotonStatisticsErrorFactor temperature * (gas.rotonData temperature).weightedMomentumMoment := by
  let quantumMoment := fun p => gas.momentumSquared p * (gas.quantumRotonData statistics temperature).responseWeight p
  let classicalMoment := fun p => gas.momentumSquared p * (gas.rotonData temperature).responseWeight p
  calc
    _ = |∫ p, quantumMoment p - classicalMoment p ∂(gas.rotonData temperature).momentumMeasure| := by
      rw [integral_sub quantumIntegrable classicalIntegrable]
      rfl
    _ ≤ ∫ p, |quantumMoment p - classicalMoment p| ∂(gas.rotonData temperature).momentumMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ p, gas.rotonStatisticsErrorFactor temperature * classicalMoment p
        ∂(gas.rotonData temperature).momentumMeasure := by
      apply integral_mono (quantumIntegrable.sub classicalIntegrable).abs
        (classicalIntegrable.const_mul (gas.rotonStatisticsErrorFactor temperature))
      intro p
      dsimp [quantumMoment, classicalMoment]
      rw [← mul_sub, abs_mul, abs_of_nonneg (gas.momentum_squared_is_nonnegative p)]
      calc
        _ ≤ gas.momentumSquared p * (gas.rotonStatisticsErrorFactor temperature *
            (gas.rotonData temperature).responseWeight p) :=
          mul_le_mul_of_nonneg_left
            (gas.the_gap_bounds_the_actual_roton_occupation_and_response domain temperature positiveTemperature statistics p).2
            (gas.momentum_squared_is_nonnegative p)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

/-- The bound compares actual isotropic current responses, not assigned
normal-density values. Its classical reference is exactly the original
phonon-energy plus quadratic-roton-number formula. -/
theorem the_quantum_roton_response_has_controlled_error_in_the_original_normal_fraction
    (gas : PhononRotonGasData Momentum) (temperature : Real)
    (classical : gas.ResponseCalculationAt temperature) (statistics : ExcitationStatistics)
    (quantum : (gas.quantumRotonData statistics temperature).NonvacuousCalculationInputsAt) :
    (gas.quantumRotonData statistics temperature).NonvacuousEquilibriumExcitationResponse /\
    |gas.quantumNormalMassFraction statistics temperature -
      ((4 / 3 : Real) * gas.phononSpecificEnergy temperature / gas.parameters.soundSpeed ^ 2 +
        gas.parameters.rotonEffectiveMass * gas.rotonNumberPerMass temperature)| ≤
      gas.rotonStatisticsErrorFactor temperature *
        (gas.parameters.rotonEffectiveMass * gas.rotonNumberPerMass temperature) := by
  have classicalRoton := classical.2.2.2.1
  have momentBound := gas.the_actual_momentum_moment_has_the_same_relative_statistics_error
    classical.1 temperature classical.2.1 statistics classicalRoton.1.2.2.2.1 quantum.1.2.2.2.1
  have densityPositive := classical.1.2.2.2.2.2.1
  have scalePositive :
      0 < (gas.rotonData temperature).inverseTemperature /
        (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity) :=
    div_pos classicalRoton.1.1
      (mul_pos (mul_pos (by norm_num) (gas.the_phase_space_normalization_is_positive classical.1)) densityPositive)
  have difference :
      gas.quantumNormalMassFraction statistics temperature - gas.normalMassFraction temperature =
        ((gas.rotonData temperature).inverseTemperature /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity)) *
          ((gas.quantumRotonData statistics temperature).weightedMomentumMoment -
            (gas.rotonData temperature).weightedMomentumMoment) := by
    dsimp [quantumNormalMassFraction, normalMassFraction, EquilibriumExcitationData.responseDensity,
      quantumRotonData, rotonData, phononData]
    ring
  have classicalScale :
      ((gas.rotonData temperature).inverseTemperature /
        (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity)) *
        (gas.rotonData temperature).weightedMomentumMoment =
          gas.parameters.rotonEffectiveMass * gas.rotonNumberPerMass temperature := by
    calc
      _ = (gas.rotonData temperature).responseDensity / gas.parameters.massDensity := by
        dsimp [EquilibriumExcitationData.responseDensity, rotonData]
        ring
      _ = _ := gas.the_roton_moment_calculation_gives_its_specific_particle_response
        temperature classical.1 classical.2.2.2.2.2
  refine ⟨(gas.quantumRotonData statistics temperature).the_momentum_calculation_realizes_a_nonvacuous_response quantum, ?_⟩
  rw [← gas.the_two_moment_calculations_derive_the_original_normal_fraction temperature classical,
    difference, abs_mul, abs_of_pos scalePositive]
  calc
    _ ≤ ((gas.rotonData temperature).inverseTemperature /
        (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity)) *
          (gas.rotonStatisticsErrorFactor temperature * (gas.rotonData temperature).weightedMomentumMoment) :=
      mul_le_mul_of_nonneg_left momentBound (le_of_lt scalePositive)
    _ = gas.rotonStatisticsErrorFactor temperature *
        (((gas.rotonData temperature).inverseTemperature /
          (3 * gas.phaseSpaceNormalization * gas.parameters.massDensity)) *
            (gas.rotonData temperature).weightedMomentumMoment) := by ring
    _ = _ := by rw [classicalScale]

end PhononRotonGasData

/-- Temperature-dependent model observables, with their selected regime.
No heat capacity or population value is stored as an independent scalar. -/
structure PhononRotonThermalReadout where
  parameters : PhononRotonThermalParameters
  temperature : Real
  relativeStatisticsTolerance : Real
  phononSpecificEnergyAt : Real -> Real
  rotonNumberPerMassAt : Real -> Real
  rotonSpecificEnergyAt : Real -> Real

namespace PhononRotonThermalReadout

open Filter
open scoped Topology

def PhysicalDomainAt (readout : PhononRotonThermalReadout) : Prop :=
  readout.parameters.PhysicalDomainAt /\ 0 < readout.temperature /\
    0 < readout.relativeStatisticsTolerance /\ readout.relativeStatisticsTolerance < 1

def ThermalModelFamiliesAt (readout : PhononRotonThermalReadout) : Prop :=
  (∀ temperature, 0 < temperature ->
    readout.phononSpecificEnergyAt temperature = readout.parameters.phononSpecificEnergy temperature) /\
  (∀ temperature, 0 < temperature ->
    readout.rotonNumberPerMassAt temperature = readout.parameters.classicalRotonNumberPerMass temperature) /\
  (∀ temperature, 0 < temperature ->
    readout.rotonSpecificEnergyAt temperature = readout.parameters.classicalRotonSpecificEnergy temperature)

def StatisticsErrorControlAt (readout : PhononRotonThermalReadout) : Prop :=
  let weight := readout.parameters.activationFactor readout.temperature
  0 < weight /\ weight < 1 /\
    weight * (2 + weight) / (1 - weight) ^ 2 ≤ readout.relativeStatisticsTolerance

def ThermalCalculationInputsAt (readout : PhononRotonThermalReadout) : Prop :=
  readout.PhysicalDomainAt /\ readout.ThermalModelFamiliesAt /\ readout.StatisticsErrorControlAt

noncomputable def phononSpecificHeatAt (readout : PhononRotonThermalReadout) (temperature : Real) : Real :=
  deriv readout.phononSpecificEnergyAt temperature

noncomputable def rotonSpecificHeatAt (readout : PhononRotonThermalReadout) (temperature : Real) : Real :=
  deriv readout.rotonSpecificEnergyAt temperature

/-- The literal quartic heat law has a single constant coefficient on a
nonempty low-temperature interval, not a separately fitted coefficient at each point. -/
def LiteralQuarticPhononHeatFamilyAt (readout : PhononRotonThermalReadout) (upperTemperature : Real) : Prop :=
  ∃ coefficient : Real, ∀ temperature, 0 < temperature -> temperature < upperTemperature ->
    readout.phononSpecificHeatAt temperature = coefficient * temperature ^ 4

theorem the_same_phonon_energy_family_has_the_actual_cubic_derivative
    (readout : PhononRotonThermalReadout) (families : readout.ThermalModelFamiliesAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt readout.phononSpecificEnergyAt
      (4 * readout.parameters.phononEnergyCoefficient * temperature ^ 3) temperature := by
  apply (readout.parameters.phonon_energy_has_the_cubic_temperature_derivative temperature).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds positiveTemperature] with selected h
  exact families.1 selected h

theorem the_same_roton_energy_family_has_the_actual_temperature_derivative
    (readout : PhononRotonThermalReadout) (domain : readout.PhysicalDomainAt)
    (families : readout.ThermalModelFamiliesAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt readout.rotonSpecificEnergyAt
      (readout.rotonNumberPerMassAt temperature * readout.parameters.boltzmannConstant *
        ((readout.parameters.gapTemperature / temperature) ^ 2 +
          3 * (readout.parameters.gapTemperature / temperature) + 15 / 4)) temperature := by
  rw [families.2.1 temperature positiveTemperature]
  apply (readout.parameters.classical_roton_energy_has_the_actual_temperature_derivative
    domain.1 temperature positiveTemperature).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds positiveTemperature] with selected h
  exact families.2.2 selected h

theorem the_phonon_heat_uses_the_same_energy_family
    (readout : PhononRotonThermalReadout) (families : readout.ThermalModelFamiliesAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    readout.phononSpecificHeatAt temperature =
      4 * readout.parameters.phononEnergyCoefficient * temperature ^ 3 :=
  (readout.the_same_phonon_energy_family_has_the_actual_cubic_derivative
    families temperature positiveTemperature).deriv

theorem the_roton_heat_uses_the_same_energy_and_number_families
    (readout : PhononRotonThermalReadout) (domain : readout.PhysicalDomainAt)
    (families : readout.ThermalModelFamiliesAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    readout.rotonSpecificHeatAt temperature =
      readout.rotonNumberPerMassAt temperature * readout.parameters.boltzmannConstant *
        ((readout.parameters.gapTemperature / temperature) ^ 2 +
          3 * (readout.parameters.gapTemperature / temperature) + 15 / 4) :=
  (readout.the_same_roton_energy_family_has_the_actual_temperature_derivative
    domain families temperature positiveTemperature).deriv

noncomputable def totalSpecificHeatAt (readout : PhononRotonThermalReadout) (temperature : Real) : Real :=
  deriv (fun selected => readout.phononSpecificEnergyAt selected + readout.rotonSpecificEnergyAt selected) temperature

theorem the_actual_total_heat_splits_into_the_same_two_energy_derivatives
    (readout : PhononRotonThermalReadout) (domain : readout.PhysicalDomainAt)
    (families : readout.ThermalModelFamiliesAt) (temperature : Real) (positiveTemperature : 0 < temperature) :
    readout.totalSpecificHeatAt temperature =
      readout.phononSpecificHeatAt temperature + readout.rotonSpecificHeatAt temperature := by
  have phonon := readout.the_same_phonon_energy_family_has_the_actual_cubic_derivative families temperature positiveTemperature
  have roton := readout.the_same_roton_energy_family_has_the_actual_temperature_derivative domain families temperature positiveTemperature
  change deriv (fun selected => readout.phononSpecificEnergyAt selected + readout.rotonSpecificEnergyAt selected) temperature =
    deriv readout.phononSpecificEnergyAt temperature + deriv readout.rotonSpecificEnergyAt temperature
  rw [phonon.deriv, roton.deriv]
  simpa only [Pi.add_apply] using (phonon.add roton).deriv

theorem a_quartic_energy_family_rejects_the_literal_quartic_heat_law_on_every_positive_window
    (readout : PhononRotonThermalReadout) (domain : readout.PhysicalDomainAt)
    (families : readout.ThermalModelFamiliesAt)
    (upperTemperature : Real) (positiveWindow : 0 < upperTemperature) :
    Not (readout.LiteralQuarticPhononHeatFamilyAt upperTemperature) := by
  rintro ⟨coefficient, claimed⟩
  have positiveThird : 0 < upperTemperature / 3 := by positivity
  have first := claimed (upperTemperature / 3) positiveThird (by linarith)
  have second := claimed (2 * (upperTemperature / 3)) (by positivity) (by linarith)
  rw [readout.the_phonon_heat_uses_the_same_energy_family families _ positiveThird] at first
  rw [readout.the_phonon_heat_uses_the_same_energy_family families _ (by positivity)] at second
  apply readout.parameters.the_literal_quartic_heat_law_cannot_match_at_two_temperature_scales
    domain.1 (upperTemperature / 3) positiveThird coefficient
  rw [readout.parameters.the_phonon_heat_is_the_derivative_of_the_same_energy,
    readout.parameters.the_phonon_heat_is_the_derivative_of_the_same_energy]
  exact ⟨first, second⟩

def ReconstructedThermalResultsAt (readout : PhononRotonThermalReadout) : Prop :=
  readout.ThermalCalculationInputsAt /\
    readout.phononSpecificHeatAt readout.temperature =
      4 * readout.parameters.phononEnergyCoefficient * readout.temperature ^ 3 /\
    readout.rotonSpecificHeatAt readout.temperature =
      readout.rotonNumberPerMassAt readout.temperature * readout.parameters.boltzmannConstant *
        ((readout.parameters.gapTemperature / readout.temperature) ^ 2 +
          3 * (readout.parameters.gapTemperature / readout.temperature) + 15 / 4) /\
    ∀ upperTemperature, 0 < upperTemperature ->
      Not (readout.LiteralQuarticPhononHeatFamilyAt upperTemperature)

theorem the_temperature_family_calculation_derives_heat_and_the_printed_exponent_boundary
    (readout : PhononRotonThermalReadout) (inputs : readout.ThermalCalculationInputsAt) :
    readout.ReconstructedThermalResultsAt :=
  ⟨inputs, readout.the_phonon_heat_uses_the_same_energy_family inputs.2.1 _ inputs.1.2.1,
    readout.the_roton_heat_uses_the_same_energy_and_number_families inputs.1 inputs.2.1 _ inputs.1.2.1,
    readout.a_quartic_energy_family_rejects_the_literal_quartic_heat_law_on_every_positive_window
      inputs.1 inputs.2.1⟩

namespace Countermodels

def originalParameterSample : PhononRotonThermalParameters where
  boltzmannConstant := 1
  soundSpeed := 3
  rotonGap := 8
  rotonEffectiveMass := 4
  hbar := 1
  massDensity := 1
  rotonMultiplicity := 1

noncomputable def originalThermalSample : PhononRotonThermalReadout where
  parameters := originalParameterSample
  temperature := 1 / 4
  relativeStatisticsTolerance := 1 / 100
  phononSpecificEnergyAt := originalParameterSample.phononSpecificEnergy
  rotonNumberPerMassAt := originalParameterSample.classicalRotonNumberPerMass
  rotonSpecificEnergyAt := originalParameterSample.classicalRotonSpecificEnergy

theorem the_parameter_sample_has_a_positive_physical_domain :
    originalParameterSample.PhysicalDomainAt := by
  norm_num [originalParameterSample, PhononRotonThermalParameters.PhysicalDomainAt]

theorem the_sample_activation_factor_is_exponentially_small :
    originalParameterSample.activationFactor (1 / 4) ≤ 1 / 256 := by
  have lower : (17 : Real) ≤ Real.exp 16 := by
    have estimate := Real.add_one_le_exp (16 : Real)
    linarith
  have product : Real.exp (32 : Real) = Real.exp 16 * Real.exp 16 := by
    rw [show (32 : Real) = 16 + 16 by norm_num, Real.exp_add]
  have exponential : (256 : Real) < Real.exp 32 := by
    rw [product]
    nlinarith
  norm_num [PhononRotonThermalParameters.activationFactor,
    PhononRotonThermalParameters.gapTemperature, originalParameterSample]
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (le_of_lt exponential)

theorem the_sample_controls_the_current_response_statistics_error :
    originalThermalSample.StatisticsErrorControlAt := by
  have positiveWeight : 0 < originalParameterSample.activationFactor (1 / 4) := Real.exp_pos _
  have upper := the_sample_activation_factor_is_exponentially_small
  have small : originalParameterSample.activationFactor (1 / 4) < 1 := by linarith
  refine ⟨positiveWeight, small, ?_⟩
  change originalParameterSample.activationFactor (1 / 4) *
      (2 + originalParameterSample.activationFactor (1 / 4)) /
        (1 - originalParameterSample.activationFactor (1 / 4)) ^ 2 ≤ (1 / 100 : Real)
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr small))).2
  have squareBound :
      (originalParameterSample.activationFactor (1 / 4)) ^ 2 ≤ (1 / 256 : Real) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr upper)
      (add_nonneg (by norm_num : (0 : Real) ≤ 1 / 256) (le_of_lt positiveWeight))]
  nlinarith

theorem the_sample_has_actual_thermal_calculation_inputs :
    originalThermalSample.ThermalCalculationInputsAt := by
  refine ⟨?_, ?_, the_sample_controls_the_current_response_statistics_error⟩
  · exact ⟨the_parameter_sample_has_a_positive_physical_domain,
      by norm_num [originalThermalSample], by norm_num [originalThermalSample],
      by norm_num [originalThermalSample]⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem the_sample_realizes_the_derived_heat_and_literal_exponent_boundary :
    originalThermalSample.ReconstructedThermalResultsAt :=
  originalThermalSample.the_temperature_family_calculation_derives_heat_and_the_printed_exponent_boundary
    the_sample_has_actual_thermal_calculation_inputs

end Countermodels

end PhononRotonThermalReadout

/-- The original spectral sample and its temperature-dependent ideal-gas
reconstruction. The printed heat exponent is retained as a separate boundary. -/
structure OriginalPhononRotonThermodynamicReadout where
  thermalState : PhononRotonThermalReadout
  phononMomentumValue : Real
  phononEnergyValue : Real
  heliumAtomMassValue : Real
  rotonEnergyMinimumMomentumValue : Real
  rotonMomentumValue : Real
  rotonEnergyValue : Real
  phononThresholdValue : Real
  rotonThresholdValue : Real
  selectedFlowSpeedValue : Real

namespace OriginalPhononRotonThermodynamicReadout

abbrev soundSpeedValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.parameters.soundSpeed

abbrev rotonGapValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.parameters.rotonGap

abbrev rotonEffectiveMassValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.parameters.rotonEffectiveMass

abbrev boltzmannConstantValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.parameters.boltzmannConstant

abbrev temperatureValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.temperature

noncomputable def phononHeatCoefficientValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  4 * readout.thermalState.parameters.phononEnergyCoefficient

noncomputable def phononHeatCapacityValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.phononSpecificHeatAt readout.temperatureValue

def rotonPopulationValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.rotonNumberPerMassAt readout.temperatureValue

noncomputable def rotonHeatCoefficientValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.boltzmannConstantValue *
    ((readout.thermalState.parameters.gapTemperature / readout.temperatureValue) ^ 2 +
      3 * (readout.thermalState.parameters.gapTemperature / readout.temperatureValue) + 15 / 4)

noncomputable def rotonHeatCapacityValue (readout : OriginalPhononRotonThermodynamicReadout) : Real :=
  readout.thermalState.rotonSpecificHeatAt readout.temperatureValue

def HasOriginalPhononAndZeroMomentumRotonDispersion
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  0 < readout.soundSpeedValue ∧
    0 < readout.phononMomentumValue ∧
      readout.phononEnergyValue =
        readout.soundSpeedValue * readout.phononMomentumValue ∧
        0 < readout.rotonGapValue ∧
          0 < readout.rotonEffectiveMassValue ∧
            readout.rotonEnergyMinimumMomentumValue = 0 ∧
              0 < readout.rotonMomentumValue ∧
                readout.rotonEnergyValue =
                  readout.rotonGapValue +
                    readout.rotonMomentumValue ^ 2 /
                      (2 * readout.rotonEffectiveMassValue)

def HasOriginalAttainedPhononAndRotonWallThresholds
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  0 < readout.phononThresholdValue ∧
    0 < readout.rotonThresholdValue ∧
      readout.phononThresholdValue = readout.soundSpeedValue ∧
        readout.rotonThresholdValue ^ 2 =
          2 * readout.rotonGapValue / readout.rotonEffectiveMassValue ∧
          readout.rotonMomentumValue =
            readout.rotonEffectiveMassValue * readout.rotonThresholdValue ∧
            readout.rotonEnergyValue / readout.rotonMomentumValue =
              readout.rotonThresholdValue ∧
              0 ≤ readout.selectedFlowSpeedValue ∧
                readout.selectedFlowSpeedValue < readout.phononThresholdValue ∧
                  readout.selectedFlowSpeedValue < readout.rotonThresholdValue

def MeasuredParameterRangesAt
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  0 < readout.heliumAtomMassValue /\
    8 ≤ readout.rotonGapValue / readout.boltzmannConstantValue /\
      readout.rotonGapValue / readout.boltzmannConstantValue ≤ 9 /\
        7 ≤ readout.rotonEffectiveMassValue / readout.heliumAtomMassValue /\
          readout.rotonEffectiveMassValue / readout.heliumAtomMassValue ≤ 8

/-- Heat is reconstructed from the same energy families. This does not assert
the incompatible literal quartic heat law printed on p. 357. -/
def HasOriginalDiluteLowTemperatureHeatCapacity
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  readout.thermalState.ReconstructedThermalResultsAt /\ readout.MeasuredParameterRangesAt

def OriginalThermalCalculationInputsAt
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  readout.HasOriginalPhononAndZeroMomentumRotonDispersion /\
    readout.thermalState.ThermalCalculationInputsAt /\ readout.MeasuredParameterRangesAt

def RetainsOriginalSpectrumThresholdAndThermodynamics
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  readout.HasOriginalPhononAndZeroMomentumRotonDispersion ∧
    readout.HasOriginalAttainedPhononAndRotonWallThresholds ∧
      readout.HasOriginalDiluteLowTemperatureHeatCapacity

/-- The thermal branch retains the spectrum and dilute-gas calculation only;
the independent absolute-zero wall threshold is not a thermal premise. -/
def RetainsOriginalSpectrumAndLowTemperatureThermodynamics
    (readout : OriginalPhononRotonThermodynamicReadout) : Prop :=
  readout.HasOriginalPhononAndZeroMomentumRotonDispersion ∧
    readout.HasOriginalDiluteLowTemperatureHeatCapacity

theorem the_temperature_families_derive_the_original_thermal_reconstruction
    (readout : OriginalPhononRotonThermodynamicReadout)
    (calculation : readout.OriginalThermalCalculationInputsAt) :
    readout.RetainsOriginalSpectrumAndLowTemperatureThermodynamics :=
  ⟨calculation.1, readout.thermalState
      |>.the_temperature_family_calculation_derives_heat_and_the_printed_exponent_boundary calculation.2.1,
    calculation.2.2⟩

noncomputable def physicalOriginalQuadraticRotonAndLowTemperatureGas :
    OriginalPhononRotonThermodynamicReadout where
  thermalState := PhononRotonThermalReadout.Countermodels.originalThermalSample
  phononMomentumValue := 8
  phononEnergyValue := 24
  heliumAtomMassValue := 1 / 2
  rotonEnergyMinimumMomentumValue := 0
  rotonMomentumValue := 8
  rotonEnergyValue := 16
  phononThresholdValue := 3
  rotonThresholdValue := 2
  selectedFlowSpeedValue := 1

theorem original_zero_momentum_roton_threshold_and_dilute_heat_laws_are_inhabited :
    physicalOriginalQuadraticRotonAndLowTemperatureGas
      |>.RetainsOriginalSpectrumThresholdAndThermodynamics := by
  refine ⟨?_, ?_, PhononRotonThermalReadout.Countermodels.the_sample_realizes_the_derived_heat_and_literal_exponent_boundary, ?_⟩
  · norm_num [HasOriginalPhononAndZeroMomentumRotonDispersion,
      physicalOriginalQuadraticRotonAndLowTemperatureGas,
      PhononRotonThermalReadout.Countermodels.originalThermalSample,
      PhononRotonThermalReadout.Countermodels.originalParameterSample]
    change (16 : Real) = 8 + 8
    norm_num
  · norm_num [HasOriginalAttainedPhononAndRotonWallThresholds,
      physicalOriginalQuadraticRotonAndLowTemperatureGas,
      PhononRotonThermalReadout.Countermodels.originalThermalSample,
      PhononRotonThermalReadout.Countermodels.originalParameterSample]
    change (4 : Real) = 4 ∧ (2 : Real) = 2
    norm_num
  · norm_num [MeasuredParameterRangesAt, physicalOriginalQuadraticRotonAndLowTemperatureGas,
      PhononRotonThermalReadout.Countermodels.originalThermalSample,
      PhononRotonThermalReadout.Countermodels.originalParameterSample]
    change (7 : Real) ≤ 8 ∧ (8 : Real) ≤ 8
    norm_num

end OriginalPhononRotonThermodynamicReadout

/-- Uniform thermodynamic coefficients and two distinct probes: axial transport
and vessel rotation. Currents and inertia are calculated, not supplied outputs. -/
structure OriginalTwoMotionCounterflowReadout where
  totalDensityValue : Real
  normalDensityValue : Real
  superfluidDensityValue : Real
  temperatureValue : Real
  specificEntropyValue : Real
  normalVelocityValue : Real
  superfluidVelocityValue : Real
  wallAngularVelocityValue : Real
  normalAngularVelocityValue : Real
  superfluidAngularVelocityValue : Real
  geometryMomentValue : Real
  absoluteZeroTotalDensityValue : Real
  absoluteZeroNormalDensityValue : Real
  lambdaPointTotalDensityValue : Real
  lambdaPointNormalDensityValue : Real

namespace OriginalTwoMotionCounterflowReadout

def HasTwoMotionMassFractions (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  0 < readout.normalDensityValue /\
    0 < readout.superfluidDensityValue /\
      readout.totalDensityValue = readout.normalDensityValue + readout.superfluidDensityValue

def TransportDomainAt (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  readout.HasTwoMotionMassFractions /\ 0 < readout.temperatureValue /\ 0 < readout.specificEntropyValue

def entropyDensityValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.totalDensityValue * readout.specificEntropyValue

def massCurrentValueAt (readout : OriginalTwoMotionCounterflowReadout) (normalVelocity superfluidVelocity : Real) : Real :=
  readout.normalDensityValue * normalVelocity + readout.superfluidDensityValue * superfluidVelocity

def entropyCurrentValueAt (readout : OriginalTwoMotionCounterflowReadout) (normalVelocity _superfluidVelocity : Real) : Real :=
  readout.entropyDensityValue * normalVelocity

/-- The reversible thermal part of the energy flux in the selected frame,
not the full nonlinear energy current. -/
def thermalCurrentValueAt (readout : OriginalTwoMotionCounterflowReadout) (normalVelocity superfluidVelocity : Real) : Real :=
  readout.temperatureValue * readout.entropyCurrentValueAt normalVelocity superfluidVelocity

def massCurrentValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.massCurrentValueAt readout.normalVelocityValue readout.superfluidVelocityValue

def entropyCurrentValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.entropyCurrentValueAt readout.normalVelocityValue readout.superfluidVelocityValue

def normalHeatCurrentValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.thermalCurrentValueAt readout.normalVelocityValue readout.superfluidVelocityValue

def superfluidHeatCurrentValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.thermalCurrentValueAt 0 readout.superfluidVelocityValue

noncomputable def barycentricVelocityValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.massCurrentValue / readout.totalDensityValue

noncomputable def heatCurrentRelativeToMassFlowValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.temperatureValue *
    (readout.entropyCurrentValue - readout.entropyDensityValue * readout.barycentricVelocityValue)

/-- Leading-order nondissipative energy flux: chemical work and thermal transport. -/
def linearEnergyCurrentValue (readout : OriginalTwoMotionCounterflowReadout) (chemicalPotentialPerMass : Real) : Real :=
  chemicalPotentialPerMass * readout.massCurrentValue + readout.normalHeatCurrentValue

def boosted (readout : OriginalTwoMotionCounterflowReadout) (frameVelocity : Real) : OriginalTwoMotionCounterflowReadout :=
  { readout with
    normalVelocityValue := readout.normalVelocityValue - frameVelocity
    superfluidVelocityValue := readout.superfluidVelocityValue - frameVelocity }

noncomputable def counterflowAt (readout : OriginalTwoMotionCounterflowReadout) (normalSpeed : Real) : OriginalTwoMotionCounterflowReadout :=
  { readout with
    normalVelocityValue := normalSpeed
    superfluidVelocityValue := -(readout.normalDensityValue * normalSpeed) / readout.superfluidDensityValue }

def angularMomentumValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.geometryMomentValue *
    (readout.normalDensityValue * readout.normalAngularVelocityValue +
      readout.superfluidDensityValue * readout.superfluidAngularVelocityValue)

def fullMomentOfInertiaValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.geometryMomentValue * readout.totalDensityValue

noncomputable def carriedMomentOfInertiaValue (readout : OriginalTwoMotionCounterflowReadout) : Real :=
  readout.angularMomentumValue / readout.wallAngularVelocityValue

def wallCarriedAngularMomentumValueAt (readout : OriginalTwoMotionCounterflowReadout) (wallSpeed : Real) : Real :=
  readout.geometryMomentValue * (readout.normalDensityValue * wallSpeed)

def RotatingVesselSetupAt (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  readout.HasTwoMotionMassFractions /\ 0 < readout.geometryMomentValue /\
    0 < readout.wallAngularVelocityValue /\
      readout.normalAngularVelocityValue = readout.wallAngularVelocityValue /\
        readout.superfluidAngularVelocityValue = 0

def TemperatureEndpointsAt (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  0 < readout.absoluteZeroTotalDensityValue /\ readout.absoluteZeroNormalDensityValue = 0 /\
    0 < readout.lambdaPointTotalDensityValue /\
      readout.lambdaPointNormalDensityValue = readout.lambdaPointTotalDensityValue

def RotatingResponseAt (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  0 < readout.carriedMomentOfInertiaValue /\
    readout.carriedMomentOfInertiaValue < readout.fullMomentOfInertiaValue /\
      readout.carriedMomentOfInertiaValue / readout.fullMomentOfInertiaValue =
        readout.normalDensityValue / readout.totalDensityValue

/-- An exact finite-atom assignment, not a claim about all possible microscopic
interpretations or about expectations of fluctuating particle numbers. -/
def ExactAtomPartitionAt (readout : OriginalTwoMotionCounterflowReadout) (atomCount : Nat) (atomMass volume : Real) : Prop :=
  0 < atomMass /\ 0 < volume /\
    ∃ normal : Finset (Fin atomCount),
      readout.normalDensityValue * volume = atomMass * normal.card /\
        readout.superfluidDensityValue * volume = atomMass * normalᶜ.card

theorem total_density_is_positive (readout : OriginalTwoMotionCounterflowReadout) (fractions : readout.HasTwoMotionMassFractions) :
    0 < readout.totalDensityValue := by
  rw [fractions.2.2]
  exact add_pos fractions.1 fractions.2.1

theorem mass_response_coefficients_are_actual_derivatives (readout : OriginalTwoMotionCounterflowReadout)
    (normalSpeed superfluidSpeed : Real) :
    HasDerivAt (fun velocity => readout.massCurrentValueAt velocity superfluidSpeed)
      readout.normalDensityValue normalSpeed /\
    HasDerivAt (fun velocity => readout.massCurrentValueAt normalSpeed velocity)
      readout.superfluidDensityValue superfluidSpeed := by
  constructor
  · simpa [massCurrentValueAt] using
      ((hasDerivAt_id normalSpeed).const_mul readout.normalDensityValue).add_const
        (readout.superfluidDensityValue * superfluidSpeed)
  · simpa [massCurrentValueAt] using
      ((hasDerivAt_id superfluidSpeed).const_mul readout.superfluidDensityValue).const_add
        (readout.normalDensityValue * normalSpeed)

theorem the_superfluid_velocity_does_not_transport_entropy (readout : OriginalTwoMotionCounterflowReadout)
    (normalSpeed firstSuperSpeed secondSuperSpeed : Real) :
    readout.entropyCurrentValueAt normalSpeed firstSuperSpeed =
      readout.entropyCurrentValueAt normalSpeed secondSuperSpeed := rfl

theorem a_clamped_normal_motion_carries_no_thermal_current (readout : OriginalTwoMotionCounterflowReadout) (superSpeed : Real) :
    readout.thermalCurrentValueAt 0 superSpeed = 0 := by
  simp [thermalCurrentValueAt, entropyCurrentValueAt]

theorem zero_mass_flux_identifies_heat_with_temperature_times_entropy_current
    (readout : OriginalTwoMotionCounterflowReadout) (zeroMass : readout.massCurrentValue = 0) :
    readout.heatCurrentRelativeToMassFlowValue =
      readout.temperatureValue * readout.entropyCurrentValue := by
  simp [heatCurrentRelativeToMassFlowValue, barycentricVelocityValue, zeroMass]

theorem zero_mass_flux_removes_chemical_work_from_the_linear_energy_current
    (readout : OriginalTwoMotionCounterflowReadout) (zeroMass : readout.massCurrentValue = 0) (chemicalPotential : Real) :
    readout.linearEnergyCurrentValue chemicalPotential =
      readout.temperatureValue * readout.entropyCurrentValue := by
  simp [linearEnergyCurrentValue, zeroMass, normalHeatCurrentValue,
    thermalCurrentValueAt, entropyCurrentValue]

theorem the_mass_current_has_the_galilean_transformation
    (readout : OriginalTwoMotionCounterflowReadout) (fractions : readout.HasTwoMotionMassFractions) (frameSpeed : Real) :
    (readout.boosted frameSpeed).massCurrentValue =
      readout.massCurrentValue - readout.totalDensityValue * frameSpeed := by
  simp only [boosted, massCurrentValue, massCurrentValueAt, fractions.2.2]
  ring

theorem the_entropy_current_has_the_galilean_transformation (readout : OriginalTwoMotionCounterflowReadout) (frameSpeed : Real) :
    (readout.boosted frameSpeed).entropyCurrentValue =
      readout.entropyCurrentValue - readout.entropyDensityValue * frameSpeed := by
  dsimp [boosted, entropyCurrentValue, entropyCurrentValueAt, entropyDensityValue]
  ring

theorem heat_relative_to_mass_flow_is_galilean_invariant
    (readout : OriginalTwoMotionCounterflowReadout) (fractions : readout.HasTwoMotionMassFractions) (frameSpeed : Real) :
    (readout.boosted frameSpeed).heatCurrentRelativeToMassFlowValue =
      readout.heatCurrentRelativeToMassFlowValue := by
  have positive := readout.total_density_is_positive fractions
  simp only [heatCurrentRelativeToMassFlowValue, barycentricVelocityValue,
    the_mass_current_has_the_galilean_transformation readout fractions,
    the_entropy_current_has_the_galilean_transformation]
  change readout.temperatureValue *
      (readout.entropyCurrentValue - readout.entropyDensityValue * frameSpeed -
        readout.entropyDensityValue * ((readout.massCurrentValue -
          readout.totalDensityValue * frameSpeed) / readout.totalDensityValue)) = _
  field_simp [ne_of_gt positive]
  ring

theorem counterflow_has_zero_mass_current (readout : OriginalTwoMotionCounterflowReadout)
    (fractions : readout.HasTwoMotionMassFractions) (normalSpeed : Real) :
    (readout.counterflowAt normalSpeed).massCurrentValue = 0 := by
  dsimp [counterflowAt, massCurrentValue, massCurrentValueAt]
  field_simp [ne_of_gt fractions.2.1]
  ring

theorem positive_normal_counterflow_carries_heat (readout : OriginalTwoMotionCounterflowReadout)
    (domain : readout.TransportDomainAt) (normalSpeed : Real) (positiveSpeed : 0 < normalSpeed) :
    0 < (readout.counterflowAt normalSpeed).entropyCurrentValue /\
      0 < (readout.counterflowAt normalSpeed).normalHeatCurrentValue := by
  have density := mul_pos (readout.total_density_is_positive domain.1) domain.2.2
  have entropy := mul_pos density positiveSpeed
  exact ⟨entropy, mul_pos domain.2.1 entropy⟩

theorem the_measured_carried_inertia_is_computed_from_angular_momentum
    (readout : OriginalTwoMotionCounterflowReadout) (setup : readout.RotatingVesselSetupAt) :
    readout.carriedMomentOfInertiaValue = readout.geometryMomentValue * readout.normalDensityValue := by
  dsimp [carriedMomentOfInertiaValue, angularMomentumValue]
  rw [setup.2.2.2.1, setup.2.2.2.2]
  simp only [mul_zero, add_zero]
  field_simp [ne_of_gt setup.2.2.1]

theorem wall_rotation_has_the_actual_normal_inertia_derivative
    (readout : OriginalTwoMotionCounterflowReadout) (wallSpeed : Real) :
    HasDerivAt readout.wallCarriedAngularMomentumValueAt
      (readout.geometryMomentValue * readout.normalDensityValue) wallSpeed := by
  simpa [wallCarriedAngularMomentumValueAt] using
    (((hasDerivAt_id wallSpeed).const_mul readout.normalDensityValue).const_mul readout.geometryMomentValue)

theorem rotating_setup_derives_the_reduced_inertia_and_normal_fraction
    (readout : OriginalTwoMotionCounterflowReadout) (setup : readout.RotatingVesselSetupAt) :
    readout.RotatingResponseAt := by
  have density := readout.total_density_is_positive setup.1
  have below : readout.normalDensityValue < readout.totalDensityValue := by
    rw [setup.1.2.2]
    linarith [setup.1.2.1]
  unfold RotatingResponseAt
  rw [readout.the_measured_carried_inertia_is_computed_from_angular_momentum setup]
  refine ⟨mul_pos setup.2.1 setup.1.1, ?_, ?_⟩
  · dsimp [fullMomentOfInertiaValue]
    nlinarith [setup.2.1]
  · dsimp [fullMomentOfInertiaValue]
    field_simp [ne_of_gt density, ne_of_gt setup.2.1]

noncomputable def physicalTwoMotionCounterflow : OriginalTwoMotionCounterflowReadout where
  totalDensityValue := 4
  normalDensityValue := 1
  superfluidDensityValue := 3
  temperatureValue := 2
  specificEntropyValue := 1 / 2
  normalVelocityValue := 3
  superfluidVelocityValue := -1
  wallAngularVelocityValue := 2
  normalAngularVelocityValue := 2
  superfluidAngularVelocityValue := 0
  geometryMomentValue := 3
  absoluteZeroTotalDensityValue := 5
  absoluteZeroNormalDensityValue := 0
  lambdaPointTotalDensityValue := 3
  lambdaPointNormalDensityValue := 3

theorem actual_counterflow_values :
    physicalTwoMotionCounterflow.TransportDomainAt /\ physicalTwoMotionCounterflow.massCurrentValue = 0 /\
      physicalTwoMotionCounterflow.entropyCurrentValue = 6 /\ physicalTwoMotionCounterflow.normalHeatCurrentValue = 12 /\
        physicalTwoMotionCounterflow.superfluidHeatCurrentValue = 0 := by
  norm_num [TransportDomainAt, HasTwoMotionMassFractions, physicalTwoMotionCounterflow,
    massCurrentValue, massCurrentValueAt, entropyCurrentValue, entropyCurrentValueAt,
    entropyDensityValue, normalHeatCurrentValue, superfluidHeatCurrentValue, thermalCurrentValueAt]
  change (2 : Real) * 3 = 6 /\ (2 : Real) * (2 * 3) = 12
  norm_num

theorem heat_current_is_not_entropy_current :
    physicalTwoMotionCounterflow.TransportDomainAt /\
      Not (physicalTwoMotionCounterflow.normalHeatCurrentValue = physicalTwoMotionCounterflow.entropyCurrentValue) := by
  refine ⟨actual_counterflow_values.1, ?_⟩
  rw [actual_counterflow_values.2.2.1, actual_counterflow_values.2.2.2.1]
  norm_num

theorem integral_mass_fractions_can_admit_an_exact_atom_partition :
    physicalTwoMotionCounterflow.HasTwoMotionMassFractions /\ physicalTwoMotionCounterflow.ExactAtomPartitionAt 4 1 1 := by
  refine ⟨actual_counterflow_values.1.1, by norm_num, by norm_num, {0}, ?_, ?_⟩
  · norm_num [physicalTwoMotionCounterflow]
  · norm_num [physicalTwoMotionCounterflow, Finset.card_compl]


abbrev PhononModes := Fin 3 × Bool

def phononMomentumComponent (axis : Fin 3) (mode : PhononModes) : Real :=
  if axis = mode.1 then (if mode.2 then 1 else -1) else 0

def phononMomentumSquared (mode : PhononModes) : Real :=
  ∑ axis, phononMomentumComponent axis mode ^ 2

noncomputable def phononEnergy (mode : PhononModes) : Real :=
  Real.log 3 * Real.sqrt (phononMomentumSquared mode)

noncomputable def phononOccupationAt (driftAxis : Fin 3) (velocity : Real) (mode : PhononModes) : Real :=
  (Real.exp (phononEnergy mode - phononMomentumComponent driftAxis mode * velocity) - 1)⁻¹

/-- Finite-volume momentum density, with beta = 1 and volume = 1.
No atom-mass denominator appears in this mass-current convention. -/
noncomputable def phononMassCurrentAt (axis driftAxis : Fin 3) (velocity : Real) : Real :=
  ∑ mode : PhononModes, phononMomentumComponent axis mode * phononOccupationAt driftAxis velocity mode

theorem phonon_modes_have_unit_momentum (mode : PhononModes) :
    phononMomentumSquared mode = 1 := by
  rcases mode with ⟨direction, sign⟩
  fin_cases direction <;> cases sign <;>
    norm_num [phononMomentumSquared, phononMomentumComponent, Fin.sum_univ_three] <;> rfl

theorem the_energy_uses_the_same_phonon_momentum (mode : PhononModes) :
    phononEnergy mode = Real.log 3 := by
  simp [phononEnergy, phonon_modes_have_unit_momentum]

theorem the_phonon_modes_have_half_occupation (axis : Fin 3) (mode : PhononModes) :
    phononOccupationAt axis 0 mode = 1 / 2 := by
  dsimp [phononOccupationAt]
  rw [the_energy_uses_the_same_phonon_momentum, mul_zero, sub_zero, Real.exp_log (by norm_num)]
  norm_num

theorem each_phonon_mode_has_the_actual_mass_current_derivative (axis driftAxis : Fin 3) (mode : PhononModes) :
    HasDerivAt (fun velocity =>
      phononMomentumComponent axis mode * phononOccupationAt driftAxis velocity mode)
      ((3 / 4 : Real) * phononMomentumComponent axis mode * phononMomentumComponent driftAxis mode) 0 := by
  have exponent := ((hasDerivAt_id (0 : Real)).const_mul
    (phononMomentumComponent driftAxis mode)).const_sub (phononEnergy mode)
  have exponential := (Real.hasDerivAt_exp _).comp 0 exponent
  have denominator : Real.exp (phononEnergy mode - phononMomentumComponent driftAxis mode * 0) - 1 ≠ 0 := by
    rw [the_energy_uses_the_same_phonon_momentum, mul_zero, sub_zero, Real.exp_log (by norm_num)]
    norm_num
  have calculation := ((exponential.sub_const 1).inv denominator).const_mul
    (phononMomentumComponent axis mode)
  convert calculation using 1
  simp only [Function.comp_apply, id_eq, the_energy_uses_the_same_phonon_momentum,
    mul_zero, sub_zero, mul_one, Real.exp_log (by norm_num : (0 : Real) < 3)]
  ring

theorem the_finite_phonon_gas_has_an_actual_isotropic_mass_response (axis driftAxis : Fin 3) :
    HasDerivAt (phononMassCurrentAt axis driftAxis) (if axis = driftAxis then (3 / 2 : Real) else 0) 0 := by
  have calculation := HasDerivAt.fun_sum (u := (Finset.univ : Finset PhononModes))
    (fun mode _ => each_phonon_mode_has_the_actual_mass_current_derivative axis driftAxis mode)
  have coefficient : (∑ mode : PhononModes,
      (3 / 4 : Real) * phononMomentumComponent axis mode * phononMomentumComponent driftAxis mode) =
        if axis = driftAxis then (3 / 2 : Real) else 0 := by
    fin_cases axis <;> fin_cases driftAxis <;>
      norm_num [phononMomentumComponent, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [coefficient] at calculation
  exact calculation

noncomputable def fractionalPhononResponse : OriginalTwoMotionCounterflowReadout :=
  { physicalTwoMotionCounterflow with
    totalDensityValue := 100
    normalDensityValue := deriv (phononMassCurrentAt 0 0) 0
    superfluidDensityValue := 100 - deriv (phononMassCurrentAt 0 0) 0
    temperatureValue := 1
    specificEntropyValue := (9 * Real.log 3 - 6 * Real.log 2) / 100
    normalVelocityValue := 0
    superfluidVelocityValue := 0
    wallAngularVelocityValue := 0
    normalAngularVelocityValue := 0
    superfluidAngularVelocityValue := 0 }

theorem the_phonon_normal_mass_is_computed_from_the_current :
    fractionalPhononResponse.normalDensityValue = 3 / 2 := by
  exact (the_finite_phonon_gas_has_an_actual_isotropic_mass_response 0 0).deriv

theorem the_fractional_phonon_response_has_positive_mass_fractions :
    fractionalPhononResponse.HasTwoMotionMassFractions := by
  have coefficient := the_phonon_normal_mass_is_computed_from_the_current
  change deriv (phononMassCurrentAt 0 0) 0 = (3 / 2 : Real) at coefficient
  norm_num [HasTwoMotionMassFractions, fractionalPhononResponse, coefficient]
  rfl

theorem an_actual_phonon_response_does_not_supply_an_exact_atom_partition :
    (fractionalPhononResponse.HasTwoMotionMassFractions /\
      ∀ axis driftAxis, HasDerivAt (phononMassCurrentAt axis driftAxis)
        (if axis = driftAxis then fractionalPhononResponse.normalDensityValue else 0) 0) /\
      Not (fractionalPhononResponse.ExactAtomPartitionAt 100 1 1) := by
  refine ⟨⟨the_fractional_phonon_response_has_positive_mass_fractions, ?_⟩, ?_⟩
  · intro axis driftAxis
    rw [the_phonon_normal_mass_is_computed_from_the_current]
    exact the_finite_phonon_gas_has_an_actual_isotropic_mass_response axis driftAxis
  · rintro ⟨_mass, _volume, normal, normalMass, _superMass⟩
    rw [the_phonon_normal_mass_is_computed_from_the_current] at normalMass
    have impossible : (2 : Real) * (normal.card : Real) = 3 := by linarith [normalMass]
    have integerImpossible : 2 * normal.card = 3 := by exact_mod_cast impossible
    omega

noncomputable def stationaryAxialTransport : OriginalTwoMotionCounterflowReadout :=
  { physicalTwoMotionCounterflow with normalVelocityValue := 0, superfluidVelocityValue := 0 }

theorem rotating_statistics_does_not_supply_axial_counterflow :
    (stationaryAxialTransport.RotatingVesselSetupAt /\
      stationaryAxialTransport.RotatingResponseAt /\ stationaryAxialTransport.TemperatureEndpointsAt) /\
        Not (0 < stationaryAxialTransport.normalHeatCurrentValue) := by
  have setup : stationaryAxialTransport.RotatingVesselSetupAt := by
    norm_num [RotatingVesselSetupAt, HasTwoMotionMassFractions, stationaryAxialTransport, physicalTwoMotionCounterflow]
  refine ⟨⟨setup, stationaryAxialTransport.rotating_setup_derives_the_reduced_inertia_and_normal_fraction setup, ?_⟩, ?_⟩
  · norm_num [TemperatureEndpointsAt, stationaryAxialTransport, physicalTwoMotionCounterflow]
  · norm_num [normalHeatCurrentValue, thermalCurrentValueAt, entropyCurrentValueAt, stationaryAxialTransport]

noncomputable def clampedNormalMotion : OriginalTwoMotionCounterflowReadout :=
  { physicalTwoMotionCounterflow with normalVelocityValue := 0, superfluidVelocityValue := 1 }

theorem a_clamped_normal_motion_can_transport_mass_without_entropy_or_thermal_flux :
    clampedNormalMotion.massCurrentValue = 3 /\
      clampedNormalMotion.entropyCurrentValue = 0 /\ clampedNormalMotion.normalHeatCurrentValue = 0 /\
        clampedNormalMotion.heatCurrentRelativeToMassFlowValue = -3 := by
  norm_num [clampedNormalMotion, physicalTwoMotionCounterflow, massCurrentValue, massCurrentValueAt,
    entropyCurrentValue, entropyCurrentValueAt, entropyDensityValue,
    normalHeatCurrentValue, thermalCurrentValueAt, heatCurrentRelativeToMassFlowValue,
    barycentricVelocityValue]
  change (2 : Real) * (2 * (3 / 4)) = 3
  norm_num

theorem heatless_transport_in_the_wall_frame_is_not_heatless_in_every_frame :
    clampedNormalMotion.normalHeatCurrentValue = 0 /\
      Not ((clampedNormalMotion.boosted 1).normalHeatCurrentValue = 0) := by
  norm_num [clampedNormalMotion, physicalTwoMotionCounterflow, boosted, normalHeatCurrentValue,
    thermalCurrentValueAt, entropyCurrentValueAt, entropyDensityValue]
  change (2 : Real) ≠ 0
  norm_num


def RotatingInputsAt (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  readout.RotatingVesselSetupAt /\ readout.TemperatureEndpointsAt

def RetainsRotatingMassFractions (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  readout.RotatingVesselSetupAt /\ readout.TemperatureEndpointsAt /\ readout.RotatingResponseAt

def HasZeroMassCounterflowWithNonzeroHeat (readout : OriginalTwoMotionCounterflowReadout) : Prop :=
  readout.TransportDomainAt /\ readout.massCurrentValue = 0 /\ 0 < readout.normalHeatCurrentValue

theorem rotating_inputs_derive_the_retained_mass_fractions (readout : OriginalTwoMotionCounterflowReadout)
    (inputs : readout.RotatingInputsAt) : readout.RetainsRotatingMassFractions :=
  ⟨inputs.1, inputs.2, readout.rotating_setup_derives_the_reduced_inertia_and_normal_fraction inputs.1⟩

theorem positive_counterflow_has_the_original_transport_relations (readout : OriginalTwoMotionCounterflowReadout)
    (domain : readout.TransportDomainAt) (normalSpeed : Real) (positiveSpeed : 0 < normalSpeed) :
    (readout.counterflowAt normalSpeed).HasZeroMassCounterflowWithNonzeroHeat :=
  ⟨domain, readout.counterflow_has_zero_mass_current domain.1 normalSpeed,
    (readout.positive_normal_counterflow_carries_heat domain normalSpeed positiveSpeed).2⟩

/-- Constitutive comparison states with arbitrarily small velocities. This is
not a construction of a solution to the vessel's boundary-value problem. -/
noncomputable def smallCounterflowAt (readout : OriginalTwoMotionCounterflowReadout) (speedBound : Real) : OriginalTwoMotionCounterflowReadout :=
  { readout with
    normalVelocityValue := speedBound * readout.superfluidDensityValue / (2 * readout.totalDensityValue)
    superfluidVelocityValue := -(speedBound * readout.normalDensityValue / (2 * readout.totalDensityValue)) }

theorem small_counterflow_realizes_heat_transport_within_any_positive_speed_bound
    (readout : OriginalTwoMotionCounterflowReadout) (domain : readout.TransportDomainAt) (bound : Real) (positiveBound : 0 < bound) :
    (readout.smallCounterflowAt bound).HasZeroMassCounterflowWithNonzeroHeat /\
      |(readout.smallCounterflowAt bound).normalVelocityValue| < bound /\
        |(readout.smallCounterflowAt bound).superfluidVelocityValue| < bound := by
  have total := readout.total_density_is_positive domain.1
  have denominator : 0 < 2 * readout.totalDensityValue := mul_pos (by norm_num) total
  have normalPositive : 0 < bound * readout.superfluidDensityValue / (2 * readout.totalDensityValue) :=
    div_pos (mul_pos positiveBound domain.1.2.1) denominator
  have superMagnitudePositive : 0 < bound * readout.normalDensityValue / (2 * readout.totalDensityValue) :=
    div_pos (mul_pos positiveBound domain.1.1) denominator
  have normalBelow : bound * readout.superfluidDensityValue / (2 * readout.totalDensityValue) < bound := by
    apply (div_lt_iff₀ denominator).2
    nlinarith [domain.1.1, domain.1.2.1, domain.1.2.2]
  have superBelow : bound * readout.normalDensityValue / (2 * readout.totalDensityValue) < bound := by
    apply (div_lt_iff₀ denominator).2
    nlinarith [domain.1.1, domain.1.2.1, domain.1.2.2]
  refine ⟨⟨domain, ?_, ?_⟩, ?_, ?_⟩
  · dsimp [smallCounterflowAt, massCurrentValue, massCurrentValueAt]
    ring
  · exact mul_pos domain.2.1 (mul_pos (mul_pos total domain.2.2) normalPositive)
  · simpa only [smallCounterflowAt, abs_of_pos normalPositive] using normalBelow
  · simpa only [smallCounterflowAt, abs_neg, abs_of_pos superMagnitudePositive] using superBelow

theorem the_physical_control_has_rotating_inputs :
    physicalTwoMotionCounterflow.RotatingInputsAt := by
  norm_num [RotatingInputsAt, RotatingVesselSetupAt, HasTwoMotionMassFractions,
    TemperatureEndpointsAt, physicalTwoMotionCounterflow]

theorem the_physical_control_retains_rotating_mass_fractions :
    physicalTwoMotionCounterflow.RetainsRotatingMassFractions :=
  physicalTwoMotionCounterflow.rotating_inputs_derive_the_retained_mass_fractions the_physical_control_has_rotating_inputs

theorem the_physical_control_realizes_heat_counterflow :
    physicalTwoMotionCounterflow.HasZeroMassCounterflowWithNonzeroHeat := by
  refine ⟨actual_counterflow_values.1, actual_counterflow_values.2.1, ?_⟩
  rw [actual_counterflow_values.2.2.2.1]
  norm_num

end OriginalTwoMotionCounterflowReadout

open Filter
open scoped Topology

namespace PhononRotonThermalParameters

noncomputable def excitationSpecificEnergy (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  parameters.phononSpecificEnergy temperature + parameters.classicalRotonSpecificEnergy temperature

noncomputable def excitationSpecificFreeEnergy (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  -(parameters.phononSpecificEnergy temperature / 3) -
    parameters.boltzmannConstant * temperature * parameters.classicalRotonNumberPerMass temperature

noncomputable def excitationSpecificEntropy (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  -deriv parameters.excitationSpecificFreeEnergy temperature

noncomputable def excitationSpecificHeat (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  deriv parameters.excitationSpecificEnergy temperature

theorem the_excitation_free_energy_has_the_actual_entropy_derivative
    (parameters : PhononRotonThermalParameters) (temperature : Real)
    (positiveTemperature : 0 < temperature) :
    HasDerivAt parameters.excitationSpecificFreeEnergy
      (-((4 / 3 : Real) * parameters.phononEnergyCoefficient * temperature ^ 3 +
        parameters.classicalRotonNumberPerMass temperature * parameters.boltzmannConstant *
          (parameters.gapTemperature / temperature + 5 / 2))) temperature := by
  have phonon := (parameters.phonon_energy_has_the_cubic_temperature_derivative temperature).div_const 3
  have roton := ((hasDerivAt_id temperature).const_mul parameters.boltzmannConstant).mul
    (parameters.classical_roton_number_has_the_actual_temperature_derivative temperature positiveTemperature)
  convert phonon.neg.sub roton using 1
  simp only [id_eq, mul_one]
  field_simp [ne_of_gt positiveTemperature]
  ring

theorem entropy_is_derived_from_the_same_excitation_free_energy
    (parameters : PhononRotonThermalParameters) (temperature : Real)
    (positiveTemperature : 0 < temperature) :
    parameters.excitationSpecificEntropy temperature =
      (4 / 3 : Real) * parameters.phononEnergyCoefficient * temperature ^ 3 +
        parameters.classicalRotonNumberPerMass temperature * parameters.boltzmannConstant *
          (parameters.gapTemperature / temperature + 5 / 2) := by
  rw [excitationSpecificEntropy,
    (parameters.the_excitation_free_energy_has_the_actual_entropy_derivative temperature positiveTemperature).deriv]
  ring

theorem heat_is_derived_from_the_same_excitation_energy
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    parameters.excitationSpecificHeat temperature =
      4 * parameters.phononEnergyCoefficient * temperature ^ 3 +
        parameters.classicalRotonNumberPerMass temperature * parameters.boltzmannConstant *
          ((parameters.gapTemperature / temperature) ^ 2 +
            3 * (parameters.gapTemperature / temperature) + 15 / 4) := by
  exact ((parameters.phonon_energy_has_the_cubic_temperature_derivative temperature).add
    (parameters.classical_roton_energy_has_the_actual_temperature_derivative domain temperature positiveTemperature)).deriv

theorem the_same_free_energy_entropy_and_energy_satisfy_the_thermal_identity
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    parameters.excitationSpecificEnergy temperature =
      parameters.excitationSpecificFreeEnergy temperature +
        temperature * parameters.excitationSpecificEntropy temperature := by
  rw [parameters.entropy_is_derived_from_the_same_excitation_free_energy temperature positiveTemperature]
  dsimp [excitationSpecificEnergy, excitationSpecificFreeEnergy,
    phononSpecificEnergy, classicalRotonSpecificEnergy, gapTemperature]
  field_simp [ne_of_gt positiveTemperature, ne_of_gt domain.1]
  ring

theorem the_classical_roton_population_is_smaller_than_every_temperature_power
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) (power : Nat) :
    Tendsto (fun temperature => parameters.classicalRotonNumberPerMass temperature / temperature ^ power)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have gapPositive : 0 < parameters.gapTemperature :=
    div_pos domain.2.2.1 domain.1
  have scale : Tendsto (fun temperature : Real => parameters.gapTemperature / temperature)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero : Tendsto (fun temperature : Real => temperature⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) atTop).const_mul_atTop gapPositive
  have suppressed := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero power).comp scale
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
  have rootLimit := Real.continuous_sqrt.continuousAt.tendsto.comp temperatureLimit
  have prefactor := ((temperatureLimit.mul rootLimit).const_mul parameters.rotonPopulationPrefactor).div_const
    (parameters.gapTemperature ^ power)
  have limit := prefactor.mul suppressed
  simp only [Real.sqrt_zero, mul_zero, zero_div] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  dsimp [classicalRotonNumberPerMass, activationFactor]
  simp only [neg_div, div_pow]
  field_simp [ne_of_gt (show 0 < temperature from positive), ne_of_gt gapPositive]

noncomputable def normalMassFraction (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  (4 / 3 : Real) * parameters.phononSpecificEnergy temperature / parameters.soundSpeed ^ 2 +
    parameters.rotonEffectiveMass * parameters.classicalRotonNumberPerMass temperature

noncomputable def leadingNormalFractionCoefficient (parameters : PhononRotonThermalParameters) : Real :=
  (4 / 3 : Real) * parameters.phononEnergyCoefficient / parameters.soundSpeed ^ 2

noncomputable def secondSoundEstimateSquared (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  temperature * parameters.excitationSpecificEntropy temperature ^ 2 *
    (1 - parameters.normalMassFraction temperature) /
      (parameters.excitationSpecificHeat temperature * parameters.normalMassFraction temperature)

noncomputable def secondSoundEstimate (parameters : PhononRotonThermalParameters)
    (temperature : Real) : Real :=
  Real.sqrt (parameters.secondSoundEstimateSquared temperature)

theorem the_normal_mass_fraction_has_its_actual_phonon_leading_term
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto (fun temperature => parameters.normalMassFraction temperature / temperature ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds parameters.leadingNormalFractionCoefficient) := by
  have tail := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 4
  have result := (tail.const_mul parameters.rotonEffectiveMass).const_add parameters.leadingNormalFractionCoefficient
  simp only [mul_zero, add_zero] at result
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  dsimp [normalMassFraction, leadingNormalFractionCoefficient, phononSpecificEnergy]
  field_simp [ne_of_gt (show 0 < temperature from positive), ne_of_gt domain.2.1]

theorem entropy_has_the_actual_phonon_low_temperature_asymptotic
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto (fun temperature => parameters.excitationSpecificEntropy temperature / temperature ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 / 3 : Real) * parameters.phononEnergyCoefficient)) := by
  have tail3 := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 3
  have tail4 := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 4
  have result := (((tail4.const_mul parameters.gapTemperature).add (tail3.const_mul (5 / 2 : Real))).const_mul
    parameters.boltzmannConstant).const_add ((4 / 3 : Real) * parameters.phononEnergyCoefficient)
  simp only [mul_zero, add_zero] at result
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  rw [parameters.entropy_is_derived_from_the_same_excitation_free_energy temperature positive]
  field_simp [ne_of_gt (show 0 < temperature from positive)]

theorem heat_has_the_actual_phonon_low_temperature_asymptotic
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto (fun temperature => parameters.excitationSpecificHeat temperature / temperature ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * parameters.phononEnergyCoefficient)) := by
  have tail3 := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 3
  have tail4 := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 4
  have tail5 := parameters.the_classical_roton_population_is_smaller_than_every_temperature_power domain 5
  have result := ((((tail5.const_mul (parameters.gapTemperature ^ 2)).add
    (tail4.const_mul (3 * parameters.gapTemperature))).add
      (tail3.const_mul (15 / 4 : Real))).const_mul parameters.boltzmannConstant).const_add
        (4 * parameters.phononEnergyCoefficient)
  simp only [mul_zero, add_zero] at result
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  rw [parameters.heat_is_derived_from_the_same_excitation_energy domain temperature positive]
  field_simp [ne_of_gt (show 0 < temperature from positive)]

theorem the_same_normal_fraction_tends_to_zero
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto parameters.normalMassFraction (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
  have result := (parameters.the_normal_mass_fraction_has_its_actual_phonon_leading_term domain).mul
    (temperatureLimit.pow 4)
  simp only [zero_pow (by decide : 4 ≠ 0), mul_zero] at result
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt (show 0 < temperature from positive)))

theorem the_same_thermal_and_response_families_derive_the_squared_second_sound_limit
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto parameters.secondSoundEstimateSquared (nhdsWithin 0 (Set.Ioi 0))
      (nhds (parameters.soundSpeed ^ 2 / 3)) := by
  have entropyLimit := parameters.entropy_has_the_actual_phonon_low_temperature_asymptotic domain
  have heatLimit := parameters.heat_has_the_actual_phonon_low_temperature_asymptotic domain
  have normalLimit := parameters.the_normal_mass_fraction_has_its_actual_phonon_leading_term domain
  have superfluidLimit := (tendsto_const_nhds (x := (1 : Real))).sub
    (parameters.the_same_normal_fraction_tends_to_zero domain)
  have alphaPositive := (parameters.both_thermal_normalizations_are_positive domain).1
  have normalPositive : 0 < parameters.leadingNormalFractionCoefficient := by
    dsimp [leadingNormalFractionCoefficient]
    exact div_pos (mul_pos (by norm_num) alphaPositive) (sq_pos_of_pos domain.2.1)
  have result := ((entropyLimit.pow 2).mul superfluidLimit).div (heatLimit.mul normalLimit)
    (mul_ne_zero (ne_of_gt (mul_pos (by norm_num) alphaPositive)) (ne_of_gt normalPositive))
  have equality : (fun temperature =>
      (parameters.excitationSpecificEntropy temperature / temperature ^ 3) ^ 2 *
        (1 - parameters.normalMassFraction temperature) /
      ((parameters.excitationSpecificHeat temperature / temperature ^ 3) *
        (parameters.normalMassFraction temperature / temperature ^ 4))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      parameters.secondSoundEstimateSquared := by
    filter_upwards [self_mem_nhdsWithin] with temperature positive
    dsimp [secondSoundEstimateSquared]
    field_simp [ne_of_gt (show 0 < temperature from positive)]
  have transferred := result.congr' equality
  have coefficient : (((4 / 3 : Real) * parameters.phononEnergyCoefficient) ^ 2 * (1 - 0)) /
      ((4 * parameters.phononEnergyCoefficient) * parameters.leadingNormalFractionCoefficient) =
        parameters.soundSpeed ^ 2 / 3 := by
    dsimp [leadingNormalFractionCoefficient]
    field_simp [ne_of_gt alphaPositive, ne_of_gt domain.2.1]
    ring
  rw [coefficient] at transferred
  exact transferred

theorem the_same_thermal_and_response_families_derive_the_second_sound_limit
    (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt) :
    Tendsto parameters.secondSoundEstimate (nhdsWithin 0 (Set.Ioi 0))
      (nhds (parameters.soundSpeed / Real.sqrt 3)) := by
  have result := Real.continuous_sqrt.continuousAt.tendsto.comp
    (parameters.the_same_thermal_and_response_families_derive_the_squared_second_sound_limit domain)
  simpa only [Real.sqrt_div (sq_nonneg parameters.soundSpeed), Real.sqrt_sq (le_of_lt domain.2.1)] using result

end PhononRotonThermalParameters

namespace SoundPropagation

/-- Coefficients in density-temperature coordinates: the heat is at fixed
density and the pressure-density derivative is at fixed temperature. The
short source does not specify these held-variable conventions in equation (9). -/
@[ext] structure ThermodynamicState where
  normalDensity : Real
  superfluidDensity : Real
  temperature : Real
  entropyPerMass : Real
  heatPerMass : Real
  pressureDensityDerivative : Real
  pressureTemperatureDerivative : Real
  entropyDensityDerivative : Real

namespace ThermodynamicState

def totalDensity (state : ThermodynamicState) : Real :=
  state.normalDensity + state.superfluidDensity

def PhysicalDomainAt (state : ThermodynamicState) : Prop :=
  0 < state.normalDensity /\ 0 < state.superfluidDensity /\ 0 < state.temperature /\
    0 < state.entropyPerMass /\ 0 < state.heatPerMass /\ 0 < state.pressureDensityDerivative

noncomputable def secondSoundEstimateSquared (state : ThermodynamicState) : Real :=
  state.temperature * state.entropyPerMass ^ 2 * state.superfluidDensity /
    (state.heatPerMass * state.normalDensity)

noncomputable def characteristic (state : ThermodynamicState) (speedSquared : Real) : Real :=
  (speedSquared - state.pressureDensityDerivative) * (speedSquared - state.secondSoundEstimateSquared) +
    speedSquared * state.pressureTemperatureDerivative * state.entropyDensityDerivative * state.temperature /
      state.heatPerMass

noncomputable def adiabaticPressureDensityDerivative (state : ThermodynamicState) : Real :=
  state.pressureDensityDerivative - state.pressureTemperatureDerivative *
    state.entropyDensityDerivative * state.temperature / state.heatPerMass

noncomputable def isobaricHeatPerMass (state : ThermodynamicState) : Real :=
  state.heatPerMass - state.temperature * state.entropyDensityDerivative *
    state.pressureTemperatureDerivative / state.pressureDensityDerivative

noncomputable def isobaricSecondSoundEstimateSquared (state : ThermodynamicState) : Real :=
  state.temperature * state.entropyPerMass ^ 2 * state.superfluidDensity /
    (state.isobaricHeatPerMass * state.normalDensity)

theorem the_coupled_characteristic_retains_adiabatic_and_isochoric_coefficients
    (state : ThermodynamicState) (speedSquared : Real) :
    state.characteristic speedSquared = speedSquared ^ 2 -
      (state.adiabaticPressureDensityDerivative + state.secondSoundEstimateSquared) * speedSquared +
      state.pressureDensityDerivative * state.secondSoundEstimateSquared := by
  dsimp [characteristic, adiabaticPressureDensityDerivative]
  ring

theorem the_thermodynamic_conventions_have_the_same_pressure_and_heat_ratio
    (state : ThermodynamicState) (domain : state.PhysicalDomainAt) :
    state.adiabaticPressureDensityDerivative * state.heatPerMass =
      state.pressureDensityDerivative * state.isobaricHeatPerMass := by
  dsimp [adiabaticPressureDensityDerivative, isobaricHeatPerMass]
  field_simp [ne_of_gt domain.2.2.2.2.1, ne_of_gt domain.2.2.2.2.2]

theorem the_isobaric_sound_estimate_retains_the_thermodynamic_ratio
    (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (positiveIsobaricHeat : 0 < state.isobaricHeatPerMass) :
    state.adiabaticPressureDensityDerivative * state.isobaricSecondSoundEstimateSquared =
      state.pressureDensityDerivative * state.secondSoundEstimateSquared := by
  have identity := state.the_thermodynamic_conventions_have_the_same_pressure_and_heat_ratio domain
  dsimp [isobaricSecondSoundEstimateSquared, secondSoundEstimateSquared]
  field_simp [ne_of_gt positiveIsobaricHeat, ne_of_gt domain.1, ne_of_gt domain.2.2.2.2.1]
  nlinarith [congrArg (fun value => state.temperature * state.entropyPerMass ^ 2 * state.superfluidDensity * value) identity]

theorem absent_thermal_mixing_identifies_the_held_variable_conventions
    (state : ThermodynamicState) (pressureDecoupled : state.pressureTemperatureDerivative = 0) :
    state.adiabaticPressureDensityDerivative = state.pressureDensityDerivative /\
      state.isobaricHeatPerMass = state.heatPerMass /\
      state.isobaricSecondSoundEstimateSquared = state.secondSoundEstimateSquared := by
  simp only [adiabaticPressureDensityDerivative, isobaricHeatPerMass,
    isobaricSecondSoundEstimateSquared, secondSoundEstimateSquared, pressureDecoupled,
    zero_mul, mul_zero, zero_div, sub_zero, and_self]

end ThermodynamicState

/-- A specific Helmholtz free energy supplies the thermodynamic derivatives.
This is a constitutive reconstruction, not a microscopic equation of state. -/
structure ThermodynamicPotential where
  specificFreeEnergy : Real -> Real -> Real

namespace ThermodynamicPotential

noncomputable def entropy (potential : ThermodynamicPotential) (density temperature : Real) : Real :=
  -deriv (potential.specificFreeEnergy density) temperature

noncomputable def energy (potential : ThermodynamicPotential) (density temperature : Real) : Real :=
  potential.specificFreeEnergy density temperature + temperature * potential.entropy density temperature

noncomputable def heat (potential : ThermodynamicPotential) (density temperature : Real) : Real :=
  deriv (potential.energy density) temperature

noncomputable def pressure (potential : ThermodynamicPotential) (density temperature : Real) : Real :=
  density ^ 2 * deriv (fun selectedDensity => potential.specificFreeEnergy selectedDensity temperature) density

noncomputable def state (potential : ThermodynamicPotential) (density normalDensity temperature : Real) :
    ThermodynamicState where
  normalDensity := normalDensity
  superfluidDensity := density - normalDensity
  temperature := temperature
  entropyPerMass := potential.entropy density temperature
  heatPerMass := potential.heat density temperature
  pressureDensityDerivative := deriv (fun selectedDensity => potential.pressure selectedDensity temperature) density
  pressureTemperatureDerivative := deriv (potential.pressure density) temperature
  entropyDensityDerivative := deriv (fun selectedDensity => potential.entropy selectedDensity temperature) density

def ThermalDifferentiabilityAt (potential : ThermodynamicPotential) (density temperature : Real) : Prop :=
  DifferentiableAt Real (potential.specificFreeEnergy density) temperature /\
    DifferentiableAt Real (potential.entropy density) temperature

def ResponseRegularityAt (potential : ThermodynamicPotential) (density temperature : Real) : Prop :=
  potential.ThermalDifferentiabilityAt density temperature /\
    DifferentiableAt Real (fun selectedDensity => potential.pressure selectedDensity temperature) density /\
    DifferentiableAt Real (potential.pressure density) temperature /\
    DifferentiableAt Real (fun selectedDensity => potential.entropy selectedDensity temperature) density

theorem the_actual_thermal_derivatives_give_the_entropy_temperature_coefficient
    (potential : ThermodynamicPotential) (density temperature : Real)
    (positiveTemperature : 0 < temperature)
    (regularity : potential.ThermalDifferentiabilityAt density temperature) :
    deriv (potential.entropy density) temperature = potential.heat density temperature / temperature := by
  have calculation := regularity.1.hasDerivAt.add ((hasDerivAt_id temperature).mul regularity.2.hasDerivAt)
  have derivative : HasDerivAt (potential.energy density)
      (temperature * deriv (potential.entropy density) temperature) temperature := by
    convert calculation using 1
    dsimp [entropy]
    simp only [one_mul]
    ring
  rw [heat, derivative.deriv]
  field_simp [ne_of_gt positiveTemperature]

theorem the_state_coefficients_are_derivatives_of_one_potential
    (potential : ThermodynamicPotential) (density normalDensity temperature : Real) :
    (potential.state density normalDensity temperature).entropyPerMass =
        -deriv (potential.specificFreeEnergy density) temperature /\
      (potential.state density normalDensity temperature).heatPerMass =
        deriv (potential.energy density) temperature /\
      (potential.state density normalDensity temperature).pressureDensityDerivative =
        deriv (fun selectedDensity => potential.pressure selectedDensity temperature) density /\
      (potential.state density normalDensity temperature).pressureTemperatureDerivative =
        deriv (potential.pressure density) temperature /\
      (potential.state density normalDensity temperature).entropyDensityDerivative =
        deriv (fun selectedDensity => potential.entropy selectedDensity temperature) density := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Diagnostic separable equation of state; density is expressed in fixed
reference units, and the thermal function remains an actual function. -/
noncomputable def separablePotential (pressureCoefficient : Real) (thermalFreeEnergy : Real -> Real) :
    ThermodynamicPotential where
  specificFreeEnergy := fun density temperature => pressureCoefficient * Real.log density + thermalFreeEnergy temperature

theorem the_separable_entropy_is_the_actual_thermal_derivative
    (pressureCoefficient : Real) (thermalFreeEnergy : Real -> Real) (density temperature : Real) :
    (separablePotential pressureCoefficient thermalFreeEnergy).entropy density temperature =
      -deriv thermalFreeEnergy temperature := by
  simp only [entropy, separablePotential, deriv_const_add]

theorem the_separable_pressure_is_the_actual_density_derivative
    (pressureCoefficient : Real) (thermalFreeEnergy : Real -> Real) (density temperature : Real)
    (positiveDensity : 0 < density) :
    (separablePotential pressureCoefficient thermalFreeEnergy).pressure density temperature = pressureCoefficient * density := by
  have calculation := ((Real.hasDerivAt_log (ne_of_gt positiveDensity)).const_mul pressureCoefficient).add_const
    (thermalFreeEnergy temperature)
  dsimp [pressure, separablePotential]
  rw [calculation.deriv]
  field_simp [ne_of_gt positiveDensity]

theorem a_separable_free_energy_has_actual_pressure_and_density_entropy_derivatives
    (pressureCoefficient : Real) (thermalFreeEnergy : Real -> Real) (density temperature : Real)
    (positiveDensity : 0 < density) :
    HasDerivAt (fun selectedDensity => (separablePotential pressureCoefficient thermalFreeEnergy).pressure selectedDensity temperature)
      pressureCoefficient density /\
      HasDerivAt ((separablePotential pressureCoefficient thermalFreeEnergy).pressure density) 0 temperature /\
      HasDerivAt (fun selectedDensity => (separablePotential pressureCoefficient thermalFreeEnergy).entropy selectedDensity temperature) 0 density := by
  have densityDerivative : HasDerivAt
      (fun selectedDensity => (separablePotential pressureCoefficient thermalFreeEnergy).pressure selectedDensity temperature)
      pressureCoefficient density := by
    convert ((hasDerivAt_id density).const_mul pressureCoefficient).congr_of_eventuallyEq ?_ using 1
    · ring
    · filter_upwards [eventually_gt_nhds positiveDensity] with selectedDensity positive
      exact the_separable_pressure_is_the_actual_density_derivative pressureCoefficient thermalFreeEnergy _ _ positive
  have temperatureDerivative : HasDerivAt
      ((separablePotential pressureCoefficient thermalFreeEnergy).pressure density) 0 temperature := by
    apply (hasDerivAt_const temperature (pressureCoefficient * density)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun selectedTemperature =>
      the_separable_pressure_is_the_actual_density_derivative pressureCoefficient thermalFreeEnergy density selectedTemperature positiveDensity)
  have entropyDerivative : HasDerivAt
      (fun selectedDensity => (separablePotential pressureCoefficient thermalFreeEnergy).entropy selectedDensity temperature) 0 density := by
    apply (hasDerivAt_const density (-deriv thermalFreeEnergy temperature)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun selectedDensity =>
      the_separable_entropy_is_the_actual_thermal_derivative pressureCoefficient thermalFreeEnergy selectedDensity temperature)
  exact ⟨densityDerivative, temperatureDerivative, entropyDerivative⟩

theorem a_separable_free_energy_derives_the_decoupled_acoustic_coefficients
    (pressureCoefficient : Real) (thermalFreeEnergy : Real -> Real) (density normalDensity temperature : Real)
    (positiveDensity : 0 < density) :
    ((separablePotential pressureCoefficient thermalFreeEnergy).state density normalDensity temperature).pressureDensityDerivative =
        pressureCoefficient /\
      ((separablePotential pressureCoefficient thermalFreeEnergy).state density normalDensity temperature).pressureTemperatureDerivative = 0 /\
      ((separablePotential pressureCoefficient thermalFreeEnergy).state density normalDensity temperature).entropyDensityDerivative = 0 := by
  have derivatives := a_separable_free_energy_has_actual_pressure_and_density_entropy_derivatives
    pressureCoefficient thermalFreeEnergy density temperature positiveDensity
  exact ⟨derivatives.1.deriv, derivatives.2.1.deriv, derivatives.2.2.deriv⟩

end ThermodynamicPotential

structure LongitudinalMode where
  speed : Real
  densityAmplitude : Real
  temperatureAmplitude : Real
  normalVelocityAmplitude : Real
  superfluidVelocityAmplitude : Real

namespace LongitudinalMode

def massCurrentAmplitude (mode : LongitudinalMode) (state : ThermodynamicState) : Real :=
  state.normalDensity * mode.normalVelocityAmplitude +
    state.superfluidDensity * mode.superfluidVelocityAmplitude

def pressureAmplitude (mode : LongitudinalMode) (state : ThermodynamicState) : Real :=
  state.pressureDensityDerivative * mode.densityAmplitude +
    state.pressureTemperatureDerivative * mode.temperatureAmplitude

noncomputable def entropyAmplitude (mode : LongitudinalMode) (state : ThermodynamicState) : Real :=
  state.entropyDensityDerivative * mode.densityAmplitude +
    state.heatPerMass / state.temperature * mode.temperatureAmplitude

theorem a_constant_entropy_perturbation_uses_the_adiabatic_pressure_slope
    (mode : LongitudinalMode) (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (densityPerturbation : mode.densityAmplitude ≠ 0)
    (constantEntropy : mode.entropyAmplitude state = 0) :
    mode.pressureAmplitude state / mode.densityAmplitude = state.adiabaticPressureDensityDerivative := by
  dsimp [entropyAmplitude] at constantEntropy
  dsimp [pressureAmplitude, ThermodynamicState.adiabaticPressureDensityDerivative]
  field_simp [ne_of_gt domain.2.2.1] at constantEntropy
  field_simp [densityPerturbation, ne_of_gt domain.2.2.2.2.1]
  nlinarith [congrArg (fun value => state.pressureTemperatureDerivative * value) constantEntropy]

theorem a_constant_pressure_perturbation_uses_the_isobaric_heat
    (mode : LongitudinalMode) (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (temperaturePerturbation : mode.temperatureAmplitude ≠ 0)
    (constantPressure : mode.pressureAmplitude state = 0) :
    state.temperature * mode.entropyAmplitude state / mode.temperatureAmplitude = state.isobaricHeatPerMass := by
  dsimp [pressureAmplitude] at constantPressure
  dsimp [entropyAmplitude, ThermodynamicState.isobaricHeatPerMass]
  field_simp [temperaturePerturbation, ne_of_gt domain.2.2.1, ne_of_gt domain.2.2.2.2.2]
  nlinarith [congrArg (fun value => state.temperature * state.entropyDensityDerivative * value) constantPressure]

def LinearizedBalancesAt (mode : LongitudinalMode) (state : ThermodynamicState) : Prop :=
  mode.speed * mode.densityAmplitude = mode.massCurrentAmplitude state /\
    mode.speed * mode.massCurrentAmplitude state = mode.pressureAmplitude state /\
    mode.speed * mode.superfluidVelocityAmplitude =
      mode.pressureAmplitude state / state.totalDensity - state.entropyPerMass * mode.temperatureAmplitude /\
    mode.speed * (state.totalDensity * mode.entropyAmplitude state + state.entropyPerMass * mode.densityAmplitude) =
      state.totalDensity * state.entropyPerMass * mode.normalVelocityAmplitude

def PropagatingAt (mode : LongitudinalMode) (state : ThermodynamicState) : Prop :=
  state.PhysicalDomainAt /\ 0 < mode.speed /\
    (mode.densityAmplitude ≠ 0 \/ mode.temperatureAmplitude ≠ 0) /\ mode.LinearizedBalancesAt state

noncomputable def densityBranch (state : ThermodynamicState) : LongitudinalMode where
  speed := Real.sqrt state.pressureDensityDerivative
  densityAmplitude := 1
  temperatureAmplitude := 0
  normalVelocityAmplitude := Real.sqrt state.pressureDensityDerivative / state.totalDensity
  superfluidVelocityAmplitude := Real.sqrt state.pressureDensityDerivative / state.totalDensity

noncomputable def entropyBranch (state : ThermodynamicState) : LongitudinalMode where
  speed := Real.sqrt state.secondSoundEstimateSquared
  densityAmplitude := 0
  temperatureAmplitude := 1
  normalVelocityAmplitude := state.superfluidDensity * state.entropyPerMass /
    (state.normalDensity * Real.sqrt state.secondSoundEstimateSquared)
  superfluidVelocityAmplitude := -state.entropyPerMass / Real.sqrt state.secondSoundEstimateSquared

theorem decoupled_thermodynamics_constructs_a_nonzero_density_mode
    (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (pressureDecoupled : state.pressureTemperatureDerivative = 0)
    (entropyDecoupled : state.entropyDensityDerivative = 0) :
    (densityBranch state).PropagatingAt state := by
  have densityPositive : 0 < state.normalDensity + state.superfluidDensity := add_pos domain.1 domain.2.1
  have square := Real.sq_sqrt (le_of_lt domain.2.2.2.2.2)
  refine ⟨domain, Real.sqrt_pos.mpr domain.2.2.2.2.2, Or.inl (by norm_num [densityBranch]), ?_⟩
  dsimp [LinearizedBalancesAt, densityBranch, massCurrentAmplitude, pressureAmplitude, entropyAmplitude,
    ThermodynamicState.totalDensity]
  rw [pressureDecoupled, entropyDecoupled]
  simp only [mul_zero, add_zero, zero_add, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp [ne_of_gt densityPositive]
  all_goals nlinarith

theorem decoupled_thermodynamics_constructs_a_nonzero_entropy_mode
    (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (pressureDecoupled : state.pressureTemperatureDerivative = 0)
    (entropyDecoupled : state.entropyDensityDerivative = 0) :
    (entropyBranch state).PropagatingAt state := by
  have densityPositive : 0 < state.normalDensity + state.superfluidDensity := add_pos domain.1 domain.2.1
  have coefficientPositive : 0 < state.secondSoundEstimateSquared := by
    dsimp [ThermodynamicState.secondSoundEstimateSquared]
    exact div_pos (mul_pos (mul_pos domain.2.2.1 (sq_pos_of_pos domain.2.2.2.1)) domain.2.1)
      (mul_pos domain.2.2.2.2.1 domain.1)
  have speedPositive := Real.sqrt_pos.mpr coefficientPositive
  have square : (Real.sqrt state.secondSoundEstimateSquared) ^ 2 *
      (state.heatPerMass * state.normalDensity) =
      state.temperature * state.entropyPerMass ^ 2 * state.superfluidDensity :=
    (eq_div_iff (mul_ne_zero (ne_of_gt domain.2.2.2.2.1) (ne_of_gt domain.1))).mp
      (Real.sq_sqrt (le_of_lt coefficientPositive))
  have scaledSquare := congrArg (fun value => (state.normalDensity + state.superfluidDensity) * value) square
  refine ⟨domain, speedPositive, Or.inr (by norm_num [entropyBranch]), ?_⟩
  dsimp [LinearizedBalancesAt, entropyBranch, massCurrentAmplitude, pressureAmplitude, entropyAmplitude,
    ThermodynamicState.totalDensity]
  rw [pressureDecoupled, entropyDecoupled]
  simp only [mul_zero, add_zero, zero_add, mul_one, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp [ne_of_gt domain.1, ne_of_gt domain.2.2.1, ne_of_gt speedPositive, ne_of_gt densityPositive]
  all_goals nlinarith

theorem mass_and_momentum_balance_derive_the_density_wave
    (mode : LongitudinalMode) (state : ThermodynamicState) (balances : mode.LinearizedBalancesAt state) :
    mode.speed ^ 2 * mode.densityAmplitude = mode.pressureAmplitude state := by
  calc
    _ = mode.speed * (mode.speed * mode.densityAmplitude) := by ring
    _ = mode.speed * mode.massCurrentAmplitude state := by rw [balances.1]
    _ = _ := balances.2.1

theorem all_four_balances_derive_the_entropy_wave
    (mode : LongitudinalMode) (state : ThermodynamicState)
    (domain : state.PhysicalDomainAt) (balances : mode.LinearizedBalancesAt state) :
    state.normalDensity * mode.speed ^ 2 * mode.entropyAmplitude state =
      state.superfluidDensity * state.entropyPerMass ^ 2 * mode.temperatureAmplitude := by
  have densityPositive : 0 < state.totalDensity := add_pos domain.1 domain.2.1
  have massScaled := congrArg (fun value => state.entropyPerMass * value) balances.1
  have entropyBalance := balances.2.2.2
  have entropy : mode.speed * state.totalDensity * mode.entropyAmplitude state =
      state.superfluidDensity * state.entropyPerMass *
        (mode.normalVelocityAmplitude - mode.superfluidVelocityAmplitude) := by
    dsimp [massCurrentAmplitude, ThermodynamicState.totalDensity] at massScaled entropyBalance ⊢
    nlinarith
  have superfluidBalance := balances.2.2.1
  field_simp [ne_of_gt densityPositive] at superfluidBalance
  have momentumBalance := balances.2.1
  have relative : state.normalDensity * mode.speed *
      (mode.normalVelocityAmplitude - mode.superfluidVelocityAmplitude) =
        state.totalDensity * state.entropyPerMass * mode.temperatureAmplitude := by
    dsimp [massCurrentAmplitude, ThermodynamicState.totalDensity] at momentumBalance superfluidBalance ⊢
    nlinarith
  have multiplied : state.totalDensity *
      (state.normalDensity * mode.speed ^ 2 * mode.entropyAmplitude state) =
      state.totalDensity * (state.superfluidDensity * state.entropyPerMass ^ 2 * mode.temperatureAmplitude) := by
    calc
      _ = state.normalDensity * mode.speed *
          (mode.speed * state.totalDensity * mode.entropyAmplitude state) := by ring
      _ = state.normalDensity * mode.speed *
          (state.superfluidDensity * state.entropyPerMass *
            (mode.normalVelocityAmplitude - mode.superfluidVelocityAmplitude)) := by rw [entropy]
      _ = state.superfluidDensity * state.entropyPerMass *
          (state.normalDensity * mode.speed *
            (mode.normalVelocityAmplitude - mode.superfluidVelocityAmplitude)) := by ring
      _ = state.superfluidDensity * state.entropyPerMass *
          (state.totalDensity * state.entropyPerMass * mode.temperatureAmplitude) := by rw [relative]
      _ = _ := by ring
  exact mul_left_cancel₀ (ne_of_gt densityPositive) multiplied

theorem a_nonzero_propagating_mode_satisfies_the_coupled_sound_characteristic
    (mode : LongitudinalMode) (state : ThermodynamicState) (propagating : mode.PropagatingAt state) :
    state.characteristic (mode.speed ^ 2) = 0 := by
  have domain := propagating.1
  have densityWave := mode.mass_and_momentum_balance_derive_the_density_wave state propagating.2.2.2
  have entropyWave := mode.all_four_balances_derive_the_entropy_wave state domain propagating.2.2.2
  have first : (mode.speed ^ 2 - state.pressureDensityDerivative) * mode.densityAmplitude -
      state.pressureTemperatureDerivative * mode.temperatureAmplitude = 0 := by
    dsimp [pressureAmplitude] at densityWave
    linarith
  have second : mode.speed ^ 2 * state.entropyDensityDerivative * mode.densityAmplitude +
      (mode.speed ^ 2 * state.heatPerMass / state.temperature -
        state.superfluidDensity / state.normalDensity * state.entropyPerMass ^ 2) * mode.temperatureAmplitude = 0 := by
    dsimp [entropyAmplitude] at entropyWave
    field_simp [ne_of_gt domain.2.2.1] at entropyWave
    field_simp [ne_of_gt domain.2.2.1, ne_of_gt domain.1]
    nlinarith
  let determinant :=
    (mode.speed ^ 2 - state.pressureDensityDerivative) *
      (mode.speed ^ 2 * state.heatPerMass / state.temperature -
        state.superfluidDensity / state.normalDensity * state.entropyPerMass ^ 2) +
      state.pressureTemperatureDerivative * mode.speed ^ 2 * state.entropyDensityDerivative
  have zero : determinant = 0 := by
    rcases propagating.2.2.1 with densityNonzero | temperatureNonzero
    · have multiplied : determinant * mode.densityAmplitude = 0 := by
        dsimp [determinant]
        linear_combination
          (mode.speed ^ 2 * state.heatPerMass / state.temperature -
            state.superfluidDensity / state.normalDensity * state.entropyPerMass ^ 2) * first +
            state.pressureTemperatureDerivative * second
      exact (mul_eq_zero.mp multiplied).resolve_right densityNonzero
    · have multiplied : determinant * mode.temperatureAmplitude = 0 := by
        dsimp [determinant]
        linear_combination
          (mode.speed ^ 2 - state.pressureDensityDerivative) * second -
            (mode.speed ^ 2 * state.entropyDensityDerivative) * first
      exact (mul_eq_zero.mp multiplied).resolve_right temperatureNonzero
  have normalized : determinant = state.heatPerMass / state.temperature * state.characteristic (mode.speed ^ 2) := by
    dsimp [determinant, ThermodynamicState.characteristic, ThermodynamicState.secondSoundEstimateSquared]
    field_simp [ne_of_gt domain.1, ne_of_gt domain.2.2.1, ne_of_gt domain.2.2.2.2.1]
  rw [normalized] at zero
  exact (mul_eq_zero.mp zero).resolve_left
    (div_ne_zero (ne_of_gt domain.2.2.2.2.1) (ne_of_gt domain.2.2.1))

noncomputable def densityCouplingCorrection (mode : LongitudinalMode) (state : ThermodynamicState) : Real :=
  state.pressureTemperatureDerivative * mode.temperatureAmplitude / mode.densityAmplitude

noncomputable def entropyCouplingCorrection (mode : LongitudinalMode) (state : ThermodynamicState) : Real :=
  mode.speed ^ 2 * state.entropyDensityDerivative * mode.densityAmplitude * state.temperature /
    (state.heatPerMass * mode.temperatureAmplitude)

theorem the_density_wave_has_the_actual_first_sound_coupling_correction
    (mode : LongitudinalMode) (state : ThermodynamicState) (balances : mode.LinearizedBalancesAt state)
    (densityMode : mode.densityAmplitude ≠ 0) :
    mode.speed ^ 2 - state.pressureDensityDerivative = mode.densityCouplingCorrection state := by
  have wave := mode.mass_and_momentum_balance_derive_the_density_wave state balances
  dsimp [densityCouplingCorrection]
  apply (eq_div_iff densityMode).mpr
  dsimp [pressureAmplitude] at wave
  nlinarith

theorem the_entropy_wave_has_the_actual_second_sound_coupling_correction
    (mode : LongitudinalMode) (state : ThermodynamicState) (domain : state.PhysicalDomainAt)
    (balances : mode.LinearizedBalancesAt state) (thermalMode : mode.temperatureAmplitude ≠ 0) :
    mode.speed ^ 2 - state.secondSoundEstimateSquared = -mode.entropyCouplingCorrection state := by
  have wave := mode.all_four_balances_derive_the_entropy_wave state domain balances
  dsimp [entropyAmplitude] at wave
  field_simp [ne_of_gt domain.2.2.1] at wave
  dsimp [ThermodynamicState.secondSoundEstimateSquared, entropyCouplingCorrection]
  field_simp [ne_of_gt domain.1, ne_of_gt domain.2.2.2.2.1, thermalMode]
  nlinarith

theorem controlled_coupling_separates_the_two_actual_propagating_modes
    (first second : LongitudinalMode) (state : ThermodynamicState)
    (firstMode : first.PropagatingAt state) (secondMode : second.PropagatingAt state)
    (densityMode : first.densityAmplitude ≠ 0) (thermalMode : second.temperatureAmplitude ≠ 0)
    (smallCoupling : |first.densityCouplingCorrection state| + |second.entropyCouplingCorrection state| <
      state.pressureDensityDerivative - state.secondSoundEstimateSquared) :
    second.speed < first.speed := by
  have firstCorrection := first.the_density_wave_has_the_actual_first_sound_coupling_correction
    state firstMode.2.2.2 densityMode
  have secondCorrection := second.the_entropy_wave_has_the_actual_second_sound_coupling_correction
    state firstMode.1 secondMode.2.2.2 thermalMode
  have firstBound := neg_abs_le (first.densityCouplingCorrection state)
  have secondBound := neg_abs_le (second.entropyCouplingCorrection state)
  have squares : second.speed ^ 2 < first.speed ^ 2 := by
    linarith
  nlinarith [firstMode.2.1, secondMode.2.1]

noncomputable def profile (mode : LongitudinalMode) (waveNumber time position : Real) : Real :=
  Real.cos (waveNumber * (position - mode.speed * time))

noncomputable def balanceResidual (mode : LongitudinalMode) (waveNumber timeAmplitude spaceAmplitude time position : Real) : Real :=
  deriv (fun selectedTime => timeAmplitude * mode.profile waveNumber selectedTime position) time +
    deriv (fun selectedPosition => spaceAmplitude * mode.profile waveNumber time selectedPosition) position

def LinearWaveEquationsAt (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real) : Prop :=
  ∀ time position,
    mode.balanceResidual waveNumber mode.densityAmplitude (mode.massCurrentAmplitude state) time position = 0 /\
    mode.balanceResidual waveNumber (mode.massCurrentAmplitude state) (mode.pressureAmplitude state) time position = 0 /\
    mode.balanceResidual waveNumber mode.superfluidVelocityAmplitude
      (mode.pressureAmplitude state / state.totalDensity - state.entropyPerMass * mode.temperatureAmplitude) time position = 0 /\
    mode.balanceResidual waveNumber
      (state.totalDensity * mode.entropyAmplitude state + state.entropyPerMass * mode.densityAmplitude)
      (state.totalDensity * state.entropyPerMass * mode.normalVelocityAmplitude) time position = 0

theorem the_actual_wave_profile_has_its_time_derivative
    (mode : LongitudinalMode) (waveNumber time position : Real) :
    HasDerivAt (fun selectedTime => mode.profile waveNumber selectedTime position)
      (waveNumber * mode.speed * Real.sin (waveNumber * (position - mode.speed * time))) time := by
  have phase := (((hasDerivAt_id time).const_mul mode.speed).const_sub position).const_mul waveNumber
  convert phase.cos using 1
  dsimp
  ring

theorem the_actual_wave_profile_has_its_space_derivative
    (mode : LongitudinalMode) (waveNumber time position : Real) :
    HasDerivAt (fun selectedPosition => mode.profile waveNumber time selectedPosition)
      (-waveNumber * Real.sin (waveNumber * (position - mode.speed * time))) position := by
  have phase := ((hasDerivAt_id position).sub_const (mode.speed * time)).const_mul waveNumber
  convert phase.cos using 1
  dsimp
  ring

theorem the_actual_differential_residual_is_the_amplitude_balance
    (mode : LongitudinalMode) (waveNumber timeAmplitude spaceAmplitude time position : Real) :
    mode.balanceResidual waveNumber timeAmplitude spaceAmplitude time position =
      waveNumber * Real.sin (waveNumber * (position - mode.speed * time)) *
        (mode.speed * timeAmplitude - spaceAmplitude) := by
  rw [balanceResidual,
    ((mode.the_actual_wave_profile_has_its_time_derivative waveNumber time position).const_mul timeAmplitude).deriv,
    ((mode.the_actual_wave_profile_has_its_space_derivative waveNumber time position).const_mul spaceAmplitude).deriv]
  ring

theorem a_nonzero_wave_number_recovers_the_balance_from_the_actual_field
    (mode : LongitudinalMode) (waveNumber timeAmplitude spaceAmplitude : Real) (nonzeroWaveNumber : waveNumber ≠ 0)
    (equation : ∀ time position, mode.balanceResidual waveNumber timeAmplitude spaceAmplitude time position = 0) :
    mode.speed * timeAmplitude = spaceAmplitude := by
  have selected := equation 0 (Real.pi / (2 * waveNumber))
  rw [mode.the_actual_differential_residual_is_the_amplitude_balance] at selected
  have phase : waveNumber * (Real.pi / (2 * waveNumber) - mode.speed * 0) = Real.pi / 2 := by
    field_simp [nonzeroWaveNumber]
    ring
  rw [phase, Real.sin_pi_div_two, mul_one] at selected
  exact sub_eq_zero.mp ((mul_eq_zero.mp selected).resolve_left nonzeroWaveNumber)

theorem the_balances_are_equivalent_to_actual_nonzero_wave_number_equations
    (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real) (nonzeroWaveNumber : waveNumber ≠ 0) :
    mode.LinearizedBalancesAt state ↔ mode.LinearWaveEquationsAt state waveNumber := by
  constructor
  · intro balances time position
    simp only [the_actual_differential_residual_is_the_amplitude_balance,
      balances.1, balances.2.1, balances.2.2.1, balances.2.2.2, sub_self, mul_zero, and_self]
  · intro equations
    exact ⟨mode.a_nonzero_wave_number_recovers_the_balance_from_the_actual_field waveNumber _ _ nonzeroWaveNumber
        (fun time position => (equations time position).1),
      mode.a_nonzero_wave_number_recovers_the_balance_from_the_actual_field waveNumber _ _ nonzeroWaveNumber
        (fun time position => (equations time position).2.1),
      mode.a_nonzero_wave_number_recovers_the_balance_from_the_actual_field waveNumber _ _ nonzeroWaveNumber
        (fun time position => (equations time position).2.2.1),
      mode.a_nonzero_wave_number_recovers_the_balance_from_the_actual_field waveNumber _ _ nonzeroWaveNumber
        (fun time position => (equations time position).2.2.2)⟩

def PropagatingWaveAt (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real) : Prop :=
  state.PhysicalDomainAt /\ 0 < waveNumber /\ 0 < mode.speed /\
    (mode.densityAmplitude ≠ 0 \/ mode.temperatureAmplitude ≠ 0) /\
    mode.LinearWaveEquationsAt state waveNumber

theorem propagating_modes_are_realized_by_the_actual_wave_fields
    (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real) (positiveWaveNumber : 0 < waveNumber) :
    mode.PropagatingAt state ↔ mode.PropagatingWaveAt state waveNumber := by
  constructor
  · intro propagating
    exact ⟨propagating.1, positiveWaveNumber, propagating.2.1, propagating.2.2.1,
      (mode.the_balances_are_equivalent_to_actual_nonzero_wave_number_equations state waveNumber
        (ne_of_gt positiveWaveNumber)).mp propagating.2.2.2⟩
  · intro wave
    exact ⟨wave.1, wave.2.2.1, wave.2.2.2.1,
      (mode.the_balances_are_equivalent_to_actual_nonzero_wave_number_equations state waveNumber
        (ne_of_gt positiveWaveNumber)).mpr wave.2.2.2.2⟩

theorem a_propagating_wave_has_an_actual_nonconstant_density_or_temperature_field
    (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real)
    (wave : mode.PropagatingWaveAt state waveNumber) :
    (mode.densityAmplitude * mode.profile waveNumber 0 0 ≠
      mode.densityAmplitude * mode.profile waveNumber 0 (Real.pi / waveNumber)) \/
    (mode.temperatureAmplitude * mode.profile waveNumber 0 0 ≠
      mode.temperatureAmplitude * mode.profile waveNumber 0 (Real.pi / waveNumber)) := by
  have origin : mode.profile waveNumber 0 0 = 1 := by simp [profile]
  have phase : waveNumber * (Real.pi / waveNumber - mode.speed * 0) = Real.pi := by
    field_simp [ne_of_gt wave.2.1]
    ring
  have opposite : mode.profile waveNumber 0 (Real.pi / waveNumber) = -1 := by
    rw [profile, phase, Real.cos_pi]
  rw [origin, opposite]
  rcases wave.2.2.2.1 with density | temperature
  · left
    intro equal
    exact density (by linarith)
  · right
    intro equal
    exact temperature (by linarith)

/-- A comparison with an actual positive longitudinal normal-viscosity
coefficient, not a claim that the ideal wave solves dissipative hydrodynamics. -/
noncomputable def viscousMomentumResidual (mode : LongitudinalMode) (state : ThermodynamicState)
    (viscosity waveNumber time position : Real) : Real :=
  mode.balanceResidual waveNumber (mode.massCurrentAmplitude state) (mode.pressureAmplitude state) time position -
    viscosity * deriv (fun selectedPosition =>
      deriv (fun coordinate => mode.normalVelocityAmplitude * mode.profile waveNumber time coordinate) selectedPosition) position

theorem the_normal_velocity_field_has_its_actual_second_spatial_derivative
    (mode : LongitudinalMode) (waveNumber time position : Real) :
    HasDerivAt (fun selectedPosition =>
      deriv (fun coordinate => mode.normalVelocityAmplitude * mode.profile waveNumber time coordinate) selectedPosition)
      (-mode.normalVelocityAmplitude * waveNumber ^ 2 * mode.profile waveNumber time position) position := by
  have gradient : (fun selectedPosition =>
      deriv (fun coordinate => mode.normalVelocityAmplitude * mode.profile waveNumber time coordinate) selectedPosition) =
      (fun selectedPosition => (-mode.normalVelocityAmplitude * waveNumber) *
        Real.sin (waveNumber * (selectedPosition - mode.speed * time))) := by
    funext selectedPosition
    rw [((mode.the_actual_wave_profile_has_its_space_derivative waveNumber time selectedPosition).const_mul
      mode.normalVelocityAmplitude).deriv]
    ring
  rw [gradient]
  have phase := ((hasDerivAt_id position).sub_const (mode.speed * time)).const_mul waveNumber
  convert phase.sin.const_mul (-mode.normalVelocityAmplitude * waveNumber) using 1
  dsimp [profile]
  ring

theorem the_viscous_correction_is_from_the_actual_spatial_curvature
    (mode : LongitudinalMode) (state : ThermodynamicState) (viscosity waveNumber time position : Real) :
    mode.viscousMomentumResidual state viscosity waveNumber time position =
      mode.balanceResidual waveNumber (mode.massCurrentAmplitude state) (mode.pressureAmplitude state) time position +
        viscosity * waveNumber ^ 2 * mode.normalVelocityAmplitude * mode.profile waveNumber time position := by
  rw [viscousMomentumResidual, (mode.the_normal_velocity_field_has_its_actual_second_spatial_derivative waveNumber time position).deriv]
  ring

def scaledAmplitudes (mode : LongitudinalMode) (scale : Real) : LongitudinalMode where
  speed := mode.speed
  densityAmplitude := scale * mode.densityAmplitude
  temperatureAmplitude := scale * mode.temperatureAmplitude
  normalVelocityAmplitude := scale * mode.normalVelocityAmplitude
  superfluidVelocityAmplitude := scale * mode.superfluidVelocityAmplitude

theorem the_actual_field_is_bounded_by_its_amplitude
    (mode : LongitudinalMode) (amplitude waveNumber time position : Real) :
    |amplitude * mode.profile waveNumber time position| ≤ |amplitude| := by
  have profileBound : |mode.profile waveNumber time position| ≤ 1 :=
    abs_le.mpr (Real.cos_mem_Icc _)
  rw [abs_mul]
  nlinarith [abs_nonneg amplitude]

theorem amplitude_rescaling_preserves_all_four_linearized_balances
    (mode : LongitudinalMode) (state : ThermodynamicState) (scale : Real)
    (balances : mode.LinearizedBalancesAt state) : (mode.scaledAmplitudes scale).LinearizedBalancesAt state := by
  rcases balances with ⟨mass, momentum, potential, entropy⟩
  dsimp [LinearizedBalancesAt, scaledAmplitudes, massCurrentAmplitude, pressureAmplitude, entropyAmplitude] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination scale * mass
  · linear_combination scale * momentum
  · linear_combination scale * potential
  · linear_combination scale * entropy

theorem nonzero_amplitude_rescaling_preserves_a_propagating_mode
    (mode : LongitudinalMode) (state : ThermodynamicState) (scale : Real) (nonzeroScale : scale ≠ 0)
    (physical : mode.PropagatingAt state) : (mode.scaledAmplitudes scale).PropagatingAt state := by
  refine ⟨physical.1, physical.2.1, ?_,
    mode.amplitude_rescaling_preserves_all_four_linearized_balances state scale physical.2.2.2⟩
  rcases physical.2.2.1 with density | temperature
  · exact Or.inl (mul_ne_zero nonzeroScale density)
  · exact Or.inr (mul_ne_zero nonzeroScale temperature)

theorem nonzero_rescaling_does_not_change_the_computed_coupling_corrections
    (mode : LongitudinalMode) (state : ThermodynamicState) (scale : Real) (nonzeroScale : scale ≠ 0) :
    (mode.scaledAmplitudes scale).densityCouplingCorrection state = mode.densityCouplingCorrection state /\
      (mode.scaledAmplitudes scale).entropyCouplingCorrection state = mode.entropyCouplingCorrection state := by
  constructor
  · dsimp [densityCouplingCorrection, scaledAmplitudes]
    by_cases density : mode.densityAmplitude = 0
    · simp [density]
    · field_simp [nonzeroScale, density]
  · dsimp [entropyCouplingCorrection, scaledAmplitudes]
    by_cases thermal : state.heatPerMass * mode.temperatureAmplitude = 0
    · rcases mul_eq_zero.mp thermal with heat | temperature
      · simp [heat]
      · simp [temperature]
    · have factors := mul_ne_zero_iff.mp thermal
      field_simp [nonzeroScale, factors.1, factors.2]

/-- Each perturbation is compared with a bound of its own physical units;
only the resulting dimensionless ratios enter the common amplitude scale. -/
theorem actual_propagating_waves_admit_arbitrarily_small_perturbations
    (mode : LongitudinalMode) (state : ThermodynamicState) (waveNumber : Real)
    (physical : mode.PropagatingAt state) (positiveWaveNumber : 0 < waveNumber)
    (densityBound temperatureBound velocityBound : Real)
    (densityPositive : 0 < densityBound) (temperaturePositive : 0 < temperatureBound)
    (velocityPositive : 0 < velocityBound) :
    ∃ small : LongitudinalMode, small.speed = mode.speed /\ small.PropagatingWaveAt state waveNumber /\
      |small.densityAmplitude| < densityBound /\ |small.temperatureAmplitude| < temperatureBound /\
      |small.normalVelocityAmplitude| < velocityBound /\ |small.superfluidVelocityAmplitude| < velocityBound /\
      small.densityCouplingCorrection state = mode.densityCouplingCorrection state /\
      small.entropyCouplingCorrection state = mode.entropyCouplingCorrection state := by
  let denominator := 1 + |mode.densityAmplitude| / densityBound + |mode.temperatureAmplitude| / temperatureBound +
    |mode.normalVelocityAmplitude| / velocityBound + |mode.superfluidVelocityAmplitude| / velocityBound
  have densityRatio := div_nonneg (abs_nonneg mode.densityAmplitude) (le_of_lt densityPositive)
  have temperatureRatio := div_nonneg (abs_nonneg mode.temperatureAmplitude) (le_of_lt temperaturePositive)
  have normalRatio := div_nonneg (abs_nonneg mode.normalVelocityAmplitude) (le_of_lt velocityPositive)
  have superfluidRatio := div_nonneg (abs_nonneg mode.superfluidVelocityAmplitude) (le_of_lt velocityPositive)
  have positiveDenominator : 0 < denominator := by dsimp [denominator]; linarith
  let scale := 1 / denominator
  have positiveScale : 0 < scale := div_pos (by norm_num) positiveDenominator
  have normalized : scale * denominator = 1 := div_mul_cancel₀ _ (ne_of_gt positiveDenominator)
  have controlled (value bound : Real) (positiveBound : 0 < bound) (ratio : |value| / bound < denominator) :
      |scale * value| < bound := by
    rw [abs_mul, abs_of_pos positiveScale]
    have reduced : scale * (|value| / bound) < scale * denominator := by nlinarith
    rw [normalized] at reduced
    have divided : (scale * |value|) / bound < 1 := by simpa only [mul_div_assoc] using reduced
    simpa only [one_mul] using (div_lt_iff₀ positiveBound).mp divided
  have smallMode := mode.nonzero_amplitude_rescaling_preserves_a_propagating_mode state scale (ne_of_gt positiveScale) physical
  have coupling := mode.nonzero_rescaling_does_not_change_the_computed_coupling_corrections state scale (ne_of_gt positiveScale)
  refine ⟨mode.scaledAmplitudes scale, rfl,
    (LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ waveNumber positiveWaveNumber).mp smallMode,
    controlled mode.densityAmplitude densityBound densityPositive ?_,
    controlled mode.temperatureAmplitude temperatureBound temperaturePositive ?_,
    controlled mode.normalVelocityAmplitude velocityBound velocityPositive ?_,
    controlled mode.superfluidVelocityAmplitude velocityBound velocityPositive ?_, coupling.1, coupling.2⟩
  all_goals dsimp [denominator]
  all_goals linarith

end LongitudinalMode

structure AcousticFamily where
  stateAt : Real -> ThermodynamicState
  firstModeAt : Real -> LongitudinalMode
  secondModeAt : Real -> LongitudinalMode

namespace AcousticFamily

def PhysicalModesAt (family : AcousticFamily) (temperature : Real) : Prop :=
  (family.firstModeAt temperature).PropagatingAt (family.stateAt temperature) /\
    (family.secondModeAt temperature).PropagatingAt (family.stateAt temperature) /\
    (family.firstModeAt temperature).densityAmplitude ≠ 0 /\
    (family.secondModeAt temperature).temperatureAmplitude ≠ 0 /\
    (family.stateAt temperature).temperature = temperature

def ThermodynamicRealizationAt (family : AcousticFamily) (potential : ThermodynamicPotential)
    (density normalDensity : Real -> Real) : Prop :=
  ∀ temperature, family.stateAt temperature = potential.state (density temperature) (normalDensity temperature) temperature

noncomputable def firstCorrection (family : AcousticFamily) (temperature : Real) : Real :=
  (family.firstModeAt temperature).densityCouplingCorrection (family.stateAt temperature)

noncomputable def secondCorrection (family : AcousticFamily) (temperature : Real) : Real :=
  (family.secondModeAt temperature).entropyCouplingCorrection (family.stateAt temperature)

noncomputable def lambdaThermalPrefactor (family : AcousticFamily) (temperature : Real) : Real :=
  let state := family.stateAt temperature
  state.temperature * state.entropyPerMass ^ 2 / (state.heatPerMass * state.normalDensity)

theorem vanishing_pressure_coupling_transfers_the_limit_to_the_actual_first_mode
    (family : AcousticFamily) (approach : Filter Real) [NeBot approach] (coefficient : Real)
    (modes : ∀ᶠ temperature in approach, family.PhysicalModesAt temperature)
    (reference : Tendsto (fun temperature => (family.stateAt temperature).pressureDensityDerivative)
      approach (nhds coefficient))
    (coupling : Tendsto (fun temperature => |family.firstCorrection temperature|) approach (nhds 0)) :
    Tendsto (fun temperature => (family.firstModeAt temperature).speed) approach (nhds (Real.sqrt coefficient)) := by
  have correction : Tendsto family.firstCorrection approach (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using coupling)
  have combined := reference.add correction
  simp only [add_zero] at combined
  have squares : Tendsto (fun temperature => (family.firstModeAt temperature).speed ^ 2)
      approach (nhds coefficient) := by
    apply combined.congr'
    filter_upwards [modes] with temperature physical
    have identity := (family.firstModeAt temperature).the_density_wave_has_the_actual_first_sound_coupling_correction
      (family.stateAt temperature) physical.1.2.2.2 physical.2.2.1
    dsimp [firstCorrection]
    linarith
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  apply roots.congr'
  filter_upwards [modes] with temperature physical
  exact Real.sqrt_sq (le_of_lt physical.1.2.1)

theorem vanishing_entropy_coupling_transfers_the_limit_to_the_actual_second_mode
    (family : AcousticFamily) (approach : Filter Real) [NeBot approach] (coefficient : Real)
    (modes : ∀ᶠ temperature in approach, family.PhysicalModesAt temperature)
    (reference : Tendsto (fun temperature => (family.stateAt temperature).secondSoundEstimateSquared)
      approach (nhds coefficient))
    (coupling : Tendsto (fun temperature => |family.secondCorrection temperature|) approach (nhds 0)) :
    Tendsto (fun temperature => (family.secondModeAt temperature).speed) approach (nhds (Real.sqrt coefficient)) := by
  have correction : Tendsto family.secondCorrection approach (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using coupling)
  have combined := reference.sub correction
  simp only [sub_zero] at combined
  have squares : Tendsto (fun temperature => (family.secondModeAt temperature).speed ^ 2)
      approach (nhds coefficient) := by
    apply combined.congr'
    filter_upwards [modes] with temperature physical
    have identity := (family.secondModeAt temperature).the_entropy_wave_has_the_actual_second_sound_coupling_correction
      (family.stateAt temperature) physical.1.1 physical.2.1.2.2.2 physical.2.2.2.1
    dsimp [secondCorrection]
    linarith
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  apply roots.congr'
  filter_upwards [modes] with temperature physical
  exact Real.sqrt_sq (le_of_lt physical.2.1.2.1)

def PhononRotonThermalMatchingAt (family : AcousticFamily) (parameters : PhononRotonThermalParameters) : Prop :=
  ∀ᶠ temperature in nhdsWithin 0 (Set.Ioi 0),
    (family.stateAt temperature).temperature = temperature /\
    (family.stateAt temperature).normalDensity = parameters.massDensity * parameters.normalMassFraction temperature /\
    (family.stateAt temperature).superfluidDensity = parameters.massDensity * (1 - parameters.normalMassFraction temperature) /\
    (family.stateAt temperature).entropyPerMass = parameters.excitationSpecificEntropy temperature /\
    (family.stateAt temperature).heatPerMass = parameters.excitationSpecificHeat temperature

theorem the_same_thermal_and_response_matching_derives_the_reference_sound_limit
    (family : AcousticFamily) (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (matching : family.PhononRotonThermalMatchingAt parameters) :
    Tendsto (fun temperature => (family.stateAt temperature).secondSoundEstimateSquared)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (parameters.soundSpeed ^ 2 / 3)) := by
  apply (parameters.the_same_thermal_and_response_families_derive_the_squared_second_sound_limit domain).congr'
  filter_upwards [matching] with temperature same
  dsimp [ThermodynamicState.secondSoundEstimateSquared]
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2]
  dsimp [PhononRotonThermalParameters.secondSoundEstimateSquared]
  field_simp [ne_of_gt domain.2.2.2.2.2.1]

theorem source_thermal_scaling_and_vanishing_coupling_derive_both_actual_sound_limits
    (family : AcousticFamily) (parameters : PhononRotonThermalParameters) (domain : parameters.PhysicalDomainAt)
    (modes : ∀ᶠ temperature in nhdsWithin 0 (Set.Ioi 0), family.PhysicalModesAt temperature)
    (matching : family.PhononRotonThermalMatchingAt parameters)
    (pressure : Tendsto (fun temperature => (family.stateAt temperature).pressureDensityDerivative)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (parameters.soundSpeed ^ 2)))
    (firstMixing : Tendsto (fun temperature => |family.firstCorrection temperature|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (secondMixing : Tendsto (fun temperature => |family.secondCorrection temperature|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto (fun temperature => (family.firstModeAt temperature).speed)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds parameters.soundSpeed) /\
      Tendsto (fun temperature => (family.secondModeAt temperature).speed)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (parameters.soundSpeed / Real.sqrt 3)) := by
  constructor
  · simpa only [Real.sqrt_sq (le_of_lt domain.2.1)] using
      family.vanishing_pressure_coupling_transfers_the_limit_to_the_actual_first_mode
        (nhdsWithin 0 (Set.Ioi 0)) (parameters.soundSpeed ^ 2) modes pressure firstMixing
  · simpa only [Real.sqrt_div (sq_nonneg parameters.soundSpeed), Real.sqrt_sq (le_of_lt domain.2.1)] using
      family.vanishing_entropy_coupling_transfers_the_limit_to_the_actual_second_mode
        (nhdsWithin 0 (Set.Ioi 0)) (parameters.soundSpeed ^ 2 / 3) modes
        (family.the_same_thermal_and_response_matching_derives_the_reference_sound_limit parameters domain matching)
        secondMixing

theorem vanishing_superfluid_density_and_finite_thermal_prefactor_derive_zero_second_sound
    (family : AcousticFamily) (lambdaTemperature prefactorLimit : Real)
    (modes : ∀ᶠ temperature in nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature), family.PhysicalModesAt temperature)
    (density : Tendsto (fun temperature => (family.stateAt temperature).superfluidDensity)
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) (nhds 0))
    (thermal : Tendsto family.lambdaThermalPrefactor
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) (nhds prefactorLimit))
    (mixing : Tendsto (fun temperature => |family.secondCorrection temperature|)
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) (nhds 0)) :
    Tendsto (fun temperature => (family.secondModeAt temperature).speed)
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) (nhds 0) := by
  have product := thermal.mul density
  simp only [mul_zero] at product
  have reference : Tendsto (fun temperature => (family.stateAt temperature).secondSoundEstimateSquared)
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) (nhds 0) := by
    apply product.congr
    intro temperature
    dsimp [lambdaThermalPrefactor, ThermodynamicState.secondSoundEstimateSquared]
    ring
  simpa only [Real.sqrt_zero] using
    family.vanishing_entropy_coupling_transfers_the_limit_to_the_actual_second_mode
      (nhdsWithin lambdaTemperature (Set.Iio lambdaTemperature)) 0 modes reference mixing

end AcousticFamily

namespace Countermodels

/-- A leading-phonon diagnostic in fixed reference units, not a full helium
equation of state or a prediction of the physical lambda temperature. -/
noncomputable def leadingThermalFreeEnergy (temperature : Real) : Real :=
  -temperature ^ 4 / 64

noncomputable def leadingPotential : ThermodynamicPotential :=
  ThermodynamicPotential.separablePotential 4 leadingThermalFreeEnergy

theorem the_leading_free_energy_has_its_actual_derivative (temperature : Real) :
    HasDerivAt leadingThermalFreeEnergy (-temperature ^ 3 / 16) temperature := by
  convert (((hasDerivAt_id temperature).pow 4).neg.div_const 64) using 1
  simp only [id_eq]
  ring

theorem the_leading_entropy_comes_from_the_same_potential (density temperature : Real) :
    leadingPotential.entropy density temperature = temperature ^ 3 / 16 := by
  rw [leadingPotential, ThermodynamicPotential.the_separable_entropy_is_the_actual_thermal_derivative,
    (the_leading_free_energy_has_its_actual_derivative temperature).deriv]
  ring

theorem the_leading_energy_comes_from_the_same_potential (density temperature : Real) :
    leadingPotential.energy density temperature = 4 * Real.log density + 3 * temperature ^ 4 / 64 := by
  rw [ThermodynamicPotential.energy, the_leading_entropy_comes_from_the_same_potential]
  dsimp [leadingPotential, ThermodynamicPotential.separablePotential, leadingThermalFreeEnergy]
  ring

theorem the_leading_heat_is_the_derivative_of_the_same_energy (density temperature : Real) :
    leadingPotential.heat density temperature = 3 * temperature ^ 3 / 16 := by
  have calculation := ((((hasDerivAt_id temperature).pow 4).const_mul 3).div_const 64).const_add
    (4 * Real.log density)
  have energyDerivative : HasDerivAt (leadingPotential.energy density) (3 * temperature ^ 3 / 16) temperature := by
    convert calculation.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (the_leading_energy_comes_from_the_same_potential density)) using 1
    simp only [id_eq]
    ring
  exact energyDerivative.deriv

theorem the_leading_potential_has_actual_thermal_differentiability (density temperature : Real) :
    leadingPotential.ThermalDifferentiabilityAt density temperature := by
  have freeEnergy := (the_leading_free_energy_has_its_actual_derivative temperature).const_add (4 * Real.log density)
  have entropy := ((hasDerivAt_id temperature).pow 3).div_const 16
  exact ⟨freeEnergy.differentiableAt,
    (entropy.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (the_leading_entropy_comes_from_the_same_potential density))).differentiableAt⟩

theorem the_actual_potential_derives_the_entropy_coefficient_used_by_the_waves
    (density temperature : Real) (positiveTemperature : 0 < temperature) :
    deriv (leadingPotential.entropy density) temperature = leadingPotential.heat density temperature / temperature :=
  leadingPotential.the_actual_thermal_derivatives_give_the_entropy_temperature_coefficient density temperature
    positiveTemperature (the_leading_potential_has_actual_thermal_differentiability density temperature)

noncomputable def leadingState (normalDensity temperature : Real) : ThermodynamicState where
  normalDensity := normalDensity
  superfluidDensity := 4 - normalDensity
  temperature := temperature
  entropyPerMass := temperature ^ 3 / 16
  heatPerMass := 3 * temperature ^ 3 / 16
  pressureDensityDerivative := 4
  pressureTemperatureDerivative := 0
  entropyDensityDerivative := 0

theorem every_leading_state_is_realized_by_one_actual_potential (normalDensity temperature : Real) :
    leadingPotential.state 4 normalDensity temperature = leadingState normalDensity temperature := by
  have coefficients := ThermodynamicPotential.a_separable_free_energy_derives_the_decoupled_acoustic_coefficients
    4 leadingThermalFreeEnergy 4 normalDensity temperature (by norm_num)
  apply ThermodynamicState.ext
  · rfl
  · rfl
  · rfl
  · exact the_leading_entropy_comes_from_the_same_potential 4 temperature
  · exact the_leading_heat_is_the_derivative_of_the_same_energy 4 temperature
  · exact coefficients.1
  · exact coefficients.2.1
  · exact coefficients.2.2

noncomputable def leadingFamilyWithNormalDensity (normalDensity : Real -> Real) : AcousticFamily where
  stateAt := fun temperature => leadingPotential.state 4 (normalDensity temperature) temperature
  firstModeAt := fun temperature => LongitudinalMode.densityBranch
    (leadingPotential.state 4 (normalDensity temperature) temperature)
  secondModeAt := fun temperature => LongitudinalMode.entropyBranch
    (leadingPotential.state 4 (normalDensity temperature) temperature)

noncomputable def leadingPhononFamily : AcousticFamily :=
  leadingFamilyWithNormalDensity (fun temperature => temperature ^ 4 / 16)

/-- Keeps the thermal potential but deliberately changes the response scaling. -/
noncomputable def changedResponseFamily : AcousticFamily :=
  leadingFamilyWithNormalDensity (fun temperature => temperature ^ 2 / 4)

theorem the_two_families_retain_the_same_thermodynamic_potential :
    leadingPhononFamily.ThermodynamicRealizationAt leadingPotential (fun _ => 4) (fun temperature => temperature ^ 4 / 16) /\
      changedResponseFamily.ThermodynamicRealizationAt leadingPotential (fun _ => 4) (fun temperature => temperature ^ 2 / 4) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem a_positive_leading_state_has_both_actual_propagating_modes
    (normalDensity : Real -> Real) (temperature : Real)
    (positiveTemperature : 0 < temperature)
    (positiveNormal : 0 < normalDensity temperature) (positiveSuperfluid : normalDensity temperature < 4) :
    (leadingFamilyWithNormalDensity normalDensity).PhysicalModesAt temperature := by
  have domain : (leadingState (normalDensity temperature) temperature).PhysicalDomainAt := by
    refine ⟨positiveNormal, sub_pos.mpr positiveSuperfluid, positiveTemperature, ?_, ?_, by norm_num [leadingState]⟩
    · exact div_pos (pow_pos positiveTemperature 3) (by norm_num)
    · exact div_pos (mul_pos (by norm_num) (pow_pos positiveTemperature 3)) (by norm_num)
  have first := LongitudinalMode.decoupled_thermodynamics_constructs_a_nonzero_density_mode
    (leadingState (normalDensity temperature) temperature) domain rfl rfl
  have second := LongitudinalMode.decoupled_thermodynamics_constructs_a_nonzero_entropy_mode
    (leadingState (normalDensity temperature) temperature) domain rfl rfl
  simp only [AcousticFamily.PhysicalModesAt, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential]
  exact ⟨first, second, by norm_num [LongitudinalMode.densityBranch],
    by norm_num [LongitudinalMode.entropyBranch], rfl⟩

theorem both_families_have_the_same_complete_state_at_the_selected_temperature :
    leadingPhononFamily.stateAt 2 = changedResponseFamily.stateAt 2 := by
  norm_num [leadingPhononFamily, changedResponseFamily, leadingFamilyWithNormalDensity]

theorem both_families_have_two_physical_modes_at_the_selected_temperature :
    leadingPhononFamily.PhysicalModesAt 2 /\ changedResponseFamily.PhysicalModesAt 2 := by
  constructor
  · exact a_positive_leading_state_has_both_actual_propagating_modes
      (fun temperature => temperature ^ 4 / 16) 2 (by norm_num) (by norm_num) (by norm_num)
  · exact a_positive_leading_state_has_both_actual_propagating_modes
      (fun temperature => temperature ^ 2 / 4) 2 (by norm_num) (by norm_num) (by norm_num)

theorem both_families_have_the_same_two_nonzero_sound_speeds_at_the_selected_temperature :
    (leadingPhononFamily.firstModeAt 2).speed = 2 /\ (leadingPhononFamily.secondModeAt 2).speed = 1 /\
      (changedResponseFamily.firstModeAt 2).speed = 2 /\ (changedResponseFamily.secondModeAt 2).speed = 1 := by
  norm_num [leadingPhononFamily, changedResponseFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, leadingState,
    LongitudinalMode.densityBranch, LongitudinalMode.entropyBranch,
    ThermodynamicState.secondSoundEstimateSquared]
  rfl

theorem both_selected_modes_satisfy_actual_nonzero_wave_number_field_equations :
    (leadingPhononFamily.firstModeAt 2).PropagatingWaveAt (leadingPhononFamily.stateAt 2) 1 /\
      (leadingPhononFamily.secondModeAt 2).PropagatingWaveAt (leadingPhononFamily.stateAt 2) 1 := by
  have physical := both_families_have_two_physical_modes_at_the_selected_temperature.1
  exact ⟨(LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ 1 (by norm_num)).mp physical.1,
    (LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ 1 (by norm_num)).mp physical.2.1⟩

theorem the_leading_response_derives_its_actual_second_sound_formula
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    (leadingPhononFamily.secondModeAt temperature).speed = Real.sqrt ((4 / 3 : Real) * (1 - temperature ^ 4 / 64)) := by
  simp only [leadingPhononFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, LongitudinalMode.entropyBranch,
    ThermodynamicState.secondSoundEstimateSquared, leadingState]
  congr 1
  field_simp [ne_of_gt positiveTemperature]
  ring

theorem the_changed_response_derives_a_different_actual_second_sound_formula
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    (changedResponseFamily.secondModeAt temperature).speed = Real.sqrt (temperature ^ 2 / 3 * (1 - temperature ^ 2 / 16)) := by
  simp only [changedResponseFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, LongitudinalMode.entropyBranch,
    ThermodynamicState.secondSoundEstimateSquared, leadingState]
  congr 1
  field_simp [ne_of_gt positiveTemperature]
  ring

theorem the_leading_family_has_the_actual_phonon_sound_limit :
    Tendsto (fun temperature => (leadingPhononFamily.secondModeAt temperature).speed)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.sqrt 3)) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
  have squares := ((tendsto_const_nhds (x := (1 : Real))).sub ((temperatureLimit.pow 4).div_const 64)).const_mul (4 / 3 : Real)
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  norm_num [Real.sqrt_div (by norm_num : (0 : Real) ≤ 4)] at roots
  apply roots.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  exact (the_leading_response_derives_its_actual_second_sound_formula temperature positive).symm

theorem the_changed_response_family_has_zero_low_temperature_sound_limit :
    Tendsto (fun temperature => (changedResponseFamily.secondModeAt temperature).speed)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
  have squares := ((temperatureLimit.pow 2).div_const 3).mul
    ((tendsto_const_nhds (x := (1 : Real))).sub ((temperatureLimit.pow 2).div_const 16))
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  norm_num at roots
  apply roots.congr'
  filter_upwards [self_mem_nhdsWithin] with temperature positive
  exact (the_changed_response_derives_a_different_actual_second_sound_formula temperature positive).symm

theorem both_families_have_actual_propagating_modes_throughout_a_low_temperature_window :
    ∀ᶠ temperature in nhdsWithin 0 (Set.Ioi 0),
      leadingPhononFamily.PhysicalModesAt temperature /\ changedResponseFamily.PhysicalModesAt temperature := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_id.mono_left inf_le_left
  have upper := (tendsto_order.mp temperatureLimit).2 2 (by norm_num)
  filter_upwards [self_mem_nhdsWithin, upper] with temperature positive belowTwo
  have temperaturePositive : 0 < temperature := positive
  have squareBelow : temperature ^ 2 < 4 := by nlinarith
  have fourthBelow : temperature ^ 4 < 16 := by
    nlinarith [mul_self_lt_mul_self (sq_nonneg temperature) squareBelow]
  constructor
  · exact a_positive_leading_state_has_both_actual_propagating_modes
      (fun selectedTemperature => selectedTemperature ^ 4 / 16) temperature temperaturePositive
      (div_pos (pow_pos temperaturePositive 4) (by norm_num)) (by dsimp; linarith)
  · exact a_positive_leading_state_has_both_actual_propagating_modes
      (fun selectedTemperature => selectedTemperature ^ 2 / 4) temperature temperaturePositive
      (div_pos (pow_pos temperaturePositive 2) (by norm_num)) (by dsimp; linarith)

theorem the_same_finite_temperature_state_and_waves_do_not_fix_the_low_temperature_limit :
    leadingPhononFamily.stateAt 2 = changedResponseFamily.stateAt 2 /\
      leadingPhononFamily.PhysicalModesAt 2 /\ changedResponseFamily.PhysicalModesAt 2 /\
      ¬Tendsto (fun temperature => (changedResponseFamily.secondModeAt temperature).speed)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.sqrt 3)) := by
  refine ⟨both_families_have_the_same_complete_state_at_the_selected_temperature,
    both_families_have_two_physical_modes_at_the_selected_temperature.1,
    both_families_have_two_physical_modes_at_the_selected_temperature.2, ?_⟩
  intro claimed
  have equality := tendsto_nhds_unique the_changed_response_family_has_zero_low_temperature_sound_limit claimed
  have positive : (0 : Real) < 2 / Real.sqrt 3 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  linarith

theorem the_point_value_at_zero_is_not_the_leading_familys_one_sided_limit :
    (leadingPhononFamily.secondModeAt 0).speed = 0 /\
      (leadingPhononFamily.secondModeAt 0).speed ≠ 2 / Real.sqrt 3 := by
  have atZero : (leadingPhononFamily.secondModeAt 0).speed = 0 := by
    norm_num [leadingPhononFamily, leadingFamilyWithNormalDensity,
      every_leading_state_is_realized_by_one_actual_potential, leadingState,
      LongitudinalMode.entropyBranch, ThermodynamicState.secondSoundEstimateSquared]
    rfl
  refine ⟨atZero, ?_⟩
  rw [atZero]
  exact ne_of_lt (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))

noncomputable def leadingLambdaTemperature : Real := Real.sqrt 8

theorem the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four :
    0 < leadingLambdaTemperature /\ leadingLambdaTemperature ^ 4 = 64 := by
  have square := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 8)
  refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_⟩
  dsimp [leadingLambdaTemperature]
  nlinarith [sq_nonneg ((Real.sqrt 8) ^ 2 - 8)]

theorem the_leading_family_has_actual_modes_below_its_diagnostic_lambda_temperature :
    ∀ᶠ temperature in nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature),
      leadingPhononFamily.PhysicalModesAt temperature := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds leadingLambdaTemperature) :=
    tendsto_id.mono_left inf_le_left
  have positive := (tendsto_order.mp temperatureLimit).1 0
    the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four.1
  filter_upwards [positive, self_mem_nhdsWithin] with temperature temperaturePositive belowLambda
  have squareBelow : temperature ^ 2 < leadingLambdaTemperature ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self (le_of_lt temperaturePositive) belowLambda
  have fourthBelow : temperature ^ 4 < 64 := by
    have result := mul_self_lt_mul_self (sq_nonneg temperature) squareBelow
    nlinarith [the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four.2]
  exact a_positive_leading_state_has_both_actual_propagating_modes
    (fun selectedTemperature => selectedTemperature ^ 4 / 16) temperature temperaturePositive
    (div_pos (pow_pos temperaturePositive 4) (by norm_num)) (by dsimp; linarith)

theorem the_leading_superfluid_density_has_an_actual_zero_lambda_limit :
    Tendsto (fun temperature => (leadingPhononFamily.stateAt temperature).superfluidDensity)
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds 0) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds leadingLambdaTemperature) :=
    tendsto_id.mono_left inf_le_left
  have result := (tendsto_const_nhds (x := (4 : Real))).sub ((temperatureLimit.pow 4).div_const 16)
  rw [the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four.2] at result
  norm_num at result
  simpa only [leadingPhononFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, leadingState] using result

theorem the_leading_family_has_zero_actual_coupling (temperature : Real) :
    leadingPhononFamily.firstCorrection temperature = 0 /\ leadingPhononFamily.secondCorrection temperature = 0 := by
  simp only [AcousticFamily.firstCorrection, AcousticFamily.secondCorrection,
    leadingPhononFamily, leadingFamilyWithNormalDensity, every_leading_state_is_realized_by_one_actual_potential,
    LongitudinalMode.densityCouplingCorrection, LongitudinalMode.entropyCouplingCorrection,
    leadingState, zero_mul, mul_zero, zero_div, and_self]

theorem the_actual_lambda_prefactor_of_the_leading_family_is_finite :
    Tendsto leadingPhononFamily.lambdaThermalPrefactor
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds (1 / 3 : Real)) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature)
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds leadingLambdaTemperature) :=
    tendsto_id.mono_left inf_le_left
  have positive := (tendsto_order.mp temperatureLimit).1 0
    the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four.1
  apply (tendsto_const_nhds (x := (1 / 3 : Real))).congr'
  filter_upwards [positive] with temperature temperaturePositive
  simp only [AcousticFamily.lambdaThermalPrefactor, leadingPhononFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, leadingState]
  field_simp [ne_of_gt temperaturePositive]

theorem the_leading_second_sound_vanishes_as_an_actual_lambda_limit :
    Tendsto (fun temperature => (leadingPhononFamily.secondModeAt temperature).speed)
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds 0) := by
  apply leadingPhononFamily.vanishing_superfluid_density_and_finite_thermal_prefactor_derive_zero_second_sound leadingLambdaTemperature (1 / 3)
    the_leading_family_has_actual_modes_below_its_diagnostic_lambda_temperature
    the_leading_superfluid_density_has_an_actual_zero_lambda_limit
    the_actual_lambda_prefactor_of_the_leading_family_is_finite
  simpa only [(the_leading_family_has_zero_actual_coupling _).2, abs_zero] using
    (tendsto_const_nhds (x := (0 : Real)) : Tendsto (fun _ : Real => (0 : Real))
      (nhdsWithin leadingLambdaTemperature (Set.Iio leadingLambdaTemperature)) (nhds 0))

noncomputable def constantProfileWithWrongSpeed : LongitudinalMode :=
  { leadingPhononFamily.firstModeAt 2 with speed := 3 }

theorem a_zero_wave_number_does_not_enforce_the_propagation_balances :
    (leadingPhononFamily.stateAt 2).PhysicalDomainAt /\
      constantProfileWithWrongSpeed.LinearWaveEquationsAt (leadingPhononFamily.stateAt 2) 0 /\
      ¬constantProfileWithWrongSpeed.LinearizedBalancesAt (leadingPhononFamily.stateAt 2) := by
  refine ⟨both_families_have_two_physical_modes_at_the_selected_temperature.1.1.1, ?_, ?_⟩
  · intro time position
    simp only [LongitudinalMode.the_actual_differential_residual_is_the_amplitude_balance,
      zero_mul, and_self]
  · intro balance
    have densityWave := constantProfileWithWrongSpeed.mass_and_momentum_balance_derive_the_density_wave
      (leadingPhononFamily.stateAt 2) balance
    norm_num [constantProfileWithWrongSpeed, leadingPhononFamily, leadingFamilyWithNormalDensity,
      every_leading_state_is_realized_by_one_actual_potential, leadingState,
      LongitudinalMode.densityBranch, LongitudinalMode.pressureAmplitude] at densityWave

/-- A diagnostic with nonzero thermal expansion, in fixed reference units. -/
noncomputable def coupledPotential : ThermodynamicPotential where
  specificFreeEnergy := fun density temperature => (1 + temperature) * Real.log density - temperature ^ 2 / 2

theorem the_coupled_free_energy_has_its_actual_thermal_derivative (density temperature : Real) :
    HasDerivAt (coupledPotential.specificFreeEnergy density) (Real.log density - temperature) temperature := by
  convert (((hasDerivAt_id temperature).const_add 1).mul_const (Real.log density)).sub
    (((hasDerivAt_id temperature).pow 2).div_const 2) using 1
  simp only [id_eq]
  ring

theorem the_coupled_entropy_is_from_the_same_free_energy (density temperature : Real) :
    coupledPotential.entropy density temperature = temperature - Real.log density := by
  rw [ThermodynamicPotential.entropy, (the_coupled_free_energy_has_its_actual_thermal_derivative density temperature).deriv]
  ring

theorem the_coupled_energy_is_from_the_same_free_energy (density temperature : Real) :
    coupledPotential.energy density temperature = Real.log density + temperature ^ 2 / 2 := by
  rw [ThermodynamicPotential.energy, the_coupled_entropy_is_from_the_same_free_energy]
  dsimp [coupledPotential]
  ring

theorem the_coupled_heat_is_an_actual_energy_derivative (density temperature : Real) :
    coupledPotential.heat density temperature = temperature := by
  have calculation := (((hasDerivAt_id temperature).pow 2).div_const 2).const_add (Real.log density)
  have derivative : HasDerivAt (coupledPotential.energy density) temperature temperature := by
    convert calculation.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (the_coupled_energy_is_from_the_same_free_energy density)) using 1
    simp only [id_eq]
    ring
  exact derivative.deriv

theorem the_coupled_pressure_is_from_the_actual_density_derivative
    (density temperature : Real) (positiveDensity : 0 < density) :
    coupledPotential.pressure density temperature = (1 + temperature) * density := by
  have derivative := ((Real.hasDerivAt_log (ne_of_gt positiveDensity)).const_mul (1 + temperature)).sub_const (temperature ^ 2 / 2)
  dsimp [ThermodynamicPotential.pressure, coupledPotential]
  rw [derivative.deriv]
  field_simp [ne_of_gt positiveDensity]

theorem the_coupled_pressure_has_its_actual_density_and_temperature_derivatives
    (density temperature : Real) (positiveDensity : 0 < density) :
    HasDerivAt (fun selectedDensity => coupledPotential.pressure selectedDensity temperature) (1 + temperature) density /\
      HasDerivAt (coupledPotential.pressure density) density temperature := by
  constructor
  · have derivative : HasDerivAt (fun selectedDensity : Real => (1 + temperature) * selectedDensity) (1 + temperature) density := by
      convert (hasDerivAt_id density).const_mul (1 + temperature) using 1
      ring
    apply derivative.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds positiveDensity] with selectedDensity positive
    exact the_coupled_pressure_is_from_the_actual_density_derivative selectedDensity temperature positive
  · have derivative : HasDerivAt (fun selectedTemperature : Real => (1 + selectedTemperature) * density) density temperature := by
      convert ((hasDerivAt_id temperature).const_add 1).mul_const density using 1
      ring
    exact derivative.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun selectedTemperature =>
      the_coupled_pressure_is_from_the_actual_density_derivative density selectedTemperature positiveDensity))

theorem the_coupled_entropy_has_its_actual_density_derivative
    (density temperature : Real) (positiveDensity : 0 < density) :
    HasDerivAt (fun selectedDensity => coupledPotential.entropy selectedDensity temperature) (-density⁻¹) density := by
  have derivative := (hasDerivAt_const density temperature).sub (Real.hasDerivAt_log (ne_of_gt positiveDensity))
  convert derivative.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun selectedDensity =>
    the_coupled_entropy_is_from_the_same_free_energy selectedDensity temperature)) using 1
  ring

noncomputable def coupledState : ThermodynamicState := coupledPotential.state 1 (1 / 3) 1

noncomputable def explicitCoupledState : ThermodynamicState where
  normalDensity := 1 / 3
  superfluidDensity := 2 / 3
  temperature := 1
  entropyPerMass := 1
  heatPerMass := 1
  pressureDensityDerivative := 2
  pressureTemperatureDerivative := 1
  entropyDensityDerivative := -1

theorem the_coupled_state_is_realized_by_the_actual_potential : coupledState = explicitCoupledState := by
  have pressure := the_coupled_pressure_has_its_actual_density_and_temperature_derivatives 1 1 (by norm_num)
  have entropy := the_coupled_entropy_has_its_actual_density_derivative 1 1 (by norm_num)
  apply ThermodynamicState.ext
  · rfl
  · norm_num [coupledState, explicitCoupledState, ThermodynamicPotential.state]
  · rfl
  · change coupledPotential.entropy 1 1 = 1
    rw [the_coupled_entropy_is_from_the_same_free_energy, Real.log_one, sub_zero]
  · exact the_coupled_heat_is_an_actual_energy_derivative 1 1
  · change deriv (fun selectedDensity => coupledPotential.pressure selectedDensity 1) 1 = 2
    rw [pressure.1.deriv]
    norm_num
  · exact pressure.2.deriv
  · change deriv (fun selectedDensity => coupledPotential.entropy selectedDensity 1) 1 = -1
    rw [entropy.deriv]
    norm_num

noncomputable def coupledFirstMode : LongitudinalMode where
  speed := 2
  densityAmplitude := 1 / 2
  temperatureAmplitude := 1
  normalVelocityAmplitude := 2
  superfluidVelocityAmplitude := 1 / 2

def coupledSecondMode : LongitudinalMode where
  speed := 1
  densityAmplitude := -1
  temperatureAmplitude := 1
  normalVelocityAmplitude := 1
  superfluidVelocityAmplitude := -2

theorem the_coupled_potential_admits_two_actual_nonzero_modes :
    coupledFirstMode.PropagatingAt coupledState /\ coupledSecondMode.PropagatingAt coupledState := by
  rw [the_coupled_state_is_realized_by_the_actual_potential]
  norm_num [LongitudinalMode.PropagatingAt, ThermodynamicState.PhysicalDomainAt,
    LongitudinalMode.LinearizedBalancesAt, LongitudinalMode.massCurrentAmplitude,
    LongitudinalMode.pressureAmplitude, LongitudinalMode.entropyAmplitude,
    ThermodynamicState.totalDensity, explicitCoupledState, coupledFirstMode, coupledSecondMode]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change (2 : Real) * 1 = 1 + 1
    norm_num
  · change (1 : Real) = (1 + 1) / 1 - 1
    norm_num
  · change (2 : Real) * (1 * (1 / 2) + 1 / 2) = 1 * 2
    norm_num
  · change (-2 : Real) = -1 / 1 - 1
    norm_num
  · change (1 : Real) * (1 + 1) + -1 = 1
    norm_num

theorem the_coupled_modes_have_actual_wave_fields :
    coupledFirstMode.PropagatingWaveAt coupledState 1 /\ coupledSecondMode.PropagatingWaveAt coupledState 1 :=
  ⟨(LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ 1 (by norm_num)).mp
      the_coupled_potential_admits_two_actual_nonzero_modes.1,
    (LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ 1 (by norm_num)).mp
      the_coupled_potential_admits_two_actual_nonzero_modes.2⟩

theorem the_same_potential_does_not_identify_different_held_variable_conventions :
    coupledState.PhysicalDomainAt /\
      ¬(coupledState.pressureDensityDerivative = coupledState.adiabaticPressureDensityDerivative /\
        coupledState.heatPerMass = coupledState.isobaricHeatPerMass) := by
  refine ⟨the_coupled_potential_admits_two_actual_nonzero_modes.1.1, ?_⟩
  rw [the_coupled_state_is_realized_by_the_actual_potential]
  norm_num [explicitCoupledState, ThermodynamicState.adiabaticPressureDensityDerivative,
    ThermodynamicState.isobaricHeatPerMass]

theorem actual_coupled_modes_do_not_have_the_decoupled_sound_speeds :
    coupledFirstMode.PropagatingWaveAt coupledState 1 /\ coupledSecondMode.PropagatingWaveAt coupledState 1 /\
      ¬(coupledFirstMode.speed ^ 2 = coupledState.pressureDensityDerivative /\
        coupledSecondMode.speed ^ 2 = coupledState.secondSoundEstimateSquared) := by
  refine ⟨the_coupled_modes_have_actual_wave_fields.1, the_coupled_modes_have_actual_wave_fields.2, ?_⟩
  rw [the_coupled_state_is_realized_by_the_actual_potential]
  norm_num [coupledFirstMode, coupledSecondMode, explicitCoupledState, ThermodynamicState.secondSoundEstimateSquared]

/-- Stable only in a neighborhood below temperature one; this is a logical
counterexample, not an equation of state asserted for physical helium. -/
noncomputable def singularPrefactorThermalFreeEnergy (temperature : Real) : Real :=
  -temperature * Real.log temperature - temperature + temperature ^ 2 / 2

noncomputable def singularPrefactorPotential : ThermodynamicPotential :=
  ThermodynamicPotential.separablePotential 4 singularPrefactorThermalFreeEnergy

noncomputable def singularPrefactorEntropy (temperature : Real) : Real := Real.log temperature - temperature + 2

theorem the_singular_prefactor_free_energy_has_its_actual_derivative
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    HasDerivAt singularPrefactorThermalFreeEnergy (-singularPrefactorEntropy temperature) temperature := by
  have derivative := (((hasDerivAt_id temperature).mul (Real.hasDerivAt_log (ne_of_gt positiveTemperature))).neg.sub
    (hasDerivAt_id temperature)).add (((hasDerivAt_id temperature).pow 2).div_const 2)
  convert derivative using 1
  · funext selectedTemperature
    dsimp [singularPrefactorThermalFreeEnergy]
    ring
  · dsimp [singularPrefactorEntropy]
    field_simp [ne_of_gt positiveTemperature]
    ring

theorem the_singular_prefactor_entropy_is_from_the_same_free_energy
    (density temperature : Real) (positiveTemperature : 0 < temperature) :
    singularPrefactorPotential.entropy density temperature = singularPrefactorEntropy temperature := by
  rw [singularPrefactorPotential, ThermodynamicPotential.the_separable_entropy_is_the_actual_thermal_derivative,
    (the_singular_prefactor_free_energy_has_its_actual_derivative temperature positiveTemperature).deriv, neg_neg]

theorem the_singular_prefactor_energy_is_from_the_same_free_energy
    (density temperature : Real) (positiveTemperature : 0 < temperature) :
    singularPrefactorPotential.energy density temperature = 4 * Real.log density + temperature - temperature ^ 2 / 2 := by
  rw [ThermodynamicPotential.energy, the_singular_prefactor_entropy_is_from_the_same_free_energy density temperature positiveTemperature]
  dsimp [singularPrefactorPotential, ThermodynamicPotential.separablePotential,
    singularPrefactorThermalFreeEnergy, singularPrefactorEntropy]
  ring

theorem the_singular_prefactor_heat_is_an_actual_energy_derivative
    (density temperature : Real) (positiveTemperature : 0 < temperature) :
    singularPrefactorPotential.heat density temperature = 1 - temperature := by
  have derivative : HasDerivAt (fun selectedTemperature : Real => 4 * Real.log density + selectedTemperature - selectedTemperature ^ 2 / 2)
      (1 - temperature) temperature := by
    convert ((hasDerivAt_id temperature).const_add (4 * Real.log density)).sub
      (((hasDerivAt_id temperature).pow 2).div_const 2) using 1
    simp only [id_eq]
    ring
  have actual : HasDerivAt (singularPrefactorPotential.energy density) (1 - temperature) temperature := by
    apply derivative.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds positiveTemperature] with selectedTemperature positive
    exact the_singular_prefactor_energy_is_from_the_same_free_energy density selectedTemperature positive
  exact actual.deriv

noncomputable def singularPrefactorState (temperature : Real) : ThermodynamicState :=
  singularPrefactorPotential.state 1 temperature temperature

noncomputable def explicitSingularPrefactorState (temperature : Real) : ThermodynamicState where
  normalDensity := temperature
  superfluidDensity := 1 - temperature
  temperature := temperature
  entropyPerMass := singularPrefactorEntropy temperature
  heatPerMass := 1 - temperature
  pressureDensityDerivative := 4
  pressureTemperatureDerivative := 0
  entropyDensityDerivative := 0

theorem the_singular_prefactor_state_is_realized_by_one_potential
    (temperature : Real) (positiveTemperature : 0 < temperature) :
    singularPrefactorState temperature = explicitSingularPrefactorState temperature := by
  have coefficients := ThermodynamicPotential.a_separable_free_energy_derives_the_decoupled_acoustic_coefficients
    4 singularPrefactorThermalFreeEnergy 1 temperature temperature (by norm_num)
  apply ThermodynamicState.ext
  · rfl
  · rfl
  · rfl
  · exact the_singular_prefactor_entropy_is_from_the_same_free_energy 1 temperature positiveTemperature
  · exact the_singular_prefactor_heat_is_an_actual_energy_derivative 1 temperature positiveTemperature
  · exact coefficients.1
  · exact coefficients.2.1
  · exact coefficients.2.2

noncomputable def singularPrefactorFamily : AcousticFamily where
  stateAt := singularPrefactorState
  firstModeAt := fun temperature => LongitudinalMode.densityBranch (singularPrefactorState temperature)
  secondModeAt := fun temperature => LongitudinalMode.entropyBranch (singularPrefactorState temperature)

theorem the_singular_prefactor_entropy_has_a_positive_endpoint_limit :
    Tendsto singularPrefactorEntropy (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_id.mono_left inf_le_left
  have logarithm := (Real.continuousAt_log (by norm_num : (1 : Real) ≠ 0)).tendsto.comp temperatureLimit
  have result := (logarithm.sub temperatureLimit).add (tendsto_const_nhds (x := (2 : Real)))
  norm_num at result
  exact result

theorem the_singular_prefactor_has_a_positive_physical_neighborhood :
    ∀ᶠ temperature in nhdsWithin (1 : Real) (Set.Iio 1),
      0 < temperature /\ temperature < 1 /\ 0 < singularPrefactorEntropy temperature := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_id.mono_left inf_le_left
  filter_upwards [(tendsto_order.mp temperatureLimit).1 0 (by norm_num), self_mem_nhdsWithin,
    (tendsto_order.mp the_singular_prefactor_entropy_has_a_positive_endpoint_limit).1 0 (by norm_num)] with temperature positive below entropy
  exact ⟨positive, below, entropy⟩

theorem the_singular_prefactor_family_has_actual_modes_near_its_endpoint :
    ∀ᶠ temperature in nhdsWithin (1 : Real) (Set.Iio 1), singularPrefactorFamily.PhysicalModesAt temperature := by
  filter_upwards [the_singular_prefactor_has_a_positive_physical_neighborhood] with temperature physical
  have domain : (explicitSingularPrefactorState temperature).PhysicalDomainAt :=
    ⟨physical.1, sub_pos.mpr physical.2.1, physical.1, physical.2.2, sub_pos.mpr physical.2.1, by norm_num [explicitSingularPrefactorState]⟩
  simp only [singularPrefactorFamily, AcousticFamily.PhysicalModesAt,
    the_singular_prefactor_state_is_realized_by_one_potential temperature physical.1]
  exact ⟨LongitudinalMode.decoupled_thermodynamics_constructs_a_nonzero_density_mode _ domain rfl rfl,
    LongitudinalMode.decoupled_thermodynamics_constructs_a_nonzero_entropy_mode _ domain rfl rfl,
    by norm_num [LongitudinalMode.densityBranch], by norm_num [LongitudinalMode.entropyBranch], rfl⟩

theorem the_singular_prefactor_family_has_vanishing_superfluid_density :
    Tendsto (fun temperature => (singularPrefactorFamily.stateAt temperature).superfluidDensity)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have temperatureLimit : Tendsto (fun temperature : Real => temperature) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_id.mono_left inf_le_left
  simpa only [singularPrefactorFamily, singularPrefactorState, ThermodynamicPotential.state, sub_self] using
    ((tendsto_const_nhds (x := (1 : Real))).sub temperatureLimit)

theorem the_singular_prefactor_family_has_nonvanishing_actual_second_sound :
    Tendsto (fun temperature => (singularPrefactorFamily.secondModeAt temperature).speed)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  apply the_singular_prefactor_entropy_has_a_positive_endpoint_limit.congr'
  filter_upwards [the_singular_prefactor_has_a_positive_physical_neighborhood] with temperature physical
  simp only [singularPrefactorFamily, LongitudinalMode.entropyBranch,
    the_singular_prefactor_state_is_realized_by_one_potential temperature physical.1,
    ThermodynamicState.secondSoundEstimateSquared, explicitSingularPrefactorState]
  have coefficient : temperature * (singularPrefactorEntropy temperature) ^ 2 * (1 - temperature) /
      ((1 - temperature) * temperature) = (singularPrefactorEntropy temperature) ^ 2 := by
    field_simp [ne_of_gt physical.1, ne_of_gt (sub_pos.mpr physical.2.1)]
  rw [coefficient, Real.sqrt_sq (le_of_lt physical.2.2)]

theorem vanishing_superfluid_density_does_not_alone_force_zero_second_sound :
    (∀ᶠ temperature in nhdsWithin (1 : Real) (Set.Iio 1), singularPrefactorFamily.PhysicalModesAt temperature) /\
      Tendsto (fun temperature => (singularPrefactorFamily.stateAt temperature).superfluidDensity)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) /\
      ¬Tendsto (fun temperature => (singularPrefactorFamily.secondModeAt temperature).speed)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  refine ⟨the_singular_prefactor_family_has_actual_modes_near_its_endpoint,
    the_singular_prefactor_family_has_vanishing_superfluid_density, ?_⟩
  intro zero
  have equality := tendsto_nhds_unique the_singular_prefactor_family_has_nonvanishing_actual_second_sound zero
  norm_num at equality

theorem the_leading_wave_has_a_nonzero_normal_velocity_amplitude :
    (leadingPhononFamily.firstModeAt 2).normalVelocityAmplitude = 1 / 2 := by
  norm_num [leadingPhononFamily, leadingFamilyWithNormalDensity,
    every_leading_state_is_realized_by_one_actual_potential, leadingState,
    LongitudinalMode.densityBranch, ThermodynamicState.totalDensity]

theorem positive_normal_viscosity_has_an_actual_nonzero_wave_residual :
    (leadingPhononFamily.firstModeAt 2).viscousMomentumResidual (leadingPhononFamily.stateAt 2) 1 1 0 0 = 1 / 2 := by
  rw [LongitudinalMode.the_viscous_correction_is_from_the_actual_spatial_curvature,
    LongitudinalMode.the_actual_differential_residual_is_the_amplitude_balance,
    the_leading_wave_has_a_nonzero_normal_velocity_amplitude]
  simp only [LongitudinalMode.profile, mul_zero, sub_zero, Real.sin_zero, Real.cos_zero, zero_mul, zero_add,
    one_pow, one_mul, mul_one]

theorem an_ideal_sound_wave_does_not_solve_the_positive_viscosity_equation :
    (leadingPhononFamily.firstModeAt 2).LinearWaveEquationsAt (leadingPhononFamily.stateAt 2) 1 /\
      ¬(∀ time position, (leadingPhononFamily.firstModeAt 2).viscousMomentumResidual
        (leadingPhononFamily.stateAt 2) 1 1 time position = 0) := by
  refine ⟨both_selected_modes_satisfy_actual_nonzero_wave_number_field_equations.1.2.2.2.2, ?_⟩
  intro equation
  have selected := equation 0 0
  rw [positive_normal_viscosity_has_an_actual_nonzero_wave_residual] at selected
  norm_num at selected

theorem arbitrarily_small_coupled_waves_do_not_have_the_decoupled_first_sound_speed
    (bound : Real) (positiveBound : 0 < bound) :
    ∃ small : LongitudinalMode, small.PropagatingWaveAt coupledState 1 /\
      |small.densityAmplitude| < bound /\ |small.temperatureAmplitude| < bound /\
      |small.normalVelocityAmplitude| < bound /\ |small.superfluidVelocityAmplitude| < bound /\
      small.speed ^ 2 ≠ coupledState.pressureDensityDerivative := by
  obtain ⟨small, sameSpeed, wave, density, temperature, normal, superfluid, _firstCoupling, _secondCoupling⟩ :=
    coupledFirstMode.actual_propagating_waves_admit_arbitrarily_small_perturbations coupledState 1
      the_coupled_potential_admits_two_actual_nonzero_modes.1 (by norm_num)
      bound bound bound positiveBound positiveBound positiveBound
  refine ⟨small, wave, density, temperature, normal, superfluid, ?_⟩
  rw [sameSpeed, the_coupled_state_is_realized_by_the_actual_potential]
  norm_num [coupledFirstMode, explicitCoupledState]

end Countermodels
end SoundPropagation



/-- One ideal hydrodynamic family, with a selected wavelength and explicit
squared-speed error budgets. Endpoint limits are propositions, not data.
The wave realization is for the linearized nondissipative equations; it is
not an arbitrary-frequency validity claim or a nonlinear vessel solution. -/
structure OriginalTwoSoundHydrodynamicReadout where
  soundFamily : SoundPropagation.AcousticFamily
  thermodynamicPotential : SoundPropagation.ThermodynamicPotential
  densityAt : Real -> Real
  normalDensityAt : Real -> Real
  temperatureValue : Real
  waveNumberValue : Real
  soundVelocityValue : Real
  lambdaTemperatureValue : Real
  lambdaThermalPrefactorLimit : Real
  firstSquaredErrorBudget : Real
  secondSquaredErrorBudget : Real
  physicalNormalViscosityValue : Real

namespace OriginalTwoSoundHydrodynamicReadout

open SoundPropagation

noncomputable def selectedState (readout : OriginalTwoSoundHydrodynamicReadout) : ThermodynamicState :=
  readout.soundFamily.stateAt readout.temperatureValue

noncomputable def pressureDensityDerivativeValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real :=
  readout.selectedState.pressureDensityDerivative

noncomputable def firstSoundSpeedValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real :=
  (readout.soundFamily.firstModeAt readout.temperatureValue).speed

noncomputable def secondSoundSpeedValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real :=
  (readout.soundFamily.secondModeAt readout.temperatureValue).speed

noncomputable def entropyPerMassValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real := readout.selectedState.entropyPerMass
noncomputable def specificHeatValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real := readout.selectedState.heatPerMass
noncomputable def normalDensityValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real := readout.selectedState.normalDensity
noncomputable def superfluidDensityValue (readout : OriginalTwoSoundHydrodynamicReadout) : Real := readout.selectedState.superfluidDensity

def ThermodynamicRealizationAt (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  readout.soundFamily.ThermodynamicRealizationAt readout.thermodynamicPotential readout.densityAt readout.normalDensityAt

def ThermodynamicRegularityAt (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  ∀ temperature, readout.soundFamily.PhysicalModesAt temperature ->
    readout.thermodynamicPotential.ResponseRegularityAt (readout.densityAt temperature) temperature

def ThermodynamicCoefficientsAt (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  ∀ temperature, readout.soundFamily.PhysicalModesAt temperature ->
    let state := readout.soundFamily.stateAt temperature
    let density := readout.densityAt temperature
    HasDerivAt (readout.thermodynamicPotential.specificFreeEnergy density) (-state.entropyPerMass) temperature /\
      HasDerivAt (readout.thermodynamicPotential.energy density) state.heatPerMass temperature /\
      HasDerivAt (readout.thermodynamicPotential.entropy density) (state.heatPerMass / temperature) temperature /\
      HasDerivAt (fun selectedDensity => readout.thermodynamicPotential.pressure selectedDensity temperature) state.pressureDensityDerivative density /\
      HasDerivAt (readout.thermodynamicPotential.pressure density) state.pressureTemperatureDerivative temperature /\
      HasDerivAt (fun selectedDensity => readout.thermodynamicPotential.entropy selectedDensity temperature) state.entropyDensityDerivative density

theorem one_regular_potential_derives_all_coefficients_used_by_the_sound_family
    (readout : OriginalTwoSoundHydrodynamicReadout) (realization : readout.ThermodynamicRealizationAt)
    (regularity : readout.ThermodynamicRegularityAt) : readout.ThermodynamicCoefficientsAt := by
  intro temperature physical
  have positiveTemperature : 0 < temperature := by
    rw [← physical.2.2.2.2]
    exact physical.1.1.2.2.1
  have heat := readout.thermodynamicPotential.the_actual_thermal_derivatives_give_the_entropy_temperature_coefficient
    (readout.densityAt temperature) temperature positiveTemperature (regularity temperature physical).1
  have regular := regularity temperature physical
  have energyRegular : DifferentiableAt Real (readout.thermodynamicPotential.energy (readout.densityAt temperature)) temperature :=
    regular.1.1.add (differentiableAt_id.mul regular.1.2)
  dsimp
  rw [realization temperature]
  refine ⟨?_, energyRegular.hasDerivAt, ?_, regular.2.1.hasDerivAt, regular.2.2.1.hasDerivAt, regular.2.2.2.hasDerivAt⟩
  · simpa only [ThermodynamicPotential.state, ThermodynamicPotential.entropy, neg_neg] using regular.1.1.hasDerivAt
  · change HasDerivAt (readout.thermodynamicPotential.entropy (readout.densityAt temperature))
      (readout.thermodynamicPotential.heat (readout.densityAt temperature) temperature / temperature) temperature
    rw [← heat]
    exact regular.1.2.hasDerivAt

def ModeCalculationAt (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  readout.soundFamily.PhysicalModesAt readout.temperatureValue /\
    0 < readout.waveNumberValue /\ readout.temperatureValue < readout.lambdaTemperatureValue /\
    0 ≤ readout.firstSquaredErrorBudget /\ 0 ≤ readout.secondSquaredErrorBudget /\
    |readout.soundFamily.firstCorrection readout.temperatureValue| ≤ readout.firstSquaredErrorBudget /\
    |readout.soundFamily.secondCorrection readout.temperatureValue| ≤ readout.secondSquaredErrorBudget /\
    readout.firstSquaredErrorBudget + readout.secondSquaredErrorBudget <
      readout.selectedState.pressureDensityDerivative - readout.selectedState.secondSoundEstimateSquared

/-- Equation (9) is approximate. These are explicit fixed-density heat and
fixed-temperature pressure coefficients, with the computed mixing errors
retained; the held-variable conventions are not silently identified. -/
def HasControlledEquationNineSoundEstimates (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  readout.soundFamily.PhysicalModesAt readout.temperatureValue /\
    readout.temperatureValue < readout.lambdaTemperatureValue /\
    0 ≤ readout.firstSquaredErrorBudget /\ 0 ≤ readout.secondSquaredErrorBudget /\
    |readout.firstSoundSpeedValue ^ 2 - readout.pressureDensityDerivativeValue| ≤ readout.firstSquaredErrorBudget /\
    |readout.secondSoundSpeedValue ^ 2 - readout.selectedState.secondSoundEstimateSquared| ≤ readout.secondSquaredErrorBudget /\
    readout.secondSoundSpeedValue < readout.firstSoundSpeedValue /\
    (readout.soundFamily.firstModeAt readout.temperatureValue).PropagatingWaveAt readout.selectedState readout.waveNumberValue /\
    (readout.soundFamily.secondModeAt readout.temperatureValue).PropagatingWaveAt readout.selectedState readout.waveNumberValue

theorem the_four_balances_and_computed_coupling_derive_the_two_sound_estimates
    (readout : OriginalTwoSoundHydrodynamicReadout) (calculation : readout.ModeCalculationAt) :
    readout.HasControlledEquationNineSoundEstimates := by
  rcases calculation with ⟨physical, waveNumber, belowLambda, firstBudget, secondBudget, firstError, secondError, gap⟩
  have first := (readout.soundFamily.firstModeAt readout.temperatureValue).the_density_wave_has_the_actual_first_sound_coupling_correction
    readout.selectedState physical.1.2.2.2 physical.2.2.1
  have second := (readout.soundFamily.secondModeAt readout.temperatureValue).the_entropy_wave_has_the_actual_second_sound_coupling_correction
    readout.selectedState physical.1.1 physical.2.1.2.2.2 physical.2.2.2.1
  refine ⟨physical, belowLambda, firstBudget, secondBudget, ?_, ?_, ?_, ?_, ?_⟩
  · exact first ▸ firstError
  · change |(readout.soundFamily.secondModeAt readout.temperatureValue).speed ^ 2 -
      readout.selectedState.secondSoundEstimateSquared| ≤ readout.secondSquaredErrorBudget
    rw [second, abs_neg]
    exact secondError
  · apply LongitudinalMode.controlled_coupling_separates_the_two_actual_propagating_modes _ _ readout.selectedState
      physical.1 physical.2.1 physical.2.2.1 physical.2.2.2.1
    exact lt_of_le_of_lt (add_le_add firstError secondError) gap
  · exact (LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ readout.waveNumberValue waveNumber).mp physical.1
  · exact (LongitudinalMode.propagating_modes_are_realized_by_the_actual_wave_fields _ _ readout.waveNumberValue waveNumber).mp physical.2.1

def HasOriginalZeroTemperatureAndLambdaPointLimits (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  Tendsto (fun temperature => (readout.soundFamily.firstModeAt temperature).speed)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds readout.soundVelocityValue) /\
    Tendsto (fun temperature => (readout.soundFamily.secondModeAt temperature).speed)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (readout.soundVelocityValue / Real.sqrt 3)) /\
    Tendsto (fun temperature => (readout.soundFamily.stateAt temperature).superfluidDensity)
      (nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue)) (nhds 0) /\
    Tendsto (fun temperature => (readout.soundFamily.secondModeAt temperature).speed)
      (nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue)) (nhds 0)

def HasOmittedRatherThanVanishingNormalViscosity (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  0 < readout.physicalNormalViscosityValue /\
    (readout.soundFamily.firstModeAt readout.temperatureValue).LinearWaveEquationsAt readout.selectedState readout.waveNumberValue /\
    (readout.soundFamily.secondModeAt readout.temperatureValue).LinearWaveEquationsAt readout.selectedState readout.waveNumberValue

theorem controlled_sound_fields_retain_omitted_rather_than_zero_physical_viscosity
    (readout : OriginalTwoSoundHydrodynamicReadout) (sound : readout.HasControlledEquationNineSoundEstimates)
    (viscosity : 0 < readout.physicalNormalViscosityValue) :
    readout.HasOmittedRatherThanVanishingNormalViscosity := by
  have waves := sound.2.2.2.2.2.2.2
  exact ⟨viscosity, waves.1.2.2.2.2, waves.2.2.2.2.2⟩

def RetainsOriginalSoundSpeedsLimitsAndViscosityQualification (readout : OriginalTwoSoundHydrodynamicReadout) : Prop :=
  readout.HasControlledEquationNineSoundEstimates /\
    readout.HasOriginalZeroTemperatureAndLambdaPointLimits /\
    readout.HasOmittedRatherThanVanishingNormalViscosity /\
    readout.ThermodynamicRealizationAt /\ readout.ThermodynamicCoefficientsAt

/-- Linearized balances and constitutive/asymptotic calculation outputs.
No sound-speed equality, wave conclusion, or terminal sound limit is an input.
The lambda assumptions are separate from the dilute low-temperature model. -/
def CalculationInputsAt (readout : OriginalTwoSoundHydrodynamicReadout) (parameters : PhononRotonThermalParameters) : Prop :=
  parameters.PhysicalDomainAt /\ readout.soundVelocityValue = parameters.soundSpeed /\
    readout.ModeCalculationAt /\ readout.ThermodynamicRealizationAt /\ readout.ThermodynamicRegularityAt /\
    (∀ᶠ temperature in nhdsWithin 0 (Set.Ioi 0), readout.soundFamily.PhysicalModesAt temperature) /\
    readout.soundFamily.PhononRotonThermalMatchingAt parameters /\
    Tendsto (fun temperature => (readout.soundFamily.stateAt temperature).pressureDensityDerivative)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (parameters.soundSpeed ^ 2)) /\
    Tendsto (fun temperature => |readout.soundFamily.firstCorrection temperature|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) /\
    Tendsto (fun temperature => |readout.soundFamily.secondCorrection temperature|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) /\
    (∀ᶠ temperature in nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue),
      readout.soundFamily.PhysicalModesAt temperature) /\
    Tendsto (fun temperature => (readout.soundFamily.stateAt temperature).superfluidDensity)
      (nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue)) (nhds 0) /\
    Tendsto readout.soundFamily.lambdaThermalPrefactor
      (nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue)) (nhds readout.lambdaThermalPrefactorLimit) /\
    Tendsto (fun temperature => |readout.soundFamily.secondCorrection temperature|)
      (nhdsWithin readout.lambdaTemperatureValue (Set.Iio readout.lambdaTemperatureValue)) (nhds 0) /\
    0 < readout.physicalNormalViscosityValue

theorem the_thermal_and_hydrodynamic_inputs_derive_the_source_qualified_sound_result
    (readout : OriginalTwoSoundHydrodynamicReadout) (parameters : PhononRotonThermalParameters)
    (calculation : readout.CalculationInputsAt parameters) :
    readout.RetainsOriginalSoundSpeedsLimitsAndViscosityQualification := by
  rcases calculation with ⟨domain, sound, modes, realization, regularity, lowModes, thermal, pressure,
    firstMixing, secondMixing, lambdaModes, lambdaDensity, lambdaThermal, lambdaMixing, viscosity⟩
  have low := readout.soundFamily.source_thermal_scaling_and_vanishing_coupling_derive_both_actual_sound_limits
    parameters domain lowModes thermal pressure firstMixing secondMixing
  have lambda := readout.soundFamily.vanishing_superfluid_density_and_finite_thermal_prefactor_derive_zero_second_sound
    readout.lambdaTemperatureValue readout.lambdaThermalPrefactorLimit lambdaModes lambdaDensity lambdaThermal lambdaMixing
  have actualSound := readout.the_four_balances_and_computed_coupling_derive_the_two_sound_estimates modes
  rw [← sound] at low
  exact ⟨actualSound, ⟨low.1, low.2, lambdaDensity, lambda⟩,
    readout.controlled_sound_fields_retain_omitted_rather_than_zero_physical_viscosity actualSound viscosity, realization,
    readout.one_regular_potential_derives_all_coefficients_used_by_the_sound_family realization regularity⟩

/-- Inhabited leading-phonon diagnostic, not a full roton-model solution or
the physical helium lambda temperature. Every readout is from one family. -/
noncomputable def physicalOriginalTwoSoundModes : OriginalTwoSoundHydrodynamicReadout where
  soundFamily := Countermodels.leadingPhononFamily
  thermodynamicPotential := Countermodels.leadingPotential
  densityAt := fun _ => 4
  normalDensityAt := fun temperature => temperature ^ 4 / 16
  temperatureValue := 2
  waveNumberValue := 1
  soundVelocityValue := 2
  lambdaTemperatureValue := Countermodels.leadingLambdaTemperature
  lambdaThermalPrefactorLimit := 1 / 3
  firstSquaredErrorBudget := 0
  secondSquaredErrorBudget := 0
  physicalNormalViscosityValue := 1

theorem the_phonon_diagnostic_has_actual_mode_calculation_inputs : physicalOriginalTwoSoundModes.ModeCalculationAt := by
  have below : (2 : Real) < Countermodels.leadingLambdaTemperature := by
    have positive := Countermodels.the_diagnostic_lambda_temperature_is_positive_and_has_fourth_power_sixty_four.1
    have square := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 8)
    dsimp [Countermodels.leadingLambdaTemperature] at positive ⊢
    nlinarith
  refine ⟨Countermodels.both_families_have_two_physical_modes_at_the_selected_temperature.1,
    by norm_num [physicalOriginalTwoSoundModes], below, by norm_num [physicalOriginalTwoSoundModes],
    by norm_num [physicalOriginalTwoSoundModes], ?_, ?_, ?_⟩
  · simp only [physicalOriginalTwoSoundModes, (Countermodels.the_leading_family_has_zero_actual_coupling _).1, abs_zero, le_refl]
  · simp only [physicalOriginalTwoSoundModes, (Countermodels.the_leading_family_has_zero_actual_coupling _).2, abs_zero, le_refl]
  · norm_num [physicalOriginalTwoSoundModes, selectedState, Countermodels.leadingPhononFamily,
      Countermodels.leadingFamilyWithNormalDensity, Countermodels.every_leading_state_is_realized_by_one_actual_potential,
      Countermodels.leadingState, ThermodynamicState.secondSoundEstimateSquared]
    change (1 / 2 : Real) * 3 / (3 / 2 * 1) < 4
    norm_num

theorem original_second_sound_and_temperature_limits_do_not_erase_normal_viscosity :
    physicalOriginalTwoSoundModes.RetainsOriginalSoundSpeedsLimitsAndViscosityQualification := by
  have realization : physicalOriginalTwoSoundModes.ThermodynamicRealizationAt := fun _ => rfl
  have regularity : physicalOriginalTwoSoundModes.ThermodynamicRegularityAt := by
    intro temperature _
    have derivatives := ThermodynamicPotential.a_separable_free_energy_has_actual_pressure_and_density_entropy_derivatives
      4 Countermodels.leadingThermalFreeEnergy 4 temperature (by norm_num)
    exact ⟨Countermodels.the_leading_potential_has_actual_thermal_differentiability 4 temperature,
      derivatives.1.differentiableAt, derivatives.2.1.differentiableAt, derivatives.2.2.differentiableAt⟩
  refine ⟨physicalOriginalTwoSoundModes.the_four_balances_and_computed_coupling_derive_the_two_sound_estimates
    the_phonon_diagnostic_has_actual_mode_calculation_inputs, ?_, ?_, realization,
    physicalOriginalTwoSoundModes.one_regular_potential_derives_all_coefficients_used_by_the_sound_family realization regularity⟩
  · refine ⟨?_, Countermodels.the_leading_family_has_the_actual_phonon_sound_limit,
      Countermodels.the_leading_superfluid_density_has_an_actual_zero_lambda_limit,
      Countermodels.the_leading_second_sound_vanishes_as_an_actual_lambda_limit⟩
    simpa only [physicalOriginalTwoSoundModes, Countermodels.leadingPhononFamily,
      Countermodels.leadingFamilyWithNormalDensity, Countermodels.every_leading_state_is_realized_by_one_actual_potential,
      LongitudinalMode.densityBranch, Countermodels.leadingState, show Real.sqrt 4 = 2 by norm_num] using
      (tendsto_const_nhds (x := (2 : Real)) : Tendsto (fun _ : Real => (2 : Real)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2))
  · exact physicalOriginalTwoSoundModes.controlled_sound_fields_retain_omitted_rather_than_zero_physical_viscosity
      (physicalOriginalTwoSoundModes.the_four_balances_and_computed_coupling_derive_the_two_sound_estimates
        the_phonon_diagnostic_has_actual_mode_calculation_inputs) (by norm_num [physicalOriginalTwoSoundModes])

end OriginalTwoSoundHydrodynamicReadout

/--
The two elementary-excitation classes used in Landau's wall-threshold
argument. This is paper-local physical data, not a proof that the classes
have the stated spectrum.
-/
structure PhononRotonExcitationContent (T : LandauTypes) where
  phononClass : T.ExcitationClass
  rotonClass : T.ExcitationClass

/-- Landau's paper-local source of the subthreshold-flow argument. -/
inductive LandauSubthresholdExcitationDerivation where
  | phenomenologicalSpectrumAndWallExcitationThreshold
deriving DecidableEq, Repr

inductive LandauTheory where
  | quantumLiquidTwoMotionTheory
deriving DecidableEq, Repr

inductive LandauWorld where
  | liquidHeliumII
deriving DecidableEq, Repr

/--
Paper-local physical data and proposition-valued relations. No field contains
a proof of a spectrum calculation, threshold, hydrodynamic equation, or
physical conclusion.
-/
structure HeliumTwoMotionFramework (T : LandauTypes) where
  description : T.Description
  helium : T.Liquid
  potentialMotion : T.Motion
  vortexMotion : T.Motion
  elementarySpectrum : T.Spectrum
  phononClass : T.ExcitationClass
  rotonClass : T.ExcitationClass
  rotonGap : T.EnergyScale
  rotonEffectiveMass : T.EffectiveMass
  soundVelocity : T.Velocity
  criticalVelocity : T.Velocity
  selectedFlowVelocity : T.Velocity
  normalDensity : T.Density
  superfluidDensity : T.Density
  hydrodynamicEquations : T.EquationSystem
  zeroTemperatureRegime : T.Regime
  lowTemperatureRegime : T.Regime
  lambdaPointRegime : T.Regime
  hydrodynamicRegime : T.Regime
  originalPhononRotonThermodynamicReadout :
    OriginalPhononRotonThermodynamicReadout
  originalTwoMotionCounterflowReadout : OriginalTwoMotionCounterflowReadout
  originalTwoSoundHydrodynamicReadout : OriginalTwoSoundHydrodynamicReadout
  excitationGasAt : T.Liquid -> T.Regime -> PhononRotonGasData (Fin 3 -> Real)
  microscopicLiquidAt :
    T.Description -> T.Liquid -> T.Regime -> MicroscopicMotion.MicroscopicLiquidData T.MicroscopicState
  motionSectorAt : T.Motion -> T.Liquid -> T.Regime -> MicroscopicMotion.MotionSector

  velocityValue : T.Velocity → ℝ
  energyScaleValue : T.EnergyScale → ℝ
  effectiveMassValue : T.EffectiveMass → ℝ
  excitationEnergyValueAt :
    T.ExcitationClass → T.Spectrum → ℝ → T.Liquid → T.Regime → ℝ

  densityValueAt : T.Density → T.Liquid → T.Regime → Real
  totalDensityValueAt : T.Liquid → T.Regime → Real
  temperatureValueAt : T.Liquid → T.Regime → Real
  specificEntropyValueAt : T.Liquid → T.Regime → Real
  linearizedMassCurrentValueAt : T.Liquid → T.Regime → Real → Real → Real
  linearizedEntropyCurrentValueAt : T.Liquid → T.Regime → Real → Real → Real
  wallCarriedAngularMomentumValueAt : T.Liquid → T.Regime → Real → Real

  descriptionValidAt : T.Description → T.Regime → Prop

  weakExcitationsDecomposeIntoElementaryModesAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  phononsAreLongitudinalSoundQuantaAt :
    T.ExcitationClass → T.Spectrum → T.Liquid → T.Regime → Prop
  rotonsBelongToVortexSpectrumAt :
    T.ExcitationClass → T.Spectrum → T.Motion →
      T.Liquid → T.Regime → Prop
  elementarySpectrumCoversNonzeroMomentumExcitationsAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  elementaryExcitationEnergiesPositiveAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  phononsAndRotonsAbsentAt :
    T.ExcitationClass → T.ExcitationClass →
      T.Liquid → T.Regime → Prop
  diluteExcitationGasAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  phononRotonMixtureIdealAt :
    T.ExcitationClass → T.ExcitationClass →
      T.Liquid → T.Regime → Prop

  lowTemperatureParametersComparedWithExperimentAt :
    T.EnergyScale → T.EffectiveMass → T.Liquid → T.Regime → Prop

  flowRelativeToCapillaryWallsAt :
    T.Velocity → T.Liquid → T.Regime → Prop
  movingFrameExcitationEnergiesPositiveAt :
    T.ExcitationClass → T.ExcitationClass → T.Spectrum →
      T.Velocity → T.Velocity →
      T.Liquid → T.Regime → Prop
  wallCannotCreateSelectedInternalExcitationsAt :
    T.ExcitationClass → T.ExcitationClass → T.Spectrum →
      T.Velocity → T.Liquid → T.Regime → Prop
  selectedWallMomentumTransferAbsentAt :
    T.ExcitationClass → T.ExcitationClass → T.Spectrum →
      T.Velocity → T.Liquid → T.Regime → Prop
  selectedEnergyDissipationAbsentAt :
    T.ExcitationClass → T.ExcitationClass → T.Spectrum →
      T.Velocity → T.Liquid → T.Regime → Prop
  viscosityAbsentForSelectedFlowAt :
    T.ExcitationClass → T.ExcitationClass → T.Velocity →
      T.Liquid → T.Regime → Prop
  allBoundaryAndVortexDissipationMechanismsAbsentAt :
    T.Velocity → T.Liquid → T.Regime → Prop

  finiteTemperatureExcitationsPresentAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  excitationGasCarriedByMovingWallsAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  groundStateMotionRemainsStationaryAt :
    T.Motion → T.Liquid → T.Regime → Prop
  densityDecomposesIntoNormalAndSuperfluidPartsAt :
    T.Density → T.Density → T.Liquid → T.Regime → Prop
  normalAndSuperfluidPartsAreLiteralParticleSpeciesAt :
    T.Density → T.Density → T.Liquid → T.Regime → Prop
  twoSimultaneousMotionsAt :
    T.Motion → T.Motion → T.Liquid → T.Regime → Prop
  noFrictionBetweenTwoMotionsAt :
    T.Motion → T.Motion → T.Liquid → T.Regime → Prop
  normalFractionZeroAtAbsoluteZeroAt :
    T.Density → T.Liquid → T.Regime → Prop
  normalFractionReachesUnityAtLambdaPointAt :
    T.Density → T.Liquid → T.Regime → Prop

  superfluidMotionPotentialAt :
    T.Motion → T.Liquid → T.Regime → Prop
  superfluidMotionCarriesNoHeatAt :
    T.Motion → T.Liquid → T.Regime → Prop
  superfluidMotionThermodynamicallyReversibleAt :
    T.Motion → T.Liquid → T.Regime → Prop
  narrowApertureSelectsSuperfluidMotionAt :
    T.Motion → T.Liquid → T.Regime → Prop
  twoVelocityHydrodynamicEquationsObtainedAt :
    T.EquationSystem → T.Liquid → T.Regime → Prop
  normalViscosityTermsIncludedAt :
    T.EquationSystem → T.Liquid → T.Regime → Prop
  acousticFamilyAt :
    T.EquationSystem → T.Liquid → T.Regime → SoundPropagation.AcousticFamily

  theoryUsesSelectedSubthresholdModelAt :
    LandauTheory →
      SubthresholdExcitationModel
        T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
          T.Velocity T.Velocity T.Regime →
      Prop
  selectedSubthresholdModelRepresentsWorldAt :
    SubthresholdExcitationModel
        T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
          T.Velocity T.Velocity T.Regime →
      LandauWorld → Prop
  theoryAcceptsSharedClaimAt :
    LandauTheory →
      SubthresholdExcitationModel
        T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
          T.Velocity T.Velocity T.Regime →
      SubthresholdExcitationClaim → Prop
  worldRealizesSharedClaimAt :
    LandauWorld →
      SubthresholdExcitationModel
        T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
          T.Velocity T.Velocity T.Regime →
      SubthresholdExcitationClaim → Prop

namespace HeliumTwoMotionFramework

variable {T : LandauTypes}

def selectedMicroscopicLiquid (framework : HeliumTwoMotionFramework T) :
    MicroscopicMotion.MicroscopicLiquidData T.MicroscopicState :=
  framework.microscopicLiquidAt framework.description framework.helium framework.lowTemperatureRegime

def MotionSectorLabelsAt (framework : HeliumTwoMotionFramework T)
    (potential vortex : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.motionSectorAt potential liquid regime = .potential /\
    framework.motionSectorAt vortex liquid regime = .vortex

/-- The chosen regulated interpretation is an explicit mathematical input.
The source's formal operator definitions do not establish its existence. -/
def microscopicDensityFlowVelocityOperatorsAt (framework : HeliumTwoMotionFramework T)
    (description : T.Description) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  (framework.microscopicLiquidAt description liquid regime).velocity.RegulatedMicroscopicInterpretationAt

def operatorCommutatorsCalculatedAt (framework : HeliumTwoMotionFramework T)
    (description : T.Description) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  (framework.microscopicLiquidAt description liquid regime).velocity.PrintedEqualTimeAlgebraAt

def zeroVorticityCommutesWithHamiltonianAt (framework : HeliumTwoMotionFramework T)
    (motion : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.motionSectorAt motion liquid regime = .potential /\
    (framework.microscopicLiquidAt framework.description liquid regime).ZeroVorticityHamiltonianCommutationAt

def potentialMotionConservedAt (framework : HeliumTwoMotionFramework T)
    (motion : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.motionSectorAt motion liquid regime = .potential /\
    (framework.microscopicLiquidAt framework.description liquid regime).dynamics.PreservesPotentialMotionAt

def arbitrarilyWeakVortexStatesExistAt (framework : HeliumTwoMotionFramework T)
    (potential vortex : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.MotionSectorLabelsAt potential vortex liquid regime /\
    let data := framework.microscopicLiquidAt framework.description liquid regime
    data.dynamics.ArbitrarilyWeakVortexStatesAt data.vorticityStateScope
      MicroscopicMotion.MicroscopicLiquidData.probeSize

def finitePotentialVortexEnergyIntervalAt (framework : HeliumTwoMotionFramework T)
    (potential vortex : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.MotionSectorLabelsAt potential vortex liquid regime /\
    let data := framework.microscopicLiquidAt framework.description liquid regime
    data.levels.ActualSectorGroundStatesAt /\ data.levels.NonzeroEnergyIntervalAt

def potentialLevelBelowVortexOnsetAt (framework : HeliumTwoMotionFramework T)
    (potential vortex : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.MotionSectorLabelsAt potential vortex liquid regime /\
    (framework.microscopicLiquidAt framework.description liquid regime).levels.PotentialLevelBelowVortexAt

def positiveVortexExcitationGapAt (framework : HeliumTwoMotionFramework T)
    (potential vortex : T.Motion) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  framework.MotionSectorLabelsAt potential vortex liquid regime /\
    let data := framework.microscopicLiquidAt framework.description liquid regime
    framework.energyScaleValue framework.rotonGap = data.levels.excitationGap /\
      0 < data.levels.excitationGap

def selectedPhononRotonContent
    (framework : HeliumTwoMotionFramework T) :
    PhononRotonExcitationContent T :=
  ⟨framework.phononClass, framework.rotonClass⟩

/-- The paper's value-level quantity `ε(p) / p` for a positive momentum
magnitude. The positivity domain is carried by the propositions below, so
this definition does not silently assign physical meaning at `p = 0`. -/
noncomputable def excitationEnergyPerMomentumValueAt
    (framework : HeliumTwoMotionFramework T)
    (excitation : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (momentum : ℝ)
    (liquid : T.Liquid)
    (regime : T.Regime) : ℝ :=
  framework.excitationEnergyValueAt
      excitation spectrum momentum liquid regime / momentum

/-- Landau's phonon branch is not merely tagged "linear": at positive
momentum it has the displayed dispersion `ε(p) = c p`. -/
def PhononDispersionFormulaAt
    (framework : HeliumTwoMotionFramework T)
    (phonon : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime) : Prop :=
  0 < framework.velocityValue framework.soundVelocity ∧
    ∀ momentum : ℝ,
      0 < momentum →
        framework.excitationEnergyValueAt
            phonon spectrum momentum liquid regime =
          framework.velocityValue framework.soundVelocity * momentum

/-- Landau's roton branch retains the displayed gapped quadratic
dispersion `ε(p) = Δ + p² / (2 μ)`, together with the positivity needed for
the later threshold comparison. -/
def RotonDispersionFormulaAt
    (framework : HeliumTwoMotionFramework T)
    (roton : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime) : Prop :=
  0 < framework.energyScaleValue framework.rotonGap ∧
    0 < framework.effectiveMassValue framework.rotonEffectiveMass ∧
      ∀ momentum : ℝ,
        0 < momentum →
          framework.excitationEnergyValueAt
              roton spectrum momentum liquid regime =
            framework.energyScaleValue framework.rotonGap +
              momentum ^ 2 /
                (2 * framework.effectiveMassValue
                  framework.rotonEffectiveMass)

/--
The two displayed elementary-excitation branches retained from pp. 356-357.
This paper-local package lets the source map expose the actual phonon and
roton formulas without turning one historical spectrum convention into a
shared framework interface.
-/
def PhononRotonDispersionFormulaPackageAt
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.PhononDispersionFormulaAt
      framework.phononClass framework.elementarySpectrum
        framework.helium framework.lowTemperatureRegime ∧
    framework.RotonDispersionFormulaAt
      framework.rotonClass framework.elementarySpectrum
        framework.helium framework.lowTemperatureRegime

/-- For the phonon branch, the wall threshold is the constant ratio
`ε(p) / p = c` at every positive momentum. -/
def PhononEnergyPerMomentumThresholdAt
    (framework : HeliumTwoMotionFramework T)
    (phonon : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime) : Prop :=
  ∀ momentum : ℝ,
    0 < momentum →
      framework.excitationEnergyPerMomentumValueAt
          phonon spectrum momentum liquid regime =
        framework.velocityValue framework.soundVelocity

/-- For the roton branch, the threshold is the attained lower bound of
`ε(p) / p`, with the explicit value `√(2 Δ / μ)` stated on p. 357. -/
def RotonEnergyPerMomentumMinimumAt
    (framework : HeliumTwoMotionFramework T)
    (roton : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime) : Prop :=
  0 < framework.energyScaleValue framework.rotonGap ∧
    0 < framework.effectiveMassValue framework.rotonEffectiveMass ∧
      (∀ momentum : ℝ,
        0 < momentum →
          Real.sqrt
              (2 * framework.energyScaleValue framework.rotonGap /
                framework.effectiveMassValue framework.rotonEffectiveMass) ≤
            framework.excitationEnergyPerMomentumValueAt
              roton spectrum momentum liquid regime) ∧
        ∃ momentum : ℝ,
          0 < momentum ∧
            Real.sqrt
                (2 * framework.energyScaleValue framework.rotonGap /
                  framework.effectiveMassValue framework.rotonEffectiveMass) =
              framework.excitationEnergyPerMomentumValueAt
                roton spectrum momentum liquid regime

/-- The selected critical speed is the lower of Landau's two branch
thresholds: `c` for phonons and `√(2 Δ / μ)` for rotons. -/
def EnergyPerMomentumThresholdCalculatedAt
    (framework : HeliumTwoMotionFramework T)
    (phonon roton : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (threshold : T.Velocity)
    (liquid : T.Liquid)
    (regime : T.Regime) : Prop :=
  framework.PhononEnergyPerMomentumThresholdAt
      phonon spectrum liquid regime ∧
    framework.RotonEnergyPerMomentumMinimumAt
        roton spectrum liquid regime ∧
      framework.velocityValue threshold =
        min (framework.velocityValue framework.soundVelocity)
          (Real.sqrt
            (2 * framework.energyScaleValue framework.rotonGap /
              framework.effectiveMassValue framework.rotonEffectiveMass))

/-- Positivity of a selected critical speed is value-level, not a named
physical predicate. -/
def CriticalVelocityPositiveAt
    (framework : HeliumTwoMotionFramework T)
    (velocity : T.Velocity)
    (_regime : T.Regime) : Prop :=
  0 < framework.velocityValue velocity

/-- A selected flow speed is a nonnegative magnitude strictly below the
selected critical speed. -/
def FlowSpeedBelowCriticalAt
    (framework : HeliumTwoMotionFramework T)
    (velocity threshold : T.Velocity)
    (_regime : T.Regime) : Prop :=
  0 ≤ framework.velocityValue velocity ∧
    framework.velocityValue velocity < framework.velocityValue threshold

/-- The displayed phonon dispersion really supplies the constant
energy-per-momentum ratio used in the wall-threshold route. -/
theorem phonon_dispersion_supplies_constant_energy_per_momentum
    (framework : HeliumTwoMotionFramework T)
    (phonon : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime)
    (dispersion :
      framework.PhononDispersionFormulaAt phonon spectrum liquid regime) :
    framework.PhononEnergyPerMomentumThresholdAt
      phonon spectrum liquid regime := by
  intro momentum positiveMomentum
  simp [excitationEnergyPerMomentumValueAt,
    dispersion.2 momentum positiveMomentum, ne_of_gt positiveMomentum]

/-- The gapped quadratic roton dispersion implies both the global lower bound
and its attainment at `p = μ √(2 Δ / μ)`. This derives Landau's critical
speed directly from the excitation spectrum without assuming a minimum. -/
theorem roton_dispersion_supplies_attained_energy_per_momentum_minimum
    (framework : HeliumTwoMotionFramework T)
    (roton : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (liquid : T.Liquid)
    (regime : T.Regime)
    (dispersion :
      framework.RotonDispersionFormulaAt roton spectrum liquid regime) :
    framework.RotonEnergyPerMomentumMinimumAt
      roton spectrum liquid regime := by
  let gap := framework.energyScaleValue framework.rotonGap
  let mass := framework.effectiveMassValue framework.rotonEffectiveMass
  let threshold := Real.sqrt (2 * gap / mass)
  have gapPositive : 0 < gap := dispersion.1
  have massPositive : 0 < mass := dispersion.2.1
  have thresholdPositive : 0 < threshold := by
    exact Real.sqrt_pos.2 (by positivity)
  have thresholdSquare : mass * threshold ^ 2 = 2 * gap := by
    have square := Real.sq_sqrt (show 0 ≤ 2 * gap / mass by positivity)
    dsimp [threshold] at square ⊢
    calc
      mass * Real.sqrt (2 * gap / mass) ^ 2 =
          mass * (2 * gap / mass) := by rw [square]
      _ = 2 * gap := by field_simp
  refine ⟨gapPositive, massPositive, ?_, ?_⟩
  · intro momentum positiveMomentum
    rw [excitationEnergyPerMomentumValueAt,
      dispersion.2.2 momentum positiveMomentum]
    change threshold ≤ (gap + momentum ^ 2 / (2 * mass)) / momentum
    apply (le_div_iff₀ positiveMomentum).2
    have nonnegativeSquare := sq_nonneg (momentum - mass * threshold)
    have massNonzero : mass ≠ 0 := ne_of_gt massPositive
    field_simp [massNonzero]
    nlinarith
  · refine ⟨mass * threshold, mul_pos massPositive thresholdPositive, ?_⟩
    rw [excitationEnergyPerMomentumValueAt,
      dispersion.2.2 (mass * threshold)
        (mul_pos massPositive thresholdPositive)]
    change threshold =
      (gap + (mass * threshold) ^ 2 / (2 * mass)) /
        (mass * threshold)
    have massNonzero : mass ≠ 0 := ne_of_gt massPositive
    have thresholdNonzero : threshold ≠ 0 := ne_of_gt thresholdPositive
    field_simp [massNonzero, thresholdNonzero]
    nlinarith

/-- The explicit branch calculation earns the shared phrase
"energy per momentum bounded below": the selected critical speed is below
the ratio for both the phonon and roton branches at every positive momentum.
-/
theorem energy_per_momentum_threshold_calculation_bounds_both_branches
    (framework : HeliumTwoMotionFramework T)
    (phonon roton : T.ExcitationClass)
    (spectrum : T.Spectrum)
    (threshold : T.Velocity)
    (liquid : T.Liquid)
    (regime : T.Regime)
    (calculation :
      framework.EnergyPerMomentumThresholdCalculatedAt
        phonon roton spectrum threshold liquid regime) :
    (∀ momentum : ℝ,
      0 < momentum →
        framework.velocityValue threshold ≤
          framework.excitationEnergyPerMomentumValueAt
            phonon spectrum momentum liquid regime) ∧
      ∀ momentum : ℝ,
        0 < momentum →
          framework.velocityValue threshold ≤
            framework.excitationEnergyPerMomentumValueAt
              roton spectrum momentum liquid regime := by
  rcases calculation with
    ⟨phononThreshold, rotonThreshold, criticalFormula⟩
  rcases rotonThreshold with
    ⟨_positiveGap, _positiveMass, rotonLowerBound, _attainedMinimum⟩
  constructor
  · intro momentum positiveMomentum
    calc
      framework.velocityValue threshold =
          min (framework.velocityValue framework.soundVelocity)
            (Real.sqrt
              (2 * framework.energyScaleValue framework.rotonGap /
                framework.effectiveMassValue framework.rotonEffectiveMass)) :=
        criticalFormula
      _ ≤ framework.velocityValue framework.soundVelocity := min_le_left _ _
      _ = framework.excitationEnergyPerMomentumValueAt
          phonon spectrum momentum liquid regime :=
        (phononThreshold momentum positiveMomentum).symm
  · intro momentum positiveMomentum
    calc
      framework.velocityValue threshold =
          min (framework.velocityValue framework.soundVelocity)
            (Real.sqrt
              (2 * framework.energyScaleValue framework.rotonGap /
                framework.effectiveMassValue framework.rotonEffectiveMass)) :=
        criticalFormula
      _ ≤ Real.sqrt
          (2 * framework.energyScaleValue framework.rotonGap /
            framework.effectiveMassValue framework.rotonEffectiveMass) :=
        min_le_right _ _
      _ ≤ framework.excitationEnergyPerMomentumValueAt
          roton spectrum momentum liquid regime :=
        rotonLowerBound momentum positiveMomentum

def QuantumLiquidSetup
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.lowTemperatureRegime /\
    framework.microscopicDensityFlowVelocityOperatorsAt
      framework.description framework.helium framework.lowTemperatureRegime /\
    framework.MotionSectorLabelsAt framework.potentialMotion framework.vortexMotion
      framework.helium framework.lowTemperatureRegime

def PotentialVortexOrderingAssumption
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.potentialLevelBelowVortexOnsetAt
    framework.potentialMotion framework.vortexMotion framework.helium framework.lowTemperatureRegime

/-- The elementary-mode calculations are distinct from the operator-sector
argument and are conditional on the physical ordering supposition. -/
def ElementaryExcitationBranchCalculationAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.PotentialVortexOrderingAssumption ->
    framework.weakExcitationsDecomposeIntoElementaryModesAt
      framework.elementarySpectrum framework.helium framework.lowTemperatureRegime /\
    framework.phononsAreLongitudinalSoundQuantaAt
      framework.phononClass framework.elementarySpectrum framework.helium framework.lowTemperatureRegime /\
    framework.PhononDispersionFormulaAt
      framework.phononClass framework.elementarySpectrum framework.helium framework.lowTemperatureRegime /\
    framework.rotonsBelongToVortexSpectrumAt
      framework.rotonClass framework.elementarySpectrum framework.vortexMotion
        framework.helium framework.lowTemperatureRegime /\
    framework.RotonDispersionFormulaAt
      framework.rotonClass framework.elementarySpectrum framework.helium framework.lowTemperatureRegime /\
    framework.elementarySpectrumCoversNonzeroMomentumExcitationsAt
      framework.elementarySpectrum framework.helium framework.lowTemperatureRegime /\
    framework.elementaryExcitationEnergiesPositiveAt
      framework.elementarySpectrum framework.helium framework.lowTemperatureRegime

/-- Exact operator calculations and implementation conditions replace the
former assumption that supplied conservation itself. State existence,
vorticity separation, and energy separation remain separate spectral inputs. -/
def QuantumLiquidSpectrumCalculation
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.selectedMicroscopicLiquid.OperatorCalculationAt /\
    framework.selectedMicroscopicLiquid.HamiltonianImplementationAt /\
    framework.selectedMicroscopicLiquid.SpectralSectorInputsAt /\
    framework.energyScaleValue framework.rotonGap = framework.selectedMicroscopicLiquid.levels.excitationGap /\
    framework.ElementaryExcitationBranchCalculationAt

def EstablishedQuantumLiquidSpectrum
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.QuantumLiquidSetup ∧
    framework.PotentialVortexOrderingAssumption ∧
      framework.operatorCommutatorsCalculatedAt
          framework.description framework.helium
            framework.lowTemperatureRegime ∧
        framework.zeroVorticityCommutesWithHamiltonianAt
            framework.potentialMotion framework.helium
              framework.lowTemperatureRegime ∧
          framework.potentialMotionConservedAt
              framework.potentialMotion framework.helium
                framework.lowTemperatureRegime ∧
            ¬framework.arbitrarilyWeakVortexStatesExistAt
                framework.potentialMotion framework.vortexMotion
                  framework.helium framework.lowTemperatureRegime ∧
              framework.finitePotentialVortexEnergyIntervalAt
                  framework.potentialMotion framework.vortexMotion
                    framework.helium framework.lowTemperatureRegime ∧
                framework.positiveVortexExcitationGapAt
                    framework.potentialMotion framework.vortexMotion
                      framework.helium framework.lowTemperatureRegime ∧
                  framework.weakExcitationsDecomposeIntoElementaryModesAt
                      framework.elementarySpectrum framework.helium
                        framework.lowTemperatureRegime ∧
                    framework.phononsAreLongitudinalSoundQuantaAt
                        framework.phononClass framework.elementarySpectrum
                          framework.helium framework.lowTemperatureRegime ∧
                      framework.PhononDispersionFormulaAt
                          framework.phononClass framework.elementarySpectrum
                            framework.helium framework.lowTemperatureRegime ∧
                        framework.rotonsBelongToVortexSpectrumAt
                            framework.rotonClass framework.elementarySpectrum
                              framework.vortexMotion framework.helium
                                framework.lowTemperatureRegime ∧
                          framework.RotonDispersionFormulaAt
                              framework.rotonClass
                                framework.elementarySpectrum
                                  framework.helium
                                    framework.lowTemperatureRegime ∧
                            framework.elementarySpectrumCoversNonzeroMomentumExcitationsAt
                                framework.elementarySpectrum framework.helium
                                  framework.lowTemperatureRegime ∧
                              framework.elementaryExcitationEnergiesPositiveAt
                                framework.elementarySpectrum framework.helium
                                  framework.lowTemperatureRegime

theorem operator_quantization_and_spectrum_assumptions_establish_quantum_liquid_spectrum
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.QuantumLiquidSetup)
    (ordering : framework.PotentialVortexOrderingAssumption)
    (calculation : framework.QuantumLiquidSpectrumCalculation) :
    framework.EstablishedQuantumLiquidSpectrum := by
  rcases calculation with ⟨operators, implementation, spectral, gap, branches⟩
  obtain ⟨_momentumCommutator, _densityCurl, commutes, conserved, _noTimeTransition⟩ :=
    framework.selectedMicroscopicLiquid
      |>.explicit_operator_and_domain_inputs_derive_potential_motion_conservation operators implementation
  have labels := setup.2.2
  refine ⟨setup, ordering, operators.2.1, ⟨labels.1, commutes⟩,
    ⟨labels.1, conserved⟩, ?_, ⟨labels, spectral.1,
      framework.selectedMicroscopicLiquid
        |>.the_source_energy_interval_step_consumes_its_explicit_extra_inference spectral⟩,
    ⟨labels, gap, ?_⟩, branches ordering⟩
  · rintro ⟨_labels, weak⟩
    exact framework.selectedMicroscopicLiquid
      |>.spectral_separation_excludes_weak_vorticity_only_in_the_selected_state_domain spectral weak
  · exact framework.selectedMicroscopicLiquid.levels
      |>.the_ordering_supposition_fixes_the_sign_of_the_actual_sector_gap ordering.2

theorem spectrum_route_retains_the_actual_microscopic_interpretation
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.selectedMicroscopicLiquid.velocity.RegulatedMicroscopicInterpretationAt :=
  spectrum.1.2.1

theorem spectrum_route_retains_actual_sector_ground_states
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.selectedMicroscopicLiquid.levels.ActualSectorGroundStatesAt := by
  rcases spectrum with ⟨_setup, _ordering, _operators, _commutes, _conserved, _weak, interval, _rest⟩
  exact interval.2.1

theorem spectrum_route_retains_nonzero_stationary_states_in_both_sectors
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.selectedMicroscopicLiquid.potentialState ≠ 0 /\
      framework.selectedMicroscopicLiquid.vortexState ≠ 0 /\
      framework.selectedMicroscopicLiquid.hamiltonian framework.selectedMicroscopicLiquid.potentialState =
        (framework.selectedMicroscopicLiquid.potentialEnergy : Complex) •
          framework.selectedMicroscopicLiquid.potentialState /\
      framework.selectedMicroscopicLiquid.hamiltonian framework.selectedMicroscopicLiquid.vortexState =
        (framework.selectedMicroscopicLiquid.vortexEnergy : Complex) •
          framework.selectedMicroscopicLiquid.vortexState :=
  framework.selectedMicroscopicLiquid.levels
    |>.actual_lowest_levels_include_nonzero_stationary_states_in_both_sectors
      (framework.spectrum_route_retains_actual_sector_ground_states spectrum).1

theorem spectrum_route_derives_actual_zero_vorticity_conservation
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.selectedMicroscopicLiquid.dynamics.PreservesPotentialMotionAt /\
      ¬framework.selectedMicroscopicLiquid.dynamics.PotentialToVortexEvolutionExistsAt := by
  rcases spectrum with ⟨_setup, _ordering, _operators, _commutes, conserved, _rest⟩
  exact ⟨conserved.2, framework.selectedMicroscopicLiquid.dynamics
    |>.conservation_excludes_an_actual_potential_to_vortex_time_evolution conserved.2⟩

theorem spectrum_route_excludes_weak_states_only_in_the_selected_domain
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    ¬framework.selectedMicroscopicLiquid.dynamics.ArbitrarilyWeakVortexStatesAt
      framework.selectedMicroscopicLiquid.vorticityStateScope
        MicroscopicMotion.MicroscopicLiquidData.probeSize := by
  rcases spectrum with ⟨setup, _ordering, _operators, _commutes, _conserved, excludes, _rest⟩
  intro weak
  exact excludes ⟨setup.2.2, weak⟩

theorem spectrum_route_measures_the_roton_gap_from_the_actual_potential_ground_energy
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.energyScaleValue framework.rotonGap =
      framework.selectedMicroscopicLiquid.vortexEnergy - framework.selectedMicroscopicLiquid.potentialEnergy /\
      0 < framework.energyScaleValue framework.rotonGap := by
  rcases spectrum with ⟨_setup, _ordering, _operators, _commutes, _conserved, _weak, _interval, gap, _rest⟩
  exact ⟨gap.2.1, gap.2.1.symm ▸ gap.2.2⟩

theorem spectrum_route_retains_two_distinct_motion_labels
    (framework : HeliumTwoMotionFramework T) (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.potentialMotion ≠ framework.vortexMotion := by
  intro same
  have labels := spectrum.1.2.2
  have potential := labels.1
  rw [same, labels.2] at potential
  cases potential

/-- The established spectrum retains Landau's actual branch formulas rather
than only the words "linear" and "quadratic". -/
theorem established_quantum_liquid_spectrum_retains_explicit_dispersion_formulas
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.PhononDispersionFormulaAt
        framework.phononClass framework.elementarySpectrum
          framework.helium framework.lowTemperatureRegime ∧
      framework.RotonDispersionFormulaAt
        framework.rotonClass framework.elementarySpectrum
          framework.helium framework.lowTemperatureRegime := by
  rcases spectrum with
    ⟨_setup, _ordering, _commutators, _zeroVorticity, _potentialMotion,
      _noWeakVorticity, _finiteInterval, _positiveGap,
      _elementaryModes, _phononContent, phononDispersion, _rotonContent,
      rotonDispersion, _covered, _positiveEnergy⟩
  exact ⟨phononDispersion, rotonDispersion⟩

/--
The checked spectrum result exports the two printed branch formulas as one
source-visible package. This is deliberately a projection from the result,
not a new spectrum-calculation assumption.
-/
theorem established_quantum_liquid_spectrum_retains_dispersion_formula_package
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum) :
    framework.PhononRotonDispersionFormulaPackageAt := by
  exact
    framework.established_quantum_liquid_spectrum_retains_explicit_dispersion_formulas
      spectrum

/-- The ideal excitation model is selected by the same liquid and regime as
the paper's spectrum and density observables. -/
def selectedExcitationGas (framework : HeliumTwoMotionFramework T) :
    PhononRotonGasData (Fin 3 -> Real) :=
  framework.excitationGasAt framework.helium framework.lowTemperatureRegime

abbrev selectedThermalReadout (framework : HeliumTwoMotionFramework T) : PhononRotonThermalReadout :=
  framework.originalPhononRotonThermodynamicReadout.thermalState

def SelectedExcitationGasRepresentsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.selectedExcitationGas.parameters = framework.selectedThermalReadout.parameters /\
    framework.selectedThermalReadout.temperature =
      framework.temperatureValueAt framework.helium framework.lowTemperatureRegime /\
    framework.selectedThermalReadout.phononSpecificEnergyAt = framework.selectedExcitationGas.phononSpecificEnergy /\
    framework.selectedThermalReadout.rotonNumberPerMassAt = framework.selectedExcitationGas.rotonNumberPerMass /\
    framework.selectedThermalReadout.rotonSpecificEnergyAt = framework.selectedExcitationGas.rotonSpecificEnergy /\
    framework.selectedExcitationGas.parameters.soundSpeed = framework.velocityValue framework.soundVelocity /\
    framework.selectedExcitationGas.parameters.rotonGap = framework.energyScaleValue framework.rotonGap /\
    framework.selectedExcitationGas.parameters.rotonEffectiveMass =
      framework.effectiveMassValue framework.rotonEffectiveMass /\
    framework.selectedExcitationGas.parameters.massDensity =
      framework.totalDensityValueAt framework.helium framework.lowTemperatureRegime

/-- The calculation supplies phase-space integrals and regime control, not
the desired heat capacities. Mathematical model identities at positive
temperatures are not claims of physical helium validity at those temperatures. -/
def SelectedThermalCalculationAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.SelectedExcitationGasRepresentsAt /\
    framework.selectedExcitationGas.ThermalIntegralEvaluationAt /\
    framework.originalPhononRotonThermodynamicReadout.HasOriginalPhononAndZeroMomentumRotonDispersion /\
    framework.selectedThermalReadout.PhysicalDomainAt /\
    framework.selectedThermalReadout.StatisticsErrorControlAt /\
    framework.originalPhononRotonThermodynamicReadout.MeasuredParameterRangesAt

def SelectedThermalReconstructionAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.SelectedExcitationGasRepresentsAt /\
    framework.originalPhononRotonThermodynamicReadout.RetainsOriginalSpectrumAndLowTemperatureThermodynamics

theorem the_selected_thermal_integrals_derive_the_temperature_family_result
    (framework : HeliumTwoMotionFramework T)
    (calculation : framework.SelectedThermalCalculationAt) :
    framework.SelectedThermalReconstructionAt := by
  have representation := calculation.1
  have evaluation := calculation.2.1
  have families : framework.selectedThermalReadout.ThermalModelFamiliesAt := by
    refine ⟨?_, ?_, ?_⟩
    · intro temperature positive
      rw [representation.2.2.1, ← representation.1]
      exact (evaluation.2 temperature positive).1
    · intro temperature positive
      rw [representation.2.2.2.1, ← representation.1]
      exact (evaluation.2 temperature positive).2.1
    · intro temperature positive
      rw [representation.2.2.2.2.1, ← representation.1]
      exact (evaluation.2 temperature positive).2.2
  exact ⟨representation, framework.originalPhononRotonThermodynamicReadout
    |>.the_temperature_families_derive_the_original_thermal_reconstruction
      ⟨calculation.2.2.1, ⟨calculation.2.2.2.1, families, calculation.2.2.2.2.1⟩,
        calculation.2.2.2.2.2⟩⟩

def heatCapacitySplitsIntoPhononAndRotonPartsAt
    (framework : HeliumTwoMotionFramework T) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  let gas := framework.excitationGasAt liquid regime
  let temperature := framework.temperatureValueAt liquid regime
  deriv (fun selected => gas.phononSpecificEnergy selected + gas.rotonSpecificEnergy selected) temperature =
    deriv gas.phononSpecificEnergy temperature + deriv gas.rotonSpecificEnergy temperature

theorem the_selected_thermal_reconstruction_derives_the_actual_heat_split
    (framework : HeliumTwoMotionFramework T) (thermal : framework.SelectedThermalReconstructionAt) :
    framework.heatCapacitySplitsIntoPhononAndRotonPartsAt framework.helium framework.lowTemperatureRegime := by
  have inputs := thermal.2.2.1.1
  have split := framework.selectedThermalReadout.the_actual_total_heat_splits_into_the_same_two_energy_derivatives
    inputs.1 inputs.2.1 framework.selectedThermalReadout.temperature inputs.1.2.1
  change deriv (fun selected => framework.selectedThermalReadout.phononSpecificEnergyAt selected +
      framework.selectedThermalReadout.rotonSpecificEnergyAt selected) framework.selectedThermalReadout.temperature =
    deriv framework.selectedThermalReadout.phononSpecificEnergyAt framework.selectedThermalReadout.temperature +
      deriv framework.selectedThermalReadout.rotonSpecificEnergyAt framework.selectedThermalReadout.temperature at split
  rw [thermal.1.2.2.1, thermal.1.2.2.2.2.1, thermal.1.2.1] at split
  exact split

/-- Landau first applies the low-temperature spectrum to heat and parameter
comparison, separately from the later rotating-vessel inference. -/
def ExcitationThermodynamicCalculation
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedQuantumLiquidSpectrum →
    framework.diluteExcitationGasAt
        framework.elementarySpectrum framework.helium
          framework.lowTemperatureRegime ∧
      framework.phononRotonMixtureIdealAt
          framework.phononClass framework.rotonClass framework.helium
            framework.lowTemperatureRegime ∧
          framework.lowTemperatureParametersComparedWithExperimentAt
              framework.rotonGap framework.rotonEffectiveMass
                framework.helium framework.lowTemperatureRegime ∧
            framework.SelectedThermalCalculationAt

def EstablishedExcitationThermodynamics
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedQuantumLiquidSpectrum ∧
    framework.diluteExcitationGasAt
        framework.elementarySpectrum framework.helium
          framework.lowTemperatureRegime ∧
      framework.phononRotonMixtureIdealAt
          framework.phononClass framework.rotonClass framework.helium
            framework.lowTemperatureRegime ∧
        framework.heatCapacitySplitsIntoPhononAndRotonPartsAt
            framework.helium framework.lowTemperatureRegime ∧
          framework.lowTemperatureParametersComparedWithExperimentAt
              framework.rotonGap framework.rotonEffectiveMass
                framework.helium framework.lowTemperatureRegime ∧
            framework.SelectedThermalReconstructionAt

theorem ideal_phonon_roton_gas_establishes_low_temperature_thermodynamics
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum)
    (calculation : framework.ExcitationThermodynamicCalculation) :
    framework.EstablishedExcitationThermodynamics := by
  rcases calculation spectrum with ⟨dilute, ideal, comparison, thermalInputs⟩
  have thermal := framework.the_selected_thermal_integrals_derive_the_temperature_family_result thermalInputs
  exact ⟨spectrum, dilute, ideal,
    framework.the_selected_thermal_reconstruction_derives_the_actual_heat_split thermal, comparison, thermal⟩

/-- The thermal route retains the 1941 zero-momentum roton, the Debye cubic
law, and Boltzmann suppression without assuming the separate wall argument. -/
theorem thermodynamic_route_retains_original_roton_dispersion_and_heat_capacity
    (framework : HeliumTwoMotionFramework T)
    (thermodynamics : framework.EstablishedExcitationThermodynamics) :
    framework.originalPhononRotonThermodynamicReadout
      |>.RetainsOriginalSpectrumAndLowTemperatureThermodynamics :=
  thermodynamics.2.2.2.2.2.2

/--
The low-temperature spectrum route must be specialized explicitly before the
paper uses it in the zero-temperature wall-dissipation argument.
-/
def ZeroTemperatureExcitationSetup
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.zeroTemperatureRegime ∧
    framework.microscopicDensityFlowVelocityOperatorsAt
        framework.description framework.helium
          framework.zeroTemperatureRegime ∧
      framework.weakExcitationsDecomposeIntoElementaryModesAt
          framework.elementarySpectrum framework.helium
            framework.zeroTemperatureRegime ∧
        framework.phononsAreLongitudinalSoundQuantaAt
            framework.phononClass framework.elementarySpectrum
              framework.helium framework.zeroTemperatureRegime ∧
          framework.PhononDispersionFormulaAt
              framework.phononClass framework.elementarySpectrum
                framework.helium framework.zeroTemperatureRegime ∧
            framework.rotonsBelongToVortexSpectrumAt
                framework.rotonClass framework.elementarySpectrum
                  framework.vortexMotion framework.helium
                    framework.zeroTemperatureRegime ∧
              framework.RotonDispersionFormulaAt
                  framework.rotonClass framework.elementarySpectrum
                    framework.helium framework.zeroTemperatureRegime ∧
                framework.phononsAndRotonsAbsentAt
                    framework.phononClass framework.rotonClass
                      framework.helium framework.zeroTemperatureRegime ∧
                  framework.elementarySpectrumCoversNonzeroMomentumExcitationsAt
                      framework.elementarySpectrum framework.helium
                        framework.zeroTemperatureRegime ∧
                    framework.elementaryExcitationEnergiesPositiveAt
                      framework.elementarySpectrum framework.helium
                        framework.zeroTemperatureRegime

/-- The zero-temperature spectrum derives both branch thresholds and their
positive minimum; only the choice of the selected critical speed is input. -/
theorem zero_temperature_dispersion_derives_positive_critical_threshold
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.ZeroTemperatureExcitationSetup)
    (criticalSpeedFormula :
      framework.velocityValue framework.criticalVelocity =
        min (framework.velocityValue framework.soundVelocity)
          (Real.sqrt
            (2 * framework.energyScaleValue framework.rotonGap /
              framework.effectiveMassValue framework.rotonEffectiveMass))) :
    framework.EnergyPerMomentumThresholdCalculatedAt
        framework.phononClass framework.rotonClass
          framework.elementarySpectrum framework.criticalVelocity
            framework.helium framework.zeroTemperatureRegime ∧
      framework.CriticalVelocityPositiveAt
        framework.criticalVelocity framework.zeroTemperatureRegime := by
  rcases setup with
    ⟨_description, _operators, _modes, _phononContent, phononDispersion,
      _rotonContent, rotonDispersion, _noInitialExcitations,
      _covered, _positiveEnergy⟩
  have phononThreshold :=
    framework.phonon_dispersion_supplies_constant_energy_per_momentum
      framework.phononClass framework.elementarySpectrum framework.helium
        framework.zeroTemperatureRegime phononDispersion
  have rotonThreshold :=
    framework.roton_dispersion_supplies_attained_energy_per_momentum_minimum
      framework.rotonClass framework.elementarySpectrum framework.helium
        framework.zeroTemperatureRegime rotonDispersion
  refine ⟨⟨phononThreshold, rotonThreshold, criticalSpeedFormula⟩, ?_⟩
  unfold CriticalVelocityPositiveAt
  rw [criticalSpeedFormula]
  have gapPositive := rotonDispersion.1
  have massPositive := rotonDispersion.2.1
  exact (lt_min_iff).2
    ⟨phononDispersion.1, Real.sqrt_pos.2 (by positivity)⟩

def SubthresholdFlowCalculation
    (framework : HeliumTwoMotionFramework T) : Prop :=
    framework.EstablishedQuantumLiquidSpectrum →
    framework.ZeroTemperatureExcitationSetup ∧
      (framework.velocityValue framework.criticalVelocity =
        min (framework.velocityValue framework.soundVelocity)
          (Real.sqrt
            (2 * framework.energyScaleValue framework.rotonGap /
              framework.effectiveMassValue framework.rotonEffectiveMass))) ∧
          framework.flowRelativeToCapillaryWallsAt
              framework.selectedFlowVelocity framework.helium
                framework.zeroTemperatureRegime ∧
            framework.FlowSpeedBelowCriticalAt
                framework.selectedFlowVelocity framework.criticalVelocity
                  framework.zeroTemperatureRegime ∧
              framework.movingFrameExcitationEnergiesPositiveAt
                  framework.phononClass framework.rotonClass
                    framework.elementarySpectrum
                      framework.selectedFlowVelocity
                        framework.criticalVelocity framework.helium
                          framework.zeroTemperatureRegime ∧
                framework.wallCannotCreateSelectedInternalExcitationsAt
                    framework.phononClass framework.rotonClass
                      framework.elementarySpectrum
                        framework.selectedFlowVelocity framework.helium
                          framework.zeroTemperatureRegime ∧
                  framework.selectedWallMomentumTransferAbsentAt
                      framework.phononClass framework.rotonClass
                        framework.elementarySpectrum
                          framework.selectedFlowVelocity framework.helium
                            framework.zeroTemperatureRegime ∧
                    framework.selectedEnergyDissipationAbsentAt
                        framework.phononClass framework.rotonClass
                          framework.elementarySpectrum
                            framework.selectedFlowVelocity framework.helium
                              framework.zeroTemperatureRegime ∧
                      framework.viscosityAbsentForSelectedFlowAt
                        framework.phononClass framework.rotonClass
                          framework.selectedFlowVelocity framework.helium
                            framework.zeroTemperatureRegime ∧
                        (framework.originalPhononRotonThermodynamicReadout
                          |>.HasOriginalAttainedPhononAndRotonWallThresholds)

def EstablishedSubthresholdFlow
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedQuantumLiquidSpectrum ∧
    framework.ZeroTemperatureExcitationSetup ∧
      framework.EnergyPerMomentumThresholdCalculatedAt
          framework.phononClass framework.rotonClass
            framework.elementarySpectrum framework.criticalVelocity
              framework.helium framework.zeroTemperatureRegime ∧
        framework.CriticalVelocityPositiveAt
            framework.criticalVelocity framework.zeroTemperatureRegime ∧
          framework.flowRelativeToCapillaryWallsAt
              framework.selectedFlowVelocity framework.helium
                framework.zeroTemperatureRegime ∧
            framework.FlowSpeedBelowCriticalAt
                framework.selectedFlowVelocity framework.criticalVelocity
                  framework.zeroTemperatureRegime ∧
              framework.movingFrameExcitationEnergiesPositiveAt
                  framework.phononClass framework.rotonClass
                    framework.elementarySpectrum
                      framework.selectedFlowVelocity
                        framework.criticalVelocity framework.helium
                          framework.zeroTemperatureRegime ∧
                framework.wallCannotCreateSelectedInternalExcitationsAt
                    framework.phononClass framework.rotonClass
                      framework.elementarySpectrum
                        framework.selectedFlowVelocity framework.helium
                          framework.zeroTemperatureRegime ∧
                  framework.selectedWallMomentumTransferAbsentAt
                      framework.phononClass framework.rotonClass
                        framework.elementarySpectrum
                          framework.selectedFlowVelocity framework.helium
                            framework.zeroTemperatureRegime ∧
                    framework.selectedEnergyDissipationAbsentAt
                        framework.phononClass framework.rotonClass
                          framework.elementarySpectrum
                            framework.selectedFlowVelocity framework.helium
                              framework.zeroTemperatureRegime ∧
                      framework.viscosityAbsentForSelectedFlowAt
                        framework.phononClass framework.rotonClass
                          framework.selectedFlowVelocity framework.helium
                            framework.zeroTemperatureRegime ∧
                        (framework.originalPhononRotonThermodynamicReadout
                          |>.HasOriginalAttainedPhononAndRotonWallThresholds)

/--
The direct paper-local physical setup needed to ground Landau's selected
absolute-zero flow model. It includes the unexcited phonon-roton spectrum and
an actual liquid flow relative to the capillary walls below the selected
critical velocity, but none of the threshold or no-dissipation conclusions.
-/
def SelectedPhononRotonSubthresholdSetup
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.ZeroTemperatureExcitationSetup ∧
    framework.flowRelativeToCapillaryWallsAt
        framework.selectedFlowVelocity framework.helium
          framework.zeroTemperatureRegime ∧
      framework.FlowSpeedBelowCriticalAt
        framework.selectedFlowVelocity framework.criticalVelocity
          framework.zeroTemperatureRegime

theorem established_subthreshold_flow_exposes_selected_setup
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow) :
    framework.SelectedPhononRotonSubthresholdSetup :=
  ⟨result.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1⟩

theorem selected_wall_setup_derives_attained_roton_minimum
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum)
    (calculation : framework.SubthresholdFlowCalculation) :
    framework.RotonEnergyPerMomentumMinimumAt
      framework.rotonClass framework.elementarySpectrum framework.helium
        framework.zeroTemperatureRegime := by
  have zeroTemperatureSetup := (calculation spectrum).1
  rcases zeroTemperatureSetup with
    ⟨_description, _operators, _modes, _phononContent, _phononDispersion,
      _rotonContent, rotonDispersion, _noInitialExcitations,
      _covered, _positiveEnergy⟩
  exact
    framework.roton_dispersion_supplies_attained_energy_per_momentum_minimum
      framework.rotonClass framework.elementarySpectrum framework.helium
        framework.zeroTemperatureRegime rotonDispersion

theorem phonon_roton_threshold_and_minimum_exclude_selected_wall_dissipation
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum)
    (calculation : framework.SubthresholdFlowCalculation)
    (rotonMinimum :
      framework.RotonEnergyPerMomentumMinimumAt
        framework.rotonClass framework.elementarySpectrum framework.helium
          framework.zeroTemperatureRegime) :
    framework.EstablishedSubthresholdFlow := by
  rcases calculation spectrum with
    ⟨zeroTemperatureSetup, criticalSpeedFormula, relativeMotion,
      belowThreshold, positiveMovingEnergy, creationForbidden,
      momentumTransferAbsent, dissipationAbsent, frictionless,
      originalWallThresholds⟩
  obtain ⟨thresholdCalculation, positiveThreshold⟩ :=
    framework.zero_temperature_dispersion_derives_positive_critical_threshold
      zeroTemperatureSetup criticalSpeedFormula
  exact
    ⟨spectrum, zeroTemperatureSetup,
      ⟨thresholdCalculation.1, rotonMinimum, thresholdCalculation.2.2⟩,
      positiveThreshold, relativeMotion, belowThreshold, positiveMovingEnergy,
      creationForbidden, momentumTransferAbsent, dissipationAbsent,
      frictionless, originalWallThresholds⟩

/-- The source-valued phonon and roton wall thresholds belong to the
independent absolute-zero flow route, not the finite-temperature gas route. -/
theorem wall_flow_route_retains_original_phonon_and_roton_thresholds
    (framework : HeliumTwoMotionFramework T)
    (flow : framework.EstablishedSubthresholdFlow) :
    framework.originalPhononRotonThermodynamicReadout
      |>.HasOriginalAttainedPhononAndRotonWallThresholds := by
  rcases flow with
    ⟨_spectrum, _zeroTemperatureSetup, _thresholdBound, _positiveThreshold,
      _relativeMotion, _belowThreshold, _positiveMovingEnergy,
      _creationForbidden, _momentumTransferAbsent, _dissipationAbsent,
      _frictionless, thresholds⟩
  exact thresholds

theorem phonon_roton_threshold_excludes_selected_wall_dissipation
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum)
    (calculation : framework.SubthresholdFlowCalculation) :
    framework.EstablishedSubthresholdFlow := by
  exact
    framework.phonon_roton_threshold_and_minimum_exclude_selected_wall_dissipation
      spectrum calculation
        (framework.selected_wall_setup_derives_attained_roton_minimum
          spectrum calculation)

/-- The completed p. 357 wall route retains the explicit `ε(p) / p`
comparison, including the phonon `c` threshold, the roton
`√(2 Δ / μ)` minimum, and the selected speed below their minimum. -/
theorem established_subthreshold_flow_retains_explicit_branch_thresholds
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow) :
    framework.EnergyPerMomentumThresholdCalculatedAt
        framework.phononClass framework.rotonClass
          framework.elementarySpectrum framework.criticalVelocity
            framework.helium framework.zeroTemperatureRegime ∧
      framework.CriticalVelocityPositiveAt
          framework.criticalVelocity framework.zeroTemperatureRegime ∧
        framework.FlowSpeedBelowCriticalAt
          framework.selectedFlowVelocity framework.criticalVelocity
            framework.zeroTemperatureRegime := by
  rcases result with
    ⟨_spectrum, _zeroTemperatureSetup, thresholdCalculation,
      positiveThreshold, _relativeMotion, belowThreshold,
      _positiveMovingEnergy, _creationForbidden, _momentumTransferAbsent,
      _dissipationAbsent, _frictionless, _sourceThresholds⟩
  exact ⟨thresholdCalculation, positiveThreshold, belowThreshold⟩

/-- The readout coefficients belong to the selected liquid and regime. -/
def TwoMotionMassReadoutRepresentsAt
    (framework : HeliumTwoMotionFramework T) (regime : T.Regime) : Prop :=
  framework.originalTwoMotionCounterflowReadout.normalDensityValue =
      framework.densityValueAt framework.normalDensity framework.helium regime /\
    framework.originalTwoMotionCounterflowReadout.superfluidDensityValue =
      framework.densityValueAt framework.superfluidDensity framework.helium regime /\
      framework.originalTwoMotionCounterflowReadout.totalDensityValue =
        framework.totalDensityValueAt framework.helium regime

def RotatingReadoutRepresentsSelectedPhysicsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.TwoMotionMassReadoutRepresentsAt framework.lowTemperatureRegime /\
    framework.wallCarriedAngularMomentumValueAt framework.helium framework.lowTemperatureRegime =
      framework.originalTwoMotionCounterflowReadout.wallCarriedAngularMomentumValueAt /\
      framework.originalTwoMotionCounterflowReadout.absoluteZeroTotalDensityValue =
        framework.totalDensityValueAt framework.helium framework.zeroTemperatureRegime /\
        framework.originalTwoMotionCounterflowReadout.absoluteZeroNormalDensityValue =
          framework.densityValueAt framework.normalDensity framework.helium framework.zeroTemperatureRegime /\
          framework.originalTwoMotionCounterflowReadout.lambdaPointTotalDensityValue =
            framework.totalDensityValueAt framework.helium framework.lambdaPointRegime /\
            framework.originalTwoMotionCounterflowReadout.lambdaPointNormalDensityValue =
              framework.densityValueAt framework.normalDensity framework.helium framework.lambdaPointRegime

def SelectedRotatingInputsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.RotatingReadoutRepresentsSelectedPhysicsAt /\
    framework.originalTwoMotionCounterflowReadout.RotatingInputsAt

def SelectedRotatingMassFractionsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.RotatingReadoutRepresentsSelectedPhysicsAt /\
    framework.originalTwoMotionCounterflowReadout.RetainsRotatingMassFractions

/-- These are first-order velocity families at the selected thermodynamic
state. They do not assert a global finite-velocity constitutive law. -/
def TransportReadoutRepresentsSelectedPhysicsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.TwoMotionMassReadoutRepresentsAt framework.hydrodynamicRegime /\
    framework.originalTwoMotionCounterflowReadout.temperatureValue =
      framework.temperatureValueAt framework.helium framework.hydrodynamicRegime /\
      framework.originalTwoMotionCounterflowReadout.specificEntropyValue =
        framework.specificEntropyValueAt framework.helium framework.hydrodynamicRegime /\
        framework.linearizedMassCurrentValueAt framework.helium framework.hydrodynamicRegime =
          framework.originalTwoMotionCounterflowReadout.massCurrentValueAt /\
          framework.linearizedEntropyCurrentValueAt framework.helium framework.hydrodynamicRegime =
            framework.originalTwoMotionCounterflowReadout.entropyCurrentValueAt

def SelectedTransportFormulaPackageAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.originalTwoMotionCounterflowReadout.TransportDomainAt /\
    framework.TransportReadoutRepresentsSelectedPhysicsAt

/-- Normal density is identified by the response of the same excitation
momentum current to a velocity relative to the superfluid background. -/
def NormalDensityResponseMeaningAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime =
    deriv (framework.selectedExcitationGas.massCurrent framework.selectedThermalReadout.temperature 0 0) 0

def SelectedNormalDensityCalculationAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.selectedExcitationGas.ResponseCalculationAt framework.selectedThermalReadout.temperature /\
    framework.NormalDensityResponseMeaningAt

/-- Equation (3) is exact for the selected leading ideal-gas model. The
classical roton approximation and its physical domain are retained separately. -/
def SelectedNormalDensityResultAt (framework : HeliumTwoMotionFramework T) : Prop :=
  (framework.selectedExcitationGas.phononData framework.selectedThermalReadout.temperature).NonvacuousEquilibriumExcitationResponse /\
  (framework.selectedExcitationGas.rotonData framework.selectedThermalReadout.temperature).NonvacuousEquilibriumExcitationResponse /\
  (∀ axis driftAxis, HasDerivAt
    (framework.selectedExcitationGas.massCurrent framework.selectedThermalReadout.temperature axis driftAxis)
    (if axis = driftAxis then
      framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime else 0) 0) /\
  framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime /
      framework.totalDensityValueAt framework.helium framework.lowTemperatureRegime =
    (4 / 3 : Real) * framework.selectedThermalReadout.phononSpecificEnergyAt framework.selectedThermalReadout.temperature /
        (framework.velocityValue framework.soundVelocity) ^ 2 +
      framework.effectiveMassValue framework.rotonEffectiveMass *
        framework.selectedThermalReadout.rotonNumberPerMassAt framework.selectedThermalReadout.temperature

theorem the_selected_excitation_calculation_derives_the_original_normal_fraction
    (framework : HeliumTwoMotionFramework T)
    (thermodynamics : framework.EstablishedExcitationThermodynamics)
    (calculation : framework.SelectedNormalDensityCalculationAt) :
    framework.SelectedNormalDensityResultAt := by
  have response := framework.selectedExcitationGas.the_same_excitation_gases_supply_the_actual_mass_current_derivative
    framework.selectedThermalReadout.temperature calculation.1
  have coefficient :
      framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime =
        (framework.selectedExcitationGas.phononData framework.selectedThermalReadout.temperature).responseDensity +
          (framework.selectedExcitationGas.rotonData framework.selectedThermalReadout.temperature).responseDensity := by
    rw [calculation.2, (response.2.2 0 0).deriv]
    simp
  refine ⟨response.1, response.2.1, ?_, ?_⟩
  · intro axis driftAxis
    rw [coefficient]
    exact response.2.2 axis driftAxis
  · have representation : framework.SelectedExcitationGasRepresentsAt :=
      thermodynamics.2.2.2.2.2.1
    rcases representation with ⟨_parameters, _temperature, phononEnergy, rotonNumber, _rotonEnergy,
      sound, _gap, mass, density⟩
    calc
      _ = framework.selectedExcitationGas.normalMassFraction framework.selectedThermalReadout.temperature := by
        rw [coefficient, ← density]
        rfl
      _ = (4 / 3 : Real) *
          framework.selectedExcitationGas.phononSpecificEnergy framework.selectedThermalReadout.temperature /
            framework.selectedExcitationGas.parameters.soundSpeed ^ 2 +
          framework.selectedExcitationGas.parameters.rotonEffectiveMass *
            framework.selectedExcitationGas.rotonNumberPerMass framework.selectedThermalReadout.temperature :=
        framework.selectedExcitationGas.the_two_moment_calculations_derive_the_original_normal_fraction
          framework.selectedThermalReadout.temperature calculation.1
      _ = _ := by rw [← phononEnergy, ← rotonNumber, sound, mass]

/-- Unknown roton statistics are not silently fixed to Bose statistics.
For every supported statistics model with an actual isotropic response, the
selected low-temperature tolerance controls its deviation from equation (3). -/
def ClassicalRotonStatisticsControlAt (framework : HeliumTwoMotionFramework T) : Prop :=
  ∀ statistics : ExcitationStatistics,
    (framework.selectedExcitationGas.quantumRotonData statistics framework.selectedThermalReadout.temperature).NonvacuousCalculationInputsAt ->
      (framework.selectedExcitationGas.quantumRotonData statistics framework.selectedThermalReadout.temperature).NonvacuousEquilibriumExcitationResponse /\
      |framework.selectedExcitationGas.quantumNormalMassFraction statistics framework.selectedThermalReadout.temperature -
          framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime /
            framework.totalDensityValueAt framework.helium framework.lowTemperatureRegime| ≤
        framework.selectedThermalReadout.relativeStatisticsTolerance *
          (framework.effectiveMassValue framework.rotonEffectiveMass *
            framework.selectedThermalReadout.rotonNumberPerMassAt framework.selectedThermalReadout.temperature)

def SelectedControlledNormalDensityResultAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.SelectedNormalDensityResultAt /\ framework.ClassicalRotonStatisticsControlAt

theorem the_selected_classical_calculation_retains_controlled_roton_statistics
    (framework : HeliumTwoMotionFramework T)
    (thermodynamics : framework.EstablishedExcitationThermodynamics)
    (calculation : framework.SelectedNormalDensityCalculationAt) :
    framework.SelectedControlledNormalDensityResultAt := by
  have normal := framework.the_selected_excitation_calculation_derives_the_original_normal_fraction thermodynamics calculation
  refine ⟨normal, ?_⟩
  intro statistics quantumInputs
  have comparison := framework.selectedExcitationGas.the_quantum_roton_response_has_controlled_error_in_the_original_normal_fraction
    framework.selectedThermalReadout.temperature calculation.1 statistics quantumInputs
  have thermal : framework.SelectedThermalReconstructionAt := thermodynamics.2.2.2.2.2
  have tolerance :
      framework.selectedExcitationGas.rotonStatisticsErrorFactor framework.selectedThermalReadout.temperature ≤
        framework.selectedThermalReadout.relativeStatisticsTolerance := by
    dsimp [PhononRotonGasData.rotonStatisticsErrorFactor]
    rw [thermal.1.1]
    exact thermal.2.2.1.1.2.2.2.2
  have positiveContribution :
      0 < framework.selectedExcitationGas.parameters.rotonEffectiveMass *
        framework.selectedExcitationGas.rotonNumberPerMass framework.selectedThermalReadout.temperature := by
    rw [← framework.selectedExcitationGas.the_roton_moment_calculation_gives_its_specific_particle_response
      framework.selectedThermalReadout.temperature calculation.1.1 calculation.1.2.2.2.2.2]
    exact div_pos normal.2.1.2.1 calculation.1.1.2.2.2.2.2.1
  rcases thermal.1 with ⟨_parameters, _temperature, phononEnergy, rotonNumber, _rotonEnergy,
    sound, _gap, mass, _density⟩
  rw [← phononEnergy, ← rotonNumber, sound, mass] at comparison
  rw [mass, ← rotonNumber] at positiveContribution
  refine ⟨comparison.1, ?_⟩
  rw [normal.2.2.2]
  exact comparison.2.trans (mul_le_mul_of_nonneg_right tolerance (le_of_lt positiveContribution))

def TwoMotionStatisticalCalculation
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedExcitationThermodynamics →
    framework.finiteTemperatureExcitationsPresentAt
        framework.elementarySpectrum framework.helium
          framework.lowTemperatureRegime ∧
      framework.excitationGasCarriedByMovingWallsAt
          framework.elementarySpectrum framework.helium
            framework.lowTemperatureRegime ∧
        framework.groundStateMotionRemainsStationaryAt
            framework.potentialMotion framework.helium
              framework.lowTemperatureRegime ∧
          framework.densityDecomposesIntoNormalAndSuperfluidPartsAt
              framework.normalDensity framework.superfluidDensity
                framework.helium framework.lowTemperatureRegime ∧
            ¬framework.normalAndSuperfluidPartsAreLiteralParticleSpeciesAt
                framework.normalDensity framework.superfluidDensity
                  framework.helium framework.lowTemperatureRegime ∧
              framework.twoSimultaneousMotionsAt
                  framework.potentialMotion framework.vortexMotion
                    framework.helium framework.lowTemperatureRegime ∧
                framework.noFrictionBetweenTwoMotionsAt
                    framework.potentialMotion framework.vortexMotion
                      framework.helium framework.lowTemperatureRegime ∧
                  framework.normalFractionZeroAtAbsoluteZeroAt
                    framework.normalDensity framework.helium
                      framework.zeroTemperatureRegime ∧
                    framework.normalFractionReachesUnityAtLambdaPointAt
                      framework.normalDensity framework.helium
                        framework.lambdaPointRegime ∧
                      framework.SelectedNormalDensityCalculationAt ∧
                        framework.SelectedRotatingInputsAt

def EstablishedTwoMotionStatistics
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedExcitationThermodynamics ∧
    framework.finiteTemperatureExcitationsPresentAt
        framework.elementarySpectrum framework.helium
          framework.lowTemperatureRegime ∧
      framework.excitationGasCarriedByMovingWallsAt
          framework.elementarySpectrum framework.helium
            framework.lowTemperatureRegime ∧
        framework.groundStateMotionRemainsStationaryAt
            framework.potentialMotion framework.helium
              framework.lowTemperatureRegime ∧
          framework.densityDecomposesIntoNormalAndSuperfluidPartsAt
              framework.normalDensity framework.superfluidDensity
                framework.helium framework.lowTemperatureRegime ∧
            ¬framework.normalAndSuperfluidPartsAreLiteralParticleSpeciesAt
                framework.normalDensity framework.superfluidDensity
                  framework.helium framework.lowTemperatureRegime ∧
              framework.twoSimultaneousMotionsAt
                  framework.potentialMotion framework.vortexMotion
                    framework.helium framework.lowTemperatureRegime ∧
                framework.noFrictionBetweenTwoMotionsAt
                    framework.potentialMotion framework.vortexMotion
                      framework.helium framework.lowTemperatureRegime ∧
                  framework.normalFractionZeroAtAbsoluteZeroAt
                    framework.normalDensity framework.helium
                      framework.zeroTemperatureRegime ∧
                    framework.normalFractionReachesUnityAtLambdaPointAt
                      framework.normalDensity framework.helium
                        framework.lambdaPointRegime ∧
                      framework.SelectedControlledNormalDensityResultAt ∧
                        framework.SelectedRotatingMassFractionsAt

theorem rotating_vessel_statistics_establish_two_motion_description
    (framework : HeliumTwoMotionFramework T)
    (thermodynamics : framework.EstablishedExcitationThermodynamics)
    (calculation : framework.TwoMotionStatisticalCalculation) :
    framework.EstablishedTwoMotionStatistics := by
  rcases calculation thermodynamics with
    ⟨excitations, carried, stationary, densitySplit, nonliteral, motions,
      frictionless, zeroTemperature, lambdaPoint, normalCalculation, rotation⟩
  exact ⟨thermodynamics, excitations, carried, stationary, densitySplit,
    nonliteral, motions, frictionless, zeroTemperature, lambdaPoint,
    framework.the_selected_classical_calculation_retains_controlled_roton_statistics thermodynamics normalCalculation,
    ⟨rotation.1, framework.originalTwoMotionCounterflowReadout
      |>.rotating_inputs_derive_the_retained_mass_fractions rotation.2⟩⟩

theorem rotating_vessel_route_retains_actual_normal_density_and_statistics_control
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics) :
    framework.SelectedControlledNormalDensityResultAt := by
  rcases statistics with
    ⟨_thermodynamics, _excitations, _carried, _stationary, _densitySplit,
      _nonliteral, _motions, _frictionless, _zeroTemperature, _lambdaPoint, normalDensity, _rotation⟩
  exact normalDensity

/-- The rotating-vessel route retains measured inertia and separate
temperature endpoints, not a capillary counterflow experiment. -/
theorem rotating_vessel_route_retains_carried_inertia_and_temperature_fractions
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics) :
    framework.originalTwoMotionCounterflowReadout
      |>.RetainsRotatingMassFractions := by
  rcases statistics with
    ⟨_thermodynamics, _excitations, _carried, _stationary, _densitySplit,
      _nonliteral, _motions, _frictionless, _zeroTemperature, _lambdaPoint,
      _normalDensity, readout⟩
  exact readout.2

theorem rotating_vessel_route_retains_selected_physical_observables
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics) :
    framework.RotatingReadoutRepresentsSelectedPhysicsAt := by
  rcases statistics with
    ⟨_thermodynamics, _excitations, _carried, _stationary, _densitySplit,
      _nonliteral, _motions, _frictionless, _zeroTemperature, _lambdaPoint, _normalDensity, readout⟩
  exact readout.1

theorem the_selected_vessel_angular_momentum_has_the_actual_normal_response
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics) (wallSpeed : Real) :
    HasDerivAt (framework.wallCarriedAngularMomentumValueAt framework.helium framework.lowTemperatureRegime)
      (framework.originalTwoMotionCounterflowReadout.geometryMomentValue *
        framework.densityValueAt framework.normalDensity framework.helium framework.lowTemperatureRegime) wallSpeed := by
  have representation := framework.rotating_vessel_route_retains_selected_physical_observables statistics
  rw [representation.2.1, ← representation.1.1]
  exact framework.originalTwoMotionCounterflowReadout.wall_rotation_has_the_actual_normal_inertia_derivative wallSpeed

theorem the_temperature_endpoints_use_their_own_positive_total_densities
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics) :
    (0 < framework.totalDensityValueAt framework.helium framework.zeroTemperatureRegime /\
      framework.densityValueAt framework.normalDensity framework.helium framework.zeroTemperatureRegime /
        framework.totalDensityValueAt framework.helium framework.zeroTemperatureRegime = 0) /\
    (0 < framework.totalDensityValueAt framework.helium framework.lambdaPointRegime /\
      framework.densityValueAt framework.normalDensity framework.helium framework.lambdaPointRegime /
        framework.totalDensityValueAt framework.helium framework.lambdaPointRegime = 1) := by
  have representation := framework.rotating_vessel_route_retains_selected_physical_observables statistics
  have endpoints := (framework.rotating_vessel_route_retains_carried_inertia_and_temperature_fractions statistics).2.1
  rw [← representation.2.2.1, ← representation.2.2.2.1,
    ← representation.2.2.2.2.1, ← representation.2.2.2.2.2]
  exact ⟨⟨endpoints.1, by rw [endpoints.2.1]; simp⟩,
    ⟨endpoints.2.2.1, by rw [endpoints.2.2.2]; exact div_self (ne_of_gt endpoints.2.2.1)⟩⟩

/-- The equation-system, liquid, and regime select actual acoustic data. -/
def twoSoundModesPredictedAt (framework : HeliumTwoMotionFramework T)
    (equations : T.EquationSystem) (liquid : T.Liquid) (regime : T.Regime) : Prop :=
  let family := framework.acousticFamilyAt equations liquid regime
  let temperature := framework.temperatureValueAt liquid regime
  family.PhysicalModesAt temperature /\
    (family.secondModeAt temperature).speed < (family.firstModeAt temperature).speed

def SoundReadoutRepresentsSelectedPhysicsAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.originalTwoSoundHydrodynamicReadout.soundFamily =
      framework.acousticFamilyAt framework.hydrodynamicEquations framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.temperatureValue =
      framework.temperatureValueAt framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.normalDensityValue =
      framework.densityValueAt framework.normalDensity framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.superfluidDensityValue =
      framework.densityValueAt framework.superfluidDensity framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.selectedState.totalDensity =
      framework.totalDensityValueAt framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.entropyPerMassValue =
      framework.specificEntropyValueAt framework.helium framework.hydrodynamicRegime /\
    framework.originalTwoSoundHydrodynamicReadout.soundVelocityValue = framework.velocityValue framework.soundVelocity

def SelectedSoundCalculationAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.SoundReadoutRepresentsSelectedPhysicsAt /\
    framework.originalTwoSoundHydrodynamicReadout.CalculationInputsAt framework.selectedThermalReadout.parameters

def SelectedSoundResultAt (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.SoundReadoutRepresentsSelectedPhysicsAt /\
    framework.originalTwoSoundHydrodynamicReadout.RetainsOriginalSoundSpeedsLimitsAndViscosityQualification

theorem the_selected_thermal_and_wave_calculation_derives_the_sound_result
    (framework : HeliumTwoMotionFramework T) (calculation : framework.SelectedSoundCalculationAt) :
    framework.SelectedSoundResultAt :=
  ⟨calculation.1,
    framework.originalTwoSoundHydrodynamicReadout.the_thermal_and_hydrodynamic_inputs_derive_the_source_qualified_sound_result
      framework.selectedThermalReadout.parameters calculation.2⟩

theorem the_selected_sound_result_predicts_two_actual_modes_of_the_same_liquid
    (framework : HeliumTwoMotionFramework T) (result : framework.SelectedSoundResultAt) :
    framework.twoSoundModesPredictedAt framework.hydrodynamicEquations framework.helium framework.hydrodynamicRegime := by
  rcases result.2.1 with ⟨modes, _temperature, _firstBudget, _secondBudget, _firstError, _secondError, distinct, _waves⟩
  dsimp [twoSoundModesPredictedAt]
  rw [← result.1.1, ← result.1.2.1]
  exact ⟨modes, distinct⟩

def HydrodynamicCalculation
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedTwoMotionStatistics →
    framework.superfluidMotionPotentialAt
        framework.potentialMotion framework.helium
          framework.hydrodynamicRegime ∧
      framework.superfluidMotionCarriesNoHeatAt
          framework.potentialMotion framework.helium
            framework.hydrodynamicRegime ∧
        framework.superfluidMotionThermodynamicallyReversibleAt
            framework.potentialMotion framework.helium
              framework.hydrodynamicRegime ∧
          framework.narrowApertureSelectsSuperfluidMotionAt
              framework.potentialMotion framework.helium
                framework.hydrodynamicRegime ∧
            framework.twoVelocityHydrodynamicEquationsObtainedAt
                framework.hydrodynamicEquations framework.helium
                  framework.hydrodynamicRegime ∧
              ¬framework.normalViscosityTermsIncludedAt
                  framework.hydrodynamicEquations framework.helium
                    framework.hydrodynamicRegime ∧
                framework.SelectedSoundCalculationAt ∧
                  framework.SelectedTransportFormulaPackageAt

def EstablishedHydrodynamics
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedTwoMotionStatistics ∧
    framework.superfluidMotionPotentialAt
        framework.potentialMotion framework.helium
          framework.hydrodynamicRegime ∧
      framework.superfluidMotionCarriesNoHeatAt
          framework.potentialMotion framework.helium
            framework.hydrodynamicRegime ∧
        framework.superfluidMotionThermodynamicallyReversibleAt
            framework.potentialMotion framework.helium
              framework.hydrodynamicRegime ∧
          framework.narrowApertureSelectsSuperfluidMotionAt
              framework.potentialMotion framework.helium
                framework.hydrodynamicRegime ∧
            framework.twoVelocityHydrodynamicEquationsObtainedAt
                framework.hydrodynamicEquations framework.helium
                  framework.hydrodynamicRegime ∧
              ¬framework.normalViscosityTermsIncludedAt
                  framework.hydrodynamicEquations framework.helium
                    framework.hydrodynamicRegime ∧
                framework.twoSoundModesPredictedAt
                  framework.hydrodynamicEquations framework.helium
                    framework.hydrodynamicRegime ∧
                  (framework.originalTwoSoundHydrodynamicReadout
                    |>.RetainsOriginalSoundSpeedsLimitsAndViscosityQualification) ∧
                    framework.SoundReadoutRepresentsSelectedPhysicsAt ∧
                    framework.SelectedTransportFormulaPackageAt

theorem two_motion_description_yields_landau_hydrodynamics_and_second_sound
    (framework : HeliumTwoMotionFramework T)
    (statistics : framework.EstablishedTwoMotionStatistics)
    (calculation : framework.HydrodynamicCalculation) :
    framework.EstablishedHydrodynamics := by
  rcases calculation statistics with
    ⟨potential, noHeat, reversible, aperture, equations, omittedViscosity, soundCalculation, transport⟩
  have sound := framework.the_selected_thermal_and_wave_calculation_derives_the_sound_result soundCalculation
  exact ⟨statistics, potential, noHeat, reversible, aperture, equations, omittedViscosity,
    framework.the_selected_sound_result_predicts_two_actual_modes_of_the_same_liquid sound,
    sound.2, sound.1, transport⟩

/-- The hydrodynamic result contains controlled equation-(9) estimates,
actual one-sided limits, and omission rather than vanishing of viscosity. -/
theorem hydrodynamic_route_retains_original_second_sound_and_viscosity_scope
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.originalTwoSoundHydrodynamicReadout
      |>.RetainsOriginalSoundSpeedsLimitsAndViscosityQualification := by
  rcases hydrodynamics with
    ⟨_statistics, _potential, _noHeat, _reversible, _aperture, _equations,
      _omittedViscosity, _soundModes, readout⟩
  exact readout.1

theorem hydrodynamic_route_retains_the_same_selected_sound_family_and_state
    (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.SoundReadoutRepresentsSelectedPhysicsAt := by
  rcases hydrodynamics with
    ⟨_statistics, _potential, _noHeat, _reversible, _aperture, _equations,
      _omittedViscosity, _soundModes, _soundReadout, representation, _transport⟩
  exact representation

theorem hydrodynamic_route_retains_actual_thermodynamic_derivatives
    (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.originalTwoSoundHydrodynamicReadout.ThermodynamicCoefficientsAt :=
  (framework.hydrodynamic_route_retains_original_second_sound_and_viscosity_scope hydrodynamics).2.2.2.2

theorem hydrodynamic_route_retains_actual_one_sided_sound_limits
    (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.originalTwoSoundHydrodynamicReadout.HasOriginalZeroTemperatureAndLambdaPointLimits :=
  (framework.hydrodynamic_route_retains_original_second_sound_and_viscosity_scope hydrodynamics).2.1

theorem hydrodynamic_route_derives_both_coupled_dispersion_relations
    (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.originalTwoSoundHydrodynamicReadout.selectedState.characteristic
        (framework.originalTwoSoundHydrodynamicReadout.firstSoundSpeedValue ^ 2) = 0 /\
      framework.originalTwoSoundHydrodynamicReadout.selectedState.characteristic
        (framework.originalTwoSoundHydrodynamicReadout.secondSoundSpeedValue ^ 2) = 0 := by
  have modes := (framework.hydrodynamic_route_retains_original_second_sound_and_viscosity_scope hydrodynamics).1.1
  exact ⟨SoundPropagation.LongitudinalMode.a_nonzero_propagating_mode_satisfies_the_coupled_sound_characteristic _ _ modes.1,
    SoundPropagation.LongitudinalMode.a_nonzero_propagating_mode_satisfies_the_coupled_sound_characteristic _ _ modes.2.1⟩

theorem hydrodynamic_route_retains_selected_transport_formulas
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.SelectedTransportFormulaPackageAt := by
  rcases hydrodynamics with
    ⟨_statistics, _potential, _noHeat, _reversible, _aperture, _equations,
      _omittedViscosity, _soundModes, _soundReadout, _soundRepresentation, transport⟩
  exact transport

theorem hydrodynamic_route_retains_the_transport_domain
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics) :
    framework.originalTwoMotionCounterflowReadout.TransportDomainAt :=
  (framework.hydrodynamic_route_retains_selected_transport_formulas hydrodynamics).1

theorem the_selected_linearized_mass_current_uses_the_two_density_responses
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics) (normalSpeed superSpeed : Real) :
    framework.linearizedMassCurrentValueAt framework.helium framework.hydrodynamicRegime normalSpeed superSpeed =
      framework.densityValueAt framework.normalDensity framework.helium framework.hydrodynamicRegime * normalSpeed +
        framework.densityValueAt framework.superfluidDensity framework.helium framework.hydrodynamicRegime * superSpeed := by
  have representation := (framework.hydrodynamic_route_retains_selected_transport_formulas hydrodynamics).2
  rw [representation.2.2.2.1]
  dsimp [OriginalTwoMotionCounterflowReadout.massCurrentValueAt]
  rw [representation.1.1, representation.1.2.1]

theorem the_sound_mass_current_is_the_selected_hydrodynamic_current
    (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics)
    (mode : SoundPropagation.LongitudinalMode) :
    mode.massCurrentAmplitude framework.originalTwoSoundHydrodynamicReadout.selectedState =
      framework.linearizedMassCurrentValueAt framework.helium framework.hydrodynamicRegime
        mode.normalVelocityAmplitude mode.superfluidVelocityAmplitude := by
  have representation := framework.hydrodynamic_route_retains_the_same_selected_sound_family_and_state hydrodynamics
  rw [framework.the_selected_linearized_mass_current_uses_the_two_density_responses hydrodynamics]
  dsimp [SoundPropagation.LongitudinalMode.massCurrentAmplitude]
  rw [← representation.2.2.1, ← representation.2.2.2.1]
  rfl

theorem the_selected_linearized_entropy_current_uses_total_mass_and_specific_entropy
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics) (normalSpeed superSpeed : Real) :
    framework.linearizedEntropyCurrentValueAt framework.helium framework.hydrodynamicRegime normalSpeed superSpeed =
      (framework.totalDensityValueAt framework.helium framework.hydrodynamicRegime *
        framework.specificEntropyValueAt framework.helium framework.hydrodynamicRegime) * normalSpeed := by
  have representation := (framework.hydrodynamic_route_retains_selected_transport_formulas hydrodynamics).2
  rw [representation.2.2.2.2]
  dsimp [OriginalTwoMotionCounterflowReadout.entropyCurrentValueAt,
    OriginalTwoMotionCounterflowReadout.entropyDensityValue]
  rw [representation.1.2.2, representation.2.2.1]

theorem zero_selected_mass_current_identifies_the_relative_heat_with_thermal_entropy_flux
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics)
    (zeroMass : framework.linearizedMassCurrentValueAt framework.helium framework.hydrodynamicRegime
      framework.originalTwoMotionCounterflowReadout.normalVelocityValue
      framework.originalTwoMotionCounterflowReadout.superfluidVelocityValue = 0) :
    framework.originalTwoMotionCounterflowReadout.heatCurrentRelativeToMassFlowValue =
      framework.temperatureValueAt framework.helium framework.hydrodynamicRegime *
        framework.linearizedEntropyCurrentValueAt framework.helium framework.hydrodynamicRegime
          framework.originalTwoMotionCounterflowReadout.normalVelocityValue
          framework.originalTwoMotionCounterflowReadout.superfluidVelocityValue := by
  have representation := (framework.hydrodynamic_route_retains_selected_transport_formulas hydrodynamics).2
  rw [representation.2.2.2.1] at zeroMass
  have zero : framework.originalTwoMotionCounterflowReadout.massCurrentValue = 0 := zeroMass
  rw [framework.originalTwoMotionCounterflowReadout
    |>.zero_mass_flux_identifies_heat_with_temperature_times_entropy_current zero]
  rw [representation.2.1, representation.2.2.2.2]
  rfl

/-- A constitutive possibility within any prescribed small-velocity window,
not a constructed solution of the vessel's hydrodynamic boundary problem. -/
theorem hydrodynamic_coefficients_admit_arbitrarily_small_heat_counterflow
    (framework : HeliumTwoMotionFramework T)
    (hydrodynamics : framework.EstablishedHydrodynamics)
    (bound : Real) (positiveBound : 0 < bound) :
    (framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).HasZeroMassCounterflowWithNonzeroHeat /\
      |(framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).normalVelocityValue| < bound /\
        |(framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).superfluidVelocityValue| < bound :=
  framework.originalTwoMotionCounterflowReadout
    |>.small_counterflow_realizes_heat_transport_within_any_positive_speed_bound
      (framework.hydrodynamic_route_retains_the_transport_domain hydrodynamics) bound positiveBound

def QualifiedScope
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.PotentialVortexOrderingAssumption ∧
    framework.diluteExcitationGasAt
        framework.elementarySpectrum framework.helium
          framework.lowTemperatureRegime ∧
      framework.phononRotonMixtureIdealAt
          framework.phononClass framework.rotonClass framework.helium
            framework.lowTemperatureRegime ∧
        ¬framework.normalAndSuperfluidPartsAreLiteralParticleSpeciesAt
            framework.normalDensity framework.superfluidDensity
              framework.helium framework.lowTemperatureRegime ∧
          ¬framework.normalViscosityTermsIncludedAt
              framework.hydrodynamicEquations framework.helium
                framework.hydrodynamicRegime

def CompleteScopedResult
    (framework : HeliumTwoMotionFramework T) : Prop :=
  framework.EstablishedQuantumLiquidSpectrum ∧
    framework.EstablishedExcitationThermodynamics ∧
      framework.EstablishedSubthresholdFlow ∧
        framework.EstablishedTwoMotionStatistics ∧
          framework.EstablishedHydrodynamics ∧
            framework.QualifiedScope

theorem independent_routes_establish_complete_landau_result
    (framework : HeliumTwoMotionFramework T)
    (spectrum : framework.EstablishedQuantumLiquidSpectrum)
    (thermodynamics : framework.EstablishedExcitationThermodynamics)
    (flow : framework.EstablishedSubthresholdFlow)
    (statistics : framework.EstablishedTwoMotionStatistics)
    (hydrodynamics : framework.EstablishedHydrodynamics)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨spectrum, thermodynamics, flow, statistics, hydrodynamics, scope⟩

def toSubthresholdExcitationStabilityContext
    (framework : HeliumTwoMotionFramework T) :
    SubthresholdExcitationStabilityContext
      T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
        T.Velocity T.Velocity T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.helium
  selectedExcitationContent := framework.selectedPhononRotonContent
  selectedSpectrum := framework.elementarySpectrum
  selectedRelativeVelocity := framework.selectedFlowVelocity
  selectedThreshold := framework.criticalVelocity
  selectedRegime := framework.zeroTemperatureRegime
  descriptionValidAt := framework.descriptionValidAt
  descriptionModelsSystemAt :=
    fun description liquid regime =>
      framework.microscopicDensityFlowVelocityOperatorsAt
        description liquid regime
  elementaryExcitationSpectrumAt :=
    framework.weakExcitationsDecomposeIntoElementaryModesAt
  selectedExcitationContentAt :=
    fun content spectrum liquid regime =>
      framework.phononsAreLongitudinalSoundQuantaAt
          content.phononClass spectrum liquid regime ∧
        framework.rotonsBelongToVortexSpectrumAt
          content.rotonClass spectrum framework.vortexMotion liquid regime
  nonzeroMomentumExcitationsCoveredAt :=
    framework.elementarySpectrumCoversNonzeroMomentumExcitationsAt
  excitationEnergiesPositiveAt :=
    framework.elementaryExcitationEnergiesPositiveAt
  energyPerMomentumBoundedBelowByAt :=
    fun content spectrum threshold liquid regime =>
      framework.EnergyPerMomentumThresholdCalculatedAt
        content.phononClass content.rotonClass spectrum threshold liquid regime
  thresholdPositiveAt := framework.CriticalVelocityPositiveAt
  relativeMotionSelectedAt :=
    fun _ velocity liquid regime =>
      framework.flowRelativeToCapillaryWallsAt velocity liquid regime
  relativeSpeedBelowThresholdAt := framework.FlowSpeedBelowCriticalAt
  movingFrameExcitationEnergiesPositiveAt :=
    fun content spectrum velocity threshold liquid regime =>
      framework.movingFrameExcitationEnergiesPositiveAt
        content.phononClass content.rotonClass spectrum velocity threshold
          liquid regime
  selectedExcitationCreationForbiddenAt :=
    fun content spectrum velocity liquid regime =>
      framework.wallCannotCreateSelectedInternalExcitationsAt
        content.phononClass content.rotonClass spectrum velocity liquid regime
  selectedExcitationMomentumTransferAbsentAt :=
    fun content spectrum velocity liquid regime =>
      framework.selectedWallMomentumTransferAbsentAt
        content.phononClass content.rotonClass spectrum velocity liquid regime
  selectedExcitationDissipationAbsentAt :=
    fun content spectrum velocity liquid regime =>
      framework.selectedEnergyDissipationAbsentAt
        content.phononClass content.rotonClass spectrum velocity liquid regime
  stationaryFrictionlessRelativeMotionAt :=
    fun content velocity liquid regime =>
      framework.viscosityAbsentForSelectedFlowAt
        content.phononClass content.rotonClass velocity liquid regime
  allDissipationMechanismsAbsentAt :=
    framework.allBoundaryAndVortexDissipationMechanismsAbsentAt

def sharedSubthresholdModel
    (framework : HeliumTwoMotionFramework T) :
    SubthresholdExcitationModel
      T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
        T.Velocity T.Velocity T.Regime :=
  framework.toSubthresholdExcitationStabilityContext.selectedModel

theorem subthreshold_excitation_model_retains_paper_semantics
    (framework : HeliumTwoMotionFramework T) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SelectedSubthresholdExcitationSemanticsAt
        framework.sharedSubthresholdModel :=
  rfl

/-- Map Landau's direct absolute-zero spectrum-and-flow setup to the shared setup. -/
theorem paper_inputs_make_shared_selected_subthreshold_setup
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.SelectedPhononRotonSubthresholdSetup) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SelectedSubthresholdSetupAt framework.sharedSubthresholdModel := by
  rcases setup with
    ⟨zeroTemperatureSetup, relativeMotion, belowThreshold⟩
  rcases zeroTemperatureSetup with
    ⟨descriptionValid, modelsSystem, elementarySpectrum, phononContent,
      _phononDispersion, rotonContent, _rotonDispersion,
      _noInitialExcitations, covered, positiveEnergy⟩
  exact
    ⟨framework.subthreshold_excitation_model_retains_paper_semantics,
      ⟨descriptionValid, modelsSystem, elementarySpectrum,
        ⟨phononContent, rotonContent⟩, covered, positiveEnergy⟩,
      ⟨relativeMotion, belowThreshold⟩⟩

def toSubthresholdExcitationInterpretation
    (framework : HeliumTwoMotionFramework T) :
    SubthresholdExcitationInterpretation
      LandauTheory LandauWorld
        T.Description T.Liquid (PhononRotonExcitationContent T) T.Spectrum
          T.Velocity T.Velocity T.Regime where
  theoryUsesSubthresholdExcitationModel :=
    framework.theoryUsesSelectedSubthresholdModelAt
  subthresholdExcitationModelRepresentsWorld :=
    framework.selectedSubthresholdModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem subthreshold_flow_realizes_shared_excitation_stability
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow) :
    framework.toSubthresholdExcitationStabilityContext
      |>.EstablishedSubthresholdExcitationStabilityAt
        framework.sharedSubthresholdModel := by
  have paperSetup :=
    framework.established_subthreshold_flow_exposes_selected_setup result
  rcases result with
    ⟨_spectrum, _zeroTemperatureSetup, thresholdBound, positiveThreshold,
      _relativeMotion, _belowThreshold, positiveMovingEnergy,
      creationForbidden, momentumTransferAbsent, dissipationAbsent,
      frictionless, _sourceThresholds⟩
  let shared := framework.toSubthresholdExcitationStabilityContext
  have sharedSelectedSetup :=
    framework.paper_inputs_make_shared_selected_subthreshold_setup paperSetup
  have sharedSetup :
      shared.ExcitationSpectrumSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.1
  have thresholdCalculation :
      shared.EnergyMomentumThresholdCalculationAt
        framework.sharedSubthresholdModel := by
    intro _
    exact ⟨thresholdBound, positiveThreshold⟩
  have motionSetup :
      shared.SubthresholdMotionSetupAt
        framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.2
  have movingCalculation :
      shared.MovingExcitationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _ _
    exact ⟨positiveMovingEnergy, creationForbidden⟩
  have selectedDissipation :
      shared.SelectedDissipationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _
    exact ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation :
      shared.FrictionlessMotionInterpretationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _
    exact frictionless
  exact
    shared.applicable_route_establishes_subthreshold_excitation_stability
      (shared.setup_calculations_and_interpretation_make_route_applicable
        framework.subthreshold_excitation_model_retains_paper_semantics
          sharedSetup thresholdCalculation motionSetup movingCalculation
            selectedDissipation interpretation)

/--
Landau's absolute-zero phonon-roton wall channel realizes the direct shared
selected-excitation stability result, not only implication-valued threshold
and moving-frame calculations.

Primary-source anchor: Physical Review p. 357 for the unexcited absolute-zero
state, wall-created phonon and roton thresholds, and the scoped no-viscosity
conclusion below those thresholds.
-/
theorem subthreshold_flow_exhibits_nonvacuous_shared_excitation_stability
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow) :
    framework.sharedSubthresholdModel
      |>.NonvacuousSubthresholdExcitationStabilityAt :=
  framework.toSubthresholdExcitationStabilityContext
    |>.established_stability_exhibits_nonvacuous_subthreshold_excitation_stability
      (framework.subthreshold_flow_realizes_shared_excitation_stability
        result)

/--
Landau's selected phonon-roton wall-channel route instantiates the shared
structural explanation of scoped frictionless motion. The explained
phenomenon is the selected no-viscosity flow below threshold, not absence of
all boundary, vortex, or other dissipation mechanisms.
-/
theorem subthreshold_flow_realizes_structural_frictionless_motion_explanation
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel :=
  framework.toSubthresholdExcitationStabilityContext
    |>.established_stability_realizes_structural_frictionless_motion_explanation
      (framework.subthreshold_flow_realizes_shared_excitation_stability
        result)

/-!
Landau's source derivation retains the quantum-liquid operator setup, the
explicitly non-derived potential/vortex ordering, the phenomenological
phonon-roton spectrum calculation, and the absolute-zero wall-flow threshold
calculation as distinct contracts.
-/
def landauSubthresholdExcitationDerivationObtains
    (framework : HeliumTwoMotionFramework T) :
    LandauSubthresholdExcitationDerivation -> Prop
  | .phenomenologicalSpectrumAndWallExcitationThreshold =>
      framework.QuantumLiquidSetup ∧
        framework.PotentialVortexOrderingAssumption ∧
          framework.QuantumLiquidSpectrumCalculation ∧
            framework.SubthresholdFlowCalculation

/-- Landau's raw source contracts construct the complete shared route. -/
theorem landau_source_inputs_make_shared_subthreshold_route_applicable
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.QuantumLiquidSetup)
    (ordering : framework.PotentialVortexOrderingAssumption)
    (spectrumCalculation : framework.QuantumLiquidSpectrumCalculation)
    (flowCalculation : framework.SubthresholdFlowCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SubthresholdExcitationRouteApplicableAt
        framework.sharedSubthresholdModel := by
  have spectrum :=
    framework.operator_quantization_and_spectrum_assumptions_establish_quantum_liquid_spectrum
      setup ordering spectrumCalculation
  have establishedFlow :=
    framework.phonon_roton_threshold_excludes_selected_wall_dissipation
      spectrum flowCalculation
  rcases establishedFlow with
    ⟨_spectrum, zeroTemperatureSetup, thresholdBound, positiveThreshold,
      relativeMotion, belowThreshold, positiveMovingEnergy,
      creationForbidden, momentumTransferAbsent, dissipationAbsent,
      frictionless, _sourceThresholds⟩
  let shared := framework.toSubthresholdExcitationStabilityContext
  have paperSetup : framework.SelectedPhononRotonSubthresholdSetup :=
    ⟨zeroTemperatureSetup, relativeMotion, belowThreshold⟩
  have sharedSelectedSetup :=
    framework.paper_inputs_make_shared_selected_subthreshold_setup paperSetup
  have sharedSetup :
      shared.ExcitationSpectrumSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.1
  have thresholdCalculation :
      shared.EnergyMomentumThresholdCalculationAt
        framework.sharedSubthresholdModel := by
    intro _
    exact ⟨thresholdBound, positiveThreshold⟩
  have motionSetup :
      shared.SubthresholdMotionSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.2
  have movingCalculation :
      shared.MovingExcitationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _ _
    exact ⟨positiveMovingEnergy, creationForbidden⟩
  have selectedDissipation :
      shared.SelectedDissipationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _
    exact ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation :
      shared.FrictionlessMotionInterpretationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _
    exact frictionless
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      framework.subthreshold_excitation_model_retains_paper_semantics
        sharedSetup thresholdCalculation motionSetup movingCalculation
          selectedDissipation interpretation

/--
Landau's original spectrum and absolute-zero flow calculations realize the
shared structural explanation without first packaging their outputs as an
`EstablishedSubthresholdFlow`. The conclusion remains restricted to the
selected wall-created phonon-roton channel.

Primary-source anchor: Physical Review pp. 356-357 for the phonon-roton
spectrum, the unexcited absolute-zero state, the wall-creation thresholds,
and the resulting selected no-viscosity flow below threshold.
-/
theorem landau_source_inputs_realize_structural_frictionless_motion_explanation
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.QuantumLiquidSetup)
    (ordering : framework.PotentialVortexOrderingAssumption)
    (spectrumCalculation : framework.QuantumLiquidSpectrumCalculation)
    (flowCalculation : framework.SubthresholdFlowCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel := by
  let shared := framework.toSubthresholdExcitationStabilityContext
  exact
    shared.applicable_route_realizes_structural_frictionless_motion_explanation
      (framework.landau_source_inputs_make_shared_subthreshold_route_applicable
        setup ordering spectrumCalculation flowCalculation)

/-!
Landau's raw phenomenological spectrum and wall-flow contracts realize the
source-sensitive structural explanation. This theorem does not consume an
established shared stability result or the ordinary structural explanation.
-/
theorem
    phonon_roton_wall_threshold_realizes_source_structural_frictionless_motion_explanation
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.QuantumLiquidSetup)
    (ordering : framework.PotentialVortexOrderingAssumption)
    (spectrumCalculation : framework.QuantumLiquidSpectrumCalculation)
    (flowCalculation : framework.SubthresholdFlowCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectSourceStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel
        .phenomenologicalSpectrumAndWallExcitationThreshold
        framework.landauSubthresholdExcitationDerivationObtains := by
  let shared := framework.toSubthresholdExcitationStabilityContext
  have route :
      shared.SubthresholdExcitationRouteApplicableAt
        framework.sharedSubthresholdModel :=
    framework.landau_source_inputs_make_shared_subthreshold_route_applicable
      setup ordering spectrumCalculation flowCalculation
  have sourceRealized :
      framework.landauSubthresholdExcitationDerivationObtains
        .phenomenologicalSpectrumAndWallExcitationThreshold :=
    ⟨setup, ordering, spectrumCalculation, flowCalculation⟩
  exact
    shared
      |>.source_derivation_and_applicable_route_realize_source_structural_frictionless_motion_explanation
        .phenomenologicalSpectrumAndWallExcitationThreshold
        framework.landauSubthresholdExcitationDerivationObtains
        sourceRealized route

theorem selected_subthreshold_model_inputs_establish_shared_grounding
    (framework : HeliumTwoMotionFramework T)
    (setup : framework.SelectedPhononRotonSubthresholdSetup)
    (theoryUse :
      framework.theoryUsesSelectedSubthresholdModelAt
        .quantumLiquidTwoMotionTheory framework.sharedSubthresholdModel)
    (worldRepresentation :
      framework.selectedSubthresholdModelRepresentsWorldAt
        framework.sharedSubthresholdModel .liquidHeliumII)
    (theoryTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .quantumLiquidTwoMotionTheory
              framework.sharedSubthresholdModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumII framework.sharedSubthresholdModel claim) :
    framework.toSubthresholdExcitationStabilityContext
      |>.TheoryModelGroundingAt
        framework.toSubthresholdExcitationInterpretation
          .quantumLiquidTwoMotionTheory .liquidHeliumII
            framework.sharedSubthresholdModel := by
  apply
    framework.toSubthresholdExcitationStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.toSubthresholdExcitationInterpretation
  · exact framework.subthreshold_excitation_model_retains_paper_semantics
  · exact
      framework.paper_inputs_make_shared_selected_subthreshold_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem local_flow_establishes_grounded_shared_stability
    (framework : HeliumTwoMotionFramework T)
    (result : framework.EstablishedSubthresholdFlow)
    (theoryUse :
      framework.theoryUsesSelectedSubthresholdModelAt
        .quantumLiquidTwoMotionTheory framework.sharedSubthresholdModel)
    (worldRepresentation :
      framework.selectedSubthresholdModelRepresentsWorldAt
        framework.sharedSubthresholdModel .liquidHeliumII)
    (theoryTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .quantumLiquidTwoMotionTheory
              framework.sharedSubthresholdModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumII framework.sharedSubthresholdModel claim) :
    framework.toSubthresholdExcitationStabilityContext
      |>.TheoryModelGroundedSubthresholdExcitationStabilityAt
        framework.toSubthresholdExcitationInterpretation
          .quantumLiquidTwoMotionTheory .liquidHeliumII
            framework.sharedSubthresholdModel := by
  have established :=
    framework.subthreshold_flow_realizes_shared_excitation_stability result
  have setup :=
    framework.established_subthreshold_flow_exposes_selected_setup result
  exact
    framework.toSubthresholdExcitationStabilityContext
      |>.established_stability_and_grounding_establish_grounded_result
        framework.toSubthresholdExcitationInterpretation
          established
            (framework.selected_subthreshold_model_inputs_establish_shared_grounding
              setup theoryUse worldRepresentation
                theoryTransfer worldTransfer)

theorem grounded_landau_flow_transfers_every_shared_claim
    (framework : HeliumTwoMotionFramework T)
    (grounded :
      framework.toSubthresholdExcitationStabilityContext
        |>.TheoryModelGroundedSubthresholdExcitationStabilityAt
          framework.toSubthresholdExcitationInterpretation
            .quantumLiquidTwoMotionTheory .liquidHeliumII
              framework.sharedSubthresholdModel) :
    ∀ claim,
      (framework.toSubthresholdExcitationStabilityContext
        |>.toTheoryModelContext
          framework.toSubthresholdExcitationInterpretation
        |>.theoryEntails
          (SubthresholdExcitationStabilityContext.theoryAt
            LandauTheory.quantumLiquidTwoMotionTheory
              framework.sharedSubthresholdModel)
          claim ()) ∧
        (framework.toSubthresholdExcitationStabilityContext
          |>.toTheoryModelContext
            framework.toSubthresholdExcitationInterpretation
          |>.trueIn
            (SubthresholdExcitationStabilityContext.worldAt
              LandauWorld.liquidHeliumII
                framework.sharedSubthresholdModel)
            claim ()) :=
  framework.toSubthresholdExcitationStabilityContext
    |>.grounded_stability_transfers_every_claim_to_theory_and_world
      grounded

namespace Countermodels





theorem a_potential_vortex_gap_does_not_derive_the_spectrum_ordering :
    (MicroscopicMotion.OperatorCountermodels.ConservedStationarySectorModelAt
        MicroscopicMotion.OperatorCountermodels.reversedSectorLevels /\
      MicroscopicMotion.OperatorCountermodels.reversedSectorLevels.NonzeroEnergyIntervalAt) /\
      ¬MicroscopicMotion.OperatorCountermodels.reversedSectorLevels.PotentialLevelBelowVortexAt := by
  obtain ⟨realized, interval, notBelow⟩ :=
    MicroscopicMotion.OperatorCountermodels.a_nonzero_interval_does_not_select_the_potential_level_as_lower
  exact ⟨⟨realized, interval⟩, notBelow⟩

structure ReducedThermodynamicRotationReadout where
  thermalState : PhononRotonThermalReadout
  vesselAngularVelocityValue : Real
  excitationGasAngularVelocityValue : Real

def ExcitationThermodynamicsAvailable
    (readout : ReducedThermodynamicRotationReadout) : Prop :=
  readout.thermalState.ReconstructedThermalResultsAt /\
    readout.thermalState.totalSpecificHeatAt readout.thermalState.temperature =
      readout.thermalState.phononSpecificHeatAt readout.thermalState.temperature +
        readout.thermalState.rotonSpecificHeatAt readout.thermalState.temperature

def RotatingExcitationGasEquilibriumAt
    (readout : ReducedThermodynamicRotationReadout) : Prop :=
  0 < readout.vesselAngularVelocityValue /\
    readout.excitationGasAngularVelocityValue = readout.vesselAngularVelocityValue

noncomputable def excitationThermodynamicsWithoutRotationStatistics :
    ReducedThermodynamicRotationReadout where
  thermalState := PhononRotonThermalReadout.Countermodels.originalThermalSample
  vesselAngularVelocityValue := 1
  excitationGasAngularVelocityValue := 0

theorem excitation_thermodynamics_does_not_supply_rotating_wall_equilibrium :
    (ExcitationThermodynamicsAvailable excitationThermodynamicsWithoutRotationStatistics /\
      0 < excitationThermodynamicsWithoutRotationStatistics.vesselAngularVelocityValue) /\
      Not (RotatingExcitationGasEquilibriumAt excitationThermodynamicsWithoutRotationStatistics) := by
  have inputs := PhononRotonThermalReadout.Countermodels.the_sample_has_actual_thermal_calculation_inputs
  refine ⟨⟨⟨PhononRotonThermalReadout.Countermodels.the_sample_realizes_the_derived_heat_and_literal_exponent_boundary,
    PhononRotonThermalReadout.Countermodels.originalThermalSample.the_actual_total_heat_splits_into_the_same_two_energy_derivatives
      inputs.1 inputs.2.1 _ inputs.1.2.1⟩, by norm_num [excitationThermodynamicsWithoutRotationStatistics]⟩, ?_⟩
  norm_num [RotatingExcitationGasEquilibriumAt, excitationThermodynamicsWithoutRotationStatistics]

/--
A finite readout of Landau's two displayed elementary branches. The selected
positive momenta and coefficients stay visible so a spectrum label cannot
stand in for the p. 356-357 formulas.
-/
structure ReducedPhononRotonDispersionReadout where
  soundVelocity : Real
  phononMomentum : Real
  phononEnergy : Real
  rotonGap : Real
  rotonEffectiveMass : Real
  rotonMomentum : Real
  rotonEnergy : Real

def hasNamedElementarySpectrum
    (readout : ReducedPhononRotonDispersionReadout) : Prop :=
  0 < readout.soundVelocity ∧
    0 < readout.phononMomentum ∧
      readout.phononEnergy =
        readout.soundVelocity * readout.phononMomentum ∧
        0 < readout.rotonGap ∧
          0 < readout.rotonEffectiveMass ∧
            0 < readout.rotonMomentum ∧
              0 < readout.rotonEnergy

def retainsPhononRotonDispersionFormulas
    (readout : ReducedPhononRotonDispersionReadout) : Prop :=
  0 < readout.soundVelocity ∧
    0 < readout.phononMomentum ∧
      readout.phononEnergy =
        readout.soundVelocity * readout.phononMomentum ∧
        0 < readout.rotonGap ∧
          0 < readout.rotonEffectiveMass ∧
            0 < readout.rotonMomentum ∧
              readout.rotonEnergy =
                readout.rotonGap +
                  readout.rotonMomentum ^ 2 /
                    (2 * readout.rotonEffectiveMass)

def wrongNamedElementarySpectrum :
    ReducedPhononRotonDispersionReadout where
  soundVelocity := 1
  phononMomentum := 1
  phononEnergy := 1
  rotonGap := 1
  rotonEffectiveMass := 1
  rotonMomentum := 1
  rotonEnergy := 1

/--
Naming an elementary spectrum does not retain the selected phonon and roton
dispersion equations. The source route must project the value-level package
from its established spectrum result.
-/
theorem named_elementary_spectrum_does_not_supply_phonon_roton_dispersion_formulas :
    hasNamedElementarySpectrum wrongNamedElementarySpectrum ∧
      ¬retainsPhononRotonDispersionFormulas
        wrongNamedElementarySpectrum := by
  norm_num [hasNamedElementarySpectrum,
    retainsPhononRotonDispersionFormulas,
    wrongNamedElementarySpectrum]

structure ReducedSpectrumHydrodynamicsReadout where
  spectrum : ReducedPhononRotonDispersionReadout
  massContinuityResidualValue : Real
  momentumBalanceResidualValue : Real
  entropyTransportResidualValue : Real

def TwoVelocityHydrodynamicsAvailable
    (readout : ReducedSpectrumHydrodynamicsReadout) : Prop :=
  readout.massContinuityResidualValue = 0 ∧
    readout.momentumBalanceResidualValue = 0 ∧
      readout.entropyTransportResidualValue = 0

def elementarySpectrumWithoutHydrodynamics :
    ReducedSpectrumHydrodynamicsReadout where
  spectrum :=
    { soundVelocity := 1
      phononMomentum := 1
      phononEnergy := 1
      rotonGap := 1
      rotonEffectiveMass := 2
      rotonMomentum := 2
      rotonEnergy := 2 }
  massContinuityResidualValue := 0
  momentumBalanceResidualValue := 1
  entropyTransportResidualValue := 0

theorem an_elementary_spectrum_does_not_supply_two_velocity_hydrodynamics :
    retainsPhononRotonDispersionFormulas
        elementarySpectrumWithoutHydrodynamics.spectrum ∧
      ¬TwoVelocityHydrodynamicsAvailable
        elementarySpectrumWithoutHydrodynamics := by
  norm_num [retainsPhononRotonDispersionFormulas,
    TwoVelocityHydrodynamicsAvailable,
    elementarySpectrumWithoutHydrodynamics]

structure ReducedWallDissipationReadout where
  flowSpeedValue : Real
  phononThresholdValue : Real
  rotonThresholdValue : Real
  wallDissipationValue : Real
  vortexDissipationValue : Real

def SelectedWallChannelStable
    (readout : ReducedWallDissipationReadout) : Prop :=
  0 ≤ readout.flowSpeedValue ∧
    readout.flowSpeedValue < readout.phononThresholdValue ∧
      readout.flowSpeedValue < readout.rotonThresholdValue ∧
        readout.wallDissipationValue = 0

def AllBoundaryAndVortexDissipationAbsent
    (readout : ReducedWallDissipationReadout) : Prop :=
  readout.wallDissipationValue = 0 ∧
    readout.vortexDissipationValue = 0

def stableWallWithVortexDissipation : ReducedWallDissipationReadout where
  flowSpeedValue := 1
  phononThresholdValue := 2
  rotonThresholdValue := 3
  wallDissipationValue := 0
  vortexDissipationValue := 1

theorem selected_wall_channel_stability_does_not_exclude_every_dissipation_mechanism :
    SelectedWallChannelStable stableWallWithVortexDissipation ∧
      ¬AllBoundaryAndVortexDissipationAbsent
        stableWallWithVortexDissipation := by
  norm_num [SelectedWallChannelStable,
    AllBoundaryAndVortexDissipationAbsent,
    stableWallWithVortexDissipation]

structure ReducedRotonMomentumReadout where
  rotonGapValue : Real
  rotonEffectiveMassValue : Real
  selectedMomentumValue : Real
  selectedEnergyValue : Real
  rotonThresholdValue : Real

noncomputable def PositiveQuadraticRotonMomentumAvailable
    (readout : ReducedRotonMomentumReadout) : Prop :=
  0 < readout.rotonGapValue ∧
    0 < readout.rotonEffectiveMassValue ∧
      0 < readout.selectedMomentumValue ∧
        readout.selectedEnergyValue =
          readout.rotonGapValue +
            readout.selectedMomentumValue ^ 2 /
              (2 * readout.rotonEffectiveMassValue) ∧
          readout.rotonThresholdValue =
            Real.sqrt
              (2 * readout.rotonGapValue / readout.rotonEffectiveMassValue)

def SelectedRotonMomentumAttainsMinimum
    (readout : ReducedRotonMomentumReadout) : Prop :=
  readout.selectedEnergyValue / readout.selectedMomentumValue =
    readout.rotonThresholdValue

noncomputable def quadraticRotonAtNonminimalMomentum :
    ReducedRotonMomentumReadout where
  rotonGapValue := 2
  rotonEffectiveMassValue := 1
  selectedMomentumValue := 1
  selectedEnergyValue := 5 / 2
  rotonThresholdValue := 2

/-- A physically valid quadratic roton at one selected momentum need not
attain the global `ε(p) / p` minimum that fixes the critical velocity. -/
theorem one_quadratic_roton_momentum_does_not_attain_critical_threshold :
    PositiveQuadraticRotonMomentumAvailable
        quadraticRotonAtNonminimalMomentum ∧
      ¬SelectedRotonMomentumAttainsMinimum
        quadraticRotonAtNonminimalMomentum := by
  norm_num [PositiveQuadraticRotonMomentumAvailable,
    SelectedRotonMomentumAttainsMinimum,
    quadraticRotonAtNonminimalMomentum]

structure ReducedCriticalVelocityReadout where
  soundVelocityValue : Real
  rotonGapValue : Real
  rotonEffectiveMassValue : Real
  phononThresholdValue : Real
  rotonThresholdValue : Real
  selectedCriticalVelocityValue : Real

def PositiveCriticalVelocityAvailable
    (readout : ReducedCriticalVelocityReadout) : Prop :=
  0 < readout.soundVelocityValue ∧
    0 < readout.rotonGapValue ∧
      0 < readout.rotonEffectiveMassValue ∧
        0 < readout.phononThresholdValue ∧
          0 < readout.rotonThresholdValue ∧
            0 < readout.selectedCriticalVelocityValue ∧
              readout.selectedCriticalVelocityValue =
                min readout.phononThresholdValue
                  readout.rotonThresholdValue

noncomputable def RetainsBranchThresholdFormulas
    (readout : ReducedCriticalVelocityReadout) : Prop :=
  readout.phononThresholdValue = readout.soundVelocityValue ∧
    readout.rotonThresholdValue =
      Real.sqrt
        (2 * readout.rotonGapValue / readout.rotonEffectiveMassValue) ∧
      readout.selectedCriticalVelocityValue =
        min readout.phononThresholdValue readout.rotonThresholdValue

def positiveCriticalVelocityWithoutRotonThreshold :
    ReducedCriticalVelocityReadout where
  soundVelocityValue := 1
  rotonGapValue := 2
  rotonEffectiveMassValue := 1
  phononThresholdValue := 1
  rotonThresholdValue := 1
  selectedCriticalVelocityValue := 1

/-- Naming a positive critical velocity does not reconstruct Landau's two
branch-specific `ε(p) / p` calculations. -/
theorem a_critical_velocity_label_does_not_supply_branch_threshold_formulas :
    PositiveCriticalVelocityAvailable
        positiveCriticalVelocityWithoutRotonThreshold ∧
      ¬RetainsBranchThresholdFormulas
        positiveCriticalVelocityWithoutRotonThreshold := by
  simp [PositiveCriticalVelocityAvailable,
    RetainsBranchThresholdFormulas,
    positiveCriticalVelocityWithoutRotonThreshold]

open OriginalPhononRotonThermodynamicReadout
open OriginalTwoMotionCounterflowReadout
open OriginalTwoSoundHydrodynamicReadout

noncomputable def positiveSoundWithoutPhononEnergy :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    phononEnergyValue := 23 }

theorem positive_sound_speed_does_not_fix_the_phonon_energy :
    0 < positiveSoundWithoutPhononEnergy.soundSpeedValue ∧
      ¬(positiveSoundWithoutPhononEnergy.phononEnergyValue =
        positiveSoundWithoutPhononEnergy.soundSpeedValue *
          positiveSoundWithoutPhononEnergy.phononMomentumValue) := by
  change (0 : Real) < 3 ∧ Not ((23 : Real) = 3 * 8)
  norm_num

noncomputable def phononDispersionWithoutRotonEnergy :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    rotonEnergyValue := 15 }

theorem phonon_dispersion_does_not_fix_the_quadratic_roton_energy :
    phononDispersionWithoutRotonEnergy.phononEnergyValue =
        phononDispersionWithoutRotonEnergy.soundSpeedValue *
          phononDispersionWithoutRotonEnergy.phononMomentumValue ∧
      ¬(phononDispersionWithoutRotonEnergy.rotonEnergyValue =
        phononDispersionWithoutRotonEnergy.rotonGapValue +
          phononDispersionWithoutRotonEnergy.rotonMomentumValue ^ 2 /
            (2 * phononDispersionWithoutRotonEnergy.rotonEffectiveMassValue)) := by
  change (24 : Real) = 3 * 8 ∧ Not ((15 : Real) = 8 + 8 ^ 2 / (2 * 4))
  norm_num
  intro equality
  change (15 : Real) = 8 + 8 at equality
  norm_num at equality

theorem the_original_roton_energy_minimum_is_not_the_velocity_minimizing_momentum :
    physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonEnergyMinimumMomentumValue = 0 ∧
      ¬(physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonEnergyMinimumMomentumValue =
        physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonMomentumValue) := by
  norm_num [physicalOriginalQuadraticRotonAndLowTemperatureGas]

noncomputable def quadraticRotonAwayFromWallThreshold :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    rotonMomentumValue := 4
    rotonEnergyValue := 10 }

theorem a_quadratic_roton_energy_does_not_select_the_threshold_minimizer :
    quadraticRotonAwayFromWallThreshold.rotonEnergyValue =
        quadraticRotonAwayFromWallThreshold.rotonGapValue +
          quadraticRotonAwayFromWallThreshold.rotonMomentumValue ^ 2 /
            (2 * quadraticRotonAwayFromWallThreshold.rotonEffectiveMassValue) ∧
      ¬(quadraticRotonAwayFromWallThreshold.rotonEnergyValue /
        quadraticRotonAwayFromWallThreshold.rotonMomentumValue =
          quadraticRotonAwayFromWallThreshold.rotonThresholdValue) := by
  change (10 : Real) = 8 + 4 ^ 2 / (2 * 4) ∧ Not ((10 : Real) / 4 = 2)
  norm_num
  change (10 : Real) = 8 + 2
  norm_num

theorem the_phonon_wall_threshold_does_not_equal_the_roton_threshold :
    physicalOriginalQuadraticRotonAndLowTemperatureGas.phononThresholdValue =
        physicalOriginalQuadraticRotonAndLowTemperatureGas.soundSpeedValue ∧
      ¬(physicalOriginalQuadraticRotonAndLowTemperatureGas.rotonThresholdValue =
        physicalOriginalQuadraticRotonAndLowTemperatureGas.soundSpeedValue) := by
  change (3 : Real) = 3 ∧ Not ((2 : Real) = 3)
  norm_num

noncomputable def phononSubthresholdFlowAboveRotonThreshold :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    selectedFlowSpeedValue := 5 / 2 }

theorem the_phonon_speed_bound_does_not_exclude_roton_creation :
    phononSubthresholdFlowAboveRotonThreshold.selectedFlowSpeedValue <
        phononSubthresholdFlowAboveRotonThreshold.phononThresholdValue ∧
      ¬(phononSubthresholdFlowAboveRotonThreshold.selectedFlowSpeedValue <
        phononSubthresholdFlowAboveRotonThreshold.rotonThresholdValue) := by
  norm_num [phononSubthresholdFlowAboveRotonThreshold,
    physicalOriginalQuadraticRotonAndLowTemperatureGas]

noncomputable def lowTemperatureWithoutDebyeHeatLaw :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    thermalState :=
      { PhononRotonThermalReadout.Countermodels.originalThermalSample with
        phononSpecificEnergyAt := fun temperature =>
          PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient *
            temperature ^ 3 } }

theorem the_low_temperature_gap_regime_does_not_supply_debye_heat_capacity :
    lowTemperatureWithoutDebyeHeatLaw.boltzmannConstantValue *
        lowTemperatureWithoutDebyeHeatLaw.temperatureValue <
          lowTemperatureWithoutDebyeHeatLaw.rotonGapValue ∧
      ¬(lowTemperatureWithoutDebyeHeatLaw.phononHeatCapacityValue =
        lowTemperatureWithoutDebyeHeatLaw.phononHeatCoefficientValue *
          lowTemperatureWithoutDebyeHeatLaw.temperatureValue ^ 3) := by
  constructor
  · norm_num [lowTemperatureWithoutDebyeHeatLaw, physicalOriginalQuadraticRotonAndLowTemperatureGas,
      PhononRotonThermalReadout.Countermodels.originalThermalSample,
      PhononRotonThermalReadout.Countermodels.originalParameterSample]
  · have positive := (PhononRotonThermalReadout.Countermodels.originalParameterSample.both_thermal_normalizations_are_positive
          PhononRotonThermalReadout.Countermodels.the_parameter_sample_has_a_positive_physical_domain).1
    have derivative : deriv (fun temperature : Real =>
      PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient * temperature ^ 3)
      (1 / 4) = PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient *
        (3 * (1 / 4 : Real) ^ 2) := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one] using
        (((hasDerivAt_id (1 / 4 : Real)).pow 3).const_mul
          PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient).deriv
    change Not (deriv (fun temperature : Real =>
        PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient *
          temperature ^ 3) (1 / 4) =
      (4 * PhononRotonThermalReadout.Countermodels.originalParameterSample.phononEnergyCoefficient) *
        (1 / 4 : Real) ^ 3)
    rw [derivative]
    norm_num
    nlinarith

noncomputable def completeThermodynamicsWithoutCorrectWallThreshold :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    rotonThresholdValue := 3 }

theorem complete_low_temperature_thermodynamics_does_not_supply_the_independent_wall_threshold :
    (completeThermodynamicsWithoutCorrectWallThreshold
        |>.RetainsOriginalSpectrumAndLowTemperatureThermodynamics) ∧
      ¬(completeThermodynamicsWithoutCorrectWallThreshold
        |>.HasOriginalAttainedPhononAndRotonWallThresholds) := by
  constructor
  · change
      (physicalOriginalQuadraticRotonAndLowTemperatureGas
          |>.HasOriginalPhononAndZeroMomentumRotonDispersion) ∧
        (physicalOriginalQuadraticRotonAndLowTemperatureGas
          |>.HasOriginalDiluteLowTemperatureHeatCapacity)
    have source :=
      original_zero_momentum_roton_threshold_and_dilute_heat_laws_are_inhabited
    exact ⟨source.1, source.2.2⟩
  · intro thresholds
    have squareRelation := thresholds.2.2.2.1
    change (3 : Real) ^ 2 = 2 * 8 / 4 at squareRelation
    norm_num at squareRelation
    change (9 : Real) = 4 at squareRelation
    norm_num at squareRelation

/-- A single classical gapped level has a positive Boltzmann occupation but
no three-dimensional translational density-of-states factor. -/
noncomputable def debyeHeatWithoutThreeDimensionalRotons :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    thermalState :=
      { PhononRotonThermalReadout.Countermodels.originalThermalSample with
        rotonNumberPerMassAt := PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor
        rotonSpecificEnergyAt := fun temperature =>
          PhononRotonThermalReadout.Countermodels.originalParameterSample.rotonGap *
            PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor temperature } }

theorem debye_heat_capacity_does_not_supply_the_three_dimensional_roton_population :
    debyeHeatWithoutThreeDimensionalRotons.phononHeatCapacityValue =
        debyeHeatWithoutThreeDimensionalRotons.phononHeatCoefficientValue *
          debyeHeatWithoutThreeDimensionalRotons.temperatureValue ^ 3 ∧
      Not (∀ temperature, 0 < temperature ->
        debyeHeatWithoutThreeDimensionalRotons.thermalState.rotonNumberPerMassAt temperature =
          debyeHeatWithoutThreeDimensionalRotons.thermalState.parameters.classicalRotonNumberPerMass temperature) := by
  constructor
  · exact PhononRotonThermalReadout.Countermodels.originalParameterSample.the_phonon_heat_is_the_derivative_of_the_same_energy (1 / 4)
  · intro family
    have atOne := family 1 (by norm_num)
    have atFour := family 4 (by norm_num)
    change PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor 1 =
      PhononRotonThermalReadout.Countermodels.originalParameterSample.classicalRotonNumberPerMass 1 at atOne
    change PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor 4 =
      PhononRotonThermalReadout.Countermodels.originalParameterSample.classicalRotonNumberPerMass 4 at atFour
    have positiveOne : 0 < PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor 1 :=
      Real.exp_pos _
    have positiveFour : 0 < PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor 4 :=
      Real.exp_pos _
    norm_num [PhononRotonThermalParameters.classicalRotonNumberPerMass] at atOne atFour
    have coefficient :
        PhononRotonThermalReadout.Countermodels.originalParameterSample.rotonPopulationPrefactor = 1 := by
      exact (mul_eq_right₀ (ne_of_gt positiveOne)).mp atOne.symm
    rw [coefficient] at atFour
    nlinarith

theorem the_single_level_control_has_a_positive_population_and_actual_energy_derivative :
    0 < debyeHeatWithoutThreeDimensionalRotons.rotonPopulationValue /\
      HasDerivAt debyeHeatWithoutThreeDimensionalRotons.thermalState.rotonSpecificEnergyAt
        (PhononRotonThermalReadout.Countermodels.originalParameterSample.rotonGap *
          (PhononRotonThermalReadout.Countermodels.originalParameterSample.activationFactor (1 / 4) *
            (PhononRotonThermalReadout.Countermodels.originalParameterSample.gapTemperature /
              (1 / 4 : Real) ^ 2))) (1 / 4) := by
  refine ⟨Real.exp_pos _, ?_⟩
  convert (PhononRotonThermalReadout.Countermodels.originalParameterSample.activation_has_the_actual_temperature_derivative (1 / 4) (by norm_num)).const_mul
      PhononRotonThermalReadout.Countermodels.originalParameterSample.rotonGap
    using 1
  ring

noncomputable def experimentalGapWithoutExperimentalEffectiveMass :
    OriginalPhononRotonThermodynamicReadout :=
  { physicalOriginalQuadraticRotonAndLowTemperatureGas with
    heliumAtomMassValue := 1 }

theorem the_measured_gap_does_not_fix_the_measured_effective_mass_ratio :
    experimentalGapWithoutExperimentalEffectiveMass.rotonGapValue /
        experimentalGapWithoutExperimentalEffectiveMass.boltzmannConstantValue = 8 ∧
      ¬(7 ≤ experimentalGapWithoutExperimentalEffectiveMass.rotonEffectiveMassValue /
        experimentalGapWithoutExperimentalEffectiveMass.heliumAtomMassValue) := by
  change (8 : Real) / 1 = 8 ∧ Not (7 ≤ (4 : Real) / 1)
  norm_num

/-- This boundary concerns every exact partition of a finite unit-mass
specimen, not arbitrary microscopic interpretations of the source liquid. -/
theorem a_two_motion_density_decomposition_is_not_a_partition_of_helium_atoms :
    (fractionalPhononResponse.HasTwoMotionMassFractions /\
      ∀ axis driftAxis, HasDerivAt (phononMassCurrentAt axis driftAxis)
        (if axis = driftAxis then fractionalPhononResponse.normalDensityValue else 0) 0) /\
      Not (fractionalPhononResponse.ExactAtomPartitionAt 100 1 1) :=
  an_actual_phonon_response_does_not_supply_an_exact_atom_partition

theorem zero_total_mass_current_does_not_mean_zero_entropy_transport :
    physicalTwoMotionCounterflow.massCurrentValue = 0 ∧
      ¬(physicalTwoMotionCounterflow.entropyCurrentValue = 0) := by
  refine ⟨actual_counterflow_values.2.1, ?_⟩
  rw [actual_counterflow_values.2.2.1]
  norm_num

theorem a_heatless_superfluid_motion_does_not_eliminate_normal_heat_transport :
    physicalTwoMotionCounterflow.superfluidHeatCurrentValue = 0 ∧
      ¬(physicalTwoMotionCounterflow.normalHeatCurrentValue = 0) := by
  refine ⟨actual_counterflow_values.2.2.2.2, ?_⟩
  rw [actual_counterflow_values.2.2.2.1]
  norm_num

theorem wall_carried_normal_motion_does_not_rotate_the_whole_liquid :
    physicalTwoMotionCounterflow.normalAngularVelocityValue =
        physicalTwoMotionCounterflow.wallAngularVelocityValue ∧
      ¬(physicalTwoMotionCounterflow.carriedMomentOfInertiaValue =
        physicalTwoMotionCounterflow.fullMomentOfInertiaValue) :=
  ⟨rfl, ne_of_lt the_physical_control_retains_rotating_mass_fractions.2.2.2.1⟩

noncomputable def reducedInertiaWithMovingSuperfluid : OriginalTwoMotionCounterflowReadout :=
  { physicalTwoMotionCounterflow with superfluidAngularVelocityValue := 1 }

theorem reduced_carried_inertia_does_not_by_itself_make_superflow_stationary :
    reducedInertiaWithMovingSuperfluid.carriedMomentOfInertiaValue <
        reducedInertiaWithMovingSuperfluid.fullMomentOfInertiaValue ∧
      ¬(reducedInertiaWithMovingSuperfluid.superfluidAngularVelocityValue = 0) := by
  norm_num [reducedInertiaWithMovingSuperfluid, physicalTwoMotionCounterflow,
    carriedMomentOfInertiaValue, angularMomentumValue, fullMomentOfInertiaValue]

noncomputable def zeroTemperatureFractionWithoutLambdaEndpoint :
    OriginalTwoMotionCounterflowReadout :=
  { physicalTwoMotionCounterflow with lambdaPointNormalDensityValue := 2 }

theorem the_absolute_zero_normal_fraction_does_not_fix_the_lambda_point_endpoint :
    zeroTemperatureFractionWithoutLambdaEndpoint.absoluteZeroNormalDensityValue = 0 ∧
      ¬(zeroTemperatureFractionWithoutLambdaEndpoint.lambdaPointNormalDensityValue =
        zeroTemperatureFractionWithoutLambdaEndpoint.lambdaPointTotalDensityValue) := by
  norm_num [zeroTemperatureFractionWithoutLambdaEndpoint, physicalTwoMotionCounterflow]

theorem the_first_sound_speed_does_not_equal_the_second_sound_speed :
    physicalOriginalTwoSoundModes.firstSoundSpeedValue ^ 2 =
        physicalOriginalTwoSoundModes.pressureDensityDerivativeValue ∧
      ¬(physicalOriginalTwoSoundModes.secondSoundSpeedValue =
        physicalOriginalTwoSoundModes.firstSoundSpeedValue) := by
  norm_num [physicalOriginalTwoSoundModes, firstSoundSpeedValue, secondSoundSpeedValue,
    pressureDensityDerivativeValue, selectedState, SoundPropagation.Countermodels.leadingPhononFamily,
    SoundPropagation.Countermodels.leadingFamilyWithNormalDensity,
    SoundPropagation.Countermodels.every_leading_state_is_realized_by_one_actual_potential,
    SoundPropagation.Countermodels.leadingState, SoundPropagation.LongitudinalMode.densityBranch,
    SoundPropagation.LongitudinalMode.entropyBranch, SoundPropagation.ThermodynamicState.secondSoundEstimateSquared]
  change (1 : Real) ≠ 2
  norm_num

noncomputable def secondSoundWithoutItsLowTemperatureLimit :
    OriginalTwoSoundHydrodynamicReadout :=
  { physicalOriginalTwoSoundModes with
    soundFamily := SoundPropagation.Countermodels.changedResponseFamily
    normalDensityAt := fun temperature => temperature ^ 2 / 4 }

theorem finite_temperature_second_sound_does_not_fix_its_zero_temperature_limit :
    secondSoundWithoutItsLowTemperatureLimit.secondSoundSpeedValue ^ 2 =
        secondSoundWithoutItsLowTemperatureLimit.temperatureValue *
          secondSoundWithoutItsLowTemperatureLimit.entropyPerMassValue ^ 2 *
            secondSoundWithoutItsLowTemperatureLimit.superfluidDensityValue /
              (secondSoundWithoutItsLowTemperatureLimit.specificHeatValue *
                secondSoundWithoutItsLowTemperatureLimit.normalDensityValue) ∧
      ¬Tendsto (fun temperature => (secondSoundWithoutItsLowTemperatureLimit.soundFamily.secondModeAt temperature).speed)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (secondSoundWithoutItsLowTemperatureLimit.soundVelocityValue / Real.sqrt 3)) := by
  constructor
  · norm_num [secondSoundWithoutItsLowTemperatureLimit, physicalOriginalTwoSoundModes,
      secondSoundSpeedValue, entropyPerMassValue, specificHeatValue,
      OriginalTwoSoundHydrodynamicReadout.normalDensityValue,
      OriginalTwoSoundHydrodynamicReadout.superfluidDensityValue,
      selectedState, SoundPropagation.Countermodels.changedResponseFamily,
      SoundPropagation.Countermodels.leadingFamilyWithNormalDensity,
      SoundPropagation.Countermodels.every_leading_state_is_realized_by_one_actual_potential,
      SoundPropagation.Countermodels.leadingState, SoundPropagation.LongitudinalMode.entropyBranch,
      SoundPropagation.ThermodynamicState.secondSoundEstimateSquared]
    change (1 : Real) ^ 2 = (1 / 2) * 3 / (3 / 2 * 1)
    norm_num
  · exact SoundPropagation.Countermodels.the_same_finite_temperature_state_and_waves_do_not_fix_the_low_temperature_limit.2.2.2

theorem vanishing_lambda_point_sound_does_not_erase_finite_temperature_second_sound :
    Tendsto (fun temperature => (physicalOriginalTwoSoundModes.soundFamily.secondModeAt temperature).speed)
        (nhdsWithin physicalOriginalTwoSoundModes.lambdaTemperatureValue (Set.Iio physicalOriginalTwoSoundModes.lambdaTemperatureValue)) (nhds 0) ∧
      ¬(physicalOriginalTwoSoundModes.secondSoundSpeedValue = 0) := by
  refine ⟨SoundPropagation.Countermodels.the_leading_second_sound_vanishes_as_an_actual_lambda_limit, ?_⟩
  have actual := SoundPropagation.Countermodels.both_families_have_the_same_two_nonzero_sound_speeds_at_the_selected_temperature.2.1
  change (SoundPropagation.Countermodels.leadingPhononFamily.secondModeAt 2).speed ≠ 0
  rw [actual]
  norm_num

theorem omitting_normal_viscosity_from_the_displayed_equations_does_not_make_it_zero :
    (physicalOriginalTwoSoundModes.soundFamily.firstModeAt physicalOriginalTwoSoundModes.temperatureValue).LinearWaveEquationsAt
        physicalOriginalTwoSoundModes.selectedState physicalOriginalTwoSoundModes.waveNumberValue ∧
      ¬(physicalOriginalTwoSoundModes.physicalNormalViscosityValue = 0) := by
  exact ⟨SoundPropagation.Countermodels.both_selected_modes_satisfy_actual_nonzero_wave_number_field_equations.1.2.2.2.2,
    by norm_num [physicalOriginalTwoSoundModes]⟩

end Countermodels

theorem the_selected_sound_modes_admit_arbitrarily_small_actual_fields
    {T : LandauTypes} (framework : HeliumTwoMotionFramework T) (hydrodynamics : framework.EstablishedHydrodynamics)
    (mode : SoundPropagation.LongitudinalMode)
    (selected : mode = framework.originalTwoSoundHydrodynamicReadout.soundFamily.firstModeAt
        framework.originalTwoSoundHydrodynamicReadout.temperatureValue \/
      mode = framework.originalTwoSoundHydrodynamicReadout.soundFamily.secondModeAt
        framework.originalTwoSoundHydrodynamicReadout.temperatureValue)
    (densityBound temperatureBound velocityBound : Real)
    (densityPositive : 0 < densityBound) (temperaturePositive : 0 < temperatureBound)
    (velocityPositive : 0 < velocityBound) :
    ∃ small : SoundPropagation.LongitudinalMode, small.speed = mode.speed /\
      small.PropagatingWaveAt framework.originalTwoSoundHydrodynamicReadout.selectedState
        framework.originalTwoSoundHydrodynamicReadout.waveNumberValue /\
      (∀ time position,
        |small.densityAmplitude * small.profile framework.originalTwoSoundHydrodynamicReadout.waveNumberValue time position| < densityBound /\
        |small.temperatureAmplitude * small.profile framework.originalTwoSoundHydrodynamicReadout.waveNumberValue time position| < temperatureBound /\
        |small.normalVelocityAmplitude * small.profile framework.originalTwoSoundHydrodynamicReadout.waveNumberValue time position| < velocityBound /\
        |small.superfluidVelocityAmplitude * small.profile framework.originalTwoSoundHydrodynamicReadout.waveNumberValue time position| < velocityBound) /\
      small.densityCouplingCorrection framework.originalTwoSoundHydrodynamicReadout.selectedState =
        mode.densityCouplingCorrection framework.originalTwoSoundHydrodynamicReadout.selectedState /\
      small.entropyCouplingCorrection framework.originalTwoSoundHydrodynamicReadout.selectedState =
        mode.entropyCouplingCorrection framework.originalTwoSoundHydrodynamicReadout.selectedState := by
  have source := framework.hydrodynamic_route_retains_original_second_sound_and_viscosity_scope hydrodynamics
  have modes := source.1.1
  have fields := source.1.2.2.2.2.2.2.2
  have physical : mode.PropagatingAt framework.originalTwoSoundHydrodynamicReadout.selectedState := by
    rcases selected with first | second
    · rw [first]
      exact modes.1
    · rw [second]
      exact modes.2.1
  obtain ⟨small, same, wave, density, temperature, normal, superfluid, firstCorrection, secondCorrection⟩ :=
    mode.actual_propagating_waves_admit_arbitrarily_small_perturbations
      framework.originalTwoSoundHydrodynamicReadout.selectedState framework.originalTwoSoundHydrodynamicReadout.waveNumberValue
      physical fields.1.2.1 densityBound temperatureBound velocityBound densityPositive temperaturePositive velocityPositive
  refine ⟨small, same, wave, ?_, firstCorrection, secondCorrection⟩
  intro time position
  exact ⟨lt_of_le_of_lt (small.the_actual_field_is_bounded_by_its_amplitude _ _ time position) density,
    lt_of_le_of_lt (small.the_actual_field_is_bounded_by_its_amplitude _ _ time position) temperature,
    lt_of_le_of_lt (small.the_actual_field_is_bounded_by_its_amplitude _ _ time position) normal,
    lt_of_le_of_lt (small.the_actual_field_is_bounded_by_its_amplitude _ _ time position) superfluid⟩

end HeliumTwoMotionFramework

namespace PhononRotonThermalReadout

def PrintedQuarticHeatFamilyAt (printedHeat : Real -> Real) (upperTemperature : Real) : Prop :=
  ∃ coefficient : Real, 0 < coefficient /\
    ∀ temperature, 0 < temperature -> temperature < upperTemperature ->
      printedHeat temperature = coefficient * temperature ^ 4

def PrintedHeatHasThermodynamicMeaningAt (readout : PhononRotonThermalReadout)
    (printedHeat : Real -> Real) (upperTemperature : Real) : Prop :=
  ∀ temperature, 0 < temperature -> temperature < upperTemperature ->
    printedHeat temperature = readout.phononSpecificHeatAt temperature

theorem the_literal_quartic_heat_reading_is_incompatible_with_the_quartic_energy_derivative
    (readout : PhononRotonThermalReadout) (domain : readout.PhysicalDomainAt)
    (families : readout.ThermalModelFamiliesAt) (printedHeat : Real -> Real)
    (upperTemperature : Real) (positiveWindow : 0 < upperTemperature)
    (printed : PrintedQuarticHeatFamilyAt printedHeat upperTemperature) :
    Not (readout.PrintedHeatHasThermodynamicMeaningAt printedHeat upperTemperature) := by
  rcases printed with ⟨coefficient, _positive, formula⟩
  intro meaning
  apply readout.a_quartic_energy_family_rejects_the_literal_quartic_heat_law_on_every_positive_window
    domain families upperTemperature positiveWindow
  exact ⟨coefficient, fun temperature positive below =>
    (meaning temperature positive below).symm.trans (formula temperature positive below)⟩

namespace Countermodels

noncomputable def literalQuarticHeat (temperature : Real) : Real :=
  originalParameterSample.phononEnergyCoefficient * temperature ^ 4

theorem the_literal_quartic_heat_reading_is_inhabited :
    PrintedQuarticHeatFamilyAt literalQuarticHeat 1 :=
  ⟨originalParameterSample.phononEnergyCoefficient,
    (originalParameterSample.both_thermal_normalizations_are_positive
      the_parameter_sample_has_a_positive_physical_domain).1, fun _ _ _ => rfl⟩

theorem the_literal_heat_and_energy_families_do_not_supply_thermodynamic_consistency :
    (originalThermalSample.ThermalCalculationInputsAt /\ PrintedQuarticHeatFamilyAt literalQuarticHeat 1) /\
      Not (originalThermalSample.PrintedHeatHasThermodynamicMeaningAt literalQuarticHeat 1) :=
  ⟨⟨the_sample_has_actual_thermal_calculation_inputs, the_literal_quartic_heat_reading_is_inhabited⟩,
    originalThermalSample.the_literal_quartic_heat_reading_is_incompatible_with_the_quartic_energy_derivative
      the_sample_has_actual_thermal_calculation_inputs.1
      the_sample_has_actual_thermal_calculation_inputs.2.1 literalQuarticHeat 1 (by norm_num)
      the_literal_quartic_heat_reading_is_inhabited⟩

end Countermodels
end PhononRotonThermalReadout

namespace PhononRotonGasData.Countermodels

noncomputable def originalContinuousGas : PhononRotonGasData (Fin 3 -> Real) where
  parameters := PhononRotonThermalReadout.Countermodels.originalParameterSample
  momentumMeasure := volume
  momentumComponent := fun axis momentum => momentum axis

def nonzeroTestMomentum : Fin 3 -> Real := fun axis => if axis = 0 then 4 else 0

theorem the_test_mode_has_positive_momentum_and_the_original_roton_energy :
    originalContinuousGas.momentumSquared nonzeroTestMomentum = 16 /\
      originalContinuousGas.rotonEnergy nonzeroTestMomentum = 10 := by
  norm_num [momentumSquared, rotonEnergy, originalContinuousGas, nonzeroTestMomentum, Fin.sum_univ_three,
    PhononRotonThermalReadout.Countermodels.originalParameterSample]
  change (8 : Real) + 2 = 10
  norm_num

theorem the_weak_gap_inequality_does_not_give_one_percent_actual_response_accuracy :
    (originalContinuousGas.parameters.boltzmannConstant * (4 : Real) < originalContinuousGas.parameters.rotonGap /\
      0 < originalContinuousGas.momentumSquared nonzeroTestMomentum) /\
    Not (|(originalContinuousGas.quantumRotonData .bose 4).responseWeight nonzeroTestMomentum -
      (originalContinuousGas.rotonData 4).responseWeight nonzeroTestMomentum| ≤
        (1 / 100 : Real) * (originalContinuousGas.rotonData 4).responseWeight nonzeroTestMomentum) := by
  refine ⟨?_, ?_⟩
  · rw [the_test_mode_has_positive_momentum_and_the_original_roton_energy.1]
    norm_num [originalContinuousGas, PhononRotonThermalReadout.Countermodels.originalParameterSample]
  · let weight : Real := Real.exp (-(5 / 2 : Real))
    have positiveWeight : 0 < weight := Real.exp_pos _
    have smallWeight : weight < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have exponentialCube : Real.exp (3 : Real) = Real.exp 1 ^ 3 := by
      rw [show (3 : Real) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      ring
    have exponentialBound : Real.exp (5 / 2 : Real) < 27 := by
      apply lt_trans (Real.exp_lt_exp.mpr (by norm_num : (5 / 2 : Real) < 3))
      rw [exponentialCube]
      nlinarith [mul_pos (sub_pos.mpr Real.exp_one_lt_three)
        (by positivity : 0 < Real.exp 1 ^ 2 + 3 * Real.exp 1 + 9)]
    have lowerWeight : (1 / 27 : Real) < weight := by
      dsimp [weight]
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_lt_one_div_of_lt (Real.exp_pos _) exponentialBound
    have activation :
        OriginalExcitationActivation.boltzmannWeight (originalContinuousGas.quantumRotonData .bose 4) nonzeroTestMomentum = weight := by
      change Real.exp (-(1 / (originalContinuousGas.parameters.boltzmannConstant * 4)) *
        originalContinuousGas.rotonEnergy nonzeroTestMomentum) = weight
      rw [the_test_mode_has_positive_momentum_and_the_original_roton_energy.2]
      norm_num [originalContinuousGas, PhononRotonThermalReadout.Countermodels.originalParameterSample, weight]
    have quantumWeight :
        (originalContinuousGas.quantumRotonData .bose 4).responseWeight nonzeroTestMomentum = weight / (1 - weight) ^ 2 := by
      rw [OriginalExcitationActivation.the_actual_response_weight_is_the_squared_activation_ratio
        (originalContinuousGas.quantumRotonData .bose 4) nonzeroTestMomentum
        (by norm_num [quantumRotonData, rotonData, originalContinuousGas,
          PhononRotonThermalReadout.Countermodels.originalParameterSample])
        (by change 0 < originalContinuousGas.rotonEnergy nonzeroTestMomentum
            rw [the_test_mode_has_positive_momentum_and_the_original_roton_energy.2]
            norm_num), activation]
      change weight / (1 - 1 * weight) ^ 2 = _
      rw [one_mul]
    have classicalWeight :
        (originalContinuousGas.rotonData 4).responseWeight nonzeroTestMomentum = weight := by
      rw [originalContinuousGas.the_classical_roton_response_weight_equals_its_occupation,
        originalContinuousGas.the_classical_roton_occupation_is_the_same_activation_weight .bose, activation]
    intro accuracy
    rw [quantumWeight, classicalWeight] at accuracy
    have upper := (abs_le.mp accuracy).2
    have relative : 1 / (1 - weight) ^ 2 - 1 ≤ (1 / 100 : Real) := by
      by_contra failure
      have strict : (1 / 100 : Real) < 1 / (1 - weight) ^ 2 - 1 := lt_of_not_ge failure
      have product := mul_pos positiveWeight (sub_pos.mpr strict)
      simp only [div_eq_mul_inv, one_mul] at upper product
      nlinarith
    have squareLower : (1 : Real) ≤ (101 / 100 : Real) * (1 - weight) ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr smallWeight))).mp
      linarith
    have squareUpper : (1 - weight) ^ 2 < (26 / 27 : Real) ^ 2 :=
      (sq_lt_sq₀ (le_of_lt (sub_pos.mpr smallWeight)) (by norm_num)).mpr (by linarith)
    nlinarith

end PhononRotonGasData.Countermodels

end PhysicsLogic.Papers.LandauSuperfluidity1941
