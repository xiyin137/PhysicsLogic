import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Finset.Lattice.Fold
import PhysicsLogic.Framework.FiniteVelocityCommutatorCone
import PhysicsLogic.Framework.SpectralGapClustering
import PhysicsLogic.Paradigm.ThermodynamicLimit

/-!
# Formal Logic of Nachtergaele-Sims Exponential Clustering

This module parses Bruno Nachtergaele and Robert Sims' paper
*Lieb-Robinson Bounds and the Exponential Clustering Theorem*.

The metric-space commutator iteration, spectral theorem, contour estimates,
Gaussian integral lemma, and parameter optimization remain explicit
proposition-valued inputs. Lean checks how those inputs establish a
state-independent finite-velocity commutator cone and how that cone combines
with a nonzero spectral gap and ground-sector conditions to yield exponential
clustering. Thermodynamic-limit routes, quasi-degenerate ground states,
fermionic parity, and unresolved complex-time bounds remain separate.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.NachtergaeleSims2006

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ThermodynamicLimit

structure QuantumDescription where
  label : Nat
deriving DecidableEq, Repr

structure QuantumSystem where
  label : Nat
deriving DecidableEq, Repr

structure VertexSet where
  label : Nat
deriving DecidableEq, Repr

structure Interaction where
  label : Nat
deriving DecidableEq, Repr

structure Observable where
  label : Nat
deriving DecidableEq, Repr

structure SpatialRegion where
  label : Nat
deriving DecidableEq, Repr

structure DynamicalRegime where
  label : Nat
deriving DecidableEq, Repr

structure Representation where
  label : Nat
deriving DecidableEq, Repr

structure GroundState where
  label : Nat
deriving DecidableEq, Repr

structure GroundProjection where
  label : Nat
deriving DecidableEq, Repr

structure SpectralGap where
  value : Real

structure CommutatorBound where
  decayParameter : Real
  velocityScale : Real

structure CorrelationBound where
  decayRate : Real

/-- Typed token for the corrected metric-system commutator derivation. -/
inductive NachtergaeleSimsFiniteVelocityDerivation where
  | commutatorIdentityMatrixUnitsAndPositiveIteration
deriving DecidableEq, Repr

/-- Typed token for the analytic corrected-clustering derivation. -/
inductive NachtergaeleSimsCorrectedClusteringDerivation where
  | analyticContourSpectralGaussianCommutatorOptimization
deriving DecidableEq, Repr

/-- The weighted metric commutator to projected imaginary-time decay join. -/
inductive NachtergaeleSimsConeClusteringHandoffDerivation where
  | weightedMetricConeAnalyticContourProjectionAndRestrictedImaginaryTime
deriving DecidableEq, Repr

section MetricInteractionSemantics

set_option backward.isDefEq.respectTransparency false

/-!
Corrected author v3, pp. 2-4: the metric, full one-site matrix algebras,
uniform dimension bound, and extended weighted interaction norm determine the
quantities in the source's commutator estimate. The extended norm retains
possible divergence instead of silently assigning a finite real value.
-/

structure MetricInteractionGeometry {Interaction Observable Region : Type}
    (model : QuantumSpinOperatorModel Interaction Observable Region) where
  metric : MetricSpace model.Site
  siteDimension : model.Site → Nat
  uniformDimensionBound : Nat

namespace MetricInteractionGeometry

variable {Interaction Observable Region : Type}
variable {model : QuantumSpinOperatorModel Interaction Observable Region}
variable (geometry : MetricInteractionGeometry model)

def OnsiteDimensionBound : Prop :=
  ∀ site, 0 < geometry.siteDimension site ∧
    geometry.siteDimension site ≤ geometry.uniformDimensionBound

def OnsiteMatrixAlgebras : Prop :=
  letI := model.operatorAlgebra
  ∀ site, Nonempty ((model.localAlgebra {site}) ≃⋆ₐ[Complex]
    Matrix (Fin (geometry.siteDimension site)) (Fin (geometry.siteDimension site)) Complex)

def distance (first second : model.Site) : Real :=
  letI := geometry.metric
  dist first second

def supportDiameter (support : Finset model.Site) : Real :=
  letI := geometry.metric
  Metric.diam (support : Set model.Site)

def supportDistance (first second : Finset model.Site) : Real := by
  classical
  exact if inhabited : (first ×ˢ second).Nonempty then
    (first ×ˢ second).inf' inhabited (fun pair => geometry.distance pair.1 pair.2)
  else 0

theorem support_distance_nonnegative (first second : Finset model.Site) :
    0 ≤ geometry.supportDistance first second := by
  classical
  letI := geometry.metric
  unfold supportDistance
  split_ifs with inhabited
  · exact Finset.le_inf' inhabited _ (fun _ _ => dist_nonneg)
  · rfl

theorem singleton_support_distance (first second : model.Site) :
    geometry.supportDistance {first} {second} = geometry.distance first second := by
  classical
  simp [supportDistance]

theorem positive_support_distance_implies_disjoint (first second : Finset model.Site)
    (positive : 0 < geometry.supportDistance first second) : Disjoint first second := by
  classical
  letI := geometry.metric
  apply Finset.disjoint_left.mpr
  intro site firstMem secondMem
  have member : (site, site) ∈ first ×ˢ second := Finset.mem_product.mpr ⟨firstMem, secondMem⟩
  have inhabited : (first ×ˢ second).Nonempty := ⟨(site, site), member⟩
  have bound := Finset.inf'_le (fun pair : model.Site × model.Site =>
    geometry.distance pair.1 pair.2) member
  have selfDistance : geometry.distance site site = 0 := by simp [distance]
  rw [selfDistance] at bound
  rw [supportDistance, dif_pos inhabited] at positive
  exact (not_lt_of_ge bound) positive

def interactionWeight (interaction : Interaction) (lambda : Real)
    (support : Finset model.Site) : ENNReal :=
  letI := model.operatorAlgebra
  ENNReal.ofReal ((support.card : Real) * ‖model.interactionTerm interaction support‖ *
    (geometry.uniformDimensionBound : Real) ^ (2 * support.card) *
    Real.exp (lambda * geometry.supportDiameter support))

def weightedInteractionNorm (interaction : Interaction) (lambda : Real) : ENNReal := by
  classical
  exact ⨆ site : model.Site, ∑' support : Finset model.Site,
    if site ∈ support then geometry.interactionWeight interaction lambda support
    else 0

def weightedInteractionNormValue (interaction : Interaction) (lambda : Real) : Real :=
  (geometry.weightedInteractionNorm interaction lambda).toReal

def FiniteWeightedInteractionNorm (interaction : Interaction) (lambda : Real) : Prop :=
  0 < lambda ∧ geometry.weightedInteractionNorm interaction lambda ≠ ⊤

theorem finite_norm_value_represents_actual_weighted_sum
    (interaction : Interaction) (lambda : Real)
    (finite : geometry.FiniteWeightedInteractionNorm interaction lambda) :
    ENNReal.ofReal (geometry.weightedInteractionNormValue interaction lambda) =
      geometry.weightedInteractionNorm interaction lambda :=
  ENNReal.ofReal_toReal finite.2

theorem actual_weighted_norm_value_nonnegative (interaction : Interaction) (lambda : Real) :
    0 ≤ geometry.weightedInteractionNormValue interaction lambda :=
  ENNReal.toReal_nonneg

theorem finite_sites_have_finite_weighted_norm [Finite model.Site]
    (interaction : Interaction) (lambda : Real) :
    geometry.weightedInteractionNorm interaction lambda ≠ ⊤ := by
  classical
  letI := Fintype.ofFinite model.Site
  let siteSum (site : model.Site) : ENNReal := ∑' support : Finset model.Site,
    if site ∈ support then geometry.interactionWeight interaction lambda support else 0
  have eachFinite : ∀ site, siteSum site ≠ ⊤ := by
    intro site
    simp only [siteSum, tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro support _
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have totalFinite : ∑ site, siteSum site ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun site _ => eachFinite site)
  apply ne_top_of_le_ne_top totalFinite
  apply iSup_le
  intro site
  change siteSum site ≤ ∑ index, siteSum index
  exact Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ site)

end MetricInteractionGeometry

namespace TwoSpinMetricControl

open QuantumCommutator.TwoSpin
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

abbrev geometry : MetricInteractionGeometry spinModel where
  metric := MetricSpace.induced (fun site : Qubit => (site.val : Real))
    (fun _ _ equal => Fin.ext (Nat.cast_injective equal)) inferInstance
  siteDimension _ := 2
  uniformDimensionBound := 2

theorem onsite_dimension_bound : geometry.OnsiteDimensionBound := by
  intro site
  norm_num [geometry]

theorem onsite_matrix_algebras : geometry.OnsiteMatrixAlgebras := by
  intro site
  change Nonempty ((localAlgebra {site}) ≃⋆ₐ[Complex] Matrix Qubit Qubit Complex)
  fin_cases site
  · change Nonempty ((localAlgebra ({0} : Finset Qubit)) ≃⋆ₐ[Complex] Matrix Qubit Qubit Complex)
    rw [local_algebra_first]
    exact ⟨(StarAlgEquiv.ofInjective firstEmbedding first_embedding_is_injective).symm⟩
  · change Nonempty ((localAlgebra ({1} : Finset Qubit)) ≃⋆ₐ[Complex] Matrix Qubit Qubit Complex)
    rw [local_algebra_second]
    exact ⟨(StarAlgEquiv.ofInjective secondEmbedding second_embedding_is_injective).symm⟩

theorem actual_site_distance : geometry.distance 0 1 = 1 := by
  letI := geometry.metric
  have isometry : Isometry (fun site : Qubit => (site.val : Real)) :=
    MetricSpace.isometry_induced _ (fun _ _ equal => Fin.ext (Nat.cast_injective equal))
  calc
    geometry.distance 0 1 = dist ((0 : Qubit).val : Real) ((1 : Qubit).val : Real) :=
      (isometry.dist_eq (0 : Qubit) 1).symm
    _ = 1 := by norm_num [Real.dist_eq]

theorem actual_support_separation : geometry.supportDistance {0} {1} = 1 := by
  rw [MetricInteractionGeometry.singleton_support_distance, actual_site_distance]

theorem actual_interaction_diameter :
    geometry.supportDiameter (Finset.univ : Finset Qubit) = 1 := by
  letI := geometry.metric
  have allSites : ((Finset.univ : Finset Qubit) : Set Qubit) = {0, 1} := by
    ext site
    fin_cases site <;> simp
  change Metric.diam ((Finset.univ : Finset Qubit) : Set Qubit) = 1
  rw [allSites, Metric.diam_pair]
  exact actual_site_distance

theorem actual_interaction_weight (lambda : Real) (support : Finset Qubit) :
    geometry.interactionWeight () lambda support =
      if support = Finset.univ then ENNReal.ofReal (32 * Real.exp lambda) else 0 := by
  classical
  by_cases full : support = Finset.univ
  · subst support
    unfold MetricInteractionGeometry.interactionWeight
    change ENNReal.ofReal
      (((Finset.univ : Finset Qubit).card : Real) * ‖hamiltonian‖ *
        (2 : Real) ^ (2 * (Finset.univ : Finset Qubit).card) *
        Real.exp (lambda * geometry.supportDiameter Finset.univ)) = _
    rw [hamiltonian_norm, actual_interaction_diameter]
    norm_num
  · unfold MetricInteractionGeometry.interactionWeight
    change ENNReal.ofReal ((support.card : Real) * ‖interactionTerm support‖ *
      (2 : Real) ^ (2 * support.card) * Real.exp (lambda * geometry.supportDiameter support)) = _
    simp only [interactionTerm, if_neg full, norm_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]

theorem actual_weighted_interaction_norm (lambda : Real) :
    geometry.weightedInteractionNorm () lambda = ENNReal.ofReal (32 * Real.exp lambda) := by
  classical
  unfold MetricInteractionGeometry.weightedInteractionNorm
  simp_rw [actual_interaction_weight]
  have siteSum (site : Qubit) :
      (∑' support : Finset Qubit, if site ∈ support then
        (if support = Finset.univ then ENNReal.ofReal (32 * Real.exp lambda) else 0) else 0) =
          ENNReal.ofReal (32 * Real.exp lambda) := by
    have summands : (fun support : Finset Qubit => if site ∈ support then
        (if support = Finset.univ then ENNReal.ofReal (32 * Real.exp lambda) else 0) else 0) =
        (fun support : Finset Qubit =>
          if support = Finset.univ then ENNReal.ofReal (32 * Real.exp lambda) else 0) := by
      funext support
      by_cases full : support = Finset.univ <;> simp [full]
    rw [summands]
    simp
  simp_rw [siteSum]
  simp

theorem actual_weighted_interaction_norm_value (lambda : Real) :
    geometry.weightedInteractionNormValue () lambda = 32 * Real.exp lambda := by
  rw [MetricInteractionGeometry.weightedInteractionNormValue, actual_weighted_interaction_norm]
  exact ENNReal.toReal_ofReal (by positivity)

theorem actual_interaction_has_finite_weighted_norm (lambda : Real) (positive : 0 < lambda) :
    geometry.FiniteWeightedInteractionNorm () lambda :=
  ⟨positive, geometry.finite_sites_have_finite_weighted_norm () lambda⟩

theorem actual_commutator_satisfies_source_separated_support_bound (lambda time : Real) :
    QuantumCommutator.commutatorNorm dynamics firstObservable secondObservable time ≤
      2 * (Real.exp (2 * |time| * geometry.weightedInteractionNormValue () lambda) - 1) *
        Real.exp (-lambda * geometry.supportDistance {0} {1}) := by
  rw [actual_weighted_interaction_norm_value, actual_support_separation, mul_one]
  have exponential : 2 * |time| * (32 * Real.exp lambda) ≤
      Real.exp (2 * |time| * (32 * Real.exp lambda)) - 1 := by
    linarith [Real.add_one_le_exp (2 * |time| * (32 * Real.exp lambda))]
  have cancellation : Real.exp lambda * Real.exp (-lambda) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ ≤ 4 * |time| := actual_commutator_has_linear_small_time_bound time
    _ ≤ 128 * |time| := by nlinarith [abs_nonneg time]
    _ = 2 * (2 * |time| * (32 * Real.exp lambda)) * Real.exp (-lambda) := by
      calc
        _ = 128 * |time| * (Real.exp lambda * Real.exp (-lambda)) := by rw [cancellation, mul_one]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left exponential (by norm_num)) (Real.exp_pos _).le

def SourceSeparatedSupportBoundAt (lambda : Real) : Prop :=
  ∀ time : Real, spinModel.commutatorNorm () firstObservable secondObservable time ≤
    2 * (({1} : Finset Qubit).card : Real) * spinModel.observableNorm firstObservable *
      spinModel.observableNorm secondObservable *
      (Real.exp (2 * |time| * geometry.weightedInteractionNormValue () lambda) - 1) *
        Real.exp (-lambda * geometry.supportDistance {0} {1})

theorem actual_source_separated_support_bound (lambda : Real) :
    SourceSeparatedSupportBoundAt lambda := by
  intro time
  change QuantumCommutator.commutatorNorm dynamics firstObservable secondObservable time ≤
    2 * (({1} : Finset Qubit).card : Real) * ‖firstObservable‖ * ‖secondObservable‖ * _ * _
  simpa only [Finset.card_singleton, Nat.cast_one, first_observable_norm,
    second_observable_norm, mul_one] using
      actual_commutator_satisfies_source_separated_support_bound lambda time

def ActualFiniteMetricSpinSystemAt (lambda : Real) : Prop :=
  ActualSeparatedLocalHamiltonian ∧ geometry.OnsiteMatrixAlgebras ∧
    geometry.OnsiteDimensionBound ∧ geometry.FiniteWeightedInteractionNorm () lambda ∧
    geometry.supportDistance {0} {1} = 1 ∧ SourceSeparatedSupportBoundAt lambda

def ExactSourceConeAt (lambda : Real) : Prop :=
  ExactSeparatedCone (geometry.supportDistance {0} {1})
    (2 * geometry.weightedInteractionNormValue () lambda / lambda)

theorem actual_source_bound_does_not_imply_exact_cone (lambda : Real) (positive : 0 < lambda) :
    ActualFiniteMetricSpinSystemAt lambda ∧ ¬ ExactSourceConeAt lambda := by
  refine ⟨⟨actual_separated_local_hamiltonian_is_realized, onsite_matrix_algebras,
    onsite_dimension_bound, actual_interaction_has_finite_weighted_norm lambda positive,
    actual_support_separation, actual_source_separated_support_bound lambda⟩, ?_⟩
  unfold ExactSourceConeAt
  rw [actual_support_separation]
  exact no_exact_positive_separation_cone 1 _ (by norm_num)

def AssignedWeightedNormAt (lambda candidate : Real) : Prop :=
  candidate = geometry.weightedInteractionNormValue () lambda

theorem actual_local_interaction_rejects_zero_weighted_norm :
    ActualFiniteMetricSpinSystemAt 1 ∧ ¬ AssignedWeightedNormAt 1 0 := by
  refine ⟨(actual_source_bound_does_not_imply_exact_cone 1 (by norm_num)).1, ?_⟩
  intro assigned
  have positive : 0 < (32 : Real) * Real.exp 1 := by positivity
  rw [AssignedWeightedNormAt, actual_weighted_interaction_norm_value] at assigned
  linarith

end TwoSpinMetricControl

end MetricInteractionSemantics

section GroundRepresentationSemantics

set_option backward.isDefEq.respectTransparency false

/-! Corrected author v3 pp. 4-5: the represented Hamiltonian may be unbounded. -/

local instance (model : QuantumSpinOperatorModel Interaction Observable SpatialRegion) :
    CStarAlgebra model.Operator := model.operatorAlgebra

structure GroundRepresentationData
    (model : QuantumSpinOperatorModel Interaction Observable SpatialRegion) where
  hilbert : QuantumGroundSector.HilbertRepresentation model.Operator
  dynamics : QuantumGroundSector.HamiltonianDynamics hilbert.Hilbert
  vector : GroundState → hilbert.Hilbert
  projection : GroundProjection → QuantumGroundSector.Operator hilbert.Hilbert

namespace GroundRepresentationData

variable {model : QuantumSpinOperatorModel Interaction Observable SpatialRegion}
variable (ground : GroundRepresentationData model)

def observable (selected : Observable) : QuantumGroundSector.Operator ground.hilbert.Hilbert :=
  ground.hilbert.represent (model.observable selected)

def ImplementsDynamicsAt (interaction : Interaction) : Prop :=
  letI := model.operatorAlgebra
  ground.hilbert.ImplementsDynamicsAt ground.dynamics (model.timeEvolution interaction)

def NonnegativeHamiltonianAt : Prop :=
  QuantumGroundSector.NonnegativeHamiltonianAt ground.dynamics.hamiltonian

def ZeroEnergyGroundVectorAt (state : GroundState) : Prop :=
  QuantumGroundSector.NormalizedZeroEnergyVectorAt ground.dynamics.hamiltonian (ground.vector state)

def KernelProjectionAt (projection : GroundProjection) : Prop :=
  QuantumGroundSector.KernelProjectionAt ground.dynamics.hamiltonian (ground.projection projection)

def SpectralGapAt (gap : SpectralGap) : Prop :=
  QuantumGroundSector.ExactSpectralGapAt ground.dynamics.hamiltonian gap.value

def TargetComponentsVanishAt (projection : GroundProjection) (target : Observable)
    (state : GroundState) : Prop :=
  QuantumGroundSector.TargetGroundComponentsVanish (ground.vector state)
    (ground.projection projection) (ground.observable target)

def NondegenerateAt (state : GroundState) (projection : GroundProjection) : Prop :=
  ‖ground.vector state‖ = 1 ∧
    ground.projection projection =
      InnerProductSpace.rankOne Complex (ground.vector state) (ground.vector state)

def onePointExpectation (state : GroundState) (selected : Observable) : Complex :=
  QuantumGroundSector.vectorState (ground.vector state) (ground.observable selected)

def imaginaryTimeCorrelation (state : GroundState) (first second : Observable) (time : Real) : Complex :=
  ground.dynamics.correlation (ground.vector state) (ground.observable first)
    (ground.observable second) time.toNNReal

def AdmissibleAt (interaction : Interaction) (state : GroundState)
    (projection : GroundProjection) (gap : SpectralGap) : Prop :=
  ground.ImplementsDynamicsAt interaction ∧ ground.NonnegativeHamiltonianAt ∧
    ground.ZeroEnergyGroundVectorAt state ∧ ground.KernelProjectionAt projection ∧
    ground.SpectralGapAt gap

theorem zero_time_correlation_is_operator_product (state : GroundState) (first second : Observable) :
    ground.imaginaryTimeCorrelation state first second 0 =
      QuantumGroundSector.vectorState (ground.vector state)
        (ground.observable first * ground.observable second) := by
  simpa only [imaginaryTimeCorrelation, Real.toNNReal_zero] using
    ground.dynamics.correlation_at_zero (ground.vector state)
      (ground.observable first) (ground.observable second)

theorem nondegenerate_target_condition_iff_zero_expectation
    (state : GroundState) (projection : GroundProjection) (target : Observable)
    (nondegenerate : ground.NondegenerateAt state projection) :
    ground.TargetComponentsVanishAt projection target state ↔ ground.onePointExpectation state target = 0 := by
  rw [TargetComponentsVanishAt, nondegenerate.2]
  exact QuantumGroundSector.rank_one_target_condition_iff_zero_expectation
    (ground.vector state) nondegenerate.1 (ground.observable target)

theorem projected_target_identifies_connected_equal_time_correlation
    (state : GroundState) (projection : GroundProjection) (first target : Observable)
    (nondegenerate : ground.NondegenerateAt state projection)
    (vanishes : ground.TargetComponentsVanishAt projection target state) :
    ground.imaginaryTimeCorrelation state first target 0 -
        ground.onePointExpectation state first * ground.onePointExpectation state target =
      ground.imaginaryTimeCorrelation state first target 0 := by
  have zero := (ground.nondegenerate_target_condition_iff_zero_expectation
    state projection target nondegenerate).mp vanishes
  rw [zero, mul_zero, sub_zero]

theorem spectral_damping_bounds_actual_imaginary_time_correlation
    (state : GroundState) (projection : GroundProjection) (first target : Observable)
    (gap : SpectralGap) (normalized : ‖ground.vector state‖ = 1)
    (vanishes : ground.TargetComponentsVanishAt projection target state)
    (damping : ground.dynamics.SpectralDampingAt (ground.projection projection) gap.value)
    (time : Real) (nonnegative : 0 ≤ time) :
    ‖ground.imaginaryTimeCorrelation state first target time‖ ≤
      ‖ground.observable first‖ * ‖ground.observable target‖ * Real.exp (-gap.value * time) := by
  simpa only [imaginaryTimeCorrelation, Real.coe_toNNReal time nonnegative] using
    ground.dynamics.spectral_damping_bounds_ground_correlation
      (ground.vector state) (ground.projection projection)
      (ground.observable first) (ground.observable target) gap.value normalized vanishes.1 damping time.toNNReal

end GroundRepresentationData

/-! A finite one-site realization tests the complete ground-representation interface.
It does not assert a spatial clustering estimate for disjoint supports. -/

namespace OneSiteGroundControl

open PhysicsLogic.Framework
open QuantumGroundSector
open QuantumGroundSector.TwoLevelGroundSectorControls
open Filter Topology

def localAlgebra (support : Finset Unit) : StarSubalgebra Complex (Operator StateSpace) :=
  if () ∈ support then ⊤ else ⊥

def interactionTerm (support : Finset Unit) : Operator StateSpace :=
  if support = Finset.univ then hamiltonian else 0

abbrev operatorModel : QuantumSpinOperatorModel Interaction Observable SpatialRegion where
  Site := Unit
  Operator := Operator StateSpace
  operatorAlgebra := inferInstance
  sites _ := Finset.univ
  observable selected := if selected.label = 0 then matrixUnit 0 1 else matrixUnit 1 0
  localAlgebra := localAlgebra
  interactionTerm _ := interactionTerm
  timeEvolution _ := evolution

theorem local_algebra_isotony : operatorModel.LocalAlgebraIsotony := by
  intro first second subset
  change localAlgebra first ≤ localAlgebra second
  by_cases member : () ∈ first
  · simp [localAlgebra, member, subset member]
  · simp [localAlgebra, member]

theorem disjoint_local_algebras_commute : operatorModel.DisjointLocality := by
  intro first second disjoint a firstMem b secondMem
  change a ∈ localAlgebra first at firstMem
  change b ∈ localAlgebra second at secondMem
  by_cases member : () ∈ first
  · have absent : () ∉ second := fun also => Finset.disjoint_left.mp disjoint member also
    rw [localAlgebra, if_neg absent, StarSubalgebra.mem_bot] at secondMem
    obtain ⟨scalar, rfl⟩ := secondMem
    exact (Algebra.commutes scalar a).symm
  · rw [localAlgebra, if_neg member, StarSubalgebra.mem_bot] at firstMem
    obtain ⟨scalar, rfl⟩ := firstMem
    exact Algebra.commutes scalar b

theorem interaction_is_local_selfadjoint (interaction : Interaction) :
    operatorModel.LocalSelfAdjointInteractionAt interaction := by
  intro support
  change interactionTerm support ∈ localAlgebra support ∧ IsSelfAdjoint (interactionTerm support)
  by_cases full : support = Finset.univ
  · subst support
    simp [interactionTerm, localAlgebra]
  · rw [interactionTerm, if_neg full]
    simp

theorem full_hamiltonian (interaction : Interaction) :
    operatorModel.finiteVolumeHamiltonian interaction Finset.univ =
      (hamiltonian : Operator StateSpace) := by
  simp [QuantumSpinOperatorModel.finiteVolumeHamiltonian, operatorModel, interactionTerm]

theorem actual_strong_continuity (interaction : Interaction) :
    operatorModel.StronglyContinuousAt interaction := by
  intro observable
  change Continuous (fun time => QuantumCommutator.evolve evolution time observable)
  simp_rw [evolution, QuantumCommutator.selfadjoint_hamiltonian_gives_actual_heisenberg_evolution]
  unfold QuantumCommutator.finiteVolumeHeisenberg
  letI : NormedAlgebra Rat (Operator StateSpace) := .restrictScalars Rat Complex _
  fun_prop

theorem actual_finite_volume_convergence (interaction : Interaction) :
    operatorModel.FiniteVolumeConvergenceAt interaction := by
  intro time observable
  apply Filter.Tendsto.congr'
    (f₁ := fun _ : Finset Unit => QuantumCommutator.evolve evolution time observable)
  · filter_upwards [Filter.eventually_ge_atTop (Finset.univ : Finset Unit)] with volume full
    have equal : volume = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) full
    subst volume
    rw [full_hamiltonian]
    exact QuantumCommutator.selfadjoint_hamiltonian_gives_actual_heisenberg_evolution
      hamiltonian time observable
  · exact tendsto_const_nhds

theorem actual_local_spin_dynamics (interaction : Interaction) :
    operatorModel.AdmissibleDynamicsAt interaction :=
  ⟨local_algebra_isotony, disjoint_local_algebras_commute,
    interaction_is_local_selfadjoint interaction, actual_strong_continuity interaction,
    actual_finite_volume_convergence interaction⟩

def groundData : GroundRepresentationData operatorModel where
  hilbert := representation
  dynamics := dynamics
  vector _ := basisVector 0
  projection _ := sector.projectionOperator

def selectedInteraction : Interaction := ⟨0⟩
def selectedState : GroundState := ⟨0⟩
def selectedProjection : GroundProjection := ⟨0⟩
def exactGap : SpectralGap := ⟨1⟩
def loweringObservable : Observable := ⟨0⟩
def raisingObservable : Observable := ⟨1⟩

theorem actual_ground_representation_is_admissible :
    operatorModel.AdmissibleDynamicsAt selectedInteraction ∧
      groundData.AdmissibleAt selectedInteraction selectedState selectedProjection exactGap := by
  refine ⟨actual_local_spin_dynamics selectedInteraction, ?_⟩
  exact ⟨actual_gapped_two_level_system.1, actual_nonnegative_hamiltonian,
    actual_zero_energy_vector, actual_kernel_projection, actual_exact_gap⟩

theorem actual_source_target_condition :
    groundData.TargetComponentsVanishAt selectedProjection raisingObservable selectedState :=
  raising_operator_has_no_ground_components

theorem actual_source_nondegenerate_ground_state :
    groundData.NondegenerateAt selectedState selectedProjection :=
  ⟨actual_zero_energy_vector.1, ground_projection_is_rank_one⟩

theorem actual_source_imaginary_time_correlation (time : Real) (nonnegative : 0 ≤ time) :
    groundData.imaginaryTimeCorrelation selectedState loweringObservable raisingObservable time =
      (Real.exp (-time) : Complex) := by
  change dynamics.correlation (basisVector 0) (matrixUnit 0 1) (matrixUnit 1 0) time.toNNReal = _
  rw [actual_nonzero_imaginary_time_correlation, Real.coe_toNNReal time nonnegative]

theorem source_gap_lower_bound_does_not_determine_exact_gap :
    groundData.AdmissibleAt selectedInteraction selectedState selectedProjection exactGap ∧
      GapLowerBoundAt groundData.dynamics.hamiltonian (1 / 2) ∧
      ¬ groundData.SpectralGapAt ⟨1 / 2⟩ :=
  ⟨actual_ground_representation_is_admissible.2,
    exact_gap_is_not_an_arbitrary_lower_bound.2.1,
    exact_gap_is_not_an_arbitrary_lower_bound.2.2⟩

end OneSiteGroundControl

end GroundRepresentationSemantics

/--
Paper-local physical vocabulary. Value readouts retain the printed
commutator and clustering formulas, while analytical estimates remain
predicates and explicit theorem hypotheses rather than proof fields.
-/
structure PaperFramework where
  selectedDescription : QuantumDescription
  selectedSystem : QuantumSystem
  selectedVertices : VertexSet
  selectedInteraction : Interaction
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : SpatialRegion
  targetRegion : SpatialRegion
  selectedRegime : DynamicalRegime
  selectedRepresentation : Representation
  selectedGroundState : GroundState
  finiteVolumeGroundState : VertexSet → GroundState
  selectedGroundProjection : GroundProjection
  selectedGap : SpectralGap
  selectedCommutatorBound : CommutatorBound
  selectedCorrelationBound : CorrelationBound
  operatorModel : QuantumSpinOperatorModel Interaction Observable SpatialRegion
  metricGeometry : MetricInteractionGeometry operatorModel
  groundRepresentation : GroundRepresentationData operatorModel

  descriptionValidInRegime :
    QuantumDescription → DynamicalRegime → Prop
  descriptionModelsSystem :
    QuantumDescription → QuantumSystem → DynamicalRegime → Prop
  systemDefinedOnVertices :
    QuantumSystem → VertexSet → Prop
  verticesCarryMetric :
    VertexSet → Prop
  finiteDimensionalHilbertSpaceAtEachVertex :
    QuantumSystem → VertexSet → Prop
  localObservableAlgebrasDefined :
    QuantumSystem → VertexSet → Prop
  quasiLocalAlgebraIsNormCompletion :
    QuantumSystem → VertexSet → Prop

  interactionGovernsSystemAt :
    Interaction → QuantumSystem → DynamicalRegime → Prop
  fundamentalTheoremYieldsCommutatorIdentity :
    Interaction → Observable → Observable → Prop
  matrixUnitExpansionControlsLocalInteractionCommutator :
    Interaction → Observable → Observable → Prop
  commutatorIdentityYieldsIntegralInequality :
    Interaction → Observable → Observable → Prop
  nonnegativeIterationCanBeResummed :
    Interaction → Observable → Observable → Prop
  weightedInteractionNormControlsIterates :
    Interaction → CommutatorBound → Prop
  generalLiebRobinsonBoundCalculated :
    Interaction → Observable → Observable → CommutatorBound → Prop
  strictLocalSupportBoundCalculated :
    Interaction → Observable → Observable →
      SpatialRegion → SpatialRegion → CommutatorBound → Prop
  commutatorBoundIsStateIndependent :
    CommutatorBound → Prop
  commutatorExponentiallySuppressedOutsideCone :
    CommutatorBound → SpatialRegion → SpatialRegion → Prop
  informationPropagationHasFiniteVelocity :
    QuantumSystem → Interaction → CommutatorBound → Prop
  exactCommutatorVanishingOutsideConeEstablished :
    Interaction → CommutatorBound → Prop
  overlappingSupportEstimateImprovesTrivialBound :
    Observable → Observable → Prop
  longTimeCommutatorDecayAddressed :
    Interaction → Observable → Observable → Prop

  localObservableIsAnalyticForComplexTime :
    Observable → Interaction → Prop
  complexTimeSubstitutionBoundCalculated :
    Interaction → Observable → Observable → Prop
  goodInitialComplexTimeCommutatorBoundEstablished :
    Interaction → Observable → Observable → Prop

  entireAnalyticApproximantsConverge :
    Observable → Interaction → Prop
  cauchyContourReducesCorrelationToRealTimeIntegral :
    GroundState → Observable → Observable → Prop
  spectralTheoremAndGapBoundLowFrequencyTerms :
    SpectralGap → GroundState → Observable → Observable → Prop
  gaussianSplitExposesCommutatorTerm :
    GroundState → Observable → Observable → Prop
  liebRobinsonBoundControlsCommutatorIntegral :
    CommutatorBound → CorrelationBound → Prop
  gaussianIntegralLemmaAndDominatedConvergenceApply :
    CorrelationBound → Prop
  parameterOptimizationFixesCorrelationDecayRate :
    SpectralGap → CommutatorBound → CorrelationBound → Prop
  groundStateCorrelationsDecayExponentially :
    GroundState → Observable → Observable →
      SpatialRegion → SpatialRegion → CorrelationBound → Prop
  connectedEqualTimeCorrelationDecaysExponentially :
    GroundState → Observable → Observable →
      SpatialRegion → SpatialRegion → CorrelationBound → Prop
  exponentialClusteringImpliesSpectralGap :
    GroundState → SpectralGap → Prop

  finiteVolumeGroundStatesUnique :
    QuantumSystem → Prop
  finiteVolumeAdmissible : VertexSet → Prop
  finiteVolumeGroundStateClusteringAt :
    GroundState → CorrelationBound → Prop
  finiteVolumeGroundStatesWeakStarConverge :
    QuantumSystem → GroundState → Prop
  selectedGroundStateThermodynamicLimitOf :
    GroundState → (VertexSet → GroundState) → Prop
  finiteVolumeGapUniformlyPositive :
    QuantumSystem → SpectralGap → Prop
  finiteVolumeClusteringEstimateUniform :
    QuantumSystem → CorrelationBound → Prop
  clusteringTransfersToThermodynamicLimit :
    QuantumSystem → GroundState → CorrelationBound → Prop
  infiniteSystemSpectralGapEstablished :
    QuantumSystem → SpectralGap → Prop
  directInfiniteSystemClusteringEstablished :
    QuantumSystem → GroundState → CorrelationBound → Prop

  groundSectorIsQuasiDegenerate :
    GroundProjection → Prop
  quasiDegenerateSectorSeparatedByGap :
    GroundProjection → SpectralGap → Prop
  quasiDegenerateTargetProjectionConditionVerified :
    GroundProjection → Observable → GroundState → Prop
  quasiDegenerateClusteringExtensionEstablished :
    GroundProjection → SpectralGap → CorrelationBound → Prop
  projectionConditionGenerallyEasyToVerify :
    GroundProjection → Observable → Prop

  fermionicSystem :
    QuantumSystem → Prop
  interactionHasEvenFermionParity :
    Interaction → Prop
  observableHasEvenFermionParity :
    Observable → Prop
  observableHasOddFermionParity :
    Observable → Prop
  evenFermionicObservablesObeySameCommutatorBound :
    Interaction → Observable → Observable → CommutatorBound → Prop
  oddFermionicObservablesObeyAnticommutatorBound :
    Interaction → Observable → Observable → CommutatorBound → Prop

namespace PaperFramework

variable (framework : PaperFramework)

def representationImplementsDynamics (representation : Representation) (interaction : Interaction) : Prop :=
  representation = framework.selectedRepresentation ∧
    framework.groundRepresentation.ImplementsDynamicsAt interaction

def representationHamiltonianNonnegative (representation : Representation) : Prop :=
  representation = framework.selectedRepresentation ∧ framework.groundRepresentation.NonnegativeHamiltonianAt

def stateIsZeroEnergyGroundVector (state : GroundState) (representation : Representation) : Prop :=
  representation = framework.selectedRepresentation ∧ framework.groundRepresentation.ZeroEnergyGroundVectorAt state

def groundProjectionProjectsKernel (projection : GroundProjection) (representation : Representation) : Prop :=
  representation = framework.selectedRepresentation ∧ framework.groundRepresentation.KernelProjectionAt projection

def nonzeroSpectralGapAboveGroundSector (gap : SpectralGap) (representation : Representation) : Prop :=
  representation = framework.selectedRepresentation ∧ framework.groundRepresentation.SpectralGapAt gap

def targetGroundSectorComponentsVanish (projection : GroundProjection) (target : Observable)
    (state : GroundState) : Prop :=
  framework.groundRepresentation.TargetComponentsVanishAt projection target state

def groundStateIsNondegenerate (state : GroundState) (projection : GroundProjection) : Prop :=
  framework.groundRepresentation.NondegenerateAt state projection

def imaginaryTimeCorrelationValueAt (state : GroundState) (first second : Observable) (time : Real) : Complex :=
  framework.groundRepresentation.imaginaryTimeCorrelation state first second time

def onePointExpectationValueAt (state : GroundState) (observable : Observable) : Complex :=
  framework.groundRepresentation.onePointExpectation state observable

def weightedInteractionNormValueAt (interaction : Interaction) (lambda : Real) : Real :=
  framework.metricGeometry.weightedInteractionNormValue interaction lambda

def metricDistanceValue (source target : SpatialRegion) : Real :=
  framework.metricGeometry.supportDistance
    (framework.operatorModel.sites source) (framework.operatorModel.sites target)

def onsiteDimensionsUniformlyBounded (system : QuantumSystem) (vertices : VertexSet) : Prop :=
  system = framework.selectedSystem ∧ vertices = framework.selectedVertices ∧
    framework.metricGeometry.OnsiteDimensionBound

def finiteSubsystemHilbertSpaceIsTensorProduct (system : QuantumSystem) (vertices : VertexSet) : Prop :=
  system = framework.selectedSystem ∧ vertices = framework.selectedVertices ∧
    framework.operatorModel.DisjointTensorGeneration

def exponentiallyWeightedInteractionNormFinite (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧
    framework.metricGeometry.FiniteWeightedInteractionNorm interaction
      framework.selectedCommutatorBound.decayParameter

def regionsMetricSeparatedAt (source target : SpatialRegion) (regime : DynamicalRegime) : Prop :=
  regime = framework.selectedRegime ∧ 0 < framework.metricDistanceValue source target

def observableNormValue (observable : Observable) : Real :=
  framework.operatorModel.observableNorm observable

def commutatorNormValueAt (first second : Observable) (time : Real) : Real :=
  framework.operatorModel.commutatorNorm framework.selectedInteraction first second time

def regionCardinalityValue (region : SpatialRegion) : Nat :=
  (framework.operatorModel.sites region).card

def sourceRegionRepresentsOneSite (region : SpatialRegion) : Prop :=
  framework.regionCardinalityValue region = 1

def observableLocalizedIn (observable : Observable) (region : SpatialRegion) : Prop :=
  framework.operatorModel.LocalizedIn observable region

def interactionTermsAreLocalAndSelfAdjoint (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧
    framework.operatorModel.LocalSelfAdjointInteractionAt interaction

def finiteVolumeHamiltonianDefined (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧
    (letI := framework.operatorModel.operatorAlgebra
     ∀ volume, IsSelfAdjoint (framework.operatorModel.finiteVolumeHamiltonian interaction volume))

def finiteVolumeDynamicsAreAutomorphisms (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧
    framework.operatorModel.FiniteVolumeHamiltonianAutomorphismsAt interaction

def finiteVolumeDynamicsConverge (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧ framework.operatorModel.FiniteVolumeConvergenceAt interaction

def infiniteVolumeDynamicsStronglyContinuous (interaction : Interaction) (vertices : VertexSet) : Prop :=
  vertices = framework.selectedVertices ∧ framework.operatorModel.StronglyContinuousAt interaction

def equalTimeSeparatedObservablesCommute (first second : Observable)
    (source target : SpatialRegion) : Prop :=
  framework.observableLocalizedIn first source ∧ framework.observableLocalizedIn second target ∧
    Disjoint (framework.operatorModel.sites source) (framework.operatorModel.sites target) ∧
      (letI := framework.operatorModel.operatorAlgebra
       QuantumCommutator.commutator
         (framework.operatorModel.observable first) (framework.operatorModel.observable second) = 0)

def OperatorKinematicsAt : Prop :=
  framework.operatorModel.LocalAlgebraIsotony ∧ framework.operatorModel.DisjointLocality ∧
    framework.operatorModel.NormDenseLocalAlgebra ∧ framework.metricGeometry.OnsiteMatrixAlgebras

theorem actual_commutator_obeys_source_time_reversal_identity
    (first second : Observable) (time : Real) :
    framework.commutatorNormValueAt first second time =
      (letI := framework.operatorModel.operatorAlgebra
       ‖QuantumCommutator.commutator (framework.operatorModel.observable first)
          (QuantumCommutator.evolve
            (framework.operatorModel.timeEvolution framework.selectedInteraction) (-time)
            (framework.operatorModel.observable second))‖) := by
  letI := framework.operatorModel.operatorAlgebra
  exact QuantumCommutator.time_reversal_preserves_commutator_norm _ _ _ _

theorem actual_commutator_obeys_state_independent_trivial_bound
    (first second : Observable) (time : Real) :
    framework.commutatorNormValueAt first second time ≤
      2 * framework.observableNormValue first * framework.observableNormValue second := by
  letI := framework.operatorModel.operatorAlgebra
  exact QuantumCommutator.evolved_commutator_norm_le _ _ _ _

theorem actual_local_interaction_derives_finite_volume_automorphisms
    (interaction : Interaction) (vertices : VertexSet)
    (localInteraction : framework.interactionTermsAreLocalAndSelfAdjoint interaction vertices) :
    framework.finiteVolumeHamiltonianDefined interaction vertices ∧
      framework.finiteVolumeDynamicsAreAutomorphisms interaction vertices := by
  exact ⟨⟨localInteraction.1,
    framework.operatorModel.finite_volume_hamiltonian_is_selfadjoint interaction localInteraction.2⟩,
    ⟨localInteraction.1, framework.operatorModel
      |>.local_selfadjoint_interaction_derives_finite_volume_automorphisms interaction localInteraction.2⟩⟩

def DiscreteMetricSystemSetup : Prop :=
  framework.descriptionValidInRegime
      framework.selectedDescription framework.selectedRegime ∧
    framework.descriptionModelsSystem
        framework.selectedDescription framework.selectedSystem
          framework.selectedRegime ∧
      framework.systemDefinedOnVertices
          framework.selectedSystem framework.selectedVertices ∧
        framework.verticesCarryMetric framework.selectedVertices ∧
          framework.finiteDimensionalHilbertSpaceAtEachVertex
              framework.selectedSystem framework.selectedVertices ∧
            framework.finiteSubsystemHilbertSpaceIsTensorProduct
                framework.selectedSystem framework.selectedVertices ∧
              framework.localObservableAlgebrasDefined
                  framework.selectedSystem framework.selectedVertices ∧
                framework.quasiLocalAlgebraIsNormCompletion
                    framework.selectedSystem framework.selectedVertices ∧
                  framework.onsiteDimensionsUniformlyBounded
                    framework.selectedSystem framework.selectedVertices ∧
                    framework.OperatorKinematicsAt

def InteractionAndDynamicsSetup : Prop :=
  framework.DiscreteMetricSystemSetup ∧
    framework.interactionGovernsSystemAt
        framework.selectedInteraction framework.selectedSystem
          framework.selectedRegime ∧
      framework.interactionTermsAreLocalAndSelfAdjoint
          framework.selectedInteraction framework.selectedVertices ∧
        framework.exponentiallyWeightedInteractionNormFinite
            framework.selectedInteraction framework.selectedVertices ∧
          framework.finiteVolumeHamiltonianDefined
              framework.selectedInteraction framework.selectedVertices

theorem discrete_setup_retains_actual_operator_kinematics
    (setup : framework.DiscreteMetricSystemSetup) : framework.OperatorKinematicsAt := by
  rcases setup with ⟨_valid, _models, _vertices, _metric, _dimensions, _tensor,
    _algebras, _completion, _bounded, actual⟩
  exact actual

theorem discrete_setup_retains_actual_tensor_generation
    (setup : framework.DiscreteMetricSystemSetup) :
    framework.operatorModel.DisjointTensorGeneration := by
  rcases setup with ⟨_valid, _models, _vertices, _metric, _dimensions, tensor,
    _algebras, _completion, _bounded, _operators⟩
  exact tensor.2.2

/--
The paper invokes standard infinite-volume techniques for convergence of the
finite-volume dynamics. The exact imported output remains an explicit input.
-/
def DynamicsConstruction : Prop :=
  framework.InteractionAndDynamicsSetup →
    framework.finiteVolumeDynamicsAreAutomorphisms
        framework.selectedInteraction framework.selectedVertices ∧
      framework.finiteVolumeDynamicsConverge
          framework.selectedInteraction framework.selectedVertices ∧
        framework.infiniteVolumeDynamicsStronglyContinuous
          framework.selectedInteraction framework.selectedVertices

def EstablishedDynamics : Prop :=
  framework.InteractionAndDynamicsSetup ∧
    framework.finiteVolumeDynamicsAreAutomorphisms
        framework.selectedInteraction framework.selectedVertices ∧
      framework.finiteVolumeDynamicsConverge
          framework.selectedInteraction framework.selectedVertices ∧
        framework.infiniteVolumeDynamicsStronglyContinuous
          framework.selectedInteraction framework.selectedVertices

theorem actual_operator_limits_realize_dynamics_construction
    (convergence : framework.InteractionAndDynamicsSetup →
      framework.operatorModel.FiniteVolumeConvergenceAt framework.selectedInteraction)
    (continuity : framework.InteractionAndDynamicsSetup →
      framework.operatorModel.StronglyContinuousAt framework.selectedInteraction) :
    framework.DynamicsConstruction := by
  intro setup
  have finiteDynamics := framework.actual_local_interaction_derives_finite_volume_automorphisms
    framework.selectedInteraction framework.selectedVertices setup.2.2.1
  exact ⟨finiteDynamics.2, ⟨rfl, convergence setup⟩, ⟨rfl, continuity setup⟩⟩

theorem established_dynamics_retains_actual_operator_realization
    (dynamics : framework.EstablishedDynamics) :
    framework.operatorModel.AdmissibleDynamicsAt framework.selectedInteraction := by
  have kinematics := framework.discrete_setup_retains_actual_operator_kinematics dynamics.1.1
  exact ⟨kinematics.1, kinematics.2.1, dynamics.1.2.2.1.2,
    dynamics.2.2.2.2, dynamics.2.2.1.2⟩

theorem established_dynamics_retains_actual_metric_interaction_norm
    (dynamics : framework.EstablishedDynamics) :
    framework.metricGeometry.OnsiteMatrixAlgebras ∧
    framework.metricGeometry.OnsiteDimensionBound ∧
    framework.metricGeometry.FiniteWeightedInteractionNorm framework.selectedInteraction
      framework.selectedCommutatorBound.decayParameter ∧
    ENNReal.ofReal (framework.weightedInteractionNormValueAt framework.selectedInteraction
      framework.selectedCommutatorBound.decayParameter) =
      framework.metricGeometry.weightedInteractionNorm framework.selectedInteraction
        framework.selectedCommutatorBound.decayParameter := by
  have kinematics := framework.discrete_setup_retains_actual_operator_kinematics dynamics.1.1
  rcases dynamics.1.1 with ⟨_valid, _models, _vertices, _metric, _dimensions,
    _tensor, _algebras, _completion, dimensionBound, _actual⟩
  have finite := dynamics.1.2.2.2.1.2
  exact ⟨kinematics.2.2.2, dimensionBound.2.2, finite,
    framework.metricGeometry.finite_norm_value_represents_actual_weighted_sum _ _ finite⟩

theorem standard_infinite_volume_construction_establishes_dynamics
    (setup : framework.InteractionAndDynamicsSetup)
    (construction : framework.DynamicsConstruction) :
    framework.EstablishedDynamics :=
  ⟨setup, construction setup⟩

def LocalCommutatorSetup : Prop :=
  framework.EstablishedDynamics ∧
    framework.observableLocalizedIn
        framework.sourceObservable framework.sourceRegion ∧
      framework.observableLocalizedIn
          framework.targetObservable framework.targetRegion ∧
        framework.regionsMetricSeparatedAt
            framework.sourceRegion framework.targetRegion
              framework.selectedRegime ∧
          framework.equalTimeSeparatedObservablesCommute
            framework.sourceObservable framework.targetObservable
              framework.sourceRegion framework.targetRegion

theorem disjoint_local_algebras_realize_source_commutator_setup
    (dynamics : framework.EstablishedDynamics)
    (sourceLocal : framework.observableLocalizedIn framework.sourceObservable framework.sourceRegion)
    (targetLocal : framework.observableLocalizedIn framework.targetObservable framework.targetRegion)
    (metricSeparated : framework.regionsMetricSeparatedAt
      framework.sourceRegion framework.targetRegion framework.selectedRegime)
    (disjoint : Disjoint (framework.operatorModel.sites framework.sourceRegion)
      (framework.operatorModel.sites framework.targetRegion)) : framework.LocalCommutatorSetup := by
  letI := framework.operatorModel.operatorAlgebra
  have locality := (framework.established_dynamics_retains_actual_operator_realization dynamics).2.1
  have commutation := framework.operatorModel.disjoint_local_observables_commute
    framework.sourceObservable framework.targetObservable framework.sourceRegion framework.targetRegion
      locality sourceLocal targetLocal disjoint
  exact ⟨dynamics, sourceLocal, targetLocal, metricSeparated,
    sourceLocal, targetLocal, disjoint, (QuantumCommutator.commutator_eq_zero_iff _ _).mpr commutation⟩

theorem actual_metric_separation_realizes_source_commutator_setup
    (dynamics : framework.EstablishedDynamics)
    (sourceLocal : framework.observableLocalizedIn framework.sourceObservable framework.sourceRegion)
    (targetLocal : framework.observableLocalizedIn framework.targetObservable framework.targetRegion)
    (separated : 0 < framework.metricDistanceValue framework.sourceRegion framework.targetRegion) :
    framework.LocalCommutatorSetup :=
  framework.disjoint_local_algebras_realize_source_commutator_setup dynamics sourceLocal targetLocal
    ⟨rfl, separated⟩ (framework.metricGeometry.positive_support_distance_implies_disjoint _ _ separated)

theorem source_commutator_setup_has_actual_zero_initial_commutator
    (setup : framework.LocalCommutatorSetup) :
    framework.commutatorNormValueAt framework.sourceObservable framework.targetObservable 0 = 0 := by
  letI := framework.operatorModel.operatorAlgebra
  rcases setup with ⟨_dynamics, _sourceLocal, _targetLocal, _separated,
    _first, _second, _disjoint, zeroCommutator⟩
  exact QuantumCommutator.equal_time_locality _ _ _
    ((QuantumCommutator.commutator_eq_zero_iff _ _).mp zeroCommutator)

def CommutatorIdentityCalculation : Prop :=
  framework.LocalCommutatorSetup →
    framework.fundamentalTheoremYieldsCommutatorIdentity
      framework.selectedInteraction framework.sourceObservable
        framework.targetObservable

def MatrixUnitCalculation : Prop :=
  framework.LocalCommutatorSetup →
    framework.fundamentalTheoremYieldsCommutatorIdentity
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable →
      framework.matrixUnitExpansionControlsLocalInteractionCommutator
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable

def IntegralInequalityCalculation : Prop :=
  framework.LocalCommutatorSetup →
    framework.matrixUnitExpansionControlsLocalInteractionCommutator
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable →
      framework.commutatorIdentityYieldsIntegralInequality
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable

def PositiveIterationCalculation : Prop :=
  framework.commutatorIdentityYieldsIntegralInequality
      framework.selectedInteraction framework.sourceObservable
        framework.targetObservable →
    framework.nonnegativeIterationCanBeResummed
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable ∧
      framework.weightedInteractionNormControlsIterates
        framework.selectedInteraction framework.selectedCommutatorBound

/--
Corrected v3 p. 4, equation `explicit_lr`: the strictly local-support
commutator bound keeps the paper's coefficient and exponent at value level.
The selected decay parameter is the paper's `lambda`, and the selected
weighted interaction norm is `||Phi||_lambda`.
-/
def StrictLocalSupportLiebRobinsonFormulaAt : Prop :=
  let lambda := framework.selectedCommutatorBound.decayParameter
  let interactionNorm :=
    framework.weightedInteractionNormValueAt
      framework.selectedInteraction lambda
  let distance :=
    framework.metricDistanceValue framework.sourceRegion
      framework.targetRegion
  let sourceNorm := framework.observableNormValue framework.sourceObservable
  let targetNorm := framework.observableNormValue framework.targetObservable
  let targetSize : Real :=
    framework.regionCardinalityValue framework.targetRegion
  framework.sourceRegionRepresentsOneSite framework.sourceRegion ∧
    0 < lambda ∧
      0 ≤ interactionNorm ∧
        0 < distance ∧
          0 ≤ sourceNorm ∧
            0 ≤ targetNorm ∧
              ∀ time : Real,
                framework.commutatorNormValueAt
                    framework.sourceObservable framework.targetObservable time ≤
                  2 * targetSize * sourceNorm * targetNorm *
                    Real.exp
                      (2 * abs time * interactionNorm - lambda * distance)

/--
Corrected v3 p. 4, equation `beast`: for separated supports the initial
commutator vanishes, so the retained bound carries
`(exp (2 |t| ||Phi||_lambda) - 1) exp (-lambda d(x,Y))`.
-/
def SeparatedSupportLiebRobinsonFormulaAt : Prop :=
  let lambda := framework.selectedCommutatorBound.decayParameter
  let interactionNorm :=
    framework.weightedInteractionNormValueAt
      framework.selectedInteraction lambda
  let distance :=
    framework.metricDistanceValue framework.sourceRegion
      framework.targetRegion
  let sourceNorm := framework.observableNormValue framework.sourceObservable
  let targetNorm := framework.observableNormValue framework.targetObservable
  let targetSize : Real :=
    framework.regionCardinalityValue framework.targetRegion
  ∀ time : Real,
    framework.commutatorNormValueAt
        framework.sourceObservable framework.targetObservable time ≤
      2 * targetSize * sourceNorm * targetNorm *
        (Real.exp (2 * abs time * interactionNorm) - 1) *
          Real.exp (-lambda * distance)

/--
The printed p. 4 local-observable bounds together with the velocity readout
forced by their exponent. The generic cone adapter remains narrower and does
not inherit these paper-specific coefficients.
-/
def FiniteVelocityFormulaPackageAt : Prop :=
  let lambda := framework.selectedCommutatorBound.decayParameter
  let interactionNorm :=
    framework.weightedInteractionNormValueAt
      framework.selectedInteraction lambda
  framework.selectedCommutatorBound.velocityScale =
      2 * interactionNorm / lambda ∧
    framework.StrictLocalSupportLiebRobinsonFormulaAt ∧
      framework.SeparatedSupportLiebRobinsonFormulaAt

/--
Corrected v3 p. 5, equation `cAB`: the prefactor used in the clustering
estimate, with the target-support cardinality and distance dependence kept
explicit.
-/
def ClusteringPrefactorValueAt : Real :=
  let mu := framework.selectedCorrelationBound.decayRate
  let distance :=
    framework.metricDistanceValue framework.sourceRegion
      framework.targetRegion
  let sourceNorm := framework.observableNormValue framework.sourceObservable
  let targetNorm := framework.observableNormValue framework.targetObservable
  let targetSize : Real :=
    framework.regionCardinalityValue framework.targetRegion
  sourceNorm * targetNorm *
    (1 + 2 * targetSize / Real.pi +
      1 / Real.sqrt (Real.pi * mu * distance))

/--
Corrected v3 pp. 4-5, equations `decay` and `cAB`: the selected gap
`gamma`, interaction decay `lambda`, and weighted interaction norm determine
`mu`, and the imaginary-time estimate is retained on its printed validity
window `0 <= gamma b <= 2 mu d(x,Y)`.
-/
def ExponentialClusteringFormulaAt : Prop :=
  let gamma := framework.selectedGap.value
  let lambda := framework.selectedCommutatorBound.decayParameter
  let interactionNorm :=
    framework.weightedInteractionNormValueAt
      framework.selectedInteraction lambda
  let mu := framework.selectedCorrelationBound.decayRate
  let distance :=
    framework.metricDistanceValue framework.sourceRegion
      framework.targetRegion
  0 < gamma ∧
    0 < lambda ∧
      0 ≤ interactionNorm ∧
        0 < mu ∧
          0 < distance ∧
            mu = gamma * lambda / (4 * interactionNorm + gamma) ∧
              ∀ imaginaryTime : Real,
                0 ≤ gamma * imaginaryTime →
                  gamma * imaginaryTime ≤ 2 * mu * distance →
                    norm
                        (framework.imaginaryTimeCorrelationValueAt
                          framework.selectedGroundState
                            framework.sourceObservable
                              framework.targetObservable imaginaryTime) ≤
                      framework.ClusteringPrefactorValueAt *
                        Real.exp
                          (-mu * distance *
                            (1 +
                              gamma ^ 2 * imaginaryTime ^ 2 /
                                (4 * mu ^ 2 * distance ^ 2)))

/--
Corrected v3 p. 5, equation `zerob`: after nondegeneracy identifies the
ground-sector correction with subtraction of one-point functions, the
equal-time connected correlator has the same exponential decay rate.
-/
def ConnectedEqualTimeClusteringFormulaAt : Prop :=
  let mu := framework.selectedCorrelationBound.decayRate
  let distance :=
    framework.metricDistanceValue framework.sourceRegion
      framework.targetRegion
  norm
      (framework.imaginaryTimeCorrelationValueAt
          framework.selectedGroundState framework.sourceObservable
            framework.targetObservable 0 -
        framework.onePointExpectationValueAt
            framework.selectedGroundState framework.sourceObservable *
          framework.onePointExpectationValueAt
            framework.selectedGroundState framework.targetObservable) ≤
    framework.ClusteringPrefactorValueAt *
      Real.exp (-mu * distance)

def ExplicitConeResult : Prop :=
  framework.generalLiebRobinsonBoundCalculated
      framework.selectedInteraction framework.sourceObservable
        framework.targetObservable framework.selectedCommutatorBound ∧
    framework.strictLocalSupportBoundCalculated
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable framework.sourceRegion
            framework.targetRegion framework.selectedCommutatorBound ∧
      framework.commutatorBoundIsStateIndependent
          framework.selectedCommutatorBound ∧
        framework.commutatorExponentiallySuppressedOutsideCone
          framework.selectedCommutatorBound framework.sourceRegion
            framework.targetRegion ∧
          framework.FiniteVelocityFormulaPackageAt

def ExplicitConeCalculation : Prop :=
  framework.nonnegativeIterationCanBeResummed
      framework.selectedInteraction framework.sourceObservable
        framework.targetObservable →
    framework.weightedInteractionNormControlsIterates
        framework.selectedInteraction framework.selectedCommutatorBound →
      framework.ExplicitConeResult

def ConePhysicalInterpretation : Prop :=
  framework.commutatorExponentiallySuppressedOutsideCone
      framework.selectedCommutatorBound framework.sourceRegion
        framework.targetRegion →
    framework.informationPropagationHasFiniteVelocity
      framework.selectedSystem framework.selectedInteraction
        framework.selectedCommutatorBound

def ConeScopeAssessment : Prop :=
  ¬framework.exactCommutatorVanishingOutsideConeEstablished
      framework.selectedInteraction framework.selectedCommutatorBound ∧
    ¬framework.overlappingSupportEstimateImprovesTrivialBound
        framework.sourceObservable framework.targetObservable ∧
      ¬framework.longTimeCommutatorDecayAddressed
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable

def EstablishedFiniteVelocityCone : Prop :=
  framework.LocalCommutatorSetup ∧
    framework.fundamentalTheoremYieldsCommutatorIdentity
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable ∧
      framework.matrixUnitExpansionControlsLocalInteractionCommutator
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable ∧
        framework.commutatorIdentityYieldsIntegralInequality
            framework.selectedInteraction framework.sourceObservable
              framework.targetObservable ∧
          framework.nonnegativeIterationCanBeResummed
              framework.selectedInteraction framework.sourceObservable
                framework.targetObservable ∧
            framework.weightedInteractionNormControlsIterates
                framework.selectedInteraction
                  framework.selectedCommutatorBound ∧
              framework.generalLiebRobinsonBoundCalculated
                  framework.selectedInteraction framework.sourceObservable
                    framework.targetObservable
                      framework.selectedCommutatorBound ∧
                framework.strictLocalSupportBoundCalculated
                    framework.selectedInteraction framework.sourceObservable
                      framework.targetObservable framework.sourceRegion
                        framework.targetRegion
                          framework.selectedCommutatorBound ∧
                  framework.commutatorBoundIsStateIndependent
                      framework.selectedCommutatorBound ∧
                    framework.commutatorExponentiallySuppressedOutsideCone
                        framework.selectedCommutatorBound
                          framework.sourceRegion framework.targetRegion ∧
                      framework.informationPropagationHasFiniteVelocity
                          framework.selectedSystem
                            framework.selectedInteraction
                              framework.selectedCommutatorBound ∧
                        framework.ConeScopeAssessment ∧
                          framework.FiniteVelocityFormulaPackageAt

theorem iterated_commutator_estimate_establishes_finite_velocity_cone
    (setup : framework.LocalCommutatorSetup)
    (identity : framework.CommutatorIdentityCalculation)
    (matrixUnits : framework.MatrixUnitCalculation)
    (integral : framework.IntegralInequalityCalculation)
    (iteration : framework.PositiveIterationCalculation)
    (explicitBound : framework.ExplicitConeCalculation)
    (interpretation : framework.ConePhysicalInterpretation)
    (scope : framework.ConeScopeAssessment) :
    framework.EstablishedFiniteVelocityCone := by
  have identityResult := identity setup
  have matrixResult := matrixUnits setup identityResult
  have integralResult := integral setup matrixResult
  have iterationResult := iteration integralResult
  have boundResult := explicitBound iterationResult.1 iterationResult.2
  exact
    ⟨setup, identityResult, matrixResult, integralResult,
      iterationResult.1, iterationResult.2,
      boundResult.1, boundResult.2.1, boundResult.2.2.1,
      boundResult.2.2.2.1,
      interpretation boundResult.2.2.2.1, scope,
      boundResult.2.2.2.2⟩

/--
The established cone retains the corrected v3 p. 4 strict-support and
separated-support inequalities, rather than only a named finite-velocity
conclusion.
-/
theorem finite_velocity_cone_retains_printed_commutator_formulas
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.FiniteVelocityFormulaPackageAt := by
  rcases cone with
    ⟨_setup, _identity, _matrixUnits, _integral, _iteration, _weighted,
      _general, _strict, _stateIndependent, _suppressed, _velocity, _scope,
      formulas⟩
  exact formulas

theorem finite_velocity_cone_retains_actual_operator_and_metric_semantics
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.operatorModel.AdmissibleDynamicsAt framework.selectedInteraction ∧
    framework.metricGeometry.FiniteWeightedInteractionNorm framework.selectedInteraction
      framework.selectedCommutatorBound.decayParameter ∧
    framework.commutatorNormValueAt framework.sourceObservable framework.targetObservable 0 = 0 ∧
    framework.FiniteVelocityFormulaPackageAt :=
  ⟨framework.established_dynamics_retains_actual_operator_realization cone.1.1,
    (framework.established_dynamics_retains_actual_metric_interaction_norm cone.1.1).2.2.1,
    framework.source_commutator_setup_has_actual_zero_initial_commutator cone.1,
    framework.finite_velocity_cone_retains_printed_commutator_formulas cone⟩

/--
Raw source premises for corrected v3 pp. 2-7. The metric local-system setup,
commutator identity, matrix-unit reduction, integral inequality, positive
iteration, explicit bound, physical interpretation, and scope remain separate;
no established finite-velocity cone is stored.
-/
def NachtergaeleSimsFiniteVelocityDerivationObtains
    (framework : PaperFramework) :
    NachtergaeleSimsFiniteVelocityDerivation -> Prop
  | .commutatorIdentityMatrixUnitsAndPositiveIteration =>
      framework.LocalCommutatorSetup ∧
        framework.CommutatorIdentityCalculation ∧
          framework.MatrixUnitCalculation ∧
            framework.IntegralInequalityCalculation ∧
              framework.PositiveIterationCalculation ∧
                framework.ExplicitConeCalculation ∧
                  framework.ConePhysicalInterpretation ∧
                    framework.ConeScopeAssessment

def ComplexTimeSetup : Prop :=
  framework.EstablishedFiniteVelocityCone ∧
    framework.localObservableIsAnalyticForComplexTime
      framework.targetObservable framework.selectedInteraction

def ComplexTimeSubstitutionCalculation : Prop :=
  framework.ComplexTimeSetup →
    framework.complexTimeSubstitutionBoundCalculated
      framework.selectedInteraction framework.sourceObservable
        framework.targetObservable

def ComplexTimeScopeAssessment : Prop :=
  ¬framework.goodInitialComplexTimeCommutatorBoundEstablished
    framework.selectedInteraction framework.sourceObservable
      framework.targetObservable

def EstablishedComplexTimeAssessment : Prop :=
  framework.ComplexTimeSetup ∧
    framework.complexTimeSubstitutionBoundCalculated
        framework.selectedInteraction framework.sourceObservable
          framework.targetObservable ∧
      framework.ComplexTimeScopeAssessment

theorem complex_time_substitution_retains_open_initial_bound
    (setup : framework.ComplexTimeSetup)
    (calculation : framework.ComplexTimeSubstitutionCalculation)
    (scope : framework.ComplexTimeScopeAssessment) :
    framework.EstablishedComplexTimeAssessment :=
  ⟨setup, calculation setup, scope⟩

def GappedRepresentationSetup : Prop :=
  framework.EstablishedFiniteVelocityCone ∧
    framework.representationImplementsDynamics
        framework.selectedRepresentation framework.selectedInteraction ∧
      framework.representationHamiltonianNonnegative
          framework.selectedRepresentation ∧
        framework.stateIsZeroEnergyGroundVector
            framework.selectedGroundState
              framework.selectedRepresentation ∧
          framework.groundProjectionProjectsKernel
              framework.selectedGroundProjection
                framework.selectedRepresentation ∧
            framework.nonzeroSpectralGapAboveGroundSector
                framework.selectedGap framework.selectedRepresentation ∧
              framework.targetGroundSectorComponentsVanish
                framework.selectedGroundProjection
                  framework.targetObservable framework.selectedGroundState

theorem actual_ground_representation_realizes_source_gapped_setup
    (cone : framework.EstablishedFiniteVelocityCone)
    (ground : framework.groundRepresentation.AdmissibleAt framework.selectedInteraction
      framework.selectedGroundState framework.selectedGroundProjection framework.selectedGap)
    (target : framework.groundRepresentation.TargetComponentsVanishAt
      framework.selectedGroundProjection framework.targetObservable framework.selectedGroundState) :
    framework.GappedRepresentationSetup := by
  rcases ground with ⟨dynamics, nonnegative, vector, projection, gap⟩
  exact ⟨cone, ⟨rfl, dynamics⟩, ⟨rfl, nonnegative⟩, ⟨rfl, vector⟩,
    ⟨rfl, projection⟩, ⟨rfl, gap⟩, target⟩

theorem gapped_setup_retains_actual_ground_representation
    (setup : framework.GappedRepresentationSetup) :
    framework.groundRepresentation.AdmissibleAt framework.selectedInteraction
        framework.selectedGroundState framework.selectedGroundProjection framework.selectedGap ∧
      framework.groundRepresentation.TargetComponentsVanishAt
        framework.selectedGroundProjection framework.targetObservable framework.selectedGroundState := by
  rcases setup with ⟨_cone, dynamics, nonnegative, vector, projection, gap, target⟩
  exact ⟨⟨dynamics.2, nonnegative.2, vector.2, projection.2, gap.2⟩, target⟩

def AnalyticApproximationCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.entireAnalyticApproximantsConverge
      framework.targetObservable framework.selectedInteraction

def CauchyContourCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.entireAnalyticApproximantsConverge
        framework.targetObservable framework.selectedInteraction →
      framework.cauchyContourReducesCorrelationToRealTimeIntegral
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable

def SpectralGapEstimateCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.cauchyContourReducesCorrelationToRealTimeIntegral
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable →
      framework.spectralTheoremAndGapBoundLowFrequencyTerms
        framework.selectedGap framework.selectedGroundState
          framework.sourceObservable framework.targetObservable

def GaussianSplitCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.spectralTheoremAndGapBoundLowFrequencyTerms
        framework.selectedGap framework.selectedGroundState
          framework.sourceObservable framework.targetObservable →
      framework.gaussianSplitExposesCommutatorTerm
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable

def CommutatorIntegralCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.gaussianSplitExposesCommutatorTerm
        framework.selectedGroundState framework.sourceObservable
          framework.targetObservable →
      framework.liebRobinsonBoundControlsCommutatorIntegral
        framework.selectedCommutatorBound
          framework.selectedCorrelationBound

def CorrelationOptimizationCalculation : Prop :=
  framework.GappedRepresentationSetup →
    framework.liebRobinsonBoundControlsCommutatorIntegral
        framework.selectedCommutatorBound
          framework.selectedCorrelationBound →
      framework.gaussianIntegralLemmaAndDominatedConvergenceApply
          framework.selectedCorrelationBound ∧
        framework.parameterOptimizationFixesCorrelationDecayRate
            framework.selectedGap framework.selectedCommutatorBound
              framework.selectedCorrelationBound ∧
          framework.groundStateCorrelationsDecayExponentially
            framework.selectedGroundState framework.sourceObservable
              framework.targetObservable framework.sourceRegion
                framework.targetRegion framework.selectedCorrelationBound ∧
            framework.ExponentialClusteringFormulaAt

def EstablishedExponentialClustering : Prop :=
  framework.GappedRepresentationSetup ∧
    framework.entireAnalyticApproximantsConverge
        framework.targetObservable framework.selectedInteraction ∧
      framework.cauchyContourReducesCorrelationToRealTimeIntegral
          framework.selectedGroundState framework.sourceObservable
            framework.targetObservable ∧
        framework.spectralTheoremAndGapBoundLowFrequencyTerms
            framework.selectedGap framework.selectedGroundState
              framework.sourceObservable framework.targetObservable ∧
          framework.gaussianSplitExposesCommutatorTerm
              framework.selectedGroundState framework.sourceObservable
                framework.targetObservable ∧
            framework.liebRobinsonBoundControlsCommutatorIntegral
                framework.selectedCommutatorBound
                  framework.selectedCorrelationBound ∧
              framework.gaussianIntegralLemmaAndDominatedConvergenceApply
                  framework.selectedCorrelationBound ∧
                framework.parameterOptimizationFixesCorrelationDecayRate
                    framework.selectedGap
                      framework.selectedCommutatorBound
                        framework.selectedCorrelationBound ∧
                  framework.groundStateCorrelationsDecayExponentially
                    framework.selectedGroundState framework.sourceObservable
                      framework.targetObservable framework.sourceRegion
                        framework.targetRegion
                          framework.selectedCorrelationBound ∧
                    framework.ExponentialClusteringFormulaAt

theorem spectral_gap_and_commutator_cone_establish_exponential_clustering
    (setup : framework.GappedRepresentationSetup)
    (analytic : framework.AnalyticApproximationCalculation)
    (contour : framework.CauchyContourCalculation)
    (spectral : framework.SpectralGapEstimateCalculation)
    (gaussian : framework.GaussianSplitCalculation)
    (commutator : framework.CommutatorIntegralCalculation)
    (optimization : framework.CorrelationOptimizationCalculation) :
    framework.EstablishedExponentialClustering := by
  have analyticResult := analytic setup
  have contourResult := contour setup analyticResult
  have spectralResult := spectral setup contourResult
  have gaussianResult := gaussian setup spectralResult
  have commutatorResult := commutator setup gaussianResult
  have optimized := optimization setup commutatorResult
  exact
    ⟨setup, analyticResult, contourResult, spectralResult,
      gaussianResult, commutatorResult, optimized.1,
      optimized.2.1, optimized.2.2.1, optimized.2.2.2⟩

/--
The established clustering route retains the corrected v3 p. 5 coefficient,
decay-rate formula, imaginary-time validity window, and exponential
correlation inequality.
-/
theorem exponential_clustering_retains_printed_decay_formula
    (clustering : framework.EstablishedExponentialClustering) :
    framework.ExponentialClusteringFormulaAt := by
  rcases clustering with
    ⟨_gapped, _analytic, _contour, _spectral, _gaussian, _commutator,
      _integralLemma, _optimization, _decay, formula⟩
  exact formula

def NondegenerateGroundStateSetup : Prop :=
  framework.EstablishedExponentialClustering ∧
    framework.groundStateIsNondegenerate
      framework.selectedGroundState framework.selectedGroundProjection

/-- Corrected v3 p. 5: the zero-time estimate becomes the connected bound. -/
theorem nondegenerate_setup_derives_connected_equal_time_formula
    (setup : framework.NondegenerateGroundStateSetup) :
    framework.ConnectedEqualTimeClusteringFormulaAt := by
  obtain ⟨clustering, nondegenerate⟩ := setup
  have target := (framework.gapped_setup_retains_actual_ground_representation clustering.1).2
  obtain ⟨_gamma, _lambda, _interaction, mu, distance, _rate, estimate⟩ :=
    framework.exponential_clustering_retains_printed_decay_formula clustering
  have zeroEstimate := estimate 0 (by simp)
    (by simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : Real) ≤ 2)
      (le_of_lt mu)) (le_of_lt distance))
  change ‖framework.groundRepresentation.imaginaryTimeCorrelation
      framework.selectedGroundState framework.sourceObservable framework.targetObservable 0 -
    framework.groundRepresentation.onePointExpectation framework.selectedGroundState framework.sourceObservable *
      framework.groundRepresentation.onePointExpectation framework.selectedGroundState framework.targetObservable‖ ≤ _
  rw [framework.groundRepresentation.projected_target_identifies_connected_equal_time_correlation
    framework.selectedGroundState framework.selectedGroundProjection framework.sourceObservable
      framework.targetObservable nondegenerate target]
  simpa [imaginaryTimeCorrelationValueAt] using zeroEstimate

def ConnectedCorrelationInterpretation : Prop :=
  framework.NondegenerateGroundStateSetup →
    framework.connectedEqualTimeCorrelationDecaysExponentially
      framework.selectedGroundState framework.sourceObservable
        framework.targetObservable framework.sourceRegion
          framework.targetRegion framework.selectedCorrelationBound ∧
      framework.ConnectedEqualTimeClusteringFormulaAt

theorem actual_ground_semantics_supply_connected_interpretation
    (interpretation : framework.NondegenerateGroundStateSetup →
      framework.connectedEqualTimeCorrelationDecaysExponentially
        framework.selectedGroundState framework.sourceObservable framework.targetObservable
        framework.sourceRegion framework.targetRegion framework.selectedCorrelationBound) :
    framework.ConnectedCorrelationInterpretation := by
  intro setup
  exact ⟨interpretation setup,
    framework.nondegenerate_setup_derives_connected_equal_time_formula setup⟩

def EstablishedConnectedEqualTimeClustering : Prop :=
  framework.NondegenerateGroundStateSetup ∧
    framework.connectedEqualTimeCorrelationDecaysExponentially
      framework.selectedGroundState framework.sourceObservable
        framework.targetObservable framework.sourceRegion
          framework.targetRegion framework.selectedCorrelationBound ∧
      framework.ConnectedEqualTimeClusteringFormulaAt

theorem nondegenerate_ground_state_yields_connected_equal_time_clustering
    (setup : framework.NondegenerateGroundStateSetup)
    (interpretation : framework.ConnectedCorrelationInterpretation) :
    framework.EstablishedConnectedEqualTimeClustering :=
  ⟨setup, (interpretation setup).1,
    framework.nondegenerate_setup_derives_connected_equal_time_formula setup⟩

/--
The nondegenerate specialization retains the corrected v3 p. 5 connected
equal-time formula, not merely a named clustering interpretation.
-/
theorem connected_clustering_retains_printed_zero_time_formula
    (connected : framework.EstablishedConnectedEqualTimeClustering) :
    framework.ConnectedEqualTimeClusteringFormulaAt := by
  rcases connected with ⟨_setup, _decay, formula⟩
  exact formula

def FiniteVolumeThermodynamicSetup : Prop :=
  framework.EstablishedExponentialClustering ∧
    framework.finiteVolumeGroundStatesUnique framework.selectedSystem ∧
      framework.finiteVolumeGroundStatesWeakStarConverge
          framework.selectedSystem framework.selectedGroundState ∧
        framework.finiteVolumeAdmissible framework.selectedVertices ∧
          (∀ volume,
            framework.finiteVolumeAdmissible volume →
              framework.finiteVolumeGroundStateClusteringAt
                (framework.finiteVolumeGroundState volume)
                  framework.selectedCorrelationBound) ∧
            framework.finiteVolumeGapUniformlyPositive
                framework.selectedSystem framework.selectedGap ∧
              framework.finiteVolumeClusteringEstimateUniform
                  framework.selectedSystem framework.selectedCorrelationBound ∧
                framework.selectedGroundStateThermodynamicLimitOf
                  framework.selectedGroundState
                    framework.finiteVolumeGroundState

def FiniteVolumeThermodynamicTransfer : Prop :=
  framework.FiniteVolumeThermodynamicSetup →
    framework.clusteringTransfersToThermodynamicLimit
      framework.selectedSystem framework.selectedGroundState
        framework.selectedCorrelationBound

def EstablishedFiniteVolumeThermodynamicClustering : Prop :=
  framework.FiniteVolumeThermodynamicSetup ∧
    framework.clusteringTransfersToThermodynamicLimit
      framework.selectedSystem framework.selectedGroundState
        framework.selectedCorrelationBound

theorem uniform_finite_volume_bounds_transfer_clustering_to_limit
    (setup : framework.FiniteVolumeThermodynamicSetup)
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.EstablishedFiniteVolumeThermodynamicClustering :=
  ⟨setup, transfer setup⟩

def toFiniteVolumeLimitContext :
    FiniteVolumeLimitContext VertexSet GroundState CorrelationBound where
  finiteDescription := framework.finiteVolumeGroundState
  limitingDescription := framework.selectedGroundState
  volumeAdmissible := framework.finiteVolumeAdmissible
  finiteFamilyAdmissibleFor := fun family property =>
    family = framework.finiteVolumeGroundState ∧
      property = framework.selectedCorrelationBound ∧
        framework.EstablishedExponentialClustering ∧
          framework.finiteVolumeGroundStatesUnique framework.selectedSystem ∧
            framework.finiteVolumeGroundStatesWeakStarConverge
                framework.selectedSystem framework.selectedGroundState ∧
              framework.finiteVolumeGapUniformlyPositive
                framework.selectedSystem framework.selectedGap ∧
                framework.finiteVolumeAdmissible framework.selectedVertices
  finiteHasPropertyAt := framework.finiteVolumeGroundStateClusteringAt
  limitHasPropertyAt := fun state property =>
    framework.clusteringTransfersToThermodynamicLimit
      framework.selectedSystem state property
  uniformInVolume := fun family property =>
    family = framework.finiteVolumeGroundState ∧
      property = framework.selectedCorrelationBound ∧
        framework.finiteVolumeClusteringEstimateUniform
          framework.selectedSystem property
  thermodynamicLimitOf :=
    framework.selectedGroundStateThermodynamicLimitOf

theorem finite_volume_setup_realizes_shared_thermodynamic_transfer_setup
    (setup : framework.FiniteVolumeThermodynamicSetup) :
    framework.toFiniteVolumeLimitContext.ThermodynamicTransferSetupAt
      framework.selectedCorrelationBound := by
  rcases setup with
    ⟨established, unique, weakStar, selectedAdmissible, everyFinite,
      uniformGap, uniformEstimate, limitRelation⟩
  exact
    ⟨⟨framework.selectedVertices, selectedAdmissible⟩,
      ⟨rfl, rfl, established, unique, weakStar, uniformGap,
        selectedAdmissible⟩,
      everyFinite, ⟨rfl, rfl, uniformEstimate⟩, limitRelation⟩

theorem finite_volume_transfer_realizes_shared_uniform_property_bridge
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.toFiniteVolumeLimitContext.UniformPropertyTransferBridge := by
  intro property sharedSetup
  rcases sharedSetup with
    ⟨_nonempty, familyAdmissible, everyFinite, uniform, limitRelation⟩
  rcases familyAdmissible with
    ⟨_family, propertyEquality, established, unique, weakStar,
      uniformGap, selectedAdmissible⟩
  rcases uniform with ⟨_uniformFamily, _uniformProperty, uniformEstimate⟩
  subst property
  exact transfer
    ⟨established, unique, weakStar, selectedAdmissible, everyFinite,
      uniformGap, uniformEstimate, limitRelation⟩

theorem uniform_finite_volume_route_realizes_shared_limit_property
    (setup : framework.FiniteVolumeThermodynamicSetup)
    (transfer : framework.FiniteVolumeThermodynamicTransfer) :
    framework.toFiniteVolumeLimitContext.EstablishedThermodynamicPropertyAt
      framework.selectedCorrelationBound :=
  uniform_finite_volume_property_transfers_through_limit_bridge
    framework.toFiniteVolumeLimitContext framework.selectedCorrelationBound
      (framework.finite_volume_setup_realizes_shared_thermodynamic_transfer_setup
        setup)
      (framework.finite_volume_transfer_realizes_shared_uniform_property_bridge
        transfer)

def DirectInfiniteSystemSetup : Prop :=
  framework.DiscreteMetricSystemSetup ∧
    framework.infiniteSystemSpectralGapEstablished
      framework.selectedSystem framework.selectedGap

def DirectInfiniteSystemCalculation : Prop :=
  framework.DirectInfiniteSystemSetup →
    framework.directInfiniteSystemClusteringEstablished
      framework.selectedSystem framework.selectedGroundState
        framework.selectedCorrelationBound

def EstablishedDirectInfiniteSystemClustering : Prop :=
  framework.DirectInfiniteSystemSetup ∧
    framework.directInfiniteSystemClusteringEstablished
      framework.selectedSystem framework.selectedGroundState
        framework.selectedCorrelationBound

theorem direct_infinite_system_gap_yields_clustering
    (setup : framework.DirectInfiniteSystemSetup)
    (calculation : framework.DirectInfiniteSystemCalculation) :
    framework.EstablishedDirectInfiniteSystemClustering :=
  ⟨setup, calculation setup⟩

def QuasiDegenerateExtensionSetup : Prop :=
  framework.EstablishedFiniteVelocityCone ∧
    framework.groundSectorIsQuasiDegenerate
        framework.selectedGroundProjection ∧
      framework.quasiDegenerateSectorSeparatedByGap
        framework.selectedGroundProjection framework.selectedGap

def QuasiDegenerateExtensionCalculation : Prop :=
  framework.QuasiDegenerateExtensionSetup →
    framework.quasiDegenerateTargetProjectionConditionVerified
        framework.selectedGroundProjection framework.targetObservable
          framework.selectedGroundState →
      framework.quasiDegenerateClusteringExtensionEstablished
        framework.selectedGroundProjection framework.selectedGap
          framework.selectedCorrelationBound

def QuasiDegenerateScopeAssessment : Prop :=
  ¬framework.projectionConditionGenerallyEasyToVerify
    framework.selectedGroundProjection framework.targetObservable

def EstablishedQuasiDegenerateAssessment : Prop :=
  framework.QuasiDegenerateExtensionSetup ∧
    framework.QuasiDegenerateExtensionCalculation ∧
      framework.QuasiDegenerateScopeAssessment

theorem quasi_degenerate_extension_retains_projection_condition_scope
    (setup : framework.QuasiDegenerateExtensionSetup)
    (calculation : framework.QuasiDegenerateExtensionCalculation)
    (scope : framework.QuasiDegenerateScopeAssessment) :
    framework.EstablishedQuasiDegenerateAssessment :=
  ⟨setup, calculation, scope⟩

def FermionicExtensionSetup : Prop :=
  framework.fermionicSystem framework.selectedSystem ∧
    framework.interactionHasEvenFermionParity
      framework.selectedInteraction

def FermionicParityCalculation : Prop :=
  framework.FermionicExtensionSetup →
    framework.observableHasEvenFermionParity framework.sourceObservable →
    framework.observableHasEvenFermionParity framework.targetObservable →
      framework.evenFermionicObservablesObeySameCommutatorBound
          framework.selectedInteraction framework.sourceObservable
            framework.targetObservable framework.selectedCommutatorBound ∧
        (framework.observableHasOddFermionParity framework.sourceObservable →
          framework.observableHasOddFermionParity framework.targetObservable →
            framework.oddFermionicObservablesObeyAnticommutatorBound
              framework.selectedInteraction framework.sourceObservable
                framework.targetObservable framework.selectedCommutatorBound)

def EstablishedFermionicParityExtension : Prop :=
  framework.FermionicExtensionSetup ∧
    framework.observableHasEvenFermionParity framework.sourceObservable ∧
      framework.observableHasEvenFermionParity framework.targetObservable ∧
        framework.evenFermionicObservablesObeySameCommutatorBound
            framework.selectedInteraction framework.sourceObservable
              framework.targetObservable framework.selectedCommutatorBound ∧
          (framework.observableHasOddFermionParity
              framework.sourceObservable →
            framework.observableHasOddFermionParity
                framework.targetObservable →
              framework.oddFermionicObservablesObeyAnticommutatorBound
                framework.selectedInteraction framework.sourceObservable
                  framework.targetObservable framework.selectedCommutatorBound)

theorem fermionic_parity_selects_commutator_or_anticommutator_bound
    (setup : framework.FermionicExtensionSetup)
    (sourceEven :
      framework.observableHasEvenFermionParity framework.sourceObservable)
    (targetEven :
      framework.observableHasEvenFermionParity framework.targetObservable)
    (calculation : framework.FermionicParityCalculation) :
    framework.EstablishedFermionicParityExtension := by
  have result := calculation setup sourceEven targetEven
  exact ⟨setup, sourceEven, targetEven, result.1, result.2⟩

def CompleteScopedResult : Prop :=
  framework.EstablishedDynamics ∧
    framework.EstablishedFiniteVelocityCone ∧
      framework.EstablishedComplexTimeAssessment ∧
        framework.EstablishedExponentialClustering ∧
          framework.EstablishedConnectedEqualTimeClustering ∧
            framework.EstablishedFiniteVolumeThermodynamicClustering ∧
              framework.EstablishedDirectInfiniteSystemClustering ∧
                framework.EstablishedQuasiDegenerateAssessment ∧
                  framework.EstablishedFermionicParityExtension

theorem independent_routes_establish_complete_scoped_result
    (dynamics : framework.EstablishedDynamics)
    (cone : framework.EstablishedFiniteVelocityCone)
    (complexTime : framework.EstablishedComplexTimeAssessment)
    (clustering : framework.EstablishedExponentialClustering)
    (connected : framework.EstablishedConnectedEqualTimeClustering)
    (finiteLimit :
      framework.EstablishedFiniteVolumeThermodynamicClustering)
    (directInfinite : framework.EstablishedDirectInfiniteSystemClustering)
    (quasiDegenerate : framework.EstablishedQuasiDegenerateAssessment)
    (fermionic : framework.EstablishedFermionicParityExtension) :
    framework.CompleteScopedResult :=
  ⟨dynamics, cone, complexTime, clustering, connected,
    finiteLimit, directInfinite, quasiDegenerate, fermionic⟩

def toFiniteVelocityCommutatorConeContext :
    FiniteVelocityCommutatorConeContext
      QuantumDescription QuantumSystem Interaction Observable SpatialRegion
        CommutatorBound DynamicalRegime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedInteraction := framework.selectedInteraction
  selectedSourceObservable := framework.sourceObservable
  selectedTargetObservable := framework.targetObservable
  selectedSourceRegion := framework.sourceRegion
  selectedTargetRegion := framework.targetRegion
  selectedBound := framework.selectedCommutatorBound
  selectedRegime := framework.selectedRegime
  validity := { validAt := framework.descriptionValidInRegime }
  localizedIn := framework.observableLocalizedIn
  descriptionModelsSystem := framework.descriptionModelsSystem
  interactionGovernsSystem := framework.interactionGovernsSystemAt
  dynamicsDefinedFor := fun description interaction regime =>
    description = framework.selectedDescription ∧
      interaction = framework.selectedInteraction ∧
        regime = framework.selectedRegime ∧
          framework.EstablishedDynamics
  regionsMetricSeparatedAt := framework.regionsMetricSeparatedAt
  interactionDecayControlledAt := fun interaction regime =>
    interaction = framework.selectedInteraction ∧
      regime = framework.selectedRegime ∧
        framework.exponentiallyWeightedInteractionNormFinite
          interaction framework.selectedVertices
  commutatorConeCalculatedFor :=
    fun description interaction source target sourceRegion targetRegion
        bound regime =>
      description = framework.selectedDescription ∧
        interaction = framework.selectedInteraction ∧
          source = framework.sourceObservable ∧
            target = framework.targetObservable ∧
              sourceRegion = framework.sourceRegion ∧
                targetRegion = framework.targetRegion ∧
                  bound = framework.selectedCommutatorBound ∧
                    regime = framework.selectedRegime ∧
                      framework.ExplicitConeResult
  commutatorBoundStateIndependent := fun bound regime =>
    bound = framework.selectedCommutatorBound ∧
      regime = framework.selectedRegime ∧
        framework.commutatorBoundIsStateIndependent bound
  commutatorSuppressedOutsideCone :=
    fun bound sourceRegion targetRegion regime =>
      bound = framework.selectedCommutatorBound ∧
        sourceRegion = framework.sourceRegion ∧
          targetRegion = framework.targetRegion ∧
            regime = framework.selectedRegime ∧
              framework.commutatorExponentiallySuppressedOutsideCone
                bound sourceRegion targetRegion
  finiteInformationVelocityFor := fun system interaction bound regime =>
    system = framework.selectedSystem ∧
      interaction = framework.selectedInteraction ∧
        bound = framework.selectedCommutatorBound ∧
          regime = framework.selectedRegime ∧
            framework.informationPropagationHasFiniteVelocity
              system interaction bound

def finiteVelocityCommutatorModel :
    FiniteVelocityCommutatorModel
      QuantumDescription QuantumSystem Interaction Observable SpatialRegion
        CommutatorBound DynamicalRegime :=
  framework.toFiniteVelocityCommutatorConeContext.selectedModel

theorem finite_velocity_commutator_model_retains_paper_semantics :
    framework.toFiniteVelocityCommutatorConeContext
      |>.SelectedFiniteVelocityCommutatorSemanticsAt
        framework.finiteVelocityCommutatorModel :=
  rfl

/--
Execute the corrected metric-system commutator identity, matrix-unit,
integral-inequality, positive-iteration, and explicit-bound route directly
into the shared model. No established cone or clustering result is consumed.
-/
theorem finite_velocity_source_inputs_make_shared_route_applicable
    (setup : framework.LocalCommutatorSetup)
    (identity : framework.CommutatorIdentityCalculation)
    (matrixUnits : framework.MatrixUnitCalculation)
    (integral : framework.IntegralInequalityCalculation)
    (iteration : framework.PositiveIterationCalculation)
    (explicitBound : framework.ExplicitConeCalculation)
    (interpretation : framework.ConePhysicalInterpretation) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.FiniteVelocityCommutatorRouteApplicableAt
        framework.finiteVelocityCommutatorModel := by
  have identityResult := identity setup
  have matrixResult := matrixUnits setup identityResult
  have integralResult := integral setup matrixResult
  have iterationResult := iteration integralResult
  have boundResult := explicitBound iterationResult.1 iterationResult.2
  have sharedSetup :
      framework.toFiniteVelocityCommutatorConeContext.LocalDynamicsSetupAt
        framework.finiteVelocityCommutatorModel :=
    ⟨setup.1.1.1.1, setup.1.1.1.2.1, setup.1.1.2.1,
      ⟨rfl, rfl, rfl, setup.1⟩,
      setup.2.1, setup.2.2.1, setup.2.2.2.1,
      ⟨rfl, rfl, setup.1.1.2.2.2.1⟩⟩
  have sharedCalculation :
      framework.toFiniteVelocityCommutatorConeContext
        |>.CommutatorConeCalculationAt
          framework.finiteVelocityCommutatorModel := by
    intro _
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, boundResult⟩,
        ⟨rfl, rfl, boundResult.2.2.1⟩,
        ⟨rfl, rfl, rfl, rfl, boundResult.2.2.2.1⟩⟩
  have sharedInterpretation :
      framework.toFiniteVelocityCommutatorConeContext
        |>.FiniteVelocityInterpretationAt
          framework.finiteVelocityCommutatorModel := by
    intro _ _ _ _
    exact
      ⟨rfl, rfl, rfl, rfl,
        interpretation boundResult.2.2.2.1⟩
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.setup_calculation_and_interpretation_make_route_applicable
        framework.finite_velocity_commutator_model_retains_paper_semantics
        sharedSetup sharedCalculation sharedInterpretation

/--
Interpret the exact selected local-dynamics model once its setup is available.
The iterative commutator estimate and finite-velocity conclusion remain in
the separate technical route.
-/
def toFiniteVelocityCommutatorInterpretation :
    FiniteVelocityCommutatorInterpretation
      PaperFramework QuantumSystem QuantumDescription QuantumSystem
        Interaction Observable SpatialRegion CommutatorBound
          DynamicalRegime where
  theoryUsesCommutatorModel := fun theory model =>
    theory = framework ∧
      model = framework.finiteVelocityCommutatorModel ∧
        (framework.toFiniteVelocityCommutatorConeContext
          |>.SelectedFiniteVelocityCommutatorSemanticsAt model) ∧
          (framework.toFiniteVelocityCommutatorConeContext
            |>.LocalDynamicsSetupAt model)
  commutatorModelRepresentsWorld := fun model world =>
    world = framework.selectedSystem ∧
      model = framework.finiteVelocityCommutatorModel ∧
        (framework.toFiniteVelocityCommutatorConeContext
          |>.SelectedFiniteVelocityCommutatorSemanticsAt model) ∧
          (framework.toFiniteVelocityCommutatorConeContext
            |>.LocalDynamicsSetupAt model) ∧
            framework.descriptionModelsSystem
              model.description world model.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toFiniteVelocityCommutatorConeContext.claimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = model.system ∧
      framework.toFiniteVelocityCommutatorConeContext.claimHoldsAt
        model claim

theorem finite_velocity_cone_realizes_shared_setup
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext.LocalDynamicsSetupAt
      framework.finiteVelocityCommutatorModel := by
  exact
    ⟨cone.1.1.1.1.1, cone.1.1.1.1.2.1, cone.1.1.1.2.1,
      ⟨rfl, rfl, rfl, cone.1.1⟩,
      cone.1.2.1, cone.1.2.2.1, cone.1.2.2.2.1,
      ⟨rfl, rfl, cone.1.1.1.2.2.2.1⟩⟩

theorem finite_velocity_cone_realizes_shared_calculation
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext.CommutatorConeCalculationAt
      framework.finiteVelocityCommutatorModel := by
  rcases cone with
    ⟨_setup, _identity, _matrixUnits, _integral, _iteration, _weighted,
      generalBound, strictBound, stateIndependent, suppressed, _velocity,
      _scope, formulas⟩
  intro _
  exact
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨generalBound, strictBound, stateIndependent, suppressed,
          formulas⟩⟩,
      ⟨rfl, rfl, stateIndependent⟩,
      ⟨rfl, rfl, rfl, rfl, suppressed⟩⟩

theorem finite_velocity_cone_realizes_shared_interpretation
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext.FiniteVelocityInterpretationAt
      framework.finiteVelocityCommutatorModel := by
  intro _ _ _ _
  exact ⟨rfl, rfl, rfl, rfl, cone.2.2.2.2.2.2.2.2.2.2.1⟩

theorem finite_velocity_cone_makes_shared_route_applicable
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.FiniteVelocityCommutatorRouteApplicableAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.setup_calculation_and_interpretation_make_route_applicable
      framework.finite_velocity_commutator_model_retains_paper_semantics
      (framework.finite_velocity_cone_realizes_shared_setup cone)
      (framework.finite_velocity_cone_realizes_shared_calculation cone)
      (framework.finite_velocity_cone_realizes_shared_interpretation cone)

/--
The corrected metric-system commutator calculation and its finite-speed
interpretation directly realize the shared structural explanation, without
consuming the established cone endpoint or the later clustering route.

Primary-source anchors: corrected v3 pp. 3-7.
-/
theorem finite_velocity_cone_realizes_structural_information_propagation_explanation
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.RouteStructuralFiniteInformationPropagationExplanationAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.applicable_route_realizes_structural_finite_information_propagation
      (framework.finite_velocity_cone_makes_shared_route_applicable cone)

/--
The corrected metric-system result controls an exponentially small
commutator tail. It does not supply an exact no-signalling bridge for an
independently specified relativistic signalling relation.
-/
theorem finite_velocity_cone_does_not_supply_exact_signal_exclusion_bridge
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.EstablishedFiniteVelocityCone ∧
      ¬(FiniteVelocityCommutatorConeContext.Countermodels.approximateConeContext
        |>.ExactSignalExclusionBridgeForConeAt
          FiniteVelocityCommutatorConeContext.Countermodels.controlledModel
            FiniteVelocityCommutatorConeContext.Countermodels.exactSignallingPropagation) :=
  ⟨cone,
    FiniteVelocityCommutatorConeContext.Countermodels.approximate_commutator_cone_refutes_exact_signal_exclusion_bridge⟩

/-
Source: corrected v3 pp. 2-7. The metric-system setup feeds the commutator
identity, matrix-unit reduction, integral inequality, positive iteration, and
weighted explicit bound before the separate finite-velocity interpretation.
-/
theorem
    iterated_commutator_source_inputs_realize_source_structural_information_propagation_explanation
    (setup : framework.LocalCommutatorSetup)
    (identity : framework.CommutatorIdentityCalculation)
    (matrixUnits : framework.MatrixUnitCalculation)
    (integral : framework.IntegralInequalityCalculation)
    (iteration : framework.PositiveIterationCalculation)
    (explicitBound : framework.ExplicitConeCalculation)
    (interpretation : framework.ConePhysicalInterpretation)
    (scope : framework.ConeScopeAssessment) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.SourceStructuralFiniteInformationPropagationExplanationAt
        framework.finiteVelocityCommutatorModel
        .commutatorIdentityMatrixUnitsAndPositiveIteration
        framework.NachtergaeleSimsFiniteVelocityDerivationObtains := by
  have applicable :=
    framework.finite_velocity_source_inputs_make_shared_route_applicable
      setup identity matrixUnits integral iteration explicitBound
        interpretation
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_finite_information_propagation
        .commutatorIdentityMatrixUnitsAndPositiveIteration
        framework.NachtergaeleSimsFiniteVelocityDerivationObtains
        ⟨setup, identity, matrixUnits, integral, iteration, explicitBound,
          interpretation, scope⟩
        applicable

theorem finite_velocity_cone_establishes_shared_commutator_cone
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.EstablishedFiniteVelocityCommutatorConeAt
        framework.finiteVelocityCommutatorModel :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.applicable_route_establishes_finite_velocity_commutator_cone
      (framework.finite_velocity_cone_makes_shared_route_applicable cone)

/--
The corrected original v3 pp. 3-4 state the separated local-observable bound,
and pp. 5-7 derive it through the commutator identity, matrix-unit reduction,
positive iteration, and resummation.  The paper's interpretation supplies
finite propagation speed up to exponentially small corrections, realizing
every physical relation in the shared route.
-/
theorem finite_velocity_cone_exhibits_nonvacuous_shared_commutator_route
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.finiteVelocityCommutatorModel
      |>.NonvacuousFiniteVelocityCommutatorConeAt :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.established_cone_exhibits_nonvacuous_finite_velocity_route
      (framework.finite_velocity_cone_establishes_shared_commutator_cone cone)

/--
Ground the Nachtergaele-Sims dynamics model from exact retained semantics and
the local-dynamics setup, before the commutator calculation and cone
interpretation are established.
-/
theorem local_dynamics_model_inputs_establish_theory_model_grounding
    (setup :
      framework.toFiniteVelocityCommutatorConeContext
        |>.LocalDynamicsSetupAt
          framework.finiteVelocityCommutatorModel) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.TheoryModelGroundingAt
        framework.toFiniteVelocityCommutatorInterpretation
        framework framework.selectedSystem
          framework.finiteVelocityCommutatorModel := by
  apply
    framework.toFiniteVelocityCommutatorConeContext
      |>.theory_model_inputs_establish_grounding
        framework.toFiniteVelocityCommutatorInterpretation
          framework framework.selectedSystem
            framework.finiteVelocityCommutatorModel
  · exact framework.finite_velocity_commutator_model_retains_paper_semantics
  · exact setup
  · exact
      ⟨rfl, rfl,
        framework.finite_velocity_commutator_model_retains_paper_semantics,
        setup⟩
  · exact
      ⟨rfl, rfl,
        framework.finite_velocity_commutator_model_retains_paper_semantics,
        setup, setup.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem finite_velocity_cone_establishes_grounded_shared_commutator_cone
    (cone : framework.EstablishedFiniteVelocityCone) :
    framework.toFiniteVelocityCommutatorConeContext
      |>.TheoryModelGroundedFiniteVelocityCommutatorConeAt
        framework.toFiniteVelocityCommutatorInterpretation
        framework framework.selectedSystem
          framework.finiteVelocityCommutatorModel := by
  have established :=
    framework.finite_velocity_cone_establishes_shared_commutator_cone cone
  have setup :=
    framework.finite_velocity_cone_realizes_shared_setup cone
  exact
    framework.toFiniteVelocityCommutatorConeContext
      |>.established_cone_and_grounding_establish_grounded_cone
        framework.toFiniteVelocityCommutatorInterpretation established
        (framework
          |>.local_dynamics_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_finite_velocity_cone_transfers_every_shared_claim
    (grounded :
      framework.toFiniteVelocityCommutatorConeContext
        |>.TheoryModelGroundedFiniteVelocityCommutatorConeAt
          framework.toFiniteVelocityCommutatorInterpretation
          framework framework.selectedSystem
            framework.finiteVelocityCommutatorModel) :
    ∀ claim : FiniteVelocityCommutatorClaim,
      (framework.toFiniteVelocityCommutatorConeContext.toTheoryModelContext
        framework.toFiniteVelocityCommutatorInterpretation
        |>.theoryEntails
          (FiniteVelocityCommutatorConeContext.theoryAt framework
            framework.finiteVelocityCommutatorModel)
          claim ()) ∧
        (framework.toFiniteVelocityCommutatorConeContext.toTheoryModelContext
          framework.toFiniteVelocityCommutatorInterpretation
          |>.trueIn
            (FiniteVelocityCommutatorConeContext.worldAt
              framework.selectedSystem
              framework.finiteVelocityCommutatorModel)
            claim ()) :=
  framework.toFiniteVelocityCommutatorConeContext
    |>.grounded_cone_transfers_all_claims_to_theory_and_world
      framework.toFiniteVelocityCommutatorInterpretation grounded

/-! ## Shared spectral-gap clustering adapter -/

def toSpectralGapClusteringContext :
    SpectralGapClusteringContext
      QuantumDescription QuantumSystem Interaction Representation GroundState
        GroundProjection GroundProjection Observable SpatialRegion SpectralGap
          CommutatorBound CorrelationBound DynamicalRegime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedInteraction := framework.selectedInteraction
  selectedRepresentation := framework.selectedRepresentation
  selectedState := framework.selectedGroundState
  selectedGroundSector := framework.selectedGroundProjection
  selectedProjection := framework.selectedGroundProjection
  selectedSourceObservable := framework.sourceObservable
  selectedTargetObservable := framework.targetObservable
  selectedSourceRegion := framework.sourceRegion
  selectedTargetRegion := framework.targetRegion
  selectedGap := framework.selectedGap
  selectedPropagationBound := framework.selectedCommutatorBound
  selectedCorrelationBound := framework.selectedCorrelationBound
  selectedRegime := framework.selectedRegime
  validity :=
    { validAt := framework.descriptionValidInRegime }
  descriptionModelsSystem := framework.descriptionModelsSystem
  interactionGovernsSystem := framework.interactionGovernsSystemAt
  dynamicsDefinedFor := fun description interaction regime =>
    description = framework.selectedDescription ∧
      interaction = framework.selectedInteraction ∧
        regime = framework.selectedRegime ∧
          framework.EstablishedDynamics
  representationImplementsDynamics := fun representation interaction _ =>
    framework.representationImplementsDynamics representation interaction
  stateBelongsToGroundSector := fun state sector representation =>
    sector = framework.selectedGroundProjection ∧
      framework.stateIsZeroEnergyGroundVector state representation
  projectionRepresentsGroundSector := fun projection sector representation =>
    projection = sector ∧
      framework.groundProjectionProjectsKernel projection representation
  nonzeroGapAboveGroundSector := fun gap _ representation =>
    framework.nonzeroSpectralGapAboveGroundSector gap representation
  observableLocalizedIn := framework.observableLocalizedIn
  regionsMetricSeparatedAt := framework.regionsMetricSeparatedAt
  interactionDecayControlledAt := fun interaction _ =>
    framework.exponentiallyWeightedInteractionNormFinite
      interaction framework.selectedVertices
  finitePropagationBoundAvailableFor :=
    fun interaction source target sourceRegion targetRegion bound _ =>
      framework.generalLiebRobinsonBoundCalculated
          interaction source target bound ∧
        framework.strictLocalSupportBoundCalculated
            interaction source target sourceRegion targetRegion bound ∧
          framework.commutatorBoundIsStateIndependent bound ∧
            framework.commutatorExponentiallySuppressedOutsideCone
              bound sourceRegion targetRegion
  frequencyFilterSeparatesGroundAndExcitedSectors :=
    fun state _ _projection source target gap _ _ =>
      framework.entireAnalyticApproximantsConverge
          target framework.selectedInteraction ∧
        framework.cauchyContourReducesCorrelationToRealTimeIntegral
            state source target ∧
          framework.spectralTheoremAndGapBoundLowFrequencyTerms
              gap state source target ∧
            framework.gaussianSplitExposesCommutatorTerm
              state source target
  groundSectorCorrectionSpecifiedFor :=
    fun state _ projection _ target =>
      framework.targetGroundSectorComponentsVanish projection target state
  correctedCorrelationBoundCalculatedFor :=
    fun state _ source target sourceRegion targetRegion _ _ correlationBound
        _ =>
      framework.groundStateCorrelationsDecayExponentially
        state source target sourceRegion targetRegion correlationBound
  correctedCorrelationDecaysWithSeparation :=
    fun correlationBound sourceRegion targetRegion _ =>
      correlationBound = framework.selectedCorrelationBound ∧
        sourceRegion = framework.sourceRegion ∧
          targetRegion = framework.targetRegion ∧
            framework.groundStateCorrelationsDecayExponentially
              framework.selectedGroundState framework.sourceObservable
                framework.targetObservable sourceRegion targetRegion
                  correlationBound

def selectedSpectralGapClusteringModel :
    SpectralGapClusteringModel
      QuantumDescription QuantumSystem Interaction Representation GroundState
        GroundProjection GroundProjection Observable SpatialRegion SpectralGap
          CommutatorBound CorrelationBound DynamicalRegime :=
  framework.toSpectralGapClusteringContext.selectedModel

theorem spectral_gap_clustering_model_retains_paper_semantics :
    framework.toSpectralGapClusteringContext
      |>.SelectedSpectralGapClusteringSemanticsAt
        framework.selectedSpectralGapClusteringModel :=
  rfl

/-!
Corrected v3 pp. 4-5 and 7-10: the source relation retains the gapped
representation, entire-analytic approximation, Cauchy contour, spectral-gap
estimate, Gaussian split, commutator integral, and final optimization. It
stores no established paper-local or shared clustering endpoint.
-/
def nachtergaeleSimsCorrectedClusteringDerivationObtains
    (framework : PaperFramework) :
    NachtergaeleSimsCorrectedClusteringDerivation -> Prop
  | .analyticContourSpectralGaussianCommutatorOptimization =>
      framework.GappedRepresentationSetup ∧
        framework.AnalyticApproximationCalculation ∧
          framework.CauchyContourCalculation ∧
            framework.SpectralGapEstimateCalculation ∧
              framework.GaussianSplitCalculation ∧
                framework.CommutatorIntegralCalculation ∧
                  framework.CorrelationOptimizationCalculation

/--
Interpret the exact selected gapped-local-system model once its setup is
available. Propagation, contour filtering, and corrected correlation decay
remain in the separate clustering route.
-/
def toSpectralGapClusteringInterpretation :
    SpectralGapClusteringInterpretation
      PaperFramework QuantumSystem QuantumDescription QuantumSystem Interaction
        Representation GroundState GroundProjection GroundProjection
          Observable SpatialRegion SpectralGap CommutatorBound CorrelationBound
            DynamicalRegime where
  theoryUsesClusteringModel := fun theory model =>
    theory = framework ∧
      model = framework.selectedSpectralGapClusteringModel ∧
        (framework.toSpectralGapClusteringContext
          |>.SelectedSpectralGapClusteringSemanticsAt model) ∧
          (framework.toSpectralGapClusteringContext
            |>.GappedLocalSystemSetupAt model)
  clusteringModelRepresentsWorld := fun model world =>
    world = framework.selectedSystem ∧
      model = framework.selectedSpectralGapClusteringModel ∧
        (framework.toSpectralGapClusteringContext
          |>.SelectedSpectralGapClusteringSemanticsAt model) ∧
          (framework.toSpectralGapClusteringContext
            |>.GappedLocalSystemSetupAt model) ∧
            framework.descriptionModelsSystem
              model.description world model.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toSpectralGapClusteringContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedSystem ∧
      framework.toSpectralGapClusteringContext.claimHoldsAt model claim

theorem finite_velocity_cone_bound_is_admissible_for_shared_clustering :
    framework.toSpectralGapClusteringContext
      |>.ConeBoundAdmissibleAsClusteringPropagationAt
        framework.toFiniteVelocityCommutatorConeContext
        framework.selectedSpectralGapClusteringModel := by
  intro _selected calculated stateIndependent suppressed
  rcases calculated with
    ⟨_description, _interaction, _source, _target, _sourceRegion,
      _targetRegion, _bound, _regime, cone⟩
  rcases cone with
    ⟨generalBound, strictBound, _paperStateIndependent, _paperSuppressed⟩
  exact
    ⟨generalBound, strictBound, stateIndependent.2.2,
      suppressed.2.2.2.2⟩

theorem exponential_clustering_realizes_shared_setup
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext.GappedLocalSystemSetupAt
      framework.selectedSpectralGapClusteringModel := by
  rcases clustering with
    ⟨gapped, _analytic, _contour, _spectral, _gaussian, _commutator,
      _integralLemma, _optimization, _decay⟩
  rcases gapped with
    ⟨cone, representation, _nonnegative, groundState, projection, gap,
      _targetVanishes⟩
  rcases framework.finite_velocity_cone_realizes_shared_setup cone with
    ⟨valid, models, governs, dynamics, sourceLocalized, targetLocalized,
      separated, _interactionDecay⟩
  exact
    ⟨valid, models, governs, dynamics, representation,
      ⟨rfl, groundState⟩, ⟨rfl, projection⟩, gap, sourceLocalized,
      targetLocalized, separated, cone.1.1.1.2.2.2.1⟩

theorem exponential_clustering_realizes_shared_propagation
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.FinitePropagationCalculationAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.established_cone_and_admissibility_supply_finite_propagation
      framework.toFiniteVelocityCommutatorConeContext
      framework.spectral_gap_clustering_model_retains_paper_semantics
      (framework
        |>.finite_velocity_cone_establishes_shared_commutator_cone
          clustering.1.1)
      framework.finite_velocity_cone_bound_is_admissible_for_shared_clustering

theorem exponential_clustering_realizes_shared_filtering
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.FrequencyGapFilteringCalculationAt
        framework.selectedSpectralGapClusteringModel := by
  intro _
  exact
    ⟨clustering.2.1, clustering.2.2.1, clustering.2.2.2.1,
      clustering.2.2.2.2.1⟩

theorem exponential_clustering_realizes_shared_correlation_calculation
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.CorrectedCorrelationCalculationAt
        framework.selectedSpectralGapClusteringModel := by
  intro _ _ _
  rcases clustering with
    ⟨gapped, _analytic, _contour, _spectral, _gaussian, _commutator,
      _integralLemma, _optimization, decay, _formula⟩
  rcases gapped with
    ⟨_cone, _representation, _nonnegative, _groundState, _projection, _gap,
      correction⟩
  exact ⟨correction, decay, ⟨rfl, rfl, rfl, decay⟩⟩

theorem exponential_clustering_makes_shared_route_applicable
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.SpectralGapClusteringRouteApplicableAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.setup_and_calculations_make_route_applicable
      framework.spectral_gap_clustering_model_retains_paper_semantics
      (framework.exponential_clustering_realizes_shared_setup clustering)
      (framework.exponential_clustering_realizes_shared_propagation clustering)
      (framework.exponential_clustering_realizes_shared_filtering clustering)
      (framework
        |>.exponential_clustering_realizes_shared_correlation_calculation
          clustering)

theorem exponential_clustering_establishes_shared_spectral_gap_clustering
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.EstablishedSpectralGapClusteringAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.applicable_route_establishes_spectral_gap_clustering
      (framework.exponential_clustering_makes_shared_route_applicable
        clustering)

theorem
    exponential_clustering_exhibits_nonvacuous_shared_spectral_gap_clustering
    (clustering : framework.EstablishedExponentialClustering) :
    framework.selectedSpectralGapClusteringModel
      |>.NonvacuousSpectralGapClusteringAt :=
  framework.toSpectralGapClusteringContext
    |>.established_clustering_exhibits_nonvacuous_spectral_gap_clustering
      (framework
        |>.exponential_clustering_establishes_shared_spectral_gap_clustering
          clustering)

/--
Nachtergaele-Sims's complete local-propagation, spectral-filter, correction,
and decay route realizes a structural explanation of the selected corrected
correlation decay. The conclusion does not attribute clustering to the gap
alone or promote the corrected result to unsubtracted correlation decay.
-/
theorem
    exponential_clustering_realizes_structural_corrected_clustering_explanation
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.DirectStructuralCorrectedClusteringExplanationAt
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.established_clustering_realizes_structural_corrected_clustering_explanation
      (framework
        |>.exponential_clustering_establishes_shared_spectral_gap_clustering
          clustering)

/-!
Nachtergaele and Sims's analytic-contour source route realizes the
source-sensitive corrected-clustering explanation directly from the seven
paper-local contracts. No established clustering endpoint or ordinary
explanation is an input.
-/
theorem
    analytic_contour_inputs_realize_source_structural_corrected_clustering_explanation
    (framework : PaperFramework)
    (setup : framework.GappedRepresentationSetup)
    (analytic : framework.AnalyticApproximationCalculation)
    (contour : framework.CauchyContourCalculation)
    (spectral : framework.SpectralGapEstimateCalculation)
    (gaussian : framework.GaussianSplitCalculation)
    (commutator : framework.CommutatorIntegralCalculation)
    (optimization : framework.CorrelationOptimizationCalculation) :
    framework.toSpectralGapClusteringContext
      |>.DirectSourceStructuralCorrectedClusteringExplanationAt
        framework.selectedSpectralGapClusteringModel
          .analyticContourSpectralGaussianCommutatorOptimization
            framework.nachtergaeleSimsCorrectedClusteringDerivationObtains := by
  have clustering :=
    framework.spectral_gap_and_commutator_cone_establish_exponential_clustering
      setup analytic contour spectral gaussian commutator optimization
  exact
    framework.toSpectralGapClusteringContext
      |>.source_derivation_and_applicable_route_realize_source_structural_corrected_clustering_explanation
        .analyticContourSpectralGaussianCommutatorOptimization
          framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
            ⟨setup, analytic, contour, spectral, gaussian, commutator,
              optimization⟩
            (framework.exponential_clustering_makes_shared_route_applicable
              clustering)

/--
The paper's clustering route consumes the already established commutator cone
as its real-time propagation input. This stronger endpoint keeps that direct
finite-velocity child visible alongside the completed corrected-clustering
route.
-/
theorem
    exponential_clustering_exhibits_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.NonvacuousFiniteVelocitySupportedSpectralGapClusteringAt
        framework.toFiniteVelocityCommutatorConeContext
        framework.selectedSpectralGapClusteringModel :=
  framework.toSpectralGapClusteringContext
    |>.compatible_cone_and_clustering_calculations_exhibit_nonvacuous_finite_velocity_supported_clustering
      framework.toFiniteVelocityCommutatorConeContext
      framework.spectral_gap_clustering_model_retains_paper_semantics
      (framework
        |>.finite_velocity_cone_establishes_shared_commutator_cone
          clustering.1.1)
      framework.finite_velocity_cone_bound_is_admissible_for_shared_clustering
      (framework.exponential_clustering_realizes_shared_setup clustering)
      (framework.exponential_clustering_realizes_shared_filtering clustering)
      (framework
        |>.exponential_clustering_realizes_shared_correlation_calculation
          clustering)

/--
The Nachtergaele-Sims joining source retains the arbitrary-metric weighted
commutator formulas, target ground-projection condition, analytic contour,
Gaussian commutator integral, optimized decay rate, and restricted
imaginary-time inequality.
-/
def nachtergaeleSimsConeClusteringHandoffDerivationObtains
    (framework : PaperFramework) :
    NachtergaeleSimsConeClusteringHandoffDerivation -> Prop
  | .weightedMetricConeAnalyticContourProjectionAndRestrictedImaginaryTime =>
      framework.NachtergaeleSimsFiniteVelocityDerivationObtains
          .commutatorIdentityMatrixUnitsAndPositiveIteration ∧
        framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
            .analyticContourSpectralGaussianCommutatorOptimization ∧
          framework.EstablishedFiniteVelocityCone ∧
            framework.FiniteVelocityFormulaPackageAt ∧
              framework.GappedRepresentationSetup ∧
                framework.targetGroundSectorComponentsVanish
                    framework.selectedGroundProjection framework.targetObservable
                      framework.selectedGroundState ∧
                  framework.cauchyContourReducesCorrelationToRealTimeIntegral
                      framework.selectedGroundState framework.sourceObservable
                        framework.targetObservable ∧
                    framework.gaussianSplitExposesCommutatorTerm
                        framework.selectedGroundState framework.sourceObservable
                          framework.targetObservable ∧
                      framework.parameterOptimizationFixesCorrelationDecayRate
                          framework.selectedGap framework.selectedCommutatorBound
                            framework.selectedCorrelationBound ∧
                        framework.ExponentialClusteringFormulaAt ∧
                          framework.EstablishedExponentialClustering

/--
The independent weighted metric Lieb-Robinson derivation and analytic
clustering derivation retain their printed commutator inequalities and the
projection-qualified, restricted-imaginary-time correlation formula.
-/
theorem
    weighted_metric_cone_analytic_contour_and_imaginary_time_window_realize_source_sensitive_clustering
    (framework : PaperFramework)
    (coneSource :
      framework.NachtergaeleSimsFiniteVelocityDerivationObtains
        .commutatorIdentityMatrixUnitsAndPositiveIteration)
    (clusteringSource :
      framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
        .analyticContourSpectralGaussianCommutatorOptimization) :
    framework.toSpectralGapClusteringContext
      |>.SourceSensitiveFiniteVelocitySupportedSpectralGapClusteringAt
        framework.toFiniteVelocityCommutatorConeContext
          framework.finiteVelocityCommutatorModel
          framework.selectedSpectralGapClusteringModel
          .commutatorIdentityMatrixUnitsAndPositiveIteration
          framework.NachtergaeleSimsFiniteVelocityDerivationObtains
          .analyticContourSpectralGaussianCommutatorOptimization
          framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
          .weightedMetricConeAnalyticContourProjectionAndRestrictedImaginaryTime
          framework.nachtergaeleSimsConeClusteringHandoffDerivationObtains := by
  rcases coneSource with
    ⟨coneSetup, identity, matrixUnits, integral, iteration,
      explicitBound, interpretation, scope⟩
  have coneRealized :
      framework.NachtergaeleSimsFiniteVelocityDerivationObtains
        .commutatorIdentityMatrixUnitsAndPositiveIteration :=
    ⟨coneSetup, identity, matrixUnits, integral, iteration,
      explicitBound, interpretation, scope⟩
  rcases clusteringSource with
    ⟨gappedSetup, analytic, contour, spectral,
      gaussian, commutator, optimization⟩
  have clusteringRealized :
      framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
        .analyticContourSpectralGaussianCommutatorOptimization :=
    ⟨gappedSetup, analytic, contour, spectral,
      gaussian, commutator, optimization⟩
  have cone :=
    framework.iterated_commutator_estimate_establishes_finite_velocity_cone
      coneSetup identity matrixUnits integral iteration explicitBound
        interpretation scope
  have clustering :=
    framework.spectral_gap_and_commutator_cone_establish_exponential_clustering
      gappedSetup analytic contour spectral gaussian commutator optimization
  have coneExplanation :=
    framework
      |>.iterated_commutator_source_inputs_realize_source_structural_information_propagation_explanation
        coneSetup identity matrixUnits integral iteration explicitBound
          interpretation scope
  have clusteringExplanation :=
    framework
      |>.analytic_contour_inputs_realize_source_structural_corrected_clustering_explanation
        gappedSetup analytic contour spectral gaussian commutator optimization
  have supported :=
    framework
      |>.exponential_clustering_exhibits_nonvacuous_finite_velocity_supported_shared_spectral_gap_clustering
        clustering
  have handoff :
      framework.nachtergaeleSimsConeClusteringHandoffDerivationObtains
        .weightedMetricConeAnalyticContourProjectionAndRestrictedImaginaryTime :=
    ⟨coneRealized, clusteringRealized, cone,
      framework.finite_velocity_cone_retains_printed_commutator_formulas cone,
      gappedSetup, gappedSetup.2.2.2.2.2.2,
      clustering.2.2.1, clustering.2.2.2.2.1,
      clustering.2.2.2.2.2.2.2.1,
      framework.exponential_clustering_retains_printed_decay_formula clustering,
      clustering⟩
  exact
    framework.toSpectralGapClusteringContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_finite_velocity_clustering
        framework.toFiniteVelocityCommutatorConeContext
          .commutatorIdentityMatrixUnitsAndPositiveIteration
          framework.NachtergaeleSimsFiniteVelocityDerivationObtains
          .analyticContourSpectralGaussianCommutatorOptimization
          framework.nachtergaeleSimsCorrectedClusteringDerivationObtains
          .weightedMetricConeAnalyticContourProjectionAndRestrictedImaginaryTime
          framework.nachtergaeleSimsConeClusteringHandoffDerivationObtains
          framework.finite_velocity_commutator_model_retains_paper_semantics
          framework.spectral_gap_clustering_model_retains_paper_semantics
          rfl supported coneExplanation clusteringExplanation handoff

/--
Ground the selected gapped-local-system model from exact retained semantics
and its setup, before finite propagation, frequency filtering, or corrected
correlation decay is established.
-/
theorem gapped_local_model_inputs_establish_theory_model_grounding
    (setup :
      framework.toSpectralGapClusteringContext
        |>.GappedLocalSystemSetupAt
          framework.selectedSpectralGapClusteringModel) :
    framework.toSpectralGapClusteringContext
      |>.TheoryModelGroundingAt
        framework.toSpectralGapClusteringInterpretation
        framework framework.selectedSystem
          framework.selectedSpectralGapClusteringModel := by
  apply
    framework.toSpectralGapClusteringContext
      |>.theory_model_inputs_establish_grounding
        framework.toSpectralGapClusteringInterpretation
          framework framework.selectedSystem
            framework.selectedSpectralGapClusteringModel
  · exact framework.spectral_gap_clustering_model_retains_paper_semantics
  · exact setup
  · exact
      ⟨rfl, rfl,
        framework.spectral_gap_clustering_model_retains_paper_semantics,
        setup⟩
  · exact
      ⟨rfl, rfl,
        framework.spectral_gap_clustering_model_retains_paper_semantics,
        setup, setup.2.1⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem exponential_clustering_establishes_grounded_shared_clustering
    (clustering : framework.EstablishedExponentialClustering) :
    framework.toSpectralGapClusteringContext
      |>.TheoryModelGroundedSpectralGapClusteringAt
        framework.toSpectralGapClusteringInterpretation
        framework framework.selectedSystem
          framework.selectedSpectralGapClusteringModel := by
  have established :=
    framework
      |>.exponential_clustering_establishes_shared_spectral_gap_clustering
        clustering
  have setup :=
    framework.exponential_clustering_realizes_shared_setup clustering
  exact
    framework.toSpectralGapClusteringContext
      |>.established_clustering_and_grounding_establish_grounded_clustering
        framework.toSpectralGapClusteringInterpretation established
        (framework
          |>.gapped_local_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_exponential_clustering_transfers_every_shared_claim
    (grounded :
      framework.toSpectralGapClusteringContext
        |>.TheoryModelGroundedSpectralGapClusteringAt
          framework.toSpectralGapClusteringInterpretation
          framework framework.selectedSystem
            framework.selectedSpectralGapClusteringModel) :
    ∀ claim,
      (framework.toSpectralGapClusteringContext
        |>.toTheoryModelContext framework.toSpectralGapClusteringInterpretation
        |>.theoryEntails
          (SpectralGapClusteringContext.theoryAt
            framework framework.selectedSpectralGapClusteringModel)
          claim ()) ∧
        (framework.toSpectralGapClusteringContext
          |>.toTheoryModelContext
            framework.toSpectralGapClusteringInterpretation
          |>.trueIn
            (SpectralGapClusteringContext.worldAt
              framework.selectedSystem
              framework.selectedSpectralGapClusteringModel)
            claim ()) :=
  framework.toSpectralGapClusteringContext
    |>.grounded_clustering_transfers_all_claims_to_theory_and_world
      framework.toSpectralGapClusteringInterpretation grounded

namespace Countermodels

structure ReducedLiebRobinsonConeReadout where
  decayParameter : Real
  weightedInteractionNorm : Real
  supportDistance : Real
  timeValue : Real
  targetSupportSize : Nat
  sourceObservableNorm : Real
  targetObservableNorm : Real
  commutatorNorm : Real

def coneSetupAndGeneralBound
    (readout : ReducedLiebRobinsonConeReadout) : Prop :=
  0 < readout.decayParameter ∧
    0 <= readout.weightedInteractionNorm ∧
      0 < readout.supportDistance ∧
        0 < readout.targetSupportSize ∧
          0 < readout.sourceObservableNorm ∧
            0 < readout.targetObservableNorm ∧
              0 < readout.commutatorNorm ∧
                readout.commutatorNorm <=
                  2 * readout.targetSupportSize *
                    readout.sourceObservableNorm *
                      readout.targetObservableNorm *
                        Real.exp
                          (2 * abs readout.timeValue *
                              readout.weightedInteractionNorm -
                            readout.decayParameter * readout.supportDistance)

def separatedSupportBound
    (readout : ReducedLiebRobinsonConeReadout) : Prop :=
  readout.commutatorNorm <=
    2 * readout.targetSupportSize * readout.sourceObservableNorm *
      readout.targetObservableNorm *
        (Real.exp
            (2 * abs readout.timeValue * readout.weightedInteractionNorm) -
          1) *
        Real.exp (-readout.decayParameter * readout.supportDistance)

noncomputable def generalConeWithoutSeparatedSupportBound :
    ReducedLiebRobinsonConeReadout :=
  { decayParameter := 1
    weightedInteractionNorm := 1
    supportDistance := 1
    timeValue := 0
    targetSupportSize := 1
    sourceObservableNorm := 1
    targetObservableNorm := 1
    commutatorNorm := Real.exp (-1) }

theorem general_cone_bound_does_not_supply_stronger_separated_support_formula :
    coneSetupAndGeneralBound generalConeWithoutSeparatedSupportBound ∧
      ¬separatedSupportBound generalConeWithoutSeparatedSupportBound := by
  constructor
  · norm_num [coneSetupAndGeneralBound,
      generalConeWithoutSeparatedSupportBound, Real.exp_pos]
  · intro bound
    have positive : 0 < Real.exp (-1 : Real) := Real.exp_pos _
    norm_num [separatedSupportBound,
      generalConeWithoutSeparatedSupportBound] at bound
    linarith

structure ReducedClusteringDecayReadout where
  spectralGap : Real
  decayParameter : Real
  weightedInteractionNorm : Real
  decayRate : Real
  supportDistance : Real
  imaginaryTime : Real
  prefactor : Real
  correlationNorm : Real

def clusteringDomainAndRate
    (readout : ReducedClusteringDecayReadout) : Prop :=
  0 < readout.spectralGap ∧
    0 < readout.decayParameter ∧
      0 <= readout.weightedInteractionNorm ∧
        0 < readout.decayRate ∧
          0 < readout.supportDistance ∧
            readout.decayRate =
                readout.spectralGap * readout.decayParameter /
                  (4 * readout.weightedInteractionNorm +
                    readout.spectralGap) ∧
              0 <= readout.spectralGap * readout.imaginaryTime ∧
                readout.spectralGap * readout.imaginaryTime <=
                  2 * readout.decayRate * readout.supportDistance ∧
                0 < readout.prefactor ∧
                  0 < readout.correlationNorm

def printedImaginaryTimeDecayBound
    (readout : ReducedClusteringDecayReadout) : Prop :=
  readout.correlationNorm <=
    readout.prefactor *
      Real.exp
        (-readout.decayRate * readout.supportDistance *
          (1 +
            readout.spectralGap ^ 2 * readout.imaginaryTime ^ 2 /
              (4 * readout.decayRate ^ 2 * readout.supportDistance ^ 2)))

def clusteringDomainWithoutDecayBound : ReducedClusteringDecayReadout :=
  { spectralGap := 1
    decayParameter := 1
    weightedInteractionNorm := 0
    decayRate := 1
    supportDistance := 1
    imaginaryTime := 0
    prefactor := 1
    correlationNorm := 1 }

theorem clustering_domain_and_rate_do_not_supply_printed_decay_formula :
    clusteringDomainAndRate clusteringDomainWithoutDecayBound ∧
      ¬printedImaginaryTimeDecayBound
        clusteringDomainWithoutDecayBound := by
  constructor
  · norm_num [clusteringDomainAndRate, clusteringDomainWithoutDecayBound]
  · intro bound
    have strict : Real.exp (-1 : Real) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num [printedImaginaryTimeDecayBound,
      clusteringDomainWithoutDecayBound] at bound

structure ReducedConnectedClusteringReadout where
  decayRate : Real
  supportDistance : Real
  prefactor : Real
  equalTimeCorrelation : Real
  sourceOnePointExpectation : Real
  targetOnePointExpectation : Real

def connectedClusteringDomain
    (readout : ReducedConnectedClusteringReadout) : Prop :=
  0 < readout.decayRate ∧
    0 < readout.supportDistance ∧
      0 < readout.prefactor

def printedConnectedZeroTimeBound
    (readout : ReducedConnectedClusteringReadout) : Prop :=
  abs
      (readout.equalTimeCorrelation -
        readout.sourceOnePointExpectation *
          readout.targetOnePointExpectation) <=
    readout.prefactor *
      Real.exp (-readout.decayRate * readout.supportDistance)

def connectedDomainWithoutZeroTimeBound :
    ReducedConnectedClusteringReadout :=
  { decayRate := 1
    supportDistance := 1
    prefactor := 1
    equalTimeCorrelation := 2
    sourceOnePointExpectation := 1
    targetOnePointExpectation := 1 }

theorem connected_domain_does_not_supply_printed_zero_time_formula :
    connectedClusteringDomain connectedDomainWithoutZeroTimeBound ∧
      ¬printedConnectedZeroTimeBound
        connectedDomainWithoutZeroTimeBound := by
  constructor
  · norm_num [connectedClusteringDomain,
      connectedDomainWithoutZeroTimeBound]
  · intro bound
    have strict : Real.exp (-1 : Real) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num [printedConnectedZeroTimeBound,
      connectedDomainWithoutZeroTimeBound] at bound
    have lower : (1 : Real) <= abs (1 : Real) := le_abs_self _
    exact (not_le_of_gt strict) (le_trans lower bound)

structure ReducedGaplessClusteringReadout where
  decayRatio : Real
  correlationNormAt : Nat -> Real
  spectralGap : Real

def exponentialClustering
    (readout : ReducedGaplessClusteringReadout) : Prop :=
  0 < readout.decayRatio ∧
    readout.decayRatio < 1 ∧
      ∀ distance : Nat,
        abs (readout.correlationNormAt distance) <=
          readout.decayRatio ^ distance

def hasSpectralGap
    (readout : ReducedGaplessClusteringReadout) : Prop :=
  0 < readout.spectralGap

noncomputable def exponentiallyClusteredGaplessSystem :
    ReducedGaplessClusteringReadout :=
  { decayRatio := 1 / 2
    correlationNormAt := fun distance => (1 / 2 : Real) ^ distance
    spectralGap := 0 }

theorem exponential_clustering_does_not_imply_spectral_gap :
    exponentialClustering exponentiallyClusteredGaplessSystem ∧
      ¬hasSpectralGap exponentiallyClusteredGaplessSystem := by
  constructor
  · constructor
    · norm_num [exponentiallyClusteredGaplessSystem]
    constructor
    · norm_num [exponentiallyClusteredGaplessSystem]
    · intro distance
      have nonnegative : 0 <= (1 / 2 : Real) ^ distance := by positivity
      change abs ((1 / 2 : Real) ^ distance) <= (1 / 2 : Real) ^ distance
      exact le_of_eq (abs_of_nonneg nonnegative)
  · norm_num [hasSpectralGap, exponentiallyClusteredGaplessSystem]

structure ReducedMetricInteractionReadout where
  supportDistance : Real
  weightedInteractionNorm : Real
  allowedInteractionNorm : Real
  interactionDecayResidual : Real

def supportsMetricSeparated
    (readout : ReducedMetricInteractionReadout) : Prop :=
  0 < readout.supportDistance

def interactionDecayControlled
    (readout : ReducedMetricInteractionReadout) : Prop :=
  0 <= readout.allowedInteractionNorm ∧
    readout.weightedInteractionNorm <= readout.allowedInteractionNorm ∧
      readout.interactionDecayResidual = 0

def separatedSupportsWithUncontrolledInteraction :
    ReducedMetricInteractionReadout :=
  { supportDistance := 10
    weightedInteractionNorm := 2
    allowedInteractionNorm := 1
    interactionDecayResidual := 1 }

theorem metric_separation_does_not_supply_interaction_decay_control :
    supportsMetricSeparated separatedSupportsWithUncontrolledInteraction ∧
      ¬interactionDecayControlled
        separatedSupportsWithUncontrolledInteraction := by
  norm_num [supportsMetricSeparated, interactionDecayControlled,
    separatedSupportsWithUncontrolledInteraction]

structure ReducedExteriorCommutatorReadout where
  decayRate : Real
  supportDistance : Real
  prefactor : Real
  commutatorNorm : Real

def exponentiallySuppressedCommutator
    (readout : ReducedExteriorCommutatorReadout) : Prop :=
  0 < readout.decayRate ∧
    0 < readout.supportDistance ∧
      0 < readout.prefactor ∧
        0 < readout.commutatorNorm ∧
          readout.commutatorNorm <=
            readout.prefactor *
              Real.exp (-readout.decayRate * readout.supportDistance)

def exactlyZeroCommutator
    (readout : ReducedExteriorCommutatorReadout) : Prop :=
  readout.commutatorNorm = 0

noncomputable def exponentiallySmallNonzeroCommutator :
    ReducedExteriorCommutatorReadout :=
  { decayRate := 1
    supportDistance := 1
    prefactor := 1
    commutatorNorm := Real.exp (-1) }

theorem exponentially_small_commutator_is_not_exact_zero :
    exponentiallySuppressedCommutator
        exponentiallySmallNonzeroCommutator ∧
      ¬exactlyZeroCommutator exponentiallySmallNonzeroCommutator := by
  constructor
  · norm_num [exponentiallySuppressedCommutator,
      exponentiallySmallNonzeroCommutator, Real.exp_pos]
  · have positive : 0 < Real.exp (-1 : Real) := Real.exp_pos _
    change Real.exp (-1 : Real) ≠ 0
    exact positive.ne'

structure ReducedGapProjectionReadout where
  spectralGap : Real
  targetGroundProjectionResidual : Real
  adjointGroundProjectionResidual : Real

def positiveSpectralGap
    (readout : ReducedGapProjectionReadout) : Prop :=
  0 < readout.spectralGap

def targetGroundProjectionCondition
    (readout : ReducedGapProjectionReadout) : Prop :=
  readout.targetGroundProjectionResidual = 0 ∧
    readout.adjointGroundProjectionResidual = 0

def gappedStateWithoutTargetProjection :
    ReducedGapProjectionReadout :=
  { spectralGap := 1
    targetGroundProjectionResidual := 1
    adjointGroundProjectionResidual := 1 }

theorem spectral_gap_does_not_supply_ground_projection_condition :
    positiveSpectralGap gappedStateWithoutTargetProjection ∧
      ¬targetGroundProjectionCondition
        gappedStateWithoutTargetProjection := by
  norm_num [positiveSpectralGap, targetGroundProjectionCondition,
    gappedStateWithoutTargetProjection]

structure ReducedFiniteVolumeGapReadout where
  selectedVolume : Nat
  gapAtVolume : Nat -> Real

def positiveSelectedFiniteVolumeGap
    (readout : ReducedFiniteVolumeGapReadout) : Prop :=
  0 < readout.selectedVolume ∧
    0 < readout.gapAtVolume readout.selectedVolume

def uniformFiniteVolumeGap
    (readout : ReducedFiniteVolumeGapReadout) : Prop :=
  ∃ lowerBound : Real, 0 < lowerBound ∧
    ∀ volume : Nat, 0 < volume → lowerBound <= readout.gapAtVolume volume

def oneGappedVolumeWithoutUniformGap :
    ReducedFiniteVolumeGapReadout :=
  { selectedVolume := 1
    gapAtVolume := fun volume => if volume = 1 then 1 else 0 }

theorem finite_volume_gap_without_uniformity_does_not_transfer :
    positiveSelectedFiniteVolumeGap oneGappedVolumeWithoutUniformGap ∧
      ¬uniformFiniteVolumeGap oneGappedVolumeWithoutUniformGap := by
  constructor
  · norm_num [positiveSelectedFiniteVolumeGap,
      oneGappedVolumeWithoutUniformGap]
  · rintro ⟨lowerBound, positive, uniform⟩
    have impossible := uniform 2 (by norm_num)
    norm_num [oneGappedVolumeWithoutUniformGap] at impossible
    linarith

structure ReducedBosonFermionLocalityReadout where
  supportDistance : Real
  commutatorNorm : Real
  anticommutatorNorm : Real
  localityTolerance : Real

def bosonicCommutatorBound
    (readout : ReducedBosonFermionLocalityReadout) : Prop :=
  0 < readout.supportDistance ∧
    0 <= readout.localityTolerance ∧
      readout.commutatorNorm <= readout.localityTolerance

def oddFermionAnticommutatorBound
    (readout : ReducedBosonFermionLocalityReadout) : Prop :=
  readout.anticommutatorNorm <= readout.localityTolerance

def bosonicLocalityWithoutOddFermionRule :
    ReducedBosonFermionLocalityReadout :=
  { supportDistance := 1
    commutatorNorm := 0
    anticommutatorNorm := 1
    localityTolerance := 0 }

theorem bosonic_commutator_bound_does_not_supply_odd_fermion_rule :
    bosonicCommutatorBound bosonicLocalityWithoutOddFermionRule ∧
      ¬oddFermionAnticommutatorBound
        bosonicLocalityWithoutOddFermionRule := by
  norm_num [bosonicCommutatorBound, oddFermionAnticommutatorBound,
    bosonicLocalityWithoutOddFermionRule]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.NachtergaeleSims2006
