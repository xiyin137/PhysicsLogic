import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- Ising-model scalar-primary weights used in this abstraction layer. -/
def IsingPrimaryWeights : Set (ℝ × ℝ) :=
  { (0, 0), ((1 / 16 : ℝ), (1 / 16 : ℝ)), ((1 / 2 : ℝ), (1 / 2 : ℝ)) }

/-- Ising spin-field four-point decomposition data with the crossing-fixed
`σσε` coefficient. -/
structure IsingSigmaFourPointData where
  sigmaSigmaEpsilon : ℝ
  crossingConstrained : sigmaSigmaEpsilon = 1 / 2

/-- Fusion multiplicities for topological defect lines. -/
abbrev DefectFusionMultiplicity (L : Type*) := L → L → L → ℕ

/-- Minimal topological-defect fusion package. -/
structure TopologicalDefectFusionData (L : Type*) where
  multiplicity : DefectFusionMultiplicity L
  orientationReverse : L → L

/-- H-junction crossing-kernel data for two inequivalent reassociation paths
appearing in the defect-fusion pentagon relation. -/
structure DefectFusionPentagonData (L : Type*) extends TopologicalDefectFusionData L where
  leftPentagonKernel : L → L → L → L → L → ℂ
  rightPentagonKernel : L → L → L → L → L → ℂ
  /-- H-junction/pentagon consistency: the two reassociation-channel kernels
  agree for every label choice. -/
  pentagonConsistency :
    ∀ a b c d e : L, leftPentagonKernel a b c d e = rightPentagonKernel a b c d e

/-- Group-like structure used to organize orbifold twisted sectors. -/
structure OrbifoldGroupData (G : Type*) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one

/-- Minimal orbifold-sector package indexed by group elements. -/
structure OrbifoldSectorData (G : Type*) where
  groupData : OrbifoldGroupData G
  SectorState : G → Type
  actionOnSectors : ∀ h g : G, SectorState g →
    SectorState (groupData.mul (groupData.mul h g) (groupData.inv h))

/-- Orbifold partition-data interface: modular `S`/`T` closure on commuting
twisted sectors, as used in orbifold CFT constructions. -/
structure OrbifoldPartitionData (G : Type*) where
  groupData : OrbifoldGroupData G
  Z : G → G → ℂ
  modularSClosure :
    ∀ g h : G, groupData.mul g h = groupData.mul h g →
      Z g h = Z h (groupData.inv g)
  modularTClosure :
    ∀ g h : G, groupData.mul g h = groupData.mul h g →
      Z g h = Z g (groupData.mul g h)

/-- Crossing-phase package for symmetry lines:
`θ(g₁,g₂,g₃)` in the defect-junction reassociation relation. -/
abbrev OrbifoldCrossingPhase (G : Type*) := G → G → G → ℂ

/-- `U(1)`-valued 3-cocycle data for orbifold crossing phases.  This models
the Appendix-H `H^3(G,U(1))` anomaly class. -/
structure OrbifoldThreeCocycleData (G : Type*) where
  groupData : OrbifoldGroupData G
  theta : OrbifoldCrossingPhase G
  unitNorm : ∀ g₁ g₂ g₃ : G, Complex.normSq (theta g₁ g₂ g₃) = 1
  cocycleCondition : ∀ g₁ g₂ g₃ g₄ : G,
    theta g₂ g₃ g₄ * theta g₁ (groupData.mul g₂ g₃) g₄ * theta g₁ g₂ g₃ =
      theta (groupData.mul g₁ g₂) g₃ g₄ * theta g₁ g₂ (groupData.mul g₃ g₄)

/-- 3-coboundary built from junction rephasing data `α(g,h)`. -/
noncomputable def OrbifoldThreeCoboundary {G : Type*}
    (groupData : OrbifoldGroupData G) (alpha : G → G → ℂ) : OrbifoldCrossingPhase G :=
  fun g₁ g₂ g₃ =>
    alpha g₂ g₃ * alpha g₁ (groupData.mul g₂ g₃) /
      (alpha (groupData.mul g₁ g₂) g₃ * alpha g₁ g₂)

/-- `'t Hooft`-anomaly-free crossing-phase data: the phase is represented as
a cohomologically trivial 3-cocycle (`θ = δα`). -/
structure OrbifoldAnomalyFreeData (G : Type*) extends OrbifoldThreeCocycleData G where
  alpha : G → G → ℂ
  alphaUnitNorm : ∀ g₁ g₂ : G, Complex.normSq (alpha g₁ g₂) = 1
  coboundaryRepresentation : ∀ g₁ g₂ g₃ : G,
    theta g₁ g₂ g₃ = OrbifoldThreeCoboundary groupData alpha g₁ g₂ g₃

/-- Discrete-torsion phase data `α(g,h)` as a `U(1)`-valued 2-cocycle.
This models the Appendix-H `H^2(G,U(1))` orbifold ambiguity. -/
structure OrbifoldDiscreteTorsionData (G : Type*) where
  groupData : OrbifoldGroupData G
  alpha : G → G → ℂ
  unitNorm : ∀ g₁ g₂ : G, Complex.normSq (alpha g₁ g₂) = 1
  cocycleCondition : ∀ g₁ g₂ g₃ : G,
    alpha g₁ g₂ * alpha (groupData.mul g₁ g₂) g₃ =
      alpha g₁ (groupData.mul g₂ g₃) * alpha g₂ g₃

/-- Gauge equivalence data for discrete-torsion cocycles (`α ~ α·δβ`). -/
structure OrbifoldDiscreteTorsionEquivalenceData (G : Type*)
    extends OrbifoldDiscreteTorsionData G where
  alpha' : G → G → ℂ
  alpha'UnitNorm : ∀ g₁ g₂ : G, Complex.normSq (alpha' g₁ g₂) = 1
  alpha'CocycleCondition : ∀ g₁ g₂ g₃ : G,
    alpha' g₁ g₂ * alpha' (groupData.mul g₁ g₂) g₃ =
      alpha' g₁ (groupData.mul g₂ g₃) * alpha' g₂ g₃
  beta : G → ℂ
  betaUnitNorm : ∀ g : G, Complex.normSq (beta g) = 1
  equivalence : ∀ g₁ g₂ : G,
    alpha' g₁ g₂ =
      alpha g₁ g₂ * beta (groupData.mul g₁ g₂) / (beta g₁ * beta g₂)

/-- Narain-lattice data (left/right dimensions and lattice operation). -/
structure NarainLatticeData where
  Point : Type
  add : Point → Point → Point
  bilinear : Point → Point → ℝ
  leftDim : ℕ
  rightDim : ℕ

/-- Even/self-dual Narain lattice data. Dual membership is the displayed
integrality condition for the bilinear pairing, not a supplied predicate. -/
structure NarainEvenSelfDualData where
  lattice : NarainLatticeData
  evenCondition : ∀ k : lattice.Point, ∃ m : ℤ, lattice.bilinear k k = (2 : ℝ) * m

namespace NarainEvenSelfDualData

/-- Canonical dual-lattice membership: integral pairing with every lattice
point. -/
structure isDual (data : NarainEvenSelfDualData) (p : data.lattice.Point) : Prop where
  integral_pairing : ∀ k : data.lattice.Point, ∃ n : ℤ, data.lattice.bilinear p k = n

end NarainEvenSelfDualData

/-- Torus-partition modular-invariance data for Narain lattice CFT. -/
structure NarainModularInvariantPartitionData (Γ : NarainLatticeData) where
  Z : ℂ → ℂ
  modularSInvariance : ∀ τ : ℂ, τ ≠ 0 → Z τ = Z (-1 / τ)
  modularTInvariance : ∀ τ : ℂ, Z (τ + 1) = Z τ

/-- Even/self-dual Narain data together with modular-invariant torus partition
data. -/
structure NarainEvenSelfDualModularInvariantData where
  evenSelfDual : NarainEvenSelfDualData
  partition : NarainModularInvariantPartitionData evenSelfDual.lattice

/-- Associative 2-cocycle data used for Narain-vertex operator phases. -/
structure NarainCocycleData (Γ : NarainLatticeData) where
  epsilon : Γ.Point → Γ.Point → ℂ
  associativity : ∀ k₁ k₂ k₃ : Γ.Point,
    epsilon k₁ (Γ.add k₂ k₃) * epsilon k₂ k₃ =
      epsilon k₁ k₂ * epsilon (Γ.add k₁ k₂) k₃

end PhysicsLogic.QFT.CFT.TwoDimensional
