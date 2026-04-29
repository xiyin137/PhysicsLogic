import PhysicsLogic.Assumptions
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.Symmetries.SuperPoincare

open scoped BigOperators

set_option autoImplicit false

/-- Endomorphisms of a complex representation space. -/
abbrev Endomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Operator commutator. -/
def opComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B - B * A

/-- Operator anticommutator. -/
def opAntiComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B + B * A

/-- Kronecker delta on finite indices. -/
def deltaFin {n : ℕ} (i j : Fin n) : ComplexDimensionless :=
  if i = j then 1 else 0

/-- Data package for `d`-dimensional `${\cal N}`-extended super-Poincare algebra. -/
structure SuperPoincareAlgebraData (d N K : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gamma : Fin d → Fin K → Fin K → ComplexDimensionless
  Q : Fin N → Fin K → Endomorphism H
  Qbar : Fin N → Fin K → Endomorphism H
  P : Fin d → Endomorphism H
  centralCharge : Fin N → Fin N → ComplexDimensionless

/-- Supercharge anticommutator relation with momentum and central-charge terms. -/
def NExtendedSuperPoincareRelation {d N K : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : SuperPoincareAlgebraData d N K H) : Prop :=
  (∀ A : Fin N, ∀ alpha : Fin K, ∀ mu : Fin d,
    opComm (data.Q A alpha) (data.P mu) = 0) ∧
  (∀ A B : Fin N, ∀ alpha beta : Fin K,
    opAntiComm (data.Q A alpha) (data.Qbar B beta) =
      (∑ mu : Fin d,
        (-2 * deltaFin A B * data.gamma mu alpha beta) • data.P mu) +
      (-2 * Complex.I * data.centralCharge A B * deltaFin alpha beta) •
        (1 : Endomorphism H))

/-- Massless supermultiplet state-count relation in terms of `N` and minimal spinor dimension `K`. -/
def MasslessSupermultipletDimension (N K multipletDim : ℕ) : Prop :=
  multipletDim = 2 ^ ((N * K) / 4)

/-- BPS bound/saturation package for central-charge-extended supersymmetry. -/
def BpsBoundSaturation (mass centralAbs : MassScale) (preservedSupercharges : ℕ) : Prop :=
  mass ≥ centralAbs ∧ (mass = centralAbs → preservedSupercharges > 0)

/-- 4D `${\cal N}=1` superspace differential-operator data (`Q`, `D`, and translations). -/
structure N1SuperspaceData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  sigma : Fin 4 → Fin 2 → Fin 2 → ComplexDimensionless
  Q : Fin 2 → Endomorphism H
  Qbar : Fin 2 → Endomorphism H
  D : Fin 2 → Endomorphism H
  Dbar : Fin 2 → Endomorphism H
  P : Fin 4 → Endomorphism H

/-- 4D `${\cal N}=1` superspace anticommutator relations for supercharges and superderivatives. -/
def N1SuperspaceAlgebra {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : N1SuperspaceData H) : Prop :=
  (∀ a b : Fin 2, opAntiComm (data.Q a) (data.Q b) = 0) ∧
  (∀ ad bd : Fin 2, opAntiComm (data.Qbar ad) (data.Qbar bd) = 0) ∧
  (∀ a bd : Fin 2,
    opAntiComm (data.Q a) (data.Qbar bd) =
      ∑ mu : Fin 4, (2 * data.sigma mu a bd) • data.P mu) ∧
  (∀ a b : Fin 2, opAntiComm (data.D a) (data.D b) = 0) ∧
  (∀ ad bd : Fin 2, opAntiComm (data.Dbar ad) (data.Dbar bd) = 0) ∧
  (∀ a bd : Fin 2,
    opAntiComm (data.D a) (data.Dbar bd) =
      ∑ mu : Fin 4, (-2 * data.sigma mu a bd) • data.P mu) ∧
  (∀ a b : Fin 2, opAntiComm (data.D a) (data.Q b) = 0) ∧
  (∀ ad bd : Fin 2, opAntiComm (data.Dbar ad) (data.Qbar bd) = 0) ∧
  (∀ a bd : Fin 2, opAntiComm (data.Q a) (data.Dbar bd) = 0) ∧
  (∀ a bd : Fin 2, opAntiComm (data.D a) (data.Qbar bd) = 0)

/-- Chiral/anti-chiral superfield constraint package in 4D `${\cal N}=1` superspace. -/
structure N1ChiralConstraintData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  D : Fin 2 → Endomorphism H
  Dbar : Fin 2 → Endomorphism H
  chiralField : H
  antichiralField : H

/-- Chiral (`Dbar Phi = 0`) and anti-chiral (`D PhiBar = 0`) constraints. -/
def N1ChiralConstraints {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : N1ChiralConstraintData H) : Prop :=
  (∀ ad : Fin 2, data.Dbar ad data.chiralField = 0) ∧
  (∀ a : Fin 2, data.D a data.antichiralField = 0)

/-- Abelian 4D `${\cal N}=1` vector-superfield gauge package. -/
structure N1VectorGaugeData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  V : H
  Vprime : H
  lambda : H
  lambdaBar : H
  DbarSqD : Fin 2 → Endomorphism H
  W : Fin 2 → H
  Wprime : Fin 2 → H

/-- Vector-superfield gauge transformation and field-strength invariance/chirality interface. -/
def N1VectorGaugeFieldStrengthPackage {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : N1VectorGaugeData H) : Prop :=
  data.Vprime = data.V + Complex.I • data.lambda - Complex.I • data.lambdaBar ∧
  (∀ a : Fin 2,
    data.W a = data.DbarSqD a data.V ∧
      data.Wprime a = data.DbarSqD a data.Vprime ∧
      data.Wprime a = data.W a)

/-- Holomorphic one-loop exact beta-function interface for 4D `${\cal N}=1` Wilsonian coupling. -/
def N1HolomorphicOneLoopBeta
    (beta : ComplexCoupling → ComplexCoupling) : Prop :=
  ∃ a0 : ComplexCoupling, ∀ tau : ComplexCoupling, beta tau = a0

/-- NSVZ beta-function relation interface for canonically normalized coupling. -/
def NsvzBetaRelation
    (N : ℕ) (sumCasimir anomalousWeight gCanonical : ScalingDimension)
    (lhs : BetaFunctionValue) : Prop :=
  lhs =
    (1 / (2 * Real.pi)) *
      ((3 * (N : ℝ) - sumCasimir * (1 - 2 * anomalousWeight)) /
        (1 - (N : ℝ) * gCanonical ^ (2 : ℕ) / (4 * Real.pi ^ (2 : ℕ)))
      )

/-- 4D `${\cal N}=2` prepotential package (`K` and `tau_{ij}` from one holomorphic `F`). -/
structure N2PrepotentialData (r : ℕ) where
  prepotential :
    (Fin r → ComplexDimensionless) → ComplexDimensionless
  dF : Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless
  d2F :
    Fin r → Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless
  kahler : (Fin r → ComplexDimensionless) → ScalingDimension
  tau :
    Fin r → Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless

/-- `${\cal N}=2` prepotential constraints for Abelian vector multiplet effective actions. -/
def N2PrepotentialConstraints {r : ℕ} (data : N2PrepotentialData r) : Prop :=
  (∀ phi : Fin r → ComplexDimensionless,
    data.kahler phi =
      (1 / (2 * Real.pi)) *
        Complex.im (∑ i : Fin r, star (phi i) * data.dF i phi)) ∧
  (∀ i j : Fin r, ∀ phi : Fin r → ComplexDimensionless,
    data.tau i j phi = data.d2F i j phi)

/-- 3D `${\cal N}=2` Chern-Simons-matter `D`-term elimination interface. -/
def ThreeDN2SigmaDtermRelation (k sigma source : ScalingDimension) : Prop :=
  k ≠ 0 ∧ sigma = -(2 * Real.pi / k) * source

/-- 3D `${\cal N}=3` quartic superpotential relation after integrating out auxiliary adjoint chiral field. -/
def ThreeDN3QuarticSuperpotential
    (k bilinear W : ComplexCoupling) : Prop :=
  k ≠ 0 ∧ W = ((2 * Real.pi) / k) * bilinear ^ (2 : ℕ)

end PhysicsLogic.Symmetries.SuperPoincare
