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

/-- Law-bearing data for `d`-dimensional `${\cal N}`-extended super-Poincare algebra. -/
structure SuperPoincareAlgebraData (d N K : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gamma : Fin d → Fin K → Fin K → ComplexDimensionless
  Q : Fin N → Fin K → Endomorphism H
  Qbar : Fin N → Fin K → Endomorphism H
  P : Fin d → Endomorphism H
  centralCharge : Fin N → Fin N → ComplexDimensionless
  momentum_commutes : ∀ A : Fin N, ∀ alpha : Fin K, ∀ mu : Fin d,
    opComm (Q A alpha) (P mu) = 0
  supercharge_anticomm : ∀ A B : Fin N, ∀ alpha beta : Fin K,
    opAntiComm (Q A alpha) (Qbar B beta) =
      (∑ mu : Fin d,
        (-2 * deltaFin A B * gamma mu alpha beta) • P mu) +
      (-2 * Complex.I * centralCharge A B * deltaFin alpha beta) •
        (1 : Endomorphism H)

/-- Massless supermultiplet state-count data in terms of `N` and minimal spinor dimension `K`. -/
structure MasslessSupermultipletData where
  N : ℕ
  K : ℕ
  multipletDim : ℕ
  dimension_law : multipletDim = 2 ^ ((N * K) / 4)

/-- BPS state data for central-charge-extended supersymmetry. -/
structure BpsStateData where
  mass : MassScale
  centralAbs : MassScale
  preservedSupercharges : ℕ
  bps_bound : mass ≥ centralAbs
  saturation_preserves_supercharge : mass = centralAbs → preservedSupercharges > 0

/-- 4D `${\cal N}=1` superspace differential-operator data (`Q`, `D`, and translations). -/
structure N1SuperspaceData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  sigma : Fin 4 → Fin 2 → Fin 2 → ComplexDimensionless
  Q : Fin 2 → Endomorphism H
  Qbar : Fin 2 → Endomorphism H
  D : Fin 2 → Endomorphism H
  Dbar : Fin 2 → Endomorphism H
  P : Fin 4 → Endomorphism H
  Q_Q_zero : ∀ a b : Fin 2, opAntiComm (Q a) (Q b) = 0
  Qbar_Qbar_zero : ∀ ad bd : Fin 2, opAntiComm (Qbar ad) (Qbar bd) = 0
  Q_Qbar_translation : ∀ a bd : Fin 2,
    opAntiComm (Q a) (Qbar bd) =
      ∑ mu : Fin 4, (2 * sigma mu a bd) • P mu
  D_D_zero : ∀ a b : Fin 2, opAntiComm (D a) (D b) = 0
  Dbar_Dbar_zero : ∀ ad bd : Fin 2, opAntiComm (Dbar ad) (Dbar bd) = 0
  D_Dbar_translation : ∀ a bd : Fin 2,
    opAntiComm (D a) (Dbar bd) =
      ∑ mu : Fin 4, (-2 * sigma mu a bd) • P mu
  D_Q_zero : ∀ a b : Fin 2, opAntiComm (D a) (Q b) = 0
  Dbar_Qbar_zero : ∀ ad bd : Fin 2, opAntiComm (Dbar ad) (Qbar bd) = 0
  Q_Dbar_zero : ∀ a bd : Fin 2, opAntiComm (Q a) (Dbar bd) = 0
  D_Qbar_zero : ∀ a bd : Fin 2, opAntiComm (D a) (Qbar bd) = 0

/-- Chiral/anti-chiral superfield constraint data in 4D `${\cal N}=1` superspace. -/
structure N1ChiralConstraintData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  D : Fin 2 → Endomorphism H
  Dbar : Fin 2 → Endomorphism H
  chiralField : H
  antichiralField : H
  chiral_constraint : ∀ ad : Fin 2, Dbar ad chiralField = 0
  antichiral_constraint : ∀ a : Fin 2, D a antichiralField = 0

/-- Abelian 4D `${\cal N}=1` vector-superfield gauge data. -/
structure N1VectorGaugeData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  V : H
  Vprime : H
  lambda : H
  lambdaBar : H
  DbarSqD : Fin 2 → Endomorphism H
  W : Fin 2 → H
  Wprime : Fin 2 → H
  gauge_transform : Vprime = V + Complex.I • lambda - Complex.I • lambdaBar
  field_strength_law : ∀ a : Fin 2,
    W a = DbarSqD a V ∧
      Wprime a = DbarSqD a Vprime ∧
      Wprime a = W a

/-- Holomorphic one-loop exact beta-function data for 4D `${\cal N}=1` Wilsonian coupling. -/
structure N1HolomorphicBetaData where
  beta : ComplexCoupling → ComplexCoupling
  one_loop_exact : ∃ a0 : ComplexCoupling, ∀ tau : ComplexCoupling, beta tau = a0

/-- NSVZ beta-function relation data for canonically normalized coupling. -/
structure NsvzBetaData where
  N : ℕ
  sumCasimir : ScalingDimension
  anomalousWeight : ScalingDimension
  gCanonical : ScalingDimension
  lhs : BetaFunctionValue
  nsvz_relation : lhs =
    (1 / (2 * Real.pi)) *
      ((3 * (N : ℝ) - sumCasimir * (1 - 2 * anomalousWeight)) /
        (1 - (N : ℝ) * gCanonical ^ (2 : ℕ) / (4 * Real.pi ^ (2 : ℕ)))
      )

/-- 4D `${\cal N}=2` prepotential data (`K` and `tau_{ij}` from one holomorphic `F`). -/
structure N2PrepotentialData (r : ℕ) where
  prepotential :
    (Fin r → ComplexDimensionless) → ComplexDimensionless
  dF : Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless
  d2F :
    Fin r → Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless
  kahler : (Fin r → ComplexDimensionless) → ScalingDimension
  tau :
    Fin r → Fin r → (Fin r → ComplexDimensionless) → ComplexDimensionless
  kahler_from_prepotential : ∀ phi : Fin r → ComplexDimensionless,
    kahler phi =
      (1 / (2 * Real.pi)) *
        Complex.im (∑ i : Fin r, star (phi i) * dF i phi)
  tau_from_second_derivative : ∀ i j : Fin r, ∀ phi : Fin r → ComplexDimensionless,
    tau i j phi = d2F i j phi

/-- 3D `${\cal N}=2` Chern-Simons-matter `D`-term elimination data. -/
structure ThreeDN2SigmaDtermData where
  k : ScalingDimension
  sigma : ScalingDimension
  source : ScalingDimension
  nonzero_level : k ≠ 0
  sigma_relation : sigma = -(2 * Real.pi / k) * source

/-- 3D `${\cal N}=3` quartic superpotential data after integrating out an auxiliary adjoint chiral field. -/
structure ThreeDN3QuarticSuperpotentialData where
  k : ComplexCoupling
  bilinear : ComplexCoupling
  W : ComplexCoupling
  nonzero_level : k ≠ 0
  superpotential_relation : W = ((2 * Real.pi) / k) * bilinear ^ (2 : ℕ)

end PhysicsLogic.Symmetries.SuperPoincare
