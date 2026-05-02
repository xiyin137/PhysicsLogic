import PhysicsLogic.Units.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Algebra.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- Neveu-Schwarz / Ramond choice for supercurrent mode indexing. -/
inductive NSRSector where
  | NS
  | R
deriving DecidableEq, Repr

/-- Endomorphisms of a complex state space. -/
abbrev Endomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Kronecker delta used in mode-algebra central terms. -/
def kroneckerDelta (a b : ℚ) : ℂ :=
  if a = b then 1 else 0

/-- Integer mode predicate (`r ∈ ℤ`). -/
structure isIntegerMode (r : ℚ) : Prop where
  integer_witness : ∃ n : ℤ, r = n

/-- Half-integer mode predicate (`r ∈ ℤ + 1/2`). -/
structure isHalfIntegerMode (r : ℚ) : Prop where
  half_integer_witness : ∃ n : ℤ, r = n + (1 / 2 : ℚ)

/-- Half-integer lattice predicate (`r ∈ (1/2)ℤ`). -/
structure isHalfIntegerLattice (r : ℚ) : Prop where
  half_integer_lattice_witness : ∃ n : ℤ, r = (n : ℚ) / 2

/-- Sector-compatible mode condition for ${\cal N}=1,2$ generators. -/
structure sectorCompatible (sector : NSRSector) (r : ℚ) : Prop where
  compatible :
    match sector with
    | NSRSector.NS => isHalfIntegerMode r
    | NSRSector.R => isIntegerMode r

/-- Operator commutator. -/
def opComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B - B * A

/-- Operator anticommutator. -/
def opAntiComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B + B * A

/-- Graded anticommutator-zero condition on superspace endomorphisms. -/
structure superAntiCommute {S : Type*} [AddGroup S] (A B : S → S) : Prop where
  anticommute : ∀ Φ : S, A (B Φ) = - B (A Φ)

/-- Basic `(1,1)` superspace derivative/supercharge package with the
derivative algebra used in Appendix J. -/
structure Superspace11Operators (S : Type*) [AddGroup S] where
  dZ : S → S
  dZBar : S → S
  Dθ : S → S
  DθBar : S → S
  Qθ : S → S
  QθBar : S → S
  /-- `D_θ² = ∂_z`. -/
  Dθ_square : ∀ Φ : S, Dθ (Dθ Φ) = dZ Φ
  /-- `D_{\bar θ}² = ∂_{\bar z}`. -/
  DθBar_square : ∀ Φ : S, DθBar (DθBar Φ) = dZBar Φ
  /-- The two odd superderivatives anticommute. -/
  Dθ_DθBar_anticommute : superAntiCommute Dθ DθBar
  /-- `Q_θ` anticommutes with `D_θ`. -/
  Qθ_Dθ_anticommute : superAntiCommute Qθ Dθ
  /-- `Q_θ` anticommutes with `D_{\bar θ}`. -/
  Qθ_DθBar_anticommute : superAntiCommute Qθ DθBar
  /-- `Q_{\bar θ}` anticommutes with `D_θ`. -/
  QθBar_Dθ_anticommute : superAntiCommute QθBar Dθ
  /-- `Q_{\bar θ}` anticommutes with `D_{\bar θ}`. -/
  QθBar_DθBar_anticommute : superAntiCommute QθBar DθBar

/-- Holomorphic ${\cal N}=1$ superconformal mode data. -/
structure N1SuperconformalData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  L : ℚ → Endomorphism H
  G : ℚ → Endomorphism H
  centralCharge : CentralCharge
  sector : NSRSector
  /-- Mixed Virasoro-supercurrent mode relation:
  `[L_n,G_r] = (n/2-r) G_{n+r}`. -/
  LGModeCommutator : ∀ n : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (L n) (G r) =
      (((n : ℂ) / 2) - (r : ℂ)) • G (n + r)
  /-- Supercurrent anticommutator:
  `{G_r,G_s} = 2L_{r+s} + (c/12)(4r^2-1)δ_{r,-s}`. -/
  GGModeAnticommutator : ∀ r s : ℚ, sectorCompatible sector r → sectorCompatible sector s →
    opAntiComm (G r) (G s) =
      (2 : ℂ) • L (r + s) +
        ((((centralCharge : ℂ) / 12) * (4 * (r : ℂ) ^ (2 : ℕ) - 1)) *
          kroneckerDelta r (-s))
          • (1 : Endomorphism H)
  /-- Ramond zero-mode cylinder relation `L_0 - c/24 = G_0^2`
  in anticommutator form. -/
  ramondCylinderRelation : sector = NSRSector.R →
    opAntiComm (G 0) (G 0) =
      (2 : ℂ) • (L 0 - (((centralCharge : ℂ) / 24) • (1 : Endomorphism H)))

/-- `(2,2)` superspace derivative package. -/
structure Superspace22Operators (S : Type*) where
  DPlus : S → S
  DMinus : S → S
  DBarPlus : S → S
  DBarMinus : S → S

/-- Chiral-superfield constraint in `(2,2)` superspace. -/
structure ChiralSuperfield {S : Type*} [Zero S] (ops : Superspace22Operators S) (Z : S) : Prop where
  dbarPlus_zero : ops.DBarPlus Z = 0
  dbarMinus_zero : ops.DBarMinus Z = 0

/-- Anti-chiral-superfield constraint in `(2,2)` superspace. -/
structure AntiChiralSuperfield {S : Type*} [Zero S] (ops : Superspace22Operators S) (Z : S) : Prop where
  dPlus_zero : ops.DPlus Z = 0
  dMinus_zero : ops.DMinus Z = 0

/-- Data describing reduction of `(2,2)` chiral superspace expressions to
`(1,1)` form, including the derivative-identification law. -/
structure Superspace22ReductionData (S22 S11 : Type*) [Zero S22] where
  ops22 : Superspace22Operators S22
  to11 : S22 → S11
  DTheta11 : S11 → S11
  DThetaBar11 : S11 → S11
  pullbackDMinus : S22 → S11
  pullbackDBarPlus : S22 → S11
  /-- Chiral `(2,2)` data maps to the corresponding `(1,1)` superderivatives. -/
  chiralTo11Reduction : ∀ Z : S22, ChiralSuperfield ops22 Z →
    DThetaBar11 (to11 Z) = pullbackDMinus Z ∧
      DTheta11 (to11 Z) = pullbackDBarPlus Z

/-- Holomorphic ${\cal N}=2$ superconformal mode data. -/
structure N2SuperconformalData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  L : ℚ → Endomorphism H
  Gplus : ℚ → Endomorphism H
  Gminus : ℚ → Endomorphism H
  J : ℚ → Endomorphism H
  centralCharge : CentralCharge
  sector : NSRSector
  /-- `[L_n,G^+_r] = (n/2-r)G^+_{n+r}`. -/
  LGplusModeCommutator : ∀ n : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (L n) (Gplus r) =
      (((n : ℂ) / 2) - (r : ℂ)) • Gplus (n + r)
  /-- `[L_n,G^-_r] = (n/2-r)G^-_{n+r}`. -/
  LGminusModeCommutator : ∀ n : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (L n) (Gminus r) =
      (((n : ℂ) / 2) - (r : ℂ)) • Gminus (n + r)
  /-- `[L_m,J_n] = -n J_{m+n}`. -/
  LJModeCommutator : ∀ m n : ℤ,
    opComm (L m) (J n) = (-(n : ℂ)) • J (m + n)
  /-- Mixed supercurrent anticommutator. -/
  GplusGminusAnticommutator : ∀ r s : ℚ,
    sectorCompatible sector r → sectorCompatible sector s →
    opAntiComm (Gplus r) (Gminus s) =
      (2 : ℂ) • L (r + s) +
        ((r : ℂ) - (s : ℂ)) • J (r + s) +
        ((((centralCharge : ℂ) / 3) * ((r : ℂ) ^ (2 : ℕ) - (1 / 4 : ℂ))) *
          kroneckerDelta r (-s))
          • (1 : Endomorphism H)
  /-- Equal-charge `G^+` anticommutator vanishes. -/
  GplusGplusAnticommutator : ∀ r s : ℚ,
    sectorCompatible sector r → sectorCompatible sector s →
    opAntiComm (Gplus r) (Gplus s) = 0
  /-- Equal-charge `G^-` anticommutator vanishes. -/
  GminusGminusAnticommutator : ∀ r s : ℚ,
    sectorCompatible sector r → sectorCompatible sector s →
    opAntiComm (Gminus r) (Gminus s) = 0
  /-- `[J_n,G^+_r] = G^+_{n+r}`. -/
  JGplusModeCommutator : ∀ n : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (J n) (Gplus r) = Gplus (n + r)
  /-- `[J_n,G^-_r] = -G^-_{n+r}`. -/
  JGminusModeCommutator : ∀ n : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (J n) (Gminus r) = -Gminus (n + r)
  /-- `U(1)_R` current algebra central term. -/
  JJModeCommutator : ∀ m n : ℤ,
    opComm (J m) (J n) =
      (((centralCharge : ℂ) / 3) * (m : ℂ) * kroneckerDelta m (-n))
        • (1 : Endomorphism H)

/-- Data for ${\cal N}=2$ spectral-flow automorphism. -/
structure N2SpectralFlowData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  base : N2SuperconformalData H
  eta : ℚ
  Lflow : ℚ → Endomorphism H
  GplusFlow : ℚ → Endomorphism H
  GminusFlow : ℚ → Endomorphism H
  Jflow : ℚ → Endomorphism H
  /-- Integer and half-integer spectral flows preserve the NS/R lattice. -/
  eta_integral_or_half : isIntegerMode eta ∨ isHalfIntegerMode eta
  /-- Spectral-flow transformation of `L_n`. -/
  Lflow_formula : ∀ n : ℤ,
    Lflow n = base.L n +
      (eta : ℂ) • base.J n +
        (((eta : ℂ) ^ (2 : ℕ)) * base.centralCharge / 6 * kroneckerDelta n 0)
          • (1 : Endomorphism H)
  /-- Spectral-flow shift of `G^+_r`. -/
  GplusFlow_formula : ∀ r : ℚ, GplusFlow r = base.Gplus (r + eta)
  /-- Spectral-flow shift of `G^-_r`. -/
  GminusFlow_formula : ∀ r : ℚ, GminusFlow r = base.Gminus (r - eta)
  /-- Spectral-flow transformation of `J_n`. -/
  Jflow_formula : ∀ n : ℤ,
    Jflow n = base.J n +
      (((eta : ℂ) * base.centralCharge / 3) * kroneckerDelta n 0)
        • (1 : Endomorphism H)

/-- Small ${\cal N}=4$ SCA mode package used in this abstraction layer. -/
structure SmallN4SuperconformalData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  level : ℕ
  L : ℚ → Endomorphism H
  J3 : ℚ → Endomorphism H
  Jplus : ℚ → Endomorphism H
  Jminus : ℚ → Endomorphism H
  Gplus : ℚ → Endomorphism H
  Gminus : ℚ → Endomorphism H
  centralCharge : CentralCharge
  sector : NSRSector
  /-- Small `${\cal N}=4` level/central-charge relation `c = 6k`. -/
  centralCharge_eq_level : (centralCharge : ℂ) = (6 : ℂ) * level
  /-- Cartan current algebra central term. -/
  J3J3ModeCommutator : ∀ m n : ℤ,
    opComm (J3 m) (J3 n) =
      (((level : ℂ) / 2) * (m : ℂ) * kroneckerDelta m (-n))
        • (1 : Endomorphism H)
  /-- `[J^3_m,J^+_n] = J^+_{m+n}`. -/
  J3JplusModeCommutator : ∀ m n : ℤ,
    opComm (J3 m) (Jplus n) = Jplus (m + n)
  /-- `[J^3_m,J^-_n] = -J^-_{m+n}`. -/
  J3JminusModeCommutator : ∀ m n : ℤ,
    opComm (J3 m) (Jminus n) = -Jminus (m + n)
  /-- Raising/lowering current algebra relation. -/
  JplusJminusModeCommutator : ∀ m n : ℤ,
    opComm (Jplus m) (Jminus n) =
      (2 : ℂ) • J3 (m + n) +
        (((level : ℂ) * (m : ℂ)) * kroneckerDelta m (-n))
          • (1 : Endomorphism H)
  /-- `J^3` charge of `G^+`. -/
  J3GplusModeCommutator : ∀ m : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (J3 m) (Gplus r) = (1 / 2 : ℂ) • Gplus (m + r)
  /-- `J^3` charge of `G^-`. -/
  J3GminusModeCommutator : ∀ m : ℤ, ∀ r : ℚ, sectorCompatible sector r →
    opComm (J3 m) (Gminus r) = (-(1 / 2 : ℂ)) • Gminus (m + r)

/-- Data for small ${\cal N}=4$ spectral-flow inner automorphism. -/
structure SmallN4SpectralFlowData (H : Type*) [AddCommGroup H] [Module ℂ H] where
  base : SmallN4SuperconformalData H
  eta : ℚ
  J3flow : ℚ → Endomorphism H
  JplusFlow : ℚ → Endomorphism H
  JminusFlow : ℚ → Endomorphism H
  Lflow : ℚ → Endomorphism H
  GplusFlow : ℚ → Endomorphism H
  GminusFlow : ℚ → Endomorphism H
  /-- Small `${\cal N}=4` spectral flow is indexed by `η ∈ (1/2)ℤ`. -/
  eta_half_integer : isHalfIntegerLattice eta
  /-- Spectral-flow transformation of `J^3_n`. -/
  J3flow_formula : ∀ n : ℤ,
    J3flow n = base.J3 n +
      (((eta : ℂ) * (base.level : ℂ)) * kroneckerDelta n 0)
        • (1 : Endomorphism H)
  /-- Spectral-flow shift of `J^+`. -/
  JplusFlow_formula : ∀ n : ℚ, JplusFlow n = base.Jplus (n + 2 * eta)
  /-- Spectral-flow shift of `J^-`. -/
  JminusFlow_formula : ∀ n : ℚ, JminusFlow n = base.Jminus (n - 2 * eta)
  /-- Spectral-flow transformation of `L_n`. -/
  Lflow_formula : ∀ n : ℤ,
    Lflow n = base.L n +
      (2 * (eta : ℂ)) • base.J3 n +
      (((eta : ℂ) ^ (2 : ℕ) * (base.level : ℂ)) * kroneckerDelta n 0)
        • (1 : Endomorphism H)
  /-- Spectral-flow shift of `G^+_r`. -/
  GplusFlow_formula : ∀ r : ℚ, GplusFlow r = base.Gplus (r + eta)
  /-- Spectral-flow shift of `G^-_r`. -/
  GminusFlow_formula : ∀ r : ℚ, GminusFlow r = base.Gminus (r - eta)

end PhysicsLogic.QFT.CFT.TwoDimensional
