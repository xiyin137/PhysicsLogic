import PhysicsLogic.Assumptions
import PhysicsLogic.PaperLogic
import PhysicsLogic.Philosophy.Relations
import PhysicsLogic.QFT.EFT
import PhysicsLogic.QFT.GaugeTheory.QCD
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Standard Model Data

This module is the first concrete Standard Model slice in `PhysicsLogic`.
It does not claim to formalize the full Lagrangian.  It does formalize the
minimal one-generation left-Weyl hypercharge assignment and checks the standard
gauge and mixed anomaly cancellation sums by computation.
-/

set_option autoImplicit false

namespace PhysicsLogic.ParticlePhysics.StandardModel

open PhysicsLogic.PaperLogic

/-- Gauge factors of the Standard Model, represented by faithful matrix/phase
models supplied by an instance.  The fields state the mathematical role of the
factors rather than treating `SU(3)`, `SU(2)`, and `U(1)` as labels. -/
structure StandardModelGaugeGroup where
  SU3 : Type*
  SU2 : Type*
  U1 : Type*
  [groupSU3 : Group SU3]
  [groupSU2 : Group SU2]
  [groupU1 : Group U1]
  colorMatrix : SU3 → Matrix (Fin 3) (Fin 3) ℂ
  weakMatrix : SU2 → Matrix (Fin 2) (Fin 2) ℂ
  hyperchargePhase : U1 → ℂ
  color_one : colorMatrix 1 = 1
  color_mul : ∀ g h, colorMatrix (g * h) = colorMatrix g * colorMatrix h
  color_unitary : ∀ g, star (colorMatrix g) * colorMatrix g = 1
  color_det_one : ∀ g, Matrix.det (colorMatrix g) = 1
  weak_one : weakMatrix 1 = 1
  weak_mul : ∀ g h, weakMatrix (g * h) = weakMatrix g * weakMatrix h
  weak_unitary : ∀ g, star (weakMatrix g) * weakMatrix g = 1
  weak_det_one : ∀ g, Matrix.det (weakMatrix g) = 1
  phase_one : hyperchargePhase 1 = 1
  phase_mul : ∀ g h, hyperchargePhase (g * h) = hyperchargePhase g * hyperchargePhase h
  phase_unit_norm : ∀ g, ‖hyperchargePhase g‖ = 1
  support : SupportId

attribute [instance] StandardModelGaugeGroup.groupSU3
attribute [instance] StandardModelGaugeGroup.groupSU2
attribute [instance] StandardModelGaugeGroup.groupU1

/-- Carrier of the product gauge group `SU(3) × SU(2) × U(1)`. -/
abbrev StandardModelGaugeGroup.Carrier (G : StandardModelGaugeGroup) :=
  G.SU3 × G.SU2 × G.U1

/-- Color representation carried by a left-Weyl multiplet. -/
inductive ColorRep where
  | singlet
  | triplet
  | antiTriplet
deriving DecidableEq, Repr

/-- Weak-isospin representation carried by a left-Weyl multiplet. -/
inductive WeakRep where
  | singlet
  | doublet
deriving DecidableEq, Repr

/-- Hypercharge is rational in the minimal Standard Model normalization. -/
abbrev Hypercharge := ℚ

/-- A left-Weyl fermion multiplet, counted with its gauge multiplicities. -/
structure LeftWeylMultiplet where
  name : String
  color : ColorRep
  weak : WeakRep
  hypercharge : Hypercharge
  colorMultiplicity : ℕ
  weakMultiplicity : ℕ
  colorMultiplicity_correct :
    colorMultiplicity =
      match color with
      | .singlet => 1
      | .triplet => 3
      | .antiTriplet => 3
  weakMultiplicity_correct :
    weakMultiplicity =
      match weak with
      | .singlet => 1
      | .doublet => 2

/-- Minimal one-generation hypercharge assignment written entirely in
left-Weyl fields: `uRConj`, `dRConj`, and `eRConj` are the conjugate
left-Weyl fields associated with the usual right-handed particles. -/
structure OneGenerationHypercharges where
  qL : Hypercharge
  uRConj : Hypercharge
  dRConj : Hypercharge
  lL : Hypercharge
  eRConj : Hypercharge

def minimalHypercharges : OneGenerationHypercharges where
  qL := 1 / 6
  uRConj := -2 / 3
  dRConj := 1 / 3
  lL := -1 / 2
  eRConj := 1

def qLMultiplet : LeftWeylMultiplet where
  name := "Q_L"
  color := .triplet
  weak := .doublet
  hypercharge := minimalHypercharges.qL
  colorMultiplicity := 3
  weakMultiplicity := 2
  colorMultiplicity_correct := rfl
  weakMultiplicity_correct := rfl

def uRConjMultiplet : LeftWeylMultiplet where
  name := "u_R^c"
  color := .antiTriplet
  weak := .singlet
  hypercharge := minimalHypercharges.uRConj
  colorMultiplicity := 3
  weakMultiplicity := 1
  colorMultiplicity_correct := rfl
  weakMultiplicity_correct := rfl

def dRConjMultiplet : LeftWeylMultiplet where
  name := "d_R^c"
  color := .antiTriplet
  weak := .singlet
  hypercharge := minimalHypercharges.dRConj
  colorMultiplicity := 3
  weakMultiplicity := 1
  colorMultiplicity_correct := rfl
  weakMultiplicity_correct := rfl

def lLMultiplet : LeftWeylMultiplet where
  name := "L_L"
  color := .singlet
  weak := .doublet
  hypercharge := minimalHypercharges.lL
  colorMultiplicity := 1
  weakMultiplicity := 2
  colorMultiplicity_correct := rfl
  weakMultiplicity_correct := rfl

def eRConjMultiplet : LeftWeylMultiplet where
  name := "e_R^c"
  color := .singlet
  weak := .singlet
  hypercharge := minimalHypercharges.eRConj
  colorMultiplicity := 1
  weakMultiplicity := 1
  colorMultiplicity_correct := rfl
  weakMultiplicity_correct := rfl

def oneGenerationMultiplets : List LeftWeylMultiplet :=
  [qLMultiplet, uRConjMultiplet, dRConjMultiplet, lLMultiplet, eRConjMultiplet]

/-- Sum a one-multiplet anomaly contribution over a finite fermion list. -/
def anomalyContributionSum (contribution : LeftWeylMultiplet → Hypercharge)
    (multiplets : List LeftWeylMultiplet) : Hypercharge :=
  (multiplets.map contribution).sum

/-- `SU(3)^2 U(1)_Y` contribution of one left-Weyl multiplet, with the common
Dynkin-index normalization suppressed.  Only color triplets contribute; the
weak multiplicity counts how many such Weyl fields occur. -/
def su3SquaredU1AnomalyContribution (multiplet : LeftWeylMultiplet) : Hypercharge :=
  match multiplet.color with
  | .singlet => 0
  | .triplet => multiplet.weakMultiplicity * multiplet.hypercharge
  | .antiTriplet => multiplet.weakMultiplicity * multiplet.hypercharge

/-- `SU(2)^2 U(1)_Y` contribution of one left-Weyl multiplet.  Only weak
doublets contribute; color multiplicity counts the copies. -/
def su2SquaredU1AnomalyContribution (multiplet : LeftWeylMultiplet) : Hypercharge :=
  match multiplet.weak with
  | .singlet => 0
  | .doublet => multiplet.colorMultiplicity * multiplet.hypercharge

/-- Mixed gravitational-`U(1)_Y` contribution of one left-Weyl multiplet. -/
def gravitationalU1AnomalyContribution (multiplet : LeftWeylMultiplet) : Hypercharge :=
  multiplet.colorMultiplicity * multiplet.weakMultiplicity * multiplet.hypercharge

/-- Cubic `U(1)_Y^3` contribution of one left-Weyl multiplet. -/
def u1CubedAnomalyContribution (multiplet : LeftWeylMultiplet) : Hypercharge :=
  multiplet.colorMultiplicity * multiplet.weakMultiplicity *
    multiplet.hypercharge ^ (3 : ℕ)

/-- `SU(3)^2 U(1)_Y` anomaly coefficient for a finite left-Weyl spectrum. -/
def su3SquaredU1Anomaly (multiplets : List LeftWeylMultiplet) : Hypercharge :=
  anomalyContributionSum su3SquaredU1AnomalyContribution multiplets

/-- `SU(2)^2 U(1)_Y` anomaly coefficient for a finite left-Weyl spectrum. -/
def su2SquaredU1Anomaly (multiplets : List LeftWeylMultiplet) : Hypercharge :=
  anomalyContributionSum su2SquaredU1AnomalyContribution multiplets

/-- Mixed gravitational-`U(1)_Y` anomaly coefficient for a finite
left-Weyl spectrum. -/
def gravitationalU1Anomaly (multiplets : List LeftWeylMultiplet) : Hypercharge :=
  anomalyContributionSum gravitationalU1AnomalyContribution multiplets

/-- Cubic `U(1)_Y^3` anomaly coefficient for a finite left-Weyl spectrum. -/
def u1CubedAnomaly (multiplets : List LeftWeylMultiplet) : Hypercharge :=
  anomalyContributionSum u1CubedAnomalyContribution multiplets

theorem minimal_su3SquaredU1Anomaly_cancel :
    su3SquaredU1Anomaly oneGenerationMultiplets = 0 := by
  calc
    su3SquaredU1Anomaly oneGenerationMultiplets =
        2 * (1 / 6 : ℚ) + 1 * (-2 / 3 : ℚ) + 1 * (1 / 3 : ℚ) + 0 + 0 := by
      norm_num [su3SquaredU1Anomaly, anomalyContributionSum,
        su3SquaredU1AnomalyContribution, oneGenerationMultiplets, qLMultiplet,
        uRConjMultiplet, dRConjMultiplet, lLMultiplet, eRConjMultiplet,
        minimalHypercharges]
    _ = 0 := by norm_num

theorem minimal_su2SquaredU1Anomaly_cancel :
    su2SquaredU1Anomaly oneGenerationMultiplets = 0 := by
  calc
    su2SquaredU1Anomaly oneGenerationMultiplets =
        3 * (1 / 6 : ℚ) + 0 + 0 + 1 * (-1 / 2 : ℚ) + 0 := by
      norm_num [su2SquaredU1Anomaly, anomalyContributionSum,
        su2SquaredU1AnomalyContribution, oneGenerationMultiplets, qLMultiplet,
        uRConjMultiplet, dRConjMultiplet, lLMultiplet, eRConjMultiplet,
        minimalHypercharges]
    _ = 0 := by norm_num

theorem minimal_gravitationalU1Anomaly_cancel :
    gravitationalU1Anomaly oneGenerationMultiplets = 0 := by
  calc
    gravitationalU1Anomaly oneGenerationMultiplets =
        3 * 2 * (1 / 6 : ℚ) + 3 * 1 * (-2 / 3 : ℚ) +
          3 * 1 * (1 / 3 : ℚ) + 1 * 2 * (-1 / 2 : ℚ) + 1 * 1 * (1 : ℚ) := by
      simp [gravitationalU1Anomaly, anomalyContributionSum,
        gravitationalU1AnomalyContribution, oneGenerationMultiplets, qLMultiplet,
        uRConjMultiplet, dRConjMultiplet, lLMultiplet, eRConjMultiplet,
        minimalHypercharges]
      ring_nf
    _ = 0 := by norm_num

theorem minimal_u1CubedAnomaly_cancel :
    u1CubedAnomaly oneGenerationMultiplets = 0 := by
  calc
    u1CubedAnomaly oneGenerationMultiplets =
        3 * 2 * (1 / 6 : ℚ) ^ (3 : ℕ) +
          3 * 1 * (-2 / 3 : ℚ) ^ (3 : ℕ) +
          3 * 1 * (1 / 3 : ℚ) ^ (3 : ℕ) +
          1 * 2 * (-1 / 2 : ℚ) ^ (3 : ℕ) +
          1 * 1 * (1 : ℚ) ^ (3 : ℕ) := by
      simp [u1CubedAnomaly, anomalyContributionSum,
        u1CubedAnomalyContribution, oneGenerationMultiplets, qLMultiplet,
        uRConjMultiplet, dRConjMultiplet, lLMultiplet, eRConjMultiplet,
        minimalHypercharges]
      ring_nf
    _ = 0 := by norm_num

/-- Minimal Standard Model fermion content, at the level of one-generation
hypercharge assignments replicated over three generations. -/
structure MinimalFermionContent where
  generations : ℕ
  generations_eq_three : generations = 3
  oneGeneration : List LeftWeylMultiplet
  oneGeneration_eq_minimal : oneGeneration = oneGenerationMultiplets
  hypercharges : OneGenerationHypercharges
  hypercharges_eq_minimal : hypercharges = minimalHypercharges
  su3_anomaly_cancel : su3SquaredU1Anomaly oneGeneration = 0
  su2_anomaly_cancel : su2SquaredU1Anomaly oneGeneration = 0
  gravitational_anomaly_cancel : gravitationalU1Anomaly oneGeneration = 0
  u1_cubed_anomaly_cancel : u1CubedAnomaly oneGeneration = 0

def minimalFermionContent : MinimalFermionContent where
  generations := 3
  generations_eq_three := rfl
  oneGeneration := oneGenerationMultiplets
  oneGeneration_eq_minimal := rfl
  hypercharges := minimalHypercharges
  hypercharges_eq_minimal := rfl
  su3_anomaly_cancel := minimal_su3SquaredU1Anomaly_cancel
  su2_anomaly_cancel := minimal_su2SquaredU1Anomaly_cancel
  gravitational_anomaly_cancel := minimal_gravitationalU1Anomaly_cancel
  u1_cubed_anomaly_cancel := minimal_u1CubedAnomaly_cancel

/-- Hypercharge sum of the up-type Yukawa monomial `q_L H u^c`. -/
def upYukawaHyperchargeSum (Y : OneGenerationHypercharges)
    (higgsY : Hypercharge) : Hypercharge :=
  Y.qL + higgsY + Y.uRConj

/-- Hypercharge sum of the down-type Yukawa monomial `q_L H† d^c`. -/
def downYukawaHyperchargeSum (Y : OneGenerationHypercharges)
    (higgsY : Hypercharge) : Hypercharge :=
  Y.qL - higgsY + Y.dRConj

/-- Hypercharge sum of the charged-lepton Yukawa monomial `l_L H† e^c`. -/
def chargedLeptonYukawaHyperchargeSum (Y : OneGenerationHypercharges)
    (higgsY : Hypercharge) : Hypercharge :=
  Y.lL - higgsY + Y.eRConj

/-- Higgs-sector hypercharge forced by neutrality of the up-type Yukawa
monomial in the left-Weyl convention. -/
def higgsHypercharge (Y : OneGenerationHypercharges) : Hypercharge :=
  -(Y.qL + Y.uRConj)

theorem minimal_higgsHypercharge_eq_half :
    higgsHypercharge minimalHypercharges = 1 / 2 := by
  calc
    higgsHypercharge minimalHypercharges =
        -((1 / 6 : ℚ) + (-2 / 3 : ℚ)) := by
      norm_num [higgsHypercharge, minimalHypercharges]
    _ = 1 / 2 := by norm_num

theorem minimal_upYukawaHyperchargeSum_cancel :
    upYukawaHyperchargeSum minimalHypercharges
      (higgsHypercharge minimalHypercharges) = 0 := by
  calc
    upYukawaHyperchargeSum minimalHypercharges
        (higgsHypercharge minimalHypercharges) =
        (1 / 6 : ℚ) + (1 / 2 : ℚ) + (-2 / 3 : ℚ) := by
      norm_num [upYukawaHyperchargeSum, higgsHypercharge, minimalHypercharges]
    _ = 0 := by norm_num

theorem minimal_downYukawaHyperchargeSum_cancel :
    downYukawaHyperchargeSum minimalHypercharges
      (higgsHypercharge minimalHypercharges) = 0 := by
  calc
    downYukawaHyperchargeSum minimalHypercharges
        (higgsHypercharge minimalHypercharges) =
        (1 / 6 : ℚ) - (1 / 2 : ℚ) + (1 / 3 : ℚ) := by
      norm_num [downYukawaHyperchargeSum, higgsHypercharge, minimalHypercharges]
    _ = 0 := by norm_num

theorem minimal_chargedLeptonYukawaHyperchargeSum_cancel :
    chargedLeptonYukawaHyperchargeSum minimalHypercharges
      (higgsHypercharge minimalHypercharges) = 0 := by
  calc
    chargedLeptonYukawaHyperchargeSum minimalHypercharges
        (higgsHypercharge minimalHypercharges) =
        (-1 / 2 : ℚ) - (1 / 2 : ℚ) + (1 : ℚ) := by
      norm_num [chargedLeptonYukawaHyperchargeSum, higgsHypercharge,
        minimalHypercharges]
    _ = 0 := by norm_num

/-- First typed Standard Model slice: gauge group interface, fermion
hypercharges, Higgs hypercharge, and anomaly-cancellation data. -/
structure StandardModelSlice where
  gaugeGroup : StandardModelGaugeGroup
  fermions : MinimalFermionContent
  higgsY : Hypercharge
  higgsY_eq_standard : higgsY = higgsHypercharge fermions.hypercharges
  gaugeSupport : SupportId
  fermionSupport : SupportId
  anomalySupport : SupportId

/-- Classical field configuration for a Standard Model slice on a chosen
spacetime carrier.  The gauge potentials are connection coefficients in the
fundamental matrix representations selected by `StandardModelGaugeGroup`. -/
structure StandardModelFieldConfiguration (G : StandardModelGaugeGroup)
    (SpaceTime : Type*) (d : ℕ) where
  fermionField : LeftWeylMultiplet -> SpaceTime -> ℂ
  higgsField : SpaceTime -> Fin 2 -> ℂ
  colorGaugePotential : SpaceTime -> Fin d -> Matrix (Fin 3) (Fin 3) ℂ
  weakGaugePotential : SpaceTime -> Fin d -> Matrix (Fin 2) (Fin 2) ℂ
  hyperchargeGaugePotential : SpaceTime -> Fin d -> ℝ

/-- Standard Model coupling constants in one-generation notation.  Positivity
is imposed for gauge couplings and the Higgs quartic coupling; Yukawa couplings
are complex parameters. -/
structure StandardModelCouplings where
  g3 : ℝ
  g2 : ℝ
  g1 : ℝ
  g3_pos : g3 > 0
  g2_pos : g2 > 0
  g1_pos : g1 > 0
  yu : ℂ
  yd : ℂ
  ye : ℂ
  higgsMassSq : ℝ
  higgsQuartic : ℝ
  higgsQuartic_pos : higgsQuartic > 0

/-- Named term roles in the bare Standard Model Lagrangian density.  The
`counterterm` case is deliberately one case in the same term-kind type, not a
separate ontological category. -/
inductive StandardModelBareTermKind where
  | gaugeKinetic
  | fermionKinetic
  | higgsKinetic
  | yukawa
  | higgsPotential
  | gaugeFixing
  | ghost
  | counterterm
deriving DecidableEq, Repr

def allStandardModelBareTermKinds : List StandardModelBareTermKind :=
  [ .gaugeKinetic,
    .fermionKinetic,
    .higgsKinetic,
    .yukawa,
    .higgsPotential,
    .gaugeFixing,
    .ghost,
    .counterterm ]

theorem counterterm_mem_allStandardModelBareTermKinds :
    StandardModelBareTermKind.counterterm ∈ allStandardModelBareTermKinds := by
  simp [allStandardModelBareTermKinds]

/-- Bare Standard Model Lagrangian-density presentation.  Counterterms, gauge
fixing, and ghost terms are not philosophically separate objects: they are
terms in the bare Lagrangian used with the chosen regulator and gauge fixing. -/
structure StandardModelBareLagrangianDensity
    (G : StandardModelGaugeGroup) (SpaceTime : Type*) (d : ℕ) where
  couplings : StandardModelCouplings
  fieldConfiguration : Type*
  fieldConfigurationModel :
    fieldConfiguration -> StandardModelFieldConfiguration G SpaceTime d
  gaugeKineticTerm : fieldConfiguration -> SpaceTime -> ℂ
  fermionKineticTerm : fieldConfiguration -> SpaceTime -> ℂ
  higgsKineticTerm : fieldConfiguration -> SpaceTime -> ℂ
  yukawaTerm : fieldConfiguration -> SpaceTime -> ℂ
  higgsPotentialTerm : fieldConfiguration -> SpaceTime -> ℂ
  gaugeFixingTerm : fieldConfiguration -> SpaceTime -> ℂ
  ghostTerm : fieldConfiguration -> SpaceTime -> ℂ
  countertermContribution : fieldConfiguration -> SpaceTime -> ℂ
  density : fieldConfiguration -> SpaceTime -> ℂ
  density_eq_sum :
    ∀ Φ x,
        density Φ x =
          gaugeKineticTerm Φ x +
          fermionKineticTerm Φ x +
          higgsKineticTerm Φ x +
          yukawaTerm Φ x +
          higgsPotentialTerm Φ x +
          gaugeFixingTerm Φ x +
          ghostTerm Φ x +
          countertermContribution Φ x
  regulatorSupport : SupportId
  gaugeFixingSupport : SupportId
  brstSupport : SupportId

def StandardModelBareLagrangianDensity.classicalGaugeInvariantDensity
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d)
    (Φ : lagrangian.fieldConfiguration) (x : SpaceTime) : ℂ :=
  lagrangian.gaugeKineticTerm Φ x +
    lagrangian.fermionKineticTerm Φ x +
    lagrangian.higgsKineticTerm Φ x +
    lagrangian.yukawaTerm Φ x +
    lagrangian.higgsPotentialTerm Φ x

def StandardModelBareLagrangianDensity.unfixedDensity
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d)
    (Φ : lagrangian.fieldConfiguration) (x : SpaceTime) : ℂ :=
  lagrangian.classicalGaugeInvariantDensity Φ x +
    lagrangian.countertermContribution Φ x

def StandardModelBareLagrangianDensity.termFunctional
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d)
    (kind : StandardModelBareTermKind) :
    lagrangian.fieldConfiguration -> SpaceTime -> ℂ :=
  match kind with
  | .gaugeKinetic => lagrangian.gaugeKineticTerm
  | .fermionKinetic => lagrangian.fermionKineticTerm
  | .higgsKinetic => lagrangian.higgsKineticTerm
  | .yukawa => lagrangian.yukawaTerm
  | .higgsPotential => lagrangian.higgsPotentialTerm
  | .gaugeFixing => lagrangian.gaugeFixingTerm
  | .ghost => lagrangian.ghostTerm
  | .counterterm => lagrangian.countertermContribution

theorem StandardModelBareLagrangianDensity.counterterms_are_terms
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d)
    (Φ : lagrangian.fieldConfiguration) (x : SpaceTime) :
    lagrangian.density Φ x =
      lagrangian.gaugeKineticTerm Φ x +
      lagrangian.fermionKineticTerm Φ x +
        lagrangian.higgsKineticTerm Φ x +
        lagrangian.yukawaTerm Φ x +
        lagrangian.higgsPotentialTerm Φ x +
        lagrangian.gaugeFixingTerm Φ x +
      lagrangian.ghostTerm Φ x +
      lagrangian.countertermContribution Φ x :=
  lagrangian.density_eq_sum Φ x

theorem StandardModelBareLagrangianDensity.counterterm_is_termFunctional
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) :
    lagrangian.termFunctional .counterterm =
      lagrangian.countertermContribution :=
  rfl

/-- Gauge action of `SU(3) × SU(2) × U(1)` on the selected Standard Model field
configuration space.  The gauge-fixed terms need not be gauge invariant; the
unfixed density, including symmetry-compatible counterterm contribution, is. -/
structure StandardModelGaugeAction
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  action :
    PhysicsLogic.Philosophy.GaugeAction
      (StandardModelGaugeGroup.Carrier G) lagrangian.fieldConfiguration
  fieldModelTransforms :
    StandardModelGaugeGroup.Carrier G ->
      lagrangian.fieldConfiguration ->
        StandardModelFieldConfiguration G SpaceTime d
  fieldModelTransforms_eq :
    ∀ g Φ,
      fieldModelTransforms g Φ =
        lagrangian.fieldConfigurationModel (action.act g Φ)
  unfixedDensity_gaugeInvariant :
    ∀ g Φ x,
      lagrangian.unfixedDensity (action.act g Φ) x =
        lagrangian.unfixedDensity Φ x

theorem StandardModelGaugeAction.samePhysicalState
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (gauge : StandardModelGaugeAction lagrangian)
    (Φ : lagrangian.fieldConfiguration)
    (g : StandardModelGaugeGroup.Carrier G) :
    (Quotient.mk (PhysicsLogic.Philosophy.gaugeSetoid gauge.action)
        (gauge.action.act g Φ) :
      PhysicsLogic.Philosophy.PhysicalState gauge.action) =
      Quotient.mk (PhysicsLogic.Philosophy.gaugeSetoid gauge.action) Φ :=
  PhysicsLogic.Philosophy.physicalState_gaugeInvariant gauge.action Φ g

/-- BRST-level presentation of the same bare Lagrangian.  The structure is
intentionally abstract about the functional realization, but it forces the
logical decomposition: gauge fixing and ghosts are a BRST-exact contribution,
while counterterms remain ordinary bare-action terms. -/
structure StandardModelBRSTStructure
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  Functional : Type*
  [functionalAddCommMonoid : AddCommMonoid Functional]
  densityFunctional :
    (lagrangian.fieldConfiguration -> SpaceTime -> ℂ) -> Functional
  brst : Functional -> Functional
  zeroFunctional : Functional
  brst_nilpotent : ∀ F, brst (brst F) = zeroFunctional
  classicalAction : Functional
  countertermAction : Functional
  gaugeFixingFermion : Functional
  gaugeFixingAndGhostAction : Functional
  bareAction : Functional
  classicalAction_eq_density :
    classicalAction =
      densityFunctional lagrangian.classicalGaugeInvariantDensity
  countertermAction_eq_density :
    countertermAction =
      densityFunctional lagrangian.countertermContribution
  gaugeFixingAndGhostAction_eq_brst :
    gaugeFixingAndGhostAction = brst gaugeFixingFermion
  bareAction_eq_sum :
    bareAction = classicalAction + countertermAction + gaugeFixingAndGhostAction
  brstInvariantBareAction : brst bareAction = zeroFunctional
  support : SupportId

attribute [instance] StandardModelBRSTStructure.functionalAddCommMonoid

theorem StandardModelBRSTStructure.brst_squared_zero_on_gaugeFixingFermion
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (brstData : StandardModelBRSTStructure lagrangian) :
    brstData.brst (brstData.brst brstData.gaugeFixingFermion) =
      brstData.zeroFunctional :=
  brstData.brst_nilpotent brstData.gaugeFixingFermion

/-- Regularized path-integral presentation of the Standard Model.  The measure
and spacetime integral remain interface data, but the path integral is explicitly
defined from the regularized measure and the bare Lagrangian density. -/
structure StandardModelRegularizedPathIntegral
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  Regulator : Type*
  regulator : Regulator
  spacetimeIntegral : (SpaceTime -> ℂ) -> ℂ
  bareActionFunctional :
    Regulator -> lagrangian.fieldConfiguration -> ℂ
  bareAction_eq_spacetimeIntegral :
    ∀ regulator Φ,
      bareActionFunctional regulator Φ =
        spacetimeIntegral (fun x => lagrangian.density Φ x)
  weightedIntegral :
    Regulator -> (lagrangian.fieldConfiguration -> ℂ) -> ℂ
  BareOperator : Type*
  bareInsertion : BareOperator -> lagrangian.fieldConfiguration -> ℂ
  correlation : Regulator -> BareOperator -> ℂ
  correlation_eq_weightedIntegral :
    ∀ regulator operator,
      correlation regulator operator =
        weightedIntegral regulator (bareInsertion operator)
  regulatorSupport : SupportId
  measureSupport : SupportId

structure StandardModelPhysicalCouplingDefinition
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (pathIntegral : StandardModelRegularizedPathIntegral lagrangian) where
  BareCoupling : Type*
  PhysicalCoupling : Type*
  ScaleParameter : Type*
  scale : ScaleParameter
  bareCouplingAtRegulator : pathIntegral.Regulator -> BareCoupling
  physicalCoupling : PhysicalCoupling
  relation :
    pathIntegral.Regulator -> BareCoupling -> PhysicalCoupling -> Prop
  relation_holds :
    ∀ regulator,
      relation regulator (bareCouplingAtRegulator regulator) physicalCoupling
  prescriptionSupport : SupportId

theorem StandardModelPhysicalCouplingDefinition.defined_by_relation
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    {pathIntegral : StandardModelRegularizedPathIntegral lagrangian}
    (definition : StandardModelPhysicalCouplingDefinition pathIntegral)
    (regulator : pathIntegral.Regulator) :
    definition.relation regulator
      (definition.bareCouplingAtRegulator regulator)
      definition.physicalCoupling :=
  definition.relation_holds regulator

structure StandardModelPhysicalOperatorDefinition
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (pathIntegral : StandardModelRegularizedPathIntegral lagrangian) where
  PhysicalOperator : Type*
  selectedBareOperator : pathIntegral.BareOperator
  physicalOperator : PhysicalOperator
  relationToBareInsertion :
    pathIntegral.BareOperator -> PhysicalOperator -> Prop
  relation_holds :
    relationToBareInsertion selectedBareOperator physicalOperator
  normalizationSupport : SupportId

theorem StandardModelPhysicalOperatorDefinition.defined_by_bare_insertion
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    {pathIntegral : StandardModelRegularizedPathIntegral lagrangian}
    (definition : StandardModelPhysicalOperatorDefinition pathIntegral) :
    definition.relationToBareInsertion
      definition.selectedBareOperator definition.physicalOperator :=
  definition.relation_holds

/-- Renormalized Standard Model presentation: physical couplings and physical
operators are definitions relative to bare couplings, bare insertions,
regulator, and normalization scheme. -/
structure StandardModelRenormalizedPresentation
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (pathIntegral : StandardModelRegularizedPathIntegral lagrangian) where
  couplingDefinitions :
    List (StandardModelPhysicalCouplingDefinition pathIntegral)
  operatorDefinitions :
    List (StandardModelPhysicalOperatorDefinition pathIntegral)
  definitionsNonempty :
    couplingDefinitions ≠ [] ∨ operatorDefinitions ≠ []
  schemeSupport : SupportId

/-- Electroweak/Higgs/Yukawa sector as it appears in the perturbative
derivative-expansion presentation of the Standard Model. -/
structure StandardModelElectroweakSubsector
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  derivativeExpansionEFT :
    PhysicsLogic.QFT.EFT.PerturbativeDerivativeEFT
      lagrangian.fieldConfiguration
  frameworkId : FrameworkId
  uvStatus : PhysicsLogic.QFT.UVCompletionStatus
  uvStatus_eq :
    uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.perturbativeDerivativeExpansionOnly
  support : SupportId

/-- QCD as a distinguished Standard Model subsector: asymptotically free and
nonperturbatively defined in its own right, not merely a derivative-expansion
EFT term. -/
structure StandardModelQCDSubsector where
  qcdSector : PhysicsLogic.QFT.GaugeTheory.QCD.QCDSector
  frameworkId : FrameworkId
  uvStatus : PhysicsLogic.QFT.UVCompletionStatus
  uvStatus_eq :
    uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  latticeDefinitionSupport : SupportId
  continuumLimitSupport : SupportId

def StandardModelElectroweakSubsector.toQFTFramework
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (sector : StandardModelElectroweakSubsector lagrangian) :
    PhysicsLogic.QFT.QFTFramework :=
  sector.derivativeExpansionEFT.toQFTFramework sector.frameworkId

def StandardModelQCDSubsector.toQFTFramework
    (sector : StandardModelQCDSubsector) :
    PhysicsLogic.QFT.QFTFramework :=
  sector.qcdSector.toQFTFramework sector.frameworkId

theorem StandardModelElectroweakSubsector.toQFTFramework_uvStatus
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (sector : StandardModelElectroweakSubsector lagrangian) :
    sector.toQFTFramework.uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.perturbativeDerivativeExpansionOnly :=
  rfl

theorem StandardModelQCDSubsector.toQFTFramework_uvStatus
    (sector : StandardModelQCDSubsector) :
    sector.toQFTFramework.uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.asymptoticallyFreeUVCompleteSector :=
  rfl

theorem StandardModelQCDSubsector.not_derivativeEFT
    (sector : StandardModelQCDSubsector) :
    sector.qcdSector.definitionMode ≠
      PhysicsLogic.QFT.QFTDefinitionMode.perturbativeDerivativeEFT :=
  sector.qcdSector.not_perturbativeDerivativeEFT

/-- Composite Standard Model framework: a perturbative electroweak/Higgs/Yukawa
EFT sector together with a QCD subsector whose UV status is different. -/
structure StandardModelCompositeFramework
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  electroweakSubsector : StandardModelElectroweakSubsector lagrangian
  qcdSubsector : StandardModelQCDSubsector
  electroweakAndQCDShareStandardModelGaugeData : SourceClaim
  qcdSectorEmbeddedInStandardModel : SourceClaim
  qcdSectorNotMerelyPerturbativeEFT : SourceClaim
  support : SupportId

def StandardModelCompositeFramework.frameworkViews
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (framework : StandardModelCompositeFramework lagrangian) :
    List PhysicsLogic.QFT.QFTFramework :=
  [framework.electroweakSubsector.toQFTFramework,
    framework.qcdSubsector.toQFTFramework]

theorem StandardModelCompositeFramework.has_distinct_uv_statuses
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (framework : StandardModelCompositeFramework lagrangian) :
    framework.electroweakSubsector.toQFTFramework.uvStatus ≠
      framework.qcdSubsector.toQFTFramework.uvStatus := by
  change
    PhysicsLogic.QFT.UVCompletionStatus.perturbativeDerivativeExpansionOnly ≠
      PhysicsLogic.QFT.UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  decide

structure StandardModelEFTClassification
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    (lagrangian : StandardModelBareLagrangianDensity G SpaceTime d) where
  compositeFramework : StandardModelCompositeFramework lagrangian
  higherDimensionalOperatorsOrganizedByDerivativeExpansion : SourceClaim
  support : SupportId

def StandardModelEFTClassification.derivativeExpansionEFT
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    PhysicsLogic.QFT.EFT.PerturbativeDerivativeEFT
      lagrangian.fieldConfiguration :=
  classification.compositeFramework.electroweakSubsector.derivativeExpansionEFT

def StandardModelEFTClassification.qcdSector
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    PhysicsLogic.QFT.GaugeTheory.QCD.QCDSector :=
  classification.compositeFramework.qcdSubsector.qcdSector

theorem StandardModelEFTClassification.derivativeExpansion_mode
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.derivativeExpansionEFT.definitionMode =
      PhysicsLogic.QFT.QFTDefinitionMode.perturbativeDerivativeEFT :=
  classification.derivativeExpansionEFT.mode_eq_perturbativeDerivativeEFT

theorem StandardModelEFTClassification.qcdSector_not_derivativeEFT
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.qcdSector.definitionMode ≠
      PhysicsLogic.QFT.QFTDefinitionMode.perturbativeDerivativeEFT :=
  classification.qcdSector.not_perturbativeDerivativeEFT

theorem StandardModelEFTClassification.electroweak_uvStatus
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.compositeFramework.electroweakSubsector.toQFTFramework.uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.perturbativeDerivativeExpansionOnly :=
  rfl

theorem StandardModelEFTClassification.qcd_uvStatus
    {G : StandardModelGaugeGroup} {SpaceTime : Type*} {d : ℕ}
    {lagrangian : StandardModelBareLagrangianDensity G SpaceTime d}
    (classification : StandardModelEFTClassification lagrangian) :
    classification.compositeFramework.qcdSubsector.toQFTFramework.uvStatus =
      PhysicsLogic.QFT.UVCompletionStatus.asymptoticallyFreeUVCompleteSector :=
  rfl

end PhysicsLogic.ParticlePhysics.StandardModel
