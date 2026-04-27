import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Endomorphisms of a complex state space. -/
abbrev Endomorphism (State : Type*) [AddCommGroup State] [Module ℂ State] := Module.End ℂ State

/-- Operator commutator on endomorphisms. -/
def opComm {State : Type*} [AddCommGroup State] [Module ℂ State]
    (A B : Endomorphism State) : Endomorphism State :=
  A * B - B * A

/-- Super-Polyakov gauge-fixed data package in the superconformal gauge.
This abstracts the equations around `S[g, chi, X, psi]`, local worldsheet SUSY,
super-Weyl symmetry, and the free `(X, psi)` CFT reduction. -/
structure SuperPolyakovGaugeData (WorldsheetConfig : Type*) where
  conformalGaugeAction : QFT.PathIntegral.ComplexActionFunctional WorldsheetConfig
  freeMatterAction : QFT.PathIntegral.ComplexActionFunctional WorldsheetConfig
  /-- Variation of the gauge-fixed action under local worldsheet supersymmetry. -/
  localSusyVariation : WorldsheetConfig -> ComplexAmplitude
  /-- Variation under super-Weyl transformations. -/
  superWeylVariation : WorldsheetConfig -> ComplexAmplitude
  localSusyVariationCancels : ∀ cfg, localSusyVariation cfg = 0
  superWeylVariationCancels : ∀ cfg, superWeylVariation cfg = 0
  spacetimeDimension : ℕ
  matterCentralCharge : CentralCharge

/-- Super-Polyakov package:
local SUSY and super-Weyl invariance hold, conformal gauge reduces to free fields,
and the matter central charge obeys `c_m = (3/2) D`. -/
def SuperPolyakovGaugePackage {WorldsheetConfig : Type*}
    (data : SuperPolyakovGaugeData WorldsheetConfig) : Prop :=
  (∀ cfg, data.localSusyVariation cfg = 0) ∧
  (∀ cfg, data.superWeylVariation cfg = 0) ∧
  (∀ cfg : WorldsheetConfig,
    data.conformalGaugeAction.eval cfg = data.freeMatterAction.eval cfg) ∧
  data.matterCentralCharge = (3 / 2 : CentralCharge) * (data.spacetimeDimension : ℝ)

/-- Source-claim discharge for super-Polyakov gauge package from Section 6.1. -/
def super_polyakov_gauge_package_via_source_claim
    {WorldsheetConfig : Type*}
    (data : SuperPolyakovGaugeData WorldsheetConfig)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringPolyakovGaugePackage
      (SuperPolyakovGaugePackage data)) :
    SuperPolyakovGaugePackage data :=
  h_source.discharge

/-- Superconformal-ghost data for the `(bc)(beta gamma)` system. -/
structure SuperconformalGhostData (GhostConfig : Type*) where
  betaGammaAction : QFT.PathIntegral.ComplexActionFunctional GhostConfig
  flatGaugeAction : QFT.PathIntegral.ComplexActionFunctional GhostConfig
  ghostSupercurrent : GhostConfig -> ComplexAmplitude
  ghostSupercurrentNonzero : ∃ cfg, ghostSupercurrent cfg ≠ 0
  betaGammaOpeSign : ℤ
  bcCentralCharge : ℤ
  betaGammaCentralCharge : ℤ
  totalGhostCentralCharge : ℤ

/-- Ghost-system package:
flat-gauge action reduction, `beta(z) gamma(0) ~ -1/z`, and total ghost
central charge `c_gh = -15`. -/
def SuperconformalGhostPackage {GhostConfig : Type*}
    (data : SuperconformalGhostData GhostConfig) : Prop :=
  (∀ cfg : GhostConfig, data.betaGammaAction.eval cfg = data.flatGaugeAction.eval cfg) ∧
  data.betaGammaOpeSign = -1 ∧
  data.bcCentralCharge = -26 ∧
  data.betaGammaCentralCharge = 11 ∧
  data.totalGhostCentralCharge = data.bcCentralCharge + data.betaGammaCentralCharge ∧
  data.totalGhostCentralCharge = -15 ∧
  (∃ cfg, data.ghostSupercurrent cfg ≠ 0)

/-- Source-claim discharge for superconformal-ghost package from Section 6.2. -/
def superconformal_ghost_package_via_source_claim
    {GhostConfig : Type*}
    (data : SuperconformalGhostData GhostConfig)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringGhostSystemPackage
      (SuperconformalGhostPackage data)) :
    SuperconformalGhostPackage data :=
  h_source.discharge

/-- Picture-number and ghost-state data in the `(phi, eta, xi)` description. -/
structure PictureNumberData (GhostState : Type*) where
  [zero : Zero GhostState]
  genus : ℕ
  ghostChargeViolation : ℤ
  nsCanonicalPicture : ℤ
  ramondCanonicalPicture : PictureNumber
  etaZeroMode : GhostState → GhostState
  selectedState : GhostState
  zeroState : GhostState
  zeroState_eq_zero : zeroState = @Zero.zero GhostState zero

attribute [instance] PictureNumberData.zero

/-- Picture-number package:
`eta_0`-constraint for `H'[A]`, anomaly `Delta q = 2g-2`,
and canonical NS/R pictures `-1` and `-1/2`. -/
def PictureNumberPackage {GhostState : Type*} (data : PictureNumberData GhostState) : Prop :=
  data.zeroState = @Zero.zero GhostState data.zero ∧
  data.etaZeroMode data.selectedState = data.zeroState ∧
  data.ghostChargeViolation = 2 * (data.genus : ℤ) - 2 ∧
  data.nsCanonicalPicture = -1 ∧
  data.ramondCanonicalPicture = (-1 / 2 : PictureNumber)

/-- Source-claim discharge for picture-number/ghost-state package from Section 6.3. -/
def picture_number_package_via_source_claim
    {GhostState : Type*}
    (data : PictureNumberData GhostState)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringPictureNumberPackage
      (PictureNumberPackage data)) :
    PictureNumberPackage data :=
  h_source.discharge

/-- Type-II choices for chiral GSO projection. -/
inductive TypeIIVariant where
  | iia
  | iib

/-- Worldsheet fermion sector used by NS/R constraints. -/
inductive WorldsheetFermionSector where
  | neveuSchwarz
  | ramond
deriving DecidableEq, Repr

/-- Chiral GSO projection data for holomorphic/anti-holomorphic sectors. -/
structure TypeIIGsoProjectionData where
  holomorphicPhase : ℤ
  antiholomorphicPhase : ℤ
  antiholomorphicPrimePhase : ℤ

/-- Type-II GSO package:
IIA uses `(-)^F = (-)^F'~ = 1`, IIB uses `(-)^F = (-)^F~ = 1`. -/
def TypeIIGsoProjectionPackage
    (variant : TypeIIVariant) (data : TypeIIGsoProjectionData) : Prop :=
  data.holomorphicPhase = 1 ∧
    match variant with
    | .iia => data.antiholomorphicPrimePhase = 1
    | .iib => data.antiholomorphicPhase = 1

/-- Source-claim discharge for type-II GSO projection package from Section 6.4. -/
def type_ii_gso_projection_package_via_source_claim
    (variant : TypeIIVariant)
    (data : TypeIIGsoProjectionData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringTypeIIGsoProjection
      (TypeIIGsoProjectionPackage variant data)) :
    TypeIIGsoProjectionPackage variant data :=
  h_source.discharge

/-- BRST current and mode-algebra data on a state space. -/
structure SuperBRSTCurrentData (State : Type*) [AddCommGroup State] [Module ℂ State] where
  brstCharge : Endomorphism State
  bMode : ℤ → Endomorphism State
  betaMode : ℚ → Endomorphism State
  virasoroMode : ℤ → Endomorphism State
  supercurrentMode : ℚ → Endomorphism State

/-- BRST package:
superfield transformations, BRST current expressions, and mode relations
(`{Q_B,b_n}=L_n`, `[Q_B,beta_r]=-(1/2)G_r`). -/
def SuperBRSTCurrentPackage {State : Type*} [AddCommGroup State] [Module ℂ State]
    (data : SuperBRSTCurrentData State) : Prop :=
  (∀ n : ℤ, opComm data.brstCharge (data.bMode n) = data.virasoroMode n) ∧
  (∀ r : ℚ,
    opComm data.brstCharge (data.betaMode r) = (-(1 / 2 : ℂ)) • data.supercurrentMode r)

/-- Source-claim discharge for BRST current package from Section 6.5. -/
def super_brst_current_package_via_source_claim
    {State : Type*} [AddCommGroup State] [Module ℂ State]
    (data : SuperBRSTCurrentData State)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringBrstCurrentPackage
      (SuperBRSTCurrentPackage data)) :
    SuperBRSTCurrentPackage data :=
  h_source.discharge

/-- Abstract BRST complex used for superstring cohomology interfaces. -/
structure SuperBRSTComplex where
  State : Type
  [stateAdd : AddCommGroup State]
  [stateModule : Module ℂ State]
  Q : Endomorphism State
  nilpotent : Q * Q = 0

attribute [instance] SuperBRSTComplex.stateAdd
attribute [instance] SuperBRSTComplex.stateModule

/-- Nilpotency interface for `Q_B`. -/
def SuperBRSTNilpotent (C : SuperBRSTComplex) : Prop :=
  C.Q * C.Q = 0

/-- Super-Weyl central-charge cancellation package:
matter and ghost contributions add to zero in the critical theory. -/
structure SuperWeylCriticalityData (D : ℕ) where
  matterCentralCharge : CentralCharge
  ghostCentralCharge : CentralCharge

/-- Super-Weyl criticality package:
matter central charge, superconformal ghost central charge, and total anomaly
cancellation.  The dimension `D=10` is derived from this package rather than
encoded as a definitional constant. -/
def SuperWeylCriticalityPackage {D : ℕ}
    (data : SuperWeylCriticalityData D) : Prop :=
  data.matterCentralCharge = (3 / 2 : CentralCharge) * (D : ℝ) ∧
  data.ghostCentralCharge = -15 ∧
  data.matterCentralCharge + data.ghostCentralCharge = 0

/-- Super-Weyl criticality implies the critical superstring spacetime dimension `D=10`. -/
theorem SuperWeylCriticalityData.dimension_eq_ten
    {D : ℕ} (data : SuperWeylCriticalityData D)
    (h_pkg : SuperWeylCriticalityPackage data) : (D : ℝ) = 10 := by
  rcases h_pkg with ⟨h_matter, h_ghost, h_cancel_total⟩
  have h_cancel :
      (3 / 2 : ℝ) * (D : ℝ) - 15 = 0 := by
    calc
      (3 / 2 : ℝ) * (D : ℝ) - 15 = data.matterCentralCharge + data.ghostCentralCharge := by
        rw [h_matter, h_ghost]
        ring
      _ = 0 := h_cancel_total
  nlinarith [h_cancel]

/-- Proposition-level criticality condition for superstrings. -/
def SuperCriticalDimensionCondition (D : ℕ) : Prop :=
  ∃ data : SuperWeylCriticalityData D, SuperWeylCriticalityPackage data

/-- Nat-valued consequence of super-Weyl criticality: `D = 10`. -/
theorem super_critical_dimension_nat_eq_10
    {D : ℕ} (h : SuperCriticalDimensionCondition D) : D = 10 := by
  rcases h with ⟨data, h_pkg⟩
  exact Nat.cast_injective (by simpa using data.dimension_eq_ten h_pkg)

/-- Critical-dimension nilpotency condition:
for super-Weyl-critical data, the BRST charge is nilpotent. -/
def SuperBRSTNilpotentInCriticalDimension
    (dimension : ℕ) (C : SuperBRSTComplex) : Prop :=
  SuperCriticalDimensionCondition dimension → SuperBRSTNilpotent C

/-- Source-claim discharge for BRST nilpotency in the critical superstring dimension. -/
def super_brst_nilpotency_critical_via_source_claim
    (dimension : ℕ)
    (C : SuperBRSTComplex)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringBrstNilpotencyCritical
      (SuperBRSTNilpotentInCriticalDimension dimension C)) :
    SuperBRSTNilpotentInCriticalDimension dimension C :=
  h_source.discharge

/-- Siegel-constraint data for a candidate physical state, including Ramond
`beta_0` conditions. The zero-mode objects are operators on state space rather
than scalar values. -/
structure SuperstringSiegelConstraintData (State : Type*) where
  [zero : Zero State]
  b0Left : State → State
  b0Right : State → State
  beta0Left : State → State
  beta0Right : State → State
  state : State
  zeroState : State
  zeroState_eq_zero : zeroState = @Zero.zero State zero
  leftSector : WorldsheetFermionSector
  rightSector : WorldsheetFermionSector

attribute [instance] SuperstringSiegelConstraintData.zero

/-- Superstring Siegel package:
`b_0 = b~_0 = 0`, and `beta_0` constraints in Ramond sectors. -/
def SuperstringSiegelConstraintPackage {State : Type*}
    (data : SuperstringSiegelConstraintData State) : Prop :=
  data.zeroState = @Zero.zero State data.zero ∧
  data.b0Left data.state = data.zeroState ∧
  data.b0Right data.state = data.zeroState ∧
  (data.leftSector = WorldsheetFermionSector.ramond →
    data.beta0Left data.state = data.zeroState) ∧
  (data.rightSector = WorldsheetFermionSector.ramond →
    data.beta0Right data.state = data.zeroState)

/-- Source-claim discharge for superstring Siegel-constraint package from Section 6.6. -/
def superstring_siegel_constraint_package_via_source_claim
    {State : Type*}
    (data : SuperstringSiegelConstraintData State)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringSiegelConstraintPackage
      (SuperstringSiegelConstraintPackage data)) :
    SuperstringSiegelConstraintPackage data :=
  h_source.discharge

/-- BRST closed/exact state predicates in the superstring complex. -/
def SuperBRSTClosed (C : SuperBRSTComplex) (ψ : C.State) : Prop :=
  C.Q ψ = 0

def SuperBRSTExact (C : SuperBRSTComplex) (ψ : C.State) : Prop :=
  ∃ χ : C.State, C.Q χ = ψ

/-- Physical-state data for superstring BRST cohomology. -/
structure SuperstringPhysicalStateData where
  complex : SuperBRSTComplex
  isPhysical : complex.State → Prop
  satisfiesSiegel : complex.State → Prop

/-- Physical-state package:
physical states are BRST cohomology classes with Siegel constraints. -/
def SuperstringPhysicalCohomologyPackage
    (data : SuperstringPhysicalStateData) : Prop :=
  ∀ ψ : data.complex.State,
    data.isPhysical ψ ↔
      (SuperBRSTClosed data.complex ψ ∧
        ¬ SuperBRSTExact data.complex ψ ∧
        data.satisfiesSiegel ψ)

/-- Source-claim discharge for BRST-cohomology characterization of physical superstring states. -/
def superstring_physical_cohomology_package_via_source_claim
    (data : SuperstringPhysicalStateData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringPhysicalCohomologyPackage
      (SuperstringPhysicalCohomologyPackage data)) :
    SuperstringPhysicalCohomologyPackage data :=
  h_source.discharge

/-- OCQ representative data in NS and R sectors. -/
structure SuperstringOcqRepresentativeData where
  nsMatterWeight : ScalingDimension
  nsRepresentativePicture : PictureNumber
  ramondRepresentativePicture : PictureNumber
  ramondHighestWeightSatisfiedUpTo : ℕ

/-- OCQ representative package:
NS representatives `c e^{-phi} V` with `h(V)=1/2`,
and R representatives `c e^{-phi/2} S` with super-Virasoro highest-weight data. -/
def SuperstringOcqRepresentativePackage
    (data : SuperstringOcqRepresentativeData) : Prop :=
  data.nsMatterWeight = (1 / 2 : ScalingDimension) ∧
  data.nsRepresentativePicture = -1 ∧
  data.ramondRepresentativePicture = (-1 / 2 : PictureNumber) ∧
  data.ramondHighestWeightSatisfiedUpTo > 0

/-- Source-claim discharge for OCQ representative package for superstring BRST cohomology. -/
def superstring_ocq_representative_package_via_source_claim
    (data : SuperstringOcqRepresentativeData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringOcqRepresentativePackage
      (SuperstringOcqRepresentativePackage data)) :
    SuperstringOcqRepresentativePackage data :=
  h_source.discharge

/-- Superstring mass-shell data after GSO projection. -/
structure SuperstringMassSpectrumData where
  alphaPrime : StringSlope
  massSq : MassSquaredScale
  leftLevel : ℕ
  rightLevel : ℕ

/-- Mass-spectrum package:
`L_0 = L~_0 = 0`, level matching, and `m^2 = 4N/alpha'` with integer `N >= 0`. -/
def SuperstringMassSpectrumPackage
    (data : SuperstringMassSpectrumData) : Prop :=
  data.alphaPrime > 0 ∧
  data.leftLevel = data.rightLevel ∧
  data.massSq = (4 / data.alphaPrime) * (data.leftLevel : ℝ)

/-- Source-claim discharge for superstring mass-spectrum package from Section 6.6.2. -/
def superstring_mass_spectrum_package_via_source_claim
    (data : SuperstringMassSpectrumData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringMassSpectrumPackage
      (SuperstringMassSpectrumPackage data)) :
    SuperstringMassSpectrumPackage data :=
  h_source.discharge

/-- Massless `(NS,NS)` data. -/
structure MasslessNSNSData (TransversalityResidual : Type*)
    [Zero TransversalityResidual] where
  momentumSq : MomentumSquaredScale
  leftTransversalityResidual : TransversalityResidual
  rightTransversalityResidual : TransversalityResidual

def MasslessNSNSPackage {TransversalityResidual : Type*}
    [Zero TransversalityResidual]
    (data : MasslessNSNSData TransversalityResidual) : Prop :=
  data.momentumSq = 0 ∧
  data.leftTransversalityResidual = 0 ∧
  data.rightTransversalityResidual = 0

/-- Massless `(R,R)` data. -/
structure MasslessRRData (DiracResidual : Type*) [Zero DiracResidual] where
  momentumSq : MomentumSquaredScale
  leftDiracResidual : DiracResidual
  rightDiracResidual : DiracResidual

def MasslessRRPackage {DiracResidual : Type*} [Zero DiracResidual]
    (data : MasslessRRData DiracResidual) : Prop :=
  data.momentumSq = 0 ∧
  data.leftDiracResidual = 0 ∧
  data.rightDiracResidual = 0

/-- Massless `(R,NS)` and `(NS,R)` fermionic-sector data. -/
structure MasslessFermionicData (ConstraintResidual : Type*)
    [Zero ConstraintResidual] where
  momentumSq : MomentumSquaredScale
  transversalityAndDiracResidual : ConstraintResidual
  gaugeRedundancyResidual : ConstraintResidual

def MasslessFermionicPackage {ConstraintResidual : Type*}
    [Zero ConstraintResidual]
    (data : MasslessFermionicData ConstraintResidual) : Prop :=
  data.momentumSq = 0 ∧
  data.transversalityAndDiracResidual = 0 ∧
  data.gaugeRedundancyResidual = 0

/-- Combined massless-spectrum package for type-II superstrings. -/
structure SuperstringMasslessSectorData
    (TransversalityResidual DiracResidual ConstraintResidual : Type*)
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual] where
  nsns : MasslessNSNSData TransversalityResidual
  rr : MasslessRRData DiracResidual
  fermionic : MasslessFermionicData ConstraintResidual

def SuperstringMasslessSectorPackage
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringMasslessSectorData
      TransversalityResidual DiracResidual ConstraintResidual) : Prop :=
  MasslessNSNSPackage data.nsns ∧
  MasslessRRPackage data.rr ∧
  MasslessFermionicPackage data.fermionic

/-- Source-claim discharge for massless-sector package from Section 6.6.2. -/
def superstring_massless_sector_package_via_source_claim
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringMasslessSectorData
      TransversalityResidual DiracResidual ConstraintResidual)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringMasslessSectorPackage
      (SuperstringMasslessSectorPackage data)) :
    SuperstringMasslessSectorPackage data :=
  h_source.discharge

/-- Compatibility data tying the level-zero mass formula to the massless sectors. -/
structure SuperstringLevelZeroMasslessCompatibilityData
    (TransversalityResidual DiracResidual ConstraintResidual : Type*)
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual] where
  spectrum : SuperstringMassSpectrumData
  massless : SuperstringMasslessSectorData
    TransversalityResidual DiracResidual ConstraintResidual

/-- Level-zero/massless compatibility package:
the mass formula, massless-sector constraints, and level-zero identification
are imposed simultaneously so all sectors share the same on-shell `p^2=0`. -/
def SuperstringLevelZeroMasslessCompatibilityPackage
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringLevelZeroMasslessCompatibilityData
      TransversalityResidual DiracResidual ConstraintResidual) : Prop :=
  SuperstringMassSpectrumPackage data.spectrum ∧
  SuperstringMasslessSectorPackage data.massless ∧
  data.spectrum.leftLevel = 0 ∧
  data.spectrum.rightLevel = 0 ∧
  data.massless.nsns.momentumSq = data.spectrum.massSq ∧
  data.massless.rr.momentumSq = data.spectrum.massSq ∧
  data.massless.fermionic.momentumSq = data.spectrum.massSq

/-- In the level-zero sector, the superstring mass formula enforces `m^2 = 0`. -/
theorem superstring_level_zero_implies_mass_sq_zero
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringLevelZeroMasslessCompatibilityData
      TransversalityResidual DiracResidual ConstraintResidual)
    (h_pkg : SuperstringLevelZeroMasslessCompatibilityPackage data) :
    data.spectrum.massSq = 0 := by
  rcases h_pkg with ⟨_, h_massless, _, _, h_nsns_link, _, _⟩
  rcases h_massless with ⟨h_nsns_pkg, _, _⟩
  calc
    data.spectrum.massSq = data.massless.nsns.momentumSq := h_nsns_link.symm
    _ = 0 := h_nsns_pkg.1

/-- Massless-sector momentum squares agree with level-zero mass formula:
all NSNS/RR/fermionic sectors satisfy `p^2 = 0` consistently. -/
theorem superstring_level_zero_massless_shell_consistency
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringLevelZeroMasslessCompatibilityData
      TransversalityResidual DiracResidual ConstraintResidual)
    (h_pkg : SuperstringLevelZeroMasslessCompatibilityPackage data) :
    data.spectrum.massSq = 0 ∧
    data.massless.nsns.momentumSq = 0 ∧
    data.massless.rr.momentumSq = 0 ∧
    data.massless.fermionic.momentumSq = 0 := by
  have h_mass_zero : data.spectrum.massSq = 0 :=
    superstring_level_zero_implies_mass_sq_zero data h_pkg
  rcases h_pkg with ⟨_, h_massless, _, _, h_nsns_link, h_rr_link, h_ferm_link⟩
  rcases h_massless with ⟨h_nsns_pkg, h_rr_pkg, h_ferm_pkg⟩
  rcases h_nsns_pkg with ⟨h_nsns_zero, _, _⟩
  rcases h_rr_pkg with ⟨h_rr_zero, _, _⟩
  rcases h_ferm_pkg with ⟨h_ferm_zero, _, _⟩
  have h_nsns_zero_from_link : data.massless.nsns.momentumSq = 0 := by
    calc
      data.massless.nsns.momentumSq = data.spectrum.massSq := h_nsns_link
      _ = 0 := h_mass_zero
  have h_rr_zero_from_link : data.massless.rr.momentumSq = 0 := by
    calc
      data.massless.rr.momentumSq = data.spectrum.massSq := h_rr_link
      _ = 0 := h_mass_zero
  have h_ferm_zero_from_link : data.massless.fermionic.momentumSq = 0 := by
    calc
      data.massless.fermionic.momentumSq = data.spectrum.massSq := h_ferm_link
      _ = 0 := h_mass_zero
  exact ⟨h_mass_zero, h_nsns_zero_from_link, h_rr_zero_from_link, h_ferm_zero_from_link⟩

/-- Quantization consistency package combining critical BRST nilpotency
with level-zero/massless shell compatibility. -/
structure SuperstringQuantizationConsistencyData
    (TransversalityResidual DiracResidual ConstraintResidual : Type*)
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual] where
  spacetimeDimension : ℕ
  /-- Explicit super-Weyl anomaly-cancellation data for the chosen worldsheet theory. -/
  criticalityData : SuperWeylCriticalityData spacetimeDimension
  brstComplex : SuperBRSTComplex
  levelZeroCompatibility : SuperstringLevelZeroMasslessCompatibilityData
    TransversalityResidual DiracResidual ConstraintResidual

/-- Critical-dimension quantization package:
BRST nilpotency in `D=10` together with level-zero/massless shell consistency. -/
def SuperstringQuantizationConsistencyPackage
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringQuantizationConsistencyData
      TransversalityResidual DiracResidual ConstraintResidual) : Prop :=
  SuperWeylCriticalityPackage data.criticalityData ∧
  SuperBRSTNilpotentInCriticalDimension data.spacetimeDimension data.brstComplex ∧
  SuperstringLevelZeroMasslessCompatibilityPackage data.levelZeroCompatibility

/-- Consequence of the quantization-consistency package:
BRST nilpotency and shared on-shell massless constraints. -/
theorem superstring_quantization_consistency_consequences
    {TransversalityResidual DiracResidual ConstraintResidual : Type*}
    [Zero TransversalityResidual]
    [Zero DiracResidual]
    [Zero ConstraintResidual]
    (data : SuperstringQuantizationConsistencyData
      TransversalityResidual DiracResidual ConstraintResidual)
    (h_pkg : SuperstringQuantizationConsistencyPackage data) :
    SuperBRSTNilpotent data.brstComplex ∧
    data.levelZeroCompatibility.spectrum.massSq = 0 ∧
    data.levelZeroCompatibility.massless.nsns.momentumSq = 0 ∧
    data.levelZeroCompatibility.massless.rr.momentumSq = 0 ∧
    data.levelZeroCompatibility.massless.fermionic.momentumSq = 0 := by
  rcases h_pkg with ⟨h_critical_dim, h_brst_critical, h_level_pkg⟩
  have h_brst_nil : SuperBRSTNilpotent data.brstComplex := by
    exact h_brst_critical ⟨data.criticalityData, h_critical_dim⟩
  have h_shell :=
    superstring_level_zero_massless_shell_consistency data.levelZeroCompatibility h_level_pkg
  rcases h_shell with ⟨h_mass, h_nsns, h_rr, h_ferm⟩
  exact ⟨h_brst_nil, h_mass, h_nsns, h_rr, h_ferm⟩

/-- Spacetime-supersymmetry current/algebra data from worldsheet construction. -/
structure SpacetimeSupersymmetryAlgebraData
    (State : Type*) [AddCommGroup State] [Module ℂ State] where
  alphaPrime : StringSlope
  leftAnticommutator : Endomorphism State
  rightAnticommutator : Endomorphism State
  gammaMomentumContraction : Endomorphism State
  leftRightAnticommutator : Endomorphism State

/-- Spacetime-supersymmetry package (up to picture-raising):
`{Q,Q} = (sqrt(alpha')/4) Gamma.P`, same for right movers, and
left-right supercharges anticommute. -/
def SpacetimeSupersymmetryAlgebraPackage
    {State : Type*} [AddCommGroup State] [Module ℂ State]
    (data : SpacetimeSupersymmetryAlgebraData State) : Prop :=
  data.alphaPrime > 0 ∧
  data.leftAnticommutator =
    (Real.sqrt data.alphaPrime / 4 : ℂ) • data.gammaMomentumContraction ∧
  data.rightAnticommutator =
    (Real.sqrt data.alphaPrime / 4 : ℂ) • data.gammaMomentumContraction ∧
  data.leftRightAnticommutator = 0

/-- Source-claim discharge for spacetime-supersymmetry algebra package from Section 6.6.3. -/
def spacetime_supersymmetry_algebra_package_via_source_claim
    {State : Type*} [AddCommGroup State] [Module ℂ State]
    (data : SpacetimeSupersymmetryAlgebraData State)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperstringSpacetimeSusyAlgebra
      (SpacetimeSupersymmetryAlgebraPackage data)) :
    SpacetimeSupersymmetryAlgebraPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
