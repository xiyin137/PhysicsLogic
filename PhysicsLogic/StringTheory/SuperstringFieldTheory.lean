import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Complex-linear endomorphism used for BRST, gauge, and picture operators. -/
abbrev SftEndomorphism (State : Type*) [AddCommGroup State] [Module ℂ State] :=
  Module.End ℂ State

/-- NS/R closed-superstring-field-space data, including auxiliary Ramond picture assignments. -/
structure SuperSftFieldSpaceData where
  State : Type
  [stateAdd : AddCommGroup State]
  [stateModule : Module ℂ State]
  zeroState : State
  zeroState_eq_zero : zeroState = 0
  brstOperator : SftEndomorphism State
  b0Minus : SftEndomorphism State
  l0Minus : SftEndomorphism State
  gsoProjector : SftEndomorphism State
  ramondAuxiliaryProjector : SftEndomorphism State
  totalMatterCentralCharge : CentralCharge
  totalGhostCentralCharge : CentralCharge
  /-- BRST nilpotence `Q^2 = 0`, not merely a label saying BRST exists. -/
  brstNilpotent : brstOperator * brstOperator = 0
  /-- Vanishing total central charge of matter plus ghosts. -/
  totalCentralChargeZero : totalMatterCentralCharge + totalGhostCentralCharge = 0
  /-- Level-matching and Siegel-style constraints are kernels of the displayed operators. -/
  physicalState : State -> Prop
  physicalState_iff_constraints :
    ∀ ψ : State,
      physicalState ψ ↔ b0Minus ψ = zeroState ∧ l0Minus ψ = zeroState
  /-- Chiral GSO projection is an actual idempotent projection. -/
  gsoProjector_idempotent : gsoProjector * gsoProjector = gsoProjector
  /-- Physical states are fixed by the GSO projection. -/
  physicalState_gso_fixed :
    ∀ ψ : State, physicalState ψ -> gsoProjector ψ = ψ
  /-- The auxiliary Ramond picture sector is represented by an idempotent
      projector rather than by a bare existence flag. -/
  ramondAuxiliaryProjector_idempotent :
    ramondAuxiliaryProjector * ramondAuxiliaryProjector = ramondAuxiliaryProjector
  auxiliaryRamondSectorNonempty :
    ∃ ψ : State, ramondAuxiliaryProjector ψ = ψ

attribute [instance] SuperSftFieldSpaceData.stateAdd
attribute [instance] SuperSftFieldSpaceData.stateModule

/-- Super-SFT field-space package:
`H_0` constraints with GSO projection and auxiliary `-3/2` Ramond picture sector. -/
def SuperSftFieldSpacePackage (data : SuperSftFieldSpaceData) : Prop :=
  data.zeroState = 0 ∧
  data.brstOperator * data.brstOperator = 0 ∧
  data.totalMatterCentralCharge + data.totalGhostCentralCharge = 0 ∧
  (∀ ψ : data.State,
    data.physicalState ψ ↔
      data.b0Minus ψ = data.zeroState ∧ data.l0Minus ψ = data.zeroState) ∧
  data.gsoProjector * data.gsoProjector = data.gsoProjector ∧
  (∀ ψ : data.State, data.physicalState ψ -> data.gsoProjector ψ = ψ) ∧
  data.ramondAuxiliaryProjector * data.ramondAuxiliaryProjector =
    data.ramondAuxiliaryProjector ∧
  (∃ ψ : data.State, data.ramondAuxiliaryProjector ψ = ψ)

/-- Source-claim discharge definition for NS/R super-SFT field-space package from Section 10.1. -/
def super_sft_field_space_package_via_source_claim
    (data : SuperSftFieldSpaceData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftFieldSpaceNsrAuxiliary
      (SuperSftFieldSpacePackage data)) :
    SuperSftFieldSpacePackage data :=
  h_source.discharge

/-- Off-shell superstring-amplitude chain data on `Q-hat_{h,n}`. -/
structure SuperSftOffShellAmplitudeData where
  genus : ℕ
  punctures : ℕ
  chainDimension : ℤ
  holomorphicPcoCount : ℤ
  antiholomorphicPcoCount : ℤ
  nsPuncturesHolomorphic : ℕ
  ramondPairsHolomorphic : ℕ
  nsPuncturesAntiholomorphic : ℕ
  ramondPairsAntiholomorphic : ℕ
  normalization : ComplexAmplitude
  contourIntegral : ComplexAmplitude
  offShellAmplitude : ComplexAmplitude
  verticalBoundaryOnly : SourceClaim
  coversAllSpinStructures : SourceClaim

/-- Off-shell super-SFT amplitude package:
`dim S = 6h-6+2n`, NS/R-dependent PCO counting, and vertical-slit chain boundary data. -/
def SuperSftOffShellAmplitudePackage
    (data : SuperSftOffShellAmplitudeData) : Prop :=
  data.chainDimension = 6 * (data.genus : ℤ) - 6 + 2 * (data.punctures : ℤ) ∧
  data.holomorphicPcoCount =
    2 * (data.genus : ℤ) - 2 +
      (data.nsPuncturesHolomorphic : ℤ) + (data.ramondPairsHolomorphic : ℤ) ∧
  data.antiholomorphicPcoCount =
    2 * (data.genus : ℤ) - 2 +
      (data.nsPuncturesAntiholomorphic : ℤ) + (data.ramondPairsAntiholomorphic : ℤ) ∧
  data.offShellAmplitude = data.normalization * data.contourIntegral ∧
  data.verticalBoundaryOnly ∧
  data.coversAllSpinStructures

/-- Source-claim discharge definition for off-shell super-SFT chain package from Section 10.1. -/
def super_sft_off_shell_amplitude_package_via_source_claim
    (data : SuperSftOffShellAmplitudeData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftOffShellAmplitudeChain
      (SuperSftOffShellAmplitudePackage data)) :
    SuperSftOffShellAmplitudePackage data :=
  h_source.discharge

/-- Degeneration/plumbing compatibility data for super-SFT chains with NS/R punctures. -/
structure SuperSftPlumbingCompatibilityData where
  nsPlumbingPreservesPcoCount : SourceClaim
  ramondPlumbingAddsAveragePco : SourceClaim
  degenerationCompatibilityHolds : SourceClaim
  spuriousSingularityAbsentInDegenerationLimit : SourceClaim

/-- Super-SFT plumbing compatibility package:
Ramond plumbing adds averaged PCO insertions while preserving degeneration compatibility. -/
def SuperSftPlumbingCompatibilityPackage
    (data : SuperSftPlumbingCompatibilityData) : Prop :=
  data.nsPlumbingPreservesPcoCount ∧
  data.ramondPlumbingAddsAveragePco ∧
  data.degenerationCompatibilityHolds ∧
  data.spuriousSingularityAbsentInDegenerationLimit

/-- Source-claim discharge definition for Ramond plumbing/PCO compatibility package from Section 10.1. -/
def super_sft_plumbing_compatibility_package_via_source_claim
    (data : SuperSftPlumbingCompatibilityData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftRamondPlumbingPcoCompatibility
      (SuperSftPlumbingCompatibilityPackage data)) :
    SuperSftPlumbingCompatibilityPackage data :=
  h_source.discharge

/-- 1PI effective-action data with picture-adjusted propagator. -/
structure SuperSftOnePiData where
  pictureAdjustingOperatorActsBySector : SourceClaim
  siegelPropagatorHasPictureAdjustment : SourceClaim
  onePiActionMatchesFeynmanExpansion : SourceClaim
  legendreTransformRelationHolds : SourceClaim

/-- Super-SFT 1PI package:
`(b_0^+ b_0^- / L_0^+) G` propagator and equivalent 1PI/Legendre formulations. -/
def SuperSftOnePiPackage (data : SuperSftOnePiData) : Prop :=
  data.pictureAdjustingOperatorActsBySector ∧
  data.siegelPropagatorHasPictureAdjustment ∧
  data.onePiActionMatchesFeynmanExpansion ∧
  data.legendreTransformRelationHolds

/-- Source-claim discharge definition for 1PI picture-adjusted propagator package from Section 10.2. -/
def super_sft_one_pi_package_via_source_claim
    (data : SuperSftOnePiData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftOnePiPictureAdjustedPropagator
      (SuperSftOnePiPackage data)) :
    SuperSftOnePiPackage data :=
  h_source.discharge

/-- Ramond picture-degeneracy control data in the super-SFT propagator sector. -/
structure SuperSftRamondDegeneracyControlData where
  infiniteBZeroTowerPresent : SourceClaim
  pictureRaisingKillsAllButFiniteTower : SourceClaim
  propagatorContributionRemainsFinite : SourceClaim

/-- Ramond degeneracy-control package:
`X_0` maps only finitely many states in each degenerate `B_0^n` family to nonzero modes. -/
def SuperSftRamondDegeneracyControlPackage
    (data : SuperSftRamondDegeneracyControlData) : Prop :=
  data.infiniteBZeroTowerPresent ∧
  data.pictureRaisingKillsAllButFiniteTower ∧
  data.propagatorContributionRemainsFinite

/-- Source-claim discharge definition for Ramond-tower regularization package from Section 10.2. -/
def super_sft_ramond_degeneracy_control_package_via_source_claim
    (data : SuperSftRamondDegeneracyControlData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftRamondTowerRegularization
      (SuperSftRamondDegeneracyControlPackage data)) :
    SuperSftRamondDegeneracyControlPackage data :=
  h_source.discharge

/-- BV quantum super-SFT data. -/
structure SuperSftBvQuantumData where
  bvSymplecticPairingCanonical : SourceClaim
  geometricMasterEquationHolds : SourceClaim
  quantumMasterEquationHolds : SourceClaim
  ramondPlumbingIncludesPictureAdjustment : SourceClaim

/-- BV quantum super-SFT package:
canonical BV pairing, geometric master equation, and quantum master equation with
Ramond-sector picture-adjustment insertions. -/
def SuperSftBvQuantumPackage (data : SuperSftBvQuantumData) : Prop :=
  data.bvSymplecticPairingCanonical ∧
  data.geometricMasterEquationHolds ∧
  data.quantumMasterEquationHolds ∧
  data.ramondPlumbingIncludesPictureAdjustment

/-- Source-claim discharge definition for BV quantum-master package for closed super-SFT from Section 10.3. -/
def super_sft_bv_quantum_package_via_source_claim
    (data : SuperSftBvQuantumData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftBvQuantumMasterEquation
      (SuperSftBvQuantumPackage data)) :
    SuperSftBvQuantumPackage data :=
  h_source.discharge

/-- RR kinetic-sector data in closed super-SFT. -/
structure SuperSftRrKineticData where
  stringCoupling : DimensionlessCoupling
  rrFieldStrengthUnconstrainedOffShell : SourceClaim
  auxiliaryFieldsIncludedInKineticSector : SourceClaim
  rrTwoPointFunctionMatchesSupergravityKinetics : SourceClaim
  typeIibFiveFormSelfDualProjectionHandled : SourceClaim

/-- RR kinetic package:
auxiliary-field kinetic structure yields the RR two-point function consistent with
supergravity kinetic terms (with type-IIB self-duality handling). -/
def SuperSftRrKineticPackage (data : SuperSftRrKineticData) : Prop :=
  data.stringCoupling > 0 ∧
  data.rrFieldStrengthUnconstrainedOffShell ∧
  data.auxiliaryFieldsIncludedInKineticSector ∧
  data.rrTwoPointFunctionMatchesSupergravityKinetics ∧
  data.typeIibFiveFormSelfDualProjectionHandled

/-- Source-claim discharge definition for RR kinetic-term matching package from Section 10.4. -/
def super_sft_rr_kinetic_package_via_source_claim
    (data : SuperSftRrKineticData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftRrKineticTermMatching
      (SuperSftRrKineticPackage data)) :
    SuperSftRrKineticPackage data :=
  h_source.discharge

/-- Superstring field-equation data from the 1PI effective action. -/
structure SuperSftFieldEquationData (FieldResidual : Type*)
    [Add FieldResidual] [Zero FieldResidual] where
  brstTerm : FieldResidual
  higherBracketTerm : FieldResidual
  equationResidual : FieldResidual
  bracketDefinedByAuxiliaryPairing : SourceClaim
  infinitesimalGaugeRedundancyPresent : SourceClaim

/-- Super-SFT field-equation package:
`Q_B Ψ + Σ (1/n!)[Ψ^n] = 0` with bracket defined by 1PI auxiliary pairing data. -/
def SuperSftFieldEquationPackage
    {FieldResidual : Type*} [Add FieldResidual] [Zero FieldResidual]
    (data : SuperSftFieldEquationData FieldResidual) : Prop :=
  data.equationResidual = data.brstTerm + data.higherBracketTerm ∧
  data.equationResidual = 0 ∧
  data.bracketDefinedByAuxiliaryPairing ∧
  data.infinitesimalGaugeRedundancyPresent

/-- Source-claim discharge definition for super-SFT field-equation/bracket package from Section 10.5. -/
def super_sft_field_equation_package_via_source_claim
    {FieldResidual : Type*} [Add FieldResidual] [Zero FieldResidual]
    (data : SuperSftFieldEquationData FieldResidual)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftFieldEquationBracketPackage
      (SuperSftFieldEquationPackage data)) :
    SuperSftFieldEquationPackage data :=
  h_source.discharge

/-- Flat-frame superstring-bracket construction data with vertical-correction terms. -/
structure SuperSftFlatBracketData where
  twoStringBracketUsesPictureAdjuster : SourceClaim
  threeStringBracketUsesVerticalCorrection : SourceClaim
  lInfinityCompatibilityMaintained : SourceClaim

/-- Flat superstring-bracket package:
`G`-adjusted 2-string bracket and vertically corrected 3-string bracket preserve
the expected homotopy-algebra compatibility. -/
def SuperSftFlatBracketPackage (data : SuperSftFlatBracketData) : Prop :=
  data.twoStringBracketUsesPictureAdjuster ∧
  data.threeStringBracketUsesVerticalCorrection ∧
  data.lInfinityCompatibilityMaintained

/-- Source-claim discharge definition for flat-bracket vertical-correction package from Section 10.5. -/
def super_sft_flat_bracket_package_via_source_claim
    (data : SuperSftFlatBracketData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftFlatBracketVerticalCorrection
      (SuperSftFlatBracketPackage data)) :
    SuperSftFlatBracketPackage data :=
  h_source.discharge

/-- pp-wave massless super-SFT solution data. -/
structure SuperSftPpWaveSolutionData where
  deformationParameter : DimensionlessCoupling
  rrFiveFormFluxTurnedOn : SourceClaim
  nsnsMetricBackreactionIncluded : SourceClaim
  boostSymmetryTruncatesHigherMasslessBrackets : SourceClaim
  solvesMasslessEquationAllOrders : SourceClaim

/-- pp-wave super-SFT solution package:
RR-flux plus NSNS metric deformation solves the massless SFT equation to all orders
due to boost-charge selection on higher brackets. -/
def SuperSftPpWaveSolutionPackage (data : SuperSftPpWaveSolutionData) : Prop :=
  data.deformationParameter ≠ 0 ∧
  data.rrFiveFormFluxTurnedOn ∧
  data.nsnsMetricBackreactionIncluded ∧
  data.boostSymmetryTruncatesHigherMasslessBrackets ∧
  data.solvesMasslessEquationAllOrders

/-- Source-claim discharge definition for pp-wave super-SFT solution package from Section 10.5. -/
def super_sft_pp_wave_solution_package_via_source_claim
    (data : SuperSftPpWaveSolutionData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperSftPpWaveSolutionPackage
      (SuperSftPpWaveSolutionPackage data)) :
    SuperSftPpWaveSolutionPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
