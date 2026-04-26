import PhysicsLogic.Assumptions
import PhysicsLogic.QFT.CFT.TwoDimensional.SuperstringVertices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Tree-level superstring data in the PCO contour formulation. -/
structure TreeLevelSuperstringPcoData where
  externalCount : ℕ
  nsPuncturesHolomorphic : ℕ
  ramondPairsHolomorphic : ℕ
  nsPuncturesAntiholomorphic : ℕ
  ramondPairsAntiholomorphic : ℕ
  holomorphicPcoCount : ℤ
  antiholomorphicPcoCount : ℤ
  normalizationPhase : ComplexAmplitude
  contourIntegral : ComplexAmplitude
  amplitude : ComplexAmplitude

/-- Tree-level PCO package:
`d_o = n_NS + n_R/2 - 2` in each chiral sector and
`A_0 = i^(n-3) ∫_{S_{0,n}} \widetilde Ω`. -/
def TreeLevelSuperstringPcoPackage (data : TreeLevelSuperstringPcoData) : Prop :=
  data.holomorphicPcoCount =
    (data.nsPuncturesHolomorphic : ℤ) + (data.ramondPairsHolomorphic : ℤ) - 2 ∧
  data.antiholomorphicPcoCount =
    (data.nsPuncturesAntiholomorphic : ℤ) + (data.ramondPairsAntiholomorphic : ℤ) - 2 ∧
  data.normalizationPhase = Complex.I ^ (data.externalCount - 3) ∧
  data.amplitude = data.normalizationPhase * data.contourIntegral

/-- Assumption-discharge definition for tree-level PCO-counting/amplitude package from Section 8.1. -/
def tree_level_superstring_pco_package_via_assumption
    (data : TreeLevelSuperstringPcoData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitTreeLevelPcoAmplitude
      (TreeLevelSuperstringPcoPackage data)) :
    TreeLevelSuperstringPcoPackage data :=
  h_phys.proof

/-- Section-08 NSNS picture-raising data delegated to the 2D CFT state/operator
layer (see `QFT/CFT/TwoDimensional/SuperstringVertices.lean`). -/
abbrev NsnsPictureRaisingData (CftState : Type*) [Zero CftState] [SMul ℂ CftState] :=
  PhysicsLogic.QFT.CFT.TwoDimensional.NsnsPictureRaisingStateOperatorData CftState

/-- NS picture-raising package in Section 8.1, expressed using the 2D CFT
state/operator interface. -/
def NsnsPictureRaisingPackage {CftState : Type*} [Zero CftState] [SMul ℂ CftState]
    (data : NsnsPictureRaisingData CftState) : Prop :=
  PhysicsLogic.QFT.CFT.TwoDimensional.NsnsPictureRaisingStateOperatorPackage data

/-- Assumption-discharge definition for NS picture-raising package from Section 8.1. -/
theorem nsns_picture_raising_package
    {CftState : Type*} [Zero CftState] [SMul ℂ CftState]
    (data : NsnsPictureRaisingData CftState)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitNsnsPictureRaising
      (NsnsPictureRaisingPackage data)) :
    NsnsPictureRaisingPackage data := by
  exact PhysicsLogic.QFT.CFT.TwoDimensional.nsns_picture_raising_state_operator_package_via_assumption data h_phys

/-- Tree-level three-point NSNS/supergravity matching data. -/
structure NsnsThreePointSupergravityData where
  stringCoupling : DimensionlessCoupling
  gravitationalCoupling : CouplingScale
  worldsheetThreePointAmplitude : ComplexAmplitude
  einsteinHilbertKinematicValue : ComplexAmplitude
  excludesR2R3AtTree : SourceClaim
/-- Three-point NSNS package:
`κ = (π/2) g_s`, worldsheet three-point amplitude matches Einstein-Hilbert kinematics,
and no independent tree-level `R^2`/`R^3` correction survives on shell. -/
def NsnsThreePointSupergravityPackage
    (data : NsnsThreePointSupergravityData) : Prop :=
  data.stringCoupling > 0 ∧
  data.gravitationalCoupling = (Real.pi / 2) * data.stringCoupling ∧
  data.worldsheetThreePointAmplitude = data.einsteinHilbertKinematicValue ∧
  data.excludesR2R3AtTree

/-- Assumption-discharge definition for NSNS three-point supergravity-matching package from Section 8.1. -/
def nsns_three_point_supergravity_package_via_assumption
    (data : NsnsThreePointSupergravityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitNsnsThreePointSupergravity
      (NsnsThreePointSupergravityPackage data)) :
    NsnsThreePointSupergravityPackage data :=
  h_phys.proof

/-- Tree-level four-point NSNS amplitude data. -/
structure NsnsFourPointTreeData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  mandelstamS : ℝ
  mandelstamT : ℝ
  mandelstamU : ℝ
  nsKinematicTensor : ComplexAmplitude
  gammaKernel : ComplexAmplitude
  reducedAmplitude : ComplexAmplitude

/-- Four-point NSNS tree package:
`s+t+u=0` for massless external states and
`A_0 ~ (-π^2 g_s^2 α'^3 / 16) K_NS * Γ-ratio`. -/
def NsnsFourPointTreePackage (data : NsnsFourPointTreeData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCoupling > 0 ∧
  data.mandelstamS + data.mandelstamT + data.mandelstamU = 0 ∧
  data.reducedAmplitude =
    (((-(Real.pi ^ (2 : ℕ)) * data.stringCoupling ^ (2 : ℕ) *
        data.alphaPrime ^ (3 : ℕ) / 16 : ℝ) : ℂ) *
      data.nsKinematicTensor * data.gammaKernel)

/-- Assumption-discharge definition for NSNS four-point tree kernel package from Section 8.1. -/
def nsns_four_point_tree_package_via_assumption
    (data : NsnsFourPointTreeData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitNsnsFourPointTreeKernel
      (NsnsFourPointTreePackage data)) :
    NsnsFourPointTreePackage data :=
  h_phys.proof

/-- Low-energy expansion data for the four-point gamma kernel. -/
structure FourPointLowEnergyExpansionData where
  alphaPrime : StringSlope
  mandelstamS : ℝ
  mandelstamT : ℝ
  mandelstamU : ℝ
  zeta3Coefficient : DimensionlessCoefficient
  gammaKernelLeadingPole : DimensionlessCoefficient
  gammaKernelConstantTerm : DimensionlessCoefficient
  oneLoopThresholdNonanalytic : SourceClaim
/-- Low-energy expansion package:
leading supergravity pole term and the tree-level `ζ(3) α'^3 R^4` constant piece. -/
def FourPointLowEnergyExpansionPackage
    (data : FourPointLowEnergyExpansionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.mandelstamS + data.mandelstamT + data.mandelstamU = 0 ∧
  data.gammaKernelLeadingPole =
    -64 /
      (data.alphaPrime ^ (3 : ℕ) *
        data.mandelstamS * data.mandelstamT * data.mandelstamU) ∧
  data.gammaKernelConstantTerm = -2 * data.zeta3Coefficient ∧
  data.oneLoopThresholdNonanalytic

/-- Assumption-discharge definition for low-energy gamma-kernel expansion package from Section 8.1/8.5. -/
def four_point_low_energy_expansion_package_via_assumption
    (data : FourPointLowEnergyExpansionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitFourPointLowEnergyExpansion
      (FourPointLowEnergyExpansionPackage data)) :
    FourPointLowEnergyExpansionPackage data :=
  h_phys.proof

/-- Tree-level four-point RR amplitude data. -/
structure RrFourPointTreeData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  mandelstamS : ℝ
  mandelstamT : ℝ
  mandelstamU : ℝ
  rrKinematicTensor : ComplexAmplitude
  gammaKernel : ComplexAmplitude
  reducedAmplitude : ComplexAmplitude
  sphereFourRamondNeedsNoPco : SourceClaim
/-- Four-point RR tree package:
for four Ramond punctures on the sphere no PCO insertion is needed, and
`A_0 ~ (-π^2 α' g_s^2) K_R * Γ-ratio`. -/
def RrFourPointTreePackage (data : RrFourPointTreeData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCoupling > 0 ∧
  data.mandelstamS + data.mandelstamT + data.mandelstamU = 0 ∧
  data.sphereFourRamondNeedsNoPco ∧
  data.reducedAmplitude =
    (((-(Real.pi ^ (2 : ℕ)) * data.alphaPrime * data.stringCoupling ^ (2 : ℕ) : ℝ) : ℂ) *
      data.rrKinematicTensor * data.gammaKernel)

/-- Assumption-discharge definition for RR four-point tree kernel package from Section 8.1. -/
def rr_four_point_tree_package_via_assumption
    (data : RrFourPointTreeData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitRrFourPointTreeKernel
      (RrFourPointTreePackage data)) :
    RrFourPointTreePackage data :=
  h_phys.proof

/-- Genus-one NSNS spin-structure and contour data. -/
structure OneLoopNsnsSpinStructureData where
  externalCount : ℕ
  contourDimension : ℤ
  spinStructurePrefactor : ComplexAmplitude
  contourIntegral : ComplexAmplitude
  oneLoopAmplitude : ComplexAmplitude
  handlesZTwoRedundancy : SourceClaim
  oddOddUsesSeparatedPco : SourceClaim
/-- Genus-one NSNS contour package:
`dim S_{1,n,ε} = 2n`, amplitude prefactor `(i^n)/4`, plus the torus `Z_2` puncture
redundancy and odd-spin PCO-separation prescription. -/
def OneLoopNsnsSpinStructurePackage
    (data : OneLoopNsnsSpinStructureData) : Prop :=
  data.contourDimension = 2 * (data.externalCount : ℤ) ∧
  data.spinStructurePrefactor = (Complex.I ^ data.externalCount) / 4 ∧
  data.oneLoopAmplitude = data.spinStructurePrefactor * data.contourIntegral ∧
  data.handlesZTwoRedundancy ∧
  data.oddOddUsesSeparatedPco

/-- Assumption-discharge definition for one-loop NSNS spin-structure contour package from Section 8.2. -/
def one_loop_nsns_spin_structure_package_via_assumption
    (data : OneLoopNsnsSpinStructureData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitOneLoopNsnsSpinStructure
      (OneLoopNsnsSpinStructurePackage data)) :
    OneLoopNsnsSpinStructurePackage data :=
  h_phys.proof

/-- Vanishing data for low-multiplicity genus-one NSNS amplitudes. -/
structure OneLoopNsnsLowMultiplicityVanishingData where
  externalCount : ℕ
  jacobiIdentities : SourceClaim
  transversality : SourceClaim
  oneLoopAmplitude : ComplexAmplitude

/-- Low-multiplicity one-loop NSNS package:
for `n ≤ 3`, Jacobi-theta identities and transversality imply vanishing amplitude. -/
def OneLoopNsnsLowMultiplicityVanishingPackage
    (data : OneLoopNsnsLowMultiplicityVanishingData) : Prop :=
  data.externalCount ≤ 3 →
    data.jacobiIdentities ∧
    data.transversality ∧
    data.oneLoopAmplitude = 0

/-- Assumption-discharge definition for low-multiplicity one-loop NSNS vanishing package from Section 8.2. -/
def one_loop_nsns_low_multiplicity_vanishing_package_via_assumption
    (data : OneLoopNsnsLowMultiplicityVanishingData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitOneLoopNsnsVanishingLowMultiplicity
      (OneLoopNsnsLowMultiplicityVanishingPackage data)) :
    OneLoopNsnsLowMultiplicityVanishingPackage data :=
  h_phys.proof

/-- One-loop four-point NSNS data near the leading low-energy term. -/
structure OneLoopNsnsFourPointData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  nsKinematicTensor : ComplexAmplitude
  leadingModularIntegral : ℝ
  reducedAmplitude : ComplexAmplitude

/-- One-loop NSNS four-point package:
leading modular integral gives `π/6`, and the prefactor scales as
`g_s^4 /(2^10 π^2 α')`. -/
def OneLoopNsnsFourPointPackage (data : OneLoopNsnsFourPointData) : Prop :=
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.leadingModularIntegral = Real.pi / 6 ∧
  data.reducedAmplitude =
    ((((data.stringCoupling ^ (4 : ℕ)) /
        ((2 : ℝ) ^ (10 : ℕ) * Real.pi ^ (2 : ℕ) * data.alphaPrime) *
        data.leadingModularIntegral : ℝ) : ℂ) * data.nsKinematicTensor)

/-- Assumption-discharge definition for one-loop NSNS four-point leading package from Section 8.2. -/
def one_loop_nsns_four_point_package_via_assumption
    (data : OneLoopNsnsFourPointData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitOneLoopNsnsFourPointLeading
      (OneLoopNsnsFourPointPackage data)) :
    OneLoopNsnsFourPointPackage data :=
  h_phys.proof

/-- One-loop four-point RR data. -/
structure OneLoopRrFourPointData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  rrKinematicTensor : ComplexAmplitude
  bosonicIntegral : ComplexAmplitude
  reducedAmplitude : ComplexAmplitude
  ramondThetaIdentity : SourceClaim

/-- One-loop RR four-point package:
spin-structure sums simplify by Ramond theta identities and produce
the expected RR tensor structure times the bosonic torus integral. -/
def OneLoopRrFourPointPackage (data : OneLoopRrFourPointData) : Prop :=
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.ramondThetaIdentity ∧
  data.reducedAmplitude =
    (((data.stringCoupling ^ (4 : ℕ) * data.alphaPrime ^ (2 : ℕ) /
        (2 : ℝ) ^ (8 : ℕ) : ℝ) : ℂ) *
      data.rrKinematicTensor * data.bosonicIntegral)

/-- Assumption-discharge definition for one-loop RR four-point package from Section 8.3. -/
def one_loop_rr_four_point_package_via_assumption
    (data : OneLoopRrFourPointData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitOneLoopRrFourPoint
      (OneLoopRrFourPointPackage data)) :
    OneLoopRrFourPointPackage data :=
  h_phys.proof

/-- Higher-genus ghost-correlator data for `(b_λ,c_{1-λ})` and `βγ` systems. -/
structure HigherGenusGhostCorrelatorData where
  genus : ℕ
  twiceLambdaMinusOne : ℤ
  bInsertions : ℤ
  cInsertions : ℤ
  anomalyDifference : ℤ
  bcCorrelator : ComplexAmplitude
  partitionThetaPrimeFormFactor : ComplexAmplitude
  betaGammaDeltaCorrelator : ComplexAmplitude
  thetaDenominator : ComplexAmplitude

/-- Higher-genus ghost package:
ghost-number anomaly `n-m=(2λ-1)(h-1)`, factorized `bc` correlator structure,
and inverse theta-denominator structure for `⟨δ(β)δ(γ)⟩` with spurious loci. -/
def HigherGenusGhostCorrelatorPackage
    (data : HigherGenusGhostCorrelatorData) : Prop :=
  data.anomalyDifference = data.bInsertions - data.cInsertions ∧
  data.anomalyDifference =
    data.twiceLambdaMinusOne * ((data.genus : ℤ) - 1) ∧
  data.bcCorrelator = data.partitionThetaPrimeFormFactor ∧
  data.thetaDenominator ≠ 0 ∧
  data.betaGammaDeltaCorrelator = 1 / data.thetaDenominator

/-- Assumption-discharge definition for higher-genus ghost-correlator package from Section 8.4. -/
def higher_genus_ghost_correlator_package_via_assumption
    (data : HigherGenusGhostCorrelatorData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitHigherGenusGhostCorrelators
      (HigherGenusGhostCorrelatorPackage data)) :
    HigherGenusGhostCorrelatorPackage data :=
  h_phys.proof

/-- Higher-loop vacuum-amplitude data in the PCO contour formalism. -/
structure HigherLoopVacuumVanishingData where
  genus : ℕ
  holomorphicPcos : ℤ
  antiholomorphicPcos : ℤ
  correctedIntegrandBoundaryContribution : ComplexAmplitude
  boundaryIntegral : ComplexAmplitude
  vacuumAmplitude : ComplexAmplitude
  boundaryIsVerticalSlitsOnly : SourceClaim
  xiPeriodIntegralZero : SourceClaim
  supersymmetryWardIdentity : SourceClaim

/-- Higher-loop vacuum package:
for genus `h≥2`, `2h-2` PCOs per chirality, contour reduction to vertical slits,
and supersymmetry/BRST argument leading to vanishing vacuum amplitude. -/
def HigherLoopVacuumVanishingPackage
    (data : HigherLoopVacuumVanishingData) : Prop :=
  data.genus ≥ 2 ∧
  data.holomorphicPcos = 2 * (data.genus : ℤ) - 2 ∧
  data.antiholomorphicPcos = 2 * (data.genus : ℤ) - 2 ∧
  data.boundaryIntegral = data.correctedIntegrandBoundaryContribution ∧
  data.vacuumAmplitude = data.boundaryIntegral ∧
  data.boundaryIsVerticalSlitsOnly ∧
  data.xiPeriodIntegralZero ∧
  data.supersymmetryWardIdentity ∧
  data.vacuumAmplitude = 0

/-- Assumption-discharge definition for higher-loop vacuum-vanishing package from Section 8.5. -/
def higher_loop_vacuum_vanishing_package_via_assumption
    (data : HigherLoopVacuumVanishingData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitHigherLoopVacuumVanishing
      (HigherLoopVacuumVanishingPackage data)) :
    HigherLoopVacuumVanishingPackage data :=
  h_phys.proof

/-- Full four-supergraviton coupling-function data across perturbative orders. -/
structure FourGravitonCouplingFunctionData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  mandelstamS : ℝ
  mandelstamT : ℝ
  mandelstamU : ℝ
  nsKinematicTensor : ComplexAmplitude
  couplingFunction : Dimless
  fullAmplitude : ComplexAmplitude
  oneLoopAZeroShift : ℝ
  higherLoopAZeroCorrectionAbsent : SourceClaim
/-- Full four-supergraviton package:
`A_4 = const * K_NS * f(s,t;g_s)`, with the perturbative `α'^0` one-loop shift and
absence of further perturbative `α'^0` corrections. -/
def FourGravitonCouplingFunctionPackage
    (data : FourGravitonCouplingFunctionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCoupling > 0 ∧
  data.mandelstamS + data.mandelstamT + data.mandelstamU = 0 ∧
  data.fullAmplitude =
    (((Real.pi ^ (2 : ℕ) * data.stringCoupling ^ (2 : ℕ) *
        data.alphaPrime ^ (3 : ℕ) / 16 * data.couplingFunction.value : ℝ) : ℂ) *
      data.nsKinematicTensor) ∧
  data.oneLoopAZeroShift =
    data.stringCoupling ^ (2 : ℕ) /
      (3 * (2 : ℝ) ^ (7 : ℕ) * Real.pi ^ (3 : ℕ) * data.alphaPrime ^ (4 : ℕ)) ∧
  data.higherLoopAZeroCorrectionAbsent

/-- Assumption-discharge definition for full four-supergraviton coupling-function package from Section 8.5. -/
def four_graviton_coupling_function_package_via_assumption
    (data : FourGravitonCouplingFunctionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSuperExplicitFourGravitonCouplingFunction
      (FourGravitonCouplingFunctionPackage data)) :
    FourGravitonCouplingFunctionPackage data :=
  h_phys.proof

end PhysicsLogic.StringTheory
