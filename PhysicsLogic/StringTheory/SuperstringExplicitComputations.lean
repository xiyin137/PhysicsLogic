import PhysicsLogic.StringTheory.SourceClaims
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
  /-- `d_o = n_NS + n_R/2 - 2` in the holomorphic chiral sector. -/
  holomorphicPcoCount_eq :
    holomorphicPcoCount =
      (nsPuncturesHolomorphic : ℤ) + (ramondPairsHolomorphic : ℤ) - 2
  /-- `d_o = n_NS + n_R/2 - 2` in the antiholomorphic chiral sector. -/
  antiholomorphicPcoCount_eq :
    antiholomorphicPcoCount =
      (nsPuncturesAntiholomorphic : ℤ) + (ramondPairsAntiholomorphic : ℤ) - 2
  /-- Tree-level normalization phase `i^(n-3)`. -/
  normalizationPhase_eq : normalizationPhase = Complex.I ^ (externalCount - 3)
  /-- Genus-zero amplitude as the normalized contour integral over `S_{0,n}`. -/
  amplitude_eq : amplitude = normalizationPhase * contourIntegral

/-- Section-08 NSNS picture-raising data delegated to the 2D CFT state/operator
layer (see `QFT/CFT/TwoDimensional/SuperstringVertices.lean`). -/
abbrev NsnsPictureRaisingData (CftState : Type*) [Zero CftState] [SMul ℂ CftState] :=
  PhysicsLogic.QFT.CFT.TwoDimensional.NsnsPictureRaisingStateOperatorData CftState

/-- Tree-level three-point NSNS/supergravity matching data. -/
structure NsnsThreePointSupergravityData where
  stringCoupling : DimensionlessCoupling
  gravitationalCoupling : CouplingScale
  worldsheetThreePointAmplitude : ComplexAmplitude
  einsteinHilbertKinematicValue : ComplexAmplitude
  excludesR2R3AtTree : SourceClaim
  stringCoupling_pos : stringCoupling > 0
  /-- Type-II coupling relation `κ = (π/2) g_s`. -/
  gravitationalCoupling_eq : gravitationalCoupling = (Real.pi / 2) * stringCoupling
  /-- Worldsheet three-point amplitude matches Einstein-Hilbert kinematics. -/
  worldsheetThreePointAmplitude_eq :
    worldsheetThreePointAmplitude = einsteinHilbertKinematicValue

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
  alphaPrime_pos : alphaPrime > 0
  stringCoupling_pos : stringCoupling > 0
  /-- Massless four-point Mandelstam relation `s+t+u=0`. -/
  mandelstam_sum_zero : mandelstamS + mandelstamT + mandelstamU = 0
  /-- Tree-level reduced NSNS four-point amplitude. -/
  reducedAmplitude_eq :
    reducedAmplitude =
      (((-(Real.pi ^ (2 : ℕ)) * stringCoupling ^ (2 : ℕ) *
          alphaPrime ^ (3 : ℕ) / 16 : ℝ) : ℂ) *
        nsKinematicTensor * gammaKernel)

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
  alphaPrime_pos : alphaPrime > 0
  mandelstam_sum_zero : mandelstamS + mandelstamT + mandelstamU = 0
  /-- Leading supergravity pole term in the gamma-kernel expansion. -/
  gammaKernelLeadingPole_eq :
    gammaKernelLeadingPole =
      -64 /
        (alphaPrime ^ (3 : ℕ) *
          mandelstamS * mandelstamT * mandelstamU)
  /-- Tree-level `ζ(3) α'^3 R^4` constant piece. -/
  gammaKernelConstantTerm_eq : gammaKernelConstantTerm = -2 * zeta3Coefficient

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
  alphaPrime_pos : alphaPrime > 0
  stringCoupling_pos : stringCoupling > 0
  mandelstam_sum_zero : mandelstamS + mandelstamT + mandelstamU = 0
  /-- Tree-level reduced RR four-point amplitude. -/
  reducedAmplitude_eq :
    reducedAmplitude =
      (((-(Real.pi ^ (2 : ℕ)) * alphaPrime * stringCoupling ^ (2 : ℕ) : ℝ) : ℂ) *
        rrKinematicTensor * gammaKernel)

/-- Genus-one NSNS spin-structure and contour data. -/
structure OneLoopNsnsSpinStructureData where
  externalCount : ℕ
  contourDimension : ℤ
  spinStructurePrefactor : ComplexAmplitude
  contourIntegral : ComplexAmplitude
  oneLoopAmplitude : ComplexAmplitude
  handlesZTwoRedundancy : SourceClaim
  oddOddUsesSeparatedPco : SourceClaim
  /-- Genus-one supermoduli contour dimension `dim S_{1,n,epsilon} = 2n`. -/
  contourDimension_eq : contourDimension = 2 * (externalCount : ℤ)
  /-- Genus-one NSNS spin-structure prefactor `(i^n)/4`. -/
  spinStructurePrefactor_eq : spinStructurePrefactor = (Complex.I ^ externalCount) / 4
  oneLoopAmplitude_eq : oneLoopAmplitude = spinStructurePrefactor * contourIntegral

/-- Vanishing data for low-multiplicity genus-one NSNS amplitudes. -/
structure OneLoopNsnsLowMultiplicityVanishingData where
  externalCount : ℕ
  jacobiIdentities : SourceClaim
  transversality : SourceClaim
  oneLoopAmplitude : ComplexAmplitude
  /-- For `n ≤ 3`, Jacobi-theta identities and transversality force vanishing. -/
  oneLoopAmplitude_eq_zero_of_low_multiplicity :
    externalCount ≤ 3 → oneLoopAmplitude = 0

/-- One-loop four-point NSNS data near the leading low-energy term. -/
structure OneLoopNsnsFourPointData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  nsKinematicTensor : ComplexAmplitude
  leadingModularIntegral : ℝ
  reducedAmplitude : ComplexAmplitude
  stringCoupling_pos : stringCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  leadingModularIntegral_eq : leadingModularIntegral = Real.pi / 6
  /-- Leading one-loop NSNS four-point amplitude. -/
  reducedAmplitude_eq :
    reducedAmplitude =
      ((((stringCoupling ^ (4 : ℕ)) /
          ((2 : ℝ) ^ (10 : ℕ) * Real.pi ^ (2 : ℕ) * alphaPrime) *
          leadingModularIntegral : ℝ) : ℂ) * nsKinematicTensor)

/-- One-loop four-point RR data. -/
structure OneLoopRrFourPointData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  rrKinematicTensor : ComplexAmplitude
  bosonicIntegral : ComplexAmplitude
  reducedAmplitude : ComplexAmplitude
  ramondThetaIdentity : SourceClaim
  stringCoupling_pos : stringCoupling > 0
  alphaPrime_pos : alphaPrime > 0
  /-- Leading one-loop RR four-point amplitude after spin-structure simplification. -/
  reducedAmplitude_eq :
    reducedAmplitude =
      (((stringCoupling ^ (4 : ℕ) * alphaPrime ^ (2 : ℕ) /
          (2 : ℝ) ^ (8 : ℕ) : ℝ) : ℂ) *
        rrKinematicTensor * bosonicIntegral)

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
  anomalyDifference_eq_insertions : anomalyDifference = bInsertions - cInsertions
  /-- Ghost-number anomaly `n-m=(2λ-1)(h-1)`. -/
  anomalyDifference_eq :
    anomalyDifference = twiceLambdaMinusOne * ((genus : ℤ) - 1)
  /-- Factorized `bc` correlator structure. -/
  bcCorrelator_eq : bcCorrelator = partitionThetaPrimeFormFactor
  thetaDenominator_ne_zero : thetaDenominator ≠ 0
  /-- Inverse theta-denominator structure for the `delta(beta) delta(gamma)` correlator. -/
  betaGammaDeltaCorrelator_eq : betaGammaDeltaCorrelator = 1 / thetaDenominator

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
  genus_ge_two : genus ≥ 2
  holomorphicPcos_eq : holomorphicPcos = 2 * (genus : ℤ) - 2
  antiholomorphicPcos_eq : antiholomorphicPcos = 2 * (genus : ℤ) - 2
  boundaryIntegral_eq : boundaryIntegral = correctedIntegrandBoundaryContribution
  vacuumAmplitude_eq_boundaryIntegral : vacuumAmplitude = boundaryIntegral
  /-- Supersymmetry/BRST argument leading to vanishing vacuum amplitude. -/
  vacuumAmplitude_eq_zero : vacuumAmplitude = 0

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
  alphaPrime_pos : alphaPrime > 0
  stringCoupling_pos : stringCoupling > 0
  mandelstam_sum_zero : mandelstamS + mandelstamT + mandelstamU = 0
  /-- Full four-supergraviton amplitude `A_4 = const * K_NS * f(s,t;g_s)`. -/
  fullAmplitude_eq :
    fullAmplitude =
      (((Real.pi ^ (2 : ℕ) * stringCoupling ^ (2 : ℕ) *
          alphaPrime ^ (3 : ℕ) / 16 * couplingFunction.value : ℝ) : ℂ) *
        nsKinematicTensor)
  /-- Perturbative `alpha'^0` one-loop shift. -/
  oneLoopAZeroShift_eq :
    oneLoopAZeroShift =
      stringCoupling ^ (2 : ℕ) /
        (3 * (2 : ℝ) ^ (7 : ℕ) * Real.pi ^ (3 : ℕ) * alphaPrime ^ (4 : ℕ))

end PhysicsLogic.StringTheory
