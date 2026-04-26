import PhysicsLogic.Assumptions
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Maldacena-Wilson loop saddle-point data at strong coupling. -/
structure MaldacenaWilsonLoopSaddleData where
  adsRadius : LengthScale
  alphaPrime : StringSlope
  cutoff : LengthScale
  contourLength : LengthScale
  WorldsheetConfiguration : Type
  saddleConfiguration : WorldsheetConfiguration
  worldsheetActionFunctional :
    QFT.PathIntegral.ComplexActionFunctional WorldsheetConfiguration
  expectationValue : ComplexAmplitude

/-- Regulated holographic Wilson-loop saddle package:
`W(C) ~ exp(-(S - (R/(2π α' ε))|C|))`. -/
def MaldacenaWilsonLoopSaddlePackage
    (data : MaldacenaWilsonLoopSaddleData) : Prop :=
  data.adsRadius > 0 ∧
  data.alphaPrime > 0 ∧
  data.cutoff > 0 ∧
  data.contourLength ≥ 0 ∧
  data.expectationValue =
    Complex.exp
      (-(data.worldsheetActionFunctional.eval data.saddleConfiguration -
        (((data.adsRadius / (2 * Real.pi * data.alphaPrime * data.cutoff)) *
            data.contourLength : LengthScale) : ℂ)))

/-- Assumption-discharge definition for strong-coupling saddle package for Maldacena-Wilson loops. -/
def maldacena_wilson_loop_saddle_package_via_assumption
    (data : MaldacenaWilsonLoopSaddleData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWilsonMaldacenaLoopSaddle
      (MaldacenaWilsonLoopSaddlePackage data)) :
    MaldacenaWilsonLoopSaddlePackage data :=
  h_phys.proof

/-- Rectangular-loop quark-antiquark potential data in AdS5/CFT4. -/
structure RectangularWilsonPotentialData where
  tHooftCoupling : DimensionlessCoupling
  separation : LengthScale
  gammaQuarter : Dimless
  potential : Energy

/-- Strong-coupling rectangular-loop potential package:
`V(L) = -(4π sqrt(λ))/((Gamma(1/4))^4 L)` represented via `gammaQuarter`. -/
def RectangularWilsonPotentialPackage
    (data : RectangularWilsonPotentialData) : Prop :=
  data.tHooftCoupling > 0 ∧
  data.separation > 0 ∧
  data.gammaQuarter > 0 ∧
  data.potential =
    -(4 * Real.pi * Real.sqrt data.tHooftCoupling) /
      (data.gammaQuarter ^ (4 : ℕ) * data.separation)

/-- Assumption-discharge definition for strong-coupling quark-antiquark potential package. -/
def rectangular_wilson_potential_package_via_assumption
    (data : RectangularWilsonPotentialData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWilsonQuarkAntiquarkPotentialStrongCoupling
      (RectangularWilsonPotentialPackage data)) :
    RectangularWilsonPotentialPackage data :=
  h_phys.proof

/-- Cuspy Wilson-line data in the large Lorentzian-angle regime. -/
structure CuspLargeAngleData where
  tHooftCoupling : DimensionlessCoupling
  lorentzianAngle : Angle
  cuspAnomalousDimension : ScalingDimension
  cuspyLineDimension : ScalingDimension

/-- Large-angle cusp package:
`Gamma_cusp = sqrt(λ)/(2π)` and
`Delta_cusp(π-iC) = (1/2) Gamma_cusp C`. -/
def CuspLargeAnglePackage (data : CuspLargeAngleData) : Prop :=
  data.tHooftCoupling > 0 ∧
  data.lorentzianAngle > 0 ∧
  data.cuspAnomalousDimension =
    Real.sqrt data.tHooftCoupling / (2 * Real.pi) ∧
  data.cuspyLineDimension =
    (1 / 2 : ℝ) * data.cuspAnomalousDimension * data.lorentzianAngle

/-- Assumption-discharge definition for large-angle cusp/Wilson-line relation package. -/
def cusp_large_angle_package_via_assumption
    (data : CuspLargeAngleData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWilsonCuspLargeAngleRelation
      (CuspLargeAnglePackage data)) :
    CuspLargeAnglePackage data :=
  h_phys.proof

/-- Bremsstrahlung-function data for small-angle cusps and radiation. -/
structure BremsstrahlungFunctionData where
  tHooftCoupling : DimensionlessCoupling
  rankN : ℕ
  smallDeflectionAngle : Angle
  bremsstrahlungFunction : ScalingDimension
  cuspAnomalousDimension : ScalingDimension
  radiationCoefficient : ScalingDimension
  modifiedBesselI : ℕ → ℝ → ℝ

/-- Bremsstrahlung package:
small-angle cusp law, `A = 2π B`, and planar localization formula for `B(λ,N)`. -/
def BremsstrahlungFunctionPackage
    (data : BremsstrahlungFunctionData) : Prop :=
  data.tHooftCoupling > 0 ∧
  data.rankN > 0 ∧
  data.smallDeflectionAngle ≥ 0 ∧
  data.modifiedBesselI 1 (Real.sqrt data.tHooftCoupling) ≠ 0 ∧
  data.bremsstrahlungFunction =
    (Real.sqrt data.tHooftCoupling / (4 * Real.pi ^ (2 : ℕ))) *
      (data.modifiedBesselI 2 (Real.sqrt data.tHooftCoupling) /
        data.modifiedBesselI 1 (Real.sqrt data.tHooftCoupling)) ∧
  data.cuspAnomalousDimension =
    -data.bremsstrahlungFunction * data.smallDeflectionAngle ^ (2 : ℕ) ∧
  data.radiationCoefficient = 2 * Real.pi * data.bremsstrahlungFunction

/-- Assumption-discharge definition for bremsstrahlung-function package from cusp/radiation/localization matching. -/
def bremsstrahlung_function_package_via_assumption
    (data : BremsstrahlungFunctionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWilsonBremsstrahlungFunction
      (BremsstrahlungFunctionPackage data)) :
    BremsstrahlungFunctionPackage data :=
  h_phys.proof

/-- Witten D4-circle compactification data for holographic confinement. -/
structure WittenCompactificationData where
  adsScale : LengthScale
  capRadius : LengthScale
  circleLength : LengthScale
  gaugeCoupling5d : CouplingScale
  gaugeCoupling4d : DimensionlessCoupling
  kkMass : InvariantMass
  fermionsAreAntiperiodicOnCircle : SourceClaim
/-- Witten compactification package:
`L=(4π/3) R^(3/2) r0^(-1/2)`, `g4=g5/sqrt(L)`, `M_KK=2π/L`,
and anti-periodic fermions on the `y`-circle. -/
def WittenCompactificationPackage
    (data : WittenCompactificationData) : Prop :=
  data.adsScale > 0 ∧
  data.capRadius > 0 ∧
  data.circleLength > 0 ∧
  data.circleLength =
    (4 * Real.pi / 3) * data.adsScale * Real.sqrt data.adsScale / Real.sqrt data.capRadius ∧
  data.gaugeCoupling4d = data.gaugeCoupling5d / Real.sqrt data.circleLength ∧
  data.kkMass = 2 * Real.pi / data.circleLength ∧
  data.fermionsAreAntiperiodicOnCircle

/-- Assumption-discharge definition for Witten compactification package for the confinement model. -/
def witten_compactification_package_via_assumption
    (data : WittenCompactificationData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWittenConfinementCircleData
      (WittenCompactificationPackage data)) :
    WittenCompactificationPackage data :=
  h_phys.proof

/-- Confining-string data in Witten's holographic model. -/
structure WittenConfiningStringData where
  alphaPrime : StringSlope
  capRadius : LengthScale
  adsScale : LengthScale
  separation : LengthScale
  quarkPotential : Energy
  stringTension : TensionScale
  gaugeCoupling4d : DimensionlessCoupling
  rankN : ℕ
  kkMass : InvariantMass

/-- Witten-model confining-string package:
linear potential `V(l)=T l` and the tension relations from the background data. -/
def WittenConfiningStringPackage
    (data : WittenConfiningStringData) : Prop :=
  data.alphaPrime > 0 ∧
  data.capRadius > 0 ∧
  data.adsScale > 0 ∧
  data.separation ≥ 0 ∧
  data.stringTension =
    (1 / (2 * Real.pi * data.alphaPrime)) *
      (data.capRadius / data.adsScale) *
      Real.sqrt (data.capRadius / data.adsScale) ∧
  data.quarkPotential = data.stringTension * data.separation ∧
  data.stringTension =
    (2 * data.gaugeCoupling4d ^ (2 : ℕ) * (data.rankN : ℝ) / (27 * Real.pi)) *
      data.kkMass ^ (2 : ℕ)

/-- Assumption-discharge definition for confining-string package in Witten's holographic model. -/
def witten_confining_string_package_via_assumption
    (data : WittenConfiningStringData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringWittenConfiningStringTension
      (WittenConfiningStringPackage data)) :
    WittenConfiningStringPackage data :=
  h_phys.proof

/-- D8-holonomy data encoding chiral flavor action in Sakai-Sugimoto. -/
structure D8HolonomyChiralData (G : Type*) where
  holonomy : G
  leftBoundaryElement : G
  rightBoundaryElement : G
  transformedHolonomy : G
  hasDiagonalUNfUnbrokenSubgroup : SourceClaim
/-- Sakai-Sugimoto chiral package:
`U -> g_+ U g_-^{-1}` and diagonal `U(N_f)` unbroken subgroup tag. -/
def D8HolonomyChiralPackage {G : Type*} [Group G]
    (data : D8HolonomyChiralData G) : Prop :=
  data.transformedHolonomy =
    data.leftBoundaryElement * data.holonomy * data.rightBoundaryElement⁻¹ ∧
  data.hasDiagonalUNfUnbrokenSubgroup

/-- Assumption-discharge definition for Sakai-Sugimoto chiral-symmetry breaking package. -/
def d8_holonomy_chiral_package_via_assumption
    {G : Type*} [Group G]
    (data : D8HolonomyChiralData G)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSakaiSugimotoChiralSymmetryBreaking
      (D8HolonomyChiralPackage data)) :
    D8HolonomyChiralPackage data :=
  h_phys.proof

/-- Pion/Skyrme effective-action coefficient data in Sakai-Sugimoto. -/
structure SakaiSugimotoPionActionData where
  capRadius : LengthScale
  adsScale : LengthScale
  skyrmeBCoefficient : Dimless
  effectivePrefactor : Dimless
  skyrmeA : MassSquaredScale
  skyrmeB : Dimless
  pionDecayConstant : InvariantMass
  kineticCoefficient : MassSquaredScale

/-- Sakai-Sugimoto pion-action package:
`A = 9 r0/(4π)`, `B = c_B R^3` with model-dependent positive `c_B`,
and `kineticCoeff = (1/4) f_pi^2 = prefactor * A`. -/
def SakaiSugimotoPionActionPackage
    (data : SakaiSugimotoPionActionData) : Prop :=
  data.capRadius > 0 ∧
  data.adsScale > 0 ∧
  data.skyrmeBCoefficient > 0 ∧
  data.skyrmeA.value = 9 * data.capRadius.value / (4 * Real.pi) ∧
  data.skyrmeB.value = data.skyrmeBCoefficient.value * data.adsScale.value ^ (3 : ℕ) ∧
  data.kineticCoefficient.value = data.effectivePrefactor.value * data.skyrmeA.value ∧
  data.kineticCoefficient = (1 / 4 : ℝ) * data.pionDecayConstant ^ (2 : ℕ)

/-- Assumption-discharge definition for Sakai-Sugimoto pion/Skyrme effective-action package. -/
def sakai_sugimoto_pion_action_package_via_assumption
    (data : SakaiSugimotoPionActionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSakaiSugimotoPionSkyrmeAction
      (SakaiSugimotoPionActionPackage data)) :
    SakaiSugimotoPionActionPackage data :=
  h_phys.proof

/-- Eta-prime mass data in Sakai-Sugimoto holographic QCD. -/
structure SakaiSugimotoEtaPrimeMassData where
  tHooftAtMkk : DimensionlessCoupling
  rankN : ℕ
  flavorCount : ℕ
  kkMass : InvariantMass
  etaPrimeMassSq : MassSquaredScale

/-- Sakai-Sugimoto eta-prime package:
`m_eta'^2 = (lambda(M_KK)^2/(216 π^2)) (N_f/N) M_KK^2`. -/
def SakaiSugimotoEtaPrimeMassPackage
    (data : SakaiSugimotoEtaPrimeMassData) : Prop :=
  data.tHooftAtMkk > 0 ∧
  data.rankN > 0 ∧
  data.flavorCount > 0 ∧
  data.kkMass > 0 ∧
  data.etaPrimeMassSq =
    (data.tHooftAtMkk ^ (2 : ℕ) / (216 * Real.pi ^ (2 : ℕ))) *
      ((data.flavorCount : ℝ) / (data.rankN : ℝ)) *
      data.kkMass ^ (2 : ℕ)

/-- Assumption-discharge definition for Sakai-Sugimoto eta-prime mass package. -/
def sakai_sugimoto_eta_prime_mass_package_via_assumption
    (data : SakaiSugimotoEtaPrimeMassData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSakaiSugimotoEtaPrimeMass
      (SakaiSugimotoEtaPrimeMassPackage data)) :
    SakaiSugimotoEtaPrimeMassPackage data :=
  h_phys.proof

/-- Low-lying scalar/vector meson data from D8 fluctuation spectra. -/
structure SakaiSugimotoMesonSpectrumData where
  kkMass : InvariantMass
  scalarMass1Ratio : Dimless
  scalarMass2Ratio : Dimless
  vectorMass1Ratio : Dimless
  vectorMass2Ratio : Dimless
  scalarMass1 : InvariantMass
  scalarMass2 : InvariantMass
  vectorMass1 : InvariantMass
  vectorMass2 : InvariantMass

/-- Sakai-Sugimoto meson-spectrum package:
masses are tied to `M_KK` by dimensionless ratio inputs. -/
def SakaiSugimotoMesonSpectrumPackage
    (data : SakaiSugimotoMesonSpectrumData) : Prop :=
  data.kkMass > 0 ∧
  data.scalarMass1Ratio > 0 ∧
  data.scalarMass2Ratio > 0 ∧
  data.vectorMass1Ratio > 0 ∧
  data.vectorMass2Ratio > 0 ∧
  data.scalarMass1.value = data.scalarMass1Ratio.value * data.kkMass.value ∧
  data.scalarMass2.value = data.scalarMass2Ratio.value * data.kkMass.value ∧
  data.vectorMass1.value = data.vectorMass1Ratio.value * data.kkMass.value ∧
  data.vectorMass2.value = data.vectorMass2Ratio.value * data.kkMass.value

/-- Assumption-discharge definition for Sakai-Sugimoto hadron-spectrum package. -/
def sakai_sugimoto_meson_spectrum_package_via_assumption
    (data : SakaiSugimotoMesonSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSakaiSugimotoMesonSpectrum
      (SakaiSugimotoMesonSpectrumPackage data)) :
    SakaiSugimotoMesonSpectrumPackage data :=
  h_phys.proof

/-- Klebanov-Witten SCFT fixed-point data on the conifold branch. -/
structure KlebanovWittenConifoldData where
  anomalousDimensionAB : ScalingDimension
  operatorScalingDimension : ScalingDimension
  superpotentialRCharge : ScalingDimension
  superpotentialScalingDimension : ScalingDimension
  liesOnKlebanovWittenExactlyMarginalFamily : SourceClaim
/-- Klebanov-Witten fixed-point package:
`gamma_AB = -1/2`, quartic chiral operator dimension `3`, and exact marginality. -/
def KlebanovWittenConifoldPackage
    (data : KlebanovWittenConifoldData) : Prop :=
  data.anomalousDimensionAB = -(1 / 2 : ℝ) ∧
  data.operatorScalingDimension = 3 ∧
  data.superpotentialRCharge = 2 ∧
  data.superpotentialScalingDimension = 3 ∧
  data.liesOnKlebanovWittenExactlyMarginalFamily

/-- Assumption-discharge definition for Klebanov-Witten conifold fixed-point package. -/
def klebanov_witten_conifold_package_via_assumption
    (data : KlebanovWittenConifoldData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringKlebanovWittenMarginalConifoldData
      (KlebanovWittenConifoldPackage data)) :
    KlebanovWittenConifoldPackage data :=
  h_phys.proof

/-- AdS5 x T^{1,1} dual-geometry data for Klebanov-Witten theory. -/
structure KlebanovWittenAdSDualData where
  volumeT11 : Dimless
  stringCoupling : DimensionlessCoupling
  rankN : ℕ
  alphaPrime : StringSlope
  adsRadius : LengthScale

/-- Klebanov-Witten AdS dual package:
`vol(T11)=16π^3/27` and
`R^4 = 4π g_s N α'^2 π^3/vol(T11)`. -/
def KlebanovWittenAdSDualPackage
    (data : KlebanovWittenAdSDualData) : Prop :=
  data.volumeT11.value = (16 / 27 : ℝ) * Real.pi ^ (3 : ℕ) ∧
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.adsRadius ^ (4 : ℕ) =
    4 * Real.pi * data.stringCoupling * (data.rankN : ℝ) *
      data.alphaPrime ^ (2 : ℕ) *
      (Real.pi ^ (3 : ℕ) / data.volumeT11.value)

/-- Assumption-discharge definition for AdS5 x T^{1,1} geometric dictionary package. -/
def klebanov_witten_ads_dual_package_via_assumption
    (data : KlebanovWittenAdSDualData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringKlebanovWittenAdS5T11Duality
      (KlebanovWittenAdSDualPackage data)) :
    KlebanovWittenAdSDualPackage data :=
  h_phys.proof

/-- Klebanov-Tseytlin logarithmic effective-rank running data. -/
structure KlebanovTseytlinRunningData where
  rankN : ℕ
  fluxM : FluxQuantum
  stringCoupling : DimensionlessCoupling
  radialScale : LengthScale
  referenceScale : LengthScale
  effectiveRank : ScalingDimension

/-- KT running package:
`N_eff = N + (3/(2π)) g_s M^2 log(r/r0)`. -/
def KlebanovTseytlinRunningPackage
    (data : KlebanovTseytlinRunningData) : Prop :=
  data.referenceScale > 0 ∧
  data.radialScale > 0 ∧
  data.effectiveRank =
    (data.rankN : ℝ) +
      (3 / (2 * Real.pi)) * data.stringCoupling * data.fluxM ^ (2 : ℕ) *
        Real.log (data.radialScale / data.referenceScale)

/-- Assumption-discharge definition for Klebanov-Tseytlin effective-rank running package. -/
def klebanov_tseytlin_running_package_via_assumption
    (data : KlebanovTseytlinRunningData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringKlebanovTseytlinFluxRunning
      (KlebanovTseytlinRunningPackage data)) :
    KlebanovTseytlinRunningPackage data :=
  h_phys.proof

/-- One cascade step of Seiberg-dual rank flow in conifold gauge theories. -/
structure CascadeSeibergDualStepData where
  initialLargeRank : ℕ
  initialSmallRank : ℕ
  rankShift : ℕ
  uvTheoryHasRankPairNplusMAndN : SourceClaim
  irTheoryHasRankPairNAndNminusM : SourceClaim
/-- Cascade-step package:
rank map `(N+M,N) -> (N,N-M)` with `N>M`, encoded at label/rank level. -/
def CascadeSeibergDualStepPackage
    (data : CascadeSeibergDualStepData) : Prop :=
  data.rankShift > 0 ∧
  data.initialSmallRank > data.rankShift ∧
  data.initialLargeRank = data.initialSmallRank + data.rankShift ∧
  data.uvTheoryHasRankPairNplusMAndN ∧
  data.irTheoryHasRankPairNAndNminusM

/-- Assumption-discharge definition for Seiberg-dual step package for the RG cascade. -/
def cascade_seiberg_dual_step_package_via_assumption
    (data : CascadeSeibergDualStepData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringKlebanovCascadeSeibergDualStep
      (CascadeSeibergDualStepPackage data)) :
    CascadeSeibergDualStepPackage data :=
  h_phys.proof

/-- Warped-deformed-conifold confinement-scale data. -/
structure KlebanovStrasslerConfinementData where
  warpFactorAtTip : Dimless
  alphaPrime : StringSlope
  tipRadius : LengthScale
  tension : TensionScale
  kkMass : InvariantMass
  a0 : Dimless
  stringCoupling : DimensionlessCoupling
  fluxM : FluxQuantum
  kkMassToTensionFactor : Dimless

/-- KS confinement package:
`T = (1/(2π α')) H(0)^(-1/2)`,
`M_KK = H(0)^(-1/4) R0^{-1}`,
and the proportionality `M_KK^2 = c * T` with quoted coefficient `c`. -/
def KlebanovStrasslerConfinementPackage
    (data : KlebanovStrasslerConfinementData) : Prop :=
  data.warpFactorAtTip > 0 ∧
  data.alphaPrime > 0 ∧
  data.tipRadius > 0 ∧
  data.a0 > 0 ∧
  data.stringCoupling > 0 ∧
  data.fluxM > 0 ∧
  data.tension =
    (1 / (2 * Real.pi * data.alphaPrime)) * (1 / Real.sqrt data.warpFactorAtTip.value) ∧
  data.kkMass =
    (1 / Real.sqrt (Real.sqrt data.warpFactorAtTip.value)) / data.tipRadius ∧
  data.kkMassToTensionFactor =
    (Real.exp (Real.log 6 / 3) * Real.pi) /
      (Real.sqrt data.a0.value * data.stringCoupling * data.fluxM) ∧
  data.kkMass ^ (2 : ℕ) = data.kkMassToTensionFactor * data.tension

/-- Assumption-discharge definition for KS warped-conifold confinement package. -/
def klebanov_strassler_confinement_package_via_assumption
    (data : KlebanovStrasslerConfinementData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringKlebanovStrasslerConfinement
      (KlebanovStrasslerConfinementPackage data)) :
    KlebanovStrasslerConfinementPackage data :=
  h_phys.proof

end PhysicsLogic.StringTheory
