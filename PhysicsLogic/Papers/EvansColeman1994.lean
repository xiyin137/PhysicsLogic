import PhysicsLogic.Framework.CriticalCollapseScaling
import PhysicsLogic.Papers.EvansColeman1994.Singularity
import PhysicsLogic.Papers.EvansColeman1994.SingularityFields
import PhysicsLogic.Papers.EvansColeman1994.Curvature
import PhysicsLogic.Papers.EvansColeman1994.PhotonPropagation
import PhysicsLogic.Papers.EvansColeman1994.Intermediate
import PhysicsLogic.Papers.EvansColeman1994.Regularity
import PhysicsLogic.Papers.EvansColeman1994.Construction
import PhysicsLogic.Papers.EvansColeman1994.AcousticCharacteristics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Evans and Coleman 1994

This module parses Charles Evans and Jason Coleman's *Observation of Critical
Phenomena and Self-Similarity in the Gravitational Collapse of Radiation
Fluid*. It keeps the radiation-fluid Cauchy problem, threshold search,
black-hole mass fit, independently constructed continuously self-similar
solution, intermediate-asymptotic comparison, and singularity interpretation
as distinct routes.

The self-similar solution is not asymptotically flat and is used only as a
local critical-region description. The paper's naked-singularity and deep-
universality language remains qualified interpretation, not a checked
consequence of the numerical calculations. Differential-equation reduction,
regularity calculation, numerical evolution, profile comparison, and mass
fit are explicit theorem hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansColeman1994

open PhysicsLogic.Framework

universe u

structure EvansColemanTypes where
  Family : Type u
  Parameter : Type u
  Evolution : Type u
  Mass : Type u
  Exponent : Type u
  Regime : Type u
  FluidModel : Type u
  InitialData : Type u
  SelfSimilarSolution : Type u
  SimilarityIndex : Type u
  NumericalRun : Type u
  Theory : Type u
  World : Type u

abbrev SharedCriticalCollapseModel (T : EvansColemanTypes) :=
  CriticalCollapseScalingModel
    T.Family T.Parameter T.Evolution T.Mass T.Exponent T.Regime

/--
Evans and Coleman's radiation-fluid numerical threshold-and-mass-fit route.
Their independent self-similar ODE construction is deliberately not part of
this token.
-/
inductive EvansColemanCriticalCollapseDerivation where
  | radiationFluidThresholdSearchAndMassFit
deriving DecidableEq, Repr

/--
Paper-local value-level readout for the radiation-fluid family and the
critical mass fit printed on journal pp. 1782-1783. Error budgets are supplied
explicitly when interpreting the two approximation signs; the paper does not
report certified numerical tolerances.
-/
structure RadiationFluidThresholdFormulaReadout where
  selectedStrengthValue : Real
  criticalStrengthValue : Real
  selectedLengthScaleValue : Real
  selectedBlackHoleMassValue : Real
  radiationGammaValue : Real
  powerLawCoefficientValue : Real
  criticalExponentValue : Real
  initialDensityValueAt : Real -> Real -> Real
  initialPressureValueAt : Real -> Real -> Real
  initialTotalMassValueAt : Real -> Real
  massFitToleranceValue : Real
  exponentFitToleranceValue : Real

namespace RadiationFluidThresholdFormulaReadout

def massPowerLawApproximatesAt (readout : RadiationFluidThresholdFormulaReadout)
    (observed fitted : Real) : Prop :=
  0 ≤ readout.massFitToleranceValue /\ |observed - fitted| ≤ readout.massFitToleranceValue

def numericalValueApproximatesAt (readout : RadiationFluidThresholdFormulaReadout)
    (working reported : Real) : Prop :=
  0 ≤ readout.exponentFitToleranceValue /\
    |working - reported| ≤ readout.exponentFitToleranceValue

/-- The printed family uses a positive length scale. -/
def SetupFormulaDomainAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  0 < readout.selectedLengthScaleValue

/--
Journal p. 1783: `p=(gamma-1)rho`, specialized in the letter to
radiation fluid with `gamma=4/3`.
-/
def RadiationEquationOfStateAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.radiationGammaValue = (4 / 3 : Real) /\
    forall strength radius,
      readout.initialPressureValueAt strength radius =
        (readout.radiationGammaValue - 1) *
          readout.initialDensityValueAt strength radius

/--
Journal p. 1783: the initially static Gaussian family and its total-mass
normalization, in the paper's `G=c=1` units.
-/
def GaussianInitialDensityAndMassAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  (forall strength radius,
    readout.initialDensityValueAt strength radius =
      (1 / 2 : Real) *
        Real.rpow Real.pi (-(3 / 2 : Real)) *
          Real.rpow readout.selectedLengthScaleValue (-2) *
            strength *
              Real.exp
                (-(radius ^ 2 / readout.selectedLengthScaleValue ^ 2))) /\
    forall strength,
      readout.initialTotalMassValueAt strength =
        (1 / 2 : Real) * strength * readout.selectedLengthScaleValue

/-- Journal p. 1783: `eta=2M/r0` is retained separately. -/
def DimensionlessStrengthAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  forall strength,
    strength =
      2 * readout.initialTotalMassValueAt strength /
        readout.selectedLengthScaleValue

/-- The supercritical member used by the mass fit has positive gap and fit data. -/
def MassScalingFormulaDomainAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.criticalStrengthValue < readout.selectedStrengthValue /\
    0 < readout.powerLawCoefficientValue /\
      0 < readout.criticalExponentValue

/--
Journal p. 1783, Fig. 3: `M_BH ~= K(eta-eta_c)^beta` with
`beta ~= 0.36`. Neither approximation is an unconstrained predicate or an
exact equality; both consume actual nonnegative error budgets.
-/
def CriticalMassScalingAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.massPowerLawApproximatesAt
      readout.selectedBlackHoleMassValue
      (readout.powerLawCoefficientValue *
        Real.rpow
          (readout.selectedStrengthValue - readout.criticalStrengthValue)
          readout.criticalExponentValue) /\
    readout.numericalValueApproximatesAt
      readout.criticalExponentValue (36 / 100 : Real)

def SetupSourceFormulaAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.SetupFormulaDomainAt /\
    readout.RadiationEquationOfStateAt /\
      readout.GaussianInitialDensityAndMassAt /\
        readout.DimensionlessStrengthAt

def MassScalingSourceFormulaAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.MassScalingFormulaDomainAt /\
    readout.CriticalMassScalingAt

/-- The complete selected value-level threshold formula spine. -/
def SourceFormulaAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.SetupSourceFormulaAt /\
    readout.MassScalingSourceFormulaAt

theorem radiation_equation_of_state_specializes_to_one_third_density
    (readout : RadiationFluidThresholdFormulaReadout)
    (equation : readout.RadiationEquationOfStateAt) :
    forall strength radius,
      readout.initialPressureValueAt strength radius =
        readout.initialDensityValueAt strength radius / 3 := by
  intro strength radius
  rcases equation with ⟨gamma, pressure⟩
  rw [pressure strength radius, gamma]
  ring

theorem gaussian_density_is_positive_for_positive_strength
    (readout : RadiationFluidThresholdFormulaReadout)
    (domain : readout.SetupFormulaDomainAt)
    (initial : readout.GaussianInitialDensityAndMassAt)
    (strength radius : Real)
    (strengthPositive : 0 < strength) :
    0 < readout.initialDensityValueAt strength radius := by
  rw [initial.1 strength radius]
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piPowerPositive :
      0 < Real.rpow Real.pi (-(3 / 2 : Real)) :=
    Real.rpow_pos_of_pos piPositive _
  have scalePowerPositive :
      0 < Real.rpow readout.selectedLengthScaleValue (-2) :=
    Real.rpow_pos_of_pos domain _
  have exponentialPositive :
      0 <
        Real.exp
          (-(radius ^ 2 / readout.selectedLengthScaleValue ^ 2)) :=
    Real.exp_pos _
  exact
    mul_pos
      (mul_pos
        (mul_pos
          (mul_pos (by norm_num) piPowerPositive)
          scalePowerPositive)
        strengthPositive)
      exponentialPositive

theorem initial_mass_formula_reconstructs_dimensionless_strength
    (readout : RadiationFluidThresholdFormulaReadout)
    (domain : readout.SetupFormulaDomainAt)
    (initial : readout.GaussianInitialDensityAndMassAt) :
    readout.DimensionlessStrengthAt := by
  intro strength
  rw [initial.2 strength]
  have scaleNonzero : readout.selectedLengthScaleValue ≠ 0 :=
    ne_of_gt domain
  field_simp [scaleNonzero]

namespace Countermodels

/-- A named scaling output can coexist with a false printed strength law. -/
noncomputable def wrongNamedRadiationFluidScalingReadout :
    RadiationFluidThresholdFormulaReadout where
  selectedStrengthValue := 2
  criticalStrengthValue := 1
  selectedLengthScaleValue := 1
  selectedBlackHoleMassValue := 2
  radiationGammaValue := 4 / 3
  powerLawCoefficientValue := 1
  criticalExponentValue := 36 / 100
  initialDensityValueAt := fun strength radius =>
    (1 / 2 : Real) *
      Real.rpow Real.pi (-(3 / 2 : Real)) *
        Real.rpow (1 : Real) (-2) * strength *
          Real.exp (-(radius ^ 2 / (1 : Real) ^ 2))
  initialPressureValueAt := fun strength radius =>
    (1 / 3 : Real) *
      ((1 / 2 : Real) *
        Real.rpow Real.pi (-(3 / 2 : Real)) *
          Real.rpow (1 : Real) (-2) * strength *
            Real.exp (-(radius ^ 2 / (1 : Real) ^ 2)))
  initialTotalMassValueAt := fun strength => (1 / 2 : Real) * strength
  massFitToleranceValue := 0
  exponentFitToleranceValue := 0

def NamedCriticalScalingOutputAt
    (readout : RadiationFluidThresholdFormulaReadout) : Prop :=
  readout.SetupSourceFormulaAt /\
    readout.MassScalingFormulaDomainAt /\
      readout.numericalValueApproximatesAt
        readout.criticalExponentValue (36 / 100 : Real)

theorem named_critical_scaling_does_not_supply_printed_radiation_fluid_formulas :
    NamedCriticalScalingOutputAt wrongNamedRadiationFluidScalingReadout /\
      Not wrongNamedRadiationFluidScalingReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · have setupDomain :
        wrongNamedRadiationFluidScalingReadout.SetupFormulaDomainAt := by
      norm_num [SetupFormulaDomainAt, wrongNamedRadiationFluidScalingReadout]
    have equationOfState :
        wrongNamedRadiationFluidScalingReadout.RadiationEquationOfStateAt := by
      constructor
      · norm_num [wrongNamedRadiationFluidScalingReadout]
      intro strength radius
      norm_num [wrongNamedRadiationFluidScalingReadout]
    have gaussian :
        wrongNamedRadiationFluidScalingReadout.GaussianInitialDensityAndMassAt := by
      constructor
      · intro strength radius
        rfl
      intro strength
      simp [wrongNamedRadiationFluidScalingReadout]
    have dimensionless :
        wrongNamedRadiationFluidScalingReadout.DimensionlessStrengthAt :=
      initial_mass_formula_reconstructs_dimensionless_strength
        wrongNamedRadiationFluidScalingReadout setupDomain gaussian
    refine ⟨⟨setupDomain, equationOfState, gaussian, dimensionless⟩, ?_, ?_⟩
    · norm_num [MassScalingFormulaDomainAt,
        wrongNamedRadiationFluidScalingReadout]
    norm_num [numericalValueApproximatesAt, wrongNamedRadiationFluidScalingReadout]
  intro formulas
  have fit := formulas.2.2.1.2
  simp only [wrongNamedRadiationFluidScalingReadout, one_mul] at fit
  have unitGap : (2 : Real) - 1 = 1 := by norm_num
  rw [unitGap, Real.rpow_eq_pow, Real.one_rpow] at fit
  norm_num at fit

end Countermodels

end RadiationFluidThresholdFormulaReadout


/-- Fig. 3's fitted labels and two discretizations, not exact continuum parameters. -/
structure RadiationThresholdNumericalFitReadout where
  criticalStrengthValue : Real
  coarseCriticalStrengthValue : Real
  fittedCoefficientValue : Real
  criticalMassExponentValue : Real
  smallestObservedBlackHoleMassFractionValue : Real
  observedMassRangeRatioValue : Real
  coarseGridSpacingValue : Real
  fineGridSpacingValue : Real

namespace RadiationThresholdNumericalFitReadout

def RetainsPrintedCriticalSearchAndMassFit
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  readout.criticalStrengthValue = (1018828234 / 1000000000 : Real) /\
    readout.coarseCriticalStrengthValue = (10188 / 10000 : Real) /\
      readout.fittedCoefficientValue = (327 / 100 : Real) /\
        readout.criticalMassExponentValue = (9 / 25 : Real) /\
          readout.smallestObservedBlackHoleMassFractionValue = (1 / 1000 : Real) /\
            readout.observedMassRangeRatioValue = 100 /\
              readout.fineGridSpacingValue = (1 / 1000 : Real) /\
                readout.coarseGridSpacingValue = (33 / 10000 : Real) /\
                  0 < readout.fineGridSpacingValue /\
                    readout.fineGridSpacingValue < readout.coarseGridSpacingValue

noncomputable def reportedRadiationThresholdFit :
    RadiationThresholdNumericalFitReadout where
  criticalStrengthValue := 1018828234 / 1000000000
  coarseCriticalStrengthValue := 10188 / 10000
  fittedCoefficientValue := 327 / 100
  criticalMassExponentValue := 9 / 25
  smallestObservedBlackHoleMassFractionValue := 1 / 1000
  observedMassRangeRatioValue := 100
  coarseGridSpacingValue := 33 / 10000
  fineGridSpacingValue := 1 / 1000

theorem original_threshold_fit_retains_critical_strength_mass_law_and_independent_grids :
    reportedRadiationThresholdFit.RetainsPrintedCriticalSearchAndMassFit := by
  norm_num [RetainsPrintedCriticalSearchAndMassFit,
    reportedRadiationThresholdFit]

end RadiationThresholdNumericalFitReadout

/--
Finite samples used only for diagnostic tests. The archived paper supplies a
plot, not these sample functions, pointwise residuals, or error tolerances.
-/
structure FiniteRadiationMassFit where
  report : RadiationThresholdNumericalFitReadout
  sampleGaps : Finset Real
  coarseMassAtGap : Real -> Real
  fineMassAtGap : Real -> Real
  toleranceAtGap : Real -> Real

namespace FiniteRadiationMassFit

noncomputable def coarseCurve (fit : FiniteRadiationMassFit) : CriticalThresholdMassCurve where
  massAtGap := fit.coarseMassAtGap
  familyCoefficient := fit.report.fittedCoefficientValue
  exponent := fit.report.criticalMassExponentValue

noncomputable def fineCurve (fit : FiniteRadiationMassFit) : CriticalThresholdMassCurve where
  massAtGap := fit.fineMassAtGap
  familyCoefficient := fit.report.fittedCoefficientValue
  exponent := fit.report.criticalMassExponentValue

def SampleDomainAt (fit : FiniteRadiationMassFit) : Prop :=
  fit.sampleGaps.Nonempty /\
    forall gap, gap ∈ fit.sampleGaps -> 0 < gap /\ 0 ≤ fit.toleranceAtGap gap

def CoarseGridFitAt (fit : FiniteRadiationMassFit) : Prop :=
  fit.SampleDomainAt /\
    fit.coarseCurve.AbsoluteFitOn (fit.sampleGaps : Set Real) fit.toleranceAtGap

def TwoGridFitAt (fit : FiniteRadiationMassFit) : Prop :=
  fit.CoarseGridFitAt /\
    fit.fineCurve.AbsoluteFitOn (fit.sampleGaps : Set Real) fit.toleranceAtGap /\
      0 < fit.report.fineGridSpacingValue /\
        fit.report.fineGridSpacingValue < fit.report.coarseGridSpacingValue

def AllPositiveGapsFitAt (fit : FiniteRadiationMassFit) : Prop :=
  fit.fineCurve.AbsoluteFitOn (Set.Ioi 0) fit.toleranceAtGap

end FiniteRadiationMassFit

/-- Finite polar-slice geometry and a separate budget for its final-mass estimate. -/
structure PolarSliceMassReadout where
  arealRadius : Real
  radialMetric : Real
  finalBlackHoleMass : Real
  massEstimateTolerance : Real

namespace PolarSliceMassReadout

noncomputable def enclosedMass (readout : PolarSliceMassReadout) : Real :=
  readout.arealRadius / 2 * (1 - readout.radialMetric⁻¹ ^ 2)

def FiniteExteriorSliceAt (readout : PolarSliceMassReadout) : Prop :=
  0 < readout.arealRadius /\ 1 < readout.radialMetric

def EstimatesFinalMassAt (readout : PolarSliceMassReadout) : Prop :=
  0 ≤ readout.massEstimateTolerance /\
    |readout.enclosedMass - readout.finalBlackHoleMass| ≤ readout.massEstimateTolerance

theorem finite_polar_slices_remain_strictly_outside_the_horizon
    (readout : PolarSliceMassReadout) (exterior : readout.FiniteExteriorSliceAt) :
    2 * readout.enclosedMass < readout.arealRadius := by
  have inversePositive : 0 < readout.radialMetric⁻¹ := inv_pos.mpr (by linarith [exterior.2])
  have missing := mul_pos exterior.1 (sq_pos_of_pos inversePositive)
  unfold enclosedMass
  nlinarith

end PolarSliceMassReadout

/-- Actual finite comparison data and an approximate, rather than exact, departure fit. -/
structure IntermediateSimilarityReadout where
  window : Intermediate.ScaleWindow
  departureFit : Intermediate.DepartureFit
  samples : Finset (Real × Real)
  observables : Finset Intermediate.Observable
  tolerance : Intermediate.Observable -> Real

/-- Actual functions and separately supplied asymptotic amplitudes and calibration budget. -/
structure CriticalSingularityRedshiftReadout where
  limits : Singularity.Readout
  centralTrace : SingularityFields.CentralTrace
  centralClock : SingularityFields.CentralClock
  coordinateDensityAmplitude : Real
  clockAmplitude : Real
  lapseAmplitude : Real
  similarityIndexTolerance : Real

/-- Continued metric, actual photon family, fixed receiver, and free transfer amplitude. -/
structure CriticalObserverFrequencyReadout where
  spacetime : PhotonPropagation.PolarSpacetime
  photons : PhotonPropagation.PhotonFamily
  receiverRadius : Real
  transferAmplitude : Real

noncomputable def CriticalObserverFrequencyReadout.observers
    (readout : CriticalObserverFrequencyReadout) : Singularity.ObserverFrequencyFamily :=
  PhotonPropagation.endpoints readout.spacetime readout.photons

namespace CriticalSingularityRedshiftReadout

noncomputable def properDensityAmplitude (readout : CriticalSingularityRedshiftReadout) : Real :=
  readout.clockAmplitude ^ 2 * readout.coordinateDensityAmplitude

def CurvatureCalculation
    (readout : CriticalSingularityRedshiftReadout) (profile : Similarity.Profile) : Prop :=
  profile.ParameterDomain /\
    readout.centralTrace.MatchesProfile profile /\
    readout.centralClock.IsProperFor readout.centralTrace /\
    readout.centralClock.PowerScaling profile.index readout.clockAmplitude /\
    readout.centralTrace.CoordinateDensityScaling profile.index readout.coordinateDensityAmplitude /\
    SingularityFields.DensityMatches readout.limits readout.centralTrace readout.centralClock /\
    Curvature.InteriorGeometryRegular profile /\
    Curvature.ReadoutMatches readout.limits profile readout.centralClock /\
    Curvature.RadiationIdentity profile

/-- The Letter does not certify a tolerance; the margin is an explicit interpretation input. -/
def IndexCalibration (readout : CriticalSingularityRedshiftReadout) : Prop :=
  Similarity.Within readout.similarityIndexTolerance readout.limits.similarityIndex
      Similarity.originalReport.similarityIndex /\
    readout.similarityIndexTolerance < Similarity.originalReport.similarityIndex - 1

def LapseCalculation (readout : CriticalSingularityRedshiftReadout)
    (profile : Similarity.Profile) : Prop :=
  profile.ParameterDomain /\ readout.limits.similarityIndex = profile.index /\
    SingularityFields.BoundaryLapseMatches readout.limits profile /\
    readout.limits.LapseAsymptotics readout.lapseAmplitude

theorem density_asymptotics_and_radiation_geometry_establish_curvature_divergence
    (readout : CriticalSingularityRedshiftReadout) {profile : Similarity.Profile}
    (calculation : readout.CurvatureCalculation profile) : readout.limits.CurvatureDiverges := by
  rcases calculation with ⟨_, trace, proper, clockScaling, densityScaling, matched,
    _regular, curvatureMatched, geometricIdentity⟩
  have identity := Curvature.geometric_radiation_identity_passes_to_the_bound_central_readout
    readout.limits profile readout.centralTrace readout.centralClock
    trace proper matched curvatureMatched geometricIdentity
  have density := SingularityFields.a_proper_clock_and_coordinate_density_scaling_give_the_proper_density_limit
    readout.limits readout.centralTrace readout.centralClock profile.index
    readout.clockAmplitude readout.coordinateDensityAmplitude proper clockScaling densityScaling matched
  exact readout.limits.density_scaling_and_the_curvature_identity_force_divergence
    readout.properDensityAmplitude density identity

theorem source_redshift_lapse_tends_to_zero_at_the_central_singularity
    (readout : CriticalSingularityRedshiftReadout) {profile : Similarity.Profile}
    (calibration : readout.IndexCalibration)
    (calculation : readout.LapseCalculation profile) : readout.limits.LapseVanishes :=
  readout.limits.a_calibrated_index_suffices_without_equality_to_the_printed_decimal
    readout.lapseAmplitude readout.similarityIndexTolerance
    calibration.1 calibration.2 calculation.2.2.2

end CriticalSingularityRedshiftReadout

structure RadiationFluidCollapseContext (T : EvansColemanTypes) where
  radiationFluid : T.FluidModel
  gaussianInitialData : T.InitialData
  selectedFamily : T.Family
  criticalParameter : T.Parameter
  subcriticalParameter : T.Parameter
  supercriticalParameter : T.Parameter
  subcriticalEvolution : T.Evolution
  supercriticalEvolution : T.Evolution
  selectedBlackHoleMass : T.Mass
  massScalingExponent : T.Exponent
  similarityIndex : T.SimilarityIndex
  localCriticalRegime : T.Regime
  asymptoticExteriorRegime : T.Regime
  selfSimilarSolution : T.SelfSimilarSolution
  selectedRun : T.NumericalRun
  selectedTheory : T.Theory
  selectedWorld : T.World

  parameterValueAt : T.Parameter -> Real
  massValueAt : T.Mass -> Real
  exponentValueAt : T.Exponent -> Real
  similarityIndexValueAt : T.SimilarityIndex -> Real
  blackHoleMassCurveAt : T.Family -> T.Regime -> Real -> Real
  apparentHorizonRadiusValueAt : T.Evolution -> Real
  selectedLengthScaleValue : Real
  radiationGammaValue : Real
  powerLawCoefficientValue : Real
  initialDensityValueAt : Real -> Real -> Real
  initialPressureValueAt : Real -> Real -> Real
  initialTotalMassValueAt : Real -> Real
  massFitToleranceValue : Real
  exponentFitToleranceValue : Real
  criticalStrengthCalibrationToleranceValue : Real
  coefficientCalibrationToleranceValue : Real
  thresholdFormulaReadout : RadiationFluidThresholdFormulaReadout
  selfSimilarGeometryEstimates : Construction.GeometryEstimates
  thresholdNumericalFitReadout : RadiationThresholdNumericalFitReadout
  polarSliceMassReadout : PolarSliceMassReadout
  intermediateSimilarityReadoutAt :
    T.Family -> T.Parameter -> T.SelfSimilarSolution -> IntermediateSimilarityReadout
  similarityProfileAt : T.SelfSimilarSolution -> Similarity.Profile
  evolutionFieldsAt : T.Family -> Real -> Intermediate.Evolution
  criticalContinuationRadiusValue : Real
  singularityReadoutAt : T.SelfSimilarSolution -> CriticalSingularityRedshiftReadout
  observerFrequencyReadoutAt : T.SelfSimilarSolution -> CriticalObserverFrequencyReadout

  perfectFluidAt : T.FluidModel -> T.Regime -> Prop
  radiationEquationOfStateAt : T.FluidModel -> T.Regime -> Prop
  sphericallySymmetricAt : T.FluidModel -> T.Regime -> Prop
  initialDataAtRestFor : T.InitialData -> T.FluidModel -> Prop
  gaussianDensityProfileAt : T.InitialData -> T.Family -> Prop
  dimensionlessStrengthParameterizes : T.Parameter -> T.Family -> Prop
  validModelAt : T.Family -> T.Regime -> Prop
  scaleInvariantAt : T.Family -> T.Regime -> Prop
  evolutionAt : T.Evolution -> T.Family -> T.Parameter -> Prop
  belowThreshold : T.Parameter -> T.Parameter -> Prop
  aboveThreshold : T.Parameter -> T.Parameter -> Prop
  dispersesAt : T.Evolution -> T.Regime -> Prop
  formsBlackHoleAt : T.Evolution -> T.Regime -> Prop
  blackHoleMassAt : T.Evolution -> T.Mass -> T.Regime -> Prop
  thresholdSearchValidatedAt : T.Family -> T.Parameter -> T.Regime -> Prop
  numericalRunAt : T.NumericalRun -> T.Family -> T.Regime -> Prop
  horizonAvoidingSliceGivesFormationEvidenceAt :
    T.NumericalRun -> T.Evolution -> T.Regime -> Prop
  powerLawFitAt : T.Family -> T.Parameter -> T.Exponent -> T.Regime -> Prop

  asymptoticallyFlatAt : T.SelfSimilarSolution -> T.Regime -> Prop

  /-- These are statuses of the source's interpretations, not the physical truth of nakedness. -/
  nakedSingularitySuggestedAt : T.SelfSimilarSolution -> Prop
  nakedSingularityEstablishedAt : T.SelfSimilarSolution -> Prop
  criticalSetMeasureReadoutAt :
    T.Family -> Singularity.CriticalSetMeasureReadout T.InitialData
  scalarFieldExponentAgreementAt : T.Exponent -> T.Regime -> Prop
  deepGravitationalPropertyInterpretedAt : T.Exponent -> Prop
  universalExponentMathematicallyEstablishedAt : T.Exponent -> Prop

  theoryUsesCriticalCollapseModelAt :
    T.Theory -> SharedCriticalCollapseModel T -> Prop
  criticalCollapseModelRepresentsWorldAt :
    SharedCriticalCollapseModel T -> T.World -> Prop
  theorySharedClaimAt :
    T.Theory -> SharedCriticalCollapseModel T ->
      CriticalCollapseScalingClaim -> Prop
  physicalSharedClaimAt :
    T.World -> SharedCriticalCollapseModel T ->
      CriticalCollapseScalingClaim -> Prop

variable {T : EvansColemanTypes}

namespace RadiationFluidCollapseContext

def regularAtCenter (context : RadiationFluidCollapseContext T)
    (solution : T.SelfSimilarSolution) : Prop :=
  Regularity.RegularCenter (context.similarityProfileAt solution)

def regularAtSimilarityBoundary (context : RadiationFluidCollapseContext T)
    (solution : T.SelfSimilarSolution) : Prop :=
  Regularity.RegularSimilarityBoundary (context.similarityProfileAt solution)

def regularAtSonicPoint (context : RadiationFluidCollapseContext T)
    (solution : T.SelfSimilarSolution) : Prop :=
  Regularity.RegularSonicPoint (context.similarityProfileAt solution)

def SelectedRegularityAt (context : RadiationFluidCollapseContext T) : Prop :=
  context.regularAtCenter context.selfSimilarSolution /\
    context.regularAtSimilarityBoundary context.selfSimilarSolution /\
    context.regularAtSonicPoint context.selfSimilarSolution

def positiveExponent (context : RadiationFluidCollapseContext T) (exponent : T.Exponent) : Prop :=
  0 < context.exponentValueAt exponent

noncomputable def selectedThresholdMassCurve
    (context : RadiationFluidCollapseContext T) : CriticalThresholdMassCurve where
  massAtGap := fun gap => context.blackHoleMassCurveAt
    context.selectedFamily context.localCriticalRegime
      (context.parameterValueAt context.criticalParameter + gap)
  familyCoefficient := context.powerLawCoefficientValue
  exponent := context.exponentValueAt context.massScalingExponent

def vanishingMassAtThreshold (context : RadiationFluidCollapseContext T)
    (family : T.Family) (threshold : T.Parameter) (regime : T.Regime) : Prop :=
  Filter.Tendsto
    (fun gap => context.blackHoleMassCurveAt family regime
      (context.parameterValueAt threshold + gap))
    CriticalThresholdMassCurve.positiveGapApproach (nhds 0)

/-- The ideal family is separate from the finite horizon-avoiding numerical slices. -/
noncomputable def selectedPhysicalMassFamily
    (context : RadiationFluidCollapseContext T) :
    CriticalCollapseMassFamily T.Parameter T.Evolution T.Mass where
  curve := context.selectedThresholdMassCurve
  criticalValue := context.parameterValueAt context.criticalParameter
  parameterValue := context.parameterValueAt
  evolutionAt := fun evolution parameter =>
    context.evolutionAt evolution context.selectedFamily parameter
  aboveThreshold := fun parameter => context.aboveThreshold parameter context.criticalParameter
  formsBlackHole := fun evolution => context.formsBlackHoleAt evolution context.localCriticalRegime
  blackHoleMassAt := fun evolution mass =>
    context.blackHoleMassAt evolution mass context.localCriticalRegime
  massValue := context.massValueAt
  apparentHorizonRadius := context.apparentHorizonRadiusValueAt

def NearThresholdBlackHoleFamily (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedPhysicalMassFamily.NearThresholdRealization

def ArbitrarilySmallBlackHoles (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedPhysicalMassFamily.ArbitrarilySmallBlackHoles

/--
The printed threshold readout is tied to the selected supercritical member,
critical strength, length scale, black-hole mass, exponent, and initial-data
functions used by the paper-local collapse context.
-/
def ThresholdFormulaReadoutRepresentsSelectedPhysicsAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.thresholdFormulaReadout
  readout.selectedStrengthValue =
      context.parameterValueAt context.supercriticalParameter /\
    readout.criticalStrengthValue =
        context.parameterValueAt context.criticalParameter /\
      readout.selectedLengthScaleValue = context.selectedLengthScaleValue /\
        readout.selectedBlackHoleMassValue =
            context.massValueAt context.selectedBlackHoleMass /\
          readout.radiationGammaValue = context.radiationGammaValue /\
            readout.powerLawCoefficientValue =
                context.powerLawCoefficientValue /\
              readout.criticalExponentValue =
                  context.exponentValueAt context.massScalingExponent /\
                readout.initialDensityValueAt = context.initialDensityValueAt /\
                  readout.initialPressureValueAt =
                      context.initialPressureValueAt /\
                    readout.initialTotalMassValueAt =
                        context.initialTotalMassValueAt /\
                      readout.massFitToleranceValue = context.massFitToleranceValue /\
                        readout.exponentFitToleranceValue = context.exponentFitToleranceValue /\
                          context.blackHoleMassCurveAt context.selectedFamily
                              context.localCriticalRegime
                              (context.parameterValueAt context.supercriticalParameter) =
                            context.massValueAt context.selectedBlackHoleMass

def SelectedSetupFormulaPackageAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.ThresholdFormulaReadoutRepresentsSelectedPhysicsAt /\
    context.thresholdFormulaReadout.SetupSourceFormulaAt

def SelectedMassScalingFormulaPackageAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.ThresholdFormulaReadoutRepresentsSelectedPhysicsAt /\
    context.thresholdFormulaReadout.MassScalingSourceFormulaAt

def SelectedThresholdFormulaPackageAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.ThresholdFormulaReadoutRepresentsSelectedPhysicsAt /\
    context.thresholdFormulaReadout.SourceFormulaAt

/--
The printed fit labels and a separately supplied physical-parameter calibration.
The original paper does not certify these budgets; in particular, its rounded
threshold is not silently substituted for the exact continuum threshold.
-/
def SelectedPrintedThresholdNumericalFitAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.thresholdNumericalFitReadout
  readout.RetainsPrintedCriticalSearchAndMassFit /\
    0 ≤ context.criticalStrengthCalibrationToleranceValue /\
      |context.parameterValueAt context.criticalParameter - readout.criticalStrengthValue| ≤
        context.criticalStrengthCalibrationToleranceValue /\
      0 ≤ context.coefficientCalibrationToleranceValue /\
        |context.powerLawCoefficientValue - readout.fittedCoefficientValue| ≤
          context.coefficientCalibrationToleranceValue /\
        0 ≤ context.exponentFitToleranceValue /\
          |context.exponentValueAt context.massScalingExponent - readout.criticalMassExponentValue| ≤
            context.exponentFitToleranceValue

def selectedSimilarityProfile
    (context : RadiationFluidCollapseContext T) : Similarity.Profile :=
  context.similarityProfileAt context.selfSimilarSolution

def selfSimilarSolutionCalculatedAt (context : RadiationFluidCollapseContext T)
    (solution : T.SelfSimilarSolution) (index : T.SimilarityIndex) : Prop :=
  (context.similarityProfileAt solution).index = context.similarityIndexValueAt index /\
    Construction.BoundaryValueSolution (context.similarityProfileAt solution)

def SelectedCalibratedSimilarityGeometryAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  Construction.CalibratedGeometry context.selectedSimilarityProfile context.selfSimilarGeometryEstimates

def SelectedSonicCharacteristicAt (context : RadiationFluidCollapseContext T) : Prop :=
  AcousticCharacteristics.SonicPrincipalAtOne context.selectedSimilarityProfile

def selectedNearCriticalFields
    (context : RadiationFluidCollapseContext T) : Intermediate.Evolution :=
  context.evolutionFieldsAt context.selectedFamily
    (context.parameterValueAt context.supercriticalParameter)

def selectedCriticalFields
    (context : RadiationFluidCollapseContext T) : Intermediate.Evolution :=
  context.evolutionFieldsAt context.selectedFamily
    (context.parameterValueAt context.criticalParameter)

/-- The source's anticipated central limit, in the common polar coordinates and
time normalization of the two field descriptions. Fixed-xi pointwise convergence
is a disclosed reconstruction; no uniform topology is supplied by the Letter. -/
def SelectedLocalCriticalAsymptoticsAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  Intermediate.PointwisePersistence context.selectedCriticalFields context.selectedSimilarityProfile

theorem local_asymptotics_give_the_selected_critical_field_limits
    (context : RadiationFluidCollapseContext T)
    (localLimit : context.SelectedLocalCriticalAsymptoticsAt)
    (coordinate : Real) (positiveCoordinate : 0 < coordinate) :
    Intermediate.CriticalApproach (Intermediate.similarityRay context.selectedSimilarityProfile coordinate) /\
      ∀ observable, Filter.Tendsto
        (fun parameter => context.selectedCriticalFields.observable context.selectedSimilarityProfile
          observable (-parameter)
          (context.selectedSimilarityProfile.scale * parameter ^ context.selectedSimilarityProfile.index *
            coordinate))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Intermediate.profileObservable context.selectedSimilarityProfile observable coordinate)) := by
  exact ⟨Intermediate.similarity_rays_really_approach_the_critical_point
    _ localLimit.1 coordinate positiveCoordinate,
    Intermediate.pointwise_persistence_gives_rescaled_field_limits
      _ _ localLimit coordinate positiveCoordinate⟩

def selectedIntermediateReadout
    (context : RadiationFluidCollapseContext T) : IntermediateSimilarityReadout :=
  context.intermediateSimilarityReadoutAt context.selectedFamily context.supercriticalParameter
    context.selfSimilarSolution

def SelectedIntermediateDataBindingsAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.selectedIntermediateReadout
  readout.window.initial = context.selectedLengthScaleValue /\
    readout.departureFit.gap = |context.parameterValueAt context.supercriticalParameter -
      context.parameterValueAt context.criticalParameter| /\
    readout.departureFit.coefficient = context.powerLawCoefficientValue /\
    readout.departureFit.exponent = context.exponentValueAt context.massScalingExponent /\
    readout.window.departure = readout.departureFit.actualDeparture /\
    context.selectedSimilarityProfile.index = context.similarityIndexValueAt context.similarityIndex /\
    readout.departureFit.gap < context.criticalContinuationRadiusValue /\
    readout.observables = {.radialMetric}

def selectedSingularityReadout
    (context : RadiationFluidCollapseContext T) : CriticalSingularityRedshiftReadout :=
  context.singularityReadoutAt context.selfSimilarSolution

def SelectedCurvatureCalculationAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedSingularityReadout.CurvatureCalculation context.selectedSimilarityProfile

def SelectedIndexCalibrationAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedSingularityReadout.IndexCalibration

def SelectedLapseCalculationAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedSingularityReadout.limits.similarityIndex =
      context.similarityIndexValueAt context.similarityIndex /\
    context.selectedSingularityReadout.LapseCalculation context.selectedSimilarityProfile

def SelectedSingularityFieldBindingsAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.selectedSingularityReadout
  readout.centralTrace.MatchesProfile context.selectedSimilarityProfile /\
    readout.centralClock.IsProperFor readout.centralTrace /\
    SingularityFields.DensityMatches readout.limits readout.centralTrace readout.centralClock /\
    SingularityFields.BoundaryLapseMatches readout.limits context.selectedSimilarityProfile /\
    readout.limits.similarityIndex = context.selectedSimilarityProfile.index /\
    Curvature.InteriorGeometryRegular context.selectedSimilarityProfile /\
    Curvature.ReadoutMatches readout.limits context.selectedSimilarityProfile readout.centralClock

def SelectedSingularityLimitsAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedSingularityReadout.limits.CurvatureDiverges /\
    context.selectedSingularityReadout.limits.LapseVanishes /\
      0 < Similarity.lapseExponentFromIndex
        (context.similarityIndexValueAt context.similarityIndex) /\
      context.SelectedSingularityFieldBindingsAt

def selectedObserverFrequencyReadout
    (context : RadiationFluidCollapseContext T) : CriticalObserverFrequencyReadout :=
  context.observerFrequencyReadoutAt context.selfSimilarSolution

/-- A reconstructed sufficient transport obligation, not a calculation supplied by the Letter. -/
def SelectedObserverTransportAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedObserverFrequencyReadout.spacetime.ExtendsProfile context.selectedSimilarityProfile /\
    PhotonPropagation.FamilyPropagates context.selectedObserverFrequencyReadout.spacetime
      context.selectedObserverFrequencyReadout.photons context.selectedObserverFrequencyReadout.receiverRadius /\
    context.selectedObserverFrequencyReadout.observers.TransferControlled
      context.selectedObserverFrequencyReadout.transferAmplitude

def SelectedPhotonPropagationAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.selectedObserverFrequencyReadout
  readout.spacetime.ExtendsProfile context.selectedSimilarityProfile /\
    PhotonPropagation.FamilyPropagates readout.spacetime readout.photons readout.receiverRadius /\
    Filter.Eventually (fun radius => 0 < ((readout.photons radius).position 1).1)
      Singularity.positiveApproach

def SelectedObservedRedshiftAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedObserverFrequencyReadout.observers.FrequencyRatioVanishes /\
    context.selectedObserverFrequencyReadout.observers.InfiniteRedshift /\
    context.SelectedPhotonPropagationAt

theorem lapse_and_observer_transport_establish_infinite_redshift
    (context : RadiationFluidCollapseContext T)
    (calibration : context.SelectedIndexCalibrationAt)
    (lapse : context.SelectedLapseCalculationAt)
    (transport : context.SelectedObserverTransportAt) : context.SelectedObservedRedshiftAt := by
  have physical := PhotonPropagation.propagated_endpoints_are_physical
    context.selectedObserverFrequencyReadout.spacetime context.selectedObserverFrequencyReadout.photons
    context.selectedObserverFrequencyReadout.receiverRadius transport.2.1
  have matched := PhotonPropagation.propagated_emission_uses_the_selected_boundary_lapse
    context.selectedObserverFrequencyReadout.spacetime context.selectedObserverFrequencyReadout.photons
    context.selectedObserverFrequencyReadout.receiverRadius context.selectedSimilarityProfile
    context.selectedSingularityReadout.limits transport.2.1 transport.1 lapse.2.2.2.1
  have observed := context.selectedObserverFrequencyReadout.observers
    |>.a_vanishing_lapse_and_controlled_transfer_give_observed_infinite_redshift
      context.selectedSingularityReadout.limits
      context.selectedObserverFrequencyReadout.transferAmplitude
      physical matched
      (context.selectedSingularityReadout
        |>.source_redshift_lapse_tends_to_zero_at_the_central_singularity calibration lapse.2)
      transport.2.2
  exact ⟨observed.1, observed.2, transport.1, transport.2.1,
    PhotonPropagation.reception_from_the_similarity_boundary_requires_future_geometry
      context.selectedObserverFrequencyReadout.spacetime context.selectedObserverFrequencyReadout.photons
      context.selectedObserverFrequencyReadout.receiverRadius transport.2.1⟩

theorem calculated_curvature_and_lapse_asymptotics_establish_the_selected_limits
    (context : RadiationFluidCollapseContext T)
    (curvature : context.SelectedCurvatureCalculationAt)
    (calibration : context.SelectedIndexCalibrationAt)
    (lapse : context.SelectedLapseCalculationAt) : context.SelectedSingularityLimitsAt := by
  refine ⟨context.selectedSingularityReadout
      |>.density_asymptotics_and_radiation_geometry_establish_curvature_divergence curvature,
    context.selectedSingularityReadout
      |>.source_redshift_lapse_tends_to_zero_at_the_central_singularity calibration lapse.2, ?_, ?_⟩
  · rw [← lapse.1]
    exact Similarity.an_index_above_one_has_a_positive_lapse_exponent _
      (Similarity.calibration_with_a_margin_keeps_the_actual_index_above_one
        _ _ _ calibration.1 calibration.2)
  · exact ⟨curvature.2.1, curvature.2.2.1, curvature.2.2.2.2.2.1,
      lapse.2.2.2.1, lapse.2.2.1,
      curvature.2.2.2.2.2.2.1, curvature.2.2.2.2.2.2.2.1⟩

def FluidAndInitialDataSetup
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.perfectFluidAt context.radiationFluid context.localCriticalRegime /\
    context.radiationEquationOfStateAt
        context.radiationFluid context.localCriticalRegime /\
      context.sphericallySymmetricAt
          context.radiationFluid context.localCriticalRegime /\
        context.initialDataAtRestFor
            context.gaussianInitialData context.radiationFluid /\
          context.gaussianDensityProfileAt
              context.gaussianInitialData context.selectedFamily /\
            context.dimensionlessStrengthParameterizes
                context.criticalParameter context.selectedFamily /\
              context.SelectedSetupFormulaPackageAt

def NumericalReliabilityScope
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.numericalRunAt
      context.selectedRun context.selectedFamily context.localCriticalRegime /\
    context.horizonAvoidingSliceGivesFormationEvidenceAt
      context.selectedRun context.supercriticalEvolution
        context.localCriticalRegime /\
      context.polarSliceMassReadout.FiniteExteriorSliceAt /\
        context.polarSliceMassReadout.EstimatesFinalMassAt /\
          context.polarSliceMassReadout.finalBlackHoleMass =
            context.massValueAt context.selectedBlackHoleMass

def ThresholdSetup (context : RadiationFluidCollapseContext T) : Prop :=
  context.FluidAndInitialDataSetup /\
    context.NumericalReliabilityScope /\
      context.validModelAt context.selectedFamily context.localCriticalRegime /\
        context.scaleInvariantAt
            context.selectedFamily context.localCriticalRegime /\
          context.evolutionAt context.subcriticalEvolution
              context.selectedFamily context.subcriticalParameter /\
            context.belowThreshold context.subcriticalParameter
                context.criticalParameter /\
              context.evolutionAt context.supercriticalEvolution
                  context.selectedFamily context.supercriticalParameter /\
                context.aboveThreshold context.supercriticalParameter
                    context.criticalParameter /\
                  context.thresholdSearchValidatedAt context.selectedFamily
                    context.criticalParameter context.localCriticalRegime

def ThresholdOutcomeCalculation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.ThresholdSetup ->
    context.dispersesAt context.subcriticalEvolution
        context.localCriticalRegime /\
      context.formsBlackHoleAt context.supercriticalEvolution
        context.localCriticalRegime

def MassScalingCalculation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.ThresholdSetup ->
    context.blackHoleMassAt context.supercriticalEvolution
        context.selectedBlackHoleMass context.localCriticalRegime /\
      context.powerLawFitAt context.selectedFamily context.criticalParameter
          context.massScalingExponent context.localCriticalRegime /\
        context.positiveExponent context.massScalingExponent /\
          context.SelectedMassScalingFormulaPackageAt /\
            context.SelectedPrintedThresholdNumericalFitAt

theorem threshold_setup_retains_selected_initial_data_formula_package
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup) :
    context.SelectedSetupFormulaPackageAt := by
  rcases setup with
    ⟨⟨_perfect, _radiation, _spherical, _rest, _gaussian,
      _strength, formulaPackage⟩, _numerical, _rest⟩
  exact formulaPackage

theorem mass_scaling_calculation_retains_selected_formula_package
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.SelectedMassScalingFormulaPackageAt := by
  rcases calculation setup with
    ⟨_mass, _powerLaw, _positiveExponent, formulaPackage, _sourceFit⟩
  exact formulaPackage

theorem threshold_fit_retains_original_critical_strength_coefficient_and_grids
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.SelectedPrintedThresholdNumericalFitAt := by
  rcases calculation setup with
    ⟨_mass, _powerLaw, _positiveExponent, _formulaPackage, sourceFit⟩
  exact sourceFit

theorem threshold_and_mass_scaling_retain_selected_formula_package
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.SelectedThresholdFormulaPackageAt := by
  have setupPackage :=
    context.threshold_setup_retains_selected_initial_data_formula_package setup
  have massPackage :=
    context.mass_scaling_calculation_retains_selected_formula_package
      setup calculation
  exact ⟨setupPackage.1, setupPackage.2, massPackage.2⟩

theorem threshold_and_mass_scaling_retain_printed_radiation_fluid_formulas
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation) :
    context.thresholdFormulaReadout.SourceFormulaAt :=
  (context.threshold_and_mass_scaling_retain_selected_formula_package
    setup calculation).2

def VanishingMassBridge
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedThresholdMassCurve.ControlledRelativeFit /\
    context.NearThresholdBlackHoleFamily

theorem relative_extrapolation_derives_the_actual_radiation_threshold_mass_limit
    (context : RadiationFluidCollapseContext T)
    (positive : context.positiveExponent context.massScalingExponent)
    (control : context.selectedThresholdMassCurve.ControlledRelativeFit) :
    context.vanishingMassAtThreshold context.selectedFamily
      context.criticalParameter context.localCriticalRegime :=
  context.selectedThresholdMassCurve.controlled_relative_fit_forces_zero_threshold_mass positive control

theorem radiation_source_inputs_exhibit_nonvacuous_threshold_mass_scaling
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (calculation : context.MassScalingCalculation)
    (extrapolation : context.VanishingMassBridge) :
    context.selectedPhysicalMassFamily.NonvacuousThresholdMassScalingAt := by
  have package := context.mass_scaling_calculation_retains_selected_formula_package setup calculation
  rcases package.1 with ⟨_parameter, _critical, _scale, _mass, _gamma, coefficient, _rest⟩
  have coefficientPositive : 0 < context.powerLawCoefficientValue := by
    rw [← coefficient]
    exact package.2.1.2.1
  exact context.selectedPhysicalMassFamily.controlled_scaling_and_realization_give_nonvacuous_threshold_masses
    coefficientPositive (calculation setup).2.2.1 extrapolation.1 extrapolation.2

/-- Exact raw premises realizing Evans and Coleman's typed shared route. -/
def EvansColemanCriticalCollapseDerivationObtains
    (context : RadiationFluidCollapseContext T) :
    EvansColemanCriticalCollapseDerivation -> Prop
  | .radiationFluidThresholdSearchAndMassFit =>
      context.ThresholdSetup /\
        context.ThresholdOutcomeCalculation /\
          context.MassScalingCalculation /\
            context.VanishingMassBridge

def SelfSimilarConstructionSetup
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedSimilarityProfile.ParameterDomain /\
    context.selectedSimilarityProfile.index = context.similarityIndexValueAt context.similarityIndex /\
    context.radiationGammaValue = (4 / 3 : Real) /\
    (context.asymptoticallyFlatAt context.selfSimilarSolution context.asymptoticExteriorRegime ->
      context.selectedSimilarityProfile.RadialMetricApproachesUnity)

def SelfSimilarConstructionCalculation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.SelfSimilarConstructionSetup ->
    context.selectedSimilarityProfile.PositiveFields /\
      Construction.ReductionCalculation context.selectedSimilarityProfile /\
      Construction.ReducedSystem context.selectedSimilarityProfile /\
      context.SelectedRegularityAt /\
      context.selfSimilarGeometryEstimates.ActualTail context.selectedSimilarityProfile /\
      context.selfSimilarGeometryEstimates.Calibrated context.selectedSimilarityProfile

theorem the_construction_calculation_solves_the_selected_boundary_value_problem
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation) :
    context.selfSimilarSolutionCalculatedAt context.selfSimilarSolution context.similarityIndex := by
  have outputs := calculation setup
  exact ⟨setup.2.1,
    Construction.reduced_solution_and_boundary_conditions_give_a_physical_solution
      context.selectedSimilarityProfile setup.1 outputs.1 outputs.2.1 outputs.2.2.1 outputs.2.2.2.1⟩

theorem self_similar_route_retains_sonic_regular_eigenvalue_and_nonflat_asymptotics
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation) :
    context.SelectedCalibratedSimilarityGeometryAt := by
  have outputs := calculation setup
  exact Construction.actual_profile_and_calibrated_tail_give_the_geometry
    _ _ setup.1 outputs.1 outputs.2.2.2.2.1 outputs.2.2.2.2.2

theorem the_constructed_similarity_index_is_admissible
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation) :
    Construction.AdmissibleIndex (context.similarityIndexValueAt context.similarityIndex) := by
  have solved := context.the_construction_calculation_solves_the_selected_boundary_value_problem
    setup calculation
  exact ⟨context.selectedSimilarityProfile, solved.1, solved.2⟩

theorem the_constructed_sonic_surface_is_a_fluid_characteristic
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation) :
    context.SelectedSonicCharacteristicAt := by
  have outputs := calculation setup
  have sonic : Regularity.RegularSonicPoint context.selectedSimilarityProfile :=
    outputs.2.2.2.1.2.2
  exact AcousticCharacteristics.the_sonic_similarity_surface_is_an_actual_ingoing_fluid_characteristic
    context.selectedSimilarityProfile setup.1 outputs.1 sonic.2.2.2.2.2

theorem calibrated_similarity_construction_excludes_asymptotic_flatness
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation) :
    ¬ context.asymptoticallyFlatAt context.selfSimilarSolution context.asymptoticExteriorRegime := by
  have geometry := context.self_similar_route_retains_sonic_regular_eigenvalue_and_nonflat_asymptotics
    setup calculation
  exact fun flat => Construction.calibrated_geometry_rejects_the_flat_radial_tail
    _ _ geometry (setup.2.2.2 flat)

/-- The source anticipates local asymptotic relevance; nonflatness alone does not
establish correspondence with a collapse evolution. This remains an explicit
author-expectation hypothesis. -/
def LocalSimilarityScopeBridge
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selfSimilarSolutionCalculatedAt
      context.selfSimilarSolution context.similarityIndex ->
    ¬context.asymptoticallyFlatAt
        context.selfSimilarSolution context.asymptoticExteriorRegime ->
      context.SelectedLocalCriticalAsymptoticsAt

def IntermediateAsymptoticCalculation
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.selectedIntermediateReadout
  context.SelectedIntermediateDataBindingsAt /\ readout.departureFit.Approximate /\
    Intermediate.ObservedAgreement context.selectedNearCriticalFields context.selectedSimilarityProfile
      readout.window readout.samples readout.observables readout.tolerance /\
    Intermediate.ObservedLaterDeparture context.selectedNearCriticalFields context.selectedSimilarityProfile
      readout.window readout.samples readout.observables readout.tolerance

def SelectedTransientSimilarityAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  let readout := context.selectedIntermediateReadout
  context.SelectedIntermediateDataBindingsAt /\ readout.departureFit.Approximate /\
    context.parameterValueAt context.supercriticalParameter ≠
      context.parameterValueAt context.criticalParameter /\
    Intermediate.ObservedTransientComparison context.selectedNearCriticalFields
      context.selectedSimilarityProfile readout.window readout.samples readout.observables readout.tolerance

def selectedContinuationFamily
    (context : RadiationFluidCollapseContext T) : Intermediate.ContinuationFamily where
  fieldsAt := context.evolutionFieldsAt context.selectedFamily
  profile := context.selectedSimilarityProfile
  criticalStrength := context.parameterValueAt context.criticalParameter
  neighborhoodRadius := context.criticalContinuationRadiusValue

/-- The precise-critical fixed-profile limit is an independent author expectation,
not a consequence of finite samples at a nonzero threshold gap. -/
def PreciselyCriticalContinuationExpectation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.selectedContinuationFamily.OnlyCriticalPersists

theorem critical_continuation_uses_the_same_local_field_limit
    (context : RadiationFluidCollapseContext T)
    (continuation : context.PreciselyCriticalContinuationExpectation) :
    context.SelectedLocalCriticalAsymptoticsAt :=
  continuation.2.2.1

theorem near_critical_calculation_has_a_nonzero_actual_parameter_gap
    (context : RadiationFluidCollapseContext T)
    (calculation : context.IntermediateAsymptoticCalculation) :
    context.parameterValueAt context.supercriticalParameter ≠
      context.parameterValueAt context.criticalParameter := by
  intro equal
  have positive := calculation.2.1.1
  rw [calculation.1.2.1, equal, sub_self, abs_zero] at positive
  exact lt_irrefl _ positive

def SelectedNoncriticalNonpersistenceAt
    (context : RadiationFluidCollapseContext T) : Prop :=
  ¬ Intermediate.PointwisePersistence context.selectedNearCriticalFields context.selectedSimilarityProfile

theorem noncritical_nonpersistence_requires_the_separate_continuation_expectation
    (context : RadiationFluidCollapseContext T)
    (calculation : context.IntermediateAsymptoticCalculation)
    (continuation : context.PreciselyCriticalContinuationExpectation) :
    context.SelectedNoncriticalNonpersistenceAt := by
  have nearby : |context.parameterValueAt context.supercriticalParameter -
      context.parameterValueAt context.criticalParameter| < context.criticalContinuationRadiusValue := by
    rw [← calculation.1.2.1]
    exact calculation.1.2.2.2.2.2.2.1
  exact context.selectedContinuationFamily.noncritical_persistence_is_excluded continuation
    (context.parameterValueAt context.supercriticalParameter) nearby
    (context.near_critical_calculation_has_a_nonzero_actual_parameter_gap calculation)

def QualifiedSingularityInterpretation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.nakedSingularitySuggestedAt context.selfSimilarSolution /\
    ¬context.nakedSingularityEstablishedAt context.selfSimilarSolution

/-- An explicit expectation hypothesis for a selected measure, not a derived measure theorem. -/
def CriticalSetZeroMeasureExpectation
    (context : RadiationFluidCollapseContext T) : Prop :=
  (context.criticalSetMeasureReadoutAt context.selectedFamily).HasZeroMeasure

def CrossModelExponentInterpretation
    (context : RadiationFluidCollapseContext T) : Prop :=
  context.scalarFieldExponentAgreementAt
      context.massScalingExponent context.localCriticalRegime /\
    context.deepGravitationalPropertyInterpretedAt
        context.massScalingExponent /\
      ¬context.universalExponentMathematicallyEstablishedAt
        context.massScalingExponent

def toSharedCriticalCollapseContext
    (context : RadiationFluidCollapseContext T) :
    CriticalCollapseScalingContext
      T.Family T.Parameter T.Evolution T.Mass T.Exponent T.Regime where
  selectedFamily := context.selectedFamily
  selectedThreshold := context.criticalParameter
  selectedSubcriticalParameter := context.subcriticalParameter
  selectedSupercriticalParameter := context.supercriticalParameter
  selectedSubcriticalEvolution := context.subcriticalEvolution
  selectedSupercriticalEvolution := context.supercriticalEvolution
  selectedFittedBlackHoleMass := context.selectedBlackHoleMass
  selectedExponent := context.massScalingExponent
  selectedRegime := context.localCriticalRegime
  evolutionAt := context.evolutionAt
  validAt := context.validModelAt
  scaleFreeAt := context.scaleInvariantAt
  belowThreshold := context.belowThreshold
  aboveThreshold := context.aboveThreshold
  dispersesAt := context.dispersesAt
  formsBlackHoleAt := context.formsBlackHoleAt
  blackHoleMassAt := context.blackHoleMassAt
  thresholdSearchValidatedAt := context.thresholdSearchValidatedAt
  powerLawFitAt := context.powerLawFitAt
  positiveExponent := context.positiveExponent
  vanishingMassAtThreshold := context.vanishingMassAtThreshold

def selectedCriticalCollapseModel
    (context : RadiationFluidCollapseContext T) :
    SharedCriticalCollapseModel T :=
  context.toSharedCriticalCollapseContext.modelAt

def QualifiedCriticalScaling (context : RadiationFluidCollapseContext T) : Prop :=
  (context.toSharedCriticalCollapseContext
    |>.EstablishedCriticalCollapseScalingAt context.selectedCriticalCollapseModel) /\
      context.selectedPhysicalMassFamily.NonvacuousThresholdMassScalingAt

theorem critical_collapse_model_retains_paper_semantics
    (context : RadiationFluidCollapseContext T) :
    context.toSharedCriticalCollapseContext
      |>.SelectedCriticalCollapseScalingSemanticsAt
        context.selectedCriticalCollapseModel :=
  rfl

def toSharedCriticalCollapseInterpretation
    (context : RadiationFluidCollapseContext T) :
    CriticalCollapseScalingInterpretation
      T.Theory T.World T.Family T.Parameter T.Evolution T.Mass
        T.Exponent T.Regime where
  theoryUsesCriticalCollapseModel :=
    context.theoryUsesCriticalCollapseModelAt
  criticalCollapseModelRepresentsWorld :=
    context.criticalCollapseModelRepresentsWorldAt
  theoryClaim := context.theorySharedClaimAt
  physicalClaim := context.physicalSharedClaimAt

theorem paper_inputs_make_shared_threshold_setup
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup) :
    context.toSharedCriticalCollapseContext.ThresholdSetupAt
      context.selectedCriticalCollapseModel := by
  exact
    ⟨rfl, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.2.2⟩

theorem shared_setup_recovers_paper_threshold_setup
    (context : RadiationFluidCollapseContext T)
    (fluidSetup : context.FluidAndInitialDataSetup)
    (numerical : context.NumericalReliabilityScope)
    (sharedSetup :
      context.toSharedCriticalCollapseContext.ThresholdSetupAt
        context.selectedCriticalCollapseModel) :
    context.ThresholdSetup :=
  ⟨fluidSetup, numerical,
    sharedSetup.2.1, sharedSetup.2.2.1,
    sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
    sharedSetup.2.2.2.2.2.1,
    sharedSetup.2.2.2.2.2.2.1,
    sharedSetup.2.2.2.2.2.2.2⟩

theorem paper_outcome_calculation_realizes_shared_calculation
    (context : RadiationFluidCollapseContext T)
    (fluidSetup : context.FluidAndInitialDataSetup)
    (numerical : context.NumericalReliabilityScope)
    (calculation : context.ThresholdOutcomeCalculation) :
    context.toSharedCriticalCollapseContext.ThresholdOutcomeCalculationAt
      context.selectedCriticalCollapseModel := by
  intro sharedSetup
  exact calculation
    (context.shared_setup_recovers_paper_threshold_setup
      fluidSetup numerical ⟨rfl, sharedSetup⟩)

theorem paper_mass_fit_realizes_shared_calculation
    (context : RadiationFluidCollapseContext T)
    (fluidSetup : context.FluidAndInitialDataSetup)
    (numerical : context.NumericalReliabilityScope)
    (calculation : context.MassScalingCalculation) :
    context.toSharedCriticalCollapseContext.MassScalingCalculationAt
      context.selectedCriticalCollapseModel := by
  intro sharedSetup
  rcases calculation
      (context.shared_setup_recovers_paper_threshold_setup
        fluidSetup numerical ⟨rfl, sharedSetup⟩) with
    ⟨mass, powerLaw, positiveExponent, _formulaPackage, _sourceFit⟩
  exact ⟨mass, powerLaw, positiveExponent⟩

theorem paper_limit_bridge_realizes_shared_bridge
    (context : RadiationFluidCollapseContext T)
    (bridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext.VanishingMassBridgeAt
      context.selectedCriticalCollapseModel := by
  intro _fit positive
  exact context.relative_extrapolation_derives_the_actual_radiation_threshold_mass_limit positive bridge.1

theorem radiation_fluid_inputs_make_shared_route_applicable
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.CriticalCollapseScalingRouteApplicableAt
        context.selectedCriticalCollapseModel := by
  apply
    context.toSharedCriticalCollapseContext
      |>.inputs_make_critical_collapse_scaling_route_applicable
  · exact context.paper_inputs_make_shared_threshold_setup setup
  · exact
      context.paper_outcome_calculation_realizes_shared_calculation
        setup.1 setup.2.1 outcomeCalculation
  · exact
      context.paper_mass_fit_realizes_shared_calculation
        setup.1 setup.2.1 massCalculation
  · exact context.paper_limit_bridge_realizes_shared_bridge limitBridge

/--
The original radiation-fluid numerical calculation realizes the shared route
explanation without consuming the independent self-similar construction.
-/
theorem
    evans_coleman_source_inputs_realize_structural_critical_collapse_scaling_explanation
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.RouteStructuralCriticalCollapseScalingExplanationAt
        context.selectedCriticalCollapseModel := by
  exact
    context.toSharedCriticalCollapseContext
      |>.applicable_route_realizes_structural_critical_collapse_scaling_explanation
        (context.radiation_fluid_inputs_make_shared_route_applicable
          setup outcomeCalculation massCalculation limitBridge)

/--
The same raw premises realize the source-sensitive explanation with the
distinct radiation-fluid derivation token.
-/
theorem
    evans_coleman_source_inputs_realize_source_structural_critical_collapse_scaling_explanation
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.SourceStructuralCriticalCollapseScalingExplanationAt
        context.selectedCriticalCollapseModel
          .radiationFluidThresholdSearchAndMassFit
            context.EvansColemanCriticalCollapseDerivationObtains := by
  have route :=
    context.radiation_fluid_inputs_make_shared_route_applicable
      setup outcomeCalculation massCalculation limitBridge
  exact
    context.toSharedCriticalCollapseContext
      |>.source_derivation_and_applicable_route_realize_structural_critical_collapse_scaling_explanation
        .radiationFluidThresholdSearchAndMassFit
          context.EvansColemanCriticalCollapseDerivationObtains
            ⟨setup, outcomeCalculation, massCalculation, limitBridge⟩ route

theorem radiation_fluid_inputs_establish_shared_scaling
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.toSharedCriticalCollapseContext
      |>.EstablishedCriticalCollapseScalingAt
        context.selectedCriticalCollapseModel :=
  context.toSharedCriticalCollapseContext
    |>.applicable_route_establishes_critical_collapse_scaling
      (context.radiation_fluid_inputs_make_shared_route_applicable
        setup outcomeCalculation massCalculation limitBridge)

theorem
    radiation_fluid_inputs_exhibit_nonvacuous_shared_critical_collapse_scaling
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge) :
    context.selectedCriticalCollapseModel
      |>.NonvacuousCriticalCollapseScalingAt :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_exhibits_nonvacuous_critical_collapse_scaling
      (context.radiation_fluid_inputs_establish_shared_scaling
        setup outcomeCalculation massCalculation limitBridge)

theorem established_radiation_fluid_scaling_realizes_every_shared_claim
    (context : RadiationFluidCollapseContext T)
    (established :
      context.toSharedCriticalCollapseContext
        |>.EstablishedCriticalCollapseScalingAt
          context.selectedCriticalCollapseModel) :
    forall claim,
      context.toSharedCriticalCollapseContext
        |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_realizes_every_shared_claim established

theorem evans_coleman_model_inputs_establish_theory_model_grounding
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (theoryUse :
      context.theoryUsesCriticalCollapseModelAt context.selectedTheory
        context.selectedCriticalCollapseModel)
    (worldRepresentation :
      context.criticalCollapseModelRepresentsWorldAt
        context.selectedCriticalCollapseModel context.selectedWorld)
    (theoryTransfer :
      forall claim,
        context.toSharedCriticalCollapseContext
            |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim ->
          context.theorySharedClaimAt context.selectedTheory
            context.selectedCriticalCollapseModel claim)
    (worldTransfer :
      forall claim,
        context.toSharedCriticalCollapseContext
            |>.ClaimHoldsAt context.selectedCriticalCollapseModel claim ->
          context.physicalSharedClaimAt context.selectedWorld
            context.selectedCriticalCollapseModel claim) :
    context.toSharedCriticalCollapseContext.TheoryModelGroundingAt
      context.toSharedCriticalCollapseInterpretation
      context.selectedTheory context.selectedWorld
      context.selectedCriticalCollapseModel := by
  apply
    context.toSharedCriticalCollapseContext
      |>.theory_model_inputs_establish_grounding
        context.toSharedCriticalCollapseInterpretation
  · exact context.critical_collapse_model_retains_paper_semantics
  · exact context.paper_inputs_make_shared_threshold_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem radiation_fluid_inputs_establish_grounded_shared_scaling
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge)
    (grounding :
      context.toSharedCriticalCollapseContext.TheoryModelGroundingAt
        context.toSharedCriticalCollapseInterpretation
        context.selectedTheory context.selectedWorld
        context.selectedCriticalCollapseModel) :
    context.toSharedCriticalCollapseContext
      |>.TheoryModelGroundedCriticalCollapseScalingAt
        context.toSharedCriticalCollapseInterpretation
        context.selectedTheory context.selectedWorld
        context.selectedCriticalCollapseModel :=
  context.toSharedCriticalCollapseContext
    |>.established_scaling_and_grounding_establish_grounded_result
      (context.radiation_fluid_inputs_establish_shared_scaling
        setup outcomeCalculation massCalculation limitBridge)
      grounding

theorem grounded_radiation_fluid_scaling_transfers_every_shared_claim
    (context : RadiationFluidCollapseContext T)
    (grounded :
      context.toSharedCriticalCollapseContext
        |>.TheoryModelGroundedCriticalCollapseScalingAt
          context.toSharedCriticalCollapseInterpretation
          context.selectedTheory context.selectedWorld
          context.selectedCriticalCollapseModel) :
    forall claim,
      (context.toSharedCriticalCollapseContext
        |>.toTheoryModelContext context.toSharedCriticalCollapseInterpretation
        |>.theoryEntails
          (CriticalCollapseScalingContext.criticalCollapseTheoryAt
            context.selectedTheory context.selectedCriticalCollapseModel)
          claim ()) /\
        (context.toSharedCriticalCollapseContext
          |>.toTheoryModelContext
            context.toSharedCriticalCollapseInterpretation
          |>.trueIn
            (CriticalCollapseScalingContext.criticalCollapseWorldAt
              context.selectedWorld context.selectedCriticalCollapseModel)
            claim ()) :=
  context.toSharedCriticalCollapseContext
    |>.grounded_scaling_transfers_all_claims_to_theory_and_world grounded

theorem regularity_calculation_constructs_local_self_similar_solution
    (context : RadiationFluidCollapseContext T)
    (setup : context.SelfSimilarConstructionSetup)
    (calculation : context.SelfSimilarConstructionCalculation)
    (notAsymptoticallyFlat :
      ¬context.asymptoticallyFlatAt
        context.selfSimilarSolution context.asymptoticExteriorRegime)
    (scopeBridge : context.LocalSimilarityScopeBridge) :
    context.selfSimilarSolutionCalculatedAt
        context.selfSimilarSolution context.similarityIndex /\
      ¬context.asymptoticallyFlatAt
          context.selfSimilarSolution context.asymptoticExteriorRegime /\
        context.SelectedLocalCriticalAsymptoticsAt /\
        context.SelectedRegularityAt := by
  have calculated := context.the_construction_calculation_solves_the_selected_boundary_value_problem
    setup calculation
  have localRepresentation :=
    scopeBridge calculated notAsymptoticallyFlat
  exact
    ⟨calculated, notAsymptoticallyFlat, localRepresentation, (calculation setup).2.2.2.1⟩

theorem finite_numerical_comparison_establishes_transient_similarity
    (context : RadiationFluidCollapseContext T)
    (calculation : context.IntermediateAsymptoticCalculation) :
    context.SelectedTransientSimilarityAt := by
  exact ⟨calculation.1, calculation.2.1,
    context.near_critical_calculation_has_a_nonzero_actual_parameter_gap calculation,
    Intermediate.observed_comparisons_and_departure_exhibit_a_transient_window
      _ _ _ _ _ _ calculation.2.2.1 calculation.2.2.2⟩

theorem radiation_fluid_inputs_establish_qualified_critical_scaling
    (context : RadiationFluidCollapseContext T)
    (setup : context.ThresholdSetup)
    (outcomes : context.ThresholdOutcomeCalculation)
    (calculation : context.MassScalingCalculation)
    (extrapolation : context.VanishingMassBridge) : context.QualifiedCriticalScaling :=
  ⟨context.radiation_fluid_inputs_establish_shared_scaling setup outcomes calculation extrapolation,
    context.radiation_source_inputs_exhibit_nonvacuous_threshold_mass_scaling setup calculation extrapolation⟩

structure PaperConclusions
    (context : RadiationFluidCollapseContext T) : Prop where
  sharedScaling :
    context.toSharedCriticalCollapseContext
      |>.EstablishedCriticalCollapseScalingAt
        context.selectedCriticalCollapseModel
  nonvacuousThresholdMassScaling :
    context.selectedPhysicalMassFamily.NonvacuousThresholdMassScalingAt
  thresholdFormulaPackage :
    context.SelectedThresholdFormulaPackageAt
  thresholdFitSourceFormulas :
    context.SelectedPrintedThresholdNumericalFitAt
  selfSimilarGeometrySourceFormulas :
    context.SelectedCalibratedSimilarityGeometryAt
  actualRegularity :
    context.SelectedRegularityAt
  actualSonicCharacteristic :
    context.SelectedSonicCharacteristicAt
  transientSimilarity :
    context.SelectedTransientSimilarityAt
  criticalPersistenceUnderExpectation :
    context.PreciselyCriticalContinuationExpectation
  noncriticalNonpersistenceUnderExpectation :
    context.SelectedNoncriticalNonpersistenceAt
  singularityLimits :
    context.SelectedSingularityLimitsAt
  observedRedshiftUnderTransport :
    context.SelectedObservedRedshiftAt
  selfSimilarSolutionCalculated :
    context.selfSimilarSolutionCalculatedAt context.selfSimilarSolution
      context.similarityIndex
  localSelfSimilarSolution :
    context.SelectedLocalCriticalAsymptoticsAt
  notGlobalAsymptoticModel :
    ¬context.asymptoticallyFlatAt
      context.selfSimilarSolution context.asymptoticExteriorRegime
  singularitySuggestedNotEstablished :
    context.nakedSingularitySuggestedAt context.selfSimilarSolution /\
      ¬context.nakedSingularityEstablishedAt context.selfSimilarSolution
  criticalSetNullUnderExpectation :
    context.CriticalSetZeroMeasureExpectation
  crossModelExponentAgreement :
    context.scalarFieldExponentAgreementAt context.massScalingExponent
      context.localCriticalRegime
  exponentAgreementInterpretedNotProved :
    context.deepGravitationalPropertyInterpretedAt
        context.massScalingExponent /\
      ¬context.universalExponentMathematicallyEstablishedAt
        context.massScalingExponent

theorem paper_conclusions_from_independent_routes
    (context : RadiationFluidCollapseContext T)
    (thresholdSetup : context.ThresholdSetup)
    (outcomeCalculation : context.ThresholdOutcomeCalculation)
    (massCalculation : context.MassScalingCalculation)
    (limitBridge : context.VanishingMassBridge)
    (selfSimilarSetup : context.SelfSimilarConstructionSetup)
    (selfSimilarCalculation : context.SelfSimilarConstructionCalculation)
    (localScope : context.LocalSimilarityScopeBridge)
    (intermediateCalculation : context.IntermediateAsymptoticCalculation)
    (criticalContinuation : context.PreciselyCriticalContinuationExpectation)
    (curvatureCalculation : context.SelectedCurvatureCalculationAt)
    (indexCalibration : context.SelectedIndexCalibrationAt)
    (lapseCalculation : context.SelectedLapseCalculationAt)
    (observerTransport : context.SelectedObserverTransportAt)
    (singularity : context.QualifiedSingularityInterpretation)
    (criticalSetExpectation : context.CriticalSetZeroMeasureExpectation)
    (exponentInterpretation : context.CrossModelExponentInterpretation) :
    PaperConclusions context := by
  have shared :=
    context.radiation_fluid_inputs_establish_qualified_critical_scaling
      thresholdSetup outcomeCalculation massCalculation limitBridge
  have thresholdFormulaPackage :=
    context.threshold_and_mass_scaling_retain_selected_formula_package
      thresholdSetup massCalculation
  have localResult :=
    context.regularity_calculation_constructs_local_self_similar_solution
      selfSimilarSetup selfSimilarCalculation
      (context.calibrated_similarity_construction_excludes_asymptotic_flatness
        selfSimilarSetup selfSimilarCalculation) localScope
  have intermediate :=
    context.finite_numerical_comparison_establishes_transient_similarity
      intermediateCalculation
  exact
    { sharedScaling := shared.1
      nonvacuousThresholdMassScaling := shared.2
      thresholdFormulaPackage := thresholdFormulaPackage
      thresholdFitSourceFormulas :=
        context.threshold_fit_retains_original_critical_strength_coefficient_and_grids
          thresholdSetup massCalculation
      selfSimilarGeometrySourceFormulas :=
        context.self_similar_route_retains_sonic_regular_eigenvalue_and_nonflat_asymptotics
          selfSimilarSetup selfSimilarCalculation
      actualRegularity := localResult.2.2.2
      actualSonicCharacteristic :=
        context.the_constructed_sonic_surface_is_a_fluid_characteristic selfSimilarSetup selfSimilarCalculation
      transientSimilarity := intermediate
      criticalPersistenceUnderExpectation := criticalContinuation
      noncriticalNonpersistenceUnderExpectation :=
        context.noncritical_nonpersistence_requires_the_separate_continuation_expectation
          intermediateCalculation criticalContinuation
      singularityLimits :=
        context.calculated_curvature_and_lapse_asymptotics_establish_the_selected_limits
          curvatureCalculation indexCalibration lapseCalculation
      observedRedshiftUnderTransport :=
        context.lapse_and_observer_transport_establish_infinite_redshift
          indexCalibration lapseCalculation observerTransport
      selfSimilarSolutionCalculated := localResult.1
      localSelfSimilarSolution := localResult.2.2.1
      notGlobalAsymptoticModel := localResult.2.1
      singularitySuggestedNotEstablished :=
        singularity
      criticalSetNullUnderExpectation := criticalSetExpectation
      crossModelExponentAgreement := exponentInterpretation.1
      exponentAgreementInterpretedNotProved :=
        ⟨exponentInterpretation.2.1, exponentInterpretation.2.2⟩ }

end RadiationFluidCollapseContext

namespace Countermodels

/-- Local similarity, criticality, and fitted matter exponents. -/
structure ReducedRadiationCriticalScopeReadout where
  profile : Similarity.Profile
  evolution : Intermediate.Evolution
  comparisonTime : Real
  radiationExponent : Real
  scalarExponent : Real
  exponentAgreementTolerance : Real
  matterExponentAt : Nat → Real

def HasLocalSelfSimilarCriticalRegion
    (readout : ReducedRadiationCriticalScopeReadout) : Prop :=
  Intermediate.PointwisePersistence readout.evolution readout.profile

/-- A necessary radial condition only, not a full definition of asymptotic flatness. -/
def HasFlatRadialTailAtComparisonTime
    (readout : ReducedRadiationCriticalScopeReadout) : Prop :=
  Filter.Tendsto (readout.evolution.radialMetric readout.comparisonTime) Filter.atTop (nhds 1)

def HasNumericallyAgreeingMatterExponents
    (readout : ReducedRadiationCriticalScopeReadout) : Prop :=
  readout.radiationExponent = 9 / 25 ∧
    readout.scalarExponent = 37 / 100 ∧
    0 < readout.exponentAgreementTolerance ∧
    |readout.radiationExponent - readout.scalarExponent| ≤
      readout.exponentAgreementTolerance

def HasMathematicallyUniversalMatterExponent
    (readout : ReducedRadiationCriticalScopeReadout) : Prop :=
  ∀ matterFamily : Nat,
    readout.matterExponentAt matterFamily = readout.radiationExponent

noncomputable def radiationCriticalScopeBoundary :
    ReducedRadiationCriticalScopeReadout where
  profile := Construction.calibratedKinematicProfile
  evolution := Intermediate.metricPerturbation Construction.calibratedKinematicProfile
    (fun time => time ^ 2)
  comparisonTime := -1
  radiationExponent := 9 / 25
  scalarExponent := 37 / 100
  exponentAgreementTolerance := 1 / 50
  matterExponentAt := fun matterFamily =>
    if matterFamily = 0 then 9 / 25
    else if matterFamily = 1 then 37 / 100 else 1 / 2

theorem a_local_self_similar_critical_region_need_not_have_a_flat_radial_tail :
    HasLocalSelfSimilarCriticalRegion radiationCriticalScopeBoundary ∧
      ¬HasFlatRadialTailAtComparisonTime radiationCriticalScopeBoundary := by
  constructor
  · apply Intermediate.a_vanishing_metric_perturbation_retains_pointwise_profile_persistence
    · norm_num [Similarity.Profile.ParameterDomain, Construction.calibratedKinematicProfile]
    · simpa using
        ((tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_neg.tendsto (0 : Real))).pow 2)
  · intro flat
    have tail : Filter.Tendsto
        (radiationCriticalScopeBoundary.evolution.radialMetric
          radiationCriticalScopeBoundary.comparisonTime)
        Filter.atTop (nhds (31 / 15 : Real)) := by
      convert (tendsto_const_nhds : Filter.Tendsto (fun _ : Real => (31 / 15 : Real))
        Filter.atTop (nhds (31 / 15 : Real))) using 1
      norm_num [radiationCriticalScopeBoundary, Intermediate.metricPerturbation,
        Construction.calibratedKinematicProfile]
    have impossible := tendsto_nhds_unique tail flat
    norm_num at impossible

theorem local_profile_convergence_does_not_assert_exact_field_equality :
    HasLocalSelfSimilarCriticalRegion radiationCriticalScopeBoundary /\
      radiationCriticalScopeBoundary.evolution.radialMetric (-1) 1 ≠
        radiationCriticalScopeBoundary.profile.radialMetric
          (radiationCriticalScopeBoundary.profile.coordinate (-1) 1) := by
  refine ⟨a_local_self_similar_critical_region_need_not_have_a_flat_radial_tail.1, ?_⟩
  norm_num [radiationCriticalScopeBoundary, Intermediate.metricPerturbation,
    Construction.calibratedKinematicProfile]

theorem numerical_exponent_agreement_does_not_prove_universal_exponent :
    HasNumericallyAgreeingMatterExponents radiationCriticalScopeBoundary ∧
      ¬HasMathematicallyUniversalMatterExponent
        radiationCriticalScopeBoundary := by
  constructor
  · norm_num [HasNumericallyAgreeingMatterExponents,
      radiationCriticalScopeBoundary]
  · intro universal
    have otherMatter := universal 2
    norm_num [radiationCriticalScopeBoundary] at otherMatter

def HasRadiationSoundSpeed
    (profile : Similarity.Profile) : Prop :=
  Similarity.Profile.radiationSoundSpeed ^ 2 = (1 / 3 : Real) /\
    profile.ParameterDomain /\ profile.PositiveFields /\
    ∀ time radius, profile.pressure time radius = profile.density time radius / 3

def HasRegularSimilarityCenter
    (profile : Similarity.Profile) : Prop := Regularity.RegularCenter profile

def HasRegularAcousticSonicPoint
    (profile : Similarity.Profile) : Prop := Regularity.RegularSonicPoint profile

def HasCalibratedSimilarityIndex
    (profile : Similarity.Profile) : Prop :=
  Similarity.Within (1 / 500) profile.index Similarity.originalReport.similarityIndex

def HasAsymptoticallyFlatSimilarityMetric
    (profile : Similarity.Profile) : Prop :=
  profile.RadialMetricApproachesUnity

def HasVanishingAsymptoticMassRatio
    (profile : Similarity.Profile) : Prop :=
  Filter.Tendsto profile.massRatio Filter.atTop (nhds 0)

theorem radiation_equation_of_state_does_not_impose_acoustic_sonic_regularity :
    HasRadiationSoundSpeed Regularity.centerRegularProfile /\
      ¬HasRegularAcousticSonicPoint Regularity.centerRegularProfile := by
  exact ⟨⟨Real.sq_sqrt (by norm_num), Regularity.center_profile_has_actual_radiation_kinematics⟩,
    Regularity.a_regular_center_does_not_impose_the_sonic_condition.2⟩

theorem regularity_at_the_center_does_not_imply_sonic_point_regularity :
    HasRegularSimilarityCenter Regularity.centerRegularProfile /\
      ¬HasRegularAcousticSonicPoint Regularity.centerRegularProfile :=
  Regularity.a_regular_center_does_not_impose_the_sonic_condition

theorem regular_acoustic_sonic_point_does_not_select_the_nonlinear_eigenvalue :
    HasRegularAcousticSonicPoint Regularity.sonicButUncalibratedProfile /\
      ¬ Similarity.Within (1 / 1000) Regularity.sonicButUncalibratedProfile.index
        Similarity.originalReport.similarityIndex :=
  Regularity.acoustic_sonic_regularity_does_not_select_the_reported_index

def HasMassExponentAsSimilarityIndex
    (profile : Similarity.Profile)
    (fit : RadiationThresholdNumericalFitReadout) : Prop :=
  profile.index = fit.criticalMassExponentValue

theorem calibrated_similarity_index_is_not_the_black_hole_mass_exponent :
    HasCalibratedSimilarityIndex Construction.calibratedKinematicProfile /\
      ¬HasMassExponentAsSimilarityIndex
        Construction.calibratedKinematicProfile
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit := by
  norm_num [HasCalibratedSimilarityIndex, HasMassExponentAsSimilarityIndex,
    Construction.calibratedKinematicProfile, Similarity.Within, Similarity.originalReport,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]

theorem calibrated_profile_geometry_does_not_have_a_flat_radial_tail :
    Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates /\
      ¬HasAsymptoticallyFlatSimilarityMetric
        Construction.calibratedKinematicProfile :=
  Construction.the_profile_geometry_rejects_a_flat_radial_tail

theorem metric_derived_nonzero_mass_tail_excludes_zero_ratio :
    Construction.CalibratedGeometry Construction.calibratedKinematicProfile Construction.sampleEstimates /\
      ¬HasVanishingAsymptoticMassRatio
        Construction.calibratedKinematicProfile :=
  Construction.the_metric_derived_mass_tail_is_not_zero

def HasPositiveCriticalThreshold
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  0 < readout.criticalStrengthValue

def HasPrintedCriticalThreshold
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  readout.criticalStrengthValue = (1018828234 / 1000000000 : Real)

def HasPrintedBlackHoleMassExponent
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  readout.criticalMassExponentValue = (9 / 25 : Real)

def HasPrintedBlackHoleMassCoefficient
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  readout.fittedCoefficientValue = (327 / 100 : Real)

def HasCoarseGridMassFit
    (readout : FiniteRadiationMassFit) : Prop := readout.CoarseGridFitAt

def HasIndependentTwoGridMassFit
    (readout : FiniteRadiationMassFit) : Prop := readout.TwoGridFitAt

def HasObservedTwoDecadeMassScaling
    (readout : RadiationThresholdNumericalFitReadout) : Prop :=
  readout.observedMassRangeRatioValue = 100 /\
    readout.smallestObservedBlackHoleMassFractionValue =
      (1 / 1000 : Real)

def HasBeyondObservedRangeMassScaling
    (readout : FiniteRadiationMassFit) : Prop := readout.AllPositiveGapsFitAt

noncomputable def wrongPositiveCriticalThreshold :
    RadiationThresholdNumericalFitReadout :=
  { RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit with
    criticalStrengthValue := 1 }

noncomputable def wrongBlackHoleMassCoefficient :
    RadiationThresholdNumericalFitReadout :=
  { RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit with
    fittedCoefficientValue := 1 }

noncomputable def finiteSampleMassProfile (gap : Real) : Real :=
  (327 / 100 : Real) * |gap| ^ (9 / 25 : Real) + ((gap - 1) * (gap - 2)) ^ 2

/-- Synthetic functions with two exact samples, not digitized source measurements. -/
noncomputable def syntheticFiniteMassFit : FiniteRadiationMassFit where
  report := RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit
  sampleGaps := {1, 2}
  coarseMassAtGap := finiteSampleMassProfile
  fineMassAtGap := finiteSampleMassProfile
  toleranceAtGap := fun _ => 0

theorem synthetic_two_point_data_satisfy_both_finite_grid_fits :
    syntheticFiniteMassFit.TwoGridFitAt := by
  have domain : syntheticFiniteMassFit.SampleDomainAt := by
    norm_num [FiniteRadiationMassFit.SampleDomainAt, syntheticFiniteMassFit]
  have coarse : syntheticFiniteMassFit.coarseCurve.AbsoluteFitOn
      (syntheticFiniteMassFit.sampleGaps : Set Real) syntheticFiniteMassFit.toleranceAtGap := by
    intro gap selected
    have cases : gap = 1 ∨ gap = 2 := by simpa [syntheticFiniteMassFit] using selected
    rcases cases with rfl | rfl <;>
      norm_num [FiniteRadiationMassFit.coarseCurve, syntheticFiniteMassFit,
        finiteSampleMassProfile, CriticalThresholdMassCurve.fittedMass,
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]
    all_goals rfl
  refine ⟨⟨domain, coarse⟩, coarse, ?_, ?_⟩ <;>
    norm_num [syntheticFiniteMassFit, RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]

noncomputable def unconfirmedFineGridMassFit : FiniteRadiationMassFit :=
  { syntheticFiniteMassFit with fineMassAtGap := fun gap => finiteSampleMassProfile gap + 1 }

theorem a_positive_critical_strength_does_not_supply_the_published_threshold :
    HasPositiveCriticalThreshold wrongPositiveCriticalThreshold /\
      ¬HasPrintedCriticalThreshold wrongPositiveCriticalThreshold := by
  norm_num [HasPositiveCriticalThreshold, HasPrintedCriticalThreshold,
    wrongPositiveCriticalThreshold,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]

theorem the_mass_exponent_does_not_supply_the_fitted_mass_coefficient :
    HasPrintedBlackHoleMassExponent wrongBlackHoleMassCoefficient /\
      ¬HasPrintedBlackHoleMassCoefficient wrongBlackHoleMassCoefficient := by
  norm_num [HasPrintedBlackHoleMassExponent, HasPrintedBlackHoleMassCoefficient,
    wrongBlackHoleMassCoefficient,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]

theorem one_discretization_scale_does_not_supply_a_second_mass_fit :
    HasCoarseGridMassFit unconfirmedFineGridMassFit /\
      ¬HasIndependentTwoGridMassFit unconfirmedFineGridMassFit := by
  refine ⟨synthetic_two_point_data_satisfy_both_finite_grid_fits.1, ?_⟩
  intro twoGrids
  have firstSample := twoGrids.2.1 1 (by simp [unconfirmedFineGridMassFit, syntheticFiniteMassFit])
  norm_num [FiniteRadiationMassFit.fineCurve, unconfirmedFineGridMassFit,
    syntheticFiniteMassFit, finiteSampleMassProfile, CriticalThresholdMassCurve.fittedMass,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit] at firstSample
  exact (by norm_num : (1 : Real) ≠ 0) firstSample

theorem two_observed_mass_decades_do_not_supply_an_all_scale_mass_law :
    (HasObservedTwoDecadeMassScaling syntheticFiniteMassFit.report /\
      syntheticFiniteMassFit.TwoGridFitAt) /\
      ¬HasBeyondObservedRangeMassScaling syntheticFiniteMassFit := by
  refine ⟨⟨?_, synthetic_two_point_data_satisfy_both_finite_grid_fits⟩, ?_⟩
  · norm_num [HasObservedTwoDecadeMassScaling, syntheticFiniteMassFit,
      RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]
  intro allGaps
  have thirdSample := allGaps 3 (by norm_num)
  norm_num [FiniteRadiationMassFit.fineCurve, syntheticFiniteMassFit,
    finiteSampleMassProfile, CriticalThresholdMassCurve.fittedMass,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit] at thirdSample
  exact (by norm_num : (4 : Real) ≠ 0) thirdSample

theorem two_exact_finite_grid_fits_do_not_establish_a_zero_threshold_mass :
    syntheticFiniteMassFit.TwoGridFitAt /\
      ¬syntheticFiniteMassFit.fineCurve.VanishesAtThreshold := by
  refine ⟨synthetic_two_point_data_satisfy_both_finite_grid_fits, ?_⟩
  have continuous : Continuous finiteSampleMassProfile := by
    unfold finiteSampleMassProfile
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num : (0 : Real) ≤ 9 / 25)))).add (by fun_prop)
  have limit : Filter.Tendsto syntheticFiniteMassFit.fineCurve.massAtGap
      CriticalThresholdMassCurve.positiveGapApproach (nhds 4) := by
    have raw : Filter.Tendsto finiteSampleMassProfile
        CriticalThresholdMassCurve.positiveGapApproach (nhds (finiteSampleMassProfile 0)) :=
      (continuous.tendsto (0 : Real)).mono_left nhdsWithin_le_nhds
    have value : finiteSampleMassProfile 0 = 4 := by
      norm_num [finiteSampleMassProfile, Real.zero_rpow]
      exact zero_add (4 : Real)
    rw [value] at raw
    exact raw
  intro zeroLimit
  haveI : CriticalThresholdMassCurve.positiveGapApproach.NeBot := by
    unfold CriticalThresholdMassCurve.positiveGapApproach
    infer_instance
  have impossible := tendsto_nhds_unique zeroLimit limit
  norm_num at impossible

noncomputable def finitePolarSliceExample : PolarSliceMassReadout where
  arealRadius := 1
  radialMetric := 2
  finalBlackHoleMass := 1 / 2
  massEstimateTolerance := 1 / 8

theorem a_finite_mass_estimator_is_not_an_exact_apparent_horizon :
    (finitePolarSliceExample.FiniteExteriorSliceAt /\
      finitePolarSliceExample.EstimatesFinalMassAt) /\
      ¬(2 * finitePolarSliceExample.enclosedMass = finitePolarSliceExample.arealRadius) := by
  constructor
  · norm_num [PolarSliceMassReadout.FiniteExteriorSliceAt, PolarSliceMassReadout.EstimatesFinalMassAt,
      PolarSliceMassReadout.enclosedMass, finitePolarSliceExample]
  · exact ne_of_lt (finitePolarSliceExample.finite_polar_slices_remain_strictly_outside_the_horizon
      (by norm_num [PolarSliceMassReadout.FiniteExteriorSliceAt, finitePolarSliceExample]))

theorem a_positive_threshold_error_budget_does_not_identify_the_exact_critical_point
    (budget : Real) (positive : 0 < budget) :
    exists workingThreshold : Real,
      |workingThreshold - RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue| < budget /\
        workingThreshold ≠ RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue := by
  let reported := RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue
  refine ⟨reported + budget / 2, ?_, ?_⟩
  · have difference : reported + budget / 2 - reported = budget / 2 := by ring
    change |reported + budget / 2 - reported| < budget
    rw [difference, abs_of_pos (by positivity)]
    linarith
  · change reported + budget / 2 ≠ reported
    linarith

noncomputable def calibratedThresholdExample : Real :=
  RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue + 1 / 1000000000000

theorem a_calibrated_printed_threshold_need_not_be_exact :
    |calibratedThresholdExample -
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue| <
      (1 / 10000000000 : Real) /\
      calibratedThresholdExample ≠
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit.criticalStrengthValue := by
  norm_num [calibratedThresholdExample, RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]


def HasMassExponentDeterminedRedshift
    (profile : Similarity.Profile)
    (fit : RadiationThresholdNumericalFitReadout) : Prop :=
  Similarity.lapseExponentFromIndex profile.index =
    1 - 1 / fit.criticalMassExponentValue

theorem the_black_hole_mass_exponent_does_not_determine_the_lapse_redshift :
    HasPrintedBlackHoleMassExponent
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit /\
      ¬HasMassExponentDeterminedRedshift
        Construction.calibratedKinematicProfile
        RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit := by
  norm_num [HasPrintedBlackHoleMassExponent, HasMassExponentDeterminedRedshift,
    Construction.calibratedKinematicProfile, Similarity.lapseExponentFromIndex,
    RadiationThresholdNumericalFitReadout.reportedRadiationThresholdFit]

end Countermodels

end PhysicsLogic.Papers.EvansColeman1994
