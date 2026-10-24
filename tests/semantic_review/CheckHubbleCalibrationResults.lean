import PhysicsLogic.Papers.Hubble1929

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.Hubble1929
universe u
variable {Object : Type u}

example (data : RadialVelocityReadout) (residual : Real)
    (equation : data.EquationOfConditionAt residual) : residual = data.peculiar :=
  data.the_fitted_residual_is_the_solar_corrected_peculiar_velocity residual equation

open NebularRelationFramework in
example :
    (Countermodels.ngc278TableTwoReadout.corrected / 500 = 38 / 25 ∧
      Countermodels.ngc278TableTwoReadout.EquationOfConditionAt 0) ∧
      ¬((Countermodels.ngc278TableTwoReadout.observed +
        Countermodels.ngc278TableTwoReadout.solarReflex) / 500 = 38 / 25) :=
  Countermodels.table_two_velocity_distance_uses_subtraction_of_the_solar_reflex

open DistanceScaleCalibration

example : ∀ (data : Data Object) (sample : Finset Object) (tolerance scale : Real)
    (fit : data.PhysicalFitOn (sample : Set Object) tolerance)
    (positive : 0 < scale) (different : scale ≠ 1),
    (data.rescaleDistance scale).PhysicalFitOn (sample : Set Object) tolerance ∧
      (∀ object, (data.rescaleDistance scale).radialReadout object = data.radialReadout object) ∧
      (∀ weight : Object -> Real,
        (data.rescaleDistance scale).weightedResidualLoss sample weight = data.weightedResidualLoss sample weight) ∧
      (data.rescaleDistance scale).coefficient ≠ data.coefficient :=
  a_positive_recalibration_preserves_the_finite_fit_but_changes_its_coefficient

example (data : Data Object) (scale : Real) (object : Object) (nonzero : data.distance object ≠ 0)
    (anchor : (data.rescaleDistance scale).distance object = data.distance object) : scale = 1 :=
  an_exact_nonzero_distance_anchor_fixes_the_common_scale data scale object nonzero anchor

example : ∀ (data : Data Object) (scale : Real) (object : Object) (error : Real)
    (coefficientNonnegative : 0 ≤ data.coefficient)
    (distancePositive : 0 < data.distance object) (resolved : error < data.distance object)
    (anchor : |(data.rescaleDistance scale).distance object - data.distance object| ≤ error),
    0 < scale ∧ |(data.rescaleDistance scale).coefficient - data.coefficient| ≤
      data.coefficient * error / (data.distance object - error) :=
  a_subdistance_anchor_error_bounds_the_calibrated_coefficient

example {T : Hubble1929Types} (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (solar : T.SolarMotion)
    (positive : 0 < framework.coefficientValueAt coefficient) :
    framework.RadialFitCalibrationDegeneracyAt coefficient solar :=
  framework.positive_fitted_coefficient_retains_radial_fit_scale_degeneracy coefficient solar positive

example {T : Hubble1929Types} (framework : NebularRelationFramework T)
    (scope : framework.CosmologicalInterpretationScope) :
    framework.toDeSitterPossibilityStatusContext.TentativeAt
      framework.toDeSitterEstablishmentStatusContext framework.deSitterInterpretation framework.observationalRegime :=
  framework.de_sitter_scope_realizes_tentative_epistemic_status scope

example {T : Hubble1929Types} (framework : NebularRelationFramework T)
    (coefficient : T.Coefficient) (solar : T.SolarMotion) :
    framework.distanceCalibrationDataAt coefficient solar = Data.mk
      (framework.distanceMillionParsecValueAt framework.distanceData)
      (framework.radialVelocityKilometersPerSecondValueAt framework.velocityData)
      framework.rightAscensionRadianValueAt framework.declinationRadianValueAt
      (framework.solarReflexReadoutAt solar) (framework.coefficientValueAt coefficient) := rfl

example {T : Hubble1929Types} (framework : NebularRelationFramework T) :
    framework.CosmologicalInterpretationScope ↔
      framework.deSitterEffectPossibleAt framework.deSitterInterpretation
        framework.velocityDistanceRelation framework.observationalRegime ∧
      ¬framework.deSitterEffectEstablishedAt framework.deSitterInterpretation
        framework.velocityDistanceRelation framework.observationalRegime ∧
      framework.deSitterInterpretationUsesTwoRedshiftSourcesAt
        framework.deSitterInterpretation framework.observationalRegime := Iff.rfl

#print axioms a_positive_recalibration_preserves_the_finite_fit_but_changes_its_coefficient
#print axioms a_subdistance_anchor_error_bounds_the_calibrated_coefficient
