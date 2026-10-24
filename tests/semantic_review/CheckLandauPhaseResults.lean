import PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Papers.LandauDamping1946
open PhysicsLogic.Framework.ElectrostaticKinetic Filter
open scoped Topology

example {signal : Real -> Complex} {frequency : Real} {coefficient : Complex}
    (asymptotic : LateTime.AsymptoticPhase signal frequency coefficient)
    (nonzero : coefficient ≠ 0) : ¬Tendsto signal atTop (nhds 0) :=
  LateTime.nonzero_asymptotic_coefficient_prevents_decay asymptotic nonzero
example {signal : Real -> Complex} {frequency : Real}
    (asymptotic : LateTime.AsymptoticPhase signal frequency 0) : Tendsto signal atTop (nhds 0) :=
  LateTime.zero_asymptotic_coefficient_gives_decay asymptotic
example {T : Landau1946Types} (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (distribution : framework.VelocityResolvedDistributionResult) :
    framework.CollectiveFieldDistributionSeparation :=
  framework.collective_field_damping_coexists_with_undamped_velocity_distribution damping distribution
example {T : Landau1946Types} (framework : PlasmaFramework T)
    (result : framework.VelocityResolvedDistributionResult) :
    ¬Tendsto (fun time => framework.kineticFormulaReadout.longitudinalDistribution time
      (framework.cartesianVelocityValueAt framework.selectedVelocity 0)) atTop (nhds 0) :=
  framework.velocity_pole_result_retains_actual_marginal_nondecay result

#print axioms PlasmaFramework.collective_field_damping_coexists_with_undamped_velocity_distribution
