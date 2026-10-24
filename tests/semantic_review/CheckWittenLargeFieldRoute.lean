import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe u v w
example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (system : PeriodicIndexData Volume Regime Energy) (source target : Regime),
    system.AdmissibleDeformation source target ↔
      system.deformationPreservesSupersymmetry
        (system.largeFieldDeformationReadout.selectedPath source target) ∧
        ((∀ configuration, 0 ≤ system.largeFieldDeformationReadout.fieldSize configuration) ∧
          ∀ radius : Real, ∃ configuration,
            radius < system.largeFieldDeformationReadout.fieldSize configuration) ∧
        (system.largeFieldDeformationReadout.path source target 0 = source ∧
          system.largeFieldDeformationReadout.path source target 1 = target ∧
          ∀ configuration, ContinuousOn
            (fun parameter => system.largeFieldDeformationReadout.energy
              (system.largeFieldDeformationReadout.path source target parameter) configuration)
            (Set.Icc (0 : Real) 1)) ∧
        (∃ coefficient offset radius : Real,
          0 ≤ coefficient ∧ 0 ≤ offset ∧ 0 ≤ radius ∧
            ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
              radius ≤ system.largeFieldDeformationReadout.fieldSize configuration →
                |system.largeFieldDeformationReadout.energy
                  (system.largeFieldDeformationReadout.path source target parameter) configuration -
                    system.largeFieldDeformationReadout.energy source configuration| ≤
                      coefficient * |system.largeFieldDeformationReadout.energy source configuration| + offset) ∧
        system.deformationExcludesStatesEnteringFromInfinity
          (system.largeFieldDeformationReadout.selectedPath source target) ∧
        system.deformationExcludesStatesEnteringFromInfinity
          (LargeFieldDeformation.reversePath
            (system.largeFieldDeformationReadout.selectedPath source target)) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.admissible_deformation_iff_explicit_large_field_path

example : ∀ mass : Real, (DeformationCountermodels.largeFieldReadout mass).SharedLargeFieldDomain :=
  PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_source_energy_readout_has_a_shared_unbounded_field_domain
example : ∀ mass source target : Real,
    (DeformationCountermodels.largeFieldReadout mass).SourcePathAt source target :=
  PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_source_energy_readout_has_actual_endpoints_and_pointwise_continuity
example : ¬(DeformationCountermodels.largeFieldReadout 1).HasSourceLargeFieldOrderBound 0 1 :=
  PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_quartic_endpoint_violates_every_source_quadratic_order_bound
example : (DeformationCountermodels.largeFieldReadout 1).HasSourceLargeFieldOrderBound 1 0 :=
  PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.removing_the_quartic_term_has_a_uniform_source_order_bound
example : (DeformationCountermodels.largeFieldReadout 1).ControlledPathAt 1 0 ∧
    DeformationCountermodels.PointwiseContinuousGradedFamilyAt 1 ∧
      (DeformationCountermodels.quantumMechanics 1 1).gradedKernelIndex = 0 ∧
        (DeformationCountermodels.quantumMechanics 1 0).gradedKernelIndex = 1 :=
  PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.source_order_control_and_pointwise_grading_do_not_protect_the_kernel_index

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.admissible_deformation_iff_explicit_large_field_path
#print axioms PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_source_energy_readout_has_a_shared_unbounded_field_domain
#print axioms PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_source_energy_readout_has_actual_endpoints_and_pointwise_continuity
#print axioms PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.the_quartic_endpoint_violates_every_source_quadratic_order_bound
#print axioms PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.removing_the_quartic_term_has_a_uniform_source_order_bound
#print axioms PhysicsLogic.Papers.WittenIndex1982.DeformationCountermodels.source_order_control_and_pointwise_grading_do_not_protect_the_kernel_index
