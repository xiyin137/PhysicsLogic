import PhysicsLogic.Papers.Penrose1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Penrose's 1965 Collapse Argument

The reviewed argument retains trapped-surface formation, the printed optical
scalar focusing formula, the separate global/topological reductio, its future
null-incompleteness conclusion, and the distinction from curvature divergence,
horizon existence, and settled generic collapse.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Penrose1965

open PhysicsLogic.Logic

namespace Fidelity

def unresolvedGenericCollapseDependencySteps : List StepId :=
  [.deriveGenericScope, .stateSymmetrySetup, .assessSymmetryScope]

def futureTrappedSurfaceDependencySteps : List StepId :=
  [.deriveTrappedSurface, .stateCollapseSetup, .supplyTrappedCalculation]

def printedOpticalScalarFormulaDependencySteps : List StepId :=
  [.retainPrintedOpticalScalarFormula, .stateGlobalSetup,
    .deriveTrappedSurface, .stateCollapseSetup, .supplyTrappedCalculation,
    .supplyOpticalScalarEvolution]

def sharedNullCongruenceFocusingDependencySteps : List StepId :=
  [.realizeSharedCongruenceFocusing, .stateGlobalSetup,
    .deriveTrappedSurface, .stateCollapseSetup, .supplyTrappedCalculation,
    .supposeFutureNullCompleteness, .selectOrthogonalNullCongruence,
    .supplyOpticalScalarEvolution, .supplyFiniteAffineCollapse,
    .interpretAreaCollapseAsCaustic]

def orthogonalFamilyFocusingDependencySteps : List StepId :=
  [.supplyFocusingCalculation, .stateGlobalSetup, .deriveTrappedSurface, .stateCollapseSetup,
    .supplyTrappedCalculation, .supposeFutureNullCompleteness,
    .selectOrthogonalNullCongruence, .supplyOpticalScalarEvolution,
    .supplyFiniteAffineCollapse, .interpretAreaCollapseAsCaustic,
    .stateOrthogonalFamilyInterpretation]

def compactBoundaryCalculationDependencySteps : List StepId :=
  [.supplyBoundaryCalculation, .stateGlobalSetup, .deriveTrappedSurface,
    .stateCollapseSetup, .supplyTrappedCalculation,
    .supposeFutureNullCompleteness, .supplyFocusingCalculation,
    .selectOrthogonalNullCongruence,
    .supplyOpticalScalarEvolution, .supplyFiniteAffineCollapse,
    .interpretAreaCollapseAsCaustic, .stateOrthogonalFamilyInterpretation,
    .supplyBoundaryBridge]

def deferredTopologyObstructionDependencySteps : List StepId :=
  [.supplyTopologyObstruction]

def futureNullIncompletenessDependencySteps : List StepId :=
  [.deriveFutureIncompleteness, .stateGlobalSetup, .deriveTrappedSurface,
    .stateCollapseSetup, .supplyTrappedCalculation,
    .supplyBoundaryCalculation, .supplyFocusingCalculation,
    .selectOrthogonalNullCongruence,
    .supplyOpticalScalarEvolution, .supplyFiniteAffineCollapse,
    .interpretAreaCollapseAsCaustic, .stateOrthogonalFamilyInterpretation,
    .supplyBoundaryBridge, .supplyTopologyObstruction]

def conditionalPhysicalAlternativesDependencySteps : List StepId :=
  [.derivePhysicalAlternatives, .deriveTrappedSurface,
    .stateCollapseSetup, .supplyTrappedCalculation,
    .stateAlternativesAssessment, .stateAlternativesExhaustive]

def openCollapseScopeDependencySteps : List StepId := [.statePaperScope]

def qualifiedFutureIncompletenessDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveFutureIncompleteness,
    .stateGlobalSetup, .deriveTrappedSurface, .stateCollapseSetup,
    .supplyTrappedCalculation, .supplyBoundaryCalculation,
    .supplyFocusingCalculation,
    .selectOrthogonalNullCongruence, .supplyOpticalScalarEvolution,
    .supplyFiniteAffineCollapse, .interpretAreaCollapseAsCaustic,
    .stateOrthogonalFamilyInterpretation, .supplyBoundaryBridge,
    .supplyTopologyObstruction, .statePaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .symmetryResult,
     expectedSteps := unresolvedGenericCollapseDependencySteps },
   { claim := .trappedResult,
     expectedSteps := futureTrappedSurfaceDependencySteps },
   { claim := .opticalScalarFormula,
     expectedSteps := printedOpticalScalarFormulaDependencySteps },
   { claim := .sharedFocusing,
     expectedSteps := sharedNullCongruenceFocusingDependencySteps },
   { claim := .focusingCalculation,
     expectedSteps := orthogonalFamilyFocusingDependencySteps },
   { claim := .boundaryCalculation,
     expectedSteps := compactBoundaryCalculationDependencySteps },
   { claim := .topologyObstruction,
     expectedSteps := deferredTopologyObstructionDependencySteps },
   { claim := .incompletenessResult,
     expectedSteps := futureNullIncompletenessDependencySteps },
   { claim := .alternativesResult,
     expectedSteps := conditionalPhysicalAlternativesDependencySteps },
   { claim := .scope,
     expectedSteps := openCollapseScopeDependencySteps },
   { claim := .conclusion,
     expectedSteps := qualifiedFutureIncompletenessDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .symmetryResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .trappedResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .opticalScalarFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .sharedFocusing,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .reductioHypothesis,
       .interpretiveInference] },
   { claim := .focusingCalculation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .reductioHypothesis,
       .interpretiveInference] },
   { claim := .boundaryCalculation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation, .reductioHypothesis,
       .interpretiveInference] },
   { claim := .topologyObstruction,
     expectedStatuses := [.deferredCalculation] },
   { claim := .incompletenessResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .paperDerivation, .controlledApproximation,
       .interpretiveInference, .deferredCalculation] },
   { claim := .alternativesResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .scope, expectedStatuses := [.openObligation] },
   { claim := .conclusion,
     expectedStatuses := [.interpretiveInference, .logicalRule,
       .physicalPrinciple, .paperDerivation, .controlledApproximation,
       .deferredCalculation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .symmetryScope, expectedRoutes := [] },
   { route := .trappedSurface, expectedRoutes := [] },
   { route := .globalIncompleteness,
     expectedRoutes := [.trappedSurface] },
   { route := .physicalAlternatives,
     expectedRoutes := [.trappedSurface] },
   { route := .scope, expectedRoutes := [.globalIncompleteness] }]

inductive BoundaryId where
  | secondOrderOpticalChainNotAreaTransport
  | partialOpticalScalarDataNotPrintedFocusingFormula
  | exactSphericalCollapseNotSettledGenericCollapse
  | futureNullIncompletenessNotCurvatureDivergence
  | futureNullIncompletenessNotEstablishedBlackHole
  | oneConvergingNullFamilyNotFutureTrappedSurface
  | marginalReferenceNotStrictlyFutureTrapped
  | pointwiseTrappingAtOnePointNotWholeSurface
  | futureNormalsNotFutureParameterization
  | equalInitialAreaNotSameNormalAreaCurve
  | closedRelativeMarginNotStrictTrapping
  | compactPointwiseTrappingNotUniformConvergence
  | pointwiseInverseBoundsNotUniformBound
  | selectedAreaZeroNotWholeNormalFamily
  | futureTrappedSurfaceNotPastTrappedSurface
  | degreeOneTransportNotCompactProjectionImage
  | localBoundaryDegreeNotTransportedCauchyDegree
  | noncompactCauchyNotSignedDegreeFormula
  | signedDegreeOneNotUniquePreimage
  | compactProjectionImageNotNoncompactCauchySurface
  | finiteNullCausticNotInextendibleGeodesic
  | incompletenessNotNegativeLocalEnergy
  | incompletenessNotFieldEquationViolation
deriving DecidableEq, Repr

open CollapseFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .secondOrderOpticalChainNotAreaTransport =>
      PaperFidelity.Separates
        (SecondOrderOpticalChainAt (fun _ => 1) (fun _ => 1) 0 0 0)
        (AreaConvergenceTransportAt (fun _ => 1) (fun _ => 1) 0)
  | .partialOpticalScalarDataNotPrintedFocusingFormula =>
      PaperFidelity.Separates
        (opticalScalarSetupWithOneEquality wrongPrintedOpticalScalarModel)
        (retainsPrintedOpticalScalarFocusingFormula
          wrongPrintedOpticalScalarModel)
  | .exactSphericalCollapseNotSettledGenericCollapse =>
      PaperFidelity.Separates
        (exactSphericalCollapse
          exactSphericalWithUnresolvedNonsphericalCollapse)
        (genericCollapseSettled
          exactSphericalWithUnresolvedNonsphericalCollapse)
  | .futureNullIncompletenessNotCurvatureDivergence =>
      PaperFidelity.Separates
        (futureNullIncomplete finiteAffineIncompleteWithBoundedCurvature)
        (curvatureDiverges finiteAffineIncompleteWithBoundedCurvature)
  | .futureNullIncompletenessNotEstablishedBlackHole =>
      PaperFidelity.Separates
        (futureNullIncomplete finiteAffineIncompleteWithBoundedCurvature)
        (blackHoleEstablished finiteAffineIncompleteWithBoundedCurvature)
  | .oneConvergingNullFamilyNotFutureTrappedSurface =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.OneContractingFamilyAt
        SurfaceGeometry.Controls.exteriorReadout.SourceGeometryAt
  | .marginalReferenceNotStrictlyFutureTrapped =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.ActualMarginalReferenceAt
        SurfaceGeometry.Controls.horizonReadout.SourceGeometryAt
  | .pointwiseTrappingAtOnePointNotWholeSurface =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.BothFamiliesContractAtNorth
        SurfaceGeometry.Controls.sampledReadout.SourceGeometryAt
  | .futureNormalsNotFutureParameterization =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.FutureNormalsWithPastOutgoingClockAt
        SurfaceGeometry.Controls.pastParameterizedOutgoing.RegularFutureGeometryAt
  | .equalInitialAreaNotSameNormalAreaCurve =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.SameInitialAreaPhysicalReferencesAt
        (Filter.EventuallyEq (nhds (0 : Real))
          (SchwarzschildReference.interiorReference.toSurfaceGeometry.areaAt
            SurfaceGeometry.Controls.northPoint false)
          (SurfaceGeometry.Controls.otherMassReference.toSurfaceGeometry.areaAt
            SurfaceGeometry.Controls.northPoint false))
  | .closedRelativeMarginNotStrictTrapping =>
      PaperFidelity.Separates
        SurfaceGeometry.Controls.ReferenceWithClosedRelativeBudgetAt
        SurfaceGeometry.Controls.marginalDepartureReference.toSurfaceGeometry.SourceGeometryAt
  | .compactPointwiseTrappingNotUniformConvergence =>
      PaperFidelity.Separates
        SurfaceGeometry.UniformConvergenceControls.pointwiseGeometry.SourceGeometryAt
        SurfaceGeometry.UniformConvergenceControls.pointwiseGeometry.UniformInitialConvergenceMarginAt
  | .pointwiseInverseBoundsNotUniformBound =>
      PaperFidelity.Separates
        (SurfaceGeometry.UniformConvergenceControls.pointwiseGeometry.SourceGeometryAt ∧
          ∀ point : SurfaceGeometry.RoundPoint,
            0 < 1 / SurfaceGeometry.UniformConvergenceControls.pointwiseGeometry.convergenceAt point false)
        (∃ bound : Real, 0 < bound ∧ ∀ point : SurfaceGeometry.RoundPoint,
          1 / SurfaceGeometry.UniformConvergenceControls.pointwiseGeometry.convergenceAt point false ≤ bound)
  | .selectedAreaZeroNotWholeNormalFamily =>
      PaperFidelity.Separates
        SurfaceGeometry.FamilyProfileControls.SelectedFocusingWithAllInitialMatchesAt
        SurfaceGeometry.FamilyProfileControls.EveryNormalProfileHasAFutureZeroAt
  | .futureTrappedSurfaceNotPastTrappedSurface =>
      PaperFidelity.Separates
        TrappedSurfaceNullGeometryReadout.originalFutureTrappedSurfaceReadout.SourceGeometryAt
        (BothPastNullExpansionsNegativeAt
          TrappedSurfaceNullGeometryReadout.originalFutureTrappedSurfaceReadout)
  | .degreeOneTransportNotCompactProjectionImage =>
      PaperFidelity.Separates
        CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout.SourceTransportAt
        CauchyProjectionDegreeReadout.originalCauchyDegreeTransportReadout.CompactProjectionImageAt
  | .localBoundaryDegreeNotTransportedCauchyDegree =>
      PaperFidelity.Separates
        boundaryDegreeWithoutTransportToCauchy.BoundaryLocallyOneToOneAt
        boundaryDegreeWithoutTransportToCauchy.DegreeTransportToCauchyAt
  | .noncompactCauchyNotSignedDegreeFormula =>
      PaperFidelity.Separates
        noncompactCauchyWithoutSignedDegreeFormula.NoncompactCauchyCoordinatesAt
        noncompactCauchyWithoutSignedDegreeFormula.SignedCauchyDegreeAt
  | .signedDegreeOneNotUniquePreimage =>
      PaperFidelity.Separates
        (degreeOneWithThreeSignedPreimages.SignedCauchyDegreeAt ∧
          degreeOneWithThreeSignedPreimages.DegreeTransportToCauchyAt)
        (UniquePreimageAtEveryCauchyPoint degreeOneWithThreeSignedPreimages)
  | .compactProjectionImageNotNoncompactCauchySurface =>
      PaperFidelity.Separates
        boundedCauchyProjectionImage.CompactProjectionImageAt
        boundedCauchyProjectionImage.NoncompactCauchyCoordinatesAt
  | .finiteNullCausticNotInextendibleGeodesic =>
      PaperFidelity.Separates
        (FiniteFutureNullCausticAt finiteCausticWithExtendibleNullGenerator)
        (GeneratorEndsAtCausticAt finiteCausticWithExtendibleNullGenerator)
  | .incompletenessNotNegativeLocalEnergy =>
      PaperFidelity.Separates
        (IncompletenessAlternativeAt
          incompletenessWithPositiveEnergyAndValidFieldEquations)
        (NegativeLocalEnergyAlternativeAt
          incompletenessWithPositiveEnergyAndValidFieldEquations)
  | .incompletenessNotFieldEquationViolation =>
      PaperFidelity.Separates
        (IncompletenessAlternativeAt
          incompletenessWithPositiveEnergyAndValidFieldEquations)
        (FieldEquationViolationAlternativeAt
          incompletenessWithPositiveEnergyAndValidFieldEquations)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 18000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | secondOrderOpticalChainNotAreaTransport =>
      exact second_order_optical_chain_does_not_supply_area_transport
  | partialOpticalScalarDataNotPrintedFocusingFormula =>
      exact
        optical_scalar_setup_with_one_equality_does_not_supply_full_focusing_formula
  | exactSphericalCollapseNotSettledGenericCollapse =>
      exact exact_spherical_collapse_does_not_settle_generic_collapse
  | futureNullIncompletenessNotCurvatureDivergence =>
      obtain ⟨incomplete, _bounded, notDivergent, _notBlackHole⟩ :=
        null_incompleteness_does_not_supply_curvature_or_black_hole_claims
      exact ⟨incomplete, notDivergent⟩
  | futureNullIncompletenessNotEstablishedBlackHole =>
      obtain ⟨incomplete, _bounded, _notDivergent, notBlackHole⟩ :=
        null_incompleteness_does_not_supply_curvature_or_black_hole_claims
      exact ⟨incomplete, notBlackHole⟩
  | oneConvergingNullFamilyNotFutureTrappedSurface =>
      exact SurfaceGeometry.Controls.one_actual_contracting_future_family_does_not_trap_the_surface
  | marginalReferenceNotStrictlyFutureTrapped =>
      exact SurfaceGeometry.Controls.the_actual_reference_horizon_is_marginal_not_future_trapped
  | pointwiseTrappingAtOnePointNotWholeSurface =>
      exact SurfaceGeometry.Controls.checking_both_families_at_one_surface_point_does_not_establish_trapping
  | futureNormalsNotFutureParameterization =>
      exact SurfaceGeometry.Controls.future_normal_labels_do_not_fix_a_reversed_area_curve
  | equalInitialAreaNotSameNormalAreaCurve =>
      exact SurfaceGeometry.Controls.equal_initial_area_does_not_identify_the_local_null_area_curve
  | closedRelativeMarginNotStrictTrapping =>
      exact SurfaceGeometry.Controls.a_closed_full_margin_budget_can_reach_an_actual_marginal_surface
  | compactPointwiseTrappingNotUniformConvergence =>
      exact SurfaceGeometry.UniformConvergenceControls.pointwise_trapping_on_a_compact_surface_does_not_supply_a_uniform_margin
  | pointwiseInverseBoundsNotUniformBound =>
      have inverse := SurfaceGeometry.UniformConvergenceControls.pointwise_inverse_convergence_bounds_need_not_be_uniform
      refine ⟨⟨SurfaceGeometry.UniformConvergenceControls.the_whole_compact_surface_is_pointwise_future_trapped,
        inverse.1⟩, ?_⟩
      rintro ⟨bound, positive, bounded⟩
      obtain ⟨point, large⟩ := inverse.2 bound positive
      exact (not_le_of_gt large) (bounded point)
  | selectedAreaZeroNotWholeNormalFamily =>
      exact SurfaceGeometry.FamilyProfileControls.one_focusing_profile_with_all_initial_matches_does_not_focus_the_other_family
  | futureTrappedSurfaceNotPastTrappedSurface =>
      exact a_future_trapped_surface_is_not_a_past_trapped_surface
  | degreeOneTransportNotCompactProjectionImage =>
      exact noncompact_degree_one_transport_does_not_have_compact_image
  | localBoundaryDegreeNotTransportedCauchyDegree =>
      exact local_boundary_degree_one_does_not_supply_degree_transport
  | noncompactCauchyNotSignedDegreeFormula =>
      exact noncompact_cauchy_coordinates_do_not_supply_signed_degree_formula
  | signedDegreeOneNotUniquePreimage =>
      exact signed_degree_one_does_not_require_a_unique_preimage
  | compactProjectionImageNotNoncompactCauchySurface =>
      exact compact_projection_image_does_not_make_cauchy_surface_noncompact
  | finiteNullCausticNotInextendibleGeodesic =>
      exact finite_null_caustic_does_not_make_its_geodesic_inextendible
  | incompletenessNotNegativeLocalEnergy =>
      exact incompleteness_does_not_imply_negative_local_energy
  | incompletenessNotFieldEquationViolation =>
      exact incompleteness_does_not_imply_field_equation_violation

theorem fidelity_certificate
    {T : PenroseTypes}
    (context : SemanticContext T)
    (symmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .symmetryScope)
    (trapped : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .trappedSurface)
    (incompleteness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .globalIncompleteness)
    (alternatives : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalAlternatives)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | symmetryScope => exact symmetry
  | trappedSurface => exact trapped
  | globalIncompleteness => exact incompleteness
  | physicalAlternatives => exact alternatives
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Penrose1965
