import PhysicsLogic.Papers.SeibergDuality1994
import PhysicsLogic.Papers.SeibergDuality1994.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Seiberg Duality 1994

Every source-map atom is interpreted by paper-local SQCD semantics. Route
certificates establish dependency availability only; every dependent
dictionary, consistency check, and qualified assessment reconstructs its
semantics from the exact declared premise map.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Logic

universe u

structure SemanticContext (FieldValue : Type u) [Field FieldValue] where
  framework : Framework
  mesonDimension : Rat
  dualOfDual : DualOfDualData FieldValue
  massDeformation : MassDeformationData FieldValue

namespace SemanticContext

variable {FieldValue : Type u} [Field FieldValue]

def interpretAtom
    (context : SemanticContext FieldValue) : Atom → Prop
  | .electricSetup =>
      0 < context.framework.parameters.colors ∧
        context.framework.descriptionValidAt
          .electric context.framework.parameters
  | .magneticDescriptionRange =>
      context.framework.parameters.HasMagneticDescription ∧
        context.framework.descriptionValidAt
          .magnetic context.framework.parameters
  | .dualDescriptionsValid =>
      context.framework.DualDescriptionSetup
  | .dualityProposal =>
      context.framework.SeibergDualityProposal
  | .operatorDictionaryProposal =>
      ∀ operator,
        context.framework.operatorDictionaryProposed
          operator context.framework.parameters
  | .magneticSuperpotential =>
      context.framework.magneticSuperpotentialPresent
        context.framework.parameters
  | .operatorChargeCalculation =>
      context.framework.OperatorChargeCalculationAt
  | .representationCalculation =>
      context.framework.RepresentationCalculationAt
  | .superpotentialCalculation =>
      context.framework.SuperpotentialCalculationAt
  | .establishedDictionary =>
      context.framework.EstablishedDualDictionary

  | .electricAnomalyCalculation =>
      electricAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat
  | .magneticAnomalyCalculation =>
      magneticAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat
  | .anomalyMatching =>
      context.framework.EstablishedAnomalyMatching

  | .fixedPointExpectation =>
      context.framework.interactingFixedPointExists
        context.framework.parameters
  | .positiveFlavorCount =>
      context.framework.PositiveFlavorCount
  | .mesonDimensionCalculation =>
      context.mesonDimension =
        mesonScalingDimension
          context.framework.colorsRat context.framework.flavorsRat
  | .scalarUnitarityBound =>
      1 ≤ context.mesonDimension
  | .lowerWindowConstraint =>
      context.framework.EstablishedConformalWindowConstraint
        context.mesonDimension

  | .secondDualSetup =>
      context.framework.EstablishedDualDictionary ∧
        context.dualOfDual.parameters = context.framework.parameters ∧
          context.dualOfDual.parameters.colors ≤
            context.dualOfDual.parameters.flavors
  | .secondDualLocalSetup =>
      context.framework.SecondDualLocalSetup context.dualOfDual
  | .secondDualSuperpotential =>
      context.dualOfDual.HasPaperSuperpotential
  | .secondDualFTerms =>
      context.dualOfDual.SatisfiesMesonFTerms
  | .dualRankRecovery =>
      context.dualOfDual.parameters.flavors -
          context.dualOfDual.parameters.magneticColors =
        context.dualOfDual.parameters.colors
  | .secondDualMesonReduction =>
      context.dualOfDual.MesonsIntegrateOutToOriginal
  | .dualOfDualConsistency =>
      context.dualOfDual.parameters = context.framework.parameters ∧
        context.dualOfDual.EstablishedDualOfDualConsistency

  | .oneFlavorMassSetup =>
      context.framework.EstablishedDualDictionary ∧
        context.massDeformation.parameters = context.framework.parameters ∧
          context.massDeformation.parameters.colors + 1 ≤
            context.massDeformation.parameters.flavors ∧
          context.massDeformation.HasNonzeroSingleFlavorMass ∧
            context.massDeformation.magneticLinearMesonDeformationSelectedAt
              context.massDeformation.mass
                context.massDeformation.parameters
  | .oneFlavorMassLocalSetup =>
      context.framework.MassDeformationLocalSetup
        context.massDeformation
  | .magneticMassFTerms =>
      context.massDeformation.SatisfiesMassDeformationFTerms
  | .magneticCondensate =>
      context.massDeformation.LastMagneticFlavorCondenses
  | .oneColorHiggsing =>
      context.massDeformation.FundamentalCondensateHiggsesOneColor
  | .heavyMesonFTerms =>
      context.massDeformation.SatisfiesHeavyMesonFTerms
  | .lowEnergyFieldCalculation =>
      context.massDeformation.LowEnergyFieldCalculation
  | .massDeformationConsistency =>
      context.massDeformation.parameters = context.framework.parameters ∧
        context.massDeformation.EstablishedMassDeformationConsistency
  | .exceptionalBoundaryOpen =>
      context.framework.ExceptionalBoundaryInstantonResult

  | .fixedPointClaimOpen =>
      context.framework.fixedPointClaimNotProved
        context.framework.parameters
  | .dualityConjectureOpen =>
      context.framework.dualityProposalNotProved
        context.framework.parameters
  | .theoryModelGrounding =>
      context.framework.TheoryModelGrounding
  | .qualifiedDualityAssessment =>
      context.framework.TheoryModelGroundedQualifiedDualityAssessment
        context.mesonDimension context.dualOfDual context.massDeformation

def interpretFormula
    (context : SemanticContext FieldValue)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext FieldValue) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext FieldValue) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext FieldValue)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext FieldValue)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext FieldValue)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext FieldValue)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext FieldValue)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext FieldValue)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyRoute
    (context : SemanticContext FieldValue)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem dual_dictionary_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (electric :
      0 < context.framework.parameters.colors ∧
        context.framework.descriptionValidAt
          .electric context.framework.parameters)
    (magnetic :
      context.framework.parameters.HasMagneticDescription ∧
        context.framework.descriptionValidAt
          .magnetic context.framework.parameters)
    (dictionary :
      ∀ operator,
        context.framework.operatorDictionaryProposed
          operator context.framework.parameters)
    (superpotential :
      context.framework.magneticSuperpotentialPresent
        context.framework.parameters)
    (charges : context.framework.OperatorChargeCalculationAt)
    (representations : context.framework.RepresentationCalculationAt)
    (superpotentialCharges :
      context.framework.SuperpotentialCalculationAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualDictionary := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        dualDictionaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateElectricTheory, .stateMagneticRange,
        .stateDescriptionValidity, .stateDictionaryProposal,
        .stateSuperpotential, .calculateOperatorCharges,
        .calculateRepresentations, .calculateSuperpotentialCharges,
        .establishDictionary]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateElectricTheory
        .electricTheory .electricSetup (by decide) (by rfl) electric
    · exact certifyPremiseFreeAtomStep context .stateMagneticRange
        .magneticRange .magneticDescriptionRange
          (by decide) (by rfl) magnetic
    · exact certifyPremiseAwareStep context .stateDescriptionValidity
        [.electricTheory, .magneticRange]
        .descriptionValidity .dualDescriptionsValid
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.electric_and_magnetic_inputs_establish_dual_description_setup
                (atomOfPremise context premises .electricTheory
                  .electricSetup (by simp) (by rfl))
                (atomOfPremise context premises .magneticRange
                  .magneticDescriptionRange (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .stateDictionaryProposal
        .dictionaryProposal .operatorDictionaryProposal
          (by decide) (by rfl) dictionary
    · exact certifyPremiseFreeAtomStep context .stateSuperpotential
        .superpotential .magneticSuperpotential
          (by decide) (by rfl) superpotential
    · exact certifyPremiseFreeAtomStep context .calculateOperatorCharges
        .operatorCharges .operatorChargeCalculation
          (by decide) (by rfl) charges
    · exact certifyPremiseFreeAtomStep context .calculateRepresentations
        .representations .representationCalculation
          (by decide) (by rfl) representations
    · exact certifyPremiseFreeAtomStep
        context .calculateSuperpotentialCharges
        .superpotentialCharges .superpotentialCalculation
          (by decide) (by rfl) superpotentialCharges
    · exact certifyPremiseAwareStep context .establishDictionary
        [.descriptionValidity, .dictionaryProposal, .superpotential,
          .operatorCharges, .representations, .superpotentialCharges]
        .dictionary .establishedDictionary
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.applicable_dictionary_route_establishes_dual_dictionary
                (context.framework
                  |>.selected_dictionary_inputs_make_route_applicable
                    (atomOfPremise context premises .descriptionValidity
                      .dualDescriptionsValid (by simp) (by rfl))
                    (atomOfPremise context premises .dictionaryProposal
                      .operatorDictionaryProposal (by simp) (by rfl))
                    (atomOfPremise context premises .superpotential
                      .magneticSuperpotential (by simp) (by rfl))
                    (atomOfPremise context premises .operatorCharges
                      .operatorChargeCalculation (by simp) (by rfl))
                    (atomOfPremise context premises .representations
                      .representationCalculation (by simp) (by rfl))
                    (atomOfPremise context premises .superpotentialCharges
                      .superpotentialCalculation (by simp) (by rfl)))
  exact
    certifyIndependentRoute context .dualDictionary
      dualDictionaryRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem anomaly_matching_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (electricCalculation :
      electricAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat)
    (magneticCalculation :
      magneticAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .anomalyMatching := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        anomalyMatchingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateElectricAnomalies, .calculateMagneticAnomalies,
        .establishAnomalyMatching]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateElectricAnomalies
        .electricAnomalies .electricAnomalyCalculation
          (by decide) (by rfl) electricCalculation
    · exact certifyPremiseFreeAtomStep context .calculateMagneticAnomalies
        .magneticAnomalies .magneticAnomalyCalculation
          (by decide) (by rfl) magneticCalculation
    · exact certifyPremiseAwareStep context .establishAnomalyMatching
        [.dictionary, .electricAnomalies, .magneticAnomalies]
        .anomalyMatch .anomalyMatching
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_and_anomaly_calculations_establish_matching
                (atomOfPremise context premises .dictionary
                  .establishedDictionary (by simp) (by rfl))
                (atomOfPremise context premises .electricAnomalies
                  .electricAnomalyCalculation (by simp) (by rfl))
                (atomOfPremise context premises .magneticAnomalies
                  .magneticAnomalyCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds anomalyMatchingRoute) := by
    intro routeId routeMem
    change routeId ∈ [.dualDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dictionaryCertificate
  exact
    certifyRoute context .anomalyMatching anomalyMatchingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem conformal_window_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (positiveFlavors : context.framework.PositiveFlavorCount)
    (fixedPoint :
      context.framework.interactingFixedPointExists
        context.framework.parameters)
    (dimension :
      context.mesonDimension =
        mesonScalingDimension
          context.framework.colorsRat context.framework.flavorsRat)
    (unitarity : 1 ≤ context.mesonDimension) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conformalWindow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        conformalWindowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFixedPointExpectation, .statePositiveFlavors,
        .calculateMesonDimension, .importScalarUnitarity,
        .deriveLowerWindow]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFixedPointExpectation
        .fixedPoint .fixedPointExpectation
          (by decide) (by rfl) fixedPoint
    · exact certifyPremiseFreeAtomStep context .statePositiveFlavors
        .positiveFlavors .positiveFlavorCount
          (by decide) (by rfl) positiveFlavors
    · exact certifyPremiseFreeAtomStep context .calculateMesonDimension
        .mesonDimension .mesonDimensionCalculation
          (by decide) (by rfl) dimension
    · exact certifyPremiseFreeAtomStep context .importScalarUnitarity
        .scalarUnitarity .scalarUnitarityBound
          (by decide) (by rfl) unitarity
    · exact certifyPremiseAwareStep context .deriveLowerWindow
        [.positiveFlavors, .fixedPoint, .mesonDimension,
          .scalarUnitarity]
        .lowerWindow .lowerWindowConstraint
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.fixed_point_dimension_and_unitarity_establish_lower_window
                (atomOfPremise context premises .positiveFlavors
                  .positiveFlavorCount (by simp) (by rfl))
                (atomOfPremise context premises .fixedPoint
                  .fixedPointExpectation (by simp) (by rfl))
                (atomOfPremise context premises .mesonDimension
                  .mesonDimensionCalculation (by simp) (by rfl))
                (atomOfPremise context premises .scalarUnitarity
                  .scalarUnitarityBound (by simp) (by rfl))
  exact
    certifyIndependentRoute context .conformalWindow
      conformalWindowRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem dual_of_dual_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (localSetup :
      context.framework.SecondDualLocalSetup context.dualOfDual)
    (superpotential :
      context.dualOfDual.HasPaperSuperpotential)
    (fTerms : context.dualOfDual.SatisfiesMesonFTerms) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualOfDual := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        dualOfDualRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSecondDualLocalSetup, .stateSecondDualSetup,
        .stateSecondDualSuperpotential, .calculateSecondDualFTerms,
        .recoverElectricRank, .reduceSecondDualMesons,
        .establishInvolution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSecondDualLocalSetup
        .secondDualLocal .secondDualLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .stateSecondDualSetup
        [.dictionary, .secondDualLocal]
        .secondDual .secondDualSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_and_second_dual_local_setup_establish_second_dual_setup
                context.dualOfDual
                (atomOfPremise context premises .dictionary
                  .establishedDictionary (by simp) (by rfl))
                (atomOfPremise context premises .secondDualLocal
                  .secondDualLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep
        context .stateSecondDualSuperpotential
        .secondSuperpotential .secondDualSuperpotential
          (by decide) (by rfl) superpotential
    · exact certifyPremiseFreeAtomStep context .calculateSecondDualFTerms
        .secondFTerms .secondDualFTerms
          (by decide) (by rfl) fTerms
    · exact certifyPremiseAwareStep context .recoverElectricRank
        [.secondDual] .recoveredRank .dualRankRecovery
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.second_dual_setup_recovers_rank context.dualOfDual
                (atomOfPremise context premises .secondDual
                  .secondDualSetup (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .reduceSecondDualMesons
        [.secondFTerms] .reducedMesons .secondDualMesonReduction
          (by decide) (by rfl) fun premises =>
            Framework.second_dual_fterms_reduce_mesons
              context.dualOfDual
              (atomOfPremise context premises .secondFTerms
                .secondDualFTerms (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .establishInvolution
        [.secondDual, .secondSuperpotential, .secondFTerms,
          .recoveredRank, .reducedMesons]
        .involution .dualOfDualConsistency
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.second_dual_inputs_and_calculations_establish_involution
                context.dualOfDual
                (atomOfPremise context premises .secondDual
                  .secondDualSetup (by simp) (by rfl))
                (atomOfPremise context premises .secondSuperpotential
                  .secondDualSuperpotential (by simp) (by rfl))
                (atomOfPremise context premises .secondFTerms
                  .secondDualFTerms (by simp) (by rfl))
                (atomOfPremise context premises .recoveredRank
                  .dualRankRecovery (by simp) (by rfl))
                (atomOfPremise context premises .reducedMesons
                  .secondDualMesonReduction (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dualOfDualRoute) := by
    intro routeId routeMem
    change routeId ∈ [.dualDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dictionaryCertificate
  exact
    certifyRoute context .dualOfDual dualOfDualRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem mass_deformation_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (localSetup :
      context.framework.MassDeformationLocalSetup
        context.massDeformation)
    (fTerms :
      context.massDeformation.SatisfiesMassDeformationFTerms)
    (higgsing :
      context.massDeformation.FundamentalCondensateHiggsesOneColor)
    (heavyMesons :
      context.massDeformation.SatisfiesHeavyMesonFTerms)
    (lowEnergyFields :
      context.massDeformation.LowEnergyFieldCalculation)
    (exceptionalBoundaryOpen :
      context.framework.ExceptionalBoundaryInstantonResult) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massDeformation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        massDeformationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMassLocalSetup, .stateMassSetup,
        .calculateMassFTerms, .deriveCondensate,
        .supplyHiggsingCalculation, .calculateHeavyMesonFTerms,
        .calculateLowEnergyFields, .establishMassFlow,
        .retainExceptionalMassCase]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMassLocalSetup
        .massLocal .oneFlavorMassLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .stateMassSetup
        [.dictionary, .massLocal] .massSetup .oneFlavorMassSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_and_mass_local_setup_establish_mass_setup
                context.massDeformation
                (atomOfPremise context premises .dictionary
                  .establishedDictionary (by simp) (by rfl))
                (atomOfPremise context premises .massLocal
                  .oneFlavorMassLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .calculateMassFTerms
        .massFTerms .magneticMassFTerms
          (by decide) (by rfl) fTerms
    · exact certifyPremiseAwareStep context .deriveCondensate
        [.massSetup, .massFTerms] .condensate .magneticCondensate
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.mass_setup_and_fterms_force_condensate
                context.massDeformation
                (atomOfPremise context premises .massSetup
                  .oneFlavorMassSetup (by simp) (by rfl))
                (atomOfPremise context premises .massFTerms
                  .magneticMassFTerms (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyHiggsingCalculation
        .higgsing .oneColorHiggsing
          (by decide) (by rfl) higgsing
    · exact certifyPremiseFreeAtomStep context .calculateHeavyMesonFTerms
        .heavyMesons .heavyMesonFTerms
          (by decide) (by rfl) heavyMesons
    · exact certifyPremiseFreeAtomStep context .calculateLowEnergyFields
        .lowEnergyFields .lowEnergyFieldCalculation
          (by decide) (by rfl) lowEnergyFields
    · exact certifyPremiseAwareStep context .establishMassFlow
        [.massSetup, .massFTerms, .condensate, .higgsing,
          .heavyMesons, .lowEnergyFields]
        .massFlow .massDeformationConsistency
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.mass_inputs_and_calculations_establish_mass_flow
                context.massDeformation
                (atomOfPremise context premises .massSetup
                  .oneFlavorMassSetup (by simp) (by rfl))
                (atomOfPremise context premises .massFTerms
                  .magneticMassFTerms (by simp) (by rfl))
                (atomOfPremise context premises .condensate
                  .magneticCondensate (by simp) (by rfl))
                (atomOfPremise context premises .higgsing
                  .oneColorHiggsing (by simp) (by rfl))
                (atomOfPremise context premises .heavyMesons
                  .heavyMesonFTerms (by simp) (by rfl))
                (atomOfPremise context premises .lowEnergyFields
                  .lowEnergyFieldCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .retainExceptionalMassCase
        .exceptionalMassCase .exceptionalBoundaryOpen
          (by decide) (by rfl) exceptionalBoundaryOpen
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massDeformationRoute) := by
    intro routeId routeMem
    change routeId ∈ [.dualDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dictionaryCertificate
  exact
    certifyRoute context .massDeformation massDeformationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_assessment_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (anomalyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .anomalyMatching)
    (windowCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conformalWindow)
    (dualOfDualCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualOfDual)
    (massCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .massDeformation)
    (proposal : context.framework.SeibergDualityProposal)
    (fixedPointOpen :
      context.framework.fixedPointClaimNotProved
        context.framework.parameters)
    (dualityOpen :
      context.framework.dualityProposalNotProved
        context.framework.parameters)
    (grounding : context.framework.TheoryModelGrounding) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        qualifiedAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDualityProposal, .retainFixedPointScope,
        .retainDualityScope, .stateGrounding,
        .deriveQualifiedAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDualityProposal
        .proposal .dualityProposal (by decide) (by rfl) proposal
    · exact certifyPremiseFreeAtomStep context .retainFixedPointScope
        .fixedPointScope .fixedPointClaimOpen
          (by decide) (by rfl) fixedPointOpen
    · exact certifyPremiseFreeAtomStep context .retainDualityScope
        .dualityScope .dualityConjectureOpen
          (by decide) (by rfl) dualityOpen
    · exact certifyPremiseFreeAtomStep context .stateGrounding
        .grounding .theoryModelGrounding
          (by decide) (by rfl) grounding
    · exact certifyPremiseAwareStep context .deriveQualifiedAssessment
        [.proposal, .dictionary, .anomalyMatch, .lowerWindow,
          .involution, .massFlow, .exceptionalMassCase,
          .fixedPointScope, .dualityScope, .grounding]
        .qualifiedAssessment .qualifiedDualityAssessment
          (by decide) (by rfl) fun premises =>
            let involution :=
              atomOfPremise context premises .involution
                .dualOfDualConsistency (by simp) (by rfl)
            let massFlow :=
              atomOfPremise context premises .massFlow
                .massDeformationConsistency (by simp) (by rfl)
            let assessment :=
              context.framework
                |>.independent_checks_support_qualified_duality_assessment
                  (atomOfPremise context premises .proposal
                    .dualityProposal (by simp) (by rfl))
                  (atomOfPremise context premises .dictionary
                    .establishedDictionary (by simp) (by rfl))
                  (atomOfPremise context premises .anomalyMatch
                    .anomalyMatching (by simp) (by rfl))
                  (atomOfPremise context premises .lowerWindow
                    .lowerWindowConstraint (by simp) (by rfl))
                  involution.1 involution.2
                  massFlow.1 massFlow.2
                  (atomOfPremise context premises .exceptionalMassCase
                    .exceptionalBoundaryOpen (by simp) (by rfl))
                  (atomOfPremise context premises .fixedPointScope
                    .fixedPointClaimOpen (by simp) (by rfl))
                  (atomOfPremise context premises .dualityScope
                    .dualityConjectureOpen (by simp) (by rfl))
            context.framework
              |>.qualified_assessment_and_grounding_establish_grounded_assessment
                assessment
                (atomOfPremise context premises .grounding
                  .theoryModelGrounding (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualifiedAssessmentRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.dualDictionary, .anomalyMatching, .conformalWindow,
        .dualOfDual, .massDeformation] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact dictionaryCertificate
    · exact anomalyCertificate
    · exact windowCertificate
    · exact dualOfDualCertificate
    · exact massCertificate
  exact
    certifyRoute context .qualifiedAssessment qualifiedAssessmentRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext FieldValue)
    (electric :
      0 < context.framework.parameters.colors ∧
        context.framework.descriptionValidAt
          .electric context.framework.parameters)
    (magnetic :
      context.framework.parameters.HasMagneticDescription ∧
        context.framework.descriptionValidAt
          .magnetic context.framework.parameters)
    (dictionary :
      ∀ operator,
        context.framework.operatorDictionaryProposed
          operator context.framework.parameters)
    (superpotential :
      context.framework.magneticSuperpotentialPresent
        context.framework.parameters)
    (charges : context.framework.OperatorChargeCalculationAt)
    (representations : context.framework.RepresentationCalculationAt)
    (superpotentialCharges :
      context.framework.SuperpotentialCalculationAt)
    (electricCalculation :
      electricAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat)
    (magneticCalculation :
      magneticAnomalies
          context.framework.colorsRat context.framework.flavorsRat =
        paperAnomalies
          context.framework.colorsRat context.framework.flavorsRat)
    (positiveFlavors : context.framework.PositiveFlavorCount)
    (fixedPoint :
      context.framework.interactingFixedPointExists
        context.framework.parameters)
    (dimension :
      context.mesonDimension =
        mesonScalingDimension
          context.framework.colorsRat context.framework.flavorsRat)
    (unitarity : 1 ≤ context.mesonDimension)
    (secondDualLocal :
      context.framework.SecondDualLocalSetup context.dualOfDual)
    (secondSuperpotential :
      context.dualOfDual.HasPaperSuperpotential)
    (secondFTerms : context.dualOfDual.SatisfiesMesonFTerms)
    (massLocal :
      context.framework.MassDeformationLocalSetup
        context.massDeformation)
    (massFTerms :
      context.massDeformation.SatisfiesMassDeformationFTerms)
    (higgsing :
      context.massDeformation.FundamentalCondensateHiggsesOneColor)
    (heavyMesons :
      context.massDeformation.SatisfiesHeavyMesonFTerms)
    (lowEnergyFields :
      context.massDeformation.LowEnergyFieldCalculation)
    (exceptionalBoundaryOpen :
      context.framework.ExceptionalBoundaryInstantonResult)
    (proposal : context.framework.SeibergDualityProposal)
    (fixedPointOpen :
      context.framework.fixedPointClaimNotProved
        context.framework.parameters)
    (dualityOpen :
      context.framework.dualityProposalNotProved
        context.framework.parameters)
    (grounding : context.framework.TheoryModelGrounding) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have dictionaryCertificate :=
    dual_dictionary_route_is_semantically_realized
      context electric magnetic dictionary superpotential charges
        representations superpotentialCharges
  have anomalyCertificate :=
    anomaly_matching_route_is_semantically_realized
      context dictionaryCertificate electricCalculation magneticCalculation
  have windowCertificate :=
    conformal_window_route_is_semantically_realized
      context positiveFlavors fixedPoint dimension unitarity
  have dualCertificate :=
    dual_of_dual_route_is_semantically_realized
      context dictionaryCertificate secondDualLocal
        secondSuperpotential secondFTerms
  have massCertificate :=
    mass_deformation_route_is_semantically_realized
      context dictionaryCertificate massLocal massFTerms higgsing
        heavyMesons lowEnergyFields exceptionalBoundaryOpen
  have assessmentCertificate :=
    qualified_assessment_route_is_semantically_realized
      context dictionaryCertificate anomalyCertificate windowCertificate
        dualCertificate massCertificate proposal fixedPointOpen
        dualityOpen grounding
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.dualDictionary, .anomalyMatching, .conformalWindow,
      .dualOfDual, .massDeformation, .qualifiedAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dictionaryCertificate
  · exact anomalyCertificate
  · exact windowCertificate
  · exact dualCertificate
  · exact massCertificate
  · exact assessmentCertificate

end SemanticContext

end PhysicsLogic.Papers.SeibergDuality1994
