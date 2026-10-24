import PhysicsLogic.Papers.SeibergDuality1994
import PhysicsLogic.Papers.SeibergDuality1994.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Seiberg Duality 1994

Every source-map atom is interpreted in the primary SQCD semantics, and every
route is certified with its declared premises.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Logic

universe u

structure SemanticContext (FieldValue : Type u) where
  duality : DualityFramework
  dualOfDual : DualOfDualFramework FieldValue
  massDeformation : MassDeformationFramework FieldValue
  mesonDimension : Rat
  interactingFixedPointFor : SQCDParameters → Prop

namespace SemanticContext

variable {FieldValue : Type u} [Field FieldValue]

def colorsRat (context : SemanticContext FieldValue) : Rat :=
  context.duality.parameters.colors

def flavorsRat (context : SemanticContext FieldValue) : Rat :=
  context.duality.parameters.flavors

def interpretAtom (context : SemanticContext FieldValue) : Atom → Prop
  | .electricTheoryIsSUWithNfFlavors =>
      0 < context.duality.parameters.colors ∧
        0 < context.duality.parameters.flavors
  | .dualityRangeMakesRanksNonzero =>
      context.duality.parameters.HasMagneticDescription ∧
        context.flavorsRat ≠ 0 ∧
        context.flavorsRat - context.colorsRat ≠ 0 ∧
        context.massDeformation.parameters =
          context.duality.parameters
  | .magneticGaugeRankIsNfMinusNc =>
      context.duality.parameters.magneticColors =
        context.duality.parameters.flavors -
          context.duality.parameters.colors
  | .electricMagneticDescriptionsProposedToShareIRPhysics =>
      context.duality.SeibergDualityProposal
  | .electricMesonIsCompositeAndMagneticMesonIsElementary =>
      MesonOperatorsHavePaperContent
  | .electricAndMagneticMesonChargesMatch =>
      electricMesonCharges context.colorsRat context.flavorsRat =
        elementaryMagneticMesonCharges
          context.colorsRat context.flavorsRat
  | .electricAndMagneticBaryonsHaveMappedQuarkPowers =>
      BaryonOperatorsHavePaperContent
        context.duality.parameters.colors
        context.duality.parameters.flavors
  | .electricAndMagneticBaryonChargesMatch =>
      electricBaryonCharges context.colorsRat context.flavorsRat =
        magneticBaryonCharges context.colorsRat context.flavorsRat
  | .magneticSuperpotentialHasMesonQuarkAntiquarkContent =>
      MagneticSuperpotentialHasPaperContent
  | .magneticSuperpotentialHasRequiredCharges =>
      (magneticSuperpotentialCharges
          context.colorsRat context.flavorsRat).baryon = 0 ∧
        (magneticSuperpotentialCharges
          context.colorsRat context.flavorsRat).rCharge = 2
  | .matterFieldsHavePaperNonAbelianRepresentations =>
      MatterFieldsHavePaperNonAbelianRepresentations
  | .magneticSuperpotentialContractsAllNonAbelianIndices =>
      MagneticSuperpotentialNonAbelianIndicesContract
  | .magneticQuarkPairIsFundamentalAndAntifundamental =>
      context.massDeformation.LastMagneticFlavorIsFundamentalPair
  | .electricAnomaliesHaveDisplayedValues =>
      electricAnomalies context.colorsRat context.flavorsRat =
        paperAnomalies context.colorsRat context.flavorsRat
  | .magneticAnomaliesHaveDisplayedValues =>
      magneticAnomalies context.colorsRat context.flavorsRat =
        paperAnomalies context.colorsRat context.flavorsRat
  | .allSixContinuousAnomaliesMatch =>
      electricAnomalies context.colorsRat context.flavorsRat =
        magneticAnomalies context.colorsRat context.flavorsRat
  | .interactingFixedPointExistsThroughoutWindow =>
      context.interactingFixedPointFor context.duality.parameters ∧
        0 < context.flavorsRat
  | .mesonHasSuperconformalDimension =>
      context.mesonDimension =
        mesonScalingDimension context.colorsRat context.flavorsRat
  | .scalarMesonObeysUnitarityBound =>
      1 ≤ context.mesonDimension
  | .unitarityRequiresLowerConformalWindowBound =>
      3 * context.colorsRat ≤ 2 * context.flavorsRat
  | .applyingDualRankMapTwiceRecoversNc =>
      context.duality.parameters.flavors -
          context.duality.parameters.magneticColors =
        context.duality.parameters.colors
  | .secondDualSuperpotentialHasEquationThreeSix =>
      context.dualOfDual.HasPaperSuperpotential
  | .secondDualMesonFTermsHold =>
      context.dualOfDual.SatisfiesMesonFTerms
  | .secondDualMesonsIntegrateOut =>
      context.dualOfDual.MesonsIntegrateOutToOriginal
  | .oneFlavorMassIsNonzero =>
      context.massDeformation.HasNonzeroSingleFlavorMass
  | .massDeformedSuperpotentialHasPaperForm =>
      context.massDeformation.HasPaperMassDeformedSuperpotential
  | .magneticMassFTermsHaveAllThreeComponentEquations =>
      context.massDeformation.SatisfiesMassDeformationFTerms
  | .lastMagneticFlavorCondenses =>
      context.massDeformation.LastMagneticFlavorCondenses
  | .condensateHiggsesOneMagneticColor =>
      context.massDeformation.higgsedMagneticRank =
        context.massDeformation.parameters.magneticColors - 1
  | .massiveQuarkFTermsSetHeavyMesonComponentsZero =>
      context.massDeformation.SatisfiesMassiveQuarkFTerms
  | .lowEnergyFieldsHavePaperForm =>
      context.massDeformation.LowEnergyFieldCalculation
  | .oneFlavorMassFlowMatchesDualRankRule =>
      context.massDeformation.MassDeformationMatchesDualRankRule

def interpretFormula
    (context : SemanticContext FieldValue)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext FieldValue) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext FieldValue) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

theorem dual_dictionary_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (electricSetup :
      0 < context.duality.parameters.colors ∧
        0 < context.duality.parameters.flavors)
    (rankConditions :
      context.duality.parameters.HasMagneticDescription ∧
        context.flavorsRat ≠ 0 ∧
        context.flavorsRat - context.colorsRat ≠ 0 ∧
        context.massDeformation.parameters =
          context.duality.parameters)
    (proposal : context.duality.SeibergDualityProposal)
    (magneticMatterRepresentations :
      context.massDeformation.LastMagneticFlavorIsFundamentalPair) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualDictionary := by
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .electricSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .electricSetup
        (.atom .electricTheoryIsSUWithNfFlavors)
        (by rfl) electricSetup
  have rankClaim :
      argument.ClaimHolds context.interpretAtom .rankConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .rankConditions
        (.atom .dualityRangeMakesRanksNonzero)
        (by rfl) rankConditions
  have magneticRank :
      context.duality.parameters.magneticColors =
        context.duality.parameters.flavors -
          context.duality.parameters.colors := rfl
  have magneticRankClaim :
      argument.ClaimHolds context.interpretAtom .magneticRank :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticRank
        (.atom .magneticGaugeRankIsNfMinusNc)
        (by rfl) magneticRank
  have proposalClaim :
      argument.ClaimHolds context.interpretAtom .dualityProposal :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dualityProposal
        (.atom .electricMagneticDescriptionsProposedToShareIRPhysics)
        (by rfl) proposal
  have mesonContent :=
    meson_operators_have_composite_and_elementary_content
  have mesonContentClaim :
      argument.ClaimHolds context.interpretAtom .mesonContent :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mesonContent
        (.atom .electricMesonIsCompositeAndMagneticMesonIsElementary)
        (by rfl) mesonContent
  have mesonMap :=
    meson_operator_charges_match context.colorsRat context.flavorsRat
  have mesonClaim :
      argument.ClaimHolds context.interpretAtom .mesonMap :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mesonMap
        (.atom .electricAndMagneticMesonChargesMatch)
        (by rfl) mesonMap
  have baryonContent :=
    baryon_operators_have_electric_and_magnetic_quark_powers
      context.duality.parameters.colors
      context.duality.parameters.flavors
  have baryonContentClaim :
      argument.ClaimHolds context.interpretAtom .baryonContent :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .baryonContent
        (.atom .electricAndMagneticBaryonsHaveMappedQuarkPowers)
        (by rfl) baryonContent
  have baryonMap :=
    baryon_operator_charges_match
      context.colorsRat context.flavorsRat
      rankConditions.2.1 rankConditions.2.2.1
  have baryonClaim :
      argument.ClaimHolds context.interpretAtom .baryonMap :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .baryonMap
        (.atom .electricAndMagneticBaryonChargesMatch)
        (by rfl) baryonMap
  have superpotentialContent :=
    magnetic_superpotential_has_meson_quark_antiquark_content
  have superpotentialContentClaim :
      argument.ClaimHolds
        context.interpretAtom .magneticSuperpotentialContent :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticSuperpotentialContent
        (.atom .magneticSuperpotentialHasMesonQuarkAntiquarkContent)
        (by rfl) superpotentialContent
  have superpotential :=
    magnetic_superpotential_has_baryon_zero_and_r_charge_two
      context.colorsRat context.flavorsRat
      rankConditions.2.1 rankConditions.2.2.1
  have superpotentialClaim :
      argument.ClaimHolds context.interpretAtom .magneticSuperpotential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticSuperpotential
        (.atom .magneticSuperpotentialHasRequiredCharges)
        (by rfl) superpotential
  have representationTable :=
    matter_fields_have_paper_nonabelian_representations
  have representationTableClaim :
      argument.ClaimHolds
        context.interpretAtom .matterRepresentationTable :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .matterRepresentationTable
        (.atom .matterFieldsHavePaperNonAbelianRepresentations)
        (by rfl) representationTable
  have nonAbelianInvariant :=
    magnetic_superpotential_contracts_all_nonabelian_indices
  have nonAbelianInvariantClaim :
      argument.ClaimHolds context.interpretAtom
        .magneticSuperpotentialNonAbelianInvariant :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom
        .magneticSuperpotentialNonAbelianInvariant
        (.atom .magneticSuperpotentialContractsAllNonAbelianIndices)
        (by rfl) nonAbelianInvariant
  have magneticMatterRepresentationsClaim :
      argument.ClaimHolds
        context.interpretAtom .magneticMatterRepresentations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticMatterRepresentations
        (.atom .magneticQuarkPairIsFundamentalAndAntifundamental)
        (by rfl) magneticMatterRepresentations
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.specifyElectricTheory, .establishRankConditions,
       .identifyMagneticRank, .stateDualityProposal,
       .identifyMesonOperatorContent, .matchMesonCharges,
       .identifyBaryonOperatorContent, .matchBaryonCharges,
       .identifyMagneticSuperpotentialContent,
       .checkMagneticSuperpotential,
       .identifyMatterRepresentationTable,
       .checkMagneticSuperpotentialNonAbelianContractions,
       .identifyMagneticMatterRepresentations]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .specifyElectricTheory
          .electricSetup stepIdsNodup (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .establishRankConditions
          [.electricSetup] .rankConditions stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      exact rankClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyMagneticRank
          [.electricSetup, .rankConditions] .magneticRank
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      exact magneticRankClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateDualityProposal
          [.electricSetup, .magneticRank] .dualityProposal
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      exact proposalClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyMesonOperatorContent
          [.electricSetup, .magneticRank] .mesonContent
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      exact mesonContentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchMesonCharges
          [.rankConditions, .magneticRank, .mesonContent] .mesonMap
          stepIdsNodup (by decide)
      intro premises
      have _rankConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _magneticRank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      have _mesonContent :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mesonContent
            (.atom .electricMesonIsCompositeAndMagneticMesonIsElementary)
            (by rfl) (premises .mesonContent (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .mesonMap
          (.atom .electricAndMagneticMesonChargesMatch)
          (by rfl)
          (meson_operator_charges_match
            context.colorsRat context.flavorsRat)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyBaryonOperatorContent
          [.electricSetup, .magneticRank] .baryonContent
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      exact baryonContentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchBaryonCharges
          [.rankConditions, .magneticRank, .baryonContent] .baryonMap
          stepIdsNodup (by decide)
      intro premises
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _magneticRank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      have _baryonContent :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .baryonContent
            (.atom .electricAndMagneticBaryonsHaveMappedQuarkPowers)
            (by rfl) (premises .baryonContent (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .baryonMap
          (.atom .electricAndMagneticBaryonChargesMatch)
          (by rfl)
          (baryon_operator_charges_match
            context.colorsRat context.flavorsRat
            routeConditions.2.1 routeConditions.2.2.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .identifyMagneticSuperpotentialContent
          [.mesonContent, .baryonContent]
          .magneticSuperpotentialContent stepIdsNodup (by decide)
      intro premises
      have _mesonContent :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mesonContent
            (.atom .electricMesonIsCompositeAndMagneticMesonIsElementary)
            (by rfl) (premises .mesonContent (by simp))
      have _baryonContent :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .baryonContent
            (.atom .electricAndMagneticBaryonsHaveMappedQuarkPowers)
            (by rfl) (premises .baryonContent (by simp))
      exact superpotentialContentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .checkMagneticSuperpotential
          [.rankConditions, .mesonMap, .baryonMap,
           .magneticSuperpotentialContent]
          .magneticSuperpotential stepIdsNodup (by decide)
      intro premises
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _meson :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mesonMap
            (.atom .electricAndMagneticMesonChargesMatch)
            (by rfl) (premises .mesonMap (by simp))
      have _baryon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .baryonMap
            (.atom .electricAndMagneticBaryonChargesMatch)
            (by rfl) (premises .baryonMap (by simp))
      have _content :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticSuperpotentialContent
            (.atom .magneticSuperpotentialHasMesonQuarkAntiquarkContent)
            (by rfl)
            (premises .magneticSuperpotentialContent (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .magneticSuperpotential
          (.atom .magneticSuperpotentialHasRequiredCharges)
          (by rfl)
          (magnetic_superpotential_has_baryon_zero_and_r_charge_two
            context.colorsRat context.flavorsRat
            routeConditions.2.1 routeConditions.2.2.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyMatterRepresentationTable
          [.electricSetup, .magneticRank] .matterRepresentationTable
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      exact representationTableClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .checkMagneticSuperpotentialNonAbelianContractions
          [.magneticSuperpotentialContent, .matterRepresentationTable]
          .magneticSuperpotentialNonAbelianInvariant
          stepIdsNodup (by decide)
      intro premises
      have _content :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticSuperpotentialContent
            (.atom .magneticSuperpotentialHasMesonQuarkAntiquarkContent)
            (by rfl)
            (premises .magneticSuperpotentialContent (by simp))
      have _representations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .matterRepresentationTable
            (.atom .matterFieldsHavePaperNonAbelianRepresentations)
            (by rfl) (premises .matterRepresentationTable (by simp))
      exact nonAbelianInvariantClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .identifyMagneticMatterRepresentations
          [.magneticRank] .magneticMatterRepresentations
          stepIdsNodup (by decide)
      intro premises
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      exact magneticMatterRepresentationsClaim
  · change argument.ClaimsHold context.interpretAtom
      [.electricSetup, .rankConditions, .magneticRank,
       .dualityProposal, .mesonContent, .mesonMap,
       .baryonContent, .baryonMap,
       .magneticSuperpotentialContent,
       .magneticSuperpotential,
       .matterRepresentationTable,
       .magneticSuperpotentialNonAbelianInvariant,
       .magneticMatterRepresentations]
    intro claimId claimIn
    simp at claimIn
    rcases claimIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact setupClaim
    · exact rankClaim
    · exact magneticRankClaim
    · exact proposalClaim
    · exact mesonContentClaim
    · exact mesonClaim
    · exact baryonContentClaim
    · exact baryonClaim
    · exact superpotentialContentClaim
    · exact superpotentialClaim
    · exact representationTableClaim
    · exact nonAbelianInvariantClaim
    · exact magneticMatterRepresentationsClaim

theorem anomaly_matching_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .anomalyMatching := by
  have dictionaryLookup :
      routedArgument.route? .dualDictionary =
        some dualDictionaryRoute := by
    rfl
  have electricSetup :
      0 < context.duality.parameters.colors ∧
        0 < context.duality.parameters.flavors :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .electricSetup (.atom .electricTheoryIsSUWithNfFlavors)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .electricSetup
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have rankConditions :
      context.duality.parameters.HasMagneticDescription ∧
        context.flavorsRat ≠ 0 ∧
        context.flavorsRat - context.colorsRat ≠ 0 ∧
        context.massDeformation.parameters =
          context.duality.parameters :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .rankConditions (.atom .dualityRangeMakesRanksNonzero)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .rankConditions
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have magneticRank :
      context.duality.parameters.magneticColors =
        context.duality.parameters.flavors -
          context.duality.parameters.colors :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .magneticRank (.atom .magneticGaugeRankIsNfMinusNc)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .magneticRank
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have mesonMap :
      electricMesonCharges context.colorsRat context.flavorsRat =
        elementaryMagneticMesonCharges
          context.colorsRat context.flavorsRat :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .mesonMap (.atom .electricAndMagneticMesonChargesMatch)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .mesonMap
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have baryonMap :
      electricBaryonCharges context.colorsRat context.flavorsRat =
        magneticBaryonCharges context.colorsRat context.flavorsRat :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .baryonMap (.atom .electricAndMagneticBaryonChargesMatch)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .baryonMap
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have superpotential :
      (magneticSuperpotentialCharges
          context.colorsRat context.flavorsRat).baryon = 0 ∧
        (magneticSuperpotentialCharges
          context.colorsRat context.flavorsRat).rCharge = 2 :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .magneticSuperpotential
        (.atom .magneticSuperpotentialHasRequiredCharges)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .magneticSuperpotential
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .electricSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .electricSetup
        (.atom .electricTheoryIsSUWithNfFlavors)
        (by rfl) electricSetup
  have rankClaim :
      argument.ClaimHolds context.interpretAtom .rankConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .rankConditions
        (.atom .dualityRangeMakesRanksNonzero)
        (by rfl) rankConditions
  have magneticRankClaim :
      argument.ClaimHolds context.interpretAtom .magneticRank :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticRank
        (.atom .magneticGaugeRankIsNfMinusNc)
        (by rfl) magneticRank
  have mesonClaim :
      argument.ClaimHolds context.interpretAtom .mesonMap :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mesonMap
        (.atom .electricAndMagneticMesonChargesMatch)
        (by rfl) mesonMap
  have baryonClaim :
      argument.ClaimHolds context.interpretAtom .baryonMap :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .baryonMap
        (.atom .electricAndMagneticBaryonChargesMatch)
        (by rfl) baryonMap
  have superpotentialClaim :
      argument.ClaimHolds context.interpretAtom .magneticSuperpotential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticSuperpotential
        (.atom .magneticSuperpotentialHasRequiredCharges)
        (by rfl) superpotential
  have electricCalculation :=
    electric_anomalies_have_paper_values
      context.colorsRat context.flavorsRat rankConditions.2.1
  have electricClaim :
      argument.ClaimHolds
        context.interpretAtom .electricAnomalyCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .electricAnomalyCalculation
        (.atom .electricAnomaliesHaveDisplayedValues)
        (by rfl) electricCalculation
  have magneticCalculation :=
    magnetic_anomalies_have_paper_values
      context.colorsRat context.flavorsRat
      rankConditions.2.1 rankConditions.2.2.1
  have magneticClaim :
      argument.ClaimHolds
        context.interpretAtom .magneticAnomalyCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticAnomalyCalculation
        (.atom .magneticAnomaliesHaveDisplayedValues)
        (by rfl) magneticCalculation
  have matching :=
    all_six_continuous_anomalies_match
      context.colorsRat context.flavorsRat
      rankConditions.2.1 rankConditions.2.2.1
  have matchingClaim :
      argument.ClaimHolds context.interpretAtom .anomalyMatching :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .anomalyMatching
        (.atom .allSixContinuousAnomaliesMatch)
        (by rfl) matching
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound : argument.StepsSound context.interpretAtom
      [.calculateElectricAnomalies, .calculateMagneticAnomalies,
       .matchAllAnomalies] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateElectricAnomalies
          [.electricSetup, .rankConditions, .matterRepresentationTable]
          .electricAnomalyCalculation stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricSetup
            (.atom .electricTheoryIsSUWithNfFlavors)
            (by rfl) (premises .electricSetup (by simp))
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _representations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .matterRepresentationTable
            (.atom .matterFieldsHavePaperNonAbelianRepresentations)
            (by rfl) (premises .matterRepresentationTable (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .electricAnomalyCalculation
          (.atom .electricAnomaliesHaveDisplayedValues)
          (by rfl)
          (electric_anomalies_have_paper_values
            context.colorsRat context.flavorsRat routeConditions.2.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateMagneticAnomalies
          [.rankConditions, .magneticRank, .mesonMap, .baryonMap,
           .magneticSuperpotential, .matterRepresentationTable,
           .magneticSuperpotentialNonAbelianInvariant]
          .magneticAnomalyCalculation stepIdsNodup (by decide)
      intro premises
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      have _meson :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mesonMap
            (.atom .electricAndMagneticMesonChargesMatch)
            (by rfl) (premises .mesonMap (by simp))
      have _baryon :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .baryonMap
            (.atom .electricAndMagneticBaryonChargesMatch)
            (by rfl) (premises .baryonMap (by simp))
      have _superpotential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticSuperpotential
            (.atom .magneticSuperpotentialHasRequiredCharges)
            (by rfl) (premises .magneticSuperpotential (by simp))
      have _representations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .matterRepresentationTable
            (.atom .matterFieldsHavePaperNonAbelianRepresentations)
            (by rfl) (premises .matterRepresentationTable (by simp))
      have _nonAbelianInvariant :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom
            .magneticSuperpotentialNonAbelianInvariant
            (.atom .magneticSuperpotentialContractsAllNonAbelianIndices)
            (by rfl)
            (premises .magneticSuperpotentialNonAbelianInvariant
              (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .magneticAnomalyCalculation
          (.atom .magneticAnomaliesHaveDisplayedValues)
          (by rfl)
          (magnetic_anomalies_have_paper_values
            context.colorsRat context.flavorsRat
            routeConditions.2.1 routeConditions.2.2.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchAllAnomalies
          [.electricAnomalyCalculation, .magneticAnomalyCalculation]
          .anomalyMatching stepIdsNodup (by decide)
      intro premises
      have routeElectric :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricAnomalyCalculation
            (.atom .electricAnomaliesHaveDisplayedValues)
            (by rfl) (premises .electricAnomalyCalculation (by simp))
      have routeMagnetic :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticAnomalyCalculation
            (.atom .magneticAnomaliesHaveDisplayedValues)
            (by rfl) (premises .magneticAnomalyCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .anomalyMatching
          (.atom .allSixContinuousAnomaliesMatch)
          (by rfl) (routeElectric.trans routeMagnetic.symm)
  have dependencyIds :
      routedArgument.routeDependencyIds anomalyMatchingRoute =
        [.dualDictionary] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .anomalyMatching
      anomalyMatchingRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact dictionary
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem conformal_window_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (fixedPoint :
      context.interactingFixedPointFor context.duality.parameters ∧
        0 < context.flavorsRat)
    (dimensionFormula :
      context.mesonDimension =
        mesonScalingDimension context.colorsRat context.flavorsRat)
    (unitarity : 1 ≤ context.mesonDimension) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conformalWindow := by
  have fixedPointClaim :
      argument.ClaimHolds context.interpretAtom .fixedPointClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .fixedPointClaim
        (.atom .interactingFixedPointExistsThroughoutWindow)
        (by rfl) fixedPoint
  have dimensionClaim :
      argument.ClaimHolds context.interpretAtom .mesonDimension :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mesonDimension
        (.atom .mesonHasSuperconformalDimension)
        (by rfl) dimensionFormula
  have unitarityClaim :
      argument.ClaimHolds context.interpretAtom .scalarUnitarity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .scalarUnitarity
        (.atom .scalarMesonObeysUnitarityBound)
        (by rfl) unitarity
  have formulaBound :
      1 ≤ mesonScalingDimension context.colorsRat context.flavorsRat := by
    rw [← dimensionFormula]
    exact unitarity
  have lowerBound :=
    (meson_unitarity_bound_equivalent_to_lower_conformal_window
      context.colorsRat context.flavorsRat fixedPoint.2).mp formulaBound
  have lowerBoundClaim :
      argument.ClaimHolds context.interpretAtom .lowerWindowBound :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .lowerWindowBound
        (.atom .unitarityRequiresLowerConformalWindowBound)
        (by rfl) lowerBound
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.claimInteractingFixedPoint, .deriveMesonDimension,
       .applyScalarUnitarity, .deriveLowerWindowBound]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .claimInteractingFixedPoint
          .fixedPointClaim stepIdsNodup (by decide) fixedPointClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMesonDimension
          [.fixedPointClaim] .mesonDimension stepIdsNodup (by decide)
      intro premises
      have _fixedPoint :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedPointClaim
            (.atom .interactingFixedPointExistsThroughoutWindow)
            (by rfl) (premises .fixedPointClaim (by simp))
      exact dimensionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .applyScalarUnitarity
          [.fixedPointClaim] .scalarUnitarity stepIdsNodup (by decide)
      intro premises
      have _fixedPoint :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedPointClaim
            (.atom .interactingFixedPointExistsThroughoutWindow)
            (by rfl) (premises .fixedPointClaim (by simp))
      exact unitarityClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLowerWindowBound
          [.fixedPointClaim, .mesonDimension, .scalarUnitarity]
          .lowerWindowBound stepIdsNodup (by decide)
      intro premises
      have routeFixedPoint :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .fixedPointClaim
            (.atom .interactingFixedPointExistsThroughoutWindow)
            (by rfl) (premises .fixedPointClaim (by simp))
      have routeDimension :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mesonDimension
            (.atom .mesonHasSuperconformalDimension)
            (by rfl) (premises .mesonDimension (by simp))
      have routeUnitarity :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .scalarUnitarity
            (.atom .scalarMesonObeysUnitarityBound)
            (by rfl) (premises .scalarUnitarity (by simp))
      have routeFormulaBound :
          1 ≤ mesonScalingDimension
            context.colorsRat context.flavorsRat := by
        rw [← routeDimension]
        exact routeUnitarity
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .lowerWindowBound
          (.atom .unitarityRequiresLowerConformalWindowBound)
          (by rfl)
          ((meson_unitarity_bound_equivalent_to_lower_conformal_window
            context.colorsRat context.flavorsRat routeFixedPoint.2).mp
              routeFormulaBound)
  · change argument.ClaimsHold context.interpretAtom
      [.fixedPointClaim, .mesonDimension, .lowerWindowBound]
    intro claimId claimIn
    simp at claimIn
    rcases claimIn with rfl | rfl | rfl
    · exact fixedPointClaim
    · exact dimensionClaim
    · exact lowerBoundClaim

theorem dual_of_dual_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (superpotential :
      context.dualOfDual.HasPaperSuperpotential)
    (mesonFTerms :
      context.dualOfDual.SatisfiesMesonFTerms) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualOfDual := by
  have dictionaryLookup :
      routedArgument.route? .dualDictionary =
        some dualDictionaryRoute := by
    rfl
  have rankConditions :
      context.duality.parameters.HasMagneticDescription ∧
        context.flavorsRat ≠ 0 ∧
        context.flavorsRat - context.colorsRat ≠ 0 ∧
        context.massDeformation.parameters =
          context.duality.parameters :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .rankConditions (.atom .dualityRangeMakesRanksNonzero)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .rankConditions
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have magneticRank :
      context.duality.parameters.magneticColors =
        context.duality.parameters.flavors -
          context.duality.parameters.colors :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .magneticRank (.atom .magneticGaugeRankIsNfMinusNc)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .magneticRank
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have enoughFlavors :
      context.duality.parameters.colors ≤
        context.duality.parameters.flavors :=
    Nat.le_trans (Nat.le_add_right _ 2) rankConditions.1
  have involution :=
    context.duality.parameters.dual_of_dual_recovers_electric_rank
      enoughFlavors
  have involutionClaim :
      argument.ClaimHolds context.interpretAtom .dualRankInvolution :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dualRankInvolution
        (.atom .applyingDualRankMapTwiceRecoversNc)
        (by rfl) involution
  have superpotentialClaim :
      argument.ClaimHolds
        context.interpretAtom .secondDualSuperpotential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .secondDualSuperpotential
        (.atom .secondDualSuperpotentialHasEquationThreeSix)
        (by rfl) superpotential
  have fTermsClaim :
      argument.ClaimHolds
        context.interpretAtom .secondDualMesonFTerms :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .secondDualMesonFTerms
        (.atom .secondDualMesonFTermsHold)
        (by rfl) mesonFTerms
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound : argument.StepsSound context.interpretAtom
      [.dualizeGaugeRankTwice, .writeSecondDualSuperpotential,
       .calculateSecondDualMesonFTerms, .integrateSecondDualMesons] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .dualizeGaugeRankTwice
          [.rankConditions, .magneticRank] .dualRankInvolution
          stepIdsNodup (by decide)
      intro premises
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _rank :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticRank
            (.atom .magneticGaugeRankIsNfMinusNc)
            (by rfl) (premises .magneticRank (by simp))
      have routeEnough :
          context.duality.parameters.colors ≤
            context.duality.parameters.flavors :=
        Nat.le_trans (Nat.le_add_right _ 2) routeConditions.1
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .dualRankInvolution
          (.atom .applyingDualRankMapTwiceRecoversNc)
          (by rfl)
          (SQCDParameters.dual_of_dual_recovers_electric_rank
            context.duality.parameters routeEnough)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .writeSecondDualSuperpotential
          [.dualityProposal, .dualRankInvolution]
          .secondDualSuperpotential stepIdsNodup (by decide)
      intro premises
      have _proposal :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualityProposal
            (.atom .electricMagneticDescriptionsProposedToShareIRPhysics)
            (by rfl) (premises .dualityProposal (by simp))
      have _involution :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dualRankInvolution
            (.atom .applyingDualRankMapTwiceRecoversNc)
            (by rfl) (premises .dualRankInvolution (by simp))
      exact superpotentialClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateSecondDualMesonFTerms
          [.secondDualSuperpotential] .secondDualMesonFTerms
          stepIdsNodup (by decide)
      intro premises
      have _superpotential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .secondDualSuperpotential
            (.atom .secondDualSuperpotentialHasEquationThreeSix)
            (by rfl) (premises .secondDualSuperpotential (by simp))
      exact fTermsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .integrateSecondDualMesons
          [.secondDualMesonFTerms]
          .secondDualFieldReduction stepIdsNodup (by decide)
      intro premises
      have routeFTerms :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .secondDualMesonFTerms
            (.atom .secondDualMesonFTermsHold)
            (by rfl) (premises .secondDualMesonFTerms (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .secondDualFieldReduction
          (.atom .secondDualMesonsIntegrateOut)
          (by rfl)
          (DualOfDualFramework.second_dual_mesons_integrate_out_from_fterms
            context.dualOfDual routeFTerms)
  have dependencyIds :
      routedArgument.routeDependencyIds dualOfDualRoute =
        [.dualDictionary] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .dualOfDual dualOfDualRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact dictionary
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem mass_deformation_route_is_semantically_realized
    (context : SemanticContext FieldValue)
    (dictionary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (nonzeroMass :
      context.massDeformation.HasNonzeroSingleFlavorMass)
    (deformedSuperpotential :
      context.massDeformation.HasPaperMassDeformedSuperpotential)
    (fTerms : context.massDeformation.SatisfiesMassDeformationFTerms)
    (higgsingPrinciple :
      context.massDeformation.FundamentalCondensateHiggsesOneColor)
    (massiveQuarkFTerms :
      context.massDeformation.SatisfiesMassiveQuarkFTerms)
    (lowEnergy : context.massDeformation.LowEnergyFieldCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massDeformation := by
  have dictionaryLookup :
      routedArgument.route? .dualDictionary =
        some dualDictionaryRoute := by
    rfl
  have rankConditions :
      context.duality.parameters.HasMagneticDescription ∧
        context.flavorsRat ≠ 0 ∧
        context.flavorsRat - context.colorsRat ≠ 0 ∧
        context.massDeformation.parameters =
          context.duality.parameters :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .rankConditions (.atom .dualityRangeMakesRanksNonzero)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary .rankConditions
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have fundamentalPair :
      context.massDeformation.LastMagneticFlavorIsFundamentalPair :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .dualDictionary
        .magneticMatterRepresentations
        (.atom .magneticQuarkPairIsFundamentalAndAntifundamental)
        dictionary
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .dualDictionary
              .magneticMatterRepresentations
              dualDictionaryRoute dictionaryLookup
              (by simp [dualDictionaryRoute]))
          (by rfl)
  have rankConditionsClaim :
      argument.ClaimHolds context.interpretAtom .rankConditions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .rankConditions
        (.atom .dualityRangeMakesRanksNonzero)
        (by rfl) rankConditions
  have massClaim :
      argument.ClaimHolds context.interpretAtom .nonzeroFlavorMass :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nonzeroFlavorMass
        (.atom .oneFlavorMassIsNonzero) (by rfl) nonzeroMass
  have deformedSuperpotentialClaim :
      argument.ClaimHolds
        context.interpretAtom .massDeformedSuperpotential :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massDeformedSuperpotential
        (.atom .massDeformedSuperpotentialHasPaperForm)
        (by rfl) deformedSuperpotential
  have fTermClaim :
      argument.ClaimHolds context.interpretAtom .massFTerm :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massFTerm
        (.atom .magneticMassFTermsHaveAllThreeComponentEquations)
        (by rfl) fTerms
  have condensate :=
    MassDeformationFramework.mass_fterm_forces_last_magnetic_flavor_condensate
      context.massDeformation nonzeroMass fTerms
  have condensateClaim :
      argument.ClaimHolds context.interpretAtom .magneticCondensate :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticCondensate
        (.atom .lastMagneticFlavorCondenses)
        (by rfl) condensate
  have higgsed := higgsingPrinciple fundamentalPair condensate
  have higgsingClaim :
      argument.ClaimHolds context.interpretAtom .magneticHiggsing :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticHiggsing
        (.atom .condensateHiggsesOneMagneticColor)
        (by rfl) higgsed
  have massiveQuarkFTermsClaim :
      argument.ClaimHolds context.interpretAtom .massiveQuarkFTerms :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massiveQuarkFTerms
        (.atom .massiveQuarkFTermsSetHeavyMesonComponentsZero)
        (by rfl) massiveQuarkFTerms
  have lowEnergyClaim :
      argument.ClaimHolds
        context.interpretAtom .lowEnergyMassCalculation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .lowEnergyMassCalculation
        (.atom .lowEnergyFieldsHavePaperForm)
        (by rfl) lowEnergy
  have enoughFlavors :
      context.massDeformation.parameters.colors + 1 ≤
        context.massDeformation.parameters.flavors := by
    rw [rankConditions.2.2.2]
    exact Nat.le_trans
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 1)) _)
      rankConditions.1
  have consistency :=
    context.massDeformation.one_flavor_mass_deformation_matches_duality
      enoughFlavors nonzeroMass fTerms fundamentalPair
        higgsingPrinciple massiveQuarkFTerms lowEnergy
  have consistencyClaim :
      argument.ClaimHolds
        context.interpretAtom .massDeformationConsistency :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .massDeformationConsistency
        (.atom .oneFlavorMassFlowMatchesDualRankRule)
        (by rfl) consistency
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound : argument.StepsSound context.interpretAtom
      [.addOneFlavorMass, .writeMassDeformedSuperpotential,
       .solveMagneticMassFTerm,
       .deriveMagneticCondensate, .applyMagneticHiggsing,
       .solveMassiveQuarkFTerms,
       .calculateLowEnergyMassFlow, .matchMassDeformedDual] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .addOneFlavorMass
          .nonzeroFlavorMass stepIdsNodup (by decide) massClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .writeMassDeformedSuperpotential
          [.magneticSuperpotentialContent, .nonzeroFlavorMass]
          .massDeformedSuperpotential stepIdsNodup (by decide)
      intro premises
      have _content :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticSuperpotentialContent
            (.atom .magneticSuperpotentialHasMesonQuarkAntiquarkContent)
            (by rfl)
            (premises .magneticSuperpotentialContent (by simp))
      have _mass :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonzeroFlavorMass
            (.atom .oneFlavorMassIsNonzero)
            (by rfl) (premises .nonzeroFlavorMass (by simp))
      exact deformedSuperpotentialClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .solveMagneticMassFTerm
          [.massDeformedSuperpotential] .massFTerm
          stepIdsNodup (by decide)
      intro premises
      have _superpotential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massDeformedSuperpotential
            (.atom .massDeformedSuperpotentialHasPaperForm)
            (by rfl)
            (premises .massDeformedSuperpotential (by simp))
      exact fTermClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMagneticCondensate
          [.nonzeroFlavorMass, .massFTerm] .magneticCondensate
          stepIdsNodup (by decide)
      intro premises
      have routeMass :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonzeroFlavorMass
            (.atom .oneFlavorMassIsNonzero)
            (by rfl) (premises .nonzeroFlavorMass (by simp))
      have routeFTerm :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massFTerm
            (.atom .magneticMassFTermsHaveAllThreeComponentEquations)
            (by rfl) (premises .massFTerm (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .magneticCondensate
          (.atom .lastMagneticFlavorCondenses)
          (by rfl)
          (MassDeformationFramework.mass_fterm_forces_last_magnetic_flavor_condensate
            context.massDeformation routeMass routeFTerm)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .applyMagneticHiggsing
          [.magneticMatterRepresentations, .magneticCondensate]
          .magneticHiggsing
          stepIdsNodup (by decide)
      intro premises
      have routeFundamentalPair :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticMatterRepresentations
            (.atom .magneticQuarkPairIsFundamentalAndAntifundamental)
            (by rfl)
            (premises .magneticMatterRepresentations (by simp))
      have routeCondensate :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticCondensate
            (.atom .lastMagneticFlavorCondenses)
            (by rfl) (premises .magneticCondensate (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .magneticHiggsing
          (.atom .condensateHiggsesOneMagneticColor)
          (by rfl)
          (higgsingPrinciple routeFundamentalPair routeCondensate)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .solveMassiveQuarkFTerms
          [.massFTerm, .magneticHiggsing] .massiveQuarkFTerms
          stepIdsNodup (by decide)
      intro premises
      have _fTerms :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massFTerm
            (.atom .magneticMassFTermsHaveAllThreeComponentEquations)
            (by rfl) (premises .massFTerm (by simp))
      have _higgsed :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticHiggsing
            (.atom .condensateHiggsesOneMagneticColor)
            (by rfl) (premises .magneticHiggsing (by simp))
      exact massiveQuarkFTermsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .calculateLowEnergyMassFlow
          [.magneticHiggsing, .massiveQuarkFTerms]
          .lowEnergyMassCalculation
          stepIdsNodup (by decide)
      intro premises
      have _higgsed :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticHiggsing
            (.atom .condensateHiggsesOneMagneticColor)
            (by rfl) (premises .magneticHiggsing (by simp))
      have _massiveQuarkFTerms :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massiveQuarkFTerms
            (.atom .massiveQuarkFTermsSetHeavyMesonComponentsZero)
            (by rfl) (premises .massiveQuarkFTerms (by simp))
      exact lowEnergyClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .matchMassDeformedDual
          [.rankConditions, .nonzeroFlavorMass,
           .massDeformedSuperpotential, .massFTerm,
           .magneticCondensate, .magneticHiggsing,
           .massiveQuarkFTerms, .lowEnergyMassCalculation]
          .massDeformationConsistency stepIdsNodup (by decide)
      intro premises
      have routeConditions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rankConditions
            (.atom .dualityRangeMakesRanksNonzero)
            (by rfl) (premises .rankConditions (by simp))
      have _mass :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonzeroFlavorMass
            (.atom .oneFlavorMassIsNonzero)
            (by rfl) (premises .nonzeroFlavorMass (by simp))
      have _superpotential :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massDeformedSuperpotential
            (.atom .massDeformedSuperpotentialHasPaperForm)
            (by rfl)
            (premises .massDeformedSuperpotential (by simp))
      have _fTerms :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massFTerm
            (.atom .magneticMassFTermsHaveAllThreeComponentEquations)
            (by rfl) (premises .massFTerm (by simp))
      have _condensate :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticCondensate
            (.atom .lastMagneticFlavorCondenses)
            (by rfl) (premises .magneticCondensate (by simp))
      have routeHiggsed :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticHiggsing
            (.atom .condensateHiggsesOneMagneticColor)
            (by rfl) (premises .magneticHiggsing (by simp))
      have routeMassiveQuarkFTerms :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .massiveQuarkFTerms
            (.atom .massiveQuarkFTermsSetHeavyMesonComponentsZero)
            (by rfl) (premises .massiveQuarkFTerms (by simp))
      have routeLowEnergy :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lowEnergyMassCalculation
            (.atom .lowEnergyFieldsHavePaperForm)
            (by rfl) (premises .lowEnergyMassCalculation (by simp))
      have routeEnough :
          context.massDeformation.parameters.colors + 1 ≤
            context.massDeformation.parameters.flavors := by
        rw [routeConditions.2.2.2]
        exact Nat.le_trans
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 1)) _)
          routeConditions.1
      have rankIdentity :=
        SQCDParameters.one_flavor_mass_reduces_magnetic_rank_by_one
          context.massDeformation.parameters routeEnough
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .massDeformationConsistency
          (.atom .oneFlavorMassFlowMatchesDualRankRule)
          (by rfl)
          ⟨routeHiggsed.trans rankIdentity,
            by
              constructor
              · simpa [SQCDParameters.AfterOneFlavorMass] using
                  routeLowEnergy.1
              · exact ⟨routeMassiveQuarkFTerms, routeLowEnergy.2⟩⟩
  have dependencyIds :
      routedArgument.routeDependencyIds massDeformationRoute =
        [.dualDictionary] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .massDeformation
      massDeformationRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact dictionary
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext FieldValue)
    (dictionary :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualDictionary)
    (anomalies :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .anomalyMatching)
    (window :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conformalWindow)
    (involution :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dualOfDual)
    (massFlow :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .massDeformation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.SeibergDuality1994
