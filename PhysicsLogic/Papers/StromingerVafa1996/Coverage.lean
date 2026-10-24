import PhysicsLogic.Papers.StromingerVafa1996
import PhysicsLogic.Papers.StromingerVafa1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Strominger-Vafa 1996

Every source-map atom is interpreted by the paper-local framework.  The five
route certificates derive their outputs from explicit physical inputs,
calculations, protected transport, controlled asymptotics, and open scope
qualifications.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.StromingerVafa1996

open PhysicsLogic.Logic

structure SemanticContext where
  framework : Framework
  sector : ChargeSector

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .macroscopicSetup =>
      context.framework.MacroscopicBlackHoleSetup context.sector
  | .nearHorizonCalculation =>
      context.framework.NearHorizonCalculation context.sector
  | .horizonAreaCalculation =>
      context.framework.HorizonAreaCalculation context.sector
  | .bekensteinHawkingCalculation =>
      context.framework.BekensteinHawkingCalculation context.sector
  | .largeChargeReliability =>
      context.sector.LargeChargeRegime ∧
        context.framework.semiclassicalBlackHoleReliable context.sector
  | .macroscopicEntropy =>
      context.framework.EstablishedMacroscopicEntropyAt context.sector

  | .dbraneBPSSetup =>
      context.framework.DbraneBPSSetup context.sector
  | .selectedSymmetricProductCountingInput =>
      context.framework.SelectedSymmetricProductCountingInput context.sector
  | .momentumChargeIdentification =>
      context.framework.momentumEqualsAxionCharge context.sector
  | .ellipticGenusProperties =>
      context.framework.ellipticGenusIsWeightedBPSCount context.sector ∧
        context.framework.ellipticGenusModuliIndependent context.sector ∧
          context.framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
            context.sector
  | .cardyApplicability =>
      context.framework.cardyAsymptoticsApplicable context.sector ∧
        context.framework.weakDbraneDescriptionReliable context.sector
  | .microscopicDataCalculation =>
      context.framework.MicroscopicDataCalculation context.sector
  | .cardyGrowthCalculation =>
      context.framework.CardyGrowthCalculation context.sector
  | .ellipticGenusCalculation =>
      context.framework.EllipticGenusCalculation context.sector
  | .microscopicIndexGrowth =>
      context.framework.EstablishedMicroscopicIndexGrowthAt context.sector

  | .weakStrongConnection =>
      context.framework.weakToStrongCouplingConnection context.sector
  | .ellipticGenusProtection =>
      context.framework.ellipticGenusProtectedAcrossConnection context.sector
  | .indexedGrowthEquality =>
      context.framework.indexedGrowthAt .weakDbrane context.sector =
        context.framework.indexedGrowthAt .strongBlackHole context.sector
  | .transferCalculation =>
      (context.framework.protectedIndexContext context.sector)
        |>.TransferCalculation
  | .protectedTargetGrowth =>
      (context.framework.protectedIndexContext context.sector)
        |>.EstablishedProtectedIndexPredictionAt
          (context.framework.protectedIndexModel context.sector)

  | .leadingAgreementCalculation =>
      context.framework.LeadingEntropyAgreementCalculation context.sector
  | .microscopicOrigin =>
      context.framework.EstablishedMicroscopicOriginAt context.sector

  | .generalSymmetricProductConjecture =>
      context.framework.GeneralSymmetricProductConjecture context.sector
  | .moduliQualification =>
      context.framework.actualBPSDegeneracyMayDependOnModuli context.sector ∧
        context.framework.ellipticGenusModuliIndependent context.sector ∧
          context.framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
            context.sector
  | .regimeNonoverlap =>
      context.framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
        context.sector
  | .finiteChargeQualification =>
      context.framework.finiteChargeExactEqualityNotClaimed context.sector
  | .informationPuzzleOpen =>
      context.framework.informationPuzzleResolutionOpen context.sector
  | .otherCompactificationsOpen =>
      context.framework.otherCompactificationCountsOpen context.sector
  | .completeScopedConclusion =>
      context.framework.EstablishedMicroscopicOriginAt context.sector ∧
        context.framework.ScopeQualificationsAt context.sector

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext)
    (premiseIds : List ClaimId)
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
    (context : SemanticContext)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext)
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

theorem macroscopic_entropy_route_is_semantically_realized
    (context : SemanticContext)
    (route :
      context.framework.MacroscopicEntropyRouteApplicableAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicEntropy := by
  have setupClaim :=
    atomClaim context .macroSetup .macroscopicSetup (by rfl) route.1
  have nearClaim :=
    atomClaim context .nearHorizon .nearHorizonCalculation
      (by rfl) route.2.1
  have areaClaim :=
    atomClaim context .areaCalculation .horizonAreaCalculation
      (by rfl) route.2.2.1
  have entropyClaim :=
    atomClaim context .entropyCalculation .bekensteinHawkingCalculation
      (by rfl) route.2.2.2.1
  have reliabilityClaim :=
    atomClaim context .macroReliability .largeChargeReliability
      (by rfl) ⟨route.2.2.2.2.1, route.2.2.2.2.2⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom
        macroscopicEntropyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMacroSetup, .supplyNearHorizonCalculation,
        .supplyAreaCalculation, .supplyEntropyCalculation,
        .stateMacroReliability, .deriveMacroEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMacroSetup
        .macroSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNearHorizonCalculation
        .nearHorizon (by decide) nearClaim
    · exact certifyPremiseFreeStep context .supplyAreaCalculation
        .areaCalculation (by decide) areaClaim
    · exact certifyPremiseFreeStep context .supplyEntropyCalculation
        .entropyCalculation (by decide) entropyClaim
    · exact certifyPremiseFreeStep context .stateMacroReliability
        .macroReliability (by decide) reliabilityClaim
    · apply certifyPremiseAwareStep context .deriveMacroEntropy
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        .macroEntropy (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        premises .macroSetup .macroscopicSetup (by simp) (by rfl)
      have selectedNear := atomOfPremise context
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        premises .nearHorizon .nearHorizonCalculation (by simp) (by rfl)
      have selectedArea := atomOfPremise context
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        premises .areaCalculation .horizonAreaCalculation
          (by simp) (by rfl)
      have selectedEntropy := atomOfPremise context
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        premises .entropyCalculation .bekensteinHawkingCalculation
          (by simp) (by rfl)
      have selectedReliability := atomOfPremise context
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability]
        premises .macroReliability .largeChargeReliability
          (by simp) (by rfl)
      exact atomClaim context .macroEntropy .macroscopicEntropy (by rfl)
        (context.framework.macroscopic_inputs_establish_black_hole_entropy
          ⟨selectedSetup, selectedNear, selectedArea, selectedEntropy,
            selectedReliability.1, selectedReliability.2⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds macroscopicEntropyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .macroscopicEntropy macroscopicEntropyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem microscopic_index_route_is_semantically_realized
    (context : SemanticContext)
    (route :
      context.framework.MicroscopicIndexRouteApplicableAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicIndex := by
  have setupClaim :=
    atomClaim context .microSetup .dbraneBPSSetup (by rfl) route.1
  have symmetricClaim :=
    atomClaim context .selectedSymmetricProduct
      .selectedSymmetricProductCountingInput
      (by rfl) route.2.1
  have momentumClaim :=
    atomClaim context .momentumCharge .momentumChargeIdentification
      (by rfl) route.2.2.1
  have ellipticClaim :=
    atomClaim context .ellipticProperties .ellipticGenusProperties
      (by rfl)
      ⟨route.2.2.2.1, route.2.2.2.2.1, route.2.2.2.2.2.1⟩
  have cardyRegimeClaim :=
    atomClaim context .cardyRegime .cardyApplicability (by rfl)
      ⟨route.2.2.2.2.2.2.1, route.2.2.2.2.2.2.2.1⟩
  have dataClaim :=
    atomClaim context .microData .microscopicDataCalculation
      (by rfl) route.2.2.2.2.2.2.2.2.1
  have cardyClaim :=
    atomClaim context .cardyGrowth .cardyGrowthCalculation
      (by rfl) route.2.2.2.2.2.2.2.2.2.1
  have ellipticCalculationClaim :=
    atomClaim context .ellipticCalculation .ellipticGenusCalculation
      (by rfl) route.2.2.2.2.2.2.2.2.2.2
  have stepsSound :
      argument.StepsSound context.interpretAtom
        microscopicIndexRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMicroSetup, .stateSelectedSymmetricProduct, .stateMomentumCharge,
        .stateEllipticProperties, .stateCardyRegime, .supplyMicroData,
        .supplyCardyGrowth, .supplyEllipticCalculation,
        .deriveMicroGrowth]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMicroSetup
        .microSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateSelectedSymmetricProduct
        .selectedSymmetricProduct (by decide) symmetricClaim
    · exact certifyPremiseFreeStep context .stateMomentumCharge
        .momentumCharge (by decide) momentumClaim
    · exact certifyPremiseFreeStep context .stateEllipticProperties
        .ellipticProperties (by decide) ellipticClaim
    · exact certifyPremiseFreeStep context .stateCardyRegime
        .cardyRegime (by decide) cardyRegimeClaim
    · exact certifyPremiseFreeStep context .supplyMicroData
        .microData (by decide) dataClaim
    · exact certifyPremiseFreeStep context .supplyCardyGrowth
        .cardyGrowth (by decide) cardyClaim
    · exact certifyPremiseFreeStep context .supplyEllipticCalculation
        .ellipticCalculation (by decide) ellipticCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMicroGrowth
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        .microGrowth (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .microSetup .dbraneBPSSetup (by simp) (by rfl)
      have selectedSymmetric := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .selectedSymmetricProduct
          .selectedSymmetricProductCountingInput (by simp) (by rfl)
      have selectedMomentum := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .momentumCharge .momentumChargeIdentification
          (by simp) (by rfl)
      have selectedElliptic := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .ellipticProperties .ellipticGenusProperties
          (by simp) (by rfl)
      have selectedCardyRegime := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .cardyRegime .cardyApplicability (by simp) (by rfl)
      have selectedData := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .microData .microscopicDataCalculation (by simp) (by rfl)
      have selectedCardy := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .cardyGrowth .cardyGrowthCalculation (by simp) (by rfl)
      have selectedEllipticCalculation := atomOfPremise context
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation]
        premises .ellipticCalculation .ellipticGenusCalculation
          (by simp) (by rfl)
      exact atomClaim context .microGrowth .microscopicIndexGrowth (by rfl)
        (context.framework.microscopic_inputs_establish_indexed_bps_growth
          ⟨selectedSetup, selectedSymmetric, selectedMomentum,
            selectedElliptic.1, selectedElliptic.2.1,
              selectedElliptic.2.2, selectedCardyRegime.1,
                selectedCardyRegime.2, selectedData, selectedCardy,
                  selectedEllipticCalculation⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds microscopicIndexRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .microscopicIndex microscopicIndexRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem protected_transport_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicIndex)
    (connection :
      context.framework.weakToStrongCouplingConnection context.sector)
    (protection :
      context.framework.ellipticGenusProtectedAcrossConnection
        context.sector)
    (growthEquality :
      context.framework.indexedGrowthAt .weakDbrane context.sector =
        context.framework.indexedGrowthAt .strongBlackHole context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protectedTransport := by
  have transfer :=
    context.framework
      |>.elliptic_genus_equality_realizes_transfer_calculation context.sector
  have connectionClaim :=
    atomClaim context .couplingConnection .weakStrongConnection
      (by rfl) connection
  have protectionClaim :=
    atomClaim context .indexProtection .ellipticGenusProtection
      (by rfl) protection
  have equalityClaim :=
    atomClaim context .growthEquality .indexedGrowthEquality
      (by rfl) growthEquality
  have transferClaim :=
    atomClaim context .transferBridge .transferCalculation
      (by rfl) transfer
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds protectedTransportRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.macroscopicEntropy, .microscopicIndex]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact macroscopicCertificate
    · exact microscopicCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        protectedTransportRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCouplingConnection, .stateIndexProtection,
        .stateGrowthEquality, .supplyTransferBridge, .deriveTargetGrowth]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCouplingConnection
        .couplingConnection (by decide) connectionClaim
    · exact certifyPremiseFreeStep context .stateIndexProtection
        .indexProtection (by decide) protectionClaim
    · exact certifyPremiseFreeStep context .stateGrowthEquality
        .growthEquality (by decide) equalityClaim
    · exact certifyPremiseFreeStep context .supplyTransferBridge
        .transferBridge (by decide) transferClaim
    · apply certifyPremiseAwareStep context .deriveTargetGrowth
        [.macroReliability, .microGrowth, .couplingConnection, .indexProtection,
          .growthEquality, .transferBridge]
        .targetGrowth (by decide)
      intro premises
      have selectedReliability := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .macroReliability .largeChargeReliability
          (by simp) (by rfl)
      have selectedMicroscopic := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .microGrowth .microscopicIndexGrowth
          (by simp) (by rfl)
      have selectedConnection := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .couplingConnection .weakStrongConnection
          (by simp) (by rfl)
      have selectedProtection := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .indexProtection .ellipticGenusProtection
          (by simp) (by rfl)
      have selectedEquality := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .growthEquality .indexedGrowthEquality
          (by simp) (by rfl)
      have selectedTransfer := atomOfPremise context
        [.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge]
        premises .transferBridge .transferCalculation
          (by simp) (by rfl)
      have selectedRoute :
          (context.framework.protectedIndexContext context.sector)
            |>.ProtectedIndexRouteApplicableAt
              (context.framework.protectedIndexModel context.sector) :=
        ⟨context.framework.paper_inputs_realize_selected_protected_index_setup
            selectedMicroscopic.1.1
            selectedMicroscopic.1.2.2.2.2.2.2.2.1
            selectedReliability,
          ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, selectedMicroscopic.2.2.2.2⟩⟩,
          ⟨⟨rfl, rfl, selectedConnection⟩,
            ⟨rfl, rfl, rfl, selectedProtection, selectedEquality⟩⟩,
          selectedTransfer⟩
      exact atomClaim context .targetGrowth .protectedTargetGrowth
        (by rfl)
        ((context.framework.protectedIndexContext context.sector
          |>.applicable_route_establishes_protected_target_prediction)
          selectedRoute)
  exact certifyRoute context .protectedTransport protectedTransportRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem entropy_match_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicIndex)
    (transportCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .protectedTransport)
    (leadingCalculation :
      context.framework.LeadingEntropyAgreementCalculation context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyMatch := by
  have leadingClaim :=
    atomClaim context .leadingCalculation .leadingAgreementCalculation
      (by rfl) leadingCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds entropyMatchRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.macroscopicEntropy, .microscopicIndex, .protectedTransport]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact macroscopicCertificate
    · exact microscopicCertificate
    · exact transportCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        entropyMatchRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyLeadingCalculation, .deriveEntropyMatch]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyLeadingCalculation
        .leadingCalculation (by decide) leadingClaim
    · apply certifyPremiseAwareStep context .deriveEntropyMatch
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation]
        .entropyMatch (by decide)
      intro premises
      have selectedMacroscopic := atomOfPremise context
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation]
        premises .macroEntropy .macroscopicEntropy (by simp) (by rfl)
      have selectedMicroscopic := atomOfPremise context
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation]
        premises .microGrowth .microscopicIndexGrowth (by simp) (by rfl)
      have selectedTransport := atomOfPremise context
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation]
        premises .targetGrowth .protectedTargetGrowth (by simp) (by rfl)
      have selectedLeading := atomOfPremise context
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation]
        premises .leadingCalculation .leadingAgreementCalculation
          (by simp) (by rfl)
      have selectedRoute :
          context.framework.EntropyMatchRouteApplicableAt context.sector :=
        ⟨selectedMacroscopic, selectedMicroscopic, selectedTransport,
          selectedLeading⟩
      exact atomClaim context .entropyMatch .microscopicOrigin (by rfl)
        (context.framework
          |>.protected_index_and_black_hole_calculations_establish_leading_match
            selectedRoute)
  exact certifyRoute context .entropyMatch entropyMatchRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_qualifications_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicIndex)
    (transportCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .protectedTransport)
    (matchCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyMatch)
    (generalConjecture :
      context.framework.GeneralSymmetricProductConjecture context.sector)
    (actualMayVary :
      context.framework.actualBPSDegeneracyMayDependOnModuli
        context.sector)
    (moduliIndependent :
      context.framework.ellipticGenusModuliIndependent context.sector)
    (sameLeadingGrowth :
      context.framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
        context.sector)
    (nonoverlap :
      context.framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
        context.sector)
    (notExact :
      context.framework.finiteChargeExactEqualityNotClaimed context.sector)
    (informationOpen :
      context.framework.informationPuzzleResolutionOpen context.sector)
    (compactificationsOpen :
      context.framework.otherCompactificationCountsOpen context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications := by
  have generalClaim :=
    atomClaim context .generalSymmetricProduct
      .generalSymmetricProductConjecture (by rfl) generalConjecture
  have moduliClaim :=
    atomClaim context .moduliScope .moduliQualification (by rfl)
      ⟨actualMayVary, moduliIndependent, sameLeadingGrowth⟩
  have regimeClaim :=
    atomClaim context .regimeScope .regimeNonoverlap (by rfl) nonoverlap
  have finiteClaim :=
    atomClaim context .finiteChargeScope .finiteChargeQualification
      (by rfl) notExact
  have informationClaim :=
    atomClaim context .informationScope .informationPuzzleOpen
      (by rfl) informationOpen
  have compactificationClaim :=
    atomClaim context .compactificationScope .otherCompactificationsOpen
      (by rfl) compactificationsOpen
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeQualificationsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.entropyMatch, .macroscopicEntropy, .microscopicIndex,
        .protectedTransport]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact matchCertificate
    · exact macroscopicCertificate
    · exact microscopicCertificate
    · exact transportCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scopeQualificationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralSymmetricProductConjecture, .stateModuliScope,
        .stateRegimeScope, .stateFiniteChargeScope, .stateInformationScope,
        .stateCompactificationScope, .deriveScopedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateGeneralSymmetricProductConjecture
        .generalSymmetricProduct (by decide) generalClaim
    · exact certifyPremiseFreeStep context .stateModuliScope
        .moduliScope (by decide) moduliClaim
    · exact certifyPremiseFreeStep context .stateRegimeScope
        .regimeScope (by decide) regimeClaim
    · exact certifyPremiseFreeStep context .stateFiniteChargeScope
        .finiteChargeScope (by decide) finiteClaim
    · exact certifyPremiseFreeStep context .stateInformationScope
        .informationScope (by decide) informationClaim
    · exact certifyPremiseFreeStep context .stateCompactificationScope
        .compactificationScope (by decide) compactificationClaim
    · apply certifyPremiseAwareStep context .deriveScopedConclusion
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        .scopedConclusion (by decide)
      intro premises
      have selectedOrigin := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .entropyMatch .microscopicOrigin (by simp) (by rfl)
      have selectedGeneral := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .generalSymmetricProduct
          .generalSymmetricProductConjecture (by simp) (by rfl)
      have selectedModuli := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .moduliScope .moduliQualification (by simp) (by rfl)
      have selectedRegime := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .regimeScope .regimeNonoverlap (by simp) (by rfl)
      have selectedFinite := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .finiteChargeScope .finiteChargeQualification
          (by simp) (by rfl)
      have selectedInformation := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .informationScope .informationPuzzleOpen
          (by simp) (by rfl)
      have selectedCompactification := atomOfPremise context
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope]
        premises .compactificationScope .otherCompactificationsOpen
          (by simp) (by rfl)
      have selectedScope :
          context.framework.ScopeQualificationsAt context.sector :=
        ⟨selectedGeneral, selectedModuli.1, selectedModuli.2.1,
          selectedModuli.2.2, selectedRegime, selectedFinite,
          selectedInformation, selectedCompactification⟩
      exact atomClaim context .scopedConclusion .completeScopedConclusion
        (by rfl)
        (context.framework.complete_argument_retains_scope_qualifications
          selectedOrigin selectedScope)
  exact certifyRoute context .scopeQualifications scopeQualificationsRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext)
    (macroscopicRoute :
      context.framework.MacroscopicEntropyRouteApplicableAt context.sector)
    (microscopicRoute :
      context.framework.MicroscopicIndexRouteApplicableAt context.sector)
    (connection :
      context.framework.weakToStrongCouplingConnection context.sector)
    (protection :
      context.framework.ellipticGenusProtectedAcrossConnection
        context.sector)
    (growthEquality :
      context.framework.indexedGrowthAt .weakDbrane context.sector =
        context.framework.indexedGrowthAt .strongBlackHole context.sector)
    (leadingCalculation :
      context.framework.LeadingEntropyAgreementCalculation context.sector)
    (generalConjecture :
      context.framework.GeneralSymmetricProductConjecture context.sector)
    (actualMayVary :
      context.framework.actualBPSDegeneracyMayDependOnModuli
        context.sector)
    (moduliIndependent :
      context.framework.ellipticGenusModuliIndependent context.sector)
    (sameLeadingGrowth :
      context.framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
        context.sector)
    (nonoverlap :
      context.framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
        context.sector)
    (notExact :
      context.framework.finiteChargeExactEqualityNotClaimed context.sector)
    (informationOpen :
      context.framework.informationPuzzleResolutionOpen context.sector)
    (compactificationsOpen :
      context.framework.otherCompactificationCountsOpen context.sector) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have macroscopicCertificate :=
    macroscopic_entropy_route_is_semantically_realized
      context macroscopicRoute
  have microscopicCertificate :=
    microscopic_index_route_is_semantically_realized
      context microscopicRoute
  have transportCertificate :=
    protected_transport_route_is_semantically_realized
      context macroscopicCertificate microscopicCertificate
        connection protection growthEquality
  have matchCertificate :=
    entropy_match_route_is_semantically_realized
      context macroscopicCertificate microscopicCertificate
        transportCertificate leadingCalculation
  have scopeCertificate :=
    scope_qualifications_route_is_semantically_realized
      context macroscopicCertificate microscopicCertificate
        transportCertificate matchCertificate generalConjecture actualMayVary
        moduliIndependent sameLeadingGrowth nonoverlap notExact
        informationOpen compactificationsOpen
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.macroscopicEntropy, .microscopicIndex, .protectedTransport,
      .entropyMatch, .scopeQualifications]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact macroscopicCertificate
  · exact microscopicCertificate
  · exact transportCertificate
  · exact matchCertificate
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (macroscopicRoute :
      context.framework.MacroscopicEntropyRouteApplicableAt context.sector)
    (microscopicRoute :
      context.framework.MicroscopicIndexRouteApplicableAt context.sector)
    (connection :
      context.framework.weakToStrongCouplingConnection context.sector)
    (protection :
      context.framework.ellipticGenusProtectedAcrossConnection
        context.sector)
    (growthEquality :
      context.framework.indexedGrowthAt .weakDbrane context.sector =
        context.framework.indexedGrowthAt .strongBlackHole context.sector)
    (leadingCalculation :
      context.framework.LeadingEntropyAgreementCalculation context.sector)
    (generalConjecture :
      context.framework.GeneralSymmetricProductConjecture context.sector)
    (actualMayVary :
      context.framework.actualBPSDegeneracyMayDependOnModuli
        context.sector)
    (moduliIndependent :
      context.framework.ellipticGenusModuliIndependent context.sector)
    (sameLeadingGrowth :
      context.framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
        context.sector)
    (nonoverlap :
      context.framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
        context.sector)
    (notExact :
      context.framework.finiteChargeExactEqualityNotClaimed context.sector)
    (informationOpen :
      context.framework.informationPuzzleResolutionOpen context.sector)
    (compactificationsOpen :
      context.framework.otherCompactificationCountsOpen context.sector) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable
    context macroscopicRoute microscopicRoute connection protection
      growthEquality leadingCalculation generalConjecture actualMayVary
        moduliIndependent sameLeadingGrowth nonoverlap notExact
          informationOpen compactificationsOpen

end SemanticContext

end PhysicsLogic.Papers.StromingerVafa1996
