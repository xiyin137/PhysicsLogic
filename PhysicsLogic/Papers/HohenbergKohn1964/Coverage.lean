import PhysicsLogic.Papers.HohenbergKohn1964
import PhysicsLogic.Papers.HohenbergKohn1964.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hohenberg-Kohn 1964

Every source atom is interpreted in the paper-local density-functional
semantics. Route certificates derive their outputs from explicit physical,
mathematical, approximation, and expectation hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.HohenbergKohn1964

open PhysicsLogic.Logic

universe uPotential uGroundState uDensity uApproximation

structure SemanticContext
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity)
    (Approximation : Type uApproximation) where
  framework :
    DensityFunctionalFramework
      Potential GroundState Density Approximation
  leftState : GroundState
  rightState : GroundState
  leftPotential : Potential
  rightPotential : Potential
  particleNumber : Nat
  correctState : GroundState
  selectedPotential : Potential
  candidateDensity : Density
  nearlyUniformDensity : Density
  slowlyVaryingDensity : Density
  approximation : Approximation

namespace SemanticContext

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}
  {Approximation : Type uApproximation}

def interpretAtom
    (context :
      SemanticContext Potential GroundState Density Approximation) :
    Atom → Prop
  | .selectedNondegenerateSameDensitySetup =>
      context.framework.groundStateFor
          context.leftState context.leftPotential ∧
        context.framework.nondegenerateGroundStateFor
          context.leftState context.leftPotential ∧
        context.framework.groundStateFor
          context.rightState context.rightPotential ∧
        context.framework.nondegenerateGroundStateFor
          context.rightState context.rightPotential ∧
        context.framework.densityOf context.leftState =
          context.framework.densityOf context.rightState ∧
        context.framework.particleNumber
            (context.framework.densityOf context.leftState) =
          context.particleNumber
  | .groundStateEnergyEquation =>
      context.framework.GroundStateEnergyEquation
  | .strictNondegenerateVariationalPrinciple =>
      context.framework.StrictNondegenerateVariationalPrinciple
  | .potentialEnergyDifferenceEquation =>
      context.framework.PotentialEnergyDifferenceEquation
  | .nonconstantPotentialsGiveDistinctGroundStates =>
      context.framework.NonconstantPotentialsGiveDistinctGroundStates
  | .strictVariationalInequalitiesEq6Eq7 =>
      ¬context.framework.potentialsDifferOnlyByConstant
          context.leftPotential context.rightPotential →
        context.framework.groundEnergy context.rightPotential <
            context.framework.groundEnergy context.leftPotential +
              context.framework.potentialDifferenceIntegral
                context.rightPotential context.leftPotential
                  (context.framework.densityOf context.leftState) ∧
          context.framework.groundEnergy context.leftPotential <
            context.framework.groundEnergy context.rightPotential +
              context.framework.potentialDifferenceIntegral
                context.leftPotential context.rightPotential
                  (context.framework.densityOf context.rightState)
  | .potentialDifferenceAntisymmetry =>
      context.framework.PotentialDifferenceAntisymmetry
  | .potentialsDifferOnlyByConstant =>
      context.framework.potentialsDifferOnlyByConstant
        context.leftPotential context.rightPotential
  | .constantShiftPreservesGroundStates =>
      context.framework.ConstantShiftPreservesGroundStates
  | .nondegenerateGroundStateUniqueness =>
      context.framework.NondegenerateGroundStateUniqueness
  | .selectedGroundStatesEqual =>
      context.leftState = context.rightState
  | .restrictedDensityDetermination =>
      context.framework.DensityDeterminationConclusionAt
        context.particleNumber

  | .correctGroundStateSetup =>
      context.framework.groundStateFor
          context.correctState context.selectedPotential ∧
        context.framework.nondegenerateGroundStateFor
          context.correctState context.selectedPotential ∧
        context.framework.particleNumber
          (context.framework.densityOf context.correctState) =
            context.particleNumber
  | .variationalGroundStateEnergyEquation =>
      context.framework.GroundStateEnergyAt
        context.correctState context.selectedPotential
  | .densityDeterminationUniversalFunctionalBridge =>
      context.framework.DensityDeterminationSuppliesUniversalFunctionalAt
        context.particleNumber
  | .universalFunctionalConstruction =>
      context.framework.UniversalFunctionalConstructionAtParticleNumber
        context.particleNumber
  | .wavefunctionVariationalPrinciple =>
      context.framework.WavefunctionVariationalPrinciple
  | .groundDensityEnergyMinimum =>
      context.framework.GroundDensityVariationalPrinciple
        context.correctState context.selectedPotential
          context.particleNumber
  | .positiveNormalizationDoesNotEstablishRepresentability =>
      ¬DensityFunctionalFramework.PositiveNormalizationEntailsGroundStateRepresentability
        DensityFunctionalFramework.Countermodels.positiveNormalized
        DensityFunctionalFramework.Countermodels.representableAtParticleNumber
  | .firstOrderPerturbativeDensitiesExternallyRealizable =>
      context.framework.FirstOrderUniformPerturbationRealizabilityAt
        context.particleNumber
  | .genericNonpathologicalRepresentabilityExpected =>
      context.framework.GenericNonpathologicalGroundStateRepresentabilityAt
        context.particleNumber
  | .universalHartreeDecomposition =>
      context.framework.UniversalHartreeDecomposition
  | .decomposedTotalEnergy =>
      context.framework.TotalEnergyFunctional
          context.selectedPotential context.candidateDensity =
        context.framework.potentialEnergy
            context.selectedPotential context.candidateDensity +
          context.framework.hartreeEnergy context.candidateDensity +
          context.framework.residualFunctional context.candidateDensity

  | .nearlyUniformSetup =>
      context.framework.nearlyUniformDensity
          context.nearlyUniformDensity ∧
        context.framework.zeroMeanDensityPerturbation
          context.nearlyUniformDensity ∧
        context.framework.exactUniformGasResponseData
          context.nearlyUniformDensity
  | .nearlyUniformResponseCalculation =>
      context.framework.NearlyUniformResponseCalculation
        context.nearlyUniformDensity
  | .exactNearlyUniformExpansion =>
      context.framework.exactNearlyUniformFunctionalExpansion
        context.nearlyUniformDensity
  | .kernelFromPolarizability =>
      context.framework.kernelDeterminedByPolarizability
        context.nearlyUniformDensity
  | .dielectricDefinitionEquationThirtySix =>
      context.framework.EquationThirtySixDielectricFormulaAt
        context.nearlyUniformDensity
  | .dielectricKernelEquationThirtySeven =>
      context.framework.EquationThirtySevenKernelFormulaAt
        context.nearlyUniformDensity
  | .polarizabilityResponseEquationsThirtyEightToForty =>
      context.framework.PolarizabilityResponseAsymptoticStructureAt
        context.nearlyUniformDensity
  | .kernelResponseAsymptoticCalculation =>
      context.framework.KernelResponseAsymptoticCalculation
        context.nearlyUniformDensity
  | .kernelResponseEquationsFortyFourToFortySix =>
      context.framework.KernelResponseAsymptoticStructureAt
        context.nearlyUniformDensity
  | .positionSpaceGradientExpansionCalculation =>
      context.framework.PositionSpaceGradientExpansionCalculation
        context.nearlyUniformDensity
  | .positionKernelEquationFortySeven =>
      context.framework.EquationFortySevenPositionKernelDistributionFormulaAt
        context.nearlyUniformDensity
  | .nearGradientFunctionalEquationFortyEight =>
      context.framework.EquationFortyEightNearlyUniformGradientFunctionalFormulaAt
        context.nearlyUniformDensity
  | .twoFermiMomentumNonanalyticity =>
      context.framework.polarizabilityNonanalyticAtTwoFermiMomentum
        context.nearlyUniformDensity
  | .friedelOscillationCalculation =>
      context.framework.FriedelOscillationCalculation
        context.nearlyUniformDensity
  | .nonanalyticFunctionalKernel =>
      context.framework.kernelHasTwoFermiMomentumNonanalyticity
        context.nearlyUniformDensity
  | .friedelOscillations =>
      context.framework.producesFriedelOscillations
        context.nearlyUniformDensity

  | .finiteGradientSetup =>
      context.framework.finiteGradientApproximation context.approximation
  | .finiteGradientAnalyticityCalculation =>
      context.framework.FiniteGradientAnalyticityCalculation
  | .analyticFriedelObstruction =>
      ∀ approximation density,
        context.framework.analyticMomentumKernel approximation density →
          ¬context.framework.capturesFriedelOscillations
            approximation density
  | .finiteGradientMissesFriedelOscillations =>
      context.framework.FiniteGradientMissesFriedelOscillations
        context.approximation context.nearlyUniformDensity

  | .slowlyVaryingSetup =>
      context.framework.slowlyVaryingDensity
          context.slowlyVaryingDensity ∧
        context.framework.allowsSubstantialDensityVariation
          context.slowlyVaryingDensity
  | .gradientExpansionAssumption =>
      context.framework.gradientExpansionAssumed
        context.slowlyVaryingDensity
  | .rotationalInvariance =>
      context.framework.rotationallyInvariantEnergyDensity
        context.slowlyVaryingDensity
  | .divergenceFreedom =>
      context.framework.divergenceEquivalentEnergyDensities
        context.slowlyVaryingDensity
  | .slowlyVaryingGradientCalculation =>
      context.framework.SlowlyVaryingGradientCalculation
        context.slowlyVaryingDensity
  | .slowlyVaryingEquationSixtyThreeFormula =>
      context.framework.EquationSixtyThreeGradientExpansionFormulaAt
        context.slowlyVaryingDensity
  | .slowlyVaryingGradientExpansion =>
      context.framework.gradientExpansionObtained
        context.slowlyVaryingDensity
  | .uniformResponseData =>
      context.framework.uniformLinearAndNonlinearResponseData
        context.slowlyVaryingDensity
  | .gradientValidityConditions =>
      context.framework.gradientValidityConditions
        context.slowlyVaryingDensity
  | .gradientResponseMatchingCalculation =>
      context.framework.GradientResponseMatchingCalculation
        context.slowlyVaryingDensity
  | .gradientCoefficientsFromResponses =>
      context.framework.gradientCoefficientsDeterminedByResponses
        context.slowlyVaryingDensity
  | .gradientExpansionStrictlyConvergesAtFiniteScale =>
      context.framework.gradientExpansionStrictlyConvergesAtFiniteScale
        context.slowlyVaryingDensity
  | .gradientAsymptoticExpectation =>
      context.framework.GradientAsymptoticExpectation
        context.slowlyVaryingDensity
  | .gradientExpansionAsymptoticallyUseful =>
      context.framework.gradientExpansionAsymptoticallyUseful
        context.slowlyVaryingDensity

  | .partialSummationSetup =>
      context.framework.partialSummation context.approximation
  | .partialSummationCalculation =>
      context.framework.PartialSummationCalculation
        context.approximation context.nearlyUniformDensity
          context.slowlyVaryingDensity
  | .partialSummationEquationEightyFourKernelFormula =>
      EquationEightyFourLocalDensityKernelFormula
        context.framework.equationEightyThree
  | .partialSummationEquationEightyThreeFormula =>
      context.framework.EquationEightyThreePartialSummationFormula
        context.approximation
  | .exactInBothLimits =>
      context.framework.partialSummationValue
          context.approximation context.nearlyUniformDensity =
            context.framework.nearlyUniformExpansionValue
              context.nearlyUniformDensity ∧
        context.framework.partialSummationValue
            context.approximation context.slowlyVaryingDensity =
              context.framework.slowlyVaryingGradientExpansionValue
                context.slowlyVaryingDensity
  | .atomicPredictionCalculation =>
      context.framework.PartialSummationAtomicPredictionCalculation
        context.approximation
  | .finiteNuclearDensityAndShellOscillations =>
      context.framework.predictsFiniteNuclearDensity
          context.approximation ∧
        context.framework.predictsAtomicShellOscillations
          context.approximation
  | .partialSummationTestedOnActualSystems =>
      context.framework.testedOnActualPhysicalSystems context.approximation

def interpretFormula
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext Potential GroundState Density Approximation) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext Potential GroundState Density Approximation) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The source atom for equation (9) has the paper's physical content: on a
nondegenerate ground-state density it denotes the fixed kinetic energy plus
mutual Coulomb repulsion, not an opaque or potential-dependent internal
energy label.
-/
theorem universal_functional_atom_exposes_fixed_kinetic_coulomb_content
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (state : GroundState) (potential : Potential)
    (ground : context.framework.groundStateFor state potential)
    (nondegenerate :
      context.framework.nondegenerateGroundStateFor state potential)
    (fixedParticleNumber :
      context.framework.particleNumber (context.framework.densityOf state) =
        context.particleNumber)
    (universalAtom :
      context.interpretAtom .universalFunctionalConstruction) :
    context.framework.universalFunctional
        (context.framework.densityOf state) =
      context.framework.kineticEnergy state +
        context.framework.coulombRepulsionEnergy state :=
  context.framework.universal_functional_has_fixed_kinetic_coulomb_content
    state potential ground nondegenerate context.particleNumber
      fixedParticleNumber universalAtom

private theorem certifyRoute
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem density_determination_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (leftGround :
      context.framework.groundStateFor
        context.leftState context.leftPotential)
    (leftNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.leftState context.leftPotential)
    (rightGround :
      context.framework.groundStateFor
        context.rightState context.rightPotential)
    (rightNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.rightState context.rightPotential)
    (sameDensity :
      context.framework.densityOf context.leftState =
        context.framework.densityOf context.rightState)
    (leftParticleNumber :
      context.framework.particleNumber
          (context.framework.densityOf context.leftState) =
        context.particleNumber)
    (groundEnergyEquation :
      context.framework.GroundStateEnergyEquation)
    (strictVariational :
      context.framework.StrictNondegenerateVariationalPrinciple)
    (differenceEquation :
      context.framework.PotentialEnergyDifferenceEquation)
    (distinctForNonconstant :
      context.framework.NonconstantPotentialsGiveDistinctGroundStates)
    (constantShiftPreserves :
      context.framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      context.framework.NondegenerateGroundStateUniqueness) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityDetermination := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .densitySetup
        (.atom .selectedNondegenerateSameDensitySetup)
        (by rfl)
        ⟨leftGround, leftNondegenerate, rightGround,
          rightNondegenerate, sameDensity, leftParticleNumber⟩
  have groundEnergyClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .groundEnergyEquation
        (.atom .groundStateEnergyEquation) (by rfl)
        groundEnergyEquation
  have strictVariationalClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .strictVariationalPrinciple
        (.atom .strictNondegenerateVariationalPrinciple) (by rfl)
        strictVariational
  have differenceEquationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .potentialDifferenceEquation
        (.atom .potentialEnergyDifferenceEquation) (by rfl)
        differenceEquation
  have distinctClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nonconstantDistinctStates
        (.atom .nonconstantPotentialsGiveDistinctGroundStates)
        (by rfl) distinctForNonconstant
  have constantShiftClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .constantShiftTransport
        (.atom .constantShiftPreservesGroundStates) (by rfl)
        constantShiftPreserves
  have nondegenerateClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nondegenerateUniqueness
        (.atom .nondegenerateGroundStateUniqueness) (by rfl)
        nondegenerateUnique
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        densityDeterminationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDensitySetup, .stateGroundStateEnergyEquation,
        .invokeStrictVariationalPrinciple,
        .definePotentialDifferenceEquation,
        .deriveDistinctStatesForNonconstantPotentials,
        .deriveStrictVariationalInequalities,
        .derivePotentialDifferenceAntisymmetry,
        .derivePotentialUniqueness,
        .stateConstantShiftGroundStateTransport,
        .invokeNondegenerateGroundStateUniqueness,
        .deriveSelectedStateUniqueness,
        .realizeRestrictedDetermination]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateDensitySetup
          .densitySetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGroundStateEnergyEquation
          .groundEnergyEquation stepIdsNodup (by decide)
            groundEnergyClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .invokeStrictVariationalPrinciple
          .strictVariationalPrinciple stepIdsNodup (by decide)
            strictVariationalClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .definePotentialDifferenceEquation
          .potentialDifferenceEquation stepIdsNodup (by decide)
            differenceEquationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .deriveDistinctStatesForNonconstantPotentials
          .nonconstantDistinctStates stepIdsNodup
            (by decide) distinctClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveStrictVariationalInequalities
          [.densitySetup, .groundEnergyEquation,
            .strictVariationalPrinciple, .potentialDifferenceEquation,
            .nonconstantDistinctStates]
          .strictInequalities stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .densitySetup
            (.atom .selectedNondegenerateSameDensitySetup)
            (by rfl) (premises .densitySetup (by simp))
      have groundEnergyFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .groundEnergyEquation
            (.atom .groundStateEnergyEquation) (by rfl)
            (premises .groundEnergyEquation (by simp))
      have strictFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strictVariationalPrinciple
            (.atom .strictNondegenerateVariationalPrinciple)
            (by rfl) (premises .strictVariationalPrinciple (by simp))
      have differenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .potentialDifferenceEquation
            (.atom .potentialEnergyDifferenceEquation) (by rfl)
            (premises .potentialDifferenceEquation (by simp))
      have distinctFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonconstantDistinctStates
            (.atom .nonconstantPotentialsGiveDistinctGroundStates)
            (by rfl) (premises .nonconstantDistinctStates (by simp))
      rcases setupFromPremises with
        ⟨leftGroundFromPremises, leftNondegenerateFromPremises,
          rightGroundFromPremises, rightNondegenerateFromPremises,
          sameDensityFromPremises, _leftParticleNumberFromPremises⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .strictInequalities
          (.atom .strictVariationalInequalitiesEq6Eq7) (by rfl)
          (fun nonconstant =>
            DensityFunctionalFramework.strict_variational_inequalities_for_common_density
              context.framework context.leftState context.rightState
                context.leftPotential context.rightPotential
                  leftGroundFromPremises leftNondegenerateFromPremises
                    rightGroundFromPremises rightNondegenerateFromPremises
                      (distinctFromPremises
                        context.leftState context.rightState
                          context.leftPotential context.rightPotential
                            leftGroundFromPremises rightGroundFromPremises
                              nonconstant)
                      sameDensityFromPremises groundEnergyFromPremises
                        differenceFromPremises strictFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .derivePotentialDifferenceAntisymmetry
          [.potentialDifferenceEquation] .differenceAntisymmetry
          stepIdsNodup (by decide)
      intro premises
      have differenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .potentialDifferenceEquation
            (.atom .potentialEnergyDifferenceEquation) (by rfl)
            (premises .potentialDifferenceEquation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .differenceAntisymmetry
          (.atom .potentialDifferenceAntisymmetry) (by rfl)
          (DensityFunctionalFramework.potential_difference_integral_is_antisymmetric
            context.framework differenceFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePotentialUniqueness
          [.densitySetup, .strictInequalities, .differenceAntisymmetry]
          .potentialUniqueness stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .densitySetup
            (.atom .selectedNondegenerateSameDensitySetup)
            (by rfl) (premises .densitySetup (by simp))
      have inequalitiesFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strictInequalities
            (.atom .strictVariationalInequalitiesEq6Eq7)
            (by rfl) (premises .strictInequalities (by simp))
      have antisymmetryFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .differenceAntisymmetry
            (.atom .potentialDifferenceAntisymmetry) (by rfl)
            (premises .differenceAntisymmetry (by simp))
      rcases setupFromPremises with
        ⟨_, _, _, _, sameDensityFromPremises,
          _leftParticleNumberFromPremises⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .potentialUniqueness
          (.atom .potentialsDifferOnlyByConstant) (by rfl)
          (by
            by_contra nonconstant
            have inequalities := inequalitiesFromPremises nonconstant
            have opposite :=
              antisymmetryFromPremises
                context.leftPotential context.rightPotential
                  (context.framework.densityOf context.leftState)
            rw [← sameDensityFromPremises] at inequalities
            linarith)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateConstantShiftGroundStateTransport
          .constantShiftTransport stepIdsNodup (by decide)
            constantShiftClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .invokeNondegenerateGroundStateUniqueness
          .nondegenerateUniqueness stepIdsNodup (by decide)
            nondegenerateClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSelectedStateUniqueness
          [.densitySetup, .potentialUniqueness, .constantShiftTransport,
            .nondegenerateUniqueness]
          .selectedStateUniqueness stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .densitySetup
            (.atom .selectedNondegenerateSameDensitySetup)
            (by rfl) (premises .densitySetup (by simp))
      have potentialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .potentialUniqueness
            (.atom .potentialsDifferOnlyByConstant)
            (by rfl) (premises .potentialUniqueness (by simp))
      have shiftFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .constantShiftTransport
            (.atom .constantShiftPreservesGroundStates)
            (by rfl) (premises .constantShiftTransport (by simp))
      have uniqueFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nondegenerateUniqueness
            (.atom .nondegenerateGroundStateUniqueness)
            (by rfl) (premises .nondegenerateUniqueness (by simp))
      rcases setupFromPremises with
        ⟨leftGroundFromPremises, _leftNondegenerateFromPremises,
          rightGroundFromPremises, rightNondegenerateFromPremises,
          _sameDensityFromPremises, _leftParticleNumberFromPremises⟩
      have leftGroundForRight :=
        shiftFromPremises
          context.leftState context.leftPotential context.rightPotential
            leftGroundFromPremises potentialFromPremises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .selectedStateUniqueness
          (.atom .selectedGroundStatesEqual) (by rfl)
          ((uniqueFromPremises
            context.rightState context.leftState context.rightPotential
              rightGroundFromPremises rightNondegenerateFromPremises
                leftGroundForRight).symm)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeRestrictedDetermination
          [.densitySetup, .groundEnergyEquation, .strictVariationalPrinciple,
            .potentialDifferenceEquation, .nonconstantDistinctStates,
            .constantShiftTransport, .nondegenerateUniqueness]
          .genericRestrictedDetermination stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .densitySetup
            (.atom .selectedNondegenerateSameDensitySetup)
            (by rfl) (premises .densitySetup (by simp))
      rcases setupFromPremises with
        ⟨leftGroundFromPremises, leftNondegenerateFromPremises,
          _rightGroundFromPremises, _rightNondegenerateFromPremises,
          _sameDensityFromPremises, leftParticleNumberFromPremises⟩
      have distinctFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nonconstantDistinctStates
            (.atom .nonconstantPotentialsGiveDistinctGroundStates)
            (by rfl) (premises .nonconstantDistinctStates (by simp))
      have groundEnergyFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .groundEnergyEquation
            (.atom .groundStateEnergyEquation)
            (by rfl) (premises .groundEnergyEquation (by simp))
      have differenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .potentialDifferenceEquation
            (.atom .potentialEnergyDifferenceEquation)
            (by rfl) (premises .potentialDifferenceEquation (by simp))
      have strictFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .strictVariationalPrinciple
            (.atom .strictNondegenerateVariationalPrinciple)
            (by rfl) (premises .strictVariationalPrinciple (by simp))
      have shiftFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .constantShiftTransport
            (.atom .constantShiftPreservesGroundStates)
            (by rfl) (premises .constantShiftTransport (by simp))
      have uniqueFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nondegenerateUniqueness
            (.atom .nondegenerateGroundStateUniqueness)
            (by rfl) (premises .nondegenerateUniqueness (by simp))
      have selectedAdmissible :
          context.framework.NondegenerateGroundStateAtParticleNumber
            context.leftState context.particleNumber :=
        ⟨context.leftPotential, leftGroundFromPremises,
          leftNondegenerateFromPremises, leftParticleNumberFromPremises⟩
      have strictDetermination :=
        DensityFunctionalFramework.nondegenerate_density_uniqueness_realizes_restricted_determination
          context.framework context.particleNumber context.leftState
            selectedAdmissible distinctFromPremises groundEnergyFromPremises
              differenceFromPremises strictFromPremises shiftFromPremises
                uniqueFromPremises
      have equalityQualifiedClassification :=
        DensityFunctionalFramework.nondegenerate_density_uniqueness_realizes_equality_qualified_determination
          context.framework context.particleNumber context.leftState
            selectedAdmissible distinctFromPremises groundEnergyFromPremises
              differenceFromPremises strictFromPremises shiftFromPremises
                uniqueFromPremises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .genericRestrictedDetermination
          (.atom .restrictedDensityDetermination) (by rfl)
          ⟨strictDetermination, equalityQualifiedClassification⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds densityDeterminationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .densityDetermination densityDeterminationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem density_variational_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds densityVariationalRoute))
    (correctGround :
      context.framework.groundStateFor
        context.correctState context.selectedPotential)
    (correctNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.correctState context.selectedPotential)
    (correctParticleNumber :
      context.framework.particleNumber
          (context.framework.densityOf context.correctState) =
        context.particleNumber)
    (groundEnergyAtCorrect :
      context.framework.GroundStateEnergyAt
        context.correctState context.selectedPotential)
    (bridge :
      context.framework.DensityDeterminationSuppliesUniversalFunctionalAt
        context.particleNumber)
    (wavefunctionVariational :
      context.framework.WavefunctionVariationalPrinciple)
    (decomposition :
      context.framework.UniversalHartreeDecomposition) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityVariational := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .variationalSetup
        (.atom .correctGroundStateSetup) (by rfl)
        ⟨correctGround, correctNondegenerate, correctParticleNumber⟩
  have groundEnergyClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .variationalGroundEnergyEquation
        (.atom .variationalGroundStateEnergyEquation) (by rfl)
        groundEnergyAtCorrect
  have bridgeClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .densityToUniversalBridge
        (.atom .densityDeterminationUniversalFunctionalBridge)
        (by rfl) bridge
  have wavefunctionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .wavefunctionVariational
        (.atom .wavefunctionVariationalPrinciple)
        (by rfl) wavefunctionVariational
  have decompositionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .hartreeDecomposition
        (.atom .universalHartreeDecomposition) (by rfl) decomposition
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        densityVariationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVariationalSetup,
        .stateVariationalGroundStateEnergyEquation,
        .stateDensityToUniversalBridge,
        .constructUniversalFunctional,
        .invokeWavefunctionVariationalPrinciple,
        .deriveDensityMinimum, .separateHartreeTerm,
        .deriveDecomposedEnergy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateVariationalSetup
          .variationalSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .stateVariationalGroundStateEnergyEquation
          .variationalGroundEnergyEquation stepIdsNodup (by decide)
            groundEnergyClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateDensityToUniversalBridge
          .densityToUniversalBridge stepIdsNodup (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .constructUniversalFunctional
          [.genericRestrictedDetermination, .densityToUniversalBridge]
          .universalConstruction stepIdsNodup (by decide)
      intro premises
      have determinationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .genericRestrictedDetermination
            (.atom .restrictedDensityDetermination)
            (by rfl)
            (premises .genericRestrictedDetermination (by simp))
      have bridgeFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .densityToUniversalBridge
            (.atom .densityDeterminationUniversalFunctionalBridge)
            (by rfl) (premises .densityToUniversalBridge (by simp))
      have universalFromPremises :=
        context.framework
          |>.density_determination_and_bridge_construct_universal_functional
            context.particleNumber determinationFromPremises
              bridgeFromPremises
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .universalConstruction
          (.atom .universalFunctionalConstruction) (by rfl)
          universalFromPremises
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .invokeWavefunctionVariationalPrinciple
          .wavefunctionVariational stepIdsNodup
            (by decide) wavefunctionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDensityMinimum
          [.variationalSetup, .variationalGroundEnergyEquation,
            .universalConstruction, .wavefunctionVariational]
          .densityMinimum stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .variationalSetup
            (.atom .correctGroundStateSetup)
            (by rfl) (premises .variationalSetup (by simp))
      have groundEnergyFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .variationalGroundEnergyEquation
            (.atom .variationalGroundStateEnergyEquation)
            (by rfl)
            (premises .variationalGroundEnergyEquation (by simp))
      have universalFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .universalConstruction
            (.atom .universalFunctionalConstruction)
            (by rfl) (premises .universalConstruction (by simp))
      have wavefunctionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .wavefunctionVariational
            (.atom .wavefunctionVariationalPrinciple)
            (by rfl) (premises .wavefunctionVariational (by simp))
      rcases setupFromPremises with
        ⟨correctGroundFromPremises, correctNondegenerateFromPremises,
          correctParticleNumberFromPremises⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .densityMinimum
          (.atom .groundDensityEnergyMinimum) (by rfl)
          (DensityFunctionalFramework.ground_density_realizes_variational_principle
            context.framework context.correctState context.selectedPotential
              context.particleNumber correctGroundFromPremises
                correctNondegenerateFromPremises
                  correctParticleNumberFromPremises
                    groundEnergyFromPremises universalFromPremises
                      wavefunctionFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .separateHartreeTerm
          .hartreeDecomposition stepIdsNodup
            (by decide) decompositionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDecomposedEnergy
          [.hartreeDecomposition] .decomposedEnergy
          stepIdsNodup (by decide)
      intro premises
      have decompositionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .hartreeDecomposition
            (.atom .universalHartreeDecomposition)
            (by rfl) (premises .hartreeDecomposition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .decomposedEnergy
          (.atom .decomposedTotalEnergy) (by rfl)
          (context.framework.total_energy_uses_hartree_residual_decomposition
            decompositionFromPremises context.selectedPotential
              context.candidateDensity)
  exact
    certifyRoute context .densityVariational densityVariationalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/--
Footnote 12 is represented as a checked scope obstruction: positivity and
integer normalization alone do not entail ground-state representability.
-/
theorem representability_scope_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (firstOrder :
      context.framework.FirstOrderUniformPerturbationRealizabilityAt
        context.particleNumber)
    (genericExpectation :
      context.framework.GenericNonpathologicalGroundStateRepresentabilityAt
        context.particleNumber) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .representabilityScope := by
  have scope :
      context.interpretAtom
        .positiveNormalizationDoesNotEstablishRepresentability :=
    DensityFunctionalFramework.Countermodels.positive_normalization_alone_does_not_entail_ground_state_representability
  have scopeClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .representabilityScope
        (.atom .positiveNormalizationDoesNotEstablishRepresentability)
        (by rfl) scope
  have firstOrderClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .firstOrderRepresentability
        (.atom .firstOrderPerturbativeDensitiesExternallyRealizable)
        (by rfl) firstOrder
  have genericExpectationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .genericRepresentabilityExpectation
        (.atom .genericNonpathologicalRepresentabilityExpected)
        (by rfl) genericExpectation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        representabilityScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.recordRepresentabilityScope, .recordFirstOrderRepresentability,
        .recordGenericRepresentabilityExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordRepresentabilityScope
          .representabilityScope stepIdsNodup (by decide) scopeClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordFirstOrderRepresentability
          .firstOrderRepresentability stepIdsNodup (by decide)
            firstOrderClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .recordGenericRepresentabilityExpectation
          .genericRepresentabilityExpectation stepIdsNodup (by decide)
            genericExpectationClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds representabilityScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .representabilityScope representabilityScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nearly_uniform_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (nearlyUniform :
      context.framework.nearlyUniformDensity
        context.nearlyUniformDensity)
    (zeroMean :
      context.framework.zeroMeanDensityPerturbation
        context.nearlyUniformDensity)
    (response :
      context.framework.exactUniformGasResponseData
        context.nearlyUniformDensity)
    (nearCalculation :
      context.framework.NearlyUniformResponseCalculation
        context.nearlyUniformDensity)
    (responseAsymptotics :
      context.framework.PolarizabilityResponseAsymptoticStructureAt
        context.nearlyUniformDensity)
    (kernelAsymptoticCalculation :
      context.framework.KernelResponseAsymptoticCalculation
        context.nearlyUniformDensity)
    (positionGradientCalculation :
      context.framework.PositionSpaceGradientExpansionCalculation
        context.nearlyUniformDensity)
    (friedelCalculation :
      context.framework.FriedelOscillationCalculation
        context.nearlyUniformDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearlyUniform := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearSetup
        (.atom .nearlyUniformSetup) (by rfl)
        ⟨nearlyUniform, zeroMean, response⟩
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nearCalculation
        (.atom .nearlyUniformResponseCalculation)
        (by rfl) nearCalculation
  have dielectricDefinitionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .dielectricDefinition
        (.atom .dielectricDefinitionEquationThirtySix)
        (by rfl)
        (context.framework.dielectric_constant_obeys_equation_36
          context.nearlyUniformDensity)
  have responseAsymptoticsClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .responseAsymptotics
        (.atom .polarizabilityResponseEquationsThirtyEightToForty)
        (by rfl) responseAsymptotics
  have kernelAsymptoticCalculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .kernelAsymptoticCalculation
        (.atom .kernelResponseAsymptoticCalculation) (by rfl)
          kernelAsymptoticCalculation
  have positionGradientCalculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .positionGradientCalculation
        (.atom .positionSpaceGradientExpansionCalculation) (by rfl)
          positionGradientCalculation
  have friedelCalculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .friedelCalculation
        (.atom .friedelOscillationCalculation)
        (by rfl) friedelCalculation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        nearlyUniformRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNearlyUniformSetup, .stateNearlyUniformCalculation,
        .deriveNearlyUniformExpansion, .derivePolarizabilityKernel,
        .stateDielectricDefinition, .deriveDielectricKernel,
        .stateResponseAsymptotics, .deriveResponseNonanalyticity,
        .stateKernelAsymptoticCalculation, .deriveKernelAsymptotics,
        .statePositionGradientCalculation, .derivePositionKernelFormula,
        .deriveNearGradientFunctionalFormula,
        .stateFriedelCalculation,
        .deriveKernelNonanalyticity, .deriveFriedelTail]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateNearlyUniformSetup
          .nearSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateNearlyUniformCalculation
          .nearCalculation stepIdsNodup (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNearlyUniformExpansion
          [.nearSetup, .nearCalculation] .nearExpansion
          stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearSetup
            (.atom .nearlyUniformSetup)
            (by rfl) (premises .nearSetup (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearCalculation
            (.atom .nearlyUniformResponseCalculation)
            (by rfl) (premises .nearCalculation (by simp))
      rcases setupFromPremises with
        ⟨nearlyUniformFromPremises, zeroMeanFromPremises,
          responseFromPremises⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearExpansion
          (.atom .exactNearlyUniformExpansion) (by rfl)
          (calculationFromPremises nearlyUniformFromPremises
            zeroMeanFromPremises responseFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePolarizabilityKernel
          [.nearSetup, .nearCalculation] .polarizabilityKernel
          stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearSetup
            (.atom .nearlyUniformSetup)
            (by rfl) (premises .nearSetup (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearCalculation
            (.atom .nearlyUniformResponseCalculation)
            (by rfl) (premises .nearCalculation (by simp))
      rcases setupFromPremises with
        ⟨nearlyUniformFromPremises, zeroMeanFromPremises,
          responseFromPremises⟩
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .polarizabilityKernel
          (.atom .kernelFromPolarizability) (by rfl)
          (calculationFromPremises nearlyUniformFromPremises
            zeroMeanFromPremises responseFromPremises).2
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateDielectricDefinition
          .dielectricDefinition stepIdsNodup
            (by decide) dielectricDefinitionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDielectricKernel
          [.polarizabilityKernel, .dielectricDefinition]
          .dielectricKernel stepIdsNodup (by decide)
      intro premises
      have kernelFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .polarizabilityKernel
            (.atom .kernelFromPolarizability)
            (by rfl) (premises .polarizabilityKernel (by simp))
      have dielectricFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .dielectricDefinition
            (.atom .dielectricDefinitionEquationThirtySix)
            (by rfl) (premises .dielectricDefinition (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .dielectricKernel
          (.atom .dielectricKernelEquationThirtySeven) (by rfl)
          (context.framework.equations_35_and_36_yield_equation_37
            context.nearlyUniformDensity kernelFromPremises
              dielectricFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateResponseAsymptotics
          .responseAsymptotics stepIdsNodup
            (by decide) responseAsymptoticsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveResponseNonanalyticity
          [.responseAsymptotics] .responseNonanalyticity
          stepIdsNodup (by decide)
      intro premises
      have responseFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .responseAsymptotics
            (.atom .polarizabilityResponseEquationsThirtyEightToForty)
            (by rfl) (premises .responseAsymptotics (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .responseNonanalyticity
          (.atom .twoFermiMomentumNonanalyticity) (by rfl)
          (context.framework.polarizability_derivative_singularity_derives_actual_nonanalyticity
            context.nearlyUniformDensity responseFromPremises.2.1)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateKernelAsymptoticCalculation
          .kernelAsymptoticCalculation stepIdsNodup
            (by decide) kernelAsymptoticCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveKernelAsymptotics
          [.polarizabilityKernel, .responseAsymptotics,
            .kernelAsymptoticCalculation]
          .kernelAsymptotics stepIdsNodup (by decide)
      intro premises
      have kernelFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .polarizabilityKernel
            (.atom .kernelFromPolarizability)
            (by rfl) (premises .polarizabilityKernel (by simp))
      have responseFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .responseAsymptotics
            (.atom .polarizabilityResponseEquationsThirtyEightToForty)
            (by rfl) (premises .responseAsymptotics (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelAsymptoticCalculation
            (.atom .kernelResponseAsymptoticCalculation)
            (by rfl) (premises .kernelAsymptoticCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .kernelAsymptotics
          (.atom .kernelResponseEquationsFortyFourToFortySix)
          (by rfl)
          (context.framework.kernel_response_calculation_retains_equations_44_to_46
              context.nearlyUniformDensity kernelFromPremises
                responseFromPremises calculationFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePositionGradientCalculation
          .positionGradientCalculation stepIdsNodup
            (by decide) positionGradientCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePositionKernelFormula
          [.kernelAsymptotics, .positionGradientCalculation]
          .positionKernelFormula stepIdsNodup (by decide)
      intro premises
      have kernelAsymptoticsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelAsymptotics
            (.atom .kernelResponseEquationsFortyFourToFortySix)
            (by rfl) (premises .kernelAsymptotics (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positionGradientCalculation
            (.atom .positionSpaceGradientExpansionCalculation)
            (by rfl) (premises .positionGradientCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .positionKernelFormula
          (.atom .positionKernelEquationFortySeven) (by rfl)
          (context.framework.position_space_gradient_calculation_retains_equations_47_and_48
              context.nearlyUniformDensity kernelAsymptoticsFromPremises
                calculationFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNearGradientFunctionalFormula
          [.kernelAsymptotics, .positionGradientCalculation]
          .nearGradientFunctionalFormula stepIdsNodup (by decide)
      intro premises
      have kernelAsymptoticsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelAsymptotics
            (.atom .kernelResponseEquationsFortyFourToFortySix)
            (by rfl) (premises .kernelAsymptotics (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positionGradientCalculation
            (.atom .positionSpaceGradientExpansionCalculation)
            (by rfl) (premises .positionGradientCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .nearGradientFunctionalFormula
          (.atom .nearGradientFunctionalEquationFortyEight) (by rfl)
          (context.framework.position_space_gradient_calculation_retains_equations_47_and_48
              context.nearlyUniformDensity kernelAsymptoticsFromPremises
                calculationFromPremises).2
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFriedelCalculation
          .friedelCalculation stepIdsNodup
            (by decide) friedelCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveKernelNonanalyticity
          [.kernelAsymptotics]
          .kernelNonanalyticity stepIdsNodup (by decide)
      intro premises
      have kernelAsymptoticsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelAsymptotics
            (.atom .kernelResponseEquationsFortyFourToFortySix)
            (by rfl) (premises .kernelAsymptotics (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .kernelNonanalyticity
          (.atom .nonanalyticFunctionalKernel) (by rfl)
          (context.framework.kernel_derivative_singularity_derives_actual_nonanalyticity
            context.nearlyUniformDensity kernelAsymptoticsFromPremises.2.1)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFriedelTail
          [.polarizabilityKernel, .responseNonanalyticity,
            .kernelAsymptotics, .friedelCalculation]
          .friedelTail stepIdsNodup (by decide)
      intro premises
      have kernelFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .polarizabilityKernel
            (.atom .kernelFromPolarizability)
            (by rfl) (premises .polarizabilityKernel (by simp))
      have nonanalyticFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .responseNonanalyticity
            (.atom .twoFermiMomentumNonanalyticity)
            (by rfl) (premises .responseNonanalyticity (by simp))
      have kernelAsymptoticsFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelAsymptotics
            (.atom .kernelResponseEquationsFortyFourToFortySix)
            (by rfl) (premises .kernelAsymptotics (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .friedelCalculation
            (.atom .friedelOscillationCalculation)
            (by rfl) (premises .friedelCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .friedelTail
          (.atom .friedelOscillations) (by rfl)
          (calculationFromPremises kernelFromPremises
            nonanalyticFromPremises kernelAsymptoticsFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nearlyUniformRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .nearlyUniform nearlyUniformRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_gradient_limitation_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          finiteGradientLimitationRoute))
    (finiteGradient :
      context.framework.finiteGradientApproximation context.approximation)
    (analyticity :
      context.framework.FiniteGradientAnalyticityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteGradientLimitation := by
  have obstruction :
      ∀ approximation density,
        context.framework.analyticMomentumKernel approximation density →
          ¬context.framework.capturesFriedelOscillations
            approximation density :=
    fun approximation density analytic =>
      context.framework.analytic_momentum_kernel_excludes_friedel_capture
        approximation density analytic
  have finiteClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteGradient
        (.atom .finiteGradientSetup) (by rfl) finiteGradient
  have analyticClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .gradientAnalyticity
        (.atom .finiteGradientAnalyticityCalculation)
        (by rfl) analyticity
  have obstructionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .friedelObstruction
        (.atom .analyticFriedelObstruction) (by rfl) obstruction
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteGradientLimitationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.chooseFiniteGradientApproximation,
        .stateFiniteGradientAnalyticity,
        .stateAnalyticFriedelObstruction,
        .excludeFriedelCapture]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .chooseFiniteGradientApproximation
          .finiteGradient stepIdsNodup (by decide) finiteClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateFiniteGradientAnalyticity
          .gradientAnalyticity stepIdsNodup (by decide) analyticClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateAnalyticFriedelObstruction
          .friedelObstruction stepIdsNodup
            (by decide) obstructionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .excludeFriedelCapture
          [.kernelNonanalyticity, .friedelTail, .finiteGradient,
            .gradientAnalyticity, .friedelObstruction]
          .gradientFailure stepIdsNodup (by decide)
      intro premises
      have kernelFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .kernelNonanalyticity
            (.atom .nonanalyticFunctionalKernel)
            (by rfl) (premises .kernelNonanalyticity (by simp))
      have friedelFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .friedelTail
            (.atom .friedelOscillations)
            (by rfl) (premises .friedelTail (by simp))
      have finiteFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .finiteGradient
            (.atom .finiteGradientSetup)
            (by rfl) (premises .finiteGradient (by simp))
      have analyticFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gradientAnalyticity
            (.atom .finiteGradientAnalyticityCalculation)
            (by rfl) (premises .gradientAnalyticity (by simp))
      have obstructionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .friedelObstruction
            (.atom .analyticFriedelObstruction)
            (by rfl) (premises .friedelObstruction (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .gradientFailure
          (.atom .finiteGradientMissesFriedelOscillations)
          (by rfl)
          (DensityFunctionalFramework.finite_gradient_expansion_cannot_capture_friedel_oscillations
            context.framework context.approximation
              context.nearlyUniformDensity finiteFromPremises
                kernelFromPremises friedelFromPremises analyticFromPremises
                  obstructionFromPremises)
  exact
    certifyRoute context .finiteGradientLimitation
      finiteGradientLimitationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem slowly_varying_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (slow :
      context.framework.slowlyVaryingDensity
        context.slowlyVaryingDensity)
    (substantial :
      context.framework.allowsSubstantialDensityVariation
        context.slowlyVaryingDensity)
    (assumed :
      context.framework.gradientExpansionAssumed
        context.slowlyVaryingDensity)
    (rotation :
      context.framework.rotationallyInvariantEnergyDensity
        context.slowlyVaryingDensity)
    (divergenceFreedom :
      context.framework.divergenceEquivalentEnergyDensities
        context.slowlyVaryingDensity)
    (slowCalculation :
      context.framework.SlowlyVaryingGradientCalculation
        context.slowlyVaryingDensity)
    (responses :
      context.framework.uniformLinearAndNonlinearResponseData
        context.slowlyVaryingDensity)
    (validity :
      context.framework.gradientValidityConditions
        context.slowlyVaryingDensity)
    (matching :
      context.framework.GradientResponseMatchingCalculation
        context.slowlyVaryingDensity)
    (finiteScaleNonconvergence :
      ¬context.framework.gradientExpansionStrictlyConvergesAtFiniteScale
        context.slowlyVaryingDensity)
    (expectation :
      context.framework.GradientAsymptoticExpectation
        context.slowlyVaryingDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slowlyVarying := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowSetup
        (.atom .slowlyVaryingSetup) (by rfl) ⟨slow, substantial⟩
  have assumptionClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .gradientAssumption
        (.atom .gradientExpansionAssumption) (by rfl) assumed
  have rotationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .rotationalReduction
        (.atom .rotationalInvariance) (by rfl) rotation
  have divergenceClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .divergenceReduction
        (.atom .divergenceFreedom) (by rfl) divergenceFreedom
  have slowCalculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .slowCalculation
        (.atom .slowlyVaryingGradientCalculation)
        (by rfl) slowCalculation
  have responsesClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .responseInputs
        (.atom .uniformResponseData) (by rfl) responses
  have validityClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .validityInputs
        (.atom .gradientValidityConditions) (by rfl) validity
  have matchingClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .responseMatching
        (.atom .gradientResponseMatchingCalculation) (by rfl) matching
  have nonconvergenceClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .finiteScaleNonconvergence
        (.neg (.atom .gradientExpansionStrictlyConvergesAtFiniteScale))
        (by rfl) finiteScaleNonconvergence
  have expectationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .asymptoticExpectation
        (.atom .gradientAsymptoticExpectation) (by rfl) expectation
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        slowlyVaryingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSlowlyVaryingSetup, .assumeGradientExpansion,
        .imposeRotationalInvariance, .quotientByDivergences,
        .stateSlowlyVaryingCalculation,
        .deriveSlowlyVaryingFormula,
        .deriveSlowlyVaryingExpansion,
        .stateUniformResponseInputs, .stateGradientValidityInputs,
        .stateResponseMatchingCalculation,
        .deriveResponseDeterminedCoefficients,
        .recordFiniteScaleNonconvergence,
        .stateAsymptoticExpectation, .inferAsymptoticUsefulness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSlowlyVaryingSetup
          .slowSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assumeGradientExpansion
          .gradientAssumption stepIdsNodup (by decide) assumptionClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .imposeRotationalInvariance
          .rotationalReduction stepIdsNodup (by decide) rotationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .quotientByDivergences
          .divergenceReduction stepIdsNodup (by decide) divergenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateSlowlyVaryingCalculation
          .slowCalculation stepIdsNodup
            (by decide) slowCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSlowlyVaryingFormula
          [.slowSetup, .gradientAssumption, .rotationalReduction,
            .divergenceReduction, .slowCalculation]
          .slowFormula stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowSetup
            (.atom .slowlyVaryingSetup)
            (by rfl) (premises .slowSetup (by simp))
      have assumptionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gradientAssumption
            (.atom .gradientExpansionAssumption)
            (by rfl) (premises .gradientAssumption (by simp))
      have rotationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rotationalReduction
            (.atom .rotationalInvariance)
            (by rfl) (premises .rotationalReduction (by simp))
      have divergenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .divergenceReduction
            (.atom .divergenceFreedom)
            (by rfl) (premises .divergenceReduction (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowCalculation
            (.atom .slowlyVaryingGradientCalculation)
            (by rfl) (premises .slowCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .slowFormula
          (.atom .slowlyVaryingEquationSixtyThreeFormula)
          (by rfl)
          (DensityFunctionalFramework.slowly_varying_calculation_retains_equation_sixty_three_formula
              context.framework context.slowlyVaryingDensity
                setupFromPremises.1 assumptionFromPremises
                  rotationFromPremises divergenceFromPremises
                    calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSlowlyVaryingExpansion
          [.slowSetup, .gradientAssumption, .rotationalReduction,
            .divergenceReduction, .slowCalculation, .slowFormula]
          .slowExpansion stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowSetup
            (.atom .slowlyVaryingSetup)
            (by rfl) (premises .slowSetup (by simp))
      have assumptionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gradientAssumption
            (.atom .gradientExpansionAssumption)
            (by rfl) (premises .gradientAssumption (by simp))
      have rotationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .rotationalReduction
            (.atom .rotationalInvariance)
            (by rfl) (premises .rotationalReduction (by simp))
      have divergenceFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .divergenceReduction
            (.atom .divergenceFreedom)
            (by rfl) (premises .divergenceReduction (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowCalculation
            (.atom .slowlyVaryingGradientCalculation)
            (by rfl) (premises .slowCalculation (by simp))
      have formulaFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowFormula
            (.atom .slowlyVaryingEquationSixtyThreeFormula)
            (by rfl) (premises .slowFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .slowExpansion
          (.atom .slowlyVaryingGradientExpansion) (by rfl)
          (DensityFunctionalFramework.slowly_varying_density_yields_gradient_expansion_conditionally
            context.framework context.slowlyVaryingDensity
              setupFromPremises.1 assumptionFromPremises
                rotationFromPremises divergenceFromPremises
                  formulaFromPremises calculationFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateUniformResponseInputs
          .responseInputs stepIdsNodup (by decide) responsesClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateGradientValidityInputs
          .validityInputs stepIdsNodup (by decide) validityClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateResponseMatchingCalculation
          .responseMatching stepIdsNodup (by decide) matchingClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveResponseDeterminedCoefficients
          [.slowExpansion, .responseInputs, .validityInputs,
            .responseMatching]
          .responseDeterminedCoefficients stepIdsNodup (by decide)
      intro premises
      have expansionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowExpansion
            (.atom .slowlyVaryingGradientExpansion)
            (by rfl) (premises .slowExpansion (by simp))
      have responsesFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .responseInputs
            (.atom .uniformResponseData)
            (by rfl) (premises .responseInputs (by simp))
      have validityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .validityInputs
            (.atom .gradientValidityConditions)
            (by rfl) (premises .validityInputs (by simp))
      have matchingFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .responseMatching
            (.atom .gradientResponseMatchingCalculation)
            (by rfl) (premises .responseMatching (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .responseDeterminedCoefficients
          (.atom .gradientCoefficientsFromResponses) (by rfl)
          (DensityFunctionalFramework.gradient_coefficients_are_fixed_by_uniform_response_functions
            context.framework context.slowlyVaryingDensity
              expansionFromPremises responsesFromPremises
                validityFromPremises matchingFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordFiniteScaleNonconvergence
          .finiteScaleNonconvergence stepIdsNodup
            (by decide) nonconvergenceClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateAsymptoticExpectation
          .asymptoticExpectation stepIdsNodup
            (by decide) expectationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferAsymptoticUsefulness
          [.slowSetup, .gradientAssumption, .validityInputs,
            .asymptoticExpectation]
          .asymptoticUsefulness stepIdsNodup (by decide)
      intro premises
      have setupFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowSetup
            (.atom .slowlyVaryingSetup)
            (by rfl) (premises .slowSetup (by simp))
      have assumptionFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .gradientAssumption
            (.atom .gradientExpansionAssumption)
            (by rfl) (premises .gradientAssumption (by simp))
      have validityFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .validityInputs
            (.atom .gradientValidityConditions)
            (by rfl) (premises .validityInputs (by simp))
      have expectationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .asymptoticExpectation
            (.atom .gradientAsymptoticExpectation)
            (by rfl) (premises .asymptoticExpectation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .asymptoticUsefulness
          (.atom .gradientExpansionAsymptoticallyUseful)
          (by rfl)
          (DensityFunctionalFramework.gradient_expansion_usefulness_retains_asymptotic_expectation
            context.framework context.slowlyVaryingDensity
              setupFromPremises.1 assumptionFromPremises
                validityFromPremises expectationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds slowlyVaryingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .slowlyVarying slowlyVaryingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem partial_summation_route_is_semantically_realized
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds partialSummationRoute))
    (partialSummation :
      context.framework.partialSummation context.approximation)
    (calculation :
      context.framework.PartialSummationCalculation
        context.approximation context.nearlyUniformDensity
          context.slowlyVaryingDensity)
    (atomicCalculation :
      context.framework.PartialSummationAtomicPredictionCalculation
        context.approximation)
    (untested :
      ¬context.framework.testedOnActualPhysicalSystems
        context.approximation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partialSummation := by
  have setupClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .partialSetup
        (.atom .partialSummationSetup) (by rfl) partialSummation
  have calculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .partialCalculation
        (.atom .partialSummationCalculation) (by rfl) calculation
  have atomicCalculationClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .atomicCalculation
        (.atom .atomicPredictionCalculation) (by rfl) atomicCalculation
  have untestedClaim :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .untestedActualSystems
        (.neg (.atom .partialSummationTestedOnActualSystems))
        (by rfl) untested
  have stepIdsNodup : argument.stepIds.Nodup := by decide
  have stepsSound :
      argument.StepsSound context.interpretAtom
        partialSummationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.introducePartialSummation,
        .statePartialSummationCalculation,
        .derivePartialSummationKernelFormula,
        .derivePartialSummationFormula,
        .deriveTwoLimitExactness,
        .stateAtomicPredictionCalculation,
        .deriveAtomicPredictions,
        .recordUntestedActualSystems]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .introducePartialSummation
          .partialSetup stepIdsNodup (by decide) setupClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .statePartialSummationCalculation
          .partialCalculation stepIdsNodup (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePartialSummationKernelFormula
          [.partialSetup, .nearExpansion, .slowExpansion,
            .partialCalculation]
          .partialKernelFormula stepIdsNodup (by decide)
      intro premises
      have partialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialSetup
            (.atom .partialSummationSetup)
            (by rfl) (premises .partialSetup (by simp))
      have nearFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExpansion
            (.atom .exactNearlyUniformExpansion)
            (by rfl) (premises .nearExpansion (by simp))
      have slowFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowExpansion
            (.atom .slowlyVaryingGradientExpansion)
            (by rfl) (premises .slowExpansion (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialCalculation
            (.atom .partialSummationCalculation)
            (by rfl) (premises .partialCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .partialKernelFormula
          (.atom .partialSummationEquationEightyFourKernelFormula)
          (by rfl)
          (context.framework.partial_summation_retains_equation_eighty_four_kernel_formula
              context.approximation context.nearlyUniformDensity
                context.slowlyVaryingDensity partialFromPremises
                  nearFromPremises slowFromPremises calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePartialSummationFormula
          [.partialSetup, .nearExpansion, .slowExpansion,
            .partialCalculation]
          .partialFormula stepIdsNodup (by decide)
      intro premises
      have partialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialSetup
            (.atom .partialSummationSetup)
            (by rfl) (premises .partialSetup (by simp))
      have nearFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExpansion
            (.atom .exactNearlyUniformExpansion)
            (by rfl) (premises .nearExpansion (by simp))
      have slowFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowExpansion
            (.atom .slowlyVaryingGradientExpansion)
            (by rfl) (premises .slowExpansion (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialCalculation
            (.atom .partialSummationCalculation)
            (by rfl) (premises .partialCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .partialFormula
          (.atom .partialSummationEquationEightyThreeFormula)
          (by rfl)
          (context.framework.partial_summation_retains_equation_eighty_three_formula
              context.approximation context.nearlyUniformDensity
                context.slowlyVaryingDensity partialFromPremises
                  nearFromPremises slowFromPremises calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTwoLimitExactness
          [.partialSetup, .nearExpansion, .slowExpansion,
            .partialCalculation, .partialKernelFormula, .partialFormula]
          .twoLimitExactness stepIdsNodup (by decide)
      intro premises
      have partialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialSetup
            (.atom .partialSummationSetup)
            (by rfl) (premises .partialSetup (by simp))
      have nearFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nearExpansion
            (.atom .exactNearlyUniformExpansion)
            (by rfl) (premises .nearExpansion (by simp))
      have slowFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .slowExpansion
            (.atom .slowlyVaryingGradientExpansion)
            (by rfl) (premises .slowExpansion (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialCalculation
            (.atom .partialSummationCalculation)
            (by rfl) (premises .partialCalculation (by simp))
      have formulaFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialFormula
            (.atom .partialSummationEquationEightyThreeFormula)
            (by rfl) (premises .partialFormula (by simp))
      have kernelFormulaFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialKernelFormula
            (.atom .partialSummationEquationEightyFourKernelFormula)
            (by rfl) (premises .partialKernelFormula (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .twoLimitExactness
          (.atom .exactInBothLimits) (by rfl)
          (context.framework.partial_summation_reproduces_both_limiting_expansions
            context.approximation context.nearlyUniformDensity
              context.slowlyVaryingDensity partialFromPremises
                nearFromPremises slowFromPremises
                  ⟨kernelFormulaFromPremises, formulaFromPremises⟩
                  calculationFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateAtomicPredictionCalculation
          .atomicCalculation stepIdsNodup
            (by decide) atomicCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAtomicPredictions
          [.partialSetup, .atomicCalculation]
          .atomicPredictions stepIdsNodup (by decide)
      intro premises
      have partialFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .partialSetup
            (.atom .partialSummationSetup)
            (by rfl) (premises .partialSetup (by simp))
      have calculationFromPremises :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .atomicCalculation
            (.atom .atomicPredictionCalculation)
            (by rfl) (premises .atomicCalculation (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .atomicPredictions
          (.atom .finiteNuclearDensityAndShellOscillations)
          (by rfl)
          (context.framework.partial_summation_gives_stated_atomic_predictions
            context.approximation partialFromPremises
              calculationFromPremises)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .recordUntestedActualSystems
          .untestedActualSystems stepIdsNodup
            (by decide) untestedClaim
  exact
    certifyRoute context .partialSummation partialSummationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem expected_gradient_atom_retains_orderwise_scale_error_budgets
    (context : SemanticContext Potential GroundState Density Approximation)
    (expected : context.interpretAtom .gradientExpansionAsymptoticallyUseful)
    (position : ElectronGasPosition) (order : Nat) (tolerance : Real)
    (positive : 0 < tolerance) :
    ∀ᶠ scale in Filter.atTop, 0 < scale ∧
      |(context.framework.gradientSeriesAt context.slowlyVaryingDensity position).valueAtScale scale -
        (context.framework.gradientSeriesAt context.slowlyVaryingDensity position).partialSum order scale| <
          tolerance / scale ^ order :=
  GradientSeries.asymptotic_series_has_an_eventual_orderwise_error_budget
    (context.framework.gradientSeriesAt context.slowlyVaryingDensity position)
    (expected position) order tolerance positive

theorem friedel_tail_atom_retains_the_actual_scaled_envelope
    (context : SemanticContext Potential GroundState Density Approximation)
    (friedel : context.interpretAtom .friedelOscillations) :
    0 < context.framework.fermiMomentum context.nearlyUniformDensity ∧
      ∃ amplitude phase, amplitude ≠ 0 ∧
        Filter.Tendsto (fun radius => radius ^ 3 *
          context.framework.exactPositionKernel context.nearlyUniformDensity radius -
          amplitude * Real.cos (context.framework.twoFermiMomentum context.nearlyUniformDensity * radius + phase))
          Filter.atTop (nhds 0) :=
  context.framework.friedel_tail_exposes_the_fermi_scale_and_actual_envelope_limit
    context.nearlyUniformDensity friedel

/-- Raw paper inputs construct every declared Hohenberg-Kohn route. -/
theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext Potential GroundState Density Approximation)
    (leftGround :
      context.framework.groundStateFor
        context.leftState context.leftPotential)
    (leftNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.leftState context.leftPotential)
    (rightGround :
      context.framework.groundStateFor
        context.rightState context.rightPotential)
    (rightNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.rightState context.rightPotential)
    (sameDensity :
      context.framework.densityOf context.leftState =
        context.framework.densityOf context.rightState)
    (leftParticleNumber :
      context.framework.particleNumber
          (context.framework.densityOf context.leftState) =
        context.particleNumber)
    (groundEnergyEquation :
      context.framework.GroundStateEnergyEquation)
    (strictVariational :
      context.framework.StrictNondegenerateVariationalPrinciple)
    (differenceEquation :
      context.framework.PotentialEnergyDifferenceEquation)
    (distinctForNonconstant :
      context.framework.NonconstantPotentialsGiveDistinctGroundStates)
    (constantShiftPreserves :
      context.framework.ConstantShiftPreservesGroundStates)
    (nondegenerateUnique :
      context.framework.NondegenerateGroundStateUniqueness)
    (correctGround :
      context.framework.groundStateFor
        context.correctState context.selectedPotential)
    (correctNondegenerate :
      context.framework.nondegenerateGroundStateFor
        context.correctState context.selectedPotential)
    (correctParticleNumber :
      context.framework.particleNumber
          (context.framework.densityOf context.correctState) =
        context.particleNumber)
    (groundEnergyAtCorrect :
      context.framework.GroundStateEnergyAt
        context.correctState context.selectedPotential)
    (bridge :
      context.framework.DensityDeterminationSuppliesUniversalFunctionalAt
        context.particleNumber)
    (wavefunctionVariational :
      context.framework.WavefunctionVariationalPrinciple)
    (decomposition :
      context.framework.UniversalHartreeDecomposition)
    (firstOrder :
      context.framework.FirstOrderUniformPerturbationRealizabilityAt
        context.particleNumber)
    (genericExpectation :
      context.framework.GenericNonpathologicalGroundStateRepresentabilityAt
        context.particleNumber)
    (nearlyUniform :
      context.framework.nearlyUniformDensity
        context.nearlyUniformDensity)
    (zeroMean :
      context.framework.zeroMeanDensityPerturbation
        context.nearlyUniformDensity)
    (response :
      context.framework.exactUniformGasResponseData
        context.nearlyUniformDensity)
    (nearCalculation :
      context.framework.NearlyUniformResponseCalculation
        context.nearlyUniformDensity)
    (responseAsymptotics :
      context.framework.PolarizabilityResponseAsymptoticStructureAt
        context.nearlyUniformDensity)
    (kernelAsymptoticCalculation :
      context.framework.KernelResponseAsymptoticCalculation
        context.nearlyUniformDensity)
    (positionGradientCalculation :
      context.framework.PositionSpaceGradientExpansionCalculation
        context.nearlyUniformDensity)
    (friedelCalculation :
      context.framework.FriedelOscillationCalculation
        context.nearlyUniformDensity)
    (finiteGradient :
      context.framework.finiteGradientApproximation context.approximation)
    (analyticity :
      context.framework.FiniteGradientAnalyticityCalculation)
    (slow :
      context.framework.slowlyVaryingDensity
        context.slowlyVaryingDensity)
    (substantial :
      context.framework.allowsSubstantialDensityVariation
        context.slowlyVaryingDensity)
    (assumed :
      context.framework.gradientExpansionAssumed
        context.slowlyVaryingDensity)
    (rotation :
      context.framework.rotationallyInvariantEnergyDensity
        context.slowlyVaryingDensity)
    (divergenceFreedom :
      context.framework.divergenceEquivalentEnergyDensities
        context.slowlyVaryingDensity)
    (slowCalculation :
      context.framework.SlowlyVaryingGradientCalculation
        context.slowlyVaryingDensity)
    (responses :
      context.framework.uniformLinearAndNonlinearResponseData
        context.slowlyVaryingDensity)
    (validity :
      context.framework.gradientValidityConditions
        context.slowlyVaryingDensity)
    (matching :
      context.framework.GradientResponseMatchingCalculation
        context.slowlyVaryingDensity)
    (finiteScaleNonconvergence :
      ¬context.framework.gradientExpansionStrictlyConvergesAtFiniteScale
        context.slowlyVaryingDensity)
    (expectation :
      context.framework.GradientAsymptoticExpectation
        context.slowlyVaryingDensity)
    (partialSetup :
      context.framework.partialSummation context.approximation)
    (partialCalculation :
      context.framework.PartialSummationCalculation
        context.approximation context.nearlyUniformDensity
          context.slowlyVaryingDensity)
    (atomicCalculation :
      context.framework.PartialSummationAtomicPredictionCalculation
        context.approximation)
    (untested :
      ¬context.framework.testedOnActualPhysicalSystems
        context.approximation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have determination :=
    density_determination_route_is_semantically_realized
      context leftGround leftNondegenerate rightGround rightNondegenerate
        sameDensity leftParticleNumber groundEnergyEquation strictVariational
          differenceEquation distinctForNonconstant constantShiftPreserves
            nondegenerateUnique
  have variationalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds densityVariationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.densityDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact determination
  have variational :=
    density_variational_route_is_semantically_realized
      context variationalDependencies correctGround correctNondegenerate
        correctParticleNumber groundEnergyAtCorrect bridge
          wavefunctionVariational decomposition
  have representability :=
    representability_scope_route_is_semantically_realized
      context firstOrder genericExpectation
  have near :=
    nearly_uniform_route_is_semantically_realized
      context nearlyUniform zeroMean response nearCalculation
        responseAsymptotics kernelAsymptoticCalculation
        positionGradientCalculation friedelCalculation
  have gradientDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          finiteGradientLimitationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.nearlyUniform]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact near
  have gradientLimitation :=
    finite_gradient_limitation_route_is_semantically_realized
      context gradientDependencies finiteGradient analyticity
  have slowRoute :=
    slowly_varying_route_is_semantically_realized
      context slow substantial assumed rotation divergenceFreedom
        slowCalculation responses validity matching finiteScaleNonconvergence
          expectation
  have partialDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds partialSummationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.nearlyUniform, .slowlyVarying]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact near
    · exact slowRoute
  have partialRoute :=
    partial_summation_route_is_semantically_realized
      context partialDependencies partialSetup partialCalculation
        atomicCalculation untested
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.densityDetermination, .densityVariational, .representabilityScope,
      .nearlyUniform, .finiteGradientLimitation, .slowlyVarying,
      .partialSummation]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact determination
  · exact variational
  · exact representability
  · exact near
  · exact gradientLimitation
  · exact slowRoute
  · exact partialRoute

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.HohenbergKohn1964
