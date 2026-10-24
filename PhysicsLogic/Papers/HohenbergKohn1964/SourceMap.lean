import PhysicsLogic.Logic.Route

/-!
# Hohenberg-Kohn 1964 Source Map

This module records the original paper's provenance and route order. The
semantic formalization remains in `PhysicsLogic.Papers.HohenbergKohn1964`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HohenbergKohn1964

open PhysicsLogic.Logic

inductive Atom where
  | selectedNondegenerateSameDensitySetup
  | groundStateEnergyEquation
  | strictNondegenerateVariationalPrinciple
  | potentialEnergyDifferenceEquation
  | nonconstantPotentialsGiveDistinctGroundStates
  | strictVariationalInequalitiesEq6Eq7
  | potentialDifferenceAntisymmetry
  | potentialsDifferOnlyByConstant
  | constantShiftPreservesGroundStates
  | nondegenerateGroundStateUniqueness
  | selectedGroundStatesEqual
  | restrictedDensityDetermination

  | correctGroundStateSetup
  | variationalGroundStateEnergyEquation
  | densityDeterminationUniversalFunctionalBridge
  | universalFunctionalConstruction
  | wavefunctionVariationalPrinciple
  | groundDensityEnergyMinimum
  | positiveNormalizationDoesNotEstablishRepresentability
  | firstOrderPerturbativeDensitiesExternallyRealizable
  | genericNonpathologicalRepresentabilityExpected
  | universalHartreeDecomposition
  | decomposedTotalEnergy

  | nearlyUniformSetup
  | nearlyUniformResponseCalculation
  | exactNearlyUniformExpansion
  | kernelFromPolarizability
  | dielectricDefinitionEquationThirtySix
  | dielectricKernelEquationThirtySeven
  | polarizabilityResponseEquationsThirtyEightToForty
  | kernelResponseAsymptoticCalculation
  | kernelResponseEquationsFortyFourToFortySix
  | positionSpaceGradientExpansionCalculation
  | positionKernelEquationFortySeven
  | nearGradientFunctionalEquationFortyEight
  | twoFermiMomentumNonanalyticity
  | friedelOscillationCalculation
  | nonanalyticFunctionalKernel
  | friedelOscillations

  | finiteGradientSetup
  | finiteGradientAnalyticityCalculation
  | analyticFriedelObstruction
  | finiteGradientMissesFriedelOscillations

  | slowlyVaryingSetup
  | gradientExpansionAssumption
  | rotationalInvariance
  | divergenceFreedom
  | slowlyVaryingGradientCalculation
  | slowlyVaryingEquationSixtyThreeFormula
  | slowlyVaryingGradientExpansion
  | uniformResponseData
  | gradientValidityConditions
  | gradientResponseMatchingCalculation
  | gradientCoefficientsFromResponses
  | gradientExpansionStrictlyConvergesAtFiniteScale
  | gradientAsymptoticExpectation
  | gradientExpansionAsymptoticallyUseful

  | partialSummationSetup
  | partialSummationCalculation
  | partialSummationEquationEightyFourKernelFormula
  | partialSummationEquationEightyThreeFormula
  | exactInBothLimits
  | atomicPredictionCalculation
  | finiteNuclearDensityAndShellOscillations
  | partialSummationTestedOnActualSystems
deriving DecidableEq, Repr

inductive ClaimId where
  | densitySetup
  | groundEnergyEquation
  | strictVariationalPrinciple
  | potentialDifferenceEquation
  | nonconstantDistinctStates
  | strictInequalities
  | differenceAntisymmetry
  | potentialUniqueness
  | constantShiftTransport
  | nondegenerateUniqueness
  | selectedStateUniqueness
  | genericRestrictedDetermination

  | variationalSetup
  | variationalGroundEnergyEquation
  | densityToUniversalBridge
  | universalConstruction
  | wavefunctionVariational
  | densityMinimum
  | representabilityScope
  | firstOrderRepresentability
  | genericRepresentabilityExpectation
  | hartreeDecomposition
  | decomposedEnergy

  | nearSetup
  | nearCalculation
  | nearExpansion
  | polarizabilityKernel
  | dielectricDefinition
  | dielectricKernel
  | responseAsymptotics
  | kernelAsymptoticCalculation
  | kernelAsymptotics
  | positionGradientCalculation
  | positionKernelFormula
  | nearGradientFunctionalFormula
  | responseNonanalyticity
  | friedelCalculation
  | kernelNonanalyticity
  | friedelTail

  | finiteGradient
  | gradientAnalyticity
  | friedelObstruction
  | gradientFailure

  | slowSetup
  | gradientAssumption
  | rotationalReduction
  | divergenceReduction
  | slowCalculation
  | slowFormula
  | slowExpansion
  | responseInputs
  | validityInputs
  | responseMatching
  | responseDeterminedCoefficients
  | finiteScaleNonconvergence
  | asymptoticExpectation
  | asymptoticUsefulness

  | partialSetup
  | partialCalculation
  | partialKernelFormula
  | partialFormula
  | twoLimitExactness
  | atomicCalculation
  | atomicPredictions
  | untestedActualSystems
deriving DecidableEq, Repr

inductive StepId where
  | stateDensitySetup
  | stateGroundStateEnergyEquation
  | invokeStrictVariationalPrinciple
  | definePotentialDifferenceEquation
  | deriveDistinctStatesForNonconstantPotentials
  | deriveStrictVariationalInequalities
  | derivePotentialDifferenceAntisymmetry
  | derivePotentialUniqueness
  | stateConstantShiftGroundStateTransport
  | invokeNondegenerateGroundStateUniqueness
  | deriveSelectedStateUniqueness
  | realizeRestrictedDetermination

  | stateVariationalSetup
  | stateVariationalGroundStateEnergyEquation
  | stateDensityToUniversalBridge
  | constructUniversalFunctional
  | invokeWavefunctionVariationalPrinciple
  | deriveDensityMinimum
  | recordRepresentabilityScope
  | recordFirstOrderRepresentability
  | recordGenericRepresentabilityExpectation
  | separateHartreeTerm
  | deriveDecomposedEnergy

  | stateNearlyUniformSetup
  | stateNearlyUniformCalculation
  | deriveNearlyUniformExpansion
  | derivePolarizabilityKernel
  | stateDielectricDefinition
  | deriveDielectricKernel
  | stateResponseAsymptotics
  | deriveResponseNonanalyticity
  | stateKernelAsymptoticCalculation
  | deriveKernelAsymptotics
  | statePositionGradientCalculation
  | derivePositionKernelFormula
  | deriveNearGradientFunctionalFormula
  | stateFriedelCalculation
  | deriveKernelNonanalyticity
  | deriveFriedelTail

  | chooseFiniteGradientApproximation
  | stateFiniteGradientAnalyticity
  | stateAnalyticFriedelObstruction
  | excludeFriedelCapture

  | stateSlowlyVaryingSetup
  | assumeGradientExpansion
  | imposeRotationalInvariance
  | quotientByDivergences
  | stateSlowlyVaryingCalculation
  | deriveSlowlyVaryingFormula
  | deriveSlowlyVaryingExpansion
  | stateUniformResponseInputs
  | stateGradientValidityInputs
  | stateResponseMatchingCalculation
  | deriveResponseDeterminedCoefficients
  | recordFiniteScaleNonconvergence
  | stateAsymptoticExpectation
  | inferAsymptoticUsefulness

  | introducePartialSummation
  | statePartialSummationCalculation
  | derivePartialSummationKernelFormula
  | derivePartialSummationFormula
  | deriveTwoLimitExactness
  | stateAtomicPredictionCalculation
  | deriveAtomicPredictions
  | recordUntestedActualSystems
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work := "P. Hohenberg and W. Kohn, Inhomogeneous Electron Gas (1964)"
    locator := locator
    relation := relation }

def journalPage
    (page : String) (locator : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ page ++ ", " ++ locator)
    relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .densitySetup
      formula := .atom .selectedNondegenerateSameDensitySetup
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "nondegenerate ground states, equal density, and the fixed particle number determined by that density in the reductio"
          .directStatement] },
    { id := .groundEnergyEquation
      formula := .atom .groundStateEnergyEquation
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "ground-state energy as the Hamiltonian expectation value"
          .directStatement] },
    { id := .strictVariationalPrinciple
      formula := .atom .strictNondegenerateVariationalPrinciple
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "strict minimal property for a distinct state, equations (5)-(7)"
          .directStatement] },
    { id := .potentialDifferenceEquation
      formula := .atom .potentialEnergyDifferenceEquation
      role := .termDefinition
      sources :=
        [journalPage "B865"
          "cross-Hamiltonian correction is the integral of the potential difference against density"
          .directStatement] },
    { id := .nonconstantDistinctStates
      formula := .atom .nonconstantPotentialsGiveDistinctGroundStates
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "different potentials not related by a constant cannot have the same wavefunction"
          .directStatement] },
    { id := .strictInequalities
      formula := .atom .strictVariationalInequalitiesEq6Eq7
      role := .intermediate
      sources :=
        [journalPage "B865" "strict inequalities (6) and (7)"
          .directStatement] },
    { id := .differenceAntisymmetry
      formula := .atom .potentialDifferenceAntisymmetry
      role := .intermediate
      sources :=
        [journalPage "B865"
          "the two potential-difference correction terms cancel on the common density"
          .directStatement] },
    { id := .potentialUniqueness
      formula := .atom .potentialsDifferOnlyByConstant
      role := .mainConclusion
      sources :=
        [journalPage "B865"
          "density fixes external potential up to an additive constant"
          .directStatement] },
    { id := .constantShiftTransport
      formula := .atom .constantShiftPreservesGroundStates
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "an additive constant changes energies but not the ground-state wavefunction"
          .normalizedStatement] },
    { id := .nondegenerateUniqueness
      formula := .atom .nondegenerateGroundStateUniqueness
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "the Hamiltonian fixes its nondegenerate ground state"
          .directStatement] },
    { id := .selectedStateUniqueness
      formula := .atom .selectedGroundStatesEqual
      role := .mainConclusion
      sources :=
        [journalPage "B865"
          "potential fixes Hamiltonian and nondegenerate ground state"
          .directStatement] },
    { id := .genericRestrictedDetermination
      formula := .atom .restrictedDensityDetermination
      role := .mainConclusion
      sources :=
        [journalPage "B865"
          "full many-particle ground state is a functional of density"
          .directStatement] },

    { id := .variationalSetup
      formula := .atom .correctGroundStateSetup
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "fixed external potential and particle-number condition (11)"
          .directStatement] },
    { id := .variationalGroundEnergyEquation
      formula := .atom .variationalGroundStateEnergyEquation
      role := .setupPremise
      sources :=
        [journalPage "B865"
          "for the correct density, equation (10) equals the physical ground-state energy E"
          .directStatement] },
    { id := .densityToUniversalBridge
      formula := .atom .densityDeterminationUniversalFunctionalBridge
      role := .intermediate
      sources :=
        [journalPage "B865"
          "since the nondegenerate ground state is a functional of density, its kinetic and interaction energy are functionals of density"
          .normalizedStatement] },
    { id := .universalConstruction
      formula := .atom .universalFunctionalConstruction
      role := .intermediate
      sources :=
        [journalPage "B865"
          "with fixed kinetic and mutual Coulomb operators, F[n] is their ground-state expectation and is independent of the external potential, equation (9)"
          .directStatement] },
    { id := .wavefunctionVariational
      formula := .atom .wavefunctionVariationalPrinciple
      role := .setupPremise
      sources :=
        [journalPage "B865" "ordinary ground-state variational principle (12)"
          .directStatement] },
    { id := .densityMinimum
      formula := .atom .groundDensityEnergyMinimum
      role := .mainConclusion
      sources :=
        [journalPage "B865"
          "density functional (10) attains ground energy E at the correct density and is minimal over representable densities"
          .directStatement] },
    { id := .representabilityScope
      formula :=
        .atom .positiveNormalizationDoesNotEstablishRepresentability
      role := .intermediate
      sources :=
        [journalPage "B865, footnote 12"
          "the paper cannot establish realization of every positive density normalized to an integer"
          .directStatement] },
    { id := .firstOrderRepresentability
      formula :=
        .atom .firstOrderPerturbativeDensitiesExternallyRealizable
      role := .intermediate
      sources :=
        [journalPage "B865, footnote 12"
          "to first order, every density of the declared uniform-plus-perturbation form can be realized by an external potential"
          .directStatement] },
    { id := .genericRepresentabilityExpectation
      formula :=
        .atom .genericNonpathologicalRepresentabilityExpected
      role := .intermediate
      sources :=
        [journalPage "B865, footnote 12"
          "the authors believe that all except pathological positive integer-normalized densities can be realized"
          .directStatement] },
    { id := .hartreeDecomposition
      formula := .atom .universalHartreeDecomposition
      role := .termDefinition
      sources :=
        [journalPage "B865-B866"
          "separate classical Coulomb energy from G[n], equations (14)-(15)"
          .directStatement] },
    { id := .decomposedEnergy
      formula := .atom .decomposedTotalEnergy
      role := .intermediate
      sources :=
        [journalPage "B865-B866" "decomposed total density functional (15)"
          .directStatement] },

    { id := .nearSetup
      formula := .atom .nearlyUniformSetup
      role := .setupPremise
      sources :=
        [journalPage "B866"
          "n equals n0 plus zero-mean R with R/n0 much less than one"
          .directStatement] },
    { id := .nearCalculation
      formula := .atom .nearlyUniformResponseCalculation
      role := .intermediate
      sources :=
        [journalPage "B866-B867"
          "functional and perturbative response comparison, equations (24)-(35)"
          .directStatement] },
    { id := .nearExpansion
      formula := .atom .exactNearlyUniformExpansion
      role := .mainConclusion
      sources :=
        [journalPage "B866"
          "quadratic expansion gives the residual functional G[n], equation (24)"
          .directStatement] },
    { id := .polarizabilityKernel
      formula := .atom .kernelFromPolarizability
      role := .mainConclusion
      sources :=
        [journalPage "B866-B867"
          "kernel exactly expressed by electronic polarizability, equation (35)"
          .directStatement] },
    { id := .dielectricDefinition
      formula := .atom .dielectricDefinitionEquationThirtySix
      role := .termDefinition
      sources :=
        [journalPage "B867"
          "dielectric constant defined by epsilon(q)=1/(1-alpha(q)), equation (36)"
          .directStatement] },
    { id := .dielectricKernel
      formula := .atom .dielectricKernelEquationThirtySeven
      role := .mainConclusion
      sources :=
        [journalPage "B867"
          "equivalent dielectric rewrite K(q)=(2 pi/q^2)/(epsilon(q)-1), equation (37)"
          .directStatement] },
    { id := .responseAsymptotics
      formula := .atom .polarizabilityResponseEquationsThirtyEightToForty
      role := .intermediate
      sources :=
        [journalPage "B867"
          "small-q series, 2 k_F derivative singularity, and alpha(q) asymptotic to const/q^4 at large q, equations (38)-(40)"
          .directStatement] },
    { id := .kernelAsymptoticCalculation
      formula := .atom .kernelResponseAsymptoticCalculation
      role := .intermediate
      sources :=
        [journalPage "B867"
          "transfer the polarizability behavior through equation (35) to equations (44)-(46)"
          .directStatement] },
    { id := .kernelAsymptotics
      formula := .atom .kernelResponseEquationsFortyFourToFortySix
      role := .intermediate
      sources :=
        [journalPage "B867"
          "small-q series, 2 k_F derivative singularity, and K(q) asymptotic to const*q^2 at large q, equations (44)-(46)"
          .directStatement] },
    { id := .positionGradientCalculation
      formula := .atom .positionSpaceGradientExpansionCalculation
      role := .intermediate
      sources :=
        [journalPage "B867"
          "power-series kernel expansion produces the position-space and residual-functional formulas, equations (47)-(48)"
          .directStatement] },
    { id := .positionKernelFormula
      formula := .atom .positionKernelEquationFortySeven
      role := .intermediate
      sources :=
        [journalPage "B867"
          "distributional position-space kernel formula, equation (47)"
          .directStatement] },
    { id := .nearGradientFunctionalFormula
      formula := .atom .nearGradientFunctionalEquationFortyEight
      role := .intermediate
      sources :=
        [journalPage "B867"
          "nearly uniform residual-functional gradient formula, equation (48)"
          .directStatement] },
    { id := .responseNonanalyticity
      formula := .atom .twoFermiMomentumNonanalyticity
      role := .intermediate
      sources :=
        [journalPage "B867"
          "equation (39) derivative divergence at twice the Fermi momentum implies actual real nonanalyticity"
          .directStatement] },
    { id := .friedelCalculation
      formula := .atom .friedelOscillationCalculation
      role := .intermediate
      sources :=
        [journalPage "B867"
          "kernel singularity and long-range asymptotics, equations (45)-(49)"
          .directStatement] },
    { id := .kernelNonanalyticity
      formula := .atom .nonanalyticFunctionalKernel
      role := .intermediate
      sources :=
        [journalPage "B867" "equation (45) positive derivative divergence implies actual real kernel nonanalyticity"
          .directStatement] },
    { id := .friedelTail
      formula := .atom .friedelOscillations
      role := .mainConclusion
      sources :=
        [journalPage "B867" "long-range Friedel oscillations, equation (49), encoded with positive 2 k_F, nonzero amplitude, and an additive inverse-cube envelope limit rather than an exact profile or a ratio through cosine zeros"
          .directStatement] },

    { id := .finiteGradient
      formula := .atom .finiteGradientSetup
      role := .setupPremise
      sources :=
        [journalPage "B867" "finite power-series or gradient approximation"
          .normalizedStatement] },
    { id := .gradientAnalyticity
      formula := .atom .finiteGradientAnalyticityCalculation
      role := .intermediate
      sources :=
        [journalPage "B867"
          "finite isotropic gradient terms give a polynomial in q^2 whose actual analyticity is derived"
          .directStatement] },
    { id := .friedelObstruction
      formula := .atom .analyticFriedelObstruction
      role := .intermediate
      sources :=
        [journalPage "B867"
          "an analytic power-series kernel cannot possess the required nonanalytic Friedel structure"
          .directStatement] },
    { id := .gradientFailure
      formula := .atom .finiteGradientMissesFriedelOscillations
      role := .mainConclusion
      sources :=
        [journalPage "B867"
          "Thomas-Fermi and finite gradient refinements miss Friedel and shell oscillations"
          .directStatement] },

    { id := .slowSetup
      formula := .atom .slowlyVaryingSetup
      role := .setupPremise
      sources :=
        [journalPage "B868"
          "n(r)=phi(r/r0), r0 tends to infinity, with substantial variation allowed"
          .directStatement] },
    { id := .gradientAssumption
      formula := .atom .gradientExpansionAssumption
      role := .setupPremise
      sources :=
        [journalPage "B868"
          "basic gradient-expansion assumption and absence of a general proof"
          .directStatement] },
    { id := .rotationalReduction
      formula := .atom .rotationalInvariance
      role := .setupPremise
      sources :=
        [journalPage "B868" "rotational invariance restricts scalar terms"
          .directStatement] },
    { id := .divergenceReduction
      formula := .atom .divergenceFreedom
      role := .setupPremise
      sources :=
        [journalPage "B868-B869"
          "energy densities differing by a divergence are equivalent"
          .directStatement] },
    { id := .slowCalculation
      formula := .atom .slowlyVaryingGradientCalculation
      role := .intermediate
      sources :=
        [journalPage "B868-B869" "equations (59)-(64): the same scaled density shape, partial energy density, actual fourth-order coefficient sum, absent fifth order, and sixth-order remainder"
          .directStatement] },
    { id := .slowFormula
      formula := .atom .slowlyVaryingEquationSixtyThreeFormula
      role := .intermediate
      sources :=
        [journalPage "B868"
          "equation (63): divergence-reduced second- and fourth-order local gradient-energy density"
          .directStatement] },
    { id := .slowExpansion
      formula := .atom .slowlyVaryingGradientExpansion
      role := .mainConclusion
      sources :=
        [journalPage "B869" "gradient expansion through fourth order (63)"
          .directStatement] },
    { id := .responseInputs
      formula := .atom .uniformResponseData
      role := .setupPremise
      sources :=
        [journalPage "B869"
          "linear and higher-order uniform-gas response functions"
          .directStatement] },
    { id := .validityInputs
      formula := .atom .gradientValidityConditions
      role := .setupPremise
      sources :=
        [journalPage "B869-B870"
          "necessary scale conditions |grad n|/n << k_F(n) and |grad grad n|/|grad n| << k_F(n), equations (81)-(82)"
          .directStatement] },
    { id := .responseMatching
      formula := .atom .gradientResponseMatchingCalculation
      role := .intermediate
      sources :=
        [journalPage "B869"
          "match variational equation to response expansion, equations (65)-(80)"
          .directStatement] },
    { id := .responseDeterminedCoefficients
      formula := .atom .gradientCoefficientsFromResponses
      role := .mainConclusion
      sources :=
        [journalPage "B869"
          "all gradient coefficients determined by uniform response functions"
          .directStatement] },
    { id := .finiteScaleNonconvergence
      formula :=
        .neg (.atom .gradientExpansionStrictlyConvergesAtFiniteScale)
      role := .mainConclusion
      sources :=
        [journalPage "B868"
          "for finite r0 the gradient series does not strictly converge"
          .directStatement] },
    { id := .asymptoticExpectation
      formula := .atom .gradientAsymptoticExpectation
      role := .intermediate
      sources :=
        [journalPage "B868"
          "series is expected to be asymptotically useful at large r0"
          .directStatement] },
    { id := .asymptoticUsefulness
      formula := .atom .gradientExpansionAsymptoticallyUseful
      role := .mainConclusion
      sources :=
        [journalPage "B868" "qualified asymptotic-usefulness expectation"
          .directStatement] },

    { id := .partialSetup
      formula := .atom .partialSummationSetup
      role := .setupPremise
      sources :=
        [journalPage "B870" "partial summation proposed in equation (83)"
          .directStatement] },
    { id := .partialCalculation
      formula := .atom .partialSummationCalculation
      role := .intermediate
      sources :=
        [journalPage "B870"
          "sum the leading term and response-determined subseries"
          .directStatement] },
    { id := .partialKernelFormula
      formula := .atom .partialSummationEquationEightyFourKernelFormula
      role := .intermediate
      sources :=
        [journalPage "B870"
          "equation (84): local-density kernel as the reciprocal-momentum dielectric Fourier sum"
          .directStatement] },
    { id := .partialFormula
      formula := .atom .partialSummationEquationEightyThreeFormula
      role := .intermediate
      sources :=
        [journalPage "B870"
          "equation (83) for general n: local uniform-gas term plus the kernel-weighted symmetric half-displacement density differences"
          .directStatement] },
    { id := .twoLimitExactness
      formula := .atom .exactInBothLimits
      role := .mainConclusion
      sources :=
        [journalPage "B870"
          "form (83) reproduces G[n] in nearly uniform and slowly varying limits"
          .directStatement] },
    { id := .atomicCalculation
      formula := .atom .atomicPredictionCalculation
      role := .intermediate
      sources :=
        [journalPage "B870" "application of equation (83) to atoms"
          .directStatement] },
    { id := .atomicPredictions
      formula := .atom .finiteNuclearDensityAndShellOscillations
      role := .mainConclusion
      sources :=
        [journalPage "B870"
          "finite nuclear density and shell-structure oscillations"
          .directStatement] },
    { id := .untestedActualSystems
      formula := .neg (.atom .partialSummationTestedOnActualSystems)
      role := .mainConclusion
      sources :=
        [journalPage "B870-B871"
          "quantitative usefulness uncertain and not yet tested on actual systems"
          .directStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateDensitySetup, premises := [],
      conclusion := .densitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateGroundStateEnergyEquation, premises := [],
      conclusion := .groundEnergyEquation, inference := .introduce,
      justification := .definition },
    { id := .invokeStrictVariationalPrinciple, premises := [],
      conclusion := .strictVariationalPrinciple,
      inference := .computation, justification := .importedResult },
    { id := .definePotentialDifferenceEquation, premises := [],
      conclusion := .potentialDifferenceEquation,
      inference := .introduce, justification := .definition },
    { id := .deriveDistinctStatesForNonconstantPotentials,
      premises := [],
      conclusion := .nonconstantDistinctStates,
      inference := .obstruction, justification := .paperDerivation },
    { id := .deriveStrictVariationalInequalities,
      premises :=
        [.densitySetup, .groundEnergyEquation,
          .strictVariationalPrinciple, .potentialDifferenceEquation,
          .nonconstantDistinctStates],
      conclusion := .strictInequalities,
      inference := .computation, justification := .paperDerivation },
    { id := .derivePotentialDifferenceAntisymmetry,
      premises := [.potentialDifferenceEquation],
      conclusion := .differenceAntisymmetry,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .derivePotentialUniqueness,
      premises :=
        [.densitySetup, .strictInequalities, .differenceAntisymmetry],
      conclusion := .potentialUniqueness,
      inference := .obstruction, justification := .paperDerivation },
    { id := .stateConstantShiftGroundStateTransport, premises := [],
      conclusion := .constantShiftTransport,
      inference := .transport, justification := .physicalPrinciple },
    { id := .invokeNondegenerateGroundStateUniqueness, premises := [],
      conclusion := .nondegenerateUniqueness,
      inference := .computation, justification := .importedResult },
    { id := .deriveSelectedStateUniqueness,
      premises :=
        [.densitySetup, .potentialUniqueness, .constantShiftTransport,
          .nondegenerateUniqueness],
      conclusion := .selectedStateUniqueness,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .realizeRestrictedDetermination,
      premises :=
        [.densitySetup, .groundEnergyEquation, .strictVariationalPrinciple,
          .potentialDifferenceEquation, .nonconstantDistinctStates,
          .constantShiftTransport, .nondegenerateUniqueness],
      conclusion := .genericRestrictedDetermination,
      inference := .transport, justification := .paperDerivation },

    { id := .stateVariationalSetup, premises := [],
      conclusion := .variationalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateVariationalGroundStateEnergyEquation, premises := [],
      conclusion := .variationalGroundEnergyEquation,
      inference := .introduce, justification := .definition },
    { id := .stateDensityToUniversalBridge, premises := [],
      conclusion := .densityToUniversalBridge,
      inference := .transport, justification := .paperDerivation },
    { id := .constructUniversalFunctional,
      premises := [.genericRestrictedDetermination, .densityToUniversalBridge],
      conclusion := .universalConstruction,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .invokeWavefunctionVariationalPrinciple, premises := [],
      conclusion := .wavefunctionVariational, inference := .transport,
      justification := .importedResult },
    { id := .deriveDensityMinimum,
      premises :=
        [.variationalSetup, .variationalGroundEnergyEquation,
          .universalConstruction, .wavefunctionVariational],
      conclusion := .densityMinimum,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .recordRepresentabilityScope, premises := [],
      conclusion := .representabilityScope,
      inference := .obstruction, justification := .openObligation },
    { id := .recordFirstOrderRepresentability, premises := [],
      conclusion := .firstOrderRepresentability,
      inference := .introduce, justification := .controlledApproximation },
    { id := .recordGenericRepresentabilityExpectation, premises := [],
      conclusion := .genericRepresentabilityExpectation,
      inference := .introduce, justification := .authorExpectation },
    { id := .separateHartreeTerm, premises := [],
      conclusion := .hartreeDecomposition, inference := .introduce,
      justification := .definition },
    { id := .deriveDecomposedEnergy,
      premises := [.hartreeDecomposition],
      conclusion := .decomposedEnergy,
      inference := .logicalComposition, justification := .logicalRule },

    { id := .stateNearlyUniformSetup, premises := [],
      conclusion := .nearSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateNearlyUniformCalculation, premises := [],
      conclusion := .nearCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveNearlyUniformExpansion,
      premises := [.nearSetup, .nearCalculation],
      conclusion := .nearExpansion,
      inference := .computation, justification := .paperDerivation },
    { id := .derivePolarizabilityKernel,
      premises := [.nearSetup, .nearCalculation],
      conclusion := .polarizabilityKernel,
      inference := .computation, justification := .paperDerivation },
    { id := .stateDielectricDefinition, premises := [],
      conclusion := .dielectricDefinition, inference := .introduce,
      justification := .definition },
    { id := .deriveDielectricKernel,
      premises := [.polarizabilityKernel, .dielectricDefinition],
      conclusion := .dielectricKernel,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateResponseAsymptotics, premises := [],
      conclusion := .responseAsymptotics, inference := .introduce,
      justification := .importedResult },
    { id := .deriveResponseNonanalyticity,
      premises := [.responseAsymptotics],
      conclusion := .responseNonanalyticity,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateKernelAsymptoticCalculation, premises := [],
      conclusion := .kernelAsymptoticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveKernelAsymptotics,
      premises :=
        [.polarizabilityKernel, .responseAsymptotics,
          .kernelAsymptoticCalculation],
      conclusion := .kernelAsymptotics,
      inference := .computation, justification := .paperDerivation },
    { id := .statePositionGradientCalculation, premises := [],
      conclusion := .positionGradientCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePositionKernelFormula,
      premises := [.kernelAsymptotics, .positionGradientCalculation],
      conclusion := .positionKernelFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveNearGradientFunctionalFormula,
      premises := [.kernelAsymptotics, .positionGradientCalculation],
      conclusion := .nearGradientFunctionalFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .stateFriedelCalculation, premises := [],
      conclusion := .friedelCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveKernelNonanalyticity,
      premises := [.kernelAsymptotics],
      conclusion := .kernelNonanalyticity,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveFriedelTail,
      premises :=
        [.polarizabilityKernel, .responseNonanalyticity,
          .kernelAsymptotics, .friedelCalculation],
      conclusion := .friedelTail,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .chooseFiniteGradientApproximation, premises := [],
      conclusion := .finiteGradient, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateFiniteGradientAnalyticity, premises := [],
      conclusion := .gradientAnalyticity, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateAnalyticFriedelObstruction, premises := [],
      conclusion := .friedelObstruction, inference := .obstruction,
      justification := .logicalRule },
    { id := .excludeFriedelCapture,
      premises :=
        [.kernelNonanalyticity, .friedelTail, .finiteGradient,
          .gradientAnalyticity, .friedelObstruction],
      conclusion := .gradientFailure,
      inference := .obstruction, justification := .paperDerivation },

    { id := .stateSlowlyVaryingSetup, premises := [],
      conclusion := .slowSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assumeGradientExpansion, premises := [],
      conclusion := .gradientAssumption, inference := .introduce,
      justification := .openObligation },
    { id := .imposeRotationalInvariance, premises := [],
      conclusion := .rotationalReduction, inference := .reduction,
      justification := .physicalPrinciple },
    { id := .quotientByDivergences, premises := [],
      conclusion := .divergenceReduction, inference := .reduction,
      justification := .logicalRule },
    { id := .stateSlowlyVaryingCalculation, premises := [],
      conclusion := .slowCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSlowlyVaryingFormula,
      premises :=
        [.slowSetup, .gradientAssumption, .rotationalReduction,
          .divergenceReduction, .slowCalculation],
      conclusion := .slowFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveSlowlyVaryingExpansion,
      premises :=
        [.slowSetup, .gradientAssumption, .rotationalReduction,
          .divergenceReduction, .slowCalculation, .slowFormula],
      conclusion := .slowExpansion,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateUniformResponseInputs, premises := [],
      conclusion := .responseInputs, inference := .introduce,
      justification := .importedResult },
    { id := .stateGradientValidityInputs, premises := [],
      conclusion := .validityInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateResponseMatchingCalculation, premises := [],
      conclusion := .responseMatching, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveResponseDeterminedCoefficients,
      premises :=
        [.slowExpansion, .responseInputs, .validityInputs,
          .responseMatching],
      conclusion := .responseDeterminedCoefficients,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .recordFiniteScaleNonconvergence, premises := [],
      conclusion := .finiteScaleNonconvergence, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateAsymptoticExpectation, premises := [],
      conclusion := .asymptoticExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .inferAsymptoticUsefulness,
      premises :=
        [.slowSetup, .gradientAssumption, .validityInputs,
          .asymptoticExpectation],
      conclusion := .asymptoticUsefulness,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .introducePartialSummation, premises := [],
      conclusion := .partialSetup, inference := .introduce,
      justification := .definition },
    { id := .statePartialSummationCalculation, premises := [],
      conclusion := .partialCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePartialSummationKernelFormula,
      premises :=
        [.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation],
      conclusion := .partialKernelFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .derivePartialSummationFormula,
      premises :=
        [.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation],
      conclusion := .partialFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveTwoLimitExactness,
      premises :=
        [.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation, .partialKernelFormula, .partialFormula],
      conclusion := .twoLimitExactness,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateAtomicPredictionCalculation, premises := [],
      conclusion := .atomicCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveAtomicPredictions,
      premises := [.partialSetup, .atomicCalculation],
      conclusion := .atomicPredictions,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .recordUntestedActualSystems, premises := [],
      conclusion := .untestedActualSystems,
      inference := .introduce, justification := .openObligation } ]

def stepSources : StepId → List SourceRef
  | .stateDensitySetup =>
      [journalPage "B865" "set up the nondegenerate reductio"
        .reconstructedStep]
  | .stateGroundStateEnergyEquation =>
      [journalPage "B865" "identify ground energy with its expectation value"
        .reconstructedStep]
  | .invokeStrictVariationalPrinciple =>
      [journalPage "B865" "invoke strict ground-state minimality"
        .reconstructedStep]
  | .definePotentialDifferenceEquation =>
      [journalPage "B865" "rewrite the cross-Hamiltonian expectation"
        .reconstructedStep]
  | .deriveDistinctStatesForNonconstantPotentials =>
      [journalPage "B865" "exclude a common state for nonconstant potentials"
        .reconstructedStep]
  | .deriveStrictVariationalInequalities =>
      [journalPage "B865" "derive equations (6)-(7)"
        .reconstructedStep]
  | .derivePotentialDifferenceAntisymmetry =>
      [journalPage "B865" "identify the opposite correction integrals"
        .reconstructedStep]
  | .derivePotentialUniqueness =>
      [journalPage "B865" "add inequalities to obtain contradiction"
        .reconstructedStep]
  | .stateConstantShiftGroundStateTransport =>
      [journalPage "B865" "transport the ground state across an additive shift"
        .reconstructedStep]
  | .invokeNondegenerateGroundStateUniqueness =>
      [journalPage "B865" "use nondegeneracy for state uniqueness"
        .reconstructedStep]
  | .deriveSelectedStateUniqueness =>
      [journalPage "B865" "use the additive-constant exception"
        .reconstructedStep]
  | .realizeRestrictedDetermination =>
      [journalPage "B865"
        "retain the fixed-particle-number ground-state witness when promoting uniqueness to density determination"
        .reconstructedStep]
  | .stateVariationalSetup =>
      [journalPage "B865" "fix potential and particle number"
        .reconstructedStep]
  | .stateVariationalGroundStateEnergyEquation =>
      [journalPage "B865"
        "identify the correct density-functional value with E"
        .reconstructedStep]
  | .stateDensityToUniversalBridge =>
      [journalPage "B865"
        "since the ground state is a functional of density, so are kinetic and interaction energies"
        .normalizedStatement]
  | .constructUniversalFunctional =>
      [journalPage "B865"
        "define F[n] as the fixed kinetic-plus-Coulomb expectation, with external-potential dependence entering only through the selected ground state"
        .reconstructedStep]
  | .invokeWavefunctionVariationalPrinciple =>
      [journalPage "B865" "invoke equation (12)" .reconstructedStep]
  | .deriveDensityMinimum =>
      [journalPage "B865"
        "derive the attained ground-energy value and quantified minimum property of equation (10)"
        .reconstructedStep]
  | .recordRepresentabilityScope =>
      [journalPage "B865, footnote 12"
        "retain arbitrary positive-density representability as unresolved"
        .reconstructedStep]
  | .recordFirstOrderRepresentability =>
      [journalPage "B865, footnote 12"
        "retain the first-order uniform-perturbation realization result"
        .reconstructedStep]
  | .recordGenericRepresentabilityExpectation =>
      [journalPage "B865, footnote 12"
        "retain the nonpathological generic representability statement as belief"
        .reconstructedStep]
  | .separateHartreeTerm =>
      [journalPage "B865-B866" "define G[n] by equation (14)"
        .reconstructedStep]
  | .deriveDecomposedEnergy =>
      [journalPage "B866" "substitute into equation (15)"
        .reconstructedStep]
  | .stateNearlyUniformSetup =>
      [journalPage "B866" "impose equations (21)-(23)"
        .reconstructedStep]
  | .stateNearlyUniformCalculation =>
      [journalPage "B866-B867" "compare perturbative energy expressions"
        .reconstructedStep]
  | .deriveNearlyUniformExpansion =>
      [journalPage "B866" "obtain equations (24)-(26)"
        .reconstructedStep]
  | .derivePolarizabilityKernel =>
      [journalPage "B867" "obtain equation (35)" .reconstructedStep]
  | .stateDielectricDefinition =>
      [journalPage "B867" "define epsilon by equation (36)"
        .reconstructedStep]
  | .deriveDielectricKernel =>
      [journalPage "B867"
        "rewrite equation (35) through equation (36) to obtain equation (37)"
        .reconstructedStep]
  | .stateResponseAsymptotics =>
      [journalPage "B867" "state equations (38)-(40)"
        .directStatement]
  | .deriveResponseNonanalyticity =>
      [journalPage "B867"
        "derive nonanalyticity from the equation-(39) derivative divergence using continuity of the derivative of an analytic function"
        .reconstructedStep]
  | .stateKernelAsymptoticCalculation =>
      [journalPage "B867"
        "compare equation (35) with equations (38)-(40)"
        .reconstructedStep]
  | .deriveKernelAsymptotics =>
      [journalPage "B867" "obtain equations (44)-(46)"
        .reconstructedStep]
  | .statePositionGradientCalculation =>
      [journalPage "B867"
        "take the power-series kernel to position space"
        .reconstructedStep]
  | .derivePositionKernelFormula =>
      [journalPage "B867" "obtain equation (47)"
        .reconstructedStep]
  | .deriveNearGradientFunctionalFormula =>
      [journalPage "B867" "obtain equation (48)"
        .reconstructedStep]
  | .stateFriedelCalculation =>
      [journalPage "B867" "take the kernel asymptotics"
        .reconstructedStep]
  | .deriveKernelNonanalyticity =>
      [journalPage "B867" "derive kernel nonanalyticity from the actual equation-(45) derivative divergence"
        .reconstructedStep]
  | .deriveFriedelTail =>
      [journalPage "B867" "obtain equation (49)" .reconstructedStep]
  | .chooseFiniteGradientApproximation =>
      [journalPage "B867" "truncate the power series" .reconstructedStep]
  | .stateFiniteGradientAnalyticity =>
      [journalPage "B867" "identify finite gradient terms with a polynomial in q^2, then derive analyticity"
        .reconstructedStep]
  | .stateAnalyticFriedelObstruction =>
      [journalPage "B867" "compare analytic series with q=2kF singularity"
        .reconstructedStep]
  | .excludeFriedelCapture =>
      [journalPage "B867" "exclude Friedel and shell oscillations"
        .reconstructedStep]
  | .stateSlowlyVaryingSetup =>
      [journalPage "B868" "impose equations (59)-(60)"
        .reconstructedStep]
  | .assumeGradientExpansion =>
      [journalPage "B868" "make the basic unproved assumption"
        .reconstructedStep]
  | .imposeRotationalInvariance =>
      [journalPage "B868" "restrict scalar gradient terms"
        .reconstructedStep]
  | .quotientByDivergences =>
      [journalPage "B868-B869" "remove arbitrary divergences"
        .reconstructedStep]
  | .stateSlowlyVaryingCalculation =>
      [journalPage "B868-B869" "reduce to equation (63)"
        .reconstructedStep]
  | .deriveSlowlyVaryingFormula =>
      [journalPage "B868"
        "retain equation (63)'s divergence-reduced local gradient formula"
        .reconstructedStep]
  | .deriveSlowlyVaryingExpansion =>
      [journalPage "B869" "state the gradient expansion"
        .reconstructedStep]
  | .stateUniformResponseInputs =>
      [journalPage "B869" "introduce response functions (65)-(66)"
        .reconstructedStep]
  | .stateGradientValidityInputs =>
      [journalPage "B869-B870" "retain conditions (81)-(82)"
        .reconstructedStep]
  | .stateResponseMatchingCalculation =>
      [journalPage "B869" "match equations (67)-(80)"
        .reconstructedStep]
  | .deriveResponseDeterminedCoefficients =>
      [journalPage "B869" "identify all gradient coefficients"
        .reconstructedStep]
  | .recordFiniteScaleNonconvergence =>
      [journalPage "B868" "record failure of strict convergence at finite r0"
        .reconstructedStep]
  | .stateAsymptoticExpectation =>
      [journalPage "B868" "record expected asymptotic usefulness"
        .reconstructedStep]
  | .inferAsymptoticUsefulness =>
      [journalPage "B868" "scope expectation to large r0"
        .reconstructedStep]
  | .introducePartialSummation =>
      [journalPage "B870" "introduce equation (83)" .reconstructedStep]
  | .statePartialSummationCalculation =>
      [journalPage "B870" "sum the response-determined subseries"
        .reconstructedStep]
  | .derivePartialSummationKernelFormula =>
      [journalPage "B870"
        "retain equation (84)'s local-density dielectric Fourier kernel"
        .reconstructedStep]
  | .derivePartialSummationFormula =>
      [journalPage "B870"
        "retain equation (83)'s local symmetric half-displacement formula"
        .reconstructedStep]
  | .deriveTwoLimitExactness =>
      [journalPage "B870" "compare with Parts II and III"
        .reconstructedStep]
  | .stateAtomicPredictionCalculation =>
      [journalPage "B870" "apply the proposed form to atoms"
        .reconstructedStep]
  | .deriveAtomicPredictions =>
      [journalPage "B870" "infer the two stated atomic features"
        .reconstructedStep]
  | .recordUntestedActualSystems =>
      [journalPage "B870-B871" "retain the untested-status qualification"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | densityDetermination
  | densityVariational
  | representabilityScope
  | nearlyUniform
  | finiteGradientLimitation
  | slowlyVarying
  | partialSummation
deriving DecidableEq, Repr

inductive RouteKind where
  | exactGroundStateTheorem
  | exactVariationalTheorem
  | qualifiedRepresentabilityScope
  | controlledResponseExpansion
  | approximationObstruction
  | assumedAsymptoticExpansion
  | proposedInterpolation
deriving DecidableEq, Repr

def densityDeterminationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityDetermination
    kind := .exactGroundStateTheorem
    dependsOn := []
    steps :=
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
    outputs :=
      [.potentialUniqueness, .selectedStateUniqueness,
        .genericRestrictedDetermination] }

def densityVariationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .densityVariational
    kind := .exactVariationalTheorem
    dependsOn := [.densityDetermination]
    steps :=
      [.stateVariationalSetup,
        .stateVariationalGroundStateEnergyEquation,
        .stateDensityToUniversalBridge,
        .constructUniversalFunctional,
        .invokeWavefunctionVariationalPrinciple,
        .deriveDensityMinimum, .separateHartreeTerm,
        .deriveDecomposedEnergy]
    outputs := [.densityMinimum, .decomposedEnergy] }

def representabilityScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .representabilityScope
    kind := .qualifiedRepresentabilityScope
    dependsOn := []
    steps :=
      [.recordRepresentabilityScope, .recordFirstOrderRepresentability,
        .recordGenericRepresentabilityExpectation]
    outputs :=
      [.representabilityScope, .firstOrderRepresentability,
        .genericRepresentabilityExpectation] }

def nearlyUniformRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nearlyUniform
    kind := .controlledResponseExpansion
    dependsOn := []
    steps :=
      [.stateNearlyUniformSetup, .stateNearlyUniformCalculation,
        .deriveNearlyUniformExpansion, .derivePolarizabilityKernel,
        .stateDielectricDefinition, .deriveDielectricKernel,
        .stateResponseAsymptotics, .deriveResponseNonanalyticity,
        .stateKernelAsymptoticCalculation, .deriveKernelAsymptotics,
        .statePositionGradientCalculation, .derivePositionKernelFormula,
        .deriveNearGradientFunctionalFormula,
        .stateFriedelCalculation,
        .deriveKernelNonanalyticity, .deriveFriedelTail]
    outputs :=
      [.nearExpansion, .polarizabilityKernel, .dielectricKernel,
        .responseAsymptotics, .kernelAsymptotics,
        .positionKernelFormula, .nearGradientFunctionalFormula,
        .kernelNonanalyticity, .friedelTail] }

def finiteGradientLimitationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteGradientLimitation
    kind := .approximationObstruction
    dependsOn := [.nearlyUniform]
    steps :=
      [.chooseFiniteGradientApproximation,
        .stateFiniteGradientAnalyticity,
        .stateAnalyticFriedelObstruction,
        .excludeFriedelCapture]
    outputs := [.gradientFailure] }

def slowlyVaryingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .slowlyVarying
    kind := .assumedAsymptoticExpansion
    dependsOn := []
    steps :=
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
    outputs :=
      [.slowFormula, .slowExpansion, .responseDeterminedCoefficients,
        .finiteScaleNonconvergence, .asymptoticUsefulness] }

def partialSummationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .partialSummation
    kind := .proposedInterpolation
    dependsOn := [.nearlyUniform, .slowlyVarying]
    steps :=
      [.introducePartialSummation,
        .statePartialSummationCalculation,
        .derivePartialSummationKernelFormula,
        .derivePartialSummationFormula,
        .deriveTwoLimitExactness,
        .stateAtomicPredictionCalculation,
        .deriveAtomicPredictions,
        .recordUntestedActualSystems]
    outputs :=
      [.partialKernelFormula, .partialFormula, .twoLimitExactness,
        .atomicPredictions,
        .untestedActualSystems] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [densityDeterminationRoute, densityVariationalRoute,
    representabilityScopeRoute,
    nearlyUniformRoute, finiteGradientLimitationRoute,
    slowlyVaryingRoute, partialSummationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Hohenberg and Kohn's inhomogeneous electron gas (1964)"
    sources :=
      [originalPaper "complete original article, pp. B864-B871"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .densityMinimum }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    densityDeterminationRoute.dependsOn = [] ∧
      densityVariationalRoute.dependsOn = [.densityDetermination] ∧
      representabilityScopeRoute.dependsOn = [] ∧
      nearlyUniformRoute.dependsOn = [] ∧
      finiteGradientLimitationRoute.dependsOn = [.nearlyUniform] ∧
      slowlyVaryingRoute.dependsOn = [] ∧
      partialSummationRoute.dependsOn = [.nearlyUniform, .slowlyVarying] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds densityDeterminationRoute = [] ∧
      routedArgument.routeDependencyIds densityVariationalRoute =
        [.densityDetermination] ∧
      routedArgument.routeDependencyIds representabilityScopeRoute = [] ∧
      routedArgument.routeDependencyIds nearlyUniformRoute = [] ∧
      routedArgument.routeDependencyIds finiteGradientLimitationRoute =
        [.nearlyUniform] ∧
      routedArgument.routeDependencyIds slowlyVaryingRoute = [] ∧
      routedArgument.routeDependencyIds partialSummationRoute =
        [.nearlyUniform, .slowlyVarying] := by
  native_decide

-- The universally quantified laws and implication-valued calculations are
-- source contracts. Later steps apply them to the selected density, state,
-- potential, or approximation instead of pretending the contracts were
-- already evaluated results.
theorem exact_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateGroundStateEnergyEquation =
        some ([], .groundEnergyEquation) ∧
      argument.stepRule? .invokeStrictVariationalPrinciple =
        some ([], .strictVariationalPrinciple) ∧
      argument.stepRule? .definePotentialDifferenceEquation =
        some ([], .potentialDifferenceEquation) ∧
      argument.stepRule? .deriveDistinctStatesForNonconstantPotentials =
        some ([], .nonconstantDistinctStates) ∧
      argument.stepRule? .stateConstantShiftGroundStateTransport =
        some ([], .constantShiftTransport) ∧
      argument.stepRule? .invokeNondegenerateGroundStateUniqueness =
        some ([], .nondegenerateUniqueness) ∧
      argument.stepRule? .stateDensityToUniversalBridge =
        some ([], .densityToUniversalBridge) ∧
      argument.stepRule? .invokeWavefunctionVariationalPrinciple =
        some ([], .wavefunctionVariational) ∧
      argument.stepRule? .separateHartreeTerm =
        some ([], .hartreeDecomposition) := by
  native_decide

theorem response_and_gradient_source_contracts_are_independent_hypotheses :
      argument.stepRule? .stateNearlyUniformCalculation =
        some ([], .nearCalculation) ∧
      argument.stepRule? .stateResponseAsymptotics =
        some ([], .responseAsymptotics) ∧
      argument.stepRule? .stateKernelAsymptoticCalculation =
        some ([], .kernelAsymptoticCalculation) ∧
      argument.stepRule? .statePositionGradientCalculation =
        some ([], .positionGradientCalculation) ∧
      argument.stepRule? .stateFriedelCalculation =
        some ([], .friedelCalculation) ∧
      argument.stepRule? .stateFiniteGradientAnalyticity =
        some ([], .gradientAnalyticity) ∧
      argument.stepRule? .stateAnalyticFriedelObstruction =
        some ([], .friedelObstruction) ∧
      argument.stepRule? .stateSlowlyVaryingCalculation =
        some ([], .slowCalculation) ∧
      argument.stepRule? .stateResponseMatchingCalculation =
        some ([], .responseMatching) ∧
      argument.stepRule? .stateAsymptoticExpectation =
        some ([], .asymptoticExpectation) := by
  native_decide

theorem exact_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateDensitySetup = some ([], .densitySetup) ∧
      argument.stepRule? .stateVariationalSetup =
        some ([], .variationalSetup) ∧
      argument.stepRule? .stateVariationalGroundStateEnergyEquation =
        some ([], .variationalGroundEnergyEquation) ∧
      argument.stepRule? .recordRepresentabilityScope =
        some ([], .representabilityScope) ∧
      argument.stepRule? .recordFirstOrderRepresentability =
        some ([], .firstOrderRepresentability) ∧
      argument.stepRule? .recordGenericRepresentabilityExpectation =
        some ([], .genericRepresentabilityExpectation) := by
  native_decide

theorem approximation_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateNearlyUniformSetup =
        some ([], .nearSetup) ∧
      argument.stepRule? .chooseFiniteGradientApproximation =
        some ([], .finiteGradient) ∧
      argument.stepRule? .stateSlowlyVaryingSetup =
        some ([], .slowSetup) ∧
      argument.stepRule? .assumeGradientExpansion =
        some ([], .gradientAssumption) ∧
      argument.stepRule? .imposeRotationalInvariance =
        some ([], .rotationalReduction) ∧
      argument.stepRule? .quotientByDivergences =
        some ([], .divergenceReduction) ∧
      argument.stepRule? .stateUniformResponseInputs =
        some ([], .responseInputs) ∧
      argument.stepRule? .stateGradientValidityInputs =
        some ([], .validityInputs) ∧
      argument.stepRule? .recordFiniteScaleNonconvergence =
        some ([], .finiteScaleNonconvergence) := by
  native_decide

theorem partial_summation_source_inputs_are_independent_hypotheses :
    argument.stepRule? .introducePartialSummation =
        some ([], .partialSetup) ∧
      argument.stepRule? .statePartialSummationCalculation =
        some ([], .partialCalculation) ∧
      argument.stepRule? .stateAtomicPredictionCalculation =
        some ([], .atomicCalculation) ∧
      argument.stepRule? .recordUntestedActualSystems =
        some ([], .untestedActualSystems) := by
  native_decide

theorem exact_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveStrictVariationalInequalities =
        some ([.densitySetup, .groundEnergyEquation,
          .strictVariationalPrinciple, .potentialDifferenceEquation,
          .nonconstantDistinctStates], .strictInequalities) ∧
      argument.stepRule? .derivePotentialDifferenceAntisymmetry =
        some ([.potentialDifferenceEquation], .differenceAntisymmetry) ∧
      argument.stepRule? .derivePotentialUniqueness =
        some ([.densitySetup, .strictInequalities, .differenceAntisymmetry],
          .potentialUniqueness) ∧
      argument.stepRule? .deriveSelectedStateUniqueness =
        some ([.densitySetup, .potentialUniqueness, .constantShiftTransport,
          .nondegenerateUniqueness], .selectedStateUniqueness) ∧
      argument.stepRule? .realizeRestrictedDetermination =
        some ([.densitySetup, .groundEnergyEquation,
          .strictVariationalPrinciple, .potentialDifferenceEquation,
          .nonconstantDistinctStates, .constantShiftTransport,
          .nondegenerateUniqueness], .genericRestrictedDetermination) ∧
      argument.stepRule? .constructUniversalFunctional =
        some ([.genericRestrictedDetermination, .densityToUniversalBridge],
          .universalConstruction) ∧
      argument.stepRule? .deriveDensityMinimum =
        some ([.variationalSetup, .variationalGroundEnergyEquation,
          .universalConstruction, .wavefunctionVariational],
          .densityMinimum) ∧
      argument.stepRule? .deriveDecomposedEnergy =
        some ([.hartreeDecomposition], .decomposedEnergy) := by
  native_decide

def response_result_step_rules_apply_selected_inputs_and_contracts : Prop :=
  argument.stepRule? .deriveNearlyUniformExpansion =
      some ([.nearSetup, .nearCalculation], .nearExpansion) ∧
    argument.stepRule? .derivePolarizabilityKernel =
      some ([.nearSetup, .nearCalculation], .polarizabilityKernel) ∧
    argument.stepRule? .stateDielectricDefinition =
      some ([], .dielectricDefinition) ∧
    argument.stepRule? .deriveDielectricKernel =
      some ([.polarizabilityKernel, .dielectricDefinition],
        .dielectricKernel) ∧
    argument.stepRule? .stateResponseAsymptotics =
      some ([], .responseAsymptotics) ∧
    argument.stepRule? .deriveResponseNonanalyticity =
      some ([.responseAsymptotics], .responseNonanalyticity) ∧
    argument.stepRule? .deriveKernelAsymptotics =
      some ([.polarizabilityKernel, .responseAsymptotics,
        .kernelAsymptoticCalculation], .kernelAsymptotics) ∧
    argument.stepRule? .derivePositionKernelFormula =
      some ([.kernelAsymptotics, .positionGradientCalculation],
        .positionKernelFormula) ∧
    argument.stepRule? .deriveNearGradientFunctionalFormula =
      some ([.kernelAsymptotics, .positionGradientCalculation],
        .nearGradientFunctionalFormula) ∧
    argument.stepRule? .deriveKernelNonanalyticity =
      some ([.kernelAsymptotics], .kernelNonanalyticity) ∧
    argument.stepRule? .deriveFriedelTail =
      some ([.polarizabilityKernel, .responseNonanalyticity,
        .kernelAsymptotics, .friedelCalculation], .friedelTail)

def gradient_result_step_rules_apply_selected_inputs_and_contracts : Prop :=
  argument.stepRule? .excludeFriedelCapture =
      some ([.kernelNonanalyticity, .friedelTail, .finiteGradient,
        .gradientAnalyticity, .friedelObstruction], .gradientFailure) ∧
    argument.stepRule? .deriveSlowlyVaryingFormula =
      some ([.slowSetup, .gradientAssumption, .rotationalReduction,
        .divergenceReduction, .slowCalculation], .slowFormula) ∧
    argument.stepRule? .deriveSlowlyVaryingExpansion =
      some ([.slowSetup, .gradientAssumption, .rotationalReduction,
        .divergenceReduction, .slowCalculation, .slowFormula],
        .slowExpansion) ∧
    argument.stepRule? .deriveResponseDeterminedCoefficients =
      some ([.slowExpansion, .responseInputs, .validityInputs,
        .responseMatching], .responseDeterminedCoefficients) ∧
    argument.stepRule? .inferAsymptoticUsefulness =
      some ([.slowSetup, .gradientAssumption, .validityInputs,
        .asymptoticExpectation], .asymptoticUsefulness)

private theorem response_result_step_rules_apply_selected_inputs_and_contracts_hold :
    response_result_step_rules_apply_selected_inputs_and_contracts := by
  unfold response_result_step_rules_apply_selected_inputs_and_contracts
  native_decide

private theorem gradient_result_step_rules_apply_selected_inputs_and_contracts_hold :
    gradient_result_step_rules_apply_selected_inputs_and_contracts := by
  unfold gradient_result_step_rules_apply_selected_inputs_and_contracts
  native_decide

theorem response_and_gradient_result_steps_apply_selected_inputs_and_contracts :
    response_result_step_rules_apply_selected_inputs_and_contracts ∧
      gradient_result_step_rules_apply_selected_inputs_and_contracts := by
  exact
    ⟨response_result_step_rules_apply_selected_inputs_and_contracts_hold,
      gradient_result_step_rules_apply_selected_inputs_and_contracts_hold⟩

theorem partial_summation_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePartialSummationKernelFormula =
        some ([.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation], .partialKernelFormula) ∧
      argument.stepRule? .derivePartialSummationFormula =
        some ([.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation], .partialFormula) ∧
      argument.stepRule? .deriveTwoLimitExactness =
        some ([.partialSetup, .nearExpansion, .slowExpansion,
          .partialCalculation, .partialKernelFormula, .partialFormula],
          .twoLimitExactness) ∧
      argument.stepRule? .deriveAtomicPredictions =
        some ([.partialSetup, .atomicCalculation], .atomicPredictions) := by
  native_decide

def dependent_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .constructUniversalFunctional =
      some ([.genericRestrictedDetermination, .densityToUniversalBridge],
        .universalConstruction) ∧
    argument.stepRule? .deriveDensityMinimum =
      some ([.variationalSetup, .variationalGroundEnergyEquation,
        .universalConstruction, .wavefunctionVariational],
        .densityMinimum) ∧
    argument.stepRule? .excludeFriedelCapture =
      some ([.kernelNonanalyticity, .friedelTail, .finiteGradient,
        .gradientAnalyticity, .friedelObstruction], .gradientFailure) ∧
    argument.stepRule? .deriveTwoLimitExactness =
      some ([.partialSetup, .nearExpansion, .slowExpansion,
        .partialCalculation, .partialKernelFormula, .partialFormula],
        .twoLimitExactness)

private theorem dependent_steps_name_inherited_outputs_hold :
    dependent_step_rules_name_inherited_outputs := by
  unfold dependent_step_rules_name_inherited_outputs
  native_decide

theorem dependent_steps_name_inherited_outputs :
    dependent_step_rules_name_inherited_outputs := by
  exact dependent_steps_name_inherited_outputs_hold

def density_variational_route_consumes_certified_determination_property : Prop :=
  densityVariationalRoute.dependsOn = [.densityDetermination] ∧
    argument.stepRule? .stateDensityToUniversalBridge =
      some ([], .densityToUniversalBridge) ∧
    argument.stepRule? .constructUniversalFunctional =
      some ([.genericRestrictedDetermination, .densityToUniversalBridge],
        .universalConstruction) ∧
    argument.ClaimReliesOnStep
      .universalConstruction .realizeRestrictedDetermination ∧
    argument.ClaimReliesOnStep
      .densityMinimum .realizeRestrictedDetermination

def downstream_approximation_routes_consume_certified_outputs : Prop :=
  argument.ClaimReliesOnStep
      .gradientFailure .deriveKernelNonanalyticity ∧
    argument.ClaimReliesOnStep
      .gradientFailure .deriveFriedelTail ∧
    argument.ClaimReliesOnStep
      .twoLimitExactness .deriveNearlyUniformExpansion ∧
    argument.ClaimReliesOnStep
      .twoLimitExactness .deriveSlowlyVaryingFormula ∧
    argument.ClaimReliesOnStep
      .twoLimitExactness .deriveSlowlyVaryingExpansion ∧
    argument.ClaimReliesOnStep
      .twoLimitExactness .derivePartialSummationKernelFormula ∧
    argument.ClaimReliesOnStep
      .twoLimitExactness .derivePartialSummationFormula

private theorem density_variational_route_consumes_certified_determination_hold :
    density_variational_route_consumes_certified_determination_property := by
  unfold density_variational_route_consumes_certified_determination_property
  native_decide

private theorem downstream_approximation_routes_consume_certified_outputs_hold :
    downstream_approximation_routes_consume_certified_outputs := by
  unfold downstream_approximation_routes_consume_certified_outputs
  native_decide

theorem density_variational_route_consumes_certified_determination :
    density_variational_route_consumes_certified_determination_property := by
  exact density_variational_route_consumes_certified_determination_hold

theorem dependent_routes_consume_certified_predecessor_outputs :
    density_variational_route_consumes_certified_determination_property ∧
      downstream_approximation_routes_consume_certified_outputs := by
  exact
    ⟨density_variational_route_consumes_certified_determination_hold,
      downstream_approximation_routes_consume_certified_outputs_hold⟩

theorem density_minimum_retains_representability_and_variational_inputs :
    argument.ClaimReliesOnJustification
        .densityMinimum .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .densityMinimum .importedResult := by
  decide

theorem density_minimum_depends_on_local_ground_energy_identification :
    argument.ClaimReliesOnStep
      .densityMinimum .stateVariationalGroundStateEnergyEquation := by
  decide

theorem representability_scope_retains_open_obligation_status :
    argument.ClaimReliesOnJustification
      .representabilityScope .openObligation := by
  decide

theorem representability_scope_retains_local_result_and_expected_global_scope :
    argument.ClaimReliesOnJustification
        .firstOrderRepresentability .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .genericRepresentabilityExpectation .authorExpectation := by
  decide

theorem density_minimum_is_independent_of_representability_scope :
    argument.ClaimIndependentOfStep
        .densityMinimum .recordRepresentabilityScope ∧
      argument.ClaimIndependentOfStep
        .densityMinimum .recordFirstOrderRepresentability ∧
      argument.ClaimIndependentOfStep
        .densityMinimum .recordGenericRepresentabilityExpectation := by
  decide

theorem density_determination_does_not_hide_deferred_calculation :
    argument.ClaimIndependentOfJustification
        .potentialUniqueness .deferredCalculation ∧
      argument.ClaimIndependentOfJustification
        .selectedStateUniqueness .deferredCalculation ∧
      argument.ClaimIndependentOfJustification
        .genericRestrictedDetermination .deferredCalculation := by
  decide

theorem dielectric_rewrite_depends_on_equations_35_and_36 :
    argument.stepRule? .stateDielectricDefinition =
        some ([], .dielectricDefinition) ∧
      argument.stepRule? .deriveDielectricKernel =
        some ([.polarizabilityKernel, .dielectricDefinition],
          .dielectricKernel) ∧
      argument.ClaimReliesOnStep
        .dielectricKernel .derivePolarizabilityKernel ∧
      argument.ClaimReliesOnStep
        .dielectricKernel .stateDielectricDefinition := by
  decide

theorem response_asymptotic_chain_depends_on_equations_38_to_46 :
    argument.stepRule? .stateResponseAsymptotics =
        some ([], .responseAsymptotics) ∧
      argument.stepRule? .deriveResponseNonanalyticity =
        some ([.responseAsymptotics], .responseNonanalyticity) ∧
      argument.stepRule? .deriveKernelAsymptotics =
        some ([.polarizabilityKernel, .responseAsymptotics,
          .kernelAsymptoticCalculation], .kernelAsymptotics) ∧
      argument.ClaimReliesOnStep
        .kernelNonanalyticity .deriveKernelAsymptotics ∧
      argument.ClaimReliesOnStep
        .friedelTail .deriveKernelAsymptotics := by
  decide

theorem position_space_gradient_formulas_depend_on_equations_44_to_46 :
    argument.stepRule? .statePositionGradientCalculation =
        some ([], .positionGradientCalculation) ∧
      argument.stepRule? .derivePositionKernelFormula =
        some ([.kernelAsymptotics, .positionGradientCalculation],
          .positionKernelFormula) ∧
      argument.stepRule? .deriveNearGradientFunctionalFormula =
        some ([.kernelAsymptotics, .positionGradientCalculation],
          .nearGradientFunctionalFormula) ∧
      argument.ClaimReliesOnStep
        .positionKernelFormula .deriveKernelAsymptotics ∧
      argument.ClaimReliesOnStep
        .nearGradientFunctionalFormula .deriveKernelAsymptotics := by
  decide

theorem gradient_results_retain_unproved_expansion_assumption :
    argument.ClaimReliesOnJustification
        .slowExpansion .openObligation ∧
      argument.ClaimReliesOnJustification
        .responseDeterminedCoefficients .openObligation := by
  decide

theorem asymptotic_usefulness_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .asymptoticUsefulness .authorExpectation := by
  decide

theorem finite_scale_nonconvergence_is_not_an_author_expectation :
    argument.ClaimReliesOnJustification
        .finiteScaleNonconvergence .paperDerivation ∧
      argument.ClaimIndependentOfJustification
        .finiteScaleNonconvergence .authorExpectation := by
  decide

theorem finite_gradient_failure_depends_on_full_friedel_structure :
    argument.ClaimReliesOnStep
        .gradientFailure .deriveKernelNonanalyticity ∧
      argument.ClaimReliesOnStep
        .gradientFailure .deriveFriedelTail := by
  decide

theorem partial_summation_retains_untested_status :
    argument.ClaimReliesOnJustification
      .untestedActualSystems .openObligation := by
  decide

end PhysicsLogic.Papers.HohenbergKohn1964
