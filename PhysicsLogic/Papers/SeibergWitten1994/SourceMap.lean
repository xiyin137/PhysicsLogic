import PhysicsLogic.Logic.Route

/-!
# Seiberg-Witten 1994 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The proposition-valued physics is in
`PhysicsLogic.Papers.SeibergWitten1994`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Logic

inductive Atom where
  | theoryScope
  | asymptoticFreedomCalculation
  | asymptoticFreedom
  | quantumZ2Calculation
  | quantumZ2Symmetry
  | electricMetricObstructionCalculation
  | electricMetricObstruction
  | electromagneticChargeDictionary
  | quantumCentralChargeFormula
  | bpsMassPrinciple
  | minimalSingularityAssumption
  | masslessMonopoleDyonAssumption
  | monopolePointElectricPeriodNonzero
  | noMasslessSelectedElectron
  | originalElectricPhotonObstructionPrinciple
  | originalElectricPhotonObstruction
  | vanishingPeriodConclusion
  | mutualLocalityRequiredForCommonDescription
  | localDescriptionObstruction
  | infinityWittenEffectCalculation
  | infinityWittenEffectOrigin
  | infinityMonodromyFromAsymptoticFreedom
  | infinityMonodromyCalculation
  | masslessMonopoleMonodromyPrinciple
  | monopoleMonodromyCalculation
  | threeSingularityMonodromyPrinciple
  | threeMonodromyComposition
  | dyonIdentificationPrinciple
  | dyonMonodromyConclusion
  | monopoleDualDescriptionPrinciple
  | infraredFreedomOfMagneticDescription
  | weakMagneticDescription
  | connectedInfraredMonopoleSector
  | ellipticCurveConstructionData
  | ellipticCurveConstruction
  | differentialConstruction
  | periodIdentification
  | ellipticPeriodEvaluationContract
  | periodEvaluation
  | uniquenessUnderReconstructionInputs
  | periodSolutionDeterminesBPSMasses
  | exactLowEnergySolution
  | n1MassDeformation
  | localMonopoleFieldIdentificationPrinciple
  | nontrivialMonopoleDeformationData
  | monopoleNonrenormalizationPrinciple
  | monopoleVacuumEquationCalculation
  | magneticHiggsPrinciple
  | higgsMechanismMassGapPrinciple
  | monopoleConfinementPrinciple
  | pureTheoryN2ChiralAnomalyCalculation
  | massDeformationZ4SelectionCalculation
  | dyonCondensationFromSingularityPrinciple
  | twoSingularitiesGiveTwoVacuaPrinciple
  | chiralBreakingVacuumCountRule
  | n2ChiralAnomalyCalculation
  | massDeformationSelectsExactZ4
  | spontaneousChiralZ4ToZ2
  | localMonopoleMatter
  | localFieldIdentification
  | exactDeformedSuperpotential
  | deformedVacuumEquations
  | monopoleCondensate
  | deformedVacuumAtMonopolePoint
  | magneticHiggsConclusion
  | massGapConclusion
  | electricConfinementConclusion
  | dyonCondensation
  | twoVacuumCalculation
  | chiralBreakingPattern
  | vacuumCountAgreement
  | bpsMassSpectrumJumpingPrinciple
  | spectrumJumpingGlobalObstructionPrinciple
  | realAxisPeriodRealitySetup
  | realAxisPeriodRatioCalculation
  | realAxisPeriodAnalysis
  | realAxisNoJumpCalculation
  | spectrumJumping
  | noGlobalSpectrumInvariance
  | semiclassicalGaugeHiggsStates
  | realAxisAvoidsJumping
  | noJumpBranchContinuity
  | semiclassicalSupport
deriving DecidableEq, Repr

inductive ClaimId where
  | theory
  | asymptoticCalculation
  | asymptotic
  | z2Calculation
  | z2
  | metricCalculation
  | metric
  | charges
  | centralCharge
  | bpsMass
  | minimalSingularities
  | masslessParticles
  | monopolePointScope
  | electronMassExclusion
  | electricPhotonPrinciple
  | electricPhotonObstruction
  | vanishingPeriods
  | localityPrinciple
  | localityObstruction
  | wittenEffectCalculation
  | wittenEffectAtInfinity
  | infinityCalculation
  | infinityMonodromy
  | monopoleCalculation
  | monopoleMonodromy
  | compositionPrinciple
  | monodromyComposition
  | dyonIdentification
  | dyonMonodromy
  | dualityPrinciple
  | infraredFreedomPrinciple
  | weakMagnetic
  | infraredMonopole
  | constructionData
  | curve
  | differential
  | periods
  | periodEvaluationContract
  | periodCalculation
  | uniquenessContract
  | massDictionaryContract
  | exactSolution
  | deformation
  | fieldIdentificationPrinciple
  | nontrivialDeformation
  | nonrenormalizationPrinciple
  | vacuumCalculation
  | magneticHiggsPrinciple
  | massGapPrinciple
  | confinementPrinciple
  | n2ChiralAnomalyContract
  | massDeformationZ4Contract
  | dyonCondensationPrinciple
  | vacuumCountPrinciple
  | chiralCountingPrinciple
  | n2ChiralAnomaly
  | massDeformedZ4
  | spontaneousChiralBreaking
  | monopoleMatter
  | localIdentification
  | exactSuperpotential
  | vacuumEquations
  | monopoleCondensation
  | vacuumAtMonopolePoint
  | magneticHiggs
  | massGap
  | confinement
  | dyonCondensation
  | twoVacua
  | chiralBreaking
  | vacuumAgreement
  | spectrumJumpingPrinciple
  | spectrumInvarianceObstructionPrinciple
  | realAxisSetup
  | periodRatioCalculation
  | realAxisAnalysis
  | noJumpCalculation
  | canJump
  | notGloballyInvariant
  | semiclassicalStates
  | realAxisNoJump
  | branchContinuity
  | semiclassicalOrigin
deriving DecidableEq, Repr

inductive StepId where
  | specifyTheory
  | supplyAsymptoticCalculation
  | establishAsymptoticFreedom
  | supplyZ2Calculation
  | stateQuantumZ2
  | supplyMetricCalculation
  | deriveMetricObstruction
  | defineCharges
  | importCentralCharge
  | importBPSMass
  | assumeMinimalSingularities
  | assumeMasslessParticles
  | retainMonopolePointScope
  | excludeMasslessSelectedElectron
  | supplyElectricPhotonPrinciple
  | excludeOriginalElectricPhoton
  | deriveVanishingPeriods
  | supplyLocalityPrinciple
  | deriveLocalityObstruction
  | supplyWittenEffectCalculation
  | calculateInfinityWittenEffect
  | supplyInfinityCalculation
  | calculateInfinityMonodromy
  | supplyMonopoleCalculation
  | calculateMonopoleMonodromy
  | supplyCompositionPrinciple
  | composeMonodromies
  | supplyDyonIdentification
  | deriveDyonMonodromy
  | supplyDualityPrinciple
  | supplyInfraredFreedomPrinciple
  | passToMagneticDescription
  | assembleInfraredMonopole
  | supplyConstructionData
  | constructCurve
  | selectDifferential
  | identifyPeriods
  | supplyPeriodEvaluation
  | evaluatePeriods
  | supplyUniqueness
  | supplyMassDictionary
  | concludeExactSolution
  | addMassDeformation
  | supplyFieldIdentification
  | supplyNontrivialDeformation
  | supplyNonrenormalization
  | supplyVacuumCalculation
  | supplyMagneticHiggsPrinciple
  | supplyMassGapPrinciple
  | supplyConfinementPrinciple
  | supplyN2ChiralAnomalyCalculation
  | supplyMassDeformationZ4Calculation
  | supplyDyonCondensationPrinciple
  | supplyVacuumCountPrinciple
  | supplyChiralCountingPrinciple
  | calculateN2ChiralAnomaly
  | restrictMassDeformedChiralSymmetry
  | stateSpontaneousChiralBreaking
  | identifyMonopoleMatter
  | identifyLocalFields
  | fixSuperpotential
  | solveVacuumEquations
  | deriveCondensate
  | locateCondensateAtMonopolePoint
  | applyMagneticHiggs
  | deriveMassGap
  | inferConfinement
  | deriveDyonCondensation
  | countVacua
  | matchChiralBreaking
  | compareVacuumRoutes
  | supplySpectrumJumpingPrinciple
  | allowSpectrumJumping
  | supplySpectrumInvarianceObstruction
  | rejectGlobalInvariance
  | supplySemiclassicalStates
  | supplyRealAxisSetup
  | supplyPeriodRatioCalculation
  | deriveRealAxisAnalysis
  | supplyNoJumpCalculation
  | calculateRealAxisNoJump
  | stateBranchContinuity
  | connectSemiclassicalStates
deriving DecidableEq, Repr

inductive RouteId where
  | localDualityAndBPS
  | singularityReconstruction
  | exactSolution
  | confinement
  | vacuumMatching
  | spectrumCaveat
deriving DecidableEq, Repr

inductive RouteKind where
  | localEffectiveDescription
  | hypothesisDrivenReconstruction
  | exactPeriodSolution
  | deformationAndConfinement
  | symmetryAndVacuumCheck
  | spectrumScope
deriving DecidableEq, Repr

def originalPaper
    (sectionName locator : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. Seiberg and E. Witten, Electric-Magnetic Duality, Monopole Condensation, And Confinement In N=2 Supersymmetric Yang-Mills Theory, hep-th/9407087v1 (1994)"
    locator := sectionName ++ ": " ++ locator
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .theory .theoryScope .setupPremise
      (originalPaper "§2, Classical theory"
        "pure four-dimensional N=2 SU(2) Yang-Mills theory and its Coulomb branch"),
    paperClaim .asymptoticCalculation .asymptoticFreedomCalculation
      .intermediate
      (originalPaper "§2 and §5"
        "the one-loop beta-function calculation applies to the selected pure theory"),
    paperClaim .asymptotic .asymptoticFreedom .setupPremise
      (originalPaper "§2 and §5"
        "one-loop asymptotic freedom fixes the large-u behavior"),
    paperClaim .z2Calculation .quantumZ2Calculation .intermediate
      (originalPaper "§5, Structure of the moduli space"
        "the anomaly analysis applies to the selected pure theory before retaining u -> -u"),
    paperClaim .z2 .quantumZ2Symmetry .setupPremise
      (originalPaper "§5, Structure of the moduli space"
        "the surviving u -> -u symmetry exchanges the finite singularities"),
    paperClaim .metricCalculation
      .electricMetricObstructionCalculation .intermediate
      (originalPaper "§3, Low energy effective action"
        "the global metric argument applies to the selected pure theory"),
    paperClaim .metric .electricMetricObstruction .intermediate
      (originalPaper "§3, Low energy effective action"
        "one electric coordinate cannot give a globally positive harmonic Im tau"),
    paperClaim .charges .electromagneticChargeDictionary .termDefinition
      (originalPaper "§4, Duality and dyon masses"
        "charges are ordered (n_m,n_e), with monopole (1,0), electron (0,1), and the selected dyon (1,-1)"
        .normalizedStatement),
    paperClaim .centralCharge .quantumCentralChargeFormula .intermediate
      (originalPaper "§4, eq. (4.5)"
        "Z = a n_e + a_D n_m"),
    paperClaim .bpsMass .bpsMassPrinciple .intermediate
      (originalPaper "§4, BPS bound"
        "small N=2 multiplets obey M = sqrt(2)|Z|"),

    paperClaim .minimalSingularities .minimalSingularityAssumption
      .setupPremise
      (originalPaper "§5, Interpretation of the singularities"
        "the minimal two-finite-singularity picture is explicitly assumed"),
    paperClaim .masslessParticles .masslessMonopoleDyonAssumption
      .setupPremise
      (originalPaper "§5, Interpretation of the singularities"
        "the finite singularities are assumed to be a massless monopole and dyon"),
    paperClaim .monopolePointScope
      .monopolePointElectricPeriodNonzero .setupPremise
      (originalPaper "§5, Interpretation of the singularities and Effects of a massless monopole"
        "the monopole point has a_D=0 while a is nonzero; otherwise electrically charged particles would also be light and the monopole-only local description would fail"),
    paperClaim .electronMassExclusion .noMasslessSelectedElectron
      .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the nonzero electric period excludes the selected charge-(0,1) BPS state from becoming massless in the monopole patch"
        .reconstructedStep),
    paperClaim .electricPhotonPrinciple
      .originalElectricPhotonObstructionPrinciple .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the massless-monopole input is mapped to original-photon nonlocality by a separate physical principle"),
    paperClaim .electricPhotonObstruction
      .originalElectricPhotonObstruction .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the light monopole is nonlocal with respect to the original photon, so it cannot be an elementary local field in the original electric description"),
    paperClaim .vanishingPeriods .vanishingPeriodConclusion .intermediate
      (originalPaper "§5"
        "the monopole point has a_D=0 and the dyon point has a_D-a=0"
        .reconstructedStep),
    paperClaim .localityPrinciple
      .mutualLocalityRequiredForCommonDescription .intermediate
      (originalPaper "§5"
        "elementary charges in one ordinary local description must be mutually local"),
    paperClaim .localityObstruction .localDescriptionObstruction
      .mainConclusion
      (originalPaper "§5"
        "mutually nonlocal monopole and dyon fields cannot both be elementary in one local Lagrangian"),
    paperClaim .wittenEffectCalculation
      .infinityWittenEffectCalculation .intermediate
      (originalPaper "§5, eqs. (5.4)-(5.5)"
        "the effective-theta circuit and T^-2 relabeling are supplied as a separate calculation"),
    paperClaim .wittenEffectAtInfinity .infinityWittenEffectOrigin
      .intermediate
      (originalPaper "§5, eqs. (5.4)-(5.5)"
        "theta_eff is the low-energy period-ratio coupling, shifts by 4 pi, the magnetic charge label undergoes T^-2, and n_e + theta_eff n_m/(2 pi) is preserved"),
    paperClaim .infinityCalculation
      .infinityMonodromyFromAsymptoticFreedom .intermediate
      (originalPaper "§5, eqs. (5.1)-(5.3)"
        "the one-loop asymptotic monodromy is an explicit deferred calculation"),
    paperClaim .infinityMonodromy .infinityMonodromyCalculation
      .intermediate
      (originalPaper "§5, eqs. (5.1)-(5.3)"
        "one-loop asymptotics give M_infinity = [[-1,2],[0,-1]]"),
    paperClaim .monopoleCalculation
      .masslessMonopoleMonodromyPrinciple .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the light-monopole loop is an explicit deferred calculation"),
    paperClaim .monopoleMonodromy .monopoleMonodromyCalculation
      .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the light-monopole loop gives M_1 = [[1,0],[-2,1]]"),
    paperClaim .compositionPrinciple
      .threeSingularityMonodromyPrinciple .intermediate
      (originalPaper "§5"
        "the punctured-plane loop composition is a separate physical principle"),
    paperClaim .monodromyComposition .threeMonodromyComposition
      .intermediate
      (originalPaper "§5"
        "the three loops obey M_1 M_-1 = M_infinity"),
    paperClaim .dyonIdentification .dyonIdentificationPrinciple
      .intermediate
      (originalPaper "§5, eq. (5.13)"
        "the dyon charge identification is kept separate from solving the matrix equation"),
    paperClaim .dyonMonodromy .dyonMonodromyConclusion .mainConclusion
      (originalPaper "§5, eq. (5.13)"
        "the second matrix is [[-1,2],[-2,3]] and fixes charge (1,-1)"),
    paperClaim .dualityPrinciple .monopoleDualDescriptionPrinciple
      .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the monopole is made elementary only after a separate dual magnetic-description principle"),
    paperClaim .infraredFreedomPrinciple
      .infraredFreedomOfMagneticDescription .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the infrared freedom of the valid magnetic description is a separate physical principle"),
    paperClaim .weakMagnetic .weakMagneticDescription .mainConclusion
      (originalPaper "§5, Effects of a massless monopole"
        "near a_D=0 with a nonzero electric period and no simultaneous selected light electric state, the monopole-only local magnetic QED is infrared free"),
    paperClaim .infraredMonopole .connectedInfraredMonopoleSector
      .mainConclusion
      (originalPaper "§4-§5"
        "one BPS state has charge (1,0), central charge a_D, monopole monodromy, and a weak local magnetic description"
        .reconstructedStep),

    paperClaim .constructionData .ellipticCurveConstructionData
      .intermediate
      (originalPaper "§6, The solution of the model"
        "the curve, finite-point coordinates, differential, holomorphic derivative, and period identification are supplied together as the explicit construction"),
    paperClaim .curve .ellipticCurveConstruction .intermediate
      (originalPaper "§6, The solution of the model"
        "the family is y^2=(x-1)(x+1)(x-u), singular at u=±1"),
    paperClaim .differential .differentialConstruction .intermediate
      (originalPaper "§6"
        "lambda = sqrt(2)/(2pi)(lambda_2-u lambda_1), with holomorphic u derivative"),
    paperClaim .periods .periodIdentification .intermediate
      (originalPaper "§6, period definition"
        "a_D and a are the magnetic and electric cycle integrals of lambda"),
    paperClaim .periodEvaluationContract
      .ellipticPeriodEvaluationContract .intermediate
      (originalPaper "§6, eqs. (6.22)-(6.28)"
        "the contour evaluation, asymptotics, and explicit monopole-point values a_D(1)=0 and a(1)=4/pi are retained as a separate calculation contract"),
    paperClaim .periodCalculation .periodEvaluation .intermediate
      (originalPaper "§6, eqs. (6.22)-(6.28)"
        "contour evaluation gives the monodromies, asymptotics, positive metric, and the selected normalization a_D(1)=0 and a(1)=4/pi"
        .reconstructedStep),
    paperClaim .uniquenessContract
      .uniquenessUnderReconstructionInputs .intermediate
      (originalPaper "§6"
        "uniqueness under the global reconstruction inputs is retained as a separate conditional contract"),
    paperClaim .massDictionaryContract
      .periodSolutionDeterminesBPSMasses .intermediate
      (originalPaper "§4 and §6"
        "the period solution determines exact BPS masses through the separately retained BPS dictionary"),
    paperClaim .exactSolution .exactLowEnergySolution .mainConclusion
      (originalPaper "§6"
        "the period solution is exact and unique conditional on the global singularity assumptions and retains the evaluated monopole-point period a(1)=4/pi"),

    paperClaim .deformation .n1MassDeformation .setupPremise
      (originalPaper "§5, Monopole condensation"
        "add W=m Tr Phi^2, preserving N=1 supersymmetry"),
    paperClaim .fieldIdentificationPrinciple
      .localMonopoleFieldIdentificationPrinciple .intermediate
      (originalPaper "§5, Effects of a massless monopole"
        "the local monopole fields represent the checked infrared BPS state by a separate identification principle"),
    paperClaim .nontrivialDeformation
      .nontrivialMonopoleDeformationData .setupPremise
      (originalPaper "§5, eqs. (5.18)-(5.19)"
        "the selected deformation has nonzero mass and nonzero modulus derivative data"),
    paperClaim .nonrenormalizationPrinciple
      .monopoleNonrenormalizationPrinciple .intermediate
      (originalPaper "§5, eq. (5.17)"
        "holomorphy and nonrenormalization supply the monopole matter and exact superpotential contract"),
    paperClaim .vacuumCalculation
      .monopoleVacuumEquationCalculation .intermediate
      (originalPaper "§5, eqs. (5.18)-(5.19)"
        "retain separately the F-term equations, D-flatness |M|=|M_tilde|, nonzero deformation m, and nonzero modulus derivative before inferring magnetic condensation"),
    paperClaim .magneticHiggsPrinciple .magneticHiggsPrinciple
      .intermediate
      (originalPaper "§5"
        "the charged monopole condensate Higgses the magnetic photon by a separate physical principle"),
    paperClaim .massGapPrinciple .higgsMechanismMassGapPrinciple
      .intermediate
      (originalPaper "§5"
        "the magnetic Higgs mechanism gives a mass gap by a separate physical principle"),
    paperClaim .confinementPrinciple .monopoleConfinementPrinciple
      .intermediate
      (originalPaper "§5"
        "the dual-superconductor confinement inference is retained as a separate physical principle"),
    paperClaim .n2ChiralAnomalyContract
      .pureTheoryN2ChiralAnomalyCalculation .intermediate
      (originalPaper "§2"
        "the microscopic anomaly calculation is retained as a separate contract for the selected pure theory"),
    paperClaim .massDeformationZ4Contract
      .massDeformationZ4SelectionCalculation .intermediate
      (originalPaper "§5"
        "the mass-deformation restriction to the order-four subgroup is retained as a separate calculation contract"),
    paperClaim .dyonCondensationPrinciple
      .dyonCondensationFromSingularityPrinciple .intermediate
      (originalPaper "§5"
        "the symmetry-related dyon singularity supplies condensation through a separate deformation principle"),
    paperClaim .vacuumCountPrinciple
      .twoSingularitiesGiveTwoVacuaPrinciple .intermediate
      (originalPaper "§5"
        "the two singularity condensates give two isolated vacua through a separate counting rule"),
    paperClaim .chiralCountingPrinciple
      .chiralBreakingVacuumCountRule .intermediate
      (originalPaper "§5"
        "the exact-Z4 to Z2 breaking count is retained as an independent chiral counting rule"),
    paperClaim .n2ChiralAnomaly .n2ChiralAnomalyCalculation .intermediate
      (originalPaper "§2"
        "the U(1)_R anomaly coefficient is 4N_c-2N_f=8; the Z8 transformations preserve the instanton measure and larger residual subgroups are anomalous"
        .normalizedStatement),
    paperClaim .massDeformedZ4 .massDeformationSelectsExactZ4 .intermediate
      (originalPaper "§5"
        "the m Tr Phi^2 deformation leaves an exact Z4 chiral symmetry in the low-energy N=1 theory"),
    paperClaim .spontaneousChiralBreaking .spontaneousChiralZ4ToZ2
      .setupPremise
      (originalPaper "§5"
        "the pure N=1 theory is strongly believed to break Z4 spontaneously to Z2"),
    paperClaim .monopoleMatter .localMonopoleMatter .intermediate
      (originalPaper "§5, eq. (5.17)"
        "M and M-tilde form oppositely magnetically charged chiral fields"),
    paperClaim .localIdentification .localFieldIdentification .intermediate
      (originalPaper "§5"
        "inside the electrically isolated magnetic patch, the local fields represent the same light infrared monopole hypermultiplet"),
    paperClaim .exactSuperpotential .exactDeformedSuperpotential
      .intermediate
      (originalPaper "§5, eq. (5.17)"
        "holomorphy and symmetries fix W-hat=sqrt(2) A_D M M-tilde + m U(A_D)"),
    paperClaim .vacuumEquations .deformedVacuumEquations .intermediate
      (originalPaper "§5, eqs. (5.18)-(5.19)"
        "the exact F- and D-term equations are evaluated"),
    paperClaim .monopoleCondensation .monopoleCondensate .mainConclusion
      (originalPaper "§5, eq. (5.19)"
        "nonzero m and du/da_D force M and M-tilde nonzero at A_D=0"),
    paperClaim .vacuumAtMonopolePoint
      .deformedVacuumAtMonopolePoint .intermediate
      (originalPaper "§5, eq. (5.19)"
        "the nontrivial vacuum equations also force A_D=0 at the condensate"),
    paperClaim .magneticHiggs .magneticHiggsConclusion .intermediate
      (originalPaper "§5"
        "the magnetic photon is Higgsed by the charged condensate"),
    paperClaim .massGap .massGapConclusion .intermediate
      (originalPaper "§5"
        "the expansion around the deformed vacuum is massive"),
    paperClaim .confinement .electricConfinementConclusion .mainConclusion
      (originalPaper "§5"
        "monopole condensation gives electric confinement by the dual-superconductor mechanism"),

    paperClaim .dyonCondensation .dyonCondensation .intermediate
      (originalPaper "§5"
        "the symmetry-related dyon singularity supplies the second deformed vacuum"),
    paperClaim .twoVacua .twoVacuumCalculation .mainConclusion
      (originalPaper "§5"
        "the monopole and dyon points yield exactly two isolated N=1 vacua"),
    paperClaim .chiralBreaking .chiralBreakingPattern .intermediate
      (originalPaper "§5"
        "combine the exact mass-deformed Z4 law with its spontaneous breaking to Z2"
        .normalizedStatement),
    paperClaim .vacuumAgreement .vacuumCountAgreement .mainConclusion
      (originalPaper "§5"
        "the two effective vacua agree with the independent chiral-symmetry count"),

    paperClaim .spectrumJumpingPrinciple
      .bpsMassSpectrumJumpingPrinciple .intermediate
      (originalPaper "§4, Stability of BPS states"
        "retain the BPS-mass discussion to wall-crossing inference as a separate physical principle"),
    paperClaim .spectrumInvarianceObstructionPrinciple
      .spectrumJumpingGlobalObstructionPrinciple .intermediate
      (originalPaper "§4 and §6"
        "retain the obstruction from spectrum jumping to global spectrum invariance as a separate principle"),
    paperClaim .canJump .spectrumJumping .intermediate
      (originalPaper "§4, Stability of BPS states"
        "BPS states may decay where a_D/a is real"),
    paperClaim .notGloballyInvariant .noGlobalSpectrumInvariance
      .mainConclusion
      (originalPaper "§4 and §6"
        "period monodromy does not imply global invariance of the particle spectrum"),
    paperClaim .semiclassicalStates .semiclassicalGaugeHiggsStates
      .evidence
      (originalPaper "§4"
        "semiclassical monopoles and dyons are finite-energy BPS gauge-Higgs solitons with quantized magnetic flux"),
    paperClaim .realAxisSetup .realAxisPeriodRealitySetup .intermediate
      (originalPaper "§6, final paragraphs"
        "the selected real-axis paths reach u=1 and u=-1 with real a and purely imaginary a_D"),
    paperClaim .periodRatioCalculation
      .realAxisPeriodRatioCalculation .intermediate
      (originalPaper "§6, final paragraphs"
        "retain the calculation from the selected period-reality data to nonreal a_D/a"),
    paperClaim .realAxisAnalysis .realAxisPeriodAnalysis .intermediate
      (originalPaper "§6, final paragraphs"
        "combine the path and period-reality data with the nonreal-ratio calculation"),
    paperClaim .noJumpCalculation .realAxisNoJumpCalculation .intermediate
      (originalPaper "§4 and §6"
        "retain the separate inference from nonreal period ratio to absence of wall crossing"),
    paperClaim .realAxisNoJump .realAxisAvoidsJumping .evidence
      (originalPaper "§6, final paragraphs"
        "the real-axis paths connect the semiclassical region to u=1 and u=-1; for real |u|>1, a is real and a_D imaginary, so a_D/a is nonreal and the paths avoid jumping"),
    paperClaim .branchContinuity .noJumpBranchContinuity .setupPremise
      (originalPaper "§4 and §6"
        "a BPS branch continues when no marginal-stability curve is crossed"
        .reconstructedStep),
    paperClaim .semiclassicalOrigin .semiclassicalSupport .evidence
      (originalPaper "§6"
        "real-axis continuation connects the semiclassical monopole and dyon branches to the massless singularity states")
  ]

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind)
    (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id
    premises := premises
    conclusion := conclusion
    inference := inference
    justification := justification
    sources := [source] }

def steps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .specifyTheory [] .theory .introduce .physicalPrinciple
      (originalPaper "§2" "select the pure N=2 SU(2) theory"),
    paperStep .supplyAsymptoticCalculation [] .asymptoticCalculation
      .computation .importedResult
      (originalPaper "§2 and §5" "use the one-loop beta function"),
    paperStep .establishAsymptoticFreedom
      [.theory, .asymptoticCalculation] .asymptotic
      .logicalComposition .paperDerivation
      (originalPaper "§2 and §5"
        "apply the one-loop beta-function calculation to the selected theory"),
    paperStep .supplyZ2Calculation [] .z2Calculation
      .computation .paperDerivation
      (originalPaper "§5" "retain the anomaly-free u -> -u symmetry"),
    paperStep .stateQuantumZ2 [.theory, .z2Calculation] .z2
      .logicalComposition .paperDerivation
      (originalPaper "§5"
        "apply the quantum-symmetry calculation to the selected theory"),
    paperStep .supplyMetricCalculation [] .metricCalculation
      .computation .paperDerivation
      (originalPaper "§3" "exclude one global positive electric coordinate"),
    paperStep .deriveMetricObstruction [.theory, .metricCalculation]
      .metric .obstruction .paperDerivation
      (originalPaper "§3"
        "apply the global metric argument to the selected theory"),
    paperStep .defineCharges [] .charges .introduce .definition
      (originalPaper "§4-§5" "fix the electromagnetic charge basis"),
    paperStep .importCentralCharge [] .centralCharge .computation
      .importedResult
      (originalPaper "§4" "import the supersymmetry central-charge calculation"),
    paperStep .importBPSMass [] .bpsMass .transport
      .physicalPrinciple
      (originalPaper "§4" "retain the BPS representation theorem as an independent principle"),

    paperStep .assumeMinimalSingularities [] .minimalSingularities
      .introduce .authorExpectation
      (originalPaper "§5" "make the minimal two-singularity assumption"),
    paperStep .assumeMasslessParticles []
      .masslessParticles .introduce .authorExpectation
      (originalPaper "§5" "identify the singularities with a monopole and dyon"),
    paperStep .retainMonopolePointScope []
      .monopolePointScope .introduce .paperDerivation
      (originalPaper "§5"
        "retain the independent nonzero electric-period scope at the monopole point"),
    paperStep .supplyElectricPhotonPrinciple []
      .electricPhotonPrinciple .introduce .physicalPrinciple
      (originalPaper "§5, Effects of a massless monopole"
        "retain original-photon nonlocality as a separate physical principle"),
    paperStep .supplyWittenEffectCalculation []
      .wittenEffectCalculation .computation .deferredCalculation
      (originalPaper "§5, eqs. (5.4)-(5.5)"
        "supply the effective-theta circuit calculation"),
    paperStep .supplyInfinityCalculation [] .infinityCalculation
      .computation .deferredCalculation
      (originalPaper "§5" "supply the one-loop infinity monodromy calculation"),
    paperStep .supplyMonopoleCalculation [] .monopoleCalculation
      .computation .deferredCalculation
      (originalPaper "§5"
        "supply the light-monopole loop calculation"),
    paperStep .supplyLocalityPrinciple [] .localityPrinciple
      .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain mutual locality as the common-description principle"),
    paperStep .supplyCompositionPrinciple [] .compositionPrinciple
      .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain punctured-plane loop composition as a separate principle"),
    paperStep .supplyDyonIdentification [] .dyonIdentification
      .introduce .paperDerivation
      (originalPaper "§5, eq. (5.13)"
        "retain the dyon charge identification principle"),
    paperStep .supplyDualityPrinciple [] .dualityPrinciple
      .introduce .physicalPrinciple
      (originalPaper "§5, Effects of a massless monopole"
        "retain the dual magnetic-description principle"),
    paperStep .supplyInfraredFreedomPrinciple []
      .infraredFreedomPrinciple .introduce .physicalPrinciple
      (originalPaper "§5, Effects of a massless monopole"
        "retain the infrared-freedom principle for the magnetic patch"),
    paperStep .excludeMasslessSelectedElectron
      [.monopolePointScope, .centralCharge, .bpsMass]
      .electronMassExclusion .logicalComposition .paperDerivation
      (originalPaper "§5"
        "use the charge-(0,1) central charge and BPS mass relation to exclude a simultaneous selected massless electric state"),
    paperStep .excludeOriginalElectricPhoton
      [.masslessParticles, .electricPhotonPrinciple]
      .electricPhotonObstruction
      .obstruction .physicalPrinciple
      (originalPaper "§5, Effects of a massless monopole"
        "retain that the light monopole is nonlocal with respect to the original photon before dualizing"),
    paperStep .deriveVanishingPeriods
      [.masslessParticles, .centralCharge, .bpsMass]
      .vanishingPeriods .logicalComposition .paperDerivation
      (originalPaper "§5" "specialize the exact BPS formula"),
    paperStep .deriveLocalityObstruction [.localityPrinciple]
      .localityObstruction .obstruction .physicalPrinciple
      (originalPaper "§5" "use the nonzero Dirac pairing"),
    paperStep .calculateInfinityMonodromy
      [.asymptotic, .infinityCalculation]
      .infinityMonodromy .computation .deferredCalculation
      (originalPaper "§5" "evaluate the one-loop monodromy"),
    paperStep .calculateInfinityWittenEffect
      [.asymptotic, .wittenEffectCalculation]
      .wittenEffectAtInfinity .computation .deferredCalculation
      (originalPaper "§5, eqs. (5.4)-(5.5)"
        "identify low-energy theta, then evaluate the circuit and Witten electric-charge shift"),
    paperStep .calculateMonopoleMonodromy
      [.masslessParticles, .monopoleCalculation]
      .monopoleMonodromy .computation .deferredCalculation
      (originalPaper "§5" "evaluate the light-monopole loop"),
    paperStep .composeMonodromies
      [.minimalSingularities, .compositionPrinciple]
      .monodromyComposition .logicalComposition .physicalPrinciple
      (originalPaper "§5" "compose loops on the punctured u plane"),
    paperStep .deriveDyonMonodromy
      [.monodromyComposition, .infinityMonodromy, .monopoleMonodromy,
        .dyonIdentification]
      .dyonMonodromy .computation .paperDerivation
      (originalPaper "§5" "solve the matrix equation"),
    paperStep .passToMagneticDescription
      [.masslessParticles, .monopolePointScope, .electronMassExclusion,
        .electricPhotonObstruction, .dualityPrinciple,
        .infraredFreedomPrinciple]
      .weakMagnetic .transport .physicalPrinciple
      (originalPaper "§5"
        "dualize to infrared-free magnetic QED only in the electrically isolated monopole patch"),
    paperStep .assembleInfraredMonopole
      [.masslessParticles, .centralCharge, .bpsMass,
       .monopoleMonodromy, .weakMagnetic]
      .infraredMonopole .logicalComposition .paperDerivation
      (originalPaper "§4-§5" "assemble one connected monopole sector"),

    paperStep .supplyConstructionData [] .constructionData
      .introduce .paperDerivation
      (originalPaper "§6"
        "supply the explicit curve, differential, derivative, and period construction"),
    paperStep .constructCurve [.constructionData] .curve
      .logicalComposition .paperDerivation
      (originalPaper "§6" "project the curve and finite singularities"),
    paperStep .selectDifferential [.constructionData] .differential
      .logicalComposition .paperDerivation
      (originalPaper "§6" "project the meromorphic differential"),
    paperStep .identifyPeriods [.constructionData] .periods
      .logicalComposition .definition
      (originalPaper "§6" "project a_D and a as cycle periods"),
    paperStep .supplyPeriodEvaluation [] .periodEvaluationContract
      .computation .deferredCalculation
      (originalPaper "§6"
        "supply the contour and asymptotic period evaluation"),
    paperStep .evaluatePeriods
      [.curve, .differential, .periods, .periodEvaluationContract]
      .periodCalculation .logicalComposition .paperDerivation
      (originalPaper "§6"
        "apply the supplied evaluation to the checked construction outputs"),
    paperStep .supplyUniqueness [] .uniquenessContract
      .introduce .paperDerivation
      (originalPaper "§6"
        "retain uniqueness under the global reconstruction inputs"),
    paperStep .supplyMassDictionary [] .massDictionaryContract
      .transport .physicalPrinciple
      (originalPaper "§4 and §6"
        "retain the BPS mass dictionary for the period solution"),
    paperStep .concludeExactSolution
      [.theory, .asymptotic, .z2, .metric,
       .minimalSingularities, .masslessParticles,
       .periodCalculation, .uniquenessContract,
       .massDictionaryContract]
      .exactSolution .logicalComposition .paperDerivation
      (originalPaper "§6" "apply conditional uniqueness and BPS dictionary"),

    paperStep .addMassDeformation [] .deformation .deformation
      .deformationArgument
      (originalPaper "§5" "add m Tr Phi^2"),
    paperStep .supplyN2ChiralAnomalyCalculation []
      .n2ChiralAnomalyContract .computation .importedResult
      (originalPaper "§2"
        "supply the coefficient and instanton-phase calculation"),
    paperStep .calculateN2ChiralAnomaly
      [.theory, .n2ChiralAnomalyContract]
      .n2ChiralAnomaly .logicalComposition .paperDerivation
      (originalPaper "§2"
        "apply the coefficient and instanton-phase calculation to identify the maximal exact Z8 subgroup"
        .reconstructedStep),
    paperStep .supplyMassDeformationZ4Calculation []
      .massDeformationZ4Contract .computation .paperDerivation
      (originalPaper "§5"
        "supply the mass-deformation restriction calculation"),
    paperStep .restrictMassDeformedChiralSymmetry
      [.deformation, .massDeformationZ4Contract] .massDeformedZ4
      .logicalComposition .paperDerivation
      (originalPaper "§5"
        "restrict anomaly-free Z8 by the m Tr Phi^2 perturbation to exact Z4"),
    paperStep .stateSpontaneousChiralBreaking []
      .spontaneousChiralBreaking .introduce .authorExpectation
      (originalPaper "§5"
        "state the strong-coupling expectation that Z4 breaks spontaneously to Z2"),
    paperStep .supplyFieldIdentification []
      .fieldIdentificationPrinciple .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain the local-field identification principle"),
    paperStep .supplyNontrivialDeformation []
      .nontrivialDeformation .introduce .paperDerivation
      (originalPaper "§5, eqs. (5.18)-(5.19)"
        "retain nonzero mass and modulus-derivative deformation data"),
    paperStep .supplyNonrenormalization []
      .nonrenormalizationPrinciple .introduce .importedResult
      (originalPaper "§5, eq. (5.17)"
        "retain holomorphy and nonrenormalization as a separate contract"),
    paperStep .supplyVacuumCalculation [] .vacuumCalculation
      .computation .deferredCalculation
      (originalPaper "§5, eqs. (5.18)-(5.19)"
        "supply the F- and D-term equation calculation"),
    paperStep .supplyMagneticHiggsPrinciple []
      .magneticHiggsPrinciple .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain the magnetic Higgs mechanism as a separate principle"),
    paperStep .supplyMassGapPrinciple [] .massGapPrinciple
      .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain the Higgs-mechanism mass-gap inference as a separate principle"),
    paperStep .supplyConfinementPrinciple [] .confinementPrinciple
      .introduce .physicalPrinciple
      (originalPaper "§5"
        "retain the dual-superconductor inference as a separate principle"),
    paperStep .identifyMonopoleMatter
      [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
      .monopoleMatter .logicalComposition .paperDerivation
      (originalPaper "§5" "identify the opposite magnetic charges"),
    paperStep .identifyLocalFields
      [.infraredMonopole, .monopoleMatter,
       .fieldIdentificationPrinciple] .localIdentification
      .transport .physicalPrinciple
      (originalPaper "§5" "identify the local fields with the light state"),
    paperStep .fixSuperpotential
      [.deformation, .infraredMonopole, .nonrenormalizationPrinciple]
      .exactSuperpotential .logicalComposition .paperDerivation
      (originalPaper "§5" "use holomorphy and nonrenormalization"),
    paperStep .solveVacuumEquations
      [.exactSuperpotential, .nontrivialDeformation, .vacuumCalculation]
      .vacuumEquations .logicalComposition .paperDerivation
      (originalPaper "§5" "differentiate the exact superpotential"),
    paperStep .deriveCondensate
      [.vacuumEquations, .nontrivialDeformation, .monopoleMatter]
      .monopoleCondensation
      .logicalComposition .paperDerivation
      (originalPaper "§5" "solve the displayed F- and D-term equations"),
    paperStep .locateCondensateAtMonopolePoint
      [.vacuumEquations, .nontrivialDeformation]
      .vacuumAtMonopolePoint .logicalComposition .paperDerivation
      (originalPaper "§5, eq. (5.19)"
        "retain that the same equations force A_D=0"),
    paperStep .applyMagneticHiggs
      [.localIdentification, .monopoleCondensation,
       .magneticHiggsPrinciple] .magneticHiggs
      .logicalComposition .physicalPrinciple
      (originalPaper "§5" "apply the magnetic Higgs mechanism"),
    paperStep .deriveMassGap [.magneticHiggs, .massGapPrinciple]
      .massGap
      .logicalComposition .physicalPrinciple
      (originalPaper "§5" "read the massive spectrum around the vacuum"),
    paperStep .inferConfinement
      [.localIdentification, .monopoleCondensation,
       .confinementPrinciple] .confinement
      .logicalComposition .physicalPrinciple
      (originalPaper "§5" "apply the dual-superconductor inference"),

    paperStep .supplyDyonCondensationPrinciple []
      .dyonCondensationPrinciple .introduce .deformationArgument
      (originalPaper "§5"
        "retain symmetry-related dyon condensation as a separate deformation principle"),
    paperStep .deriveDyonCondensation
      [.masslessParticles, .dyonCondensationPrinciple]
      .dyonCondensation .deformation .deformationArgument
      (originalPaper "§5" "repeat at the symmetry-related dyon point"),
    paperStep .supplyVacuumCountPrinciple [] .vacuumCountPrinciple
      .introduce .paperDerivation
      (originalPaper "§5"
        "retain the two-singularity two-vacuum counting rule"),
    paperStep .countVacua
      [.masslessParticles, .monopoleCondensation, .dyonCondensation,
       .vacuumCountPrinciple]
      .twoVacua .logicalComposition .paperDerivation
      (originalPaper "§5" "count the two isolated vacua"),
    paperStep .supplyChiralCountingPrinciple [] .chiralCountingPrinciple
      .introduce .logicalRule
      (originalPaper "§5"
        "retain the independent Z4-to-Z2 coset counting rule"),
    paperStep .matchChiralBreaking
      [.n2ChiralAnomaly, .massDeformedZ4,
       .spontaneousChiralBreaking] .chiralBreaking
      .logicalComposition .logicalRule
      (originalPaper "§5"
        "assemble exact Z4 law symmetry and spontaneous Z4 -> Z2 breaking"),
    paperStep .compareVacuumRoutes
      [.twoVacua, .chiralBreaking, .chiralCountingPrinciple]
      .vacuumAgreement .logicalComposition .paperDerivation
      (originalPaper "§5" "compare effective and symmetry counts"),

    paperStep .supplySpectrumJumpingPrinciple []
      .spectrumJumpingPrinciple .introduce .physicalPrinciple
      (originalPaper "§4"
        "retain the BPS-mass discussion to wall-crossing principle"),
    paperStep .allowSpectrumJumping
      [.bpsMass, .spectrumJumpingPrinciple] .canJump
      .obstruction .physicalPrinciple
      (originalPaper "§4" "allow decay on marginal-stability curves"),
    paperStep .supplySpectrumInvarianceObstruction []
      .spectrumInvarianceObstructionPrinciple .introduce
      .physicalPrinciple
      (originalPaper "§4 and §6"
        "retain the spectrum-jumping obstruction to global invariance"),
    paperStep .rejectGlobalInvariance
      [.canJump, .spectrumInvarianceObstructionPrinciple]
      .notGloballyInvariant
      .obstruction .paperDerivation
      (originalPaper "§4 and §6" "separate period monodromy from spectrum"),
    paperStep .supplySemiclassicalStates [] .semiclassicalStates
      .evidentialSupport .importedResult
      (originalPaper "§4" "import the gauge-Higgs soliton construction"),
    paperStep .supplyRealAxisSetup [] .realAxisSetup .introduce
      .paperDerivation
      (originalPaper "§6"
        "retain the selected real-axis paths and period-reality data"),
    paperStep .supplyPeriodRatioCalculation []
      .periodRatioCalculation .computation .paperDerivation
      (originalPaper "§6"
        "retain the calculation from period reality to nonreal a_D/a"),
    paperStep .deriveRealAxisAnalysis
      [.realAxisSetup, .periodRatioCalculation] .realAxisAnalysis
      .logicalComposition .paperDerivation
      (originalPaper "§6"
        "apply the ratio calculation to both selected real-axis paths"),
    paperStep .supplyNoJumpCalculation [] .noJumpCalculation
      .computation .paperDerivation
      (originalPaper "§4 and §6"
        "retain the nonreal-ratio to no-jump calculation"),
    paperStep .calculateRealAxisNoJump
      [.realAxisAnalysis, .noJumpCalculation] .realAxisNoJump
      .evidentialSupport .paperDerivation
      (originalPaper "§6"
        "apply the no-jump calculation to the checked real-axis analysis"),
    paperStep .stateBranchContinuity [] .branchContinuity
      .transport .physicalPrinciple
      (originalPaper "§4 and §6" "continue a stable BPS branch"),
    paperStep .connectSemiclassicalStates
      [.semiclassicalStates, .realAxisNoJump,
       .branchContinuity, .masslessParticles]
      .semiclassicalOrigin .evidentialSupport .paperDerivation
      (originalPaper "§6" "connect weak-coupling and singularity states")
  ]

def localDualityAndBPSRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localDualityAndBPS
    kind := .localEffectiveDescription
    dependsOn := []
    steps :=
      [.specifyTheory, .supplyAsymptoticCalculation,
       .establishAsymptoticFreedom, .supplyZ2Calculation,
       .stateQuantumZ2, .supplyMetricCalculation,
       .deriveMetricObstruction, .defineCharges,
       .importCentralCharge, .importBPSMass]
    outputs :=
      [.theory, .asymptoticCalculation, .asymptotic,
       .z2Calculation, .z2, .metricCalculation, .metric,
       .charges, .centralCharge, .bpsMass] }

def singularityReconstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singularityReconstruction
    kind := .hypothesisDrivenReconstruction
    dependsOn := [.localDualityAndBPS]
    steps :=
      [.assumeMinimalSingularities, .assumeMasslessParticles,
       .retainMonopolePointScope, .supplyElectricPhotonPrinciple,
       .supplyWittenEffectCalculation, .supplyInfinityCalculation,
       .supplyMonopoleCalculation, .supplyLocalityPrinciple,
       .supplyCompositionPrinciple, .supplyDyonIdentification,
       .supplyDualityPrinciple, .supplyInfraredFreedomPrinciple,
       .excludeMasslessSelectedElectron, .excludeOriginalElectricPhoton,
       .deriveVanishingPeriods, .deriveLocalityObstruction,
       .calculateInfinityMonodromy, .calculateInfinityWittenEffect,
       .calculateMonopoleMonodromy, .composeMonodromies,
       .deriveDyonMonodromy, .passToMagneticDescription,
       .assembleInfraredMonopole]
    outputs :=
      [.minimalSingularities, .masslessParticles,
       .monopolePointScope, .electricPhotonPrinciple,
       .wittenEffectCalculation, .infinityCalculation,
       .monopoleCalculation, .localityPrinciple,
       .compositionPrinciple, .dyonIdentification,
       .dualityPrinciple, .infraredFreedomPrinciple,
       .electronMassExclusion, .electricPhotonObstruction,
       .vanishingPeriods, .localityObstruction,
       .wittenEffectAtInfinity, .infinityMonodromy,
       .monopoleMonodromy, .monodromyComposition,
       .dyonMonodromy, .weakMagnetic, .infraredMonopole] }

def exactSolutionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSolution
    kind := .exactPeriodSolution
    dependsOn := [.singularityReconstruction]
    steps :=
      [.supplyConstructionData, .constructCurve,
       .selectDifferential, .identifyPeriods,
       .supplyPeriodEvaluation, .evaluatePeriods,
       .supplyUniqueness, .supplyMassDictionary,
       .concludeExactSolution]
    outputs :=
      [.constructionData, .curve, .differential, .periods,
       .periodEvaluationContract, .periodCalculation,
       .uniquenessContract, .massDictionaryContract,
       .exactSolution] }

def confinementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .confinement
    kind := .deformationAndConfinement
    dependsOn := [.singularityReconstruction]
    steps :=
      [.addMassDeformation, .supplyFieldIdentification,
       .supplyNontrivialDeformation, .supplyNonrenormalization,
       .supplyVacuumCalculation, .supplyMagneticHiggsPrinciple,
       .supplyMassGapPrinciple, .supplyConfinementPrinciple,
       .identifyMonopoleMatter, .identifyLocalFields,
       .fixSuperpotential, .solveVacuumEquations,
       .deriveCondensate, .locateCondensateAtMonopolePoint,
       .applyMagneticHiggs, .deriveMassGap, .inferConfinement]
    outputs :=
      [.deformation, .fieldIdentificationPrinciple,
       .nontrivialDeformation, .nonrenormalizationPrinciple,
       .vacuumCalculation, .magneticHiggsPrinciple,
       .massGapPrinciple, .confinementPrinciple,
       .monopoleMatter, .localIdentification,
       .exactSuperpotential, .vacuumEquations,
       .monopoleCondensation, .vacuumAtMonopolePoint,
       .magneticHiggs, .massGap, .confinement] }

def vacuumMatchingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vacuumMatching
    kind := .symmetryAndVacuumCheck
    dependsOn := [.confinement]
    steps :=
      [.supplyN2ChiralAnomalyCalculation,
       .calculateN2ChiralAnomaly,
       .supplyMassDeformationZ4Calculation,
       .restrictMassDeformedChiralSymmetry,
       .stateSpontaneousChiralBreaking,
       .supplyDyonCondensationPrinciple,
       .deriveDyonCondensation,
       .supplyVacuumCountPrinciple, .countVacua,
       .supplyChiralCountingPrinciple,
       .matchChiralBreaking, .compareVacuumRoutes]
    outputs :=
      [.n2ChiralAnomalyContract, .n2ChiralAnomaly,
       .massDeformationZ4Contract, .massDeformedZ4,
       .spontaneousChiralBreaking, .dyonCondensationPrinciple,
       .dyonCondensation, .vacuumCountPrinciple,
       .twoVacua, .chiralCountingPrinciple,
       .chiralBreaking, .vacuumAgreement] }

def spectrumCaveatRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectrumCaveat
    kind := .spectrumScope
    dependsOn := [.singularityReconstruction]
    steps :=
      [.supplySpectrumJumpingPrinciple, .allowSpectrumJumping,
       .supplySpectrumInvarianceObstruction, .rejectGlobalInvariance,
       .supplySemiclassicalStates, .supplyRealAxisSetup,
       .supplyPeriodRatioCalculation, .deriveRealAxisAnalysis,
       .supplyNoJumpCalculation, .calculateRealAxisNoJump,
       .stateBranchContinuity, .connectSemiclassicalStates]
    outputs :=
      [.spectrumJumpingPrinciple, .canJump,
       .spectrumInvarianceObstructionPrinciple,
       .notGloballyInvariant, .semiclassicalStates,
       .realAxisSetup, .periodRatioCalculation,
       .realAxisAnalysis, .noJumpCalculation, .realAxisNoJump,
       .branchContinuity, .semiclassicalOrigin] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [localDualityAndBPSRoute, singularityReconstructionRoute,
   exactSolutionRoute, confinementRoute, vacuumMatchingRoute,
   spectrumCaveatRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Seiberg-Witten 1994: Electric-Magnetic Duality, Monopole Condensation, and Confinement"
    sources :=
      [originalPaper "hep-th/9407087v1"
        "original author TeX and stable v1 PDF"]
    claims := claims
    steps := steps
    mainConclusion := .exactSolution }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    localDualityAndBPSRoute.dependsOn = [] ∧
      singularityReconstructionRoute.dependsOn =
        [.localDualityAndBPS] ∧
      exactSolutionRoute.dependsOn = [.singularityReconstruction] ∧
      confinementRoute.dependsOn = [.singularityReconstruction] ∧
      vacuumMatchingRoute.dependsOn = [.confinement] ∧
      spectrumCaveatRoute.dependsOn = [.singularityReconstruction] := by
  native_decide

theorem local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .specifyTheory = some ([], .theory) ∧
      argument.stepRule? .supplyAsymptoticCalculation =
        some ([], .asymptoticCalculation) ∧
      argument.stepRule? .supplyZ2Calculation =
        some ([], .z2Calculation) ∧
      argument.stepRule? .supplyMetricCalculation =
        some ([], .metricCalculation) ∧
      argument.stepRule? .defineCharges = some ([], .charges) ∧
      argument.stepRule? .importCentralCharge =
        some ([], .centralCharge) ∧
      argument.stepRule? .importBPSMass = some ([], .bpsMass) := by
  native_decide

theorem local_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .establishAsymptoticFreedom =
        some ([.theory, .asymptoticCalculation], .asymptotic) ∧
      argument.stepRule? .stateQuantumZ2 =
        some ([.theory, .z2Calculation], .z2) ∧
      argument.stepRule? .deriveMetricObstruction =
        some ([.theory, .metricCalculation], .metric) := by
  native_decide

theorem singularity_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .assumeMinimalSingularities =
        some ([], .minimalSingularities) ∧
      argument.stepRule? .assumeMasslessParticles =
        some ([], .masslessParticles) ∧
      argument.stepRule? .retainMonopolePointScope =
        some ([], .monopolePointScope) ∧
      argument.stepRule? .supplyElectricPhotonPrinciple =
        some ([], .electricPhotonPrinciple) ∧
      argument.stepRule? .supplyWittenEffectCalculation =
        some ([], .wittenEffectCalculation) ∧
      argument.stepRule? .supplyInfinityCalculation =
        some ([], .infinityCalculation) ∧
      argument.stepRule? .supplyMonopoleCalculation =
        some ([], .monopoleCalculation) ∧
      argument.stepRule? .supplyLocalityPrinciple =
        some ([], .localityPrinciple) ∧
      argument.stepRule? .supplyCompositionPrinciple =
        some ([], .compositionPrinciple) ∧
      argument.stepRule? .supplyDyonIdentification =
        some ([], .dyonIdentification) ∧
      argument.stepRule? .supplyDualityPrinciple =
        some ([], .dualityPrinciple) ∧
      argument.stepRule? .supplyInfraredFreedomPrinciple =
        some ([], .infraredFreedomPrinciple) := by
  native_decide

theorem singularity_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .excludeMasslessSelectedElectron =
        some ([.monopolePointScope, .centralCharge, .bpsMass],
          .electronMassExclusion) ∧
      argument.stepRule? .excludeOriginalElectricPhoton =
        some ([.masslessParticles, .electricPhotonPrinciple],
          .electricPhotonObstruction) ∧
      argument.stepRule? .deriveVanishingPeriods =
        some ([.masslessParticles, .centralCharge, .bpsMass],
          .vanishingPeriods) ∧
      argument.stepRule? .deriveLocalityObstruction =
        some ([.localityPrinciple], .localityObstruction) ∧
      argument.stepRule? .calculateInfinityMonodromy =
        some ([.asymptotic, .infinityCalculation], .infinityMonodromy) ∧
      argument.stepRule? .calculateInfinityWittenEffect =
        some ([.asymptotic, .wittenEffectCalculation],
          .wittenEffectAtInfinity) ∧
      argument.stepRule? .calculateMonopoleMonodromy =
        some ([.masslessParticles, .monopoleCalculation],
          .monopoleMonodromy) ∧
      argument.stepRule? .composeMonodromies =
        some ([.minimalSingularities, .compositionPrinciple],
          .monodromyComposition) ∧
      argument.stepRule? .deriveDyonMonodromy =
        some ([.monodromyComposition, .infinityMonodromy,
          .monopoleMonodromy, .dyonIdentification], .dyonMonodromy) ∧
      argument.stepRule? .passToMagneticDescription =
        some ([.masslessParticles, .monopolePointScope,
          .electronMassExclusion, .electricPhotonObstruction,
          .dualityPrinciple, .infraredFreedomPrinciple],
          .weakMagnetic) ∧
      argument.stepRule? .assembleInfraredMonopole =
        some ([.masslessParticles, .centralCharge, .bpsMass,
          .monopoleMonodromy, .weakMagnetic], .infraredMonopole) := by
  native_decide

theorem exact_solution_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyConstructionData =
        some ([], .constructionData) ∧
      argument.stepRule? .supplyPeriodEvaluation =
        some ([], .periodEvaluationContract) ∧
      argument.stepRule? .supplyUniqueness =
        some ([], .uniquenessContract) ∧
      argument.stepRule? .supplyMassDictionary =
        some ([], .massDictionaryContract) := by
  native_decide

theorem exact_solution_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .constructCurve =
        some ([.constructionData], .curve) ∧
      argument.stepRule? .selectDifferential =
        some ([.constructionData], .differential) ∧
      argument.stepRule? .identifyPeriods =
        some ([.constructionData], .periods) ∧
      argument.stepRule? .evaluatePeriods =
        some ([.curve, .differential, .periods,
          .periodEvaluationContract], .periodCalculation) ∧
      argument.stepRule? .concludeExactSolution =
        some ([.theory, .asymptotic, .z2, .metric,
          .minimalSingularities, .masslessParticles,
          .periodCalculation, .uniquenessContract,
          .massDictionaryContract], .exactSolution) := by
  native_decide

theorem confinement_contracts_are_independent_hypotheses :
    argument.stepRule? .addMassDeformation =
        some ([], .deformation) ∧
      argument.stepRule? .supplyFieldIdentification =
        some ([], .fieldIdentificationPrinciple) ∧
      argument.stepRule? .supplyNontrivialDeformation =
        some ([], .nontrivialDeformation) ∧
      argument.stepRule? .supplyNonrenormalization =
        some ([], .nonrenormalizationPrinciple) ∧
      argument.stepRule? .supplyVacuumCalculation =
        some ([], .vacuumCalculation) ∧
      argument.stepRule? .supplyMagneticHiggsPrinciple =
        some ([], .magneticHiggsPrinciple) ∧
      argument.stepRule? .supplyMassGapPrinciple =
        some ([], .massGapPrinciple) ∧
      argument.stepRule? .supplyConfinementPrinciple =
        some ([], .confinementPrinciple) := by
  native_decide

theorem confinement_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .identifyMonopoleMatter =
        some ([.deformation, .infraredMonopole,
          .nonrenormalizationPrinciple], .monopoleMatter) ∧
      argument.stepRule? .identifyLocalFields =
        some ([.infraredMonopole, .monopoleMatter,
          .fieldIdentificationPrinciple], .localIdentification) ∧
      argument.stepRule? .fixSuperpotential =
        some ([.deformation, .infraredMonopole,
          .nonrenormalizationPrinciple], .exactSuperpotential) ∧
      argument.stepRule? .solveVacuumEquations =
        some ([.exactSuperpotential, .nontrivialDeformation,
          .vacuumCalculation], .vacuumEquations) ∧
      argument.stepRule? .deriveCondensate =
        some ([.vacuumEquations, .nontrivialDeformation,
          .monopoleMatter], .monopoleCondensation) ∧
      argument.stepRule? .locateCondensateAtMonopolePoint =
        some ([.vacuumEquations, .nontrivialDeformation],
          .vacuumAtMonopolePoint) ∧
      argument.stepRule? .applyMagneticHiggs =
        some ([.localIdentification, .monopoleCondensation,
          .magneticHiggsPrinciple], .magneticHiggs) ∧
      argument.stepRule? .deriveMassGap =
        some ([.magneticHiggs, .massGapPrinciple], .massGap) ∧
      argument.stepRule? .inferConfinement =
        some ([.localIdentification, .monopoleCondensation,
          .confinementPrinciple], .confinement) := by
  native_decide

theorem vacuum_matching_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyN2ChiralAnomalyCalculation =
        some ([], .n2ChiralAnomalyContract) ∧
      argument.stepRule? .supplyMassDeformationZ4Calculation =
        some ([], .massDeformationZ4Contract) ∧
      argument.stepRule? .stateSpontaneousChiralBreaking =
        some ([], .spontaneousChiralBreaking) ∧
      argument.stepRule? .supplyDyonCondensationPrinciple =
        some ([], .dyonCondensationPrinciple) ∧
      argument.stepRule? .supplyVacuumCountPrinciple =
        some ([], .vacuumCountPrinciple) ∧
      argument.stepRule? .supplyChiralCountingPrinciple =
        some ([], .chiralCountingPrinciple) := by
  native_decide

theorem vacuum_matching_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .calculateN2ChiralAnomaly =
        some ([.theory, .n2ChiralAnomalyContract],
          .n2ChiralAnomaly) ∧
      argument.stepRule? .restrictMassDeformedChiralSymmetry =
        some ([.deformation, .massDeformationZ4Contract],
          .massDeformedZ4) ∧
      argument.stepRule? .deriveDyonCondensation =
        some ([.masslessParticles, .dyonCondensationPrinciple],
          .dyonCondensation) ∧
      argument.stepRule? .countVacua =
        some ([.masslessParticles, .monopoleCondensation,
          .dyonCondensation, .vacuumCountPrinciple], .twoVacua) ∧
      argument.stepRule? .matchChiralBreaking =
        some ([.n2ChiralAnomaly, .massDeformedZ4,
          .spontaneousChiralBreaking], .chiralBreaking) ∧
      argument.stepRule? .compareVacuumRoutes =
        some ([.twoVacua, .chiralBreaking,
          .chiralCountingPrinciple], .vacuumAgreement) := by
  native_decide

theorem spectrum_caveat_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySpectrumJumpingPrinciple =
        some ([], .spectrumJumpingPrinciple) ∧
      argument.stepRule? .supplySpectrumInvarianceObstruction =
        some ([], .spectrumInvarianceObstructionPrinciple) ∧
      argument.stepRule? .supplySemiclassicalStates =
        some ([], .semiclassicalStates) ∧
      argument.stepRule? .supplyRealAxisSetup =
        some ([], .realAxisSetup) ∧
      argument.stepRule? .supplyPeriodRatioCalculation =
        some ([], .periodRatioCalculation) ∧
      argument.stepRule? .supplyNoJumpCalculation =
        some ([], .noJumpCalculation) ∧
      argument.stepRule? .stateBranchContinuity =
        some ([], .branchContinuity) := by
  native_decide

theorem spectrum_caveat_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .allowSpectrumJumping =
        some ([.bpsMass, .spectrumJumpingPrinciple], .canJump) ∧
      argument.stepRule? .rejectGlobalInvariance =
        some ([.canJump, .spectrumInvarianceObstructionPrinciple],
          .notGloballyInvariant) ∧
      argument.stepRule? .deriveRealAxisAnalysis =
        some ([.realAxisSetup, .periodRatioCalculation],
          .realAxisAnalysis) ∧
      argument.stepRule? .calculateRealAxisNoJump =
        some ([.realAxisAnalysis, .noJumpCalculation],
          .realAxisNoJump) ∧
      argument.stepRule? .connectSemiclassicalStates =
        some ([.semiclassicalStates, .realAxisNoJump,
          .branchContinuity, .masslessParticles],
          .semiclassicalOrigin) := by
  native_decide

theorem
    magnetic_description_route_retains_original_photon_obstruction :
    argument.stepRule? .excludeOriginalElectricPhoton =
        some ([.masslessParticles, .electricPhotonPrinciple],
          .electricPhotonObstruction) ∧
      argument.stepRule? .passToMagneticDescription =
        some ([.masslessParticles, .monopolePointScope,
          .electronMassExclusion, .electricPhotonObstruction,
          .dualityPrinciple, .infraredFreedomPrinciple],
          .weakMagnetic) := by
  native_decide

end PhysicsLogic.Papers.SeibergWitten1994
