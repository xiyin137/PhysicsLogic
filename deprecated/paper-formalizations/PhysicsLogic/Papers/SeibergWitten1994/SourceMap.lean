import PhysicsLogic.Logic.Route

/-!
# Seiberg-Witten 1994 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Logic

inductive Atom where
  | theoryIsPureN2SU2YangMills
  | pureTheoryIsAsymptoticallyFree
  | quantumZ2ExchangesFiniteSingularities
  | lowEnergyMetricNeedsDualityPatches
  | monopoleAndDyonHavePaperCharges
  | centralChargeIsChargePeriodPairing
  | bpsCentralChargeFixesMasses
  | monopoleAndDyonNeedDifferentLocalDescriptions
  | masslessMonopoleHasWeakMagneticDescription
  | monopoleDataFormConnectedInfraredSector
  | asymptoticFreedomFixesInfinityMonodromy
  | minimalTwoFiniteSingularitiesAssumed
  | finiteSingularitiesAreMasslessMonopoleAndDyon
  | masslessChargesFixVanishingPeriods
  | monopoleLoopFixesLocalMonodromy
  | threeMonodromiesAreConsistent
  | secondFiniteMonodromyIsDyonic
  | ellipticCurveHasPaperEquation
  | curveFiniteSingularitiesMatchPhysicalPoints
  | selectedDifferentialHasPaperCoefficients
  | differentialDerivativeIsHolomorphic
  | electricMagneticVariablesAreCurvePeriods
  | ellipticCurvePeriodsRealizeRequiredData
  | exactLowEnergySolutionObtained
  | n1MassDeformationIsIntroduced
  | dualQEDFieldsHaveMonopoleCharges
  | dualQEDFieldsRepresentInfraredMonopoleSector
  | deformedSuperpotentialIsExact
  | vacuumEquationsAreSolved
  | deformedVacuumLiesAtMonopolePoint
  | monopoleCondenses
  | magneticHiggsMechanismOccurs
  | deformedTheoryHasMassGap
  | electricChargeIsConfined
  | dyonCondensesAtSecondPoint
  | deformationHasTwoVacua
  | chiralZ4BreaksToZ2
  | bpsSpectrumCanJump
  | bpsSpectrumIsNotGloballyMonodromyInvariant
  | semiclassicalMonopoleAndDyonHaveGaugeHiggsRealizations
  | realAxisContinuationAvoidsJumping
  | noJumpingPreservesBPSParticleBranch
  | semiclassicalStatesSupportSingularityParticles
deriving DecidableEq, Repr

inductive ClaimId where
  | theorySetup
  | asymptoticFreedom
  | quantumZ2Symmetry
  | metricObstruction
  | chargeDictionary
  | centralChargeFormula
  | bpsMasses
  | localityObstruction
  | weakMagneticDescription
  | infraredMonopoleSector
  | infinityMonodromy
  | minimalSingularities
  | masslessParticleHypothesis
  | vanishingPeriods
  | monopoleMonodromy
  | monodromyConsistency
  | dyonMonodromy
  | curveEquation
  | finiteCurveSingularities
  | selectedDifferential
  | holomorphicDerivative
  | curvePeriods
  | ellipticCurveCalculation
  | exactSolution
  | n1Deformation
  | dualQEDMatter
  | dualQEDRealization
  | exactSuperpotential
  | vacuumEquations
  | vacuumAtMonopolePoint
  | monopoleCondensation
  | magneticHiggs
  | massGap
  | confinement
  | dyonCondensation
  | twoVacua
  | chiralBreaking
  | spectrumJumping
  | spectrumNotGloballyInvariant
  | semiclassicalSpectrum
  | realAxisNoJump
  | branchContinuity
  | semiclassicalSupport
deriving DecidableEq, Repr

inductive StepId where
  | specifyTheory
  | establishAsymptoticFreedom
  | identifyQuantumZ2Symmetry
  | identifyMetricObstruction
  | identifyChargeDictionary
  | importQuantumCentralChargeFormula
  | deriveBPSMassFormula
  | excludeCommonLocalDescription
  | passToWeakMagneticVariables
  | assembleInfraredMonopoleSector
  | computeInfinityMonodromy
  | assumeMinimalSingularities
  | hypothesizeMasslessMonopoleAndDyon
  | deriveVanishingPeriods
  | computeMonopoleMonodromy
  | composeThreeMonodromies
  | identifyDyonMonodromy
  | constructEllipticCurveFamily
  | locateFiniteCurveSingularities
  | selectSeibergWittenDifferential
  | differentiateSelectedDifferential
  | identifyElectricMagneticPeriods
  | constructEllipticCurvePeriods
  | concludeExactSolution
  | addN1MassDeformation
  | identifyDualQEDMatter
  | connectDualQEDMatterToInfraredSector
  | fixExactSuperpotential
  | solveVacuumEquations
  | locateVacuumAtMonopolePoint
  | deriveMonopoleCondensation
  | applyMagneticHiggsMechanism
  | deriveMassGap
  | inferElectricConfinement
  | deriveDyonCondensation
  | countTwoVacua
  | matchChiralBreaking
  | allowSpectrumJumping
  | rejectGlobalSpectrumInvariance
  | identifySemiclassicalSpectrum
  | continueAlongRealAxis
  | importBranchContinuity
  | supportSingularityParticles
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "N. Seiberg and E. Witten, Monopole Condensation, and Confinement in N=2 Supersymmetric Yang-Mills Theory, arXiv:hep-th/9407087v1 (1994)"
    locator := locator
    relation := relation }

def section3 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§3, Duality, " ++ locator) relation

def section4 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§4, Dyon masses, " ++ locator) relation

def section5 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§5, Structure of the moduli space, " ++ locator) relation

def section6 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§6, Solution of the model, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .theorySetup
      formula := .atom .theoryIsPureN2SU2YangMills
      role := .setupPremise
      sources :=
        [originalPaper "abstract and §1, pure N=2 SU(2) theory"
          .directStatement] },
    { id := .asymptoticFreedom
      formula := .atom .pureTheoryIsAsymptoticallyFree
      role := .setupPremise
      sources :=
        [originalPaper "§1 and §3, asymptotic freedom of the pure theory"
          .directStatement] },
    { id := .quantumZ2Symmetry
      formula := .atom .quantumZ2ExchangesFiniteSingularities
      role := .setupPremise
      sources :=
        [section5
          "the quantum u -> -u symmetry exchanges the two finite singularities"
          .directStatement] },
    { id := .metricObstruction
      formula := .atom .lowEnergyMetricNeedsDualityPatches
      role := .intermediate
      sources :=
        [section3 "global positive harmonic Im tau is impossible"
          .directStatement] },
    { id := .chargeDictionary
      formula := .atom .monopoleAndDyonHavePaperCharges
      role := .setupPremise
      sources :=
        [section4 "charges are ordered as (n_m,n_e)"
          .directStatement,
         section5 "massless particles have charges (1,0) and (1,-1)"
          .directStatement] },
    { id := .centralChargeFormula
      formula := .atom .centralChargeIsChargePeriodPairing
      role := .intermediate
      sources :=
        [section4 "Z = a n_e + a_D n_m, eq. (4.5)"
          .directStatement] },
    { id := .bpsMasses
      formula := .atom .bpsCentralChargeFixesMasses
      role := .intermediate
      sources :=
        [section4 "M = sqrt(2)|Z| with Z = a n_e + a_D n_m"
          .directStatement] },
    { id := .localityObstruction
      formula := .atom .monopoleAndDyonNeedDifferentLocalDescriptions
      role := .intermediate
      sources :=
        [section5 "no local effective theory contains both as elementary fields"
          .directStatement] },
    { id := .weakMagneticDescription
      formula := .atom .masslessMonopoleHasWeakMagneticDescription
      role := .intermediate
      sources :=
        [section5 "near a_D=0 the dual monopole QED is weakly coupled"
          .directStatement] },
    { id := .infraredMonopoleSector
      formula := .atom .monopoleDataFormConnectedInfraredSector
      role := .intermediate
      sources :=
        [section4 "for a monopole of charge (1,0), Z=a_D and the BPS mass is fixed"
          .directStatement,
         section5 "the state becomes massless at a_D=0 and generates M_1"
          .directStatement,
         section5 "the same state is elementary in weakly coupled dual QED"
          .directStatement] },
    { id := .infinityMonodromy
      formula := .atom .asymptoticFreedomFixesInfinityMonodromy
      role := .intermediate
      sources :=
        [section5 "one-loop asymptotics and M_infinity, eqs. (5.1)-(5.3)"
          .directStatement] },
    { id := .minimalSingularities
      formula := .atom .minimalTwoFiniteSingularitiesAssumed
      role := .setupPremise
      sources :=
        [section5 "minimal assumption of two finite punctures exchanged by Z2"
          .directStatement] },
    { id := .masslessParticleHypothesis
      formula := .atom .finiteSingularitiesAreMasslessMonopoleAndDyon
      role := .setupPremise
      sources :=
        [section5 "explicit assumption that monopoles and dyons become massless"
          .directStatement] },
    { id := .vanishingPeriods
      formula := .atom .masslessChargesFixVanishingPeriods
      role := .intermediate
      sources :=
        [section5 "monopole is massless at a_D=0 and (1,-1) dyon at a_D-a=0"
          .directStatement] },
    { id := .monopoleMonodromy
      formula := .atom .monopoleLoopFixesLocalMonodromy
      role := .intermediate
      sources :=
        [section5 "light-monopole beta function gives M_1, eqs. (5.8)-(5.11)"
          .directStatement] },
    { id := .monodromyConsistency
      formula := .atom .threeMonodromiesAreConsistent
      role := .intermediate
      sources :=
        [section5 "M_1 M_-1 = M_infinity" .directStatement] },
    { id := .dyonMonodromy
      formula := .atom .secondFiniteMonodromyIsDyonic
      role := .intermediate
      sources :=
        [section5 "charge (1,-1) is fixed by M_-1"
          .directStatement] },
    { id := .curveEquation
      formula := .atom .ellipticCurveHasPaperEquation
      role := .setupPremise
      sources :=
        [section6 "eq. (6.6), y^2=(x-1)(x+1)(x-u)"
          .directStatement] },
    { id := .finiteCurveSingularities
      formula := .atom .curveFiniteSingularitiesMatchPhysicalPoints
      role := .intermediate
      sources :=
        [section6 "E_u is singular precisely at u=1,-1,infinity"
          .directStatement] },
    { id := .selectedDifferential
      formula := .atom .selectedDifferentialHasPaperCoefficients
      role := .setupPremise
      sources :=
        [section6 "eqs. (6.15)-(6.16), lambda=sqrt(2)/(2pi)(lambda_2-u lambda_1)"
          .directStatement] },
    { id := .holomorphicDerivative
      formula := .atom .differentialDerivativeIsHolomorphic
      role := .intermediate
      sources :=
        [section6 "eqs. (6.12) and (6.15), d lambda/du is proportional to dx/y"
          .directStatement] },
    { id := .curvePeriods
      formula := .atom .electricMagneticVariablesAreCurvePeriods
      role := .intermediate
      sources :=
        [section6 "eq. (6.10), a_D and a are the two cycle periods of lambda"
          .directStatement] },
    { id := .ellipticCurveCalculation
      formula := .atom .ellipticCurvePeriodsRealizeRequiredData
      role := .intermediate
      sources :=
        [section6 "curve y^2=(x-1)(x+1)(x-u), periods, and asymptotic checks"
          .directStatement] },
    { id := .exactSolution
      formula := .atom .exactLowEnergySolutionObtained
      role := .mainConclusion
      sources :=
        [originalPaper "abstract, exact masses and moduli-space metric"
          .directStatement,
         section6 "completion of expected-property verification"
          .directStatement] },
    { id := .n1Deformation
      formula := .atom .n1MassDeformationIsIntroduced
      role := .setupPremise
      sources :=
        [section5 "add W=m Tr Phi^2" .directStatement] },
    { id := .dualQEDMatter
      formula := .atom .dualQEDFieldsHaveMonopoleCharges
      role := .setupPremise
      sources :=
        [section5 "M and M-tilde are local chiral fields of the monopole hypermultiplet"
          .directStatement] },
    { id := .dualQEDRealization
      formula := .atom .dualQEDFieldsRepresentInfraredMonopoleSector
      role := .intermediate
      sources :=
        [section5 "the massless monopoles are represented locally by M and M-tilde in dual variables"
          .directStatement] },
    { id := .exactSuperpotential
      formula := .atom .deformedSuperpotentialIsExact
      role := .intermediate
      sources :=
        [section5 "W-hat=sqrt(2) A_D M M-tilde + m U(A_D)"
          .directStatement] },
    { id := .vacuumEquations
      formula := .atom .vacuumEquationsAreSolved
      role := .intermediate
      sources :=
        [section5 "F- and D-term equations, eqs. (5.18)-(5.21)"
          .directStatement] },
    { id := .vacuumAtMonopolePoint
      formula := .atom .deformedVacuumLiesAtMonopolePoint
      role := .intermediate
      sources :=
        [section5 "nonzero M and M-tilde force a_D=0, eqs. (5.20)-(5.21)"
          .directStatement] },
    { id := .monopoleCondensation
      formula := .atom .monopoleCondenses
      role := .intermediate
      sources :=
        [section5 "oppositely charged M and M-tilde have nonzero vacuum expectation values"
          .directStatement] },
    { id := .magneticHiggs
      formula := .atom .magneticHiggsMechanismOccurs
      role := .intermediate
      sources :=
        [section5 "gauge field mass from magnetic Higgs mechanism"
          .directStatement] },
    { id := .massGap
      formula := .atom .deformedTheoryHasMassGap
      role := .mainConclusion
      sources :=
        [section5 "expansion around the vacuum has a mass gap"
          .directStatement] },
    { id := .confinement
      formula := .atom .electricChargeIsConfined
      role := .mainConclusion
      sources :=
        [section5 "monopole condensation induces electric confinement"
          .directStatement] },
    { id := .dyonCondensation
      formula := .atom .dyonCondensesAtSecondPoint
      role := .intermediate
      sources :=
        [section5 "Z2-related dyon singularity supplies the second vacuum"
          .directStatement] },
    { id := .twoVacua
      formula := .atom .deformationHasTwoVacua
      role := .mainConclusion
      sources :=
        [section5 "two singular points give two vacuum states"
          .directStatement] },
    { id := .chiralBreaking
      formula := .atom .chiralZ4BreaksToZ2
      role := .setupPremise
      sources :=
        [section5 "microscopic Z4 is expected to break to Z2, and the two effective vacua are exchanged by the broken symmetry"
          .directStatement] },
    { id := .spectrumJumping
      formula := .atom .bpsSpectrumCanJump
      role := .intermediate
      sources :=
        [section4 "BPS spectrum may jump when a_D/a is real"
          .directStatement] },
    { id := .spectrumNotGloballyInvariant
      formula := .atom .bpsSpectrumIsNotGloballyMonodromyInvariant
      role := .intermediate
      sources :=
        [section6 "semiclassical spectrum is not Gamma(2)-invariant"
          .directStatement] },
    { id := .semiclassicalSpectrum
      formula :=
        .atom .semiclassicalMonopoleAndDyonHaveGaugeHiggsRealizations
      role := .setupPremise
      sources :=
         [section4
          "eq. (4.18) completes the monopole energy into a signed Bogomolny square plus the magnetic boundary term; the cited Prasad-Sommerfield/Bogomolny construction supplies the represented finite-energy gauge/Higgs configuration, asymptotic Higgs boundary map, winding, and quantized flux"
          .reconstructedStep,
         section6
          "the monopoles and dyons needed at the singularities exist in the semiclassical region"
          .directStatement] },
    { id := .realAxisNoJump
      formula := .atom .realAxisContinuationAvoidsJumping
      role := .intermediate
      sources :=
        [section6 "for real |u|>1, a is real and a_D imaginary"
          .directStatement] },
    { id := .branchContinuity
      formula := .atom .noJumpingPreservesBPSParticleBranch
      role := .setupPremise
      sources :=
        [section6
          "without crossing a jumping curve, the massless particles evolve continuously from semiclassical BPS states"
          .directStatement] },
    { id := .semiclassicalSupport
      formula := .atom .semiclassicalStatesSupportSingularityParticles
      role := .evidence
      sources :=
        [section6
          "the singularity monopoles and dyons are connected to the corresponding semiclassical BPS states along the real axis"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifyTheory
      premises := []
      conclusion := .theorySetup
      inference := .introduce
      justification := .definition
      sources := [originalPaper "theory under study" .directStatement] },
    { id := .establishAsymptoticFreedom
      premises := [.theorySetup]
      conclusion := .asymptoticFreedom
      inference := .computation
      justification := .importedResult
      sources :=
        [originalPaper "one-loop beta function of pure N=2 SU(2)"
          .directStatement] },
    { id := .identifyQuantumZ2Symmetry
      premises := [.theorySetup]
      conclusion := .quantumZ2Symmetry
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section5 "quantum Z2 action u -> -u"
          .directStatement] },
    { id := .identifyMetricObstruction
      premises := [.theorySetup]
      conclusion := .metricObstruction
      inference := .obstruction
      justification := .paperDerivation
      sources := [section3 "harmonic minimum obstruction" .directStatement] },
    { id := .identifyChargeDictionary
      premises := []
      conclusion := .chargeDictionary
      inference := .introduce
      justification := .definition
      sources := [section4 "integer electric and magnetic charges" .directStatement] },
    { id := .importQuantumCentralChargeFormula
      premises := []
      conclusion := .centralChargeFormula
      inference := .computation
      justification := .importedResult
      sources := [section4 "quantum central extension, eq. (4.5)" .directStatement] },
    { id := .deriveBPSMassFormula
      premises := []
      conclusion := .bpsMasses
      inference := .computation
      justification := .importedResult
      sources := [section4 "central extension and duality" .directStatement] },
    { id := .computeInfinityMonodromy
      premises := [.asymptoticFreedom]
      conclusion := .infinityMonodromy
      inference := .computation
      justification := .controlledApproximation
      sources := [section5 "one-loop asymptotic monodromy" .directStatement] },
    { id := .assumeMinimalSingularities
      premises := []
      conclusion := .minimalSingularities
      inference := .introduce
      justification := .conjecture
      sources := [section5 "minimal two-puncture assumption" .directStatement] },
    { id := .hypothesizeMasslessMonopoleAndDyon
      premises := []
      conclusion := .masslessParticleHypothesis
      inference := .introduce
      justification := .conjecture
      sources := [section5 "massless monopole/dyon hypothesis" .directStatement] },
    { id := .deriveVanishingPeriods
      premises :=
        [.centralChargeFormula, .bpsMasses,
         .masslessParticleHypothesis]
      conclusion := .vanishingPeriods
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "charges inserted into the BPS central charge" .directStatement] },
    { id := .excludeCommonLocalDescription
      premises := [.chargeDictionary]
      conclusion := .localityObstruction
      inference := .obstruction
      justification := .physicalPrinciple
      sources := [section5 "monopoles and dyons are not relatively local" .directStatement] },
    { id := .passToWeakMagneticVariables
      premises := [.masslessParticleHypothesis]
      conclusion := .weakMagneticDescription
      inference := .transport
      justification := .physicalPrinciple
      sources := [section5 "dual QED near massless monopole" .directStatement] },
    { id := .computeMonopoleMonodromy
      premises := [.masslessParticleHypothesis]
      conclusion := .monopoleMonodromy
      inference := .computation
      justification := .controlledApproximation
      sources := [section5 "light monopole one-loop calculation" .directStatement] },
    { id := .assembleInfraredMonopoleSector
      premises :=
        [.chargeDictionary, .centralChargeFormula, .bpsMasses,
         .masslessParticleHypothesis, .vanishingPeriods,
         .weakMagneticDescription, .monopoleMonodromy]
      conclusion := .infraredMonopoleSector
      inference := .logicalComposition
      justification := .paperDerivation
      sources :=
        [section4 "BPS charge and central-charge identification"
          .directStatement,
         section5 "massless monopole, local monodromy, and weak magnetic variables"
          .directStatement] },
    { id := .composeThreeMonodromies
      premises := [.minimalSingularities]
      conclusion := .monodromyConsistency
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "fundamental-group relation" .directStatement] },
    { id := .identifyDyonMonodromy
      premises :=
        [.infinityMonodromy, .monopoleMonodromy,
         .monodromyConsistency]
      conclusion := .dyonMonodromy
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "fixed charge vector of M_-1" .directStatement] },
    { id := .constructEllipticCurveFamily
      premises := []
      conclusion := .curveEquation
      inference := .introduce
      justification := .paperDerivation
      sources := [section6 "explicit elliptic family, eq. (6.6)" .directStatement] },
    { id := .locateFiniteCurveSingularities
      premises := [.curveEquation]
      conclusion := .finiteCurveSingularities
      inference := .computation
      justification := .paperDerivation
      sources := [section6 "collision of branch points" .directStatement] },
    { id := .selectSeibergWittenDifferential
      premises := [.curveEquation]
      conclusion := .selectedDifferential
      inference := .introduce
      justification := .paperDerivation
      sources := [section6 "selected meromorphic differential, eq. (6.15)" .directStatement] },
    { id := .differentiateSelectedDifferential
      premises := [.selectedDifferential]
      conclusion := .holomorphicDerivative
      inference := .computation
      justification := .paperDerivation
      sources := [section6 "d lambda/du=f(u) dx/y" .directStatement] },
    { id := .identifyElectricMagneticPeriods
      premises := [.selectedDifferential]
      conclusion := .curvePeriods
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section6 "cycle definitions of a_D and a" .directStatement] },
    { id := .constructEllipticCurvePeriods
      premises :=
        [.minimalSingularities, .monodromyConsistency,
         .dyonMonodromy, .curveEquation,
         .finiteCurveSingularities, .selectedDifferential,
         .holomorphicDerivative, .curvePeriods]
      conclusion := .ellipticCurveCalculation
      inference := .computation
      justification := .deferredCalculation
      sources := [section6 "elliptic curve and period integrals" .directStatement] },
    { id := .concludeExactSolution
      premises :=
        [.theorySetup, .asymptoticFreedom, .quantumZ2Symmetry,
         .metricObstruction, .minimalSingularities,
         .masslessParticleHypothesis, .ellipticCurveCalculation,
         .bpsMasses]
      conclusion := .exactSolution
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section6 "unique solution under stated assumptions" .directStatement] },
    { id := .addN1MassDeformation
      premises := []
      conclusion := .n1Deformation
      inference := .deformation
      justification := .physicalPrinciple
      sources := [section5 "N=2 to N=1 mass deformation" .directStatement] },
    { id := .identifyDualQEDMatter
      premises := [.n1Deformation, .weakMagneticDescription]
      conclusion := .dualQEDMatter
      inference := .introduce
      justification := .definition
      sources := [section5 "local monopole hypermultiplet M and M-tilde" .directStatement] },
    { id := .connectDualQEDMatterToInfraredSector
      premises := [.infraredMonopoleSector, .dualQEDMatter]
      conclusion := .dualQEDRealization
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section5 "M and M-tilde locally represent the light monopole charge sector"
          .directStatement] },
    { id := .fixExactSuperpotential
      premises :=
        [.n1Deformation, .weakMagneticDescription, .dualQEDMatter]
      conclusion := .exactSuperpotential
      inference := .logicalComposition
      justification := .importedResult
      sources := [section5 "non-renormalization argument" .directStatement] },
    { id := .solveVacuumEquations
      premises := [.exactSuperpotential]
      conclusion := .vacuumEquations
      inference := .computation
      justification := .deferredCalculation
      sources := [section5 "F- and D-term solution" .directStatement] },
    { id := .locateVacuumAtMonopolePoint
      premises := [.vacuumEquations]
      conclusion := .vacuumAtMonopolePoint
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "a_D M=a_D M-tilde=0 with nonzero fields" .directStatement] },
    { id := .deriveMonopoleCondensation
      premises :=
        [.dualQEDMatter, .vacuumEquations]
      conclusion := .monopoleCondensation
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "nonzero monopole VEV" .directStatement] },
    { id := .applyMagneticHiggsMechanism
      premises := [.dualQEDRealization, .monopoleCondensation]
      conclusion := .magneticHiggs
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section5
          "the local fields representing the light monopole sector condense and produce the magnetic Higgs mechanism"
          .directStatement] },
    { id := .deriveMassGap
      premises := [.magneticHiggs]
      conclusion := .massGap
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources := [section5 "massive expansion around vacuum" .directStatement] },
    { id := .inferElectricConfinement
      premises := [.dualQEDRealization, .monopoleCondensation]
      conclusion := .confinement
      inference := .logicalComposition
      justification := .physicalPrinciple
      sources :=
        [section5
          "condensation of the locally represented monopole sector induces electric confinement"
          .directStatement] },
    { id := .deriveDyonCondensation
      premises := [.masslessParticleHypothesis, .n1Deformation]
      conclusion := .dyonCondensation
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "Z2-related dyon vacuum" .directStatement] },
    { id := .countTwoVacua
      premises :=
        [.masslessParticleHypothesis,
         .monopoleCondensation, .dyonCondensation]
      conclusion := .twoVacua
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5 "two isolated vacua" .directStatement] },
    { id := .matchChiralBreaking
      premises := []
      conclusion := .chiralBreaking
      inference := .introduce
      justification := .physicalPrinciple
      sources :=
        [section5 "microscopic Z4 to Z2 breaking and its effective realization"
          .directStatement] },
    { id := .allowSpectrumJumping
      premises := [.bpsMasses]
      conclusion := .spectrumJumping
      inference := .obstruction
      justification := .physicalPrinciple
      sources := [section4 "curve of marginal stability" .directStatement] },
    { id := .rejectGlobalSpectrumInvariance
      premises := [.spectrumJumping]
      conclusion := .spectrumNotGloballyInvariant
      inference := .obstruction
      justification := .paperDerivation
      sources := [section6 "monodromy does not globally preserve spectrum" .directStatement] },
    { id := .identifySemiclassicalSpectrum
      premises := []
      conclusion := .semiclassicalSpectrum
      inference := .introduce
      justification := .importedResult
      sources :=
        [section4
          "semiclassical BPS monopole and dyon states with the explicit signed Bogomolny equation and boundary-energy saturation from eq. (4.18), finite-energy localization, SU(2)-to-U(1) breaking, asymptotic Higgs winding, and quantized flux imported from the cited classical construction"
          .reconstructedStep,
         section6 "required states exist in the semiclassical region"
          .directStatement] },
    { id := .continueAlongRealAxis
      premises := []
      conclusion := .realAxisNoJump
      inference := .computation
      justification := .paperDerivation
      sources := [section6 "period reality properties on real axis" .directStatement] },
    { id := .importBranchContinuity
      premises := []
      conclusion := .branchContinuity
      inference := .transport
      justification := .physicalPrinciple
      sources :=
        [section6
          "BPS identity evolves continuously when no jumping curve is crossed"
          .directStatement] },
    { id := .supportSingularityParticles
      premises :=
        [.semiclassicalSpectrum, .realAxisNoJump,
         .branchContinuity, .masslessParticleHypothesis]
      conclusion := .semiclassicalSupport
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section6 "continuation from semiclassical particles" .directStatement] } ]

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

def localDualityAndBPSRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localDualityAndBPS
    kind := .localEffectiveDescription
    dependsOn := []
    steps :=
      [.specifyTheory, .identifyMetricObstruction,
       .establishAsymptoticFreedom, .identifyQuantumZ2Symmetry,
       .identifyChargeDictionary, .importQuantumCentralChargeFormula,
       .deriveBPSMassFormula]
    outputs :=
      [.theorySetup, .metricObstruction,
       .asymptoticFreedom, .quantumZ2Symmetry,
       .chargeDictionary, .centralChargeFormula, .bpsMasses] }

def singularityReconstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .singularityReconstruction
    kind := .hypothesisDrivenReconstruction
    dependsOn := [.localDualityAndBPS]
    steps :=
      [.computeInfinityMonodromy, .assumeMinimalSingularities,
       .hypothesizeMasslessMonopoleAndDyon,
       .deriveVanishingPeriods,
       .excludeCommonLocalDescription,
       .passToWeakMagneticVariables,
       .computeMonopoleMonodromy, .assembleInfraredMonopoleSector,
       .composeThreeMonodromies,
       .identifyDyonMonodromy]
    outputs :=
      [.infinityMonodromy, .minimalSingularities,
       .masslessParticleHypothesis, .vanishingPeriods,
       .localityObstruction,
       .weakMagneticDescription, .monopoleMonodromy,
       .infraredMonopoleSector,
       .monodromyConsistency, .dyonMonodromy] }

def exactSolutionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSolution
    kind := .exactPeriodSolution
    dependsOn := [.singularityReconstruction]
    steps :=
      [.constructEllipticCurveFamily, .locateFiniteCurveSingularities,
       .selectSeibergWittenDifferential,
       .differentiateSelectedDifferential,
       .identifyElectricMagneticPeriods,
       .constructEllipticCurvePeriods, .concludeExactSolution]
    outputs :=
      [.curveEquation, .finiteCurveSingularities,
       .selectedDifferential, .holomorphicDerivative,
       .curvePeriods, .ellipticCurveCalculation, .exactSolution] }

def confinementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .confinement
    kind := .deformationAndConfinement
    dependsOn := [.singularityReconstruction]
    steps :=
      [.addN1MassDeformation, .identifyDualQEDMatter,
       .connectDualQEDMatterToInfraredSector,
       .fixExactSuperpotential, .solveVacuumEquations,
       .locateVacuumAtMonopolePoint, .deriveMonopoleCondensation,
       .applyMagneticHiggsMechanism, .deriveMassGap,
       .inferElectricConfinement]
    outputs :=
      [.n1Deformation, .dualQEDMatter, .dualQEDRealization,
       .exactSuperpotential, .vacuumEquations,
       .vacuumAtMonopolePoint, .monopoleCondensation,
       .magneticHiggs, .massGap, .confinement] }

def vacuumMatchingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vacuumMatching
    kind := .symmetryAndVacuumCheck
    dependsOn := [.confinement]
    steps :=
      [.deriveDyonCondensation, .countTwoVacua,
       .matchChiralBreaking]
    outputs := [.twoVacua, .chiralBreaking] }

def spectrumCaveatRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectrumCaveat
    kind := .spectrumScope
    dependsOn := [.singularityReconstruction]
    steps :=
      [.allowSpectrumJumping, .rejectGlobalSpectrumInvariance,
       .identifySemiclassicalSpectrum, .continueAlongRealAxis,
       .importBranchContinuity, .supportSingularityParticles]
    outputs :=
      [.spectrumJumping, .spectrumNotGloballyInvariant,
       .semiclassicalSupport] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [localDualityAndBPSRoute, singularityReconstructionRoute,
   exactSolutionRoute, confinementRoute, vacuumMatchingRoute,
   spectrumCaveatRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Seiberg-Witten 1994: Exact Low-Energy Theory, Monopole Condensation, and Confinement"
    sources :=
      [originalPaper "arXiv v1, submitted July 15, 1994"
        .directStatement]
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

end PhysicsLogic.Papers.SeibergWitten1994
