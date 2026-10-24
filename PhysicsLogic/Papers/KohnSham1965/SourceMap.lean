import PhysicsLogic.Logic.Route

/-!
# Kohn-Sham 1965 Source Map

This auxiliary module records primary-source provenance and paper order for
the proposition-valued formalization in
`PhysicsLogic.Papers.KohnSham1965`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KohnSham1965

open PhysicsLogic.Logic

inductive Atom where
  | exactGroundStateSetup
  | hohenbergKohnVariationalFoundation
  | sharedGroundDensityVariationalPrinciple

  | exactUniversalDecomposition
  | localExchangeCorrelationFormula
  | localStationarity
  | occupiedCount
  | localStationarityCalculation
  | localEffectivePotentialEquation
  | localOneElectronEquations
  | densityFromOccupiedOrbitals
  | selectedLocalOrbitalAdmissibility
  | localReferenceGauge
  | localSelfConsistentSolution
  | localElectronNormalization
  | localEnergyCalculation
  | localTotalEnergyFormula
  | slaterExchangeCalculation
  | slaterExchangeComparison

  | slowlyVaryingDensity
  | highDensity
  | slowVariationAccuracyCalculation
  | highDensityAccuracyCalculation
  | densityCorrectThroughSecondGradientOrder
  | highDensityApproximationReliable
  | finiteRapidSurfaceSetup
  | surfaceLimitationAssessment
  | surfaceApproximationFailure
  | largeGapSetup
  | largeGapLimitationAssessment
  | largeGapApproximationFailure

  | nonlocalExchangeDecomposition
  | nonlocalOccupiedCount
  | nonlocalStationarity
  | nonlocalStationarityCalculation
  | nonlocalSelfConsistentSolution
  | nonlocalEnergyCalculation
  | nonlocalTotalEnergyFormula
  | nonlocalSurfaceAssessment
  | nonlocalExchangeSurfaceImproved
  | localCorrelationSurfaceCaveat

  | finiteTemperatureFoundation
  | exactThermalDecomposition
  | localThermalExchangeCorrelationFormula
  | thermalStationarity
  | thermalStationarityCalculation
  | thermalSelfConsistentSolution
  | lowTemperatureRegime
  | lowTemperatureSpecificHeatCalculation
  | lowTemperatureSpecificHeatFormula

  | weakFieldSpinSetup
  | spinResponseCalculation
  | linearizedSpinResponseEquation
  | susceptibilityFromInverseKernel
  | localSpinKernelApproximation

  | infiniteRapidOscillationSetup
  | smallDensityModification
  | beyondRPAKernelUnavailable
  | rapidOscillationCorrectionCalculation
  | firstOrderEnergyCorrectionCalculation
  | correctedExchangeCorrelationEquation
  | correctedPotentialEquation
  | firstOrderEnergyCorrectionEquation

  | exactExchangeCorrelationFunctionalDerivative
  | exactOneParticleCalculation
  | exactOneParticleFormulation
  | exactTotalEnergyFormula
  | explicitExactPotentialNotKnown
  | exactFormulationRetainsExplicitPotentialObligation
deriving DecidableEq, Repr

inductive ClaimId where
  | exactSetup
  | hkFoundation
  | sharedVariational

  | universalDecomposition
  | localXCFormula
  | localStationary
  | occupiedCount
  | localCalculation
  | localEffectivePotential
  | localOrbitalEquations
  | localDensityReconstruction
  | localOrbitalAdmissibility
  | localGauge
  | localSolution
  | localNormalization
  | localEnergyCalculation
  | localEnergyFormula
  | slaterCalculation
  | slaterComparison

  | slowlyVarying
  | highDensity
  | slowAccuracyCalculation
  | highAccuracyCalculation
  | secondGradientAccuracy
  | highDensityReliability
  | surfaceSetup
  | surfaceAssessment
  | surfaceFailure
  | largeGap
  | largeGapAssessment
  | largeGapFailure

  | nonlocalDecomposition
  | nonlocalOccupiedCount
  | nonlocalStationary
  | nonlocalCalculation
  | nonlocalSolution
  | nonlocalEnergyCalculation
  | nonlocalEnergyFormula
  | nonlocalAssessment
  | nonlocalSurfaceImproved
  | correlationSurfaceCaveat

  | thermalFoundation
  | thermalDecomposition
  | thermalLocalFormula
  | thermalStationary
  | thermalCalculation
  | thermalSolution
  | lowTemperature
  | specificHeatCalculation
  | specificHeatFormula

  | spinSetup
  | spinCalculation
  | spinResponseEquation
  | susceptibility
  | localSpinKernel

  | rapidSetup
  | smallModification
  | kernelUnavailable
  | rapidCalculation
  | correctionEnergyCalculation
  | correctedXC
  | correctedPotential
  | firstOrderEnergy

  | exactFunctional
  | exactCalculation
  | exactFormulation
  | exactEnergyFormula
  | explicitPotentialUnknown
  | explicitPotentialObligation
deriving DecidableEq, Repr

inductive StepId where
  | stateExactSetup
  | stateHkFoundation
  | realizeSharedVariational

  | stateUniversalDecomposition
  | stateLocalXCFormula
  | stateLocalStationary
  | stateOccupiedCount
  | stateLocalCalculation
  | deriveLocalEffectivePotential
  | deriveLocalOrbitalEquations
  | deriveLocalDensityReconstruction
  | deriveLocalOrbitalAdmissibility
  | deriveLocalGauge
  | deriveLocalSolution
  | deriveLocalNormalization
  | stateLocalEnergyCalculation
  | deriveLocalEnergyFormula
  | stateSlaterCalculation
  | deriveSlaterComparison

  | stateSlowlyVarying
  | stateHighDensity
  | stateSlowAccuracyCalculation
  | stateHighAccuracyCalculation
  | deriveSecondGradientAccuracy
  | deriveHighDensityReliability
  | stateSurfaceSetup
  | stateSurfaceAssessment
  | deriveSurfaceFailure
  | stateLargeGap
  | stateLargeGapAssessment
  | deriveLargeGapFailure

  | stateNonlocalDecomposition
  | stateNonlocalOccupiedCount
  | stateNonlocalStationary
  | stateNonlocalCalculation
  | deriveNonlocalSolution
  | stateNonlocalEnergyCalculation
  | deriveNonlocalEnergyFormula
  | stateNonlocalAssessment
  | deriveNonlocalSurfaceImproved
  | deriveCorrelationSurfaceCaveat

  | stateThermalFoundation
  | stateThermalDecomposition
  | stateThermalLocalFormula
  | stateThermalStationary
  | stateThermalCalculation
  | deriveThermalSolution
  | stateLowTemperature
  | stateSpecificHeatCalculation
  | deriveSpecificHeatFormula

  | stateSpinSetup
  | stateSpinCalculation
  | deriveSpinResponseEquation
  | deriveSusceptibility
  | deriveLocalSpinKernel

  | stateRapidSetup
  | stateSmallModification
  | stateKernelUnavailable
  | stateRapidCalculation
  | stateCorrectionEnergyCalculation
  | deriveCorrectedXC
  | deriveCorrectedPotential
  | deriveFirstOrderEnergy

  | stateExactFunctional
  | stateExactCalculation
  | deriveExactFormulation
  | deriveExactEnergyFormula
  | stateExplicitPotentialUnknown
  | deriveExplicitPotentialObligation
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "W. Kohn and L. J. Sham, Self-Consistent Equations Including Exchange and Correlation Effects (1965)"
    locator := locator
    relation := relation }

def source
    (page description : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ page ++ ", " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (page description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [source page description relation] }

def claims : List (Claim ClaimId Atom) :=
  [ paperClaim .exactSetup .exactGroundStateSetup .setupPremise
      "A1133" "selected interacting ground state and fixed particle number"
      .normalizedStatement,
    paperClaim .hkFoundation .hohenbergKohnVariationalFoundation
      .setupPremise "A1133"
      "equation (2.1) and its minimum at the correct density"
      .directStatement,
    paperClaim .sharedVariational
      .sharedGroundDensityVariationalPrinciple .mainConclusion
      "A1133" "exact density-functional variational input"
      .reconstructedStep,

    paperClaim .universalDecomposition .exactUniversalDecomposition
      .termDefinition "A1133" "equation (2.2), G equals T_s plus E_xc",
    paperClaim .localXCFormula .localExchangeCorrelationFormula
      .setupPremise "A1133" "local uniform-gas approximation (2.3)",
    paperClaim .localStationary .localStationarity .setupPremise
      "A1133-A1134"
      "stationarity under the fixed-particle-number condition (2.4)-(2.5)",
    paperClaim .occupiedCount .occupiedCount .setupPremise
      "A1134" "occupied orbital count equals the electron number",
    paperClaim .localCalculation .localStationarityCalculation
      .intermediate "A1133-A1134"
      "component functional derivatives, a noninteracting ground-state reference, and fixed-number variational separation"
      .reconstructedStep,
    paperClaim .localEffectivePotential .localEffectivePotentialEquation
      .intermediate "A1134" "local effective potential (2.6)-(2.7)",
    paperClaim .localOrbitalEquations .localOneElectronEquations
      .mainConclusion "A1134" "self-consistent one-electron equations (2.8)",
    paperClaim .localDensityReconstruction .densityFromOccupiedOrbitals
      .mainConclusion "A1134" "density reconstruction (2.9)",
    paperClaim .localOrbitalAdmissibility .selectedLocalOrbitalAdmissibility
      .intermediate "A1133-A1134"
      "orthonormal ground-reference spin orbitals and a defined local functional on admitted density variations"
      .normalizedStatement,
    paperClaim .localGauge .localReferenceGauge .intermediate "A1134"
      "fixed-particle-number variation identifies the effective potential up to an additive constant"
      .reconstructedStep,
    paperClaim .localSolution .localSelfConsistentSolution
      .mainConclusion "A1134" "closed Hartree-like self-consistent system",
    paperClaim .localNormalization .localElectronNormalization
      .mainConclusion "A1133-A1134"
      "normalized occupied spin orbitals give a nonnegative density with integral equal to the positive electron number"
      .reconstructedStep,
    paperClaim .localEnergyCalculation .localEnergyCalculation
      .intermediate "A1134" "integrability of the orbital Hamiltonian and density-weighted energy terms"
      .reconstructedStep,
    paperClaim .localEnergyFormula .localTotalEnergyFormula
      .mainConclusion "A1134" "total-energy formula (2.10)",
    paperClaim .slaterCalculation .slaterExchangeCalculation
      .intermediate "A1134-A1135"
      "comparison of the local exchange formulas"
      .reconstructedStep,
    paperClaim .slaterComparison .slaterExchangeComparison
      .mainConclusion "A1135"
      "Kohn-Sham exchange potential is smaller than Slater's by factor 2/3",

    paperClaim .slowlyVarying .slowlyVaryingDensity .setupPremise
      "A1134" "slow-density-variation regime",
    paperClaim .highDensity .highDensity .setupPremise
      "A1135" "high-density regime r_s/a_0 much less than one",
    paperClaim .slowAccuracyCalculation
      .slowVariationAccuracyCalculation .intermediate
      "A1134 and Appendix I, A1137-A1138"
      "gradient expansion and Coulomb-range accuracy calculation"
      .reconstructedStep,
    paperClaim .highAccuracyCalculation
      .highDensityAccuracyCalculation .intermediate "A1135"
      "exchange-correlation error is small relative to kinetic energy"
      .reconstructedStep,
    paperClaim .secondGradientAccuracy
      .densityCorrectThroughSecondGradientOrder .mainConclusion
      "A1134 and A1138" "density is correct through second gradient order",
    paperClaim .highDensityReliability
      .highDensityApproximationReliable .mainConclusion "A1135"
      "local scheme becomes exact in the high-density limit",
    paperClaim .surfaceSetup .finiteRapidSurfaceSetup .setupPremise
      "A1133 and A1135"
      "finite system with rapid surface or overlap-region density change",
    paperClaim .surfaceAssessment .surfaceLimitationAssessment
      .setupPremise "A1133 and A1135"
      "boundary and rapid-variation error assessment",
    paperClaim .surfaceFailure .surfaceApproximationFailure
      .mainConclusion "A1135"
      "local approximation has no validity in the surface region",
    paperClaim .largeGap .largeGapSetup .setupPremise "A1135"
      "large-gap-insulator regime",
    paperClaim .largeGapAssessment .largeGapLimitationAssessment
      .setupPremise "A1135"
      "homogeneous-gas correlation is too large for a large-gap insulator",
    paperClaim .largeGapFailure .largeGapApproximationFailure
      .mainConclusion "A1135"
      "local correlation approximation is unreliable in that regime",

    paperClaim .nonlocalDecomposition .nonlocalExchangeDecomposition
      .setupPremise "A1135" "distinct approximate ansatz (2.21) with Fock exchange and local correlation, not an identity for the exact universal functional",
    paperClaim .nonlocalOccupiedCount .nonlocalOccupiedCount
      .setupPremise "A1135-A1136"
      "occupied orbital count for the alternative equations (2.22)-(2.24)",
    paperClaim .nonlocalStationary .nonlocalStationarity .setupPremise
      "A1135-A1136" "stationarity of the Hartree-Fock-like ansatz",
    paperClaim .nonlocalCalculation .nonlocalStationarityCalculation
      .intermediate "A1135-A1136"
      "variation yielding equations (2.22)-(2.25)"
      .reconstructedStep,
    paperClaim .nonlocalSolution .nonlocalSelfConsistentSolution
      .mainConclusion "A1135-A1136"
      "Hartree-Fock-like self-consistent equations with correlation",
    paperClaim .nonlocalEnergyCalculation .nonlocalEnergyCalculation
      .intermediate "A1135-A1136"
      "integrable Fock contraction of the selected density matrix and the local correlation potential"
      .reconstructedStep,
    paperClaim .nonlocalEnergyFormula .nonlocalTotalEnergyFormula
      .mainConclusion "A1136"
      "equation (2.25), including exchange contraction and Hartree and correlation corrections",
    paperClaim .nonlocalAssessment .nonlocalSurfaceAssessment
      .setupPremise "A1136" "qualitative surface comparison",
    paperClaim .nonlocalSurfaceImproved
      .nonlocalExchangeSurfaceImproved .mainConclusion "A1136"
      "nonlocal exchange improves the atomic surface behavior",
    paperClaim .correlationSurfaceCaveat
      .localCorrelationSurfaceCaveat .mainConclusion "A1136"
      "correlation remains inadequately described near the surface",

    paperClaim .thermalFoundation .finiteTemperatureFoundation
      .setupPremise "A1136" "Mermin grand-canonical minimum for the separate exact density at fixed temperature and chemical potential",
    paperClaim .thermalDecomposition .exactThermalDecomposition
      .termDefinition "A1136" "finite-temperature decomposition (3.2)-(3.3)",
    paperClaim .thermalLocalFormula
      .localThermalExchangeCorrelationFormula .setupPremise "A1136"
      "local uniform-gas free-energy approximation (3.4)",
    paperClaim .thermalStationary .thermalStationarity .setupPremise
      "A1136" "stationarity of the grand-potential functional",
    paperClaim .thermalCalculation .thermalStationarityCalculation
      .intermediate "A1136"
      "complex spectral reference, mean-number calibration, functional derivatives, and unrestricted density-variation separation"
      .reconstructedStep,
    paperClaim .thermalSolution .thermalSelfConsistentSolution
      .mainConclusion "A1136-A1137"
      "equations (3.8)-(3.9) with actual Gibbs occupations, a countable complete spectral reference, and calibrated mean number",
    paperClaim .lowTemperature .lowTemperatureRegime .setupPremise
      "A1136-A1137" "controlled component remainders and their temperature derivatives in the resolved density-of-states regime",
    paperClaim .specificHeatCalculation
      .lowTemperatureSpecificHeatCalculation .intermediate "A1136-A1137"
      "fixed-number thermal reference path, actual free-energy calculus, and differentiable component remainders; printed signs (3.13) and (3.15) are audited separately"
      .reconstructedStep,
    paperClaim .specificHeatFormula .lowTemperatureSpecificHeatFormula
      .mainConclusion "A1137" "controlled leading specific-heat coefficient (3.16)-(3.17), with physical reference and fixed-number domain",

    paperClaim .spinSetup .weakFieldSpinSetup .setupPremise "A1137"
      "paramagnetic zero-field density, weak field, and small magnetization",
    paperClaim .spinCalculation .spinResponseCalculation
      .intermediate "A1137"
      "quadratic magnetization expansion and kernel inversion"
      .reconstructedStep,
    paperClaim .spinResponseEquation .linearizedSpinResponseEquation
      .mainConclusion "A1137" "linearized magnetic Euler equation (4.4)",
    paperClaim .susceptibility .susceptibilityFromInverseKernel
      .mainConclusion "A1137" "susceptibility from inverse kernel (4.5)-(4.6)",
    paperClaim .localSpinKernel .localSpinKernelApproximation
      .mainConclusion "A1137"
      "local uniform-gas susceptibility correction (4.8)-(4.9)",

    paperClaim .rapidSetup .infiniteRapidOscillationSetup .setupPremise
      "A1138" "infinite system with short-wavelength quantum density oscillations",
    paperClaim .smallModification .smallDensityModification
      .setupPremise "A1138"
      "correction changes the self-consistent density only slightly",
    paperClaim .kernelUnavailable .beyondRPAKernelUnavailable
      .setupPremise "A1138"
      "reliable beyond-RPA kernel estimates are not available",
    paperClaim .rapidCalculation .rapidOscillationCorrectionCalculation
      .intermediate "A1138"
      "partial summation, corrected squared density difference, and potential variation (A2.1)-(A2.3)"
      .reconstructedStep,
    paperClaim .correctionEnergyCalculation
      .firstOrderEnergyCorrectionCalculation .intermediate "A1138"
      "stationary-property first-order energy evaluation"
      .reconstructedStep,
    paperClaim .correctedXC .correctedExchangeCorrelationEquation
      .mainConclusion "A1138" "corrected exchange-correlation functional with squared two-point density difference (A2.2; correction to HK equation 83)",
    paperClaim .correctedPotential .correctedPotentialEquation
      .mainConclusion "A1138" "additional effective potential (A2.3)",
    paperClaim .firstOrderEnergy .firstOrderEnergyCorrectionEquation
      .mainConclusion "A1138"
      "conditional energy correction on the unmodified density",

    paperClaim .exactFunctional
      .exactExchangeCorrelationFunctionalDerivative .setupPremise
      "A1138, note added in proof"
      "the selected exact potential is the derivative of the same exact exchange-correlation functional on admitted density variations"
      .normalizedStatement,
    paperClaim .exactCalculation .exactOneParticleCalculation
      .intermediate "A1138, note added in proof"
      "exact functional variation into one-electron equations"
      .reconstructedStep,
    paperClaim .exactFormulation .exactOneParticleFormulation
      .mainConclusion "A1138, note added in proof"
      "exact density and total energy from formally exact self-consistent equations",
    paperClaim .exactEnergyFormula .exactTotalEnergyFormula
      .mainConclusion "A1138, note added in proof"
      "exact orbital-sum energy with Hartree and exact exchange-correlation potential corrections"
      .reconstructedStep,
    paperClaim .explicitPotentialUnknown
      .explicitExactPotentialNotKnown .setupPremise
      "A1138, note added in proof"
      "explicit potential requires knowing the full many-body functional",
    paperClaim .explicitPotentialObligation
      .exactFormulationRetainsExplicitPotentialObligation
      .mainConclusion "A1138, note added in proof"
      "formal exactness does not remove the explicit-functional obligation"
      .reconstructedStep ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateExactSetup
      premises := []
      conclusion := .exactSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateHkFoundation
      premises := []
      conclusion := .hkFoundation
      inference := .introduce
      justification := .importedResult },
    { id := .realizeSharedVariational
      premises := [.exactSetup, .hkFoundation]
      conclusion := .sharedVariational
      inference := .transport
      justification := .paperDerivation },

    { id := .stateUniversalDecomposition
      premises := []
      conclusion := .universalDecomposition
      inference := .introduce
      justification := .definition },
    { id := .stateLocalXCFormula
      premises := []
      conclusion := .localXCFormula
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateLocalStationary
      premises := []
      conclusion := .localStationary
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateOccupiedCount
      premises := []
      conclusion := .occupiedCount
      inference := .introduce
      justification := .definition },
    { id := .stateLocalCalculation
      premises := []
      conclusion := .localCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveLocalEffectivePotential
      premises :=
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
      conclusion := .localEffectivePotential
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLocalOrbitalEquations
      premises :=
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
      conclusion := .localOrbitalEquations
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLocalDensityReconstruction
      premises :=
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
      conclusion := .localDensityReconstruction
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLocalOrbitalAdmissibility
      premises :=
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
      conclusion := .localOrbitalAdmissibility
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveLocalGauge
      premises :=
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
      conclusion := .localGauge
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLocalSolution
      premises :=
        [.localEffectivePotential, .localOrbitalEquations,
          .localDensityReconstruction, .occupiedCount,
          .localOrbitalAdmissibility, .localGauge]
      conclusion := .localSolution
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveLocalNormalization
      premises := [.localSolution]
      conclusion := .localNormalization
      inference := .computation
      justification := .paperDerivation },
    { id := .stateLocalEnergyCalculation
      premises := []
      conclusion := .localEnergyCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveLocalEnergyFormula
      premises := [.localSolution, .localEnergyCalculation]
      conclusion := .localEnergyFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .stateSlaterCalculation
      premises := []
      conclusion := .slaterCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveSlaterComparison
      premises := [.slaterCalculation]
      conclusion := .slaterComparison
      inference := .computation
      justification := .paperDerivation },

    { id := .stateSlowlyVarying
      premises := []
      conclusion := .slowlyVarying
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateHighDensity
      premises := []
      conclusion := .highDensity
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateSlowAccuracyCalculation
      premises := []
      conclusion := .slowAccuracyCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .stateHighAccuracyCalculation
      premises := []
      conclusion := .highAccuracyCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveSecondGradientAccuracy
      premises := [.localSolution, .slowlyVarying, .slowAccuracyCalculation]
      conclusion := .secondGradientAccuracy
      inference := .approximation
      justification := .controlledApproximation },
    { id := .deriveHighDensityReliability
      premises := [.localSolution, .highDensity, .highAccuracyCalculation]
      conclusion := .highDensityReliability
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateSurfaceSetup
      premises := []
      conclusion := .surfaceSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateSurfaceAssessment
      premises := []
      conclusion := .surfaceAssessment
      inference := .introduce
      justification := .authorExpectation },
    { id := .deriveSurfaceFailure
      premises := [.surfaceSetup, .surfaceAssessment]
      conclusion := .surfaceFailure
      inference := .logicalComposition
      justification := .authorExpectation },
    { id := .stateLargeGap
      premises := []
      conclusion := .largeGap
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateLargeGapAssessment
      premises := []
      conclusion := .largeGapAssessment
      inference := .introduce
      justification := .authorExpectation },
    { id := .deriveLargeGapFailure
      premises := [.largeGap, .largeGapAssessment]
      conclusion := .largeGapFailure
      inference := .logicalComposition
      justification := .authorExpectation },

    { id := .stateNonlocalDecomposition
      premises := []
      conclusion := .nonlocalDecomposition
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateNonlocalOccupiedCount
      premises := []
      conclusion := .nonlocalOccupiedCount
      inference := .introduce
      justification := .definition },
    { id := .stateNonlocalStationary
      premises := []
      conclusion := .nonlocalStationary
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateNonlocalCalculation
      premises := []
      conclusion := .nonlocalCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveNonlocalSolution
      premises :=
        [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
          .nonlocalOccupiedCount, .nonlocalCalculation]
      conclusion := .nonlocalSolution
      inference := .computation
      justification := .paperDerivation },
    { id := .stateNonlocalEnergyCalculation
      premises := []
      conclusion := .nonlocalEnergyCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveNonlocalEnergyFormula
      premises := [.nonlocalSolution, .nonlocalEnergyCalculation]
      conclusion := .nonlocalEnergyFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .stateNonlocalAssessment
      premises := []
      conclusion := .nonlocalAssessment
      inference := .introduce
      justification := .authorExpectation },
    { id := .deriveNonlocalSurfaceImproved
      premises := [.nonlocalSolution, .nonlocalAssessment]
      conclusion := .nonlocalSurfaceImproved
      inference := .logicalComposition
      justification := .authorExpectation },
    { id := .deriveCorrelationSurfaceCaveat
      premises := [.nonlocalSolution, .nonlocalAssessment]
      conclusion := .correlationSurfaceCaveat
      inference := .logicalComposition
      justification := .authorExpectation },

    { id := .stateThermalFoundation
      premises := []
      conclusion := .thermalFoundation
      inference := .introduce
      justification := .importedResult },
    { id := .stateThermalDecomposition
      premises := []
      conclusion := .thermalDecomposition
      inference := .introduce
      justification := .definition },
    { id := .stateThermalLocalFormula
      premises := []
      conclusion := .thermalLocalFormula
      inference := .approximation
      justification := .controlledApproximation },
    { id := .stateThermalStationary
      premises := []
      conclusion := .thermalStationary
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateThermalCalculation
      premises := []
      conclusion := .thermalCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveThermalSolution
      premises := [.thermalStationary, .thermalCalculation]
      conclusion := .thermalSolution
      inference := .computation
      justification := .paperDerivation },
    { id := .stateLowTemperature
      premises := []
      conclusion := .lowTemperature
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateSpecificHeatCalculation
      premises := []
      conclusion := .specificHeatCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveSpecificHeatFormula
      premises := [.lowTemperature, .specificHeatCalculation]
      conclusion := .specificHeatFormula
      inference := .computation
      justification := .controlledApproximation },

    { id := .stateSpinSetup
      premises := []
      conclusion := .spinSetup
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateSpinCalculation
      premises := []
      conclusion := .spinCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveSpinResponseEquation
      premises := [.spinSetup, .spinCalculation]
      conclusion := .spinResponseEquation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveSusceptibility
      premises := [.spinSetup, .spinCalculation]
      conclusion := .susceptibility
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLocalSpinKernel
      premises := [.spinSetup, .spinCalculation]
      conclusion := .localSpinKernel
      inference := .approximation
      justification := .controlledApproximation },

    { id := .stateRapidSetup
      premises := []
      conclusion := .rapidSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateSmallModification
      premises := []
      conclusion := .smallModification
      inference := .introduce
      justification := .controlledApproximation },
    { id := .stateKernelUnavailable
      premises := []
      conclusion := .kernelUnavailable
      inference := .introduce
      justification := .openObligation },
    { id := .stateRapidCalculation
      premises := []
      conclusion := .rapidCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .stateCorrectionEnergyCalculation
      premises := []
      conclusion := .correctionEnergyCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveCorrectedXC
      premises := [.rapidSetup, .rapidCalculation]
      conclusion := .correctedXC
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveCorrectedPotential
      premises := [.rapidSetup, .rapidCalculation]
      conclusion := .correctedPotential
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveFirstOrderEnergy
      premises :=
        [.correctedXC, .smallModification, .correctionEnergyCalculation]
      conclusion := .firstOrderEnergy
      inference := .approximation
      justification := .controlledApproximation },

    { id := .stateExactFunctional
      premises := []
      conclusion := .exactFunctional
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .stateExactCalculation
      premises := []
      conclusion := .exactCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveExactFormulation
      premises :=
        [.hkFoundation, .universalDecomposition, .exactSetup,
          .exactFunctional, .exactCalculation]
      conclusion := .exactFormulation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveExactEnergyFormula
      premises := [.exactFormulation]
      conclusion := .exactEnergyFormula
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .stateExplicitPotentialUnknown
      premises := []
      conclusion := .explicitPotentialUnknown
      inference := .introduce
      justification := .openObligation },
    { id := .deriveExplicitPotentialObligation
      premises := [.exactFormulation, .explicitPotentialUnknown]
      conclusion := .explicitPotentialObligation
      inference := .logicalComposition
      justification := .paperDerivation } ]

def stepSources : StepId → List SourceRef
  | .stateExactSetup =>
      [source "A1133" "select the physical ground-state density"
        .reconstructedStep]
  | .stateHkFoundation =>
      [source "A1133" "import the Hohenberg-Kohn minimum principle"
        .reconstructedStep]
  | .realizeSharedVariational =>
      [source "A1133" "expose attainment and density-domain minimization"
        .reconstructedStep]
  | .stateUniversalDecomposition =>
      [source "A1133" "state equation (2.2)" .reconstructedStep]
  | .stateLocalXCFormula =>
      [source "A1133" "state approximation (2.3)" .reconstructedStep]
  | .stateLocalStationary =>
      [source "A1133-A1134" "impose equations (2.4)-(2.5)"
        .reconstructedStep]
  | .stateOccupiedCount =>
      [source "A1134" "select the occupied orbitals" .reconstructedStep]
  | .stateLocalCalculation =>
      [source "A1133-A1134" "supply component derivatives, the noninteracting reference, and fixed-number separation"
        .reconstructedStep]
  | .deriveLocalEffectivePotential =>
      [source "A1134" "derive equations (2.6)-(2.7)" .reconstructedStep]
  | .deriveLocalOrbitalEquations =>
      [source "A1134" "derive equation (2.8)" .reconstructedStep]
  | .deriveLocalDensityReconstruction =>
      [source "A1134" "derive equation (2.9)" .reconstructedStep]
  | .deriveLocalOrbitalAdmissibility =>
      [source "A1133-A1134" "retain the normalized noninteracting ground-state orbital realization"
        .reconstructedStep]
  | .deriveLocalGauge =>
      [source "A1134" "compare the two Euler equations on fixed-number variations"
        .reconstructedStep]
  | .deriveLocalSolution =>
      [source "A1134" "assemble the self-consistent system"
        .reconstructedStep]
  | .deriveLocalNormalization =>
      [source "A1133-A1134" "integrate the occupied complex-orbital density with the spin sum"
        .reconstructedStep]
  | .stateLocalEnergyCalculation =>
      [source "A1134" "supply integrability for the actual Hamiltonian and Coulomb energy means"
        .reconstructedStep]
  | .deriveLocalEnergyFormula =>
      [source "A1134" "derive equation (2.10)" .reconstructedStep]
  | .stateSlaterCalculation =>
      [source "A1134-A1135" "compare equations (2.18)-(2.19)"
        .reconstructedStep]
  | .deriveSlaterComparison =>
      [source "A1135" "derive the factor two-thirds" .reconstructedStep]
  | .stateSlowlyVarying =>
      [source "A1134" "select the slowly varying regime" .reconstructedStep]
  | .stateHighDensity =>
      [source "A1135" "select the high-density regime" .reconstructedStep]
  | .stateSlowAccuracyCalculation =>
      [source "A1134 and A1137-A1138" "supply Appendix-I gradient analysis"
        .reconstructedStep]
  | .stateHighAccuracyCalculation =>
      [source "A1135" "supply high-density scaling" .reconstructedStep]
  | .deriveSecondGradientAccuracy =>
      [source "A1134 and A1138" "derive second-gradient density accuracy"
        .reconstructedStep]
  | .deriveHighDensityReliability =>
      [source "A1135" "derive high-density exactness" .reconstructedStep]
  | .stateSurfaceSetup =>
      [source "A1133 and A1135" "select a rapid finite-system surface"
        .reconstructedStep]
  | .stateSurfaceAssessment =>
      [source "A1135" "state the surface error assessment"
        .directStatement]
  | .deriveSurfaceFailure =>
      [source "A1135" "infer local-approximation failure"
        .reconstructedStep]
  | .stateLargeGap =>
      [source "A1135" "select a large-gap insulator" .reconstructedStep]
  | .stateLargeGapAssessment =>
      [source "A1135" "state the correlation-energy assessment"
        .directStatement]
  | .deriveLargeGapFailure =>
      [source "A1135" "infer large-gap unreliability" .reconstructedStep]
  | .stateNonlocalDecomposition =>
      [source "A1135" "state equation (2.21)" .reconstructedStep]
  | .stateNonlocalOccupiedCount =>
      [source "A1135-A1136"
        "select the occupied orbitals for equations (2.22)-(2.24)"
        .reconstructedStep]
  | .stateNonlocalStationary =>
      [source "A1135-A1136" "impose stationarity" .reconstructedStep]
  | .stateNonlocalCalculation =>
      [source "A1135-A1136" "supply the nonlocal variation"
        .reconstructedStep]
  | .deriveNonlocalSolution =>
      [source "A1135-A1136" "derive equations (2.22)-(2.24) with the selected kinetic and exchange identification"
        .reconstructedStep]
  | .stateNonlocalEnergyCalculation =>
      [source "A1135-A1136" "supply integrable Fock contraction for the actual occupied density matrix"
        .reconstructedStep]
  | .deriveNonlocalEnergyFormula =>
      [source "A1136" "derive the orbital-energy rearrangement (2.25)"
        .reconstructedStep]
  | .stateNonlocalAssessment =>
      [source "A1136" "state the qualitative surface assessment"
        .directStatement]
  | .deriveNonlocalSurfaceImproved =>
      [source "A1136" "infer improved exchange surface behavior"
        .reconstructedStep]
  | .deriveCorrelationSurfaceCaveat =>
      [source "A1136" "retain the correlation caveat" .reconstructedStep]
  | .stateThermalFoundation =>
      [source "A1136" "import Mermin's finite-temperature result"
        .reconstructedStep]
  | .stateThermalDecomposition =>
      [source "A1136" "state equations (3.2)-(3.3)" .reconstructedStep]
  | .stateThermalLocalFormula =>
      [source "A1136" "state equation (3.4)" .reconstructedStep]
  | .stateThermalStationary =>
      [source "A1136" "impose thermal stationarity" .reconstructedStep]
  | .stateThermalCalculation =>
      [source "A1136" "supply the actual noninteracting reference and unrestricted grand-potential variations"
        .reconstructedStep]
  | .deriveThermalSolution =>
      [source "A1136-A1137" "derive equations (3.8)-(3.9)"
        .reconstructedStep]
  | .stateLowTemperature =>
      [source "A1137" "select the low-temperature regime"
        .reconstructedStep]
  | .stateSpecificHeatCalculation =>
      [source "A1136-A1137" "reconstruct fixed-number calculus and differentiated component estimates; retain the printed-sign consistency audit"
        .reconstructedStep]
  | .deriveSpecificHeatFormula =>
      [source "A1137" "derive equations (3.16)-(3.17)"
        .reconstructedStep]
  | .stateSpinSetup =>
      [source "A1137" "select weak-field paramagnetic data"
        .reconstructedStep]
  | .stateSpinCalculation =>
      [source "A1137" "supply equations (4.2)-(4.9)"
        .reconstructedStep]
  | .deriveSpinResponseEquation =>
      [source "A1137" "derive equation (4.4)" .reconstructedStep]
  | .deriveSusceptibility =>
      [source "A1137" "derive equations (4.5)-(4.6)" .reconstructedStep]
  | .deriveLocalSpinKernel =>
      [source "A1137" "derive equations (4.8)-(4.9)"
        .reconstructedStep]
  | .stateRapidSetup =>
      [source "A1138" "select rapid quantum density oscillations"
        .reconstructedStep]
  | .stateSmallModification =>
      [source "A1138" "assume a small density modification"
        .directStatement]
  | .stateKernelUnavailable =>
      [source "A1138" "record unavailable beyond-RPA kernel data"
        .directStatement]
  | .stateRapidCalculation =>
      [source "A1138" "supply equations (A2.1)-(A2.3), including the corrected squared density difference"
        .reconstructedStep]
  | .stateCorrectionEnergyCalculation =>
      [source "A1138" "supply stationary first-order energy evaluation"
        .reconstructedStep]
  | .deriveCorrectedXC =>
      [source "A1138" "derive equation (A2.2) with the corrected squared two-point density difference" .reconstructedStep]
  | .deriveCorrectedPotential =>
      [source "A1138" "derive equation (A2.3)" .reconstructedStep]
  | .deriveFirstOrderEnergy =>
      [source "A1138" "derive conditional energy correction"
        .reconstructedStep]
  | .stateExactFunctional =>
      [source "A1138, note added in proof" "identify the selected potential with the exact functional derivative"
        .reconstructedStep]
  | .stateExactCalculation =>
      [source "A1138, note added in proof" "supply exact functional variation"
        .reconstructedStep]
  | .deriveExactFormulation =>
      [source "A1138, note added in proof"
        "derive exact density and total-energy reproduction"
        .reconstructedStep]
  | .deriveExactEnergyFormula =>
      [source "A1138, note added in proof" "retain the exact exchange-correlation energy and its actual potential mean"
        .reconstructedStep]
  | .stateExplicitPotentialUnknown =>
      [source "A1138, note added in proof"
        "record the missing explicit many-body functional"
        .directStatement]
  | .deriveExplicitPotentialObligation =>
      [source "A1138, note added in proof"
        "retain the explicit-functional obligation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | exactVariationalFoundation
  | localSelfConsistentEquations
  | accuracyAndScope
  | nonlocalExchangeAlternative
  | finiteTemperatureExtension
  | spinResponseExtension
  | rapidOscillationCorrection
  | exactOneParticleFormulation
deriving DecidableEq, Repr

inductive RouteKind where
  | importedDensityVariationalFoundation
  | localDensityApproximation
  | controlledLimitsAndFailures
  | exactExchangeLocalCorrelation
  | thermalDensityFunctional
  | weakFieldSpinResponse
  | shortWavelengthCorrection
  | formalExactReformulation
deriving DecidableEq, Repr

def exactVariationalFoundationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactVariationalFoundation
    kind := .importedDensityVariationalFoundation
    dependsOn := []
    steps :=
      [.stateExactSetup, .stateHkFoundation,
        .stateUniversalDecomposition, .realizeSharedVariational]
    outputs :=
      [.exactSetup, .hkFoundation, .universalDecomposition,
        .sharedVariational] }

def localSelfConsistentEquationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localSelfConsistentEquations
    kind := .localDensityApproximation
    dependsOn := [.exactVariationalFoundation]
    steps :=
      [.stateLocalXCFormula, .stateLocalStationary, .stateOccupiedCount,
        .stateLocalCalculation, .deriveLocalEffectivePotential,
        .deriveLocalOrbitalEquations, .deriveLocalDensityReconstruction,
        .deriveLocalOrbitalAdmissibility, .deriveLocalGauge,
        .deriveLocalSolution, .deriveLocalNormalization, .stateLocalEnergyCalculation,
        .deriveLocalEnergyFormula, .stateSlaterCalculation,
        .deriveSlaterComparison]
    outputs :=
      [.occupiedCount, .localSolution, .localNormalization, .localEnergyFormula,
        .slaterComparison] }

def accuracyAndScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .accuracyAndScope
    kind := .controlledLimitsAndFailures
    dependsOn := [.localSelfConsistentEquations]
    steps :=
      [.stateSlowlyVarying, .stateHighDensity,
        .stateSlowAccuracyCalculation, .stateHighAccuracyCalculation,
        .deriveSecondGradientAccuracy, .deriveHighDensityReliability,
        .stateSurfaceSetup, .stateSurfaceAssessment,
        .deriveSurfaceFailure, .stateLargeGap,
        .stateLargeGapAssessment, .deriveLargeGapFailure]
    outputs :=
      [.secondGradientAccuracy, .highDensityReliability,
        .surfaceFailure, .largeGapFailure] }

def nonlocalExchangeAlternativeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonlocalExchangeAlternative
    kind := .exactExchangeLocalCorrelation
    dependsOn := [.exactVariationalFoundation]
    steps :=
      [.stateNonlocalOccupiedCount, .stateNonlocalDecomposition,
        .stateNonlocalStationary,
        .stateNonlocalCalculation, .deriveNonlocalSolution,
        .stateNonlocalEnergyCalculation, .deriveNonlocalEnergyFormula,
        .stateNonlocalAssessment, .deriveNonlocalSurfaceImproved,
        .deriveCorrelationSurfaceCaveat]
    outputs :=
      [.nonlocalSolution, .nonlocalEnergyFormula, .nonlocalSurfaceImproved,
        .correlationSurfaceCaveat] }

def finiteTemperatureExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteTemperatureExtension
    kind := .thermalDensityFunctional
    dependsOn := []
    steps :=
      [.stateThermalFoundation, .stateThermalDecomposition,
        .stateThermalLocalFormula, .stateThermalStationary,
        .stateThermalCalculation, .deriveThermalSolution,
        .stateLowTemperature, .stateSpecificHeatCalculation,
        .deriveSpecificHeatFormula]
    outputs := [.thermalSolution, .specificHeatFormula] }

def spinResponseExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinResponseExtension
    kind := .weakFieldSpinResponse
    dependsOn := []
    steps :=
      [.stateSpinSetup, .stateSpinCalculation,
        .deriveSpinResponseEquation, .deriveSusceptibility,
        .deriveLocalSpinKernel]
    outputs :=
      [.spinResponseEquation, .susceptibility, .localSpinKernel] }

def rapidOscillationCorrectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rapidOscillationCorrection
    kind := .shortWavelengthCorrection
    dependsOn := []
    steps :=
      [.stateRapidSetup, .stateSmallModification,
        .stateKernelUnavailable, .stateRapidCalculation,
        .stateCorrectionEnergyCalculation, .deriveCorrectedXC,
        .deriveCorrectedPotential, .deriveFirstOrderEnergy]
    outputs :=
      [.correctedXC, .correctedPotential,
        .firstOrderEnergy, .kernelUnavailable] }

def exactOneParticleFormulationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactOneParticleFormulation
    kind := .formalExactReformulation
    dependsOn := [.exactVariationalFoundation]
    steps :=
      [.stateExactFunctional, .stateExactCalculation,
        .deriveExactFormulation, .deriveExactEnergyFormula, .stateExplicitPotentialUnknown,
        .deriveExplicitPotentialObligation]
    outputs := [.exactFormulation, .exactEnergyFormula, .explicitPotentialObligation] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [exactVariationalFoundationRoute, localSelfConsistentEquationsRoute,
    accuracyAndScopeRoute, nonlocalExchangeAlternativeRoute,
    finiteTemperatureExtensionRoute, spinResponseExtensionRoute,
    rapidOscillationCorrectionRoute, exactOneParticleFormulationRoute]

theorem alternative_and_formal_exact_routes_do_not_absorb_local_approximation :
    exactVariationalFoundationRoute.steps.contains
        .stateUniversalDecomposition = true ∧
      exactVariationalFoundationRoute.outputs.contains
        .universalDecomposition = true ∧
      nonlocalExchangeAlternativeRoute.dependsOn =
        [.exactVariationalFoundation] ∧
      nonlocalExchangeAlternativeRoute.steps.contains
        .stateNonlocalOccupiedCount = true ∧
      exactOneParticleFormulationRoute.dependsOn =
        [.exactVariationalFoundation] := by
  native_decide

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Kohn-Sham self-consistent density-functional equations (1965)"
    sources :=
      [originalPaper "complete original article, pp. A1133-A1138"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .exactFormulation }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    exactVariationalFoundationRoute.dependsOn = [] ∧
      localSelfConsistentEquationsRoute.dependsOn =
        [.exactVariationalFoundation] ∧
      accuracyAndScopeRoute.dependsOn =
        [.localSelfConsistentEquations] ∧
      nonlocalExchangeAlternativeRoute.dependsOn =
        [.exactVariationalFoundation] ∧
      finiteTemperatureExtensionRoute.dependsOn = [] ∧
      spinResponseExtensionRoute.dependsOn = [] ∧
      rapidOscillationCorrectionRoute.dependsOn = [] ∧
      exactOneParticleFormulationRoute.dependsOn =
        [.exactVariationalFoundation] := by
  native_decide

theorem local_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .realizeSharedVariational =
        some ([.exactSetup, .hkFoundation], .sharedVariational) ∧
      argument.stepRule? .deriveLocalEffectivePotential =
        some ([.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation],
          .localEffectivePotential) ∧
      argument.stepRule? .deriveLocalOrbitalEquations =
        some ([.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation],
          .localOrbitalEquations) ∧
      argument.stepRule? .deriveLocalDensityReconstruction =
        some ([.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation],
          .localDensityReconstruction) ∧
      argument.stepRule? .deriveLocalOrbitalAdmissibility =
        some ([.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation],
          .localOrbitalAdmissibility) ∧
      argument.stepRule? .deriveLocalGauge =
        some ([.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation], .localGauge) ∧
      argument.stepRule? .deriveLocalSolution =
        some ([.localEffectivePotential, .localOrbitalEquations,
          .localDensityReconstruction, .occupiedCount,
          .localOrbitalAdmissibility, .localGauge], .localSolution) ∧
      argument.stepRule? .deriveLocalNormalization =
        some ([.localSolution], .localNormalization) ∧
      argument.stepRule? .deriveLocalEnergyFormula =
        some ([.localSolution, .localEnergyCalculation],
          .localEnergyFormula) ∧
      argument.stepRule? .deriveSlaterComparison =
        some ([.slaterCalculation],
          .slaterComparison) := by
  native_decide

theorem accuracy_and_nonlocal_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSecondGradientAccuracy =
        some ([.localSolution, .slowlyVarying, .slowAccuracyCalculation],
          .secondGradientAccuracy) ∧
      argument.stepRule? .deriveHighDensityReliability =
        some ([.localSolution, .highDensity, .highAccuracyCalculation],
          .highDensityReliability) ∧
      argument.stepRule? .deriveSurfaceFailure =
        some ([.surfaceSetup, .surfaceAssessment], .surfaceFailure) ∧
      argument.stepRule? .deriveLargeGapFailure =
        some ([.largeGap, .largeGapAssessment], .largeGapFailure) ∧
      argument.stepRule? .deriveNonlocalSolution =
        some ([.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
          .nonlocalOccupiedCount, .nonlocalCalculation],
          .nonlocalSolution) ∧
      argument.stepRule? .deriveNonlocalEnergyFormula =
        some ([.nonlocalSolution, .nonlocalEnergyCalculation], .nonlocalEnergyFormula) ∧
      argument.stepRule? .deriveNonlocalSurfaceImproved =
        some ([.nonlocalSolution, .nonlocalAssessment],
          .nonlocalSurfaceImproved) ∧
      argument.stepRule? .deriveCorrelationSurfaceCaveat =
        some ([.nonlocalSolution, .nonlocalAssessment],
          .correlationSurfaceCaveat) := by
  native_decide

theorem independent_extension_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveThermalSolution =
        some ([.thermalStationary, .thermalCalculation], .thermalSolution) ∧
      argument.stepRule? .deriveSpecificHeatFormula =
        some ([.lowTemperature, .specificHeatCalculation],
          .specificHeatFormula) ∧
      argument.stepRule? .deriveSpinResponseEquation =
        some ([.spinSetup, .spinCalculation], .spinResponseEquation) ∧
      argument.stepRule? .deriveSusceptibility =
        some ([.spinSetup, .spinCalculation], .susceptibility) ∧
      argument.stepRule? .deriveLocalSpinKernel =
        some ([.spinSetup, .spinCalculation], .localSpinKernel) ∧
      argument.stepRule? .deriveCorrectedXC =
        some ([.rapidSetup, .rapidCalculation], .correctedXC) ∧
      argument.stepRule? .deriveCorrectedPotential =
        some ([.rapidSetup, .rapidCalculation], .correctedPotential) ∧
      argument.stepRule? .deriveFirstOrderEnergy =
        some ([.correctedXC, .smallModification,
          .correctionEnergyCalculation], .firstOrderEnergy) := by
  native_decide

theorem formal_exact_steps_apply_selected_inputs_and_contracts :
      argument.stepRule? .deriveExactFormulation =
        some ([.hkFoundation, .universalDecomposition, .exactSetup,
          .exactFunctional, .exactCalculation], .exactFormulation) ∧
      argument.stepRule? .deriveExactEnergyFormula =
        some ([.exactFormulation], .exactEnergyFormula) ∧
      argument.stepRule? .deriveExplicitPotentialObligation =
        some ([.exactFormulation, .explicitPotentialUnknown],
          .explicitPotentialObligation) := by
  native_decide

theorem local_self_consistent_solution_retains_imported_foundation_and_approximation :
    argument.ClaimReliesOnJustification
        .localSolution .importedResult ∧
      argument.ClaimReliesOnJustification
        .localSolution .controlledApproximation := by
  decide

theorem limiting_accuracy_branches_do_not_inherit_each_other :
    argument.ClaimReliesOnStep
        .secondGradientAccuracy .stateSlowlyVarying ∧
      argument.ClaimReliesOnStep
        .secondGradientAccuracy .stateSlowAccuracyCalculation ∧
        ¬argument.ClaimReliesOnStep
          .secondGradientAccuracy .stateHighDensity ∧
          ¬argument.ClaimReliesOnStep
            .secondGradientAccuracy .stateHighAccuracyCalculation ∧
            argument.ClaimReliesOnStep
              .highDensityReliability .stateHighDensity ∧
              argument.ClaimReliesOnStep
                .highDensityReliability .stateHighAccuracyCalculation ∧
                ¬argument.ClaimReliesOnStep
                  .highDensityReliability .stateSlowlyVarying ∧
                  ¬argument.ClaimReliesOnStep
                    .highDensityReliability .stateSlowAccuracyCalculation := by
  decide

theorem rapid_correction_retains_unresolved_kernel_obligation :
    argument.ClaimReliesOnJustification
      .kernelUnavailable .openObligation := by
  decide

theorem exact_formulation_does_not_inherit_local_density_approximation :
    ¬argument.ClaimReliesOnStep
      .exactFormulation .stateLocalXCFormula := by
  decide

theorem explicit_potential_obligation_depends_on_exact_formulation_and_missing_formula :
    argument.ClaimReliesOnStep
        .explicitPotentialObligation .deriveExactFormulation ∧
      argument.ClaimReliesOnStep
        .explicitPotentialObligation .stateExplicitPotentialUnknown := by
  decide

end PhysicsLogic.Papers.KohnSham1965
