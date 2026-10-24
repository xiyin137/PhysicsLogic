import PhysicsLogic.Papers.KohnSham1965
import PhysicsLogic.Papers.KohnSham1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kohn-Sham 1965

Every source-map atom is interpreted by the paper-local ground-state,
thermal, spin-response, or rapid-oscillation semantics. Route certificates
derive each output from the checked premise map for its selected source step,
so inherited exact-foundation claims and local extension hypotheses are not
replayed as precomputed conclusions.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.KohnSham1965

open PhysicsLogic.Logic

universe
  uPotential uGroundState uDensity uPosition uOrbital uRegime
  uTemperature uField uMagnetization

structure SemanticContext
    (Potential : Type uPotential)
    (GroundState : Type uGroundState)
    (Density : Type uDensity)
    (Position : Type uPosition)
    (Orbital : Type uOrbital)
    (Regime : Type uRegime)
    (Temperature : Type uTemperature)
    (Field : Type uField)
    (Magnetization : Type uMagnetization) where
  ground :
    GroundStateFramework
      Potential GroundState Density Regime
  thermal :
    ThermalFramework Density Orbital Temperature
  spin :
    SpinFramework Density Position Field Magnetization
  rapid :
    RapidOscillationFramework Density Position
  state : GroundState
  potential : Potential
  particleNumber : Nat
  approximateDensity : Density
  nonlocalDensity : Density
  temperature : Temperature
  field : Field
  magnetization : Magnetization

namespace SemanticContext

variable
  {Potential : Type uPotential}
  {GroundState : Type uGroundState}
  {Density : Type uDensity}
  {Position : Type uPosition}
  {Orbital : Type uOrbital}
  {Regime : Type uRegime}
  {Temperature : Type uTemperature}
  {Field : Type uField}
  {Magnetization : Type uMagnetization}

def interpretAtom
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization) :
    Atom → Prop
  | .exactGroundStateSetup =>
      context.ground.groundStateFor
          context.state context.potential ∧
        context.ground.nondegenerateGroundStateFor
          context.state context.potential ∧
        context.ground.particleNumber
            (context.ground.densityOf context.state) =
          context.particleNumber
  | .hohenbergKohnVariationalFoundation =>
      context.ground.HohenbergKohnVariationalFoundation
  | .sharedGroundDensityVariationalPrinciple =>
      PhysicsLogic.Framework.DensityFunctionalContext.EstablishedGroundDensityVariationalAt
        (context.ground.toSharedDensityFunctionalContext
          context.state context.potential context.particleNumber)
          (context.ground.sharedGroundDensityModel
            context.state context.potential context.particleNumber)

  | .exactUniversalDecomposition =>
      context.ground.ExactUniversalDecomposition
  | .localExchangeCorrelationFormula =>
      context.ground.LocalExchangeCorrelationFormula
  | .localStationarity =>
      context.ground.localApproximateStationaryAt
        context.potential context.approximateDensity
  | .occupiedCount =>
      context.ground.OccupiedCountMatchesParticleNumber
        context.potential context.approximateDensity
  | .localStationarityCalculation =>
      context.ground.LocalStationarityCalculation
        context.potential context.approximateDensity
  | .localEffectivePotentialEquation =>
      context.ground.LocalEffectivePotentialEquation
        context.potential context.approximateDensity
  | .localOneElectronEquations =>
      context.ground.LocalOneElectronEquations
        context.potential context.approximateDensity
  | .densityFromOccupiedOrbitals =>
      context.ground.DensityFromOccupiedOrbitals
        context.potential context.approximateDensity
  | .selectedLocalOrbitalAdmissibility =>
      context.ground.LocalOrbitalAdmissibilityAt context.potential context.approximateDensity
  | .localReferenceGauge =>
      context.ground.LocalReferenceGaugeAt context.potential context.approximateDensity
  | .localSelfConsistentSolution =>
      context.ground.LocalSelfConsistentSolution
        context.potential context.approximateDensity
  | .localElectronNormalization =>
      0 < context.ground.particleNumber context.approximateDensity ∧
        OrbitalPhysics.NumberDensityAt (context.ground.densityAt context.approximateDensity)
          (context.ground.particleNumber context.approximateDensity)
  | .localEnergyCalculation =>
      context.ground.LocalEnergyCalculation
        context.potential context.approximateDensity
  | .localTotalEnergyFormula =>
      context.ground.LocalTotalEnergyFormula
        context.potential context.approximateDensity
  | .slaterExchangeCalculation =>
      context.ground.SlaterExchangeCalculation context.approximateDensity
  | .slaterExchangeComparison =>
      context.ground.SlaterExchangeComparison context.approximateDensity

  | .slowlyVaryingDensity =>
      context.ground.slowlyVaryingDensity context.approximateDensity
  | .highDensity =>
      context.ground.highDensity context.approximateDensity
  | .slowVariationAccuracyCalculation =>
      context.ground.SlowVariationAccuracyCalculation
        context.potential context.approximateDensity
  | .highDensityAccuracyCalculation =>
      context.ground.HighDensityAccuracyCalculation
        context.potential context.approximateDensity
  | .densityCorrectThroughSecondGradientOrder =>
      context.ground.densityCorrectThroughSecondGradientOrder
        context.potential context.approximateDensity
  | .highDensityApproximationReliable =>
      context.ground.exchangeCorrelationErrorNegligibleRelativeToKinetic
          context.potential context.approximateDensity ∧
        context.ground.localApproximationReliableAt
          context.potential context.approximateDensity
  | .finiteRapidSurfaceSetup =>
      context.ground.finiteElectronicSystem context.potential ∧
        context.ground.rapidDensityVariation context.approximateDensity ∧
          ∃ position, context.ground.surfaceOrOverlapRegion position
  | .surfaceLimitationAssessment =>
      context.ground.SurfaceLimitationAssessment
        context.potential context.approximateDensity
  | .surfaceApproximationFailure =>
      ¬context.ground.localApproximationReliableAt
        context.potential context.approximateDensity
  | .largeGapSetup =>
      context.ground.largeGapInsulatorRegime context.potential
  | .largeGapLimitationAssessment =>
      context.ground.LargeGapLimitationAssessment
        context.potential context.approximateDensity
  | .largeGapApproximationFailure =>
      ¬context.ground.localApproximationReliableAt
        context.potential context.approximateDensity

  | .nonlocalExchangeDecomposition =>
      context.ground.NonlocalExchangeDecomposition
  | .nonlocalOccupiedCount =>
      context.ground.NonlocalOccupiedCountMatchesParticleNumber
        context.potential context.nonlocalDensity
  | .nonlocalStationarity =>
      context.ground.nonlocalApproximateStationaryAt
        context.potential context.nonlocalDensity
  | .nonlocalStationarityCalculation =>
      context.ground.NonlocalStationarityCalculation
        context.potential context.nonlocalDensity
  | .nonlocalSelfConsistentSolution =>
      context.ground.NonlocalSelfConsistentSolution
        context.potential context.nonlocalDensity
  | .nonlocalEnergyCalculation =>
      context.ground.NonlocalEnergyCalculation
        context.potential context.nonlocalDensity
  | .nonlocalTotalEnergyFormula =>
      context.ground.NonlocalTotalEnergyFormula
        context.potential context.nonlocalDensity
  | .nonlocalSurfaceAssessment =>
      context.ground.NonlocalSurfaceAssessment
        context.potential context.nonlocalDensity
  | .nonlocalExchangeSurfaceImproved =>
      context.ground.nonlocalExchangeSurfaceBehaviorImproved
        context.potential context.nonlocalDensity
  | .localCorrelationSurfaceCaveat =>
      ¬context.ground.localCorrelationSurfaceDescriptionReliable
        context.potential context.nonlocalDensity

  | .finiteTemperatureFoundation =>
      context.thermal.finiteTemperatureVariationalFoundation
        context.temperature
  | .exactThermalDecomposition =>
      context.thermal.ExactThermalDecomposition context.temperature
  | .localThermalExchangeCorrelationFormula =>
      context.thermal.LocalThermalExchangeCorrelationFormula
        context.temperature
  | .thermalStationarity =>
      context.thermal.thermalLocalStationaryAt
        context.temperature
          (context.thermal.thermalDensity context.temperature)
  | .thermalStationarityCalculation =>
      context.thermal.ThermalStationarityCalculation
        context.temperature
          (context.thermal.thermalDensity context.temperature)
  | .thermalSelfConsistentSolution =>
      context.thermal.ThermalSelfConsistentSolution
        context.temperature
          (context.thermal.thermalDensity context.temperature)
  | .lowTemperatureRegime =>
      context.thermal.lowTemperatureRegime context.temperature
  | .lowTemperatureSpecificHeatCalculation =>
      context.thermal.LowTemperatureSpecificHeatCalculation
        context.temperature
  | .lowTemperatureSpecificHeatFormula =>
      context.thermal.LowTemperatureSpecificHeatFormula
        context.temperature

  | .weakFieldSpinSetup =>
      context.spin.zeroFieldDensity context.approximateDensity ∧
        context.spin.paramagneticReferenceState context.approximateDensity ∧
        context.spin.weakMagneticField context.field ∧
        context.spin.smallMagnetization context.magnetization
  | .spinResponseCalculation =>
      context.spin.SpinResponseCalculation
        context.approximateDensity context.field context.magnetization
  | .linearizedSpinResponseEquation =>
      context.spin.LinearizedSpinResponseEquation
        context.approximateDensity context.field context.magnetization
  | .susceptibilityFromInverseKernel =>
      context.spin.SusceptibilityFromInverseKernel
        context.approximateDensity
  | .localSpinKernelApproximation =>
      context.spin.LocalSpinKernelApproximation context.approximateDensity

  | .infiniteRapidOscillationSetup =>
      context.rapid.infiniteElectronicSystem context.approximateDensity ∧
        context.rapid.rapidQuantumDensityOscillations
          context.approximateDensity
  | .smallDensityModification =>
      context.rapid.densityModificationSmall context.approximateDensity
  | .beyondRPAKernelUnavailable =>
      ¬context.rapid.reliableBeyondRPAKernelAvailable
        context.approximateDensity
  | .rapidOscillationCorrectionCalculation =>
      context.rapid.RapidOscillationCorrectionCalculation
        context.approximateDensity
  | .firstOrderEnergyCorrectionCalculation =>
      context.rapid.FirstOrderEnergyCorrectionCalculation
        context.approximateDensity
  | .correctedExchangeCorrelationEquation =>
      context.rapid.CorrectedExchangeCorrelationEquation
        context.approximateDensity
  | .correctedPotentialEquation =>
      context.rapid.CorrectedPotentialEquation
        context.approximateDensity
  | .firstOrderEnergyCorrectionEquation =>
      context.rapid.FirstOrderEnergyCorrectionEquation
        context.approximateDensity

  | .exactExchangeCorrelationFunctionalDerivative =>
      context.ground.ExactFunctionalDerivativeAt context.potential (context.ground.densityOf context.state)
  | .exactOneParticleCalculation =>
      context.ground.ExactOneParticleCalculation
        context.state context.potential context.particleNumber
  | .exactOneParticleFormulation =>
      context.ground.ExactOneParticleFormulation
        context.state context.potential
  | .exactTotalEnergyFormula =>
      context.ground.ExactTotalEnergyFormula context.potential (context.ground.densityOf context.state)
  | .explicitExactPotentialNotKnown =>
      ¬context.ground.ExplicitExactExchangeCorrelationPotentialKnown
  | .exactFormulationRetainsExplicitPotentialObligation =>
      context.ground.ExactOneParticleFormulation
          context.state context.potential ∧
        ¬context.ground.ExplicitExactExchangeCorrelationPotentialKnown

def interpretFormula
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

theorem exact_variational_foundation_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (setup :
      context.ground.groundStateFor
          context.state context.potential ∧
        context.ground.nondegenerateGroundStateFor
          context.state context.potential ∧
        context.ground.particleNumber
            (context.ground.densityOf context.state) =
          context.particleNumber)
    (foundation :
      context.ground.HohenbergKohnVariationalFoundation)
    (decomposition :
      context.ground.ExactUniversalDecomposition) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactVariationalFoundation := by
  have setupClaim :=
    atomClaim context .exactSetup .exactGroundStateSetup
      (by rfl) setup
  have foundationClaim :=
    atomClaim context .hkFoundation
      .hohenbergKohnVariationalFoundation
      (by rfl) foundation
  have decompositionClaim :=
    atomClaim context .universalDecomposition
      .exactUniversalDecomposition (by rfl) decomposition
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactVariationalFoundationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExactSetup, .stateHkFoundation,
        .stateUniversalDecomposition, .realizeSharedVariational]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExactSetup
        .exactSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateHkFoundation
        .hkFoundation (by decide) foundationClaim
    · exact certifyPremiseFreeStep context .stateUniversalDecomposition
        .universalDecomposition (by decide) decompositionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeSharedVariational
          [.exactSetup, .hkFoundation] .sharedVariational
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.exactSetup, .hkFoundation]
          premises .exactSetup .exactGroundStateSetup (by simp) (by rfl)
      have foundationFromPremises :=
        atomOfPremise context [.exactSetup, .hkFoundation]
          premises .hkFoundation .hohenbergKohnVariationalFoundation
            (by simp) (by rfl)
      exact atomClaim context .sharedVariational
        .sharedGroundDensityVariationalPrinciple (by rfl)
          (context.ground
            |>.exact_ground_density_establishes_shared_variational_result
              context.state context.potential context.particleNumber
                setupFromPremises.1 setupFromPremises.2.1
                  setupFromPremises.2.2 foundationFromPremises)
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .exactVariationalFoundation
        exactVariationalFoundationRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        exactVariationalFoundationRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem local_self_consistent_equations_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactVariationalFoundation)
    (localFormula :
      context.ground.LocalExchangeCorrelationFormula)
    (stationary :
      context.ground.localApproximateStationaryAt
        context.potential context.approximateDensity)
    (occupiedCount :
      context.ground.OccupiedCountMatchesParticleNumber
        context.potential context.approximateDensity)
    (calculation :
      context.ground.LocalStationarityCalculation
        context.potential context.approximateDensity)
    (energyCalculation :
      context.ground.LocalEnergyCalculation
        context.potential context.approximateDensity)
    (slaterCalculation :
      context.ground.SlaterExchangeCalculation
        context.approximateDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSelfConsistentEquations := by
  have localFormulaClaim :=
    atomClaim context .localXCFormula
      .localExchangeCorrelationFormula (by rfl) localFormula
  have stationaryClaim :=
    atomClaim context .localStationary .localStationarity
      (by rfl) stationary
  have occupiedClaim :=
    atomClaim context .occupiedCount .occupiedCount
      (by rfl) occupiedCount
  have calculationClaim :=
    atomClaim context .localCalculation
      .localStationarityCalculation (by rfl) calculation
  have energyCalculationClaim :=
    atomClaim context .localEnergyCalculation
      .localEnergyCalculation (by rfl) energyCalculation
  have slaterCalculationClaim :=
    atomClaim context .slaterCalculation
      .slaterExchangeCalculation (by rfl) slaterCalculation
  have localOutputsFromPremises
      (premises :
        argument.ClaimsHold context.interpretAtom
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]) :
      context.ground.LocalSelfConsistentSolution
        context.potential context.approximateDensity := by
    have foundationFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .hkFoundation .hohenbergKohnVariationalFoundation
          (by simp) (by rfl)
    have decompositionFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .universalDecomposition .exactUniversalDecomposition
          (by simp) (by rfl)
    have localFormulaFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .localXCFormula .localExchangeCorrelationFormula
          (by simp) (by rfl)
    have stationaryFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .localStationary .localStationarity
          (by simp) (by rfl)
    have occupiedFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .occupiedCount .occupiedCount (by simp) (by rfl)
    have calculationFromPremises :=
      atomOfPremise context
        [.hkFoundation, .universalDecomposition, .localXCFormula,
          .localStationary, .occupiedCount, .localCalculation]
        premises .localCalculation .localStationarityCalculation
          (by simp) (by rfl)
    exact
      context.ground.local_density_stationarity_yields_self_consistent_equations
        context.potential context.approximateDensity foundationFromPremises
        decompositionFromPremises localFormulaFromPremises
          stationaryFromPremises occupiedFromPremises calculationFromPremises
  have stepsSound :
      argument.StepsSound context.interpretAtom
        localSelfConsistentEquationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLocalXCFormula, .stateLocalStationary, .stateOccupiedCount,
        .stateLocalCalculation, .deriveLocalEffectivePotential,
        .deriveLocalOrbitalEquations, .deriveLocalDensityReconstruction,
        .deriveLocalOrbitalAdmissibility, .deriveLocalGauge,
        .deriveLocalSolution, .deriveLocalNormalization, .stateLocalEnergyCalculation,
        .deriveLocalEnergyFormula, .stateSlaterCalculation,
        .deriveSlaterComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLocalXCFormula
        .localXCFormula (by decide) localFormulaClaim
    · exact certifyPremiseFreeStep context .stateLocalStationary
        .localStationary (by decide) stationaryClaim
    · exact certifyPremiseFreeStep context .stateOccupiedCount
        .occupiedCount (by decide) occupiedClaim
    · exact certifyPremiseFreeStep context .stateLocalCalculation
        .localCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalEffectivePotential
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]
          .localEffectivePotential (by decide) (by decide)
      intro premises
      exact atomClaim context .localEffectivePotential
        .localEffectivePotentialEquation (by rfl)
          (localOutputsFromPremises premises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalOrbitalEquations
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]
          .localOrbitalEquations (by decide) (by decide)
      intro premises
      exact atomClaim context .localOrbitalEquations
        .localOneElectronEquations (by rfl)
          (localOutputsFromPremises premises).2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalDensityReconstruction
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]
          .localDensityReconstruction (by decide) (by decide)
      intro premises
      exact atomClaim context .localDensityReconstruction
        .densityFromOccupiedOrbitals (by rfl)
          (localOutputsFromPremises premises).2.2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalOrbitalAdmissibility
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]
          .localOrbitalAdmissibility (by decide) (by decide)
      intro premises
      exact atomClaim context .localOrbitalAdmissibility
        .selectedLocalOrbitalAdmissibility (by rfl)
          (localOutputsFromPremises premises).2.2.2.2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalGauge
          [.hkFoundation, .universalDecomposition, .localXCFormula,
            .localStationary, .occupiedCount, .localCalculation]
          .localGauge (by decide) (by decide)
      intro premises
      exact atomClaim context .localGauge .localReferenceGauge (by rfl)
        (localOutputsFromPremises premises).2.2.2.2.2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalSolution
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          .localSolution (by decide) (by decide)
      intro premises
      have effectiveFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .localEffectivePotential .localEffectivePotentialEquation
            (by simp) (by rfl)
      have orbitalFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .localOrbitalEquations .localOneElectronEquations
            (by simp) (by rfl)
      have densityFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .localDensityReconstruction .densityFromOccupiedOrbitals
            (by simp) (by rfl)
      have occupiedFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .occupiedCount .occupiedCount (by simp) (by rfl)
      have admissibleFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .localOrbitalAdmissibility .selectedLocalOrbitalAdmissibility
            (by simp) (by rfl)
      have gaugeFromPremises :=
        atomOfPremise context
          [.localEffectivePotential, .localOrbitalEquations,
            .localDensityReconstruction, .occupiedCount,
            .localOrbitalAdmissibility, .localGauge]
          premises .localGauge .localReferenceGauge (by simp) (by rfl)
      exact atomClaim context .localSolution .localSelfConsistentSolution
        (by rfl)
          ⟨effectiveFromPremises, orbitalFromPremises,
            densityFromPremises, occupiedFromPremises,
            admissibleFromPremises, gaugeFromPremises⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalNormalization
          [.localSolution] .localNormalization (by decide) (by decide)
      intro premises
      have solutionFromPremises := atomOfPremise context [.localSolution]
        premises .localSolution .localSelfConsistentSolution (by simp) (by rfl)
      exact atomClaim context .localNormalization .localElectronNormalization (by rfl)
        (context.ground.the_selected_orbital_representation_has_actual_positive_electron_number
          context.potential context.approximateDensity solutionFromPremises)
    · exact certifyPremiseFreeStep context .stateLocalEnergyCalculation
        .localEnergyCalculation (by decide) energyCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalEnergyFormula
          [.localSolution, .localEnergyCalculation]
          .localEnergyFormula (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context [.localSolution, .localEnergyCalculation]
          premises .localSolution .localSelfConsistentSolution
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.localSolution, .localEnergyCalculation]
          premises .localEnergyCalculation .localEnergyCalculation
            (by simp) (by rfl)
      exact atomClaim context .localEnergyFormula .localTotalEnergyFormula
        (by rfl) (context.ground.local_self_consistent_route_yields_energy_formula
          context.potential context.approximateDensity solutionFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateSlaterCalculation
        .slaterCalculation (by decide) slaterCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSlaterComparison
          [.slaterCalculation]
          .slaterComparison (by decide) (by decide)
      intro premises
      have calculationFromPremises :=
        atomOfPremise context [.slaterCalculation]
          premises .slaterCalculation .slaterExchangeCalculation
            (by simp) (by rfl)
      exact atomClaim context .slaterComparison .slaterExchangeComparison
        (by rfl) (context.ground.exchange_only_local_potential_is_two_thirds_of_slater
          context.approximateDensity calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.exactVariationalFoundation] := by
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using exactCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .localSelfConsistentEquations
        localSelfConsistentEquationsRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem accuracy_and_scope_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactVariationalFoundation)
    (localCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localSelfConsistentEquations)
    (slow :
      context.ground.slowlyVaryingDensity context.approximateDensity)
    (high :
      context.ground.highDensity context.approximateDensity)
    (slowCalculation :
      context.ground.SlowVariationAccuracyCalculation
        context.potential context.approximateDensity)
    (highCalculation :
      context.ground.HighDensityAccuracyCalculation
        context.potential context.approximateDensity)
    (finiteSystem :
      context.ground.finiteElectronicSystem context.potential)
    (rapid :
      context.ground.rapidDensityVariation context.approximateDensity)
    (surface :
      ∃ position, context.ground.surfaceOrOverlapRegion position)
    (surfaceAssessment :
      context.ground.SurfaceLimitationAssessment
        context.potential context.approximateDensity)
    (largeGap :
      context.ground.largeGapInsulatorRegime context.potential)
    (largeGapAssessment :
      context.ground.LargeGapLimitationAssessment
        context.potential context.approximateDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndScope := by
  have slowClaim :=
    atomClaim context .slowlyVarying .slowlyVaryingDensity
      (by rfl) slow
  have highClaim :=
    atomClaim context .highDensity .highDensity
      (by rfl) high
  have slowCalculationClaim :=
    atomClaim context .slowAccuracyCalculation
      .slowVariationAccuracyCalculation (by rfl) slowCalculation
  have highCalculationClaim :=
    atomClaim context .highAccuracyCalculation
      .highDensityAccuracyCalculation (by rfl) highCalculation
  have surfaceSetupClaim :=
    atomClaim context .surfaceSetup .finiteRapidSurfaceSetup
      (by rfl) ⟨finiteSystem, rapid, surface⟩
  have surfaceAssessmentClaim :=
    atomClaim context .surfaceAssessment
      .surfaceLimitationAssessment (by rfl) surfaceAssessment
  have largeGapClaim :=
    atomClaim context .largeGap .largeGapSetup
      (by rfl) largeGap
  have largeGapAssessmentClaim :=
    atomClaim context .largeGapAssessment
      .largeGapLimitationAssessment (by rfl) largeGapAssessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        accuracyAndScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSlowlyVarying, .stateHighDensity,
        .stateSlowAccuracyCalculation, .stateHighAccuracyCalculation,
        .deriveSecondGradientAccuracy, .deriveHighDensityReliability,
        .stateSurfaceSetup, .stateSurfaceAssessment,
        .deriveSurfaceFailure, .stateLargeGap,
        .stateLargeGapAssessment, .deriveLargeGapFailure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSlowlyVarying
        .slowlyVarying (by decide) slowClaim
    · exact certifyPremiseFreeStep context .stateHighDensity
        .highDensity (by decide) highClaim
    · exact certifyPremiseFreeStep context .stateSlowAccuracyCalculation
        .slowAccuracyCalculation (by decide) slowCalculationClaim
    · exact certifyPremiseFreeStep context .stateHighAccuracyCalculation
        .highAccuracyCalculation (by decide) highCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSecondGradientAccuracy
          [.localSolution, .slowlyVarying, .slowAccuracyCalculation]
          .secondGradientAccuracy (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context
          [.localSolution, .slowlyVarying, .slowAccuracyCalculation]
          premises .localSolution .localSelfConsistentSolution
            (by simp) (by rfl)
      have slowFromPremises :=
        atomOfPremise context
          [.localSolution, .slowlyVarying, .slowAccuracyCalculation]
          premises .slowlyVarying .slowlyVaryingDensity
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.localSolution, .slowlyVarying, .slowAccuracyCalculation]
          premises .slowAccuracyCalculation .slowVariationAccuracyCalculation
            (by simp) (by rfl)
      exact atomClaim context .secondGradientAccuracy
        .densityCorrectThroughSecondGradientOrder (by rfl)
          (calculationFromPremises solutionFromPremises slowFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveHighDensityReliability
          [.localSolution, .highDensity, .highAccuracyCalculation]
          .highDensityReliability (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context
          [.localSolution, .highDensity, .highAccuracyCalculation]
          premises .localSolution .localSelfConsistentSolution
            (by simp) (by rfl)
      have highFromPremises :=
        atomOfPremise context
          [.localSolution, .highDensity, .highAccuracyCalculation]
          premises .highDensity .highDensity (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.localSolution, .highDensity, .highAccuracyCalculation]
          premises .highAccuracyCalculation .highDensityAccuracyCalculation
            (by simp) (by rfl)
      exact atomClaim context .highDensityReliability
        .highDensityApproximationReliable (by rfl)
          (calculationFromPremises solutionFromPremises highFromPremises)
    · exact certifyPremiseFreeStep context .stateSurfaceSetup
        .surfaceSetup (by decide) surfaceSetupClaim
    · exact certifyPremiseFreeStep context .stateSurfaceAssessment
        .surfaceAssessment (by decide) surfaceAssessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSurfaceFailure
          [.surfaceSetup, .surfaceAssessment]
          .surfaceFailure (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.surfaceSetup, .surfaceAssessment]
          premises .surfaceSetup .finiteRapidSurfaceSetup
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.surfaceSetup, .surfaceAssessment]
          premises .surfaceAssessment .surfaceLimitationAssessment
            (by simp) (by rfl)
      exact atomClaim context .surfaceFailure .surfaceApproximationFailure
        (by rfl)
          (assessmentFromPremises setupFromPremises.1
            setupFromPremises.2.1 setupFromPremises.2.2)
    · exact certifyPremiseFreeStep context .stateLargeGap
        .largeGap (by decide) largeGapClaim
    · exact certifyPremiseFreeStep context .stateLargeGapAssessment
        .largeGapAssessment (by decide) largeGapAssessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLargeGapFailure
          [.largeGap, .largeGapAssessment]
          .largeGapFailure (by decide) (by decide)
      intro premises
      have largeGapFromPremises :=
        atomOfPremise context [.largeGap, .largeGapAssessment]
          premises .largeGap .largeGapSetup (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.largeGap, .largeGapAssessment]
          premises .largeGapAssessment .largeGapLimitationAssessment
            (by simp) (by rfl)
      exact atomClaim context .largeGapFailure .largeGapApproximationFailure
        (by rfl) (assessmentFromPremises largeGapFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.localSelfConsistentEquations, .exactVariationalFoundation] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact localCertificate
    · exact exactCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .accuracyAndScope
        accuracyAndScopeRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem nonlocal_exchange_alternative_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactVariationalFoundation)
    (occupiedCount :
      context.ground.NonlocalOccupiedCountMatchesParticleNumber
        context.potential context.nonlocalDensity)
    (decomposition :
      context.ground.NonlocalExchangeDecomposition)
    (stationary :
      context.ground.nonlocalApproximateStationaryAt
        context.potential context.nonlocalDensity)
    (calculation :
      context.ground.NonlocalStationarityCalculation
        context.potential context.nonlocalDensity)
    (energyCalculation :
      context.ground.NonlocalEnergyCalculation
        context.potential context.nonlocalDensity)
    (assessment :
      context.ground.NonlocalSurfaceAssessment
        context.potential context.nonlocalDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlocalExchangeAlternative := by
  have decompositionClaim :=
    atomClaim context .nonlocalDecomposition
      .nonlocalExchangeDecomposition (by rfl) decomposition
  have occupiedClaim :=
    atomClaim context .nonlocalOccupiedCount .nonlocalOccupiedCount
      (by rfl) occupiedCount
  have stationaryClaim :=
    atomClaim context .nonlocalStationary .nonlocalStationarity
      (by rfl) stationary
  have calculationClaim :=
    atomClaim context .nonlocalCalculation
      .nonlocalStationarityCalculation (by rfl) calculation
  have energyCalculationClaim :=
    atomClaim context .nonlocalEnergyCalculation .nonlocalEnergyCalculation
      (by rfl) energyCalculation
  have assessmentClaim :=
    atomClaim context .nonlocalAssessment .nonlocalSurfaceAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        nonlocalExchangeAlternativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonlocalOccupiedCount, .stateNonlocalDecomposition,
        .stateNonlocalStationary,
        .stateNonlocalCalculation, .deriveNonlocalSolution,
        .stateNonlocalEnergyCalculation, .deriveNonlocalEnergyFormula,
        .stateNonlocalAssessment, .deriveNonlocalSurfaceImproved,
        .deriveCorrelationSurfaceCaveat]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNonlocalOccupiedCount
        .nonlocalOccupiedCount (by decide) occupiedClaim
    · exact certifyPremiseFreeStep context .stateNonlocalDecomposition
        .nonlocalDecomposition (by decide) decompositionClaim
    · exact certifyPremiseFreeStep context .stateNonlocalStationary
        .nonlocalStationary (by decide) stationaryClaim
    · exact certifyPremiseFreeStep context .stateNonlocalCalculation
        .nonlocalCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonlocalSolution
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          .nonlocalSolution (by decide) (by decide)
      intro premises
      have foundationFromPremises :=
        atomOfPremise context
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          premises .hkFoundation .hohenbergKohnVariationalFoundation
            (by simp) (by rfl)
      have decompositionFromPremises :=
        atomOfPremise context
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          premises .nonlocalDecomposition .nonlocalExchangeDecomposition
            (by simp) (by rfl)
      have stationaryFromPremises :=
        atomOfPremise context
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          premises .nonlocalStationary .nonlocalStationarity
            (by simp) (by rfl)
      have occupiedFromPremises :=
        atomOfPremise context
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          premises .nonlocalOccupiedCount .nonlocalOccupiedCount
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.hkFoundation, .nonlocalDecomposition, .nonlocalStationary,
            .nonlocalOccupiedCount, .nonlocalCalculation]
          premises .nonlocalCalculation .nonlocalStationarityCalculation
            (by simp) (by rfl)
      have outputs :=
        calculationFromPremises foundationFromPremises
          decompositionFromPremises stationaryFromPremises
            occupiedFromPremises
      exact atomClaim context .nonlocalSolution
        .nonlocalSelfConsistentSolution (by rfl)
          ⟨outputs.1, outputs.2.1, occupiedFromPremises, outputs.2.2⟩
    · exact certifyPremiseFreeStep context .stateNonlocalEnergyCalculation
        .nonlocalEnergyCalculation (by decide) energyCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonlocalEnergyFormula
          [.nonlocalSolution, .nonlocalEnergyCalculation]
          .nonlocalEnergyFormula (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalEnergyCalculation]
          premises .nonlocalSolution .nonlocalSelfConsistentSolution (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalEnergyCalculation]
          premises .nonlocalEnergyCalculation .nonlocalEnergyCalculation (by simp) (by rfl)
      exact atomClaim context .nonlocalEnergyFormula .nonlocalTotalEnergyFormula (by rfl)
        (context.ground.nonlocal_self_consistency_retains_the_exchange_contraction_in_its_energy
          context.potential context.nonlocalDensity solutionFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateNonlocalAssessment
        .nonlocalAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonlocalSurfaceImproved
          [.nonlocalSolution, .nonlocalAssessment]
          .nonlocalSurfaceImproved (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalAssessment]
          premises .nonlocalSolution .nonlocalSelfConsistentSolution
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalAssessment]
          premises .nonlocalAssessment .nonlocalSurfaceAssessment
            (by simp) (by rfl)
      exact atomClaim context .nonlocalSurfaceImproved
        .nonlocalExchangeSurfaceImproved (by rfl)
          (assessmentFromPremises solutionFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCorrelationSurfaceCaveat
          [.nonlocalSolution, .nonlocalAssessment]
          .correlationSurfaceCaveat (by decide) (by decide)
      intro premises
      have solutionFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalAssessment]
          premises .nonlocalSolution .nonlocalSelfConsistentSolution
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.nonlocalSolution, .nonlocalAssessment]
          premises .nonlocalAssessment .nonlocalSurfaceAssessment
            (by simp) (by rfl)
      exact atomClaim context .correlationSurfaceCaveat
        .localCorrelationSurfaceCaveat (by rfl)
          (assessmentFromPremises solutionFromPremises).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.exactVariationalFoundation] := by
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using exactCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .nonlocalExchangeAlternative
        nonlocalExchangeAlternativeRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_temperature_extension_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (foundation :
      context.thermal.finiteTemperatureVariationalFoundation
        context.temperature)
    (decomposition :
      context.thermal.ExactThermalDecomposition context.temperature)
    (localFormula :
      context.thermal.LocalThermalExchangeCorrelationFormula
        context.temperature)
    (stationary :
      context.thermal.thermalLocalStationaryAt
        context.temperature
          (context.thermal.thermalDensity context.temperature))
    (calculation :
      context.thermal.ThermalStationarityCalculation
        context.temperature
          (context.thermal.thermalDensity context.temperature))
    (lowTemperature :
      context.thermal.lowTemperatureRegime context.temperature)
    (specificHeatCalculation :
      context.thermal.LowTemperatureSpecificHeatCalculation
        context.temperature) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureExtension := by
  have foundationClaim :=
    atomClaim context .thermalFoundation
      .finiteTemperatureFoundation (by rfl) foundation
  have decompositionClaim :=
    atomClaim context .thermalDecomposition
      .exactThermalDecomposition (by rfl) decomposition
  have localFormulaClaim :=
    atomClaim context .thermalLocalFormula
      .localThermalExchangeCorrelationFormula (by rfl) localFormula
  have stationaryClaim :=
    atomClaim context .thermalStationary
      .thermalStationarity (by rfl) stationary
  have calculationClaim :=
    atomClaim context .thermalCalculation
      .thermalStationarityCalculation (by rfl) calculation
  have lowTemperatureClaim :=
    atomClaim context .lowTemperature .lowTemperatureRegime
      (by rfl) lowTemperature
  have specificHeatCalculationClaim :=
    atomClaim context .specificHeatCalculation
      .lowTemperatureSpecificHeatCalculation
      (by rfl) specificHeatCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteTemperatureExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalFoundation, .stateThermalDecomposition,
        .stateThermalLocalFormula, .stateThermalStationary,
        .stateThermalCalculation, .deriveThermalSolution,
        .stateLowTemperature, .stateSpecificHeatCalculation,
        .deriveSpecificHeatFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThermalFoundation
        .thermalFoundation (by decide) foundationClaim
    · exact certifyPremiseFreeStep context .stateThermalDecomposition
        .thermalDecomposition (by decide) decompositionClaim
    · exact certifyPremiseFreeStep context .stateThermalLocalFormula
        .thermalLocalFormula (by decide) localFormulaClaim
    · exact certifyPremiseFreeStep context .stateThermalStationary
        .thermalStationary (by decide) stationaryClaim
    · exact certifyPremiseFreeStep context .stateThermalCalculation
        .thermalCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveThermalSolution
          [.thermalStationary, .thermalCalculation]
          .thermalSolution (by decide) (by decide)
      intro premises
      have stationaryFromPremises :=
        atomOfPremise context
          [.thermalStationary, .thermalCalculation]
          premises .thermalStationary .thermalStationarity
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.thermalStationary, .thermalCalculation]
          premises .thermalCalculation .thermalStationarityCalculation
            (by simp) (by rfl)
      exact atomClaim context .thermalSolution .thermalSelfConsistentSolution
        (by rfl)
          (context.thermal.finite_temperature_variational_route_yields_thermal_equations
            context.temperature (context.thermal.thermalDensity context.temperature)
            stationaryFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateLowTemperature
        .lowTemperature (by decide) lowTemperatureClaim
    · exact certifyPremiseFreeStep context .stateSpecificHeatCalculation
        .specificHeatCalculation (by decide) specificHeatCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSpecificHeatFormula
          [.lowTemperature, .specificHeatCalculation]
          .specificHeatFormula (by decide) (by decide)
      intro premises
      have lowFromPremises :=
        atomOfPremise context [.lowTemperature, .specificHeatCalculation]
          premises .lowTemperature .lowTemperatureRegime
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.lowTemperature, .specificHeatCalculation]
          premises .specificHeatCalculation
            .lowTemperatureSpecificHeatCalculation (by simp) (by rfl)
      exact atomClaim context .specificHeatFormula
        .lowTemperatureSpecificHeatFormula (by rfl)
          (context.thermal.low_temperature_route_yields_specific_heat_formula
            context.temperature lowFromPremises calculationFromPremises)
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .finiteTemperatureExtension
        finiteTemperatureExtensionRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        finiteTemperatureExtensionRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem spin_response_extension_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (zeroField :
      context.spin.zeroFieldDensity context.approximateDensity)
    (paramagnetic :
      context.spin.paramagneticReferenceState context.approximateDensity)
    (weakField :
      context.spin.weakMagneticField context.field)
    (smallMagnetization :
      context.spin.smallMagnetization context.magnetization)
    (calculation :
      context.spin.SpinResponseCalculation
        context.approximateDensity context.field context.magnetization) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinResponseExtension := by
  have setupClaim :=
    atomClaim context .spinSetup .weakFieldSpinSetup
      (by rfl)
      ⟨zeroField, paramagnetic, weakField, smallMagnetization⟩
  have calculationClaim :=
    atomClaim context .spinCalculation .spinResponseCalculation
      (by rfl) calculation
  have spinOutputsFromPremises
      (premises :
        argument.ClaimsHold context.interpretAtom
          [.spinSetup, .spinCalculation]) :
      context.spin.LinearizedSpinResponseEquation
          context.approximateDensity context.field context.magnetization ∧
        context.spin.SusceptibilityFromInverseKernel
            context.approximateDensity ∧
          context.spin.LocalSpinKernelApproximation
            context.approximateDensity := by
    have setupFromPremises :=
      atomOfPremise context [.spinSetup, .spinCalculation]
        premises .spinSetup .weakFieldSpinSetup (by simp) (by rfl)
    have calculationFromPremises :=
      atomOfPremise context [.spinSetup, .spinCalculation]
        premises .spinCalculation .spinResponseCalculation
          (by simp) (by rfl)
    exact
      calculationFromPremises setupFromPremises.1
        setupFromPremises.2.1 setupFromPremises.2.2.1
          setupFromPremises.2.2.2
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spinResponseExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpinSetup, .stateSpinCalculation,
        .deriveSpinResponseEquation, .deriveSusceptibility,
        .deriveLocalSpinKernel]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpinSetup
        .spinSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateSpinCalculation
        .spinCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSpinResponseEquation
          [.spinSetup, .spinCalculation]
          .spinResponseEquation (by decide) (by decide)
      intro premises
      exact atomClaim context .spinResponseEquation
        .linearizedSpinResponseEquation (by rfl)
          (spinOutputsFromPremises premises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSusceptibility
          [.spinSetup, .spinCalculation]
          .susceptibility (by decide) (by decide)
      intro premises
      exact atomClaim context .susceptibility
        .susceptibilityFromInverseKernel (by rfl)
          (spinOutputsFromPremises premises).2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLocalSpinKernel
          [.spinSetup, .spinCalculation]
          .localSpinKernel (by decide) (by decide)
      intro premises
      exact atomClaim context .localSpinKernel
        .localSpinKernelApproximation (by rfl)
          (spinOutputsFromPremises premises).2.2
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .spinResponseExtension
        spinResponseExtensionRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        spinResponseExtensionRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem rapid_oscillation_correction_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (infiniteSystem :
      context.rapid.infiniteElectronicSystem context.approximateDensity)
    (rapid :
      context.rapid.rapidQuantumDensityOscillations
        context.approximateDensity)
    (smallModification :
      context.rapid.densityModificationSmall context.approximateDensity)
    (kernelUnavailable :
      ¬context.rapid.reliableBeyondRPAKernelAvailable
        context.approximateDensity)
    (correctionCalculation :
      context.rapid.RapidOscillationCorrectionCalculation
        context.approximateDensity)
    (energyCalculation :
      context.rapid.FirstOrderEnergyCorrectionCalculation
        context.approximateDensity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rapidOscillationCorrection := by
  have setupClaim :=
    atomClaim context .rapidSetup .infiniteRapidOscillationSetup
      (by rfl) ⟨infiniteSystem, rapid⟩
  have smallClaim :=
    atomClaim context .smallModification .smallDensityModification
      (by rfl) smallModification
  have kernelClaim :=
    atomClaim context .kernelUnavailable .beyondRPAKernelUnavailable
      (by rfl) kernelUnavailable
  have correctionCalculationClaim :=
    atomClaim context .rapidCalculation
      .rapidOscillationCorrectionCalculation
      (by rfl) correctionCalculation
  have energyCalculationClaim :=
    atomClaim context .correctionEnergyCalculation
      .firstOrderEnergyCorrectionCalculation
      (by rfl) energyCalculation
  have rapidOutputsFromPremises
      (premises :
        argument.ClaimsHold context.interpretAtom
          [.rapidSetup, .rapidCalculation]) :
      context.rapid.CorrectedExchangeCorrelationEquation
          context.approximateDensity ∧
        context.rapid.CorrectedPotentialEquation
          context.approximateDensity := by
    have setupFromPremises :=
      atomOfPremise context [.rapidSetup, .rapidCalculation]
        premises .rapidSetup .infiniteRapidOscillationSetup
          (by simp) (by rfl)
    have calculationFromPremises :=
      atomOfPremise context [.rapidSetup, .rapidCalculation]
        premises .rapidCalculation .rapidOscillationCorrectionCalculation
          (by simp) (by rfl)
    exact
      calculationFromPremises setupFromPremises.1
        setupFromPremises.2
  have stepsSound :
      argument.StepsSound context.interpretAtom
        rapidOscillationCorrectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRapidSetup, .stateSmallModification,
        .stateKernelUnavailable, .stateRapidCalculation,
        .stateCorrectionEnergyCalculation, .deriveCorrectedXC,
        .deriveCorrectedPotential, .deriveFirstOrderEnergy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRapidSetup
        .rapidSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateSmallModification
        .smallModification (by decide) smallClaim
    · exact certifyPremiseFreeStep context .stateKernelUnavailable
        .kernelUnavailable (by decide) kernelClaim
    · exact certifyPremiseFreeStep context .stateRapidCalculation
        .rapidCalculation (by decide) correctionCalculationClaim
    · exact certifyPremiseFreeStep context .stateCorrectionEnergyCalculation
        .correctionEnergyCalculation (by decide) energyCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCorrectedXC
          [.rapidSetup, .rapidCalculation]
          .correctedXC (by decide) (by decide)
      intro premises
      exact atomClaim context .correctedXC
        .correctedExchangeCorrelationEquation (by rfl)
          (rapidOutputsFromPremises premises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCorrectedPotential
          [.rapidSetup, .rapidCalculation]
          .correctedPotential (by decide) (by decide)
      intro premises
      exact atomClaim context .correctedPotential
        .correctedPotentialEquation (by rfl)
          (rapidOutputsFromPremises premises).2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFirstOrderEnergy
          [.correctedXC, .smallModification, .correctionEnergyCalculation]
          .firstOrderEnergy (by decide) (by decide)
      intro premises
      have correctionFromPremises :=
        atomOfPremise context
          [.correctedXC, .smallModification, .correctionEnergyCalculation]
          premises .correctedXC .correctedExchangeCorrelationEquation
            (by simp) (by rfl)
      have smallFromPremises :=
        atomOfPremise context
          [.correctedXC, .smallModification, .correctionEnergyCalculation]
          premises .smallModification .smallDensityModification
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.correctedXC, .smallModification, .correctionEnergyCalculation]
          premises .correctionEnergyCalculation
            .firstOrderEnergyCorrectionCalculation (by simp) (by rfl)
      exact atomClaim context .firstOrderEnergy
        .firstOrderEnergyCorrectionEquation (by rfl)
          (calculationFromPremises correctionFromPremises
            smallFromPremises)
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .rapidOscillationCorrection
        rapidOscillationCorrectionRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        rapidOscillationCorrectionRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem exact_one_particle_formulation_route_is_semantically_realized
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactVariationalFoundation)
    (exactFunctional :
      context.ground.ExactFunctionalDerivativeAt context.potential (context.ground.densityOf context.state))
    (calculation :
      context.ground.ExactOneParticleCalculation
        context.state context.potential context.particleNumber)
    (notExplicit :
      ¬context.ground.ExplicitExactExchangeCorrelationPotentialKnown) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactOneParticleFormulation := by
  have exactFunctionalClaim :=
    atomClaim context .exactFunctional
      .exactExchangeCorrelationFunctionalDerivative
      (by rfl) exactFunctional
  have calculationClaim :=
    atomClaim context .exactCalculation .exactOneParticleCalculation
      (by rfl) calculation
  have unknownClaim :=
    atomClaim context .explicitPotentialUnknown
      .explicitExactPotentialNotKnown (by rfl) notExplicit
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactOneParticleFormulationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExactFunctional, .stateExactCalculation,
        .deriveExactFormulation, .deriveExactEnergyFormula, .stateExplicitPotentialUnknown,
        .deriveExplicitPotentialObligation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExactFunctional
        .exactFunctional (by decide) exactFunctionalClaim
    · exact certifyPremiseFreeStep context .stateExactCalculation
        .exactCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExactFormulation
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          .exactFormulation (by decide) (by decide)
      intro premises
      have foundationFromPremises :=
        atomOfPremise context
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          premises .hkFoundation .hohenbergKohnVariationalFoundation
            (by simp) (by rfl)
      have decompositionFromPremises :=
        atomOfPremise context
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          premises .universalDecomposition .exactUniversalDecomposition
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          premises .exactSetup .exactGroundStateSetup (by simp) (by rfl)
      have functionalFromPremises :=
        atomOfPremise context
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          premises .exactFunctional .exactExchangeCorrelationFunctionalDerivative
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.hkFoundation, .universalDecomposition, .exactSetup,
            .exactFunctional, .exactCalculation]
          premises .exactCalculation .exactOneParticleCalculation
            (by simp) (by rfl)
      exact atomClaim context .exactFormulation .exactOneParticleFormulation
        (by rfl)
          (context.ground.exact_functional_yields_exact_one_particle_formulation
            context.state context.potential context.particleNumber
            foundationFromPremises decompositionFromPremises setupFromPremises.1
              setupFromPremises.2.1 setupFromPremises.2.2
                functionalFromPremises calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExactEnergyFormula
          [.exactFormulation] .exactEnergyFormula (by decide) (by decide)
      intro premises
      have formulationFromPremises :=
        atomOfPremise context [.exactFormulation] premises
          .exactFormulation .exactOneParticleFormulation (by simp) (by rfl)
      exact atomClaim context .exactEnergyFormula .exactTotalEnergyFormula (by rfl)
        formulationFromPremises.2.2.2.2.2.2.1
    · exact certifyPremiseFreeStep context .stateExplicitPotentialUnknown
        .explicitPotentialUnknown (by decide) unknownClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExplicitPotentialObligation
          [.exactFormulation, .explicitPotentialUnknown]
          .explicitPotentialObligation (by decide) (by decide)
      intro premises
      have formulationFromPremises :=
        atomOfPremise context
          [.exactFormulation, .explicitPotentialUnknown]
          premises .exactFormulation .exactOneParticleFormulation
            (by simp) (by rfl)
      have unknownFromPremises :=
        atomOfPremise context
          [.exactFormulation, .explicitPotentialUnknown]
          premises .explicitPotentialUnknown .explicitExactPotentialNotKnown
            (by simp) (by rfl)
      exact atomClaim context .explicitPotentialObligation
        .exactFormulationRetainsExplicitPotentialObligation (by rfl)
          ⟨formulationFromPremises, unknownFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.exactVariationalFoundation] := by
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using exactCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .exactOneParticleFormulation
        exactOneParticleFormulationRoute (by rfl) (by decide)
          dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper inputs construct a certificate for every Kohn-Sham route. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactSetup :
      context.ground.groundStateFor
          context.state context.potential ∧
        context.ground.nondegenerateGroundStateFor
          context.state context.potential ∧
        context.ground.particleNumber
            (context.ground.densityOf context.state) =
          context.particleNumber)
    (foundation :
      context.ground.HohenbergKohnVariationalFoundation)
    (decomposition :
      context.ground.ExactUniversalDecomposition)
    (localFormula :
      context.ground.LocalExchangeCorrelationFormula)
    (localStationary :
      context.ground.localApproximateStationaryAt
        context.potential context.approximateDensity)
    (occupiedCount :
      context.ground.OccupiedCountMatchesParticleNumber
        context.potential context.approximateDensity)
    (localCalculation :
      context.ground.LocalStationarityCalculation
        context.potential context.approximateDensity)
    (localEnergyCalculation :
      context.ground.LocalEnergyCalculation
        context.potential context.approximateDensity)
    (slaterCalculation :
      context.ground.SlaterExchangeCalculation context.approximateDensity)
    (slowlyVarying :
      context.ground.slowlyVaryingDensity context.approximateDensity)
    (highDensity :
      context.ground.highDensity context.approximateDensity)
    (slowAccuracyCalculation :
      context.ground.SlowVariationAccuracyCalculation
        context.potential context.approximateDensity)
    (highAccuracyCalculation :
      context.ground.HighDensityAccuracyCalculation
        context.potential context.approximateDensity)
    (finiteSystem :
      context.ground.finiteElectronicSystem context.potential)
    (rapidDensity :
      context.ground.rapidDensityVariation context.approximateDensity)
    (surface :
      ∃ position, context.ground.surfaceOrOverlapRegion position)
    (surfaceAssessment :
      context.ground.SurfaceLimitationAssessment
        context.potential context.approximateDensity)
    (largeGap :
      context.ground.largeGapInsulatorRegime context.potential)
    (largeGapAssessment :
      context.ground.LargeGapLimitationAssessment
        context.potential context.approximateDensity)
    (nonlocalOccupiedCount :
      context.ground.NonlocalOccupiedCountMatchesParticleNumber
        context.potential context.nonlocalDensity)
    (nonlocalDecomposition :
      context.ground.NonlocalExchangeDecomposition)
    (nonlocalStationary :
      context.ground.nonlocalApproximateStationaryAt
        context.potential context.nonlocalDensity)
    (nonlocalCalculation :
      context.ground.NonlocalStationarityCalculation
        context.potential context.nonlocalDensity)
    (nonlocalEnergyCalculation :
      context.ground.NonlocalEnergyCalculation
        context.potential context.nonlocalDensity)
    (nonlocalAssessment :
      context.ground.NonlocalSurfaceAssessment
        context.potential context.nonlocalDensity)
    (thermalFoundation :
      context.thermal.finiteTemperatureVariationalFoundation
        context.temperature)
    (thermalDecomposition :
      context.thermal.ExactThermalDecomposition context.temperature)
    (thermalFormula :
      context.thermal.LocalThermalExchangeCorrelationFormula
        context.temperature)
    (thermalStationary :
      context.thermal.thermalLocalStationaryAt
        context.temperature
          (context.thermal.thermalDensity context.temperature))
    (thermalCalculation :
      context.thermal.ThermalStationarityCalculation
        context.temperature
          (context.thermal.thermalDensity context.temperature))
    (lowTemperature :
      context.thermal.lowTemperatureRegime context.temperature)
    (specificHeatCalculation :
      context.thermal.LowTemperatureSpecificHeatCalculation
        context.temperature)
    (zeroField :
      context.spin.zeroFieldDensity context.approximateDensity)
    (paramagnetic :
      context.spin.paramagneticReferenceState context.approximateDensity)
    (weakField :
      context.spin.weakMagneticField context.field)
    (smallMagnetization :
      context.spin.smallMagnetization context.magnetization)
    (spinCalculation :
      context.spin.SpinResponseCalculation
        context.approximateDensity context.field context.magnetization)
    (infiniteSystem :
      context.rapid.infiniteElectronicSystem context.approximateDensity)
    (rapidOscillations :
      context.rapid.rapidQuantumDensityOscillations
        context.approximateDensity)
    (smallModification :
      context.rapid.densityModificationSmall context.approximateDensity)
    (kernelUnavailable :
      ¬context.rapid.reliableBeyondRPAKernelAvailable
        context.approximateDensity)
    (rapidCalculation :
      context.rapid.RapidOscillationCorrectionCalculation
        context.approximateDensity)
    (correctionEnergyCalculation :
      context.rapid.FirstOrderEnergyCorrectionCalculation
        context.approximateDensity)
    (exactFunctional :
      context.ground.ExactFunctionalDerivativeAt context.potential (context.ground.densityOf context.state))
    (exactCalculation :
      context.ground.ExactOneParticleCalculation
        context.state context.potential context.particleNumber)
    (notExplicit :
      ¬context.ground.ExplicitExactExchangeCorrelationPotentialKnown) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have exactFoundation :=
    exact_variational_foundation_route_is_semantically_realized
      context exactSetup foundation decomposition
  have localEquations :=
    local_self_consistent_equations_route_is_semantically_realized
      context exactFoundation localFormula localStationary occupiedCount
        localCalculation localEnergyCalculation slaterCalculation
  have accuracy :=
    accuracy_and_scope_route_is_semantically_realized
      context exactFoundation localEquations slowlyVarying highDensity
        slowAccuracyCalculation highAccuracyCalculation finiteSystem
          rapidDensity surface surfaceAssessment largeGap largeGapAssessment
  have nonlocal :=
    nonlocal_exchange_alternative_route_is_semantically_realized
      context exactFoundation nonlocalOccupiedCount nonlocalDecomposition
        nonlocalStationary nonlocalCalculation nonlocalEnergyCalculation nonlocalAssessment
  have thermal :=
    finite_temperature_extension_route_is_semantically_realized
      context thermalFoundation thermalDecomposition thermalFormula
        thermalStationary thermalCalculation lowTemperature
          specificHeatCalculation
  have spin :=
    spin_response_extension_route_is_semantically_realized
      context zeroField paramagnetic weakField smallMagnetization
        spinCalculation
  have rapid :=
    rapid_oscillation_correction_route_is_semantically_realized
      context infiniteSystem rapidOscillations smallModification
        kernelUnavailable rapidCalculation correctionEnergyCalculation
  have exactFormulation :=
    exact_one_particle_formulation_route_is_semantically_realized
      context exactFoundation exactFunctional exactCalculation notExplicit
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.KohnSham1965
