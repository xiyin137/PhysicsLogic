import PhysicsLogic.Papers.SeibergWitten1994.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Seiberg-Witten 1994

The hand-written ledgers distinguish actual massless monopole particles,
their selected electric/magnetic locality and BPS data, the elliptic-period
solution, mass-deformed monopole condensation, confinement, and the separate
spectrum-jumping caveat. The finite countermodels ensure that monodromy
matrices, vanishing magnetic periods, named magnetic elementarity, or a real
modulus path cannot silently provide the missing physical conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Logic

namespace Fidelity

open EffectiveThetaMonodromyData
open Framework.Countermodels
open MonopolePointPeriodReadout
open MonopoleVacuum.Countermodels

/-- Actual infrared monopole matter requires both particle and locality inputs. -/
def infraredMonopoleDependencySteps : List StepId :=
  [
    .assembleInfraredMonopole,
    .assumeMasslessParticles,
    .importCentralCharge,
    .importBPSMass,
    .calculateMonopoleMonodromy,
    .supplyMonopoleCalculation,
    .passToMagneticDescription,
    .retainMonopolePointScope,
    .excludeMasslessSelectedElectron,
    .excludeOriginalElectricPhoton,
    .supplyElectricPhotonPrinciple,
    .supplyDualityPrinciple,
    .supplyInfraredFreedomPrinciple
  ]

/-- The exact period solution retains its independent construction contracts. -/
def exactSolutionDependencySteps : List StepId :=
  [
    .concludeExactSolution,
    .specifyTheory,
    .establishAsymptoticFreedom,
    .supplyAsymptoticCalculation,
    .stateQuantumZ2,
    .supplyZ2Calculation,
    .deriveMetricObstruction,
    .supplyMetricCalculation,
    .assumeMinimalSingularities,
    .assumeMasslessParticles,
    .evaluatePeriods,
    .constructCurve,
    .supplyConstructionData,
    .selectDifferential,
    .identifyPeriods,
    .supplyPeriodEvaluation,
    .supplyUniqueness,
    .supplyMassDictionary
  ]

/-- Magnetic condensation requires the actual mass-deformed matter route. -/
def monopoleCondensationDependencySteps : List StepId :=
  [
    .deriveCondensate,
    .solveVacuumEquations,
    .fixSuperpotential,
    .addMassDeformation,
    .assembleInfraredMonopole,
    .assumeMasslessParticles,
    .importCentralCharge,
    .importBPSMass,
    .calculateMonopoleMonodromy,
    .supplyMonopoleCalculation,
    .passToMagneticDescription,
    .retainMonopolePointScope,
    .excludeMasslessSelectedElectron,
    .excludeOriginalElectricPhoton,
    .supplyElectricPhotonPrinciple,
    .supplyDualityPrinciple,
    .supplyInfraredFreedomPrinciple,
    .supplyNonrenormalization,
    .supplyNontrivialDeformation,
    .supplyVacuumCalculation,
    .identifyMonopoleMatter
  ]

/-- Confinement additionally consumes its separately supplied physical bridge. -/
def confinementDependencySteps : List StepId :=
  [
    .inferConfinement,
    .identifyLocalFields,
    .assembleInfraredMonopole,
    .assumeMasslessParticles,
    .importCentralCharge,
    .importBPSMass,
    .calculateMonopoleMonodromy,
    .supplyMonopoleCalculation,
    .passToMagneticDescription,
    .retainMonopolePointScope,
    .excludeMasslessSelectedElectron,
    .excludeOriginalElectricPhoton,
    .supplyElectricPhotonPrinciple,
    .supplyDualityPrinciple,
    .supplyInfraredFreedomPrinciple,
    .identifyMonopoleMatter,
    .addMassDeformation,
    .supplyNonrenormalization,
    .supplyFieldIdentification,
    .deriveCondensate,
    .solveVacuumEquations,
    .fixSuperpotential,
    .supplyNontrivialDeformation,
    .supplyVacuumCalculation,
    .supplyConfinementPrinciple
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .infraredMonopole,
      expectedSteps := infraredMonopoleDependencySteps },
    { claim := .exactSolution,
      expectedSteps := exactSolutionDependencySteps },
    { claim := .monopoleCondensation,
      expectedSteps := monopoleCondensationDependencySteps },
    { claim := .confinement,
      expectedSteps := confinementDependencySteps },
    { claim := .canJump,
      expectedSteps :=
        [.allowSpectrumJumping, .importBPSMass,
          .supplySpectrumJumpingPrinciple] },
   { claim := .vacuumAgreement,
     expectedSteps :=
       [.compareVacuumRoutes, .countVacua, .assumeMasslessParticles, .deriveCondensate,
        .solveVacuumEquations, .fixSuperpotential, .addMassDeformation,
        .assembleInfraredMonopole, .importCentralCharge, .importBPSMass,
        .calculateMonopoleMonodromy, .supplyMonopoleCalculation, .passToMagneticDescription,
        .retainMonopolePointScope, .excludeMasslessSelectedElectron,
        .excludeOriginalElectricPhoton, .supplyElectricPhotonPrinciple,
        .supplyDualityPrinciple, .supplyInfraredFreedomPrinciple, .supplyNonrenormalization,
        .supplyNontrivialDeformation, .supplyVacuumCalculation, .identifyMonopoleMatter,
        .deriveDyonCondensation, .supplyDyonCondensationPrinciple,
        .supplyVacuumCountPrinciple, .matchChiralBreaking, .calculateN2ChiralAnomaly,
        .specifyTheory, .supplyN2ChiralAnomalyCalculation,
        .restrictMassDeformedChiralSymmetry, .supplyMassDeformationZ4Calculation,
        .stateSpontaneousChiralBreaking, .supplyChiralCountingPrinciple] },
   { claim := .notGloballyInvariant,
     expectedSteps :=
       [.rejectGlobalInvariance, .allowSpectrumJumping, .importBPSMass,
        .supplySpectrumJumpingPrinciple, .supplySpectrumInvarianceObstruction] },
   { claim := .localityObstruction,
     expectedSteps :=
       [.deriveLocalityObstruction, .supplyLocalityPrinciple] },
   { claim := .weakMagnetic,
     expectedSteps :=
       [.passToMagneticDescription, .assumeMasslessParticles, .retainMonopolePointScope,
        .excludeMasslessSelectedElectron, .importCentralCharge, .importBPSMass,
        .excludeOriginalElectricPhoton, .supplyElectricPhotonPrinciple,
        .supplyDualityPrinciple, .supplyInfraredFreedomPrinciple] },
   { claim := .dyonMonodromy,
     expectedSteps :=
       [.deriveDyonMonodromy, .composeMonodromies, .assumeMinimalSingularities,
        .supplyCompositionPrinciple, .calculateInfinityMonodromy,
        .establishAsymptoticFreedom, .specifyTheory, .supplyAsymptoticCalculation,
        .supplyInfinityCalculation, .calculateMonopoleMonodromy, .assumeMasslessParticles,
        .supplyMonopoleCalculation, .supplyDyonIdentification] },
   { claim := .twoVacua,
     expectedSteps :=
       [.countVacua, .assumeMasslessParticles, .deriveCondensate, .solveVacuumEquations,
        .fixSuperpotential, .addMassDeformation, .assembleInfraredMonopole,
        .importCentralCharge, .importBPSMass, .calculateMonopoleMonodromy,
        .supplyMonopoleCalculation, .passToMagneticDescription, .retainMonopolePointScope,
        .excludeMasslessSelectedElectron, .excludeOriginalElectricPhoton,
        .supplyElectricPhotonPrinciple, .supplyDualityPrinciple,
        .supplyInfraredFreedomPrinciple, .supplyNonrenormalization,
        .supplyNontrivialDeformation, .supplyVacuumCalculation, .identifyMonopoleMatter,
        .deriveDyonCondensation, .supplyDyonCondensationPrinciple,
        .supplyVacuumCountPrinciple] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .infraredMonopole,
      expectedStatuses :=
        [.paperDerivation, .authorExpectation, .importedResult,
          .physicalPrinciple, .deferredCalculation] },
    { claim := .exactSolution,
      expectedStatuses :=
        [.paperDerivation, .physicalPrinciple, .importedResult,
          .authorExpectation, .definition, .deferredCalculation] },
    { claim := .monopoleCondensation,
      expectedStatuses :=
        [.paperDerivation, .deformationArgument, .authorExpectation,
          .importedResult, .physicalPrinciple, .deferredCalculation] },
    { claim := .confinement,
      expectedStatuses :=
        [.physicalPrinciple, .paperDerivation, .authorExpectation,
          .importedResult, .deferredCalculation, .deformationArgument] },
    { claim := .canJump,
      expectedStatuses := [.physicalPrinciple] },
   { claim := .vacuumAgreement,
     expectedStatuses :=
       [.paperDerivation, .authorExpectation, .deformationArgument, .importedResult,
        .physicalPrinciple, .deferredCalculation, .logicalRule] },
   { claim := .notGloballyInvariant,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple] },
   { claim := .localityObstruction,
     expectedStatuses :=
       [.physicalPrinciple] },
   { claim := .weakMagnetic,
     expectedStatuses :=
       [.physicalPrinciple, .authorExpectation, .paperDerivation, .importedResult] },
   { claim := .dyonMonodromy,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .authorExpectation, .deferredCalculation,
        .importedResult] },
   { claim := .twoVacua,
     expectedStatuses :=
       [.paperDerivation, .authorExpectation, .deformationArgument, .importedResult,
        .physicalPrinciple, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .localDualityAndBPS, expectedRoutes := [] },
    { route := .singularityReconstruction,
      expectedRoutes := [.localDualityAndBPS] },
    { route := .exactSolution,
      expectedRoutes := [.singularityReconstruction] },
    { route := .confinement,
      expectedRoutes := [.singularityReconstruction] },
    { route := .vacuumMatching,
      expectedRoutes := [.confinement] },
    { route := .spectrumCaveat,
      expectedRoutes := [.singularityReconstruction] }
  ]

inductive BoundaryId where
  | correctMonodromyNotMasslessParticleExistence
  | namedSingularitiesNotMinimalSupport
  | vanishingMagneticPeriodNotElectricIsolation
  | nonzeroElectricPeriodNotPrintedNormalization
  | thetaCircuitNotWittenChargePreservation
  | quantumRelabelingNotWeylChargeReversal
  | magneticElementarityNotOriginalPhotonObstruction
  | monopoleChargeNotHiggsWinding
  | unitWindingNotQuantizedMagneticFlux
  | undeformedVacuumNotMonopoleCondensation
  | zeroDerivativeVacuumNotMonopoleCondensation
  | fTermStationarityNotDFlatVacuum
  | electricCondensateNotMagneticCondensate
  | magneticCondensateNotDualPhotonMass
  | magneticHiggsMassNotElectricConfinement
  | realAxisPathNotImaginaryMagneticPeriod
  | realAxisPathNotNonrealPeriodRatio
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .correctMonodromyNotMasslessParticleExistence =>
      PaperFidelity.Separates
        (Framework.Countermodels.ReducedSingularityParticleReadout.HasCorrectMonodromyAndChargeData
            Framework.Countermodels.chargeLabelsWithoutParticleExistence ∧
          Framework.Countermodels.ReducedSingularityParticleReadout.HasVanishingCentralChargeData
              Framework.Countermodels.chargeLabelsWithoutParticleExistence ∧
            Framework.Countermodels.ReducedSingularityParticleReadout.HasBPSMassSquaredData
                Framework.Countermodels.chargeLabelsWithoutParticleExistence)
        (Framework.Countermodels.ReducedSingularityParticleReadout.HasMasslessMonopoleDyonParticles
          Framework.Countermodels.chargeLabelsWithoutParticleExistence)
  | .namedSingularitiesNotMinimalSupport =>
      PaperFidelity.Separates
        (PairwiseDistinctSingularityPointsAt
            Framework.Countermodels.TestSingularityPoint.infinity
              Framework.Countermodels.TestSingularityPoint.monopole
                Framework.Countermodels.TestSingularityPoint.dyon ∧
          NamedSingularityPointsAt
            Framework.Countermodels.namedSingularityPointsWithExtraAt
              Framework.Countermodels.TestSingularityPoint.infinity
                Framework.Countermodels.TestSingularityPoint.monopole
                  Framework.Countermodels.TestSingularityPoint.dyon)
        (ExactlyThreeSingularitiesAt
          Framework.Countermodels.namedSingularityPointsWithExtraAt
            Framework.Countermodels.TestSingularityPoint.infinity
              Framework.Countermodels.TestSingularityPoint.monopole
                Framework.Countermodels.TestSingularityPoint.dyon)
  | .vanishingMagneticPeriodNotElectricIsolation =>
      PaperFidelity.Separates
        (Framework.Countermodels.PeriodIsolationReadout.HasVanishingMagneticPeriod
            Framework.Countermodels.coincidentElectricAndMagneticZero ∧
          Framework.Countermodels.PeriodIsolationReadout.HasBPSPeriodMassData
            Framework.Countermodels.coincidentElectricAndMagneticZero)
        (Framework.Countermodels.PeriodIsolationReadout.HasNonzeroElectricPeriod
          Framework.Countermodels.coincidentElectricAndMagneticZero)
  | .nonzeroElectricPeriodNotPrintedNormalization =>
      PaperFidelity.Separates
        (wrongNonzeroMonopolePointPeriods.modulusCoordinateValue = 1 ∧
          wrongNonzeroMonopolePointPeriods.magneticPeriodValue = 0 ∧
            wrongNonzeroMonopolePointPeriods.electricPeriodValue ≠ 0)
        (MonopolePointPeriodReadout.HasPrintedSourceNormalization
          wrongNonzeroMonopolePointPeriods)
  | .thetaCircuitNotWittenChargePreservation =>
      PaperFidelity.Separates
        (EffectiveThetaMonodromyData.ThetaShiftsByFourPi
            fourPiCircuitWithoutRelabeling ∧
          fourPiCircuitWithoutRelabeling.chargeAfterCircuit =
            fourPiCircuitWithoutRelabeling.chargeBeforeCircuit)
        (EffectiveThetaMonodromyData.WittenEffectChargeIsPreserved
          fourPiCircuitWithoutRelabeling)
  | .quantumRelabelingNotWeylChargeReversal =>
      PaperFidelity.Separates
        ((ElectromagneticMonodromy.tMinusTwo.actOnCharge
              ElectromagneticCharge.monopole).magnetic = 1 ∧
          (ElectromagneticMonodromy.tMinusTwo.actOnCharge
              ElectromagneticCharge.monopole).electric = -2)
        ((ElectromagneticMonodromy.chargeReversal.actOnCharge
          ElectromagneticCharge.monopole).magnetic = 1)
  | .magneticElementarityNotOriginalPhotonObstruction =>
      PaperFidelity.Separates
        (Framework.Countermodels.LocalMagneticDescriptionReadout.HasValidWeakMagneticPatch
            Framework.Countermodels.monopoleElementaryInBothPhotonDescriptions ∧
          Framework.Countermodels.LocalMagneticDescriptionReadout.HasElementaryMagneticMonopole
            Framework.Countermodels.monopoleElementaryInBothPhotonDescriptions)
        (Framework.Countermodels.LocalMagneticDescriptionReadout.HasOriginalPhotonObstruction
          Framework.Countermodels.monopoleElementaryInBothPhotonDescriptions)
  | .monopoleChargeNotHiggsWinding =>
      PaperFidelity.Separates
        (MagneticSolitonTopologyReadout.HasSourceMagneticCharge
            monopoleChargeWithoutHiggsWinding ∧
          MagneticSolitonTopologyReadout.HasLocalizedFiniteEnergy
            monopoleChargeWithoutHiggsWinding)
        (MagneticSolitonTopologyReadout.HasSourceAsymptoticHiggsTopology
          monopoleChargeWithoutHiggsWinding)
  | .unitWindingNotQuantizedMagneticFlux =>
      PaperFidelity.Separates
        (MagneticSolitonTopologyReadout.HasSourceMagneticCharge
            windingWithoutQuantizedFlux ∧
          MagneticSolitonTopologyReadout.HasSourceAsymptoticHiggsTopology
            windingWithoutQuantizedFlux)
        (MagneticSolitonTopologyReadout.HasSourceQuantizedMagneticFlux
          windingWithoutQuantizedFlux)
  | .undeformedVacuumNotMonopoleCondensation =>
      PaperFidelity.Separates
        (MonopoleVacuum.SatisfiesVacuumEquations
          MonopoleVacuum.Countermodels.undeformedUncondensedVacuum
            MonopoleVacuum.Countermodels.sourceMonopolePatch)
        (MonopoleVacuum.HasNonzeroMonopoleFields
          MonopoleVacuum.Countermodels.undeformedUncondensedVacuum)
  | .zeroDerivativeVacuumNotMonopoleCondensation =>
      PaperFidelity.Separates
        (MonopoleVacuum.SatisfiesVacuumEquations
            zeroDerivativeUncondensedVacuum sourceMonopolePatch ∧
          zeroDerivativeUncondensedVacuum.massParameter ≠ 0)
        (MonopoleVacuum.HasNonzeroMonopoleFields
          MonopoleVacuum.Countermodels.zeroDerivativeUncondensedVacuum)
  | .fTermStationarityNotDFlatVacuum =>
      PaperFidelity.Separates
        (MonopoleVacuum.Countermodels.SatisfiesOnlyFtermVacuumEquations
          MonopoleVacuum.Countermodels.dFlatnessViolatingVacuum
            MonopoleVacuum.Countermodels.sourceMonopolePatch)
        (MonopoleVacuum.SatisfiesVacuumEquations
          MonopoleVacuum.Countermodels.dFlatnessViolatingVacuum
            MonopoleVacuum.Countermodels.sourceMonopolePatch)
  | .electricCondensateNotMagneticCondensate =>
      PaperFidelity.Separates
        (MonopoleVacuum.SatisfiesVacuumEquations
            MonopoleVacuum.Countermodels.sourceCondensedVacuum
              MonopoleVacuum.Countermodels.electricallyChargedPatch ∧
          MonopoleVacuum.RealizesChargeCondensate
            MonopoleVacuum.Countermodels.sourceCondensedVacuum
              MonopoleVacuum.Countermodels.electricallyChargedPatch
                ElectromagneticCharge.electron)
        (MonopoleVacuum.RealizesChargeCondensate
          MonopoleVacuum.Countermodels.sourceCondensedVacuum
            MonopoleVacuum.Countermodels.electricallyChargedPatch
              ElectromagneticCharge.monopole)
  | .magneticCondensateNotDualPhotonMass =>
      PaperFidelity.Separates
        (MagneticCondensateOutcomeReadout.HasMagneticChargeCondensate
          magneticCondensateWithoutHiggsBridge)
        (MagneticCondensateOutcomeReadout.HasMagneticHiggsMass
          magneticCondensateWithoutHiggsBridge)
  | .magneticHiggsMassNotElectricConfinement =>
      PaperFidelity.Separates
        (MagneticCondensateOutcomeReadout.HasMagneticChargeCondensate
            magneticHiggsMassWithoutConfinementBridge ∧
          MagneticCondensateOutcomeReadout.HasMagneticHiggsMass
            magneticHiggsMassWithoutConfinementBridge)
        (MagneticCondensateOutcomeReadout.HasElectricConfinementTension
          magneticHiggsMassWithoutConfinementBridge)
  | .realAxisPathNotImaginaryMagneticPeriod =>
      PaperFidelity.Separates
        (Framework.Countermodels.RealAxisPathReadout.HasExteriorRealAxisPath
          Framework.Countermodels.pathWithoutNonrealRatio)
        (RealAxisPeriodReadout.HasPureImaginaryNonzeroMagneticPeriod
          Framework.Countermodels.pathWithoutNonrealRatio.periodReadout)
  | .realAxisPathNotNonrealPeriodRatio =>
      PaperFidelity.Separates
        (Framework.Countermodels.RealAxisPathReadout.HasExteriorRealAxisPath
          Framework.Countermodels.pathWithoutNonrealRatio)
        (RealAxisPeriodReadout.HasNonrealPeriodRatio
          Framework.Countermodels.pathWithoutNonrealRatio.periodReadout)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | correctMonodromyNotMasslessParticleExistence =>
      rcases
          Framework.Countermodels.correct_monodromy_matrices_do_not_supply_massless_particles with
        ⟨monodromy, centralCharge, masses, _monopoleCount, _dyonCount,
          notParticles⟩
      exact ⟨⟨monodromy, centralCharge, masses⟩, notParticles⟩
  | namedSingularitiesNotMinimalSupport =>
      rcases named_distinct_singularities_do_not_supply_exact_three_singularity_support with
        ⟨distinct, named, notMinimal⟩
      exact ⟨⟨distinct, named⟩, notMinimal⟩
  | vanishingMagneticPeriodNotElectricIsolation =>
      rcases
          Framework.Countermodels.vanishing_magnetic_period_does_not_force_nonzero_electric_period with
        ⟨magneticZero, masses, _electronZero, notElectric⟩
      exact ⟨⟨magneticZero, masses⟩, notElectric⟩
  | nonzeroElectricPeriodNotPrintedNormalization =>
      rcases nonzero_electric_period_does_not_fix_printed_normalization with
        ⟨modulus, magnetic, electric, notNormalized⟩
      exact ⟨⟨modulus, magnetic, electric⟩, notNormalized⟩
  | thetaCircuitNotWittenChargePreservation =>
      rcases theta_circuit_without_charge_relabeling_does_not_preserve_witten_charge with
        ⟨shift, _notRelabeled, notPreserved⟩
      exact ⟨⟨shift, rfl⟩, notPreserved⟩
  | quantumRelabelingNotWeylChargeReversal =>
      rcases ElectromagneticMonodromy.t_minus_two_relabels_but_does_not_reverse_monopole_magnetic_charge with
        ⟨magnetic, electric, reversal⟩
      refine ⟨⟨magnetic, electric⟩, ?_⟩
      intro identified
      have impossible : (-1 : ℤ) = 1 := reversal.symm.trans identified
      norm_num at impossible
  | magneticElementarityNotOriginalPhotonObstruction =>
      rcases
          Framework.Countermodels.magnetic_elementarity_does_not_supply_original_photon_obstruction with
        ⟨patch, monopole, _pairing, _electricCount, notObstruction⟩
      exact ⟨⟨patch, monopole⟩, notObstruction⟩
  | monopoleChargeNotHiggsWinding =>
      rcases monopole_charge_does_not_supply_asymptotic_higgs_winding with
        ⟨charge, localized, noWinding⟩
      exact ⟨⟨charge, localized⟩, noWinding⟩
  | unitWindingNotQuantizedMagneticFlux =>
      rcases unit_higgs_winding_does_not_supply_quantized_magnetic_flux with
        ⟨charge, topology, noFlux⟩
      exact ⟨⟨charge, topology⟩, noFlux⟩
  | undeformedVacuumNotMonopoleCondensation =>
      rcases zero_mass_vacuum_equations_do_not_force_monopole_condensation with
        ⟨equations, _trivialDeformation, noFields, _offMonopolePoint⟩
      exact ⟨equations, noFields⟩
  | zeroDerivativeVacuumNotMonopoleCondensation =>
      rcases zero_modulus_derivative_does_not_force_monopole_condensation with
        ⟨equations, nonzeroMass, _trivialDerivative, noFields⟩
      exact ⟨⟨equations, nonzeroMass⟩, noFields⟩
  | fTermStationarityNotDFlatVacuum =>
      exact f_term_stationarity_does_not_supply_d_flatness
  | electricCondensateNotMagneticCondensate =>
      rcases charged_condensate_does_not_determine_magnetic_charge with
        ⟨equations, electricCondensate, notMagnetic⟩
      exact ⟨⟨equations, electricCondensate⟩, notMagnetic⟩
  | magneticCondensateNotDualPhotonMass =>
      exact magnetic_condensate_does_not_supply_a_dual_photon_higgs_mass
  | magneticHiggsMassNotElectricConfinement =>
      rcases magnetic_higgs_mass_does_not_supply_electric_confinement with
        ⟨condensate, higgs, noConfinement⟩
      exact ⟨⟨condensate, higgs⟩, noConfinement⟩
  | realAxisPathNotImaginaryMagneticPeriod =>
      rcases
          Framework.Countermodels.real_axis_path_does_not_supply_nonreal_period_ratio with
        ⟨path, notImaginary, _notRatio⟩
      exact ⟨path, notImaginary⟩
  | realAxisPathNotNonrealPeriodRatio =>
      rcases
          Framework.Countermodels.real_axis_path_does_not_supply_nonreal_period_ratio with
        ⟨path, _notImaginary, notRatio⟩
      exact ⟨path, notRatio⟩

/-- Every source-local branch is an explicit independent physical premise. -/
theorem fidelity_certificate
    {T : SWTypes}
    [AddCommGroup T.Period] [Norm T.Period]
    [CommRing T.Value] [IsDomain T.Value]
    (context : SemanticContext T)
    (localCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDualityAndBPS)
    (singularities :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularityReconstruction)
    (solution :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (confinement :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .confinement)
    (vacua :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumMatching)
    (spectrum :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spectrumCaveat) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      localCertificate singularities solution confinement vacua spectrum route.id

end Fidelity

end PhysicsLogic.Papers.SeibergWitten1994
