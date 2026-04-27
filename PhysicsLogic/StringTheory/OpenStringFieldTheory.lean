import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Classical bosonic OSFT BV package data from open-string off-shell geometry. -/
structure ClassicalBosonicOsftBvData (OpenField : Type*) where
  openFieldSpaceSplitIntoFieldAndAntifieldSectors : SourceClaim
  dualBasesAndOddSymplecticPairingSpecified : SourceClaim
  cyclicOpenVerticesFromBoundaryModuliChains : SourceClaim
  geometricMasterEquationForOpenVertices : SourceClaim
  vertexNormalizationRecursionSatisfied : SourceClaim
  classicalActionFunctional : QFT.PathIntegral.ComplexActionFunctional OpenField
  actionInterpretedAsFunctionalNotScalarObservable : SourceClaim
/-- Section 15.1.1 package:
BV formulation of classical bosonic OSFT with cyclic vertices, odd symplectic
pairing, and geometric-master-equation consistency. -/
def ClassicalBosonicOsftBvPackage
    {OpenField : Type*} (data : ClassicalBosonicOsftBvData OpenField) : Prop :=
  data.openFieldSpaceSplitIntoFieldAndAntifieldSectors /\
  data.dualBasesAndOddSymplecticPairingSpecified /\
  data.cyclicOpenVerticesFromBoundaryModuliChains /\
  data.geometricMasterEquationForOpenVertices /\
  data.vertexNormalizationRecursionSatisfied /\
  data.actionInterpretedAsFunctionalNotScalarObservable

/-- Source-claim discharge definition for Section 15.1.1 classical bosonic OSFT BV package. -/
def classical_bosonic_osft_bv_package_via_source_claim
    {OpenField : Type*}
    (data : ClassicalBosonicOsftBvData OpenField)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftClassicalBvAInfinityStructure
      (ClassicalBosonicOsftBvPackage data)) :
    ClassicalBosonicOsftBvPackage data :=
  h_source.discharge

/-- Classical bosonic OSFT equation/gauge-structure data. -/
structure OsftEquationGaugeAInfinityData where
  brstOperatorAndHigherBracketsDefineAInfinityStructure : SourceClaim
  classicalEquationOfMotionUsesOpenBrackets : SourceClaim
  gaugeTransformationGeneratedByQPsi : SourceClaim
  qPsiNilpotencyEquivalentToEom : SourceClaim
  gaugeAlgebraClosureEncodedByAInfinityRelations : SourceClaim
/-- Section 15.1.2 package:
OSFT equations, gauge transformations, and `A_infinity` consistency. -/
def OsftEquationGaugeAInfinityPackage
    (data : OsftEquationGaugeAInfinityData) : Prop :=
  data.brstOperatorAndHigherBracketsDefineAInfinityStructure /\
  data.classicalEquationOfMotionUsesOpenBrackets /\
  data.gaugeTransformationGeneratedByQPsi /\
  data.qPsiNilpotencyEquivalentToEom /\
  data.gaugeAlgebraClosureEncodedByAInfinityRelations

/-- Source-claim discharge definition for Section 15.1.2 equation/gauge `A_infinity` package. -/
def osft_equation_gauge_ainfinity_package_via_source_claim
    (data : OsftEquationGaugeAInfinityData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftEquationGaugeAInfinityRelations
      (OsftEquationGaugeAInfinityPackage data)) :
    OsftEquationGaugeAInfinityPackage data :=
  h_source.discharge

/-- Witten cubic OSFT data and star-algebra properties. -/
structure WittenCubicOsftData where
  quadraticDifferentialDecompositionIntoStrips : SourceClaim
  cubicVerticesAloneCoverTreeOpenModuli : SourceClaim
  starProductDefinedFromThreeStringVertex : SourceClaim
  starAssociativityHolds : SourceClaim
  cubicEquationAndGaugeVariation : SourceClaim

/-- Section 15.1.3 package:
Witten cubic OSFT with associative star product and cubic interaction. -/
def WittenCubicOsftPackage (data : WittenCubicOsftData) : Prop :=
  data.quadraticDifferentialDecompositionIntoStrips /\
  data.cubicVerticesAloneCoverTreeOpenModuli /\
  data.starProductDefinedFromThreeStringVertex /\
  data.starAssociativityHolds /\
  data.cubicEquationAndGaugeVariation

/-- Source-claim discharge definition for Section 15.1.3 Witten cubic OSFT package. -/
def witten_cubic_osft_package_via_source_claim
    (data : WittenCubicOsftData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftWittenCubicStarAlgebra
      (WittenCubicOsftPackage data)) :
    WittenCubicOsftPackage data :=
  h_source.discharge

/-- Open-string tachyon-condensation level-truncation data. -/
structure OsftTachyonCondensationLevelData where
  tachyonModeIncludedInOpenStringFieldAnsatz : SourceClaim
  levelZeroPotentialHasNontrivialLocalExtremum : SourceClaim
  levelZeroEnergyFractionCancellation : Dimless
  higherLevelTruncationImprovesTensionCancellation : SourceClaim
  exactTachyonVacuumExpectedToCancelFullBraneTension : SourceClaim
/-- Section 15.2 package:
level-truncation evidence for open-string tachyon condensation and tension
cancelation. -/
def OsftTachyonCondensationLevelPackage
    (data : OsftTachyonCondensationLevelData) : Prop :=
  data.levelZeroEnergyFractionCancellation > 0 /\
  data.levelZeroEnergyFractionCancellation < 1 /\
  data.tachyonModeIncludedInOpenStringFieldAnsatz /\
  data.levelZeroPotentialHasNontrivialLocalExtremum /\
  data.higherLevelTruncationImprovesTensionCancellation /\
  data.exactTachyonVacuumExpectedToCancelFullBraneTension

/-- Source-claim discharge definition for Section 15.2 level-truncation tachyon-condensation package. -/
def osft_tachyon_condensation_level_package_via_source_claim
    (data : OsftTachyonCondensationLevelData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftTachyonCondensationLevelTruncation
      (OsftTachyonCondensationLevelPackage data)) :
    OsftTachyonCondensationLevelPackage data :=
  h_source.discharge

/-- Wedge-state and `KBc` algebra data. -/
structure KbcWedgeAlgebraData where
  wedgeSemigroupUnderStarProduct : SourceClaim
  sliverFrameRepresentation : SourceClaim
  kAndBDefinedAsStripInsertions : SourceClaim
  cGeneratorDefinedAtMidpointFrame : SourceClaim
  kbcAlgebraRelationsSatisfied : SourceClaim
/-- Section 15.2.1 package:
wedge states and `KBc` algebra relations used in analytic OSFT solutions. -/
def KbcWedgeAlgebraPackage (data : KbcWedgeAlgebraData) : Prop :=
  data.wedgeSemigroupUnderStarProduct /\
  data.sliverFrameRepresentation /\
  data.kAndBDefinedAsStripInsertions /\
  data.cGeneratorDefinedAtMidpointFrame /\
  data.kbcAlgebraRelationsSatisfied

/-- Source-claim discharge definition for Section 15.2.1 wedge/`KBc` algebra package. -/
def kbc_wedge_algebra_package_via_source_claim
    (data : KbcWedgeAlgebraData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftKbcAlgebraWedgeStates
      (KbcWedgeAlgebraPackage data)) :
    KbcWedgeAlgebraPackage data :=
  h_source.discharge

/-- Tachyon-vacuum solution data in the `KBc` formulation. -/
structure TachyonVacuumKbcData where
  explicitKbcTachyonVacuumSolution : SourceClaim
  solutionSatisfiesCubicEquation : SourceClaim
  homotopyOperatorShowsTrivialCohomology : SourceClaim
  noPhysicalOpenExcitationsAroundVacuum : SourceClaim
  vacuumActionCancelsBraneTensionExactly : SourceClaim
/-- Section 15.2.2 package:
analytic `KBc` tachyon-vacuum solution with trivial open-string cohomology and
exact brane-tension cancellation. -/
def TachyonVacuumKbcPackage (data : TachyonVacuumKbcData) : Prop :=
  data.explicitKbcTachyonVacuumSolution /\
  data.solutionSatisfiesCubicEquation /\
  data.homotopyOperatorShowsTrivialCohomology /\
  data.noPhysicalOpenExcitationsAroundVacuum /\
  data.vacuumActionCancelsBraneTensionExactly

/-- Source-claim discharge definition for Section 15.2.2 tachyon-vacuum `KBc` package. -/
def tachyon_vacuum_kbc_package_via_source_claim
    (data : TachyonVacuumKbcData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftTachyonVacuumExactSolution
      (TachyonVacuumKbcPackage data)) :
    TachyonVacuumKbcPackage data :=
  h_source.discharge

/-- Exactly-marginal-deformation solution data in bosonic OSFT. -/
structure OsftMarginalDeformationData where
  perturbativeStringFieldExpansionInLambda : SourceClaim
  kiermaierOkawaLeftRightSolutionsConstructed : SourceClaim
  realityConditionRecoveredByGaugeTransformAndUSquareRoot : SourceClaim
  regularizedNonintegrableOpePrescription : SourceClaim
  boundaryStateInterpolationCaptured : SourceClaim
/-- Section 15.3.1 package:
Kiermaier-Okawa exactly-marginal-deformation solutions, including regularized
OPE treatment and real-solution reconstruction. -/
def OsftMarginalDeformationPackage
    (data : OsftMarginalDeformationData) : Prop :=
  data.perturbativeStringFieldExpansionInLambda /\
  data.kiermaierOkawaLeftRightSolutionsConstructed /\
  data.realityConditionRecoveredByGaugeTransformAndUSquareRoot /\
  data.regularizedNonintegrableOpePrescription /\
  data.boundaryStateInterpolationCaptured

/-- Source-claim discharge definition for Section 15.3.1 marginal-deformation OSFT package. -/
def osft_marginal_deformation_package_via_source_claim
    (data : OsftMarginalDeformationData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftMarginalDeformationKiermaierOkawa
      (OsftMarginalDeformationPackage data)) :
    OsftMarginalDeformationPackage data :=
  h_source.discharge

/-- Rolling-tachyon OSFT data from covariant phase space. -/
structure OsftRollingTachyonPhaseSpaceData where
  rollingTachyonRepresentedAsTimeDependentOsftSolution : SourceClaim
  covariantPresymplecticConstructionAppliedToOsft : SourceClaim
  midpointProjectorRegularizationOfSymplecticOperator : SourceClaim
  firstOrderSymplecticFormDeterminesEnergyVariation : SourceClaim
  energyMatchesWorldsheetAndEllwoodInvariantExtraction : SourceClaim
/-- Section 15.3.2 package:
rolling-tachyon dynamics from OSFT covariant phase space and Ellwood-invariant
energy extraction. -/
def OsftRollingTachyonPhaseSpacePackage
    (data : OsftRollingTachyonPhaseSpaceData) : Prop :=
  data.rollingTachyonRepresentedAsTimeDependentOsftSolution /\
  data.covariantPresymplecticConstructionAppliedToOsft /\
  data.midpointProjectorRegularizationOfSymplecticOperator /\
  data.firstOrderSymplecticFormDeterminesEnergyVariation /\
  data.energyMatchesWorldsheetAndEllwoodInvariantExtraction

/-- Source-claim discharge definition for Section 15.3.2 rolling-tachyon phase-space OSFT package. -/
def osft_rolling_tachyon_phase_space_package_via_source_claim
    (data : OsftRollingTachyonPhaseSpaceData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftRollingTachyonCovariantPhaseSpace
      (OsftRollingTachyonPhaseSpacePackage data)) :
    OsftRollingTachyonPhaseSpacePackage data :=
  h_source.discharge

/-- Erler-Maccaferri intertwining-solution data. -/
structure ErlerMaccaferriIntertwiningData where
  backgroundIndependenceImplementedViaIntertwiningFields : SourceClaim
  solutionBuiltFromTwoTachyonVacuaAndIntertwiners : SourceClaim
  homotopyOperatorsUsedToEstablishSigmaBarSigmaIdentity : SourceClaim
  flagStateConstructionOfIntertwiners : SourceClaim
  multiBraneConfigurationsConstructedFromSingleBraneOsft : SourceClaim
/-- Section 15.3.3 package:
Erler-Maccaferri solutions interpolating between BCFT backgrounds via
intertwining/flag-state constructions. -/
def ErlerMaccaferriIntertwiningPackage
    (data : ErlerMaccaferriIntertwiningData) : Prop :=
  data.backgroundIndependenceImplementedViaIntertwiningFields /\
  data.solutionBuiltFromTwoTachyonVacuaAndIntertwiners /\
  data.homotopyOperatorsUsedToEstablishSigmaBarSigmaIdentity /\
  data.flagStateConstructionOfIntertwiners /\
  data.multiBraneConfigurationsConstructedFromSingleBraneOsft

/-- Source-claim discharge definition for Section 15.3.3 Erler-Maccaferri package. -/
def erler_maccaferri_intertwining_package_via_source_claim
    (data : ErlerMaccaferriIntertwiningData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftErlerMaccaferriIntertwiningSolution
      (ErlerMaccaferriIntertwiningPackage data)) :
    ErlerMaccaferriIntertwiningPackage data :=
  h_source.discharge

/-- Quantum open+closed bosonic SFT BV data. -/
structure QuantumOpenClosedBosonicBvData where
  fieldSpaceIncludesClosedAndOpenStringSectors : SourceClaim
  quantumBvActionWithGenusBoundaryVertices : SourceClaim
  exceptionalDiscOnePointVertexTreatmentIncluded : SourceClaim
  geometricMasterEquationForOpenClosedVertices : SourceClaim
  hyperbolicVertexConstructionConditionsApplied : SourceClaim
  wittenCubicLimitRecoveredAtLargeOpenGeodesicLength : SourceClaim
  actionFunctionalComplexValued : SourceClaim
/-- Section 15.4 package:
BV formulation of quantum open+closed bosonic SFT with geometric/hyperbolic
vertex constructions and exceptional disc one-point treatment. -/
def QuantumOpenClosedBosonicBvPackage
    (data : QuantumOpenClosedBosonicBvData) : Prop :=
  data.fieldSpaceIncludesClosedAndOpenStringSectors /\
  data.quantumBvActionWithGenusBoundaryVertices /\
  data.exceptionalDiscOnePointVertexTreatmentIncluded /\
  data.geometricMasterEquationForOpenClosedVertices /\
  data.hyperbolicVertexConstructionConditionsApplied /\
  data.wittenCubicLimitRecoveredAtLargeOpenGeodesicLength /\
  data.actionFunctionalComplexValued

/-- Source-claim discharge definition for Section 15.4 quantum open+closed bosonic BV package. -/
def quantum_open_closed_bosonic_bv_package_via_source_claim
    (data : QuantumOpenClosedBosonicBvData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftQuantumOpenClosedBvVertices
      (QuantumOpenClosedBosonicBvPackage data)) :
    QuantumOpenClosedBosonicBvPackage data :=
  h_source.discharge

/-- Open+closed superstring field-theory BV data with auxiliary Ramond sectors. -/
structure OpenClosedSuperSftBvData where
  openSuperstringFieldSpaceIncludesNsAndRamondPictures : SourceClaim
  auxiliaryRamondPictureFieldSpaceIntroduced : SourceClaim
  bVSymplecticPairingAcrossPhysicalAndAuxiliaryFields : SourceClaim
  fullOpenClosedSuperBvActionWithDiscOnePointAuxiliaryTerm : SourceClaim
  superstringVerticesUsePcoFiberChainsAndGeometricMasterRelations : SourceClaim
  linearizedClosedEquationIncludesBoundaryStateSource : SourceClaim
  siegelGaugeSolutionExistsWhenNoMasslessTadpoleObstruction : SourceClaim
/-- Section 15.5 package:
BV open+closed superstring field theory with auxiliary Ramond sectors, PCO
geometry, and sourced closed-string equations around D-branes. -/
def OpenClosedSuperSftBvPackage (data : OpenClosedSuperSftBvData) : Prop :=
  data.openSuperstringFieldSpaceIncludesNsAndRamondPictures /\
  data.auxiliaryRamondPictureFieldSpaceIntroduced /\
  data.bVSymplecticPairingAcrossPhysicalAndAuxiliaryFields /\
  data.fullOpenClosedSuperBvActionWithDiscOnePointAuxiliaryTerm /\
  data.superstringVerticesUsePcoFiberChainsAndGeometricMasterRelations /\
  data.linearizedClosedEquationIncludesBoundaryStateSource /\
  data.siegelGaugeSolutionExistsWhenNoMasslessTadpoleObstruction

/-- Source-claim discharge definition for Section 15.5 open+closed super-SFT BV package. -/
def open_closed_super_sft_bv_package_via_source_claim
    (data : OpenClosedSuperSftBvData)
    (h_source : StringSourceClaim
      AssumptionId.stringOsftOpenClosedSuperBvActionAndTadpoles
      (OpenClosedSuperSftBvPackage data)) :
    OpenClosedSuperSftBvPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
