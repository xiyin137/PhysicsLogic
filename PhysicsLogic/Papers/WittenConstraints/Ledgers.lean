import PhysicsLogic.Papers.WittenConstraints.Logic

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic

def argumentChainRecords : List Lean.Name :=
  [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition,
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration,
    `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperArgument,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.paperArgument,
    `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperArgument,
    `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum_eq_cutoff,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceBetaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
    `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
    `PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport,
    `PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_classicalProjection_eq_base,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumberMatchesGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationModelMatches,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction_rankSupport,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_boundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorRank_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelAssumptionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusHolonomyCarrier,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusModuliCarrier,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateLabelingMatchesModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryDualCoxeterNumberEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateDualCoxeterNumberMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateDualCoxeterNumberEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorCountEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.sector_nonempty,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.toCount,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumberMatchesGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexComputationSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCardEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionClassicalProjectionBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorEquivGaugeLabels,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionDualCoxeterNumberEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionMatchesRankedStep,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.nonzeroIndexWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSectorReductionNonzeroWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.finiteVolumeSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.boundaryConditionSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.bridgeSupport_mem_supportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_toPreservation,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.bridgeSupport_eq_regulatorToSYM,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_boundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.finiteVolumeSupport_eq_regulator,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.boundaryConditionSupport_eq_t3Boundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_supportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_assumptionSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryToPreservation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBridgeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorBridgeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFiniteVolumeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBoundaryConditionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryAssumptionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex,
    `PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticDataMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticControlMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlFromAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.nonzeroIndexSupport_eq_source,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.obstructionSupport_eq_source,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.regulatorPreservesSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.analyticControlSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.continuumBridgeSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryNonzeroIndexSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryObstructionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryRegulatorSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryAnalyticSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryContinuumSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankZeroEnergy,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankAnnihilated,
    `PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toContinuumBridge,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridge_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumTransfer_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferRegulatedVacuumSupport_eq_obstruction,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryBridgeMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundarySupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumLabelFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstruction,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstructionFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperLogic,
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]

def argumentLedger : List PaperArgumentStep :=
  [ { step := `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition
      kind := .setup
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition ]
      supports := [boundaryConditionSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration
      kind := .setup
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration ]
      supports := [boundaryConditionSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSUSYBoundaryCondition,
          `PhysicsLogic.Papers.WittenConstraints.t3PeriodicSuperchargeEnumeration ]
      produces := [`PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep]
      supports := [boundaryConditionSupport.id, finiteVolumeRegulatorSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep
      kind := .setup
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum_eq_cutoff,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
          `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState ]
      supports := [indexDefinitionSupport.id, positiveEnergyPairingSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceCancellation ]
      supports := [positiveEnergyPairingSupport.id, indexDefinitionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.finiteCutoffWittenTraceStep,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finitePairedSpectrumTraceBetaIndependent ]
      supports := [betaIndependenceSupport.id, positiveEnergyPairingSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
          `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
          `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
          `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge ]
      supports := [positiveEnergyPairingSupport.id, indexDefinitionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState ] },
    { step := `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling
      kind := .setup
      produces :=
        [ `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction ]
      supports := [nonzeroIndexSupport.id] },
    { step := `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_count,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
          `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple ]
      produces :=
        [ `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ]
      supports := [t3FlatHolonomyModuliSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply ] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple ]
      produces :=
        [ `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
      supports := [t3FlatHolonomyModuliSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff ] },
    { step :=
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling ]
      produces :=
        [ `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ]
      supports :=
        [ t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ] },
    { step := `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
      kind := .hypothesis
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3FlatHolonomyModuliSupport,
          `PhysicsLogic.Papers.WittenConstraints.t3FlatSectorQuantizationSupport,
          `PhysicsLogic.Papers.WittenConstraints.sunVacuumSectorCountSupport,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
          `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
          `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalHolonomyCarrier_eq_commutingTuple,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalModuliCarrier_eq_flatModuli,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_classicalProjection_eq_base,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationModelMatches,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationSupportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelMatchesBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction_rankSupport,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelAssumptionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusHolonomyCarrier,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusModuliCarrier,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelMatchesBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateLabelingMatchesModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction ]
      supports :=
        [ t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankLabeling,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCountMatchesComputation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexComputationSectorCountSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorEquivGaugeLabels,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport ]
      supports :=
        [ nonzeroIndexSupport.id,
          t3FlatHolonomyModuliSupport.id,
          t3FlatSectorQuantizationSupport.id,
          sunVacuumSectorCountSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_dualCoxeterNumber
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumberMatchesGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterMatchesBoundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber_eq_gaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_boundary,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumberMatchesGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_dualCoxeterNumber,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_dualCoxeterNumber ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_dualCoxeterNumber,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.dualCoxeterNumber_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_dualCoxeterNumber,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_dualCoxeterNumber,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionDualCoxeterNumberEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqDualCoxeterNumber,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqDualCoxeterNumber,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryDualCoxeterNumberEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateDualCoxeterNumberMatchesBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateDualCoxeterNumberEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorCountEqDualCoxeterNumber ]
      supports := [sunVacuumSectorCountSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorStep,
          `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_dualCoxeterNumber ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_dualCoxeterNumber,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqDualCoxeterNumber ]
      supports := [nonzeroIndexSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ] },
    { step := `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSelectedIndexNonzeroFromGaugeRank ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedNonzeroWitnessFromGaugeRank ]
      supports := [nonzeroIndexSupport.id] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
      kind := .hypothesis
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.selectedBoundarySuperchargeMapsToSelectedIndexSupercharge,
          `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
          `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3RegulatorPreservationSupport,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_toPreservation,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.bridgeSupport_eq_regulatorToSYM,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_boundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.finiteVolumeSupport_eq_regulator,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.boundaryConditionSupport_eq_t3Boundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_supportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_assumptionSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryToPreservation,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBridgeSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorBridgeSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFiniteVolumeSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBoundaryConditionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySupportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryAssumptionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex ]
      supports :=
        [ finiteVolumeRegulatorSupport.id,
          boundaryConditionSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ]
      supports :=
        [ regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory ]
      supports := [regulatorToSYMSupport.id, t3RegulatorPreservationSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedBoundarySuperchargeMapsToIndexSupercharge,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex ]
      supports :=
        [ boundaryConditionSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
          .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
      kind := .hypothesis
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3SpectrumDiscreteSupport,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToAnalyticData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToControl,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticDataMatchesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticControlMatchesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ]
      supports :=
        [ indexDefinitionSupport.id,
          t3SpectrumDiscreteSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula ]
      supports :=
        [ indexDefinitionSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id,
          t3SpectrumDiscreteSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
          .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlFromAnalyticData,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticControl,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.nonzeroIndexPersistsByAnalyticData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank ]
      supports :=
        [ indexDefinitionSupport.id,
          betaIndependenceSupport.id,
          positiveEnergyPairingSupport.id,
          nonzeroIndexSupport.id,
          t3SpectrumDiscreteSupport.id ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary
      kind := .hypothesis
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.nonzeroIndexSupport_eq_source,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.obstructionSupport_eq_source,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.regulatorPreservesSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.analyticControlSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.continuumBridgeSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryNonzeroIndexSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryObstructionSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryRegulatorSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryAnalyticSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryContinuumSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies ]
      supports :=
        [ nonzeroIndexSupport.id,
          obstructionSupport.id,
          t3RegulatorPreservationSupport.id,
          t3SpectrumDiscreteSupport.id,
          continuumVacuumBridgeSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumFromNonzero,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRank ]
      supports := [regulatorToSYMSupport.id, obstructionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum ]
      supports := [obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankZeroEnergy,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankAnnihilated ]
      supports := [obstructionSupport.id] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
      kind := .hypothesis
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.continuumVacuumBridgeSupport,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toContinuumBridge,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridge_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumTransfer_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferRegulatedVacuumSupport_eq_obstruction,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToBridge,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryBridgeMatchesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferMatchesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundarySupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryVacuumFromNonzero,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq ]
      supports :=
        [ continuumVacuumBridgeSupport.id,
          obstructionSupport.id,
          regulatorToSYMSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
      kind := .bridge
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
          `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
          `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumLabelFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateMatchesRegulated,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumFromRegulated,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData ]
      supports :=
        [ regulatorToSYMSupport.id,
          obstructionSupport.id,
          continuumVacuumBridgeSupport.id ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData ]
      supports := [obstructionSupport.id] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
      kind := .obstruction
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ]
      supports := [obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ] },
    { step :=
        `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank
      kind := .obstruction
      dependsOn :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
      produces :=
        [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexObstructionFromGaugeRank ]
      supports := [nonzeroIndexSupport.id, obstructionSupport.id]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank ] },
    { step :=
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
      kind := .theorem
      dependsOn :=
        [ `PhysicsLogic.Papers.WittenConstraints.t3BoundarySuperchargeStep,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
          `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
          `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
          `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
          `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
          `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
          `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero ]
      produces :=
        [ `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]
      supports :=
        [ boundaryConditionSupport.id,
          nonzeroIndexSupport.id,
          regulatorToSYMSupport.id,
          t3RegulatorPreservationSupport.id,
          t3SpectrumDiscreteSupport.id,
          continuumVacuumBridgeSupport.id,
          obstructionSupport.id ]
      closes :=
        [ .theoremBoundary
            `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ] } ]

def indexDefinitionHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982IndexDefinition
    paper := paperId
    source := indexDefinitionLocator
    role := ClaimRole.definition
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework]
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    supports := [indexDefinitionSupport.id]
    summary := "The paper defines a supersymmetric index through the regulated trace." }

def betaIndependenceHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982IndexBetaIndependence
    paper := paperId
    source := indexDefinitionLocator
    role := ClaimRole.lemma
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework]
    frameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    supports := [betaIndependenceSupport.id, positiveEnergyPairingSupport.id]
    dependencies := [indexDefinitionHeader.id]
    summary := "The index is independent of β once the paired-spectrum cancellation and analytic hypotheses are available." }

def regulatorBridgeHeader : BridgeHeader :=
  { id := mkCanonicalBridgeId .witten1982RegulatorToSym
    sourceFrameworks := [mkCanonicalFrameworkId .susyQuantumMechanics]
    targetFrameworks := [mkCanonicalFrameworkId .qftFourDN1SYM]
    source := some compactificationLocator
    supports :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        regulatorToSYMSupport.id,
        t3RegulatorPreservationSupport.id ]
    validityConditions :=
      [ finiteVolumeRegulatorSupport.id,
        boundaryConditionSupport.id,
        t3RegulatorPreservationSupport.id ]
    caveats :=
      [ "The regulated compactified system is not definitionally identical to the physical 4d theory.",
        "The bridge must record spin, twist, flux, and global-form assumptions." ]
    summary := "Bridge from the compactified supersymmetric quantum-mechanics index to the 4d N=1 SYM claim." }

def obstructionHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .witten1982NonzeroIndexObstructsSUSYBreaking
    paper := paperId
    source := obstructionLocator
    role := ClaimRole.mainTheorem
    status := ClaimStatus.normalized
    faithfulness := FaithfulnessStatus.needsSourceReview
    levels := [level_framework, level_paradigm]
    frameworks :=
      [ mkCanonicalFrameworkId .qftFourDN1SYM,
        mkCanonicalFrameworkId .susyQuantumMechanics ]
    supports :=
      [ nonzeroIndexSupport.id,
        sunVacuumSectorCountSupport.id,
        obstructionSupport.id,
        regulatorToSYMSupport.id,
        t3RegulatorPreservationSupport.id,
        t3SpectrumDiscreteSupport.id,
        continuumVacuumBridgeSupport.id ]
    paradigms :=
      [ mkCanonicalParadigmId .observablesOperator,
        mkCanonicalParadigmId .thermodynamicLimit,
        mkCanonicalParadigmId .effectiveDescription,
        mkCanonicalParadigmId .gaugeRedundancy ]
    dependencies := [indexDefinitionHeader.id, betaIndependenceHeader.id]
    summary := "A nonzero Witten index obstructs spontaneous supersymmetry breaking, conditional on the explicit regulator and vacuum supports." }

def notesAudit : List ClosedNotesAuditRecord :=
  [ ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.betaIndependenceSupport
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.nonzeroIndexSupport
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two
      NoteSemanticClass.sourceStatus,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.regulatorToSYMSupport
      `PhysicsLogic.Papers.WittenConstraints.readerReconstruction
      NoteSemanticClass.hiddenAssumption,
    ClosedNotesAuditRecord.withTypedReplacement
      `PhysicsLogic.Papers.WittenConstraints.obstructionSupport
      `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
      NoteSemanticClass.frameworkCommitment ]

def claimHeaders : List ClaimHeader :=
  [indexDefinitionHeader, betaIndependenceHeader, obstructionHeader]

def bridgeHeaders : List BridgeHeader :=
  [regulatorBridgeHeader]

def theoremNames : List Lean.Name :=
  [ `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperArgument,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.paperArgument,
    `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperArgument,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffZeroEnergy_unique,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one,
    `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateSpectrum,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceEqualsZeroModeIndex,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_eq_one,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroModeIndex_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.trace_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.groundStateFromTrace,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.traceCancellation,
    `PhysicsLogic.Papers.WittenConstraints.FiniteCutoffWittenTraceStep.zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.toWittenIndexData_betaIndependent,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_present,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockPairedSpectrum.zeroModeIndex_nonzero_implies_zeroMode_nonempty,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroModeIndex_nonzero_implies_zeroEnergyState,
    `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorPresent,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteZeroModeSectorNonempty,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteGroundStateBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.finiteTraceGroundStateBridge,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel,
    `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.SU2T3VacuumSectorStep.sectorRankModel,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
    `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple.ofCommutingTriple,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
    `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.classicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.rankModel_classicalProjection_eq_base,
    `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.ofRepresentatives,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumberMatchesGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.t3RepresentativeModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction_rankSupport,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_boundary,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorRank_eq_gaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.su2VacuumSectorRankModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryToReduction,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundarySectorModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelAssumptionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundaryModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusBoundarySupports,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusHolonomyCarrier,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryFlatTorusModuliCarrier,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelMatchesBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryIndexComputationSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateLabelingMatchesModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryModelCardEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateModelCardEqGaugeRank,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateClassicalProjectionBoundary,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryCertificateSupport,
          `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorCountSourceBoundaryAssumptionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankLabeling,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModel,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCountMatchesComputation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexComputationSectorCountSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorModelCardEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionClassicalProjectionBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorEquivGaugeLabels,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionDualCoxeterNumberEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionCountEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionSectorRankEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionGaugeRankPositive,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqDualCoxeterNumber,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankLabeledSectorModelConstruction,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_support,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rankLabeledAt,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.toCount,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.rank_positive,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.sector_nonempty,
    `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSectorCount.card_pos,
    `PhysicsLogic.QFT.Supersymmetry.SUSYBoundaryConditionData.selectedPreservedSupercharge_fixed,
    `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation.nonzeroWitnessAt,
    `PhysicsLogic.QFT.Supersymmetry.SupersymmetricVacuumCriterion.exists_vacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.FourDimensionalN1SYMData.hasSupersymmetricVacuum_of_label,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.t3RegulatorPreservesSupersymmetry,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.finiteVolumeSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.boundaryConditionSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatorBridgeData.bridgeSupport_mem_supportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.toPreservation,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_toPreservation,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.bridgeSupport_eq_regulatorToSYM,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_boundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupport_eq_regulatorToSYM,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.finiteVolumeSupport_eq_regulator,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.boundaryConditionSupport_eq_t3Boundary,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorBridgeSupportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_supportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.fromFrameworkSupport_assumptionSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportToPreservation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFromFrameworkSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryToPreservation,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBridgeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorBridgeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryFiniteVolumeSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryBoundaryConditionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryAssumptionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryRegulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryEffectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundaryIndexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorPreservationSourceBoundarySelectedBoundarySuperchargeMapsToIndex,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.regulatorTheoryMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorTheoryMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemMatchesEffectiveQuantumMechanics,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.effectiveStateSpaceMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.effectiveStateSpaceMatches,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry.selectedPreservedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatorSelectedSuperchargeFixed,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.toAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticData_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControl_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.definitionSupport_eq_indexDefinition,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.betaSupport_eq_betaIndependence,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.pairingSupport_eq_positiveEnergyPairing,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryToControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticDataMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryAnalyticControlMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryDefinitionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryBetaSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryPairingSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundarySupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlSourceBoundaryTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.spectralSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.deformationSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexSupport.pairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.definitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.traceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.betaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexAnalyticSupportBoundary.positiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.regulatedAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.supportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticControl,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticDefinitionSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticBetaIndependenceSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.analyticTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticSupportBoundary_eq_framework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticSupportBoundaryFromFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataFromBetaIndependence,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundary,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticSupportBoundaryMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticControl,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticDefinitionSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticBetaIndependenceSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticPositiveEnergyPairingSupportMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionAnalyticTraceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.traceFormula,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlTraceFormula,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticDataNonzeroWitnessFromTraceValue,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.analyticControlNonzeroWitnessFromTraceValue,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.supportDependencies_eq,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.nonzeroIndexSupport_eq_source,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.obstructionSupport_eq_source,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.regulatorPreservesSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.analyticControlSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.continuumBridgeSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.IndexObstructionSupportSourceBoundary.supportDependencies_eq_paperSupports,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryNonzeroIndexSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryObstructionSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryRegulatorSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryAnalyticSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundaryContinuumSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.obstructionSupportSourceBoundarySupportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness.annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.regulatedVacuumFromNonzeroIndex_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_isRegulatedVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuum_annihilatedBySupercharges,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.regulatedVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toContinuumBridge,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.toTargetVacuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridge_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumTransfer_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferRegulatedVacuumSupport_eq_obstruction,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferSupportDependencies_eq_obstructionContinuum,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.WittenIndexFramework.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.effectiveStateSpaceMatchesTargetTheory,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.supportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.regulatedVacuumSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.continuumTransferSupport_mem_supportDependencies,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransfer_eq_continuumBridge,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumTransferSupportDependencies_eq,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumLabelFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.targetVacuumFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumTransferStateSpaceMatchesFramework,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToBridge,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryToTransfer,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryBridgeMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferMatchesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundarySupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupport,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTransferSupportDependencies,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateMatches,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumStateWitness,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryTargetVacuumIsVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.continuumVacuumBridgeSourceBoundaryVacuumFromNonzero,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateWitnessFromRegulated,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumIsVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated,
    `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank,
    `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank,
    `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.toCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumberMatchesGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.dualCoxeterNumber_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorCount_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sector_card_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.gaugeRank_positive,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.sectorReduction_matches_rankedStep,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_gaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexValue_eq_dualCoxeterNumber,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.selectedIndex_ne_zero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.nonzeroIndexFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedRegulatedVacuumFromGaugeRankIsVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedWitnessUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.rankedTargetVacuumFromRegulatedUsesData,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedTargetVacuumFromRegulatedGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankEqualsTargetVacuum,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedSupersymmetricVacuumFromGaugeRankUsesData,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex,
    `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking,
    `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexObstructionFromNonzero,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBroken,
    `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank,
    `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation,
    `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed,
    `PhysicsLogic.Papers.WittenConstraints.t3PreservedSupercharges_complete ]

def finiteOscillatorFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_eq_one
    source := paperId
    paperLocation := "Witten-index construction and positive-energy pairing argument"
    paperHypotheses :=
      [ { description := "Finite oscillator cutoff with one unpaired bosonic zero mode and paired positive-energy levels."
          leanParameter := `cutoff
          paperLocation := "Witten-index trace construction"
          support := some positiveEnergyPairingSupport.id },
        { description := "Positive trace parameter in the Boltzmann weights."
          leanParameter := `beta
          paperLocation := "Witten-index trace construction"
          support := some indexDefinitionSupport.id } ]
    paperGaps :=
      [ { description := "The finite oscillator cutoff is a canonical substrate test, not Witten's full SU(N) compactified gauge theory."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne
          paperLocation := "Finite Witten-index substrate"
          closedBy :=
            some
              `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockTraceLimitToIndexOne },
        { description := "The untruncated Hilbert-space trace and SU(N) gauge-sector trace still require analytic and gauge-theoretic derivations."
          capturedAs := .assumption AssumptionId.wittenT3SpectrumDiscrete
          paperLocation := "Witten-index trace construction"
          closedBy := none } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffSupertrace_tendsto_one
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockPairedSpectrum_trace_eq_one
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_betaIndependent
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.FiniteBlockGroundStateSpectrum.zeroEnergyState_of_gradedTraceReal_ne_zero
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SUSYHarmonicOscillator.cutoffBlockSpectrum_nonzeroTrace_zeroEnergyState
          kind := SiblingKind.strengthening } ] }

def su2T3VacuumSectorFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_card_eq_two
    source := paperId
    paperLocation := "Semiclassical flat-sector count on the spatial three-torus"
    paperHypotheses :=
      [ { description := "The SU(2) quantized vacuum-sector carrier is explicitly gauge-rank-labeled by the two-element label set."
          leanParameter := `su2QuantizedVacuumSectorT3_gaugeRankLabeling
          paperLocation := "SU(2) T^3 vacuum-sector boundary"
          support := some nonzeroIndexSupport.id },
        { description := "The SU(2) rank-indexed sector model records both the Fin 2 quantum labeling and the constant projection to the classical flat connection."
          leanParameter := `su2QuantizedVacuumSectorT3_rankModel
          paperLocation := "SU(2) T^3 quantized/classical boundary"
          support := some nonzeroIndexSupport.id },
        { description := "The arbitrary-rank flat-torus source boundary must name the commuting-holonomy carrier, the conjugacy-quotient moduli carrier, the quantization boundary, and the imported rank-count support before the gauge-rank count can be used."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          paperLocation := "SU(N) T^3 flat-holonomy/quantization boundary"
          support := some t3FlatSectorQuantizationSupport.id },
        { description := "The arbitrary-rank SU(N) sector count is represented as a source boundary carrying a rank-indexed quantum-sector model, certificate alignment, and the imported card-equals-rank support."
          leanParameter := `SUNSectorCountSourceBoundary
          paperLocation := "SU(N) T^3 vacuum-sector count"
          support := some sunVacuumSectorCountSupport.id } ]
    paperGaps :=
      [ { description := "The concrete SU(2) sector labeling is explicit, and the SU(N) rank-labeling interface is reusable, but the repo still lacks the full arbitrary-rank gauge-theoretic construction of the corresponding certificate."
          capturedAs := .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
          paperLocation := "Semiclassical flat-sector count"
          closedBy := none },
        { description := "The boundary now exposes the raw commuting-holonomy quotient and quantization support, but the Lean library still does not derive the SU(N) dual-Coxeter sector count from that moduli problem."
          capturedAs := .sourceClaim t3FlatSectorQuantizationSupport.id
          paperLocation := "SU(N) T^3 flat-sector quantization"
          closedBy := none },
        { description := "The two SU(2) quantum sectors both project to the trivial classical flat connection, so this is not a raw classical-moduli cardinality theorem."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant
          paperLocation := "Classical-versus-quantized sector boundary"
          closedBy :=
            some
              `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_classical_projection_constant
          kind := SiblingKind.gapClosure },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_gaugeRankLabeling
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Examples.SU2T3VacuumSector.su2QuantizedVacuumSectorT3_rankModel_card_eq_two
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.count_support_eq_model
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary.supportDependencies_eq_declared
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryModel_eq_sectorModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundarySupportDependencies_eq_paperSupports
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalHolonomyCarrier_eq_commutingTuple
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.flatTorusQuantizationBoundaryClassicalModuliCarrier_eq_flatModuli
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.rank_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.indexValue_eq_rank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling.card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorLabelingWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorEquivGaugeLabelsWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelSupport_eq_support
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_toCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelWitness_toCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCountSupport_eq_indexComputationSupport
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModelCount_count_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.indexComputationSectorCountSupport_eq_support
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorRank_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_eq_boundaryModel
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateLabeling_eq_model
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModelCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModelCount_eq_indexComputationCount
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.indexComputationSectorCountSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_card_eq_gaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateModel_classicalProjection_eq_base
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.toIndexReduction
          kind := SiblingKind.strengthening } ] }

def indexObstructionFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
    source := paperId
    paperLocation := "Index obstruction to supersymmetry breaking"
    paperHypotheses :=
      [ { description := "A Witten-index framework tied to the regulated system and target four-dimensional SYM theory."
          leanParameter := `framework
          paperLocation := "Regulator-to-SYM bridge"
          support := some regulatorToSYMSupport.id },
        { description := "A nonzero regulated index witness, preferably produced from a typed SU(N) quantized-vacuum-sector reduction rather than supplied as a bare premise."
          leanParameter := `sectorReduction
          paperLocation := "Index obstruction and sector-count argument"
          support := some nonzeroIndexSupport.id },
        { description := "T3 regulator preserves the boundary supercharge that maps to the selected index-system supercharge."
          leanParameter := `regulatorPreservesSUSY
          paperLocation := "Compactification and regulator bridge"
          support := some t3RegulatorPreservationSupport.id },
        { description := "Regulated spectrum and trace have the analytic control needed for a beta-independent Witten index."
          leanParameter := `spectrumDiscrete
          paperLocation := "Witten-index trace construction"
          support := some t3SpectrumDiscreteSupport.id },
        { description := "Continuum/vacuum bridge from the regulated integer beta-independent index to a supersymmetric vacuum of the target four-dimensional theory."
          leanParameter := `continuumLimit
          paperLocation := "Index obstruction argument"
          support := some continuumVacuumBridgeSupport.id } ]
    paperGaps :=
      [ { description := "The periodic T3 boundary condition selects a preserved four-dimensional supercharge and maps it to the selected index-system supercharge used in the trace algebra."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex
          paperLocation := "Compactification and regulator bridge"
          closedBy :=
            some
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.preservedBoundarySuperchargeFeedsIndex },
        { description := "The compactified regulator's four-dimensional theory and effective quantum-mechanics system are identified with the Witten-index framework used in the trace calculation."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory
          paperLocation := "Regulator-to-SYM bridge"
          closedBy :=
            some
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory },
        { description := "The full T3 regulator preserves the relevant supersymmetry of the compactified four-dimensional theory beyond the displayed boundary-supercharge fixed-point equation."
          capturedAs :=
            .assumption AssumptionId.wittenT3RegulatorPreservesSUSY
          paperLocation := "Compactification and regulator bridge"
          closedBy := none },
        { description := "The regulated theory has discrete/trace-class analytic control for the Witten trace and beta-independence."
          capturedAs := .assumption AssumptionId.wittenT3SpectrumDiscrete
          paperLocation := "Witten-index trace construction"
          closedBy := none },
        { description := "The regulated integer beta-independent index controls the target continuum vacuum statement."
          capturedAs :=
            .assumption
              AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent
          paperLocation := "Index obstruction argument"
          closedBy := none } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.witten_index_zero_implies_breaking,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.finite_volume_regulator_is_theory,
        `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.t3PeriodicBoundaryAction_fixed
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.indexSystemStateSpaceMatchesTargetTheory
          kind := SiblingKind.gapClosure },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.assumptionSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary.selectedBoundarySuperchargeMapsToIndexSupercharge
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedQuantizedVacuumSectorIndexReduction.index_ne_zero_at
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl.nonzero_at_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.toAnalyticControl
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.analyticControlSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary.traceSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticData.nonzero_at_positive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.regulatedVacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_isRegulatedVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.regulatedVacuumFromNonzero_zeroEnergy
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulatedWitness_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RankedIndexObstructionStep.targetVacuumFromRegulated_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.continuumBridgeSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.transferContinuumSupport_eq_assumption
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary.vacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateMatchesRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumStateWitness
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumIsVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.RegulatedToTargetVacuumTransfer.targetVacuumFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumLabelFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.targetVacuumStateMatchesRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_isRegulatedVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_zeroEnergy
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.regulatedVacuumFromGaugeRank_annihilatedBySupercharges
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge.targetVacuumFromRegulated
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.targetVacuumFromRegulatedGaugeRank_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_targetVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank_eq_data
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositive
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuum
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.supersymmetricVacuumFromGaugeRank
          kind := SiblingKind.strengthening },
        { theoremName :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.notSpontaneouslyBrokenFromGaugeRank
          kind := SiblingKind.strengthening
          closesGap :=
            some
              (.theoremBoundary
                `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate) } ] }

def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperArgument
    status := ReaderReconstructionStatus.fails
    argumentChain := argumentChainRecords
    argumentLedger := argumentLedger
    mainConclusionTheorem :=
      some
        `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
    derivationTheorems :=
      [ `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation ]
    contentBoundaries :=
      [ { item :=
            `PhysicsLogic.QFT.Supersymmetry.FinitePairedSpectrum.gradedTraceReal_eq_zeroModeIndex
          kind := .derivedInLean
          supports := [indexDefinitionSupport.id, positiveEnergyPairingSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt
          kind := .suppliedParameter
          supports := [nonzeroIndexSupport.id, sunVacuumSectorCountSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli
          kind := .suppliedParameter
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.GaugeRankSectorLabeling,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id,
              .theoremBoundary
                `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.ofTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.equivCommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.toTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.SimultaneousConjugation.ofTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.simultaneousConjugation_toTuple_nonempty_iff,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.abelianTupleEquiv,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.simultaneouslyConjugate_eq_of_commGroup ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelianT3
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.card_abelian,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3 ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv_ofGenerators
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianT3HolonomyTripleEquiv,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.fin3FunctionEquivTriple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.abelianHolonomyEquiv_ofGenerators ]
          supports := [t3FlatHolonomyModuliSupport.id] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary
          kind := .sourceBoundary
          dependsOn :=
            [ `PhysicsLogic.QFT.GaugeTheory.CommutingTuple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTuple.t3EquivCommutingTriple_apply,
              `PhysicsLogic.QFT.GaugeTheory.CommutingTriple.conjugationSetoid,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuliT3Triple,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv,
              `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id,
              .theoremBoundary
                `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
              .theoremBoundary
                `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.classicalProjection_eq_t3Representative
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledByT3TripleModuli,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
              `PhysicsLogic.QFT.GaugeTheory.FlatModuli.t3TripleQuotientEquiv ]
          supports :=
            [ t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorModel_classicalProjection_eq_base
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt,
              `PhysicsLogic.QFT.GaugeTheory.QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.classicalProjection_eq_base ]
          supports :=
            [ t3FlatSectorQuantizationSupport.id,
              sunVacuumSectorCountSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim t3FlatSectorQuantizationSupport.id,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_gaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_gaugeRank,
              `PhysicsLogic.QFT.GaugeTheory.GaugeRankQuantizedVacuumSectorModel.card_eq_gaugeRank ]
          supports := [sunVacuumSectorCountSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.sectorCount_eq_dualCoxeterNumber
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.dualCoxeterNumber_eq_gaugeRank,
              `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary.certificateDualCoxeterNumber_eq_boundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.sectorCount_eq_dualCoxeterNumber,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate.dualCoxeterNumber_eq_gaugeRank ]
          supports := [sunVacuumSectorCountSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.wittenIndexPaperArgument
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperArgument,
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.paperArgument,
              `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
          supports :=
            [ boundaryConditionSupport.id,
              nonzeroIndexSupport.id,
              regulatorToSYMSupport.id,
              t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              t3RegulatorPreservationSupport.id,
              t3SpectrumDiscreteSupport.id,
              continuumVacuumBridgeSupport.id,
              obstructionSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .assumption AssumptionId.wittenT3RegulatorPreservesSUSY,
              .assumption AssumptionId.wittenT3SpectrumDiscrete,
              .assumption
                AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent,
              .sourceClaim sunVacuumSectorCountSupport.id,
              .sourceClaim t3RegulatorPreservationSupport.id,
              .sourceClaim t3SpectrumDiscreteSupport.id,
              .sourceClaim continuumVacuumBridgeSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_gaugeRank,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_gaugeRank ]
          supports := [sunVacuumSectorCountSupport.id, nonzeroIndexSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqDualCoxeterNumber
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.indexValue_eq_dualCoxeterNumber,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.dualCoxeterNumber_eq_gaugeRank,
              `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction.sectorRank_eq_dualCoxeterNumber ]
          supports := [sunVacuumSectorCountSupport.id, nonzeroIndexSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.computedIndexNonzeroAtPositiveFromGaugeRank
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep,
              `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep.indexNonzeroAtPositiveFromGaugeRank,
              `PhysicsLogic.Papers.WittenConstraints.WittenIndexPaperLogic.sectorReductionIndexValueEqGaugeRank ]
          supports := [sunVacuumSectorCountSupport.id, nonzeroIndexSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
              .sourceClaim sunVacuumSectorCountSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep
          kind := .suppliedParameter
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ]
          supports := [nonzeroIndexSupport.id, obstructionSupport.id]
          captures :=
            [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ finiteVolumeRegulatorSupport.id,
              boundaryConditionSupport.id,
              regulatorToSYMSupport.id,
              t3RegulatorPreservationSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenT3RegulatorPreservesSUSY,
              .sourceClaim t3RegulatorPreservationSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ indexDefinitionSupport.id,
              t3SpectrumDiscreteSupport.id,
              betaIndependenceSupport.id,
              positiveEnergyPairingSupport.id ]
          captures :=
            [ .assumption AssumptionId.wittenT3SpectrumDiscrete,
              .sourceClaim t3SpectrumDiscreteSupport.id ] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary
          kind := .physicsAssumption
          supports :=
            [ continuumVacuumBridgeSupport.id,
              obstructionSupport.id,
              regulatorToSYMSupport.id ]
          captures :=
            [ .assumption
                AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent,
              .sourceClaim continuumVacuumBridgeSupport.id ] },
        { item :=
            `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking
          kind := .derivedInLean
          dependsOn :=
            [ `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.vacuumFromNonzeroIndex ]
          supports := [obstructionSupport.id] },
        { item :=
            `PhysicsLogic.Papers.WittenConstraints.witten1982SUNIndexObstructionDerivation
          kind := .argumentShape
          dependsOn :=
            [ `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.SUNIndexObstructionStep,
              `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
              `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
              `PhysicsLogic.QFT.Supersymmetry.IndexObstructionData.obstructsSUSYBreaking ]
          supports :=
            [ boundaryConditionSupport.id,
              nonzeroIndexSupport.id,
              regulatorToSYMSupport.id,
              t3FlatHolonomyModuliSupport.id,
              t3FlatSectorQuantizationSupport.id,
              t3RegulatorPreservationSupport.id,
              t3SpectrumDiscreteSupport.id,
              continuumVacuumBridgeSupport.id,
              obstructionSupport.id ] } ]
    theoremInventory := theoremNames
    blockingGaps :=
      [ `PhysicsLogic.Papers.WittenConstraints.regulatorBridgeHeader,
        `PhysicsLogic.Papers.WittenConstraints.T3RegulatorPreservationSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        `PhysicsLogic.Papers.WittenConstraints.T3AnalyticControlSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedWittenIndexAnalyticControl,
        `PhysicsLogic.QFT.Supersymmetry.RegulatedSupersymmetricVacuumWitness,
        `PhysicsLogic.Papers.WittenConstraints.ContinuumVacuumBridgeSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.ContinuumIndexVacuumBridge,
        `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel,
        `PhysicsLogic.QFT.Supersymmetry.QuantizedVacuumSectorIndexComputation,
        `PhysicsLogic.Papers.WittenConstraints.SUNSectorCountSourceBoundary,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate,
        `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorIndexReduction ]
    blockingGapCaptures :=
      [ .assumption AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN,
        .sourceClaim t3FlatSectorQuantizationSupport.id,
        .sourceClaim sunVacuumSectorCountSupport.id,
        .theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.FlatTorusQuantizedVacuumSectorBoundary,
        .theoremBoundary
          `PhysicsLogic.QFT.GaugeTheory.GaugeRankT3ClassicalRepresentativeModel.classicalProjection_eq_tripleRepresentative,
        .theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.SUNQuantizedVacuumSectorCountCertificate,
        .theoremBoundary
          `PhysicsLogic.QFT.Supersymmetry.T3RegulatorPreservesSupersymmetry,
        .assumption AssumptionId.wittenT3RegulatorPreservesSUSY,
        .sourceClaim t3RegulatorPreservationSupport.id,
        .assumption AssumptionId.wittenT3SpectrumDiscrete,
        .sourceClaim t3SpectrumDiscreteSupport.id,
        .assumption AssumptionId.wittenContinuumLimitFromIntegerBetaIndependent,
        .sourceClaim continuumVacuumBridgeSupport.id,
        .sourceClaim regulatorToSYMSupport.id,
        .sourceClaim betaIndependenceSupport.id,
        .sourceClaim nonzeroIndexSupport.id ]
    requiredLedgers :=
      [ `PhysicsLogic.Papers.WittenConstraints.finiteOscillatorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.su2T3VacuumSectorFaithfulnessLedger,
        `PhysicsLogic.Papers.WittenConstraints.indexObstructionFaithfulnessLedger ] }


end PhysicsLogic.Papers.WittenConstraints
