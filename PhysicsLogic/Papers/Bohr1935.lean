import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Framework.OperationalErrorDisturbance
import PhysicsLogic.Framework.RemoteCorrelationPrediction
import PhysicsLogic.Paradigm.QuantumCompletenessDispute
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bohr's 1935 Reply to EPR

This module parses Niels Bohr's *Can Quantum-Mechanical Description of
Physical Reality Be Considered Complete?* The slit and movable-diaphragm
examples, their application to the EPR pair, the time-energy extension, the
classical description of apparatus, and the scoped completeness conclusion
remain distinct routes. The completeness route is nonvacuous: the preceding
time-energy and classical-apparatus route supplies an actually meaningful
quantity-arrangement pair before universal contextual representation is used.

The uncertainty, diffraction, recoil, conservation, and two-particle
correlation calculations are explicit proposition-valued hypotheses. Lean
checks Bohr's logical distinction between mechanical disturbance of a distant
system and an influence on the conditions defining possible predictions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohr1935

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Paradigm.QuantumCompletenessDispute

universe
  uDescription uSystem uState uPreparation uIntervention uQuantity
  uArrangement uApparatus uRecord uRegime

inductive BohrTheory where
  | quantumMechanicalDescription
deriving DecidableEq, Repr

inductive BohrWorld where
  | fixedDiaphragmParticleExperiment
  | eprDoubleSlitPairExperiment
deriving DecidableEq, Repr

/-- The two alternative predictions arise from different procedures, not
from simultaneous position and momentum measurements. -/
inductive BohrRemoteQuantityChoice where
  | position
  | momentum
deriving DecidableEq, Repr

/-- The source-specific p. 697 fixed-slit derivation, distinct from
Heisenberg's gamma microscope and Ozawa's later operator-measurement route. -/
inductive BohrSlitOperationalDerivation where
  | fixedDiaphragmDeBroglieDiffractionLocalRecoilAndQualitativePlanckProduct
deriving DecidableEq, Repr

/-- The p. 699 double-slit source route precedes Bohr's separate contextual
assessment of EPR's proposed reality criterion. -/
inductive BohrRemoteCorrelationDerivation where
  | doubleSlitPreparationAlternativePositionMomentumAndMechanicalNondisturbance
deriving DecidableEq, Repr

/--
Original Physical Review p. 697 slit readout. The printed relation is
`Delta p Delta q ~ h`, not an exact equality or the later
prepared-state-dispersion bound `hbar / 2`. The positive order-unity factors
retain its explicitly qualitative coefficient control.
-/
structure SlitDiffractionFormulaReadout where
  slitWidthValue : Real
  deBroglieWavelengthValue : Real
  incidentMomentumValue : Real
  positionUncertaintyValue : Real
  transverseMomentumUncertaintyValue : Real
  exchangedMomentumUncertaintyValue : Real
  planckActionValue : Real
  lowerOrderUnityFactorValue : Real
  upperOrderUnityFactorValue : Real

namespace SlitDiffractionFormulaReadout

def FormulaDomainAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  0 < readout.deBroglieWavelengthValue ∧
    readout.deBroglieWavelengthValue < readout.slitWidthValue ∧
      0 < readout.incidentMomentumValue ∧
        0 < readout.positionUncertaintyValue ∧
          0 < readout.transverseMomentumUncertaintyValue ∧
            0 < readout.exchangedMomentumUncertaintyValue ∧
              0 < readout.planckActionValue ∧
                0 < readout.lowerOrderUnityFactorValue ∧
                  readout.lowerOrderUnityFactorValue ≤ 1 ∧
                    1 ≤ readout.upperOrderUnityFactorValue

/-- The slit width represents transverse position uncertainty and is assumed
large compared with the de Broglie wavelength in the selected regime. -/
def SlitWidthRepresentsPositionUncertaintyAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  readout.positionUncertaintyValue = readout.slitWidthValue

/-- The de Broglie input used by Bohr on p. 697. -/
def DeBroglieMomentumWavelengthRelationAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  readout.incidentMomentumValue * readout.deBroglieWavelengthValue =
    readout.planckActionValue

/-- The transverse momentum uncertainty is the local momentum exchange with
the selected diaphragm, not a disturbance of the distant EPR particle. -/
def TransverseMomentumExchangeRelationAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  readout.transverseMomentumUncertaintyValue =
    readout.exchangedMomentumUncertaintyValue

/-- Bohr's actual printed `Delta p Delta q ~ h`, keeping the coefficient
qualitative between selected positive order-unity factors. -/
def PlanckScaleProductOfOrderAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  readout.lowerOrderUnityFactorValue * readout.planckActionValue ≤
      readout.transverseMomentumUncertaintyValue *
        readout.positionUncertaintyValue ∧
    readout.transverseMomentumUncertaintyValue *
        readout.positionUncertaintyValue ≤
      readout.upperOrderUnityFactorValue * readout.planckActionValue

def SourceFormulaAt
    (readout : SlitDiffractionFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.SlitWidthRepresentsPositionUncertaintyAt ∧
      readout.DeBroglieMomentumWavelengthRelationAt ∧
        readout.TransverseMomentumExchangeRelationAt ∧
          readout.PlanckScaleProductOfOrderAt

theorem source_formula_retains_positive_slit_momentum_and_planck_scale
    (readout : SlitDiffractionFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    0 < readout.positionUncertaintyValue ∧
      0 < readout.transverseMomentumUncertaintyValue ∧
        0 < readout.planckActionValue ∧
          readout.deBroglieWavelengthValue < readout.slitWidthValue :=
  ⟨formula.1.2.2.2.1, formula.1.2.2.2.2.1,
    formula.1.2.2.2.2.2.2.1, formula.1.2.1⟩

namespace Countermodels

noncomputable def physicalSlitDiffractionFormulaReadout :
    SlitDiffractionFormulaReadout where
  slitWidthValue := 4
  deBroglieWavelengthValue := 1
  incidentMomentumValue := 6
  positionUncertaintyValue := 4
  transverseMomentumUncertaintyValue := 3 / 2
  exchangedMomentumUncertaintyValue := 3 / 2
  planckActionValue := 6
  lowerOrderUnityFactorValue := 1 / 2
  upperOrderUnityFactorValue := 2

theorem physical_slit_values_realize_original_qualitative_planck_product :
    physicalSlitDiffractionFormulaReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    SlitWidthRepresentsPositionUncertaintyAt,
    DeBroglieMomentumWavelengthRelationAt,
    TransverseMomentumExchangeRelationAt, PlanckScaleProductOfOrderAt,
    physicalSlitDiffractionFormulaReadout]
  constructor
  · change (3 : Real) ≤ 6
    norm_num
  · change (6 : Real) ≤ 12
    norm_num

noncomputable def zeroSlitWidthReadout :=
  { physicalSlitDiffractionFormulaReadout with
    slitWidthValue := 0
    positionUncertaintyValue := 0 }

noncomputable def wavelengthExceedsSlitReadout :=
  { physicalSlitDiffractionFormulaReadout with
    deBroglieWavelengthValue := 5 }

noncomputable def wrongDeBroglieMomentumReadout :=
  { physicalSlitDiffractionFormulaReadout with
    incidentMomentumValue := 3 }

noncomputable def wrongLocalMomentumExchangeReadout :=
  { physicalSlitDiffractionFormulaReadout with
    exchangedMomentumUncertaintyValue := 1 }

noncomputable def wrongPlanckScaleProductReadout :=
  { physicalSlitDiffractionFormulaReadout with
    transverseMomentumUncertaintyValue := 4
    exchangedMomentumUncertaintyValue := 4 }

noncomputable def lowerOrderUnityProductReadout :=
  { physicalSlitDiffractionFormulaReadout with
    transverseMomentumUncertaintyValue := 3 / 4
    exchangedMomentumUncertaintyValue := 3 / 4 }

noncomputable def upperOrderUnityProductReadout :=
  { physicalSlitDiffractionFormulaReadout with
    transverseMomentumUncertaintyValue := 3
    exchangedMomentumUncertaintyValue := 3 }

theorem
    slit_width_wavelength_de_broglie_exchange_and_planck_product_mutations_are_rejected :
    ¬zeroSlitWidthReadout.SourceFormulaAt ∧
      ¬wavelengthExceedsSlitReadout.SourceFormulaAt ∧
        ¬wrongDeBroglieMomentumReadout.SourceFormulaAt ∧
          ¬wrongLocalMomentumExchangeReadout.SourceFormulaAt ∧
            ¬wrongPlanckScaleProductReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    SlitWidthRepresentsPositionUncertaintyAt,
    DeBroglieMomentumWavelengthRelationAt,
    TransverseMomentumExchangeRelationAt, PlanckScaleProductOfOrderAt,
    zeroSlitWidthReadout, wavelengthExceedsSlitReadout,
    wrongDeBroglieMomentumReadout, wrongLocalMomentumExchangeReadout,
    wrongPlanckScaleProductReadout, physicalSlitDiffractionFormulaReadout]

/-- Both edges of the allowed order-unity range satisfy the original printed
relation while refuting an invented exact `Delta p Delta q = h` coefficient. -/
theorem qualitative_planck_product_does_not_impose_an_exact_coefficient :
    lowerOrderUnityProductReadout.SourceFormulaAt ∧
      lowerOrderUnityProductReadout.transverseMomentumUncertaintyValue *
          lowerOrderUnityProductReadout.positionUncertaintyValue ≠
        lowerOrderUnityProductReadout.planckActionValue ∧
        upperOrderUnityProductReadout.SourceFormulaAt ∧
          upperOrderUnityProductReadout.transverseMomentumUncertaintyValue *
              upperOrderUnityProductReadout.positionUncertaintyValue ≠
            upperOrderUnityProductReadout.planckActionValue := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    SlitWidthRepresentsPositionUncertaintyAt,
    DeBroglieMomentumWavelengthRelationAt,
    TransverseMomentumExchangeRelationAt, PlanckScaleProductOfOrderAt,
    lowerOrderUnityProductReadout, upperOrderUnityProductReadout,
    physicalSlitDiffractionFormulaReadout]
  constructor
  · change (3 : Real) ≤ 3
    norm_num
  · change (3 : Real) ≤ 12
    norm_num

end Countermodels

end SlitDiffractionFormulaReadout

/--
Original Physical Review p. 699 preparation of the EPR state: two distinct
narrow slits pass separately prepared particles, and the common diaphragm
momentum is measured both before and after passage. This preparation fixes
the position difference and outgoing momentum sum, not their conjugate
position sum and momentum difference.
-/
structure EPRDoubleSlitPreparationReadout where
  firstSlitCenterValue : Real
  secondSlitCenterValue : Real
  slitWidthValue : Real
  slitSeparationScaleFactorValue : Real
  firstIncidentWavelengthValue : Real
  secondIncidentWavelengthValue : Real
  wavelengthScaleFactorValue : Real
  firstIncidentTransverseMomentumValue : Real
  secondIncidentTransverseMomentumValue : Real
  firstEscapingTransverseMomentumValue : Real
  secondEscapingTransverseMomentumValue : Real
  diaphragmMomentumBeforeValue : Real
  diaphragmMomentumAfterValue : Real
  knownPositionDifferenceValue : Real
  knownOutgoingMomentumSumValue : Real
  positionSumDetermined : Bool
  momentumDifferenceDetermined : Bool

namespace EPRDoubleSlitPreparationReadout

def FormulaDomainAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  0 < readout.slitWidthValue ∧
    1 < readout.slitSeparationScaleFactorValue ∧
      readout.slitSeparationScaleFactorValue * readout.slitWidthValue <
          abs (readout.firstSlitCenterValue - readout.secondSlitCenterValue) ∧
        0 < readout.firstIncidentWavelengthValue ∧
          0 < readout.secondIncidentWavelengthValue ∧
            1 < readout.wavelengthScaleFactorValue ∧
              readout.wavelengthScaleFactorValue *
                  readout.firstIncidentWavelengthValue <
                readout.slitWidthValue ∧
              readout.wavelengthScaleFactorValue *
                  readout.secondIncidentWavelengthValue <
                readout.slitWidthValue

def FixedPositionDifferenceFormulaAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.knownPositionDifferenceValue =
    readout.firstSlitCenterValue - readout.secondSlitCenterValue

def MeasuredDiaphragmMomentumConservationAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.diaphragmMomentumBeforeValue +
      readout.firstIncidentTransverseMomentumValue +
        readout.secondIncidentTransverseMomentumValue =
    readout.diaphragmMomentumAfterValue +
      readout.firstEscapingTransverseMomentumValue +
        readout.secondEscapingTransverseMomentumValue

def KnownOutgoingMomentumSumFormulaAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.knownOutgoingMomentumSumValue =
    readout.firstEscapingTransverseMomentumValue +
      readout.secondEscapingTransverseMomentumValue

def ConjugateCombinationsRemainUndeterminedAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.positionSumDetermined = false ∧
    readout.momentumDifferenceDetermined = false

def SourceFormulaAt
    (readout : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.FixedPositionDifferenceFormulaAt ∧
      readout.MeasuredDiaphragmMomentumConservationAt ∧
        readout.KnownOutgoingMomentumSumFormulaAt ∧
          readout.ConjugateCombinationsRemainUndeterminedAt

theorem source_preparation_retains_distinct_narrow_slits_and_short_wavelengths
    (readout : EPRDoubleSlitPreparationReadout)
    (source : readout.SourceFormulaAt) :
    0 < readout.slitWidthValue ∧
      readout.slitSeparationScaleFactorValue * readout.slitWidthValue <
          abs (readout.firstSlitCenterValue - readout.secondSlitCenterValue) ∧
        readout.wavelengthScaleFactorValue *
            readout.firstIncidentWavelengthValue < readout.slitWidthValue ∧
          readout.wavelengthScaleFactorValue *
            readout.secondIncidentWavelengthValue < readout.slitWidthValue :=
  ⟨source.1.1, source.1.2.2.1,
    source.1.2.2.2.2.2.2.1, source.1.2.2.2.2.2.2.2⟩

namespace Countermodels

noncomputable def physicalEPRDoubleSlitPreparationReadout :
    EPRDoubleSlitPreparationReadout where
  firstSlitCenterValue := 0
  secondSlitCenterValue := 5
  slitWidthValue := 1
  slitSeparationScaleFactorValue := 4
  firstIncidentWavelengthValue := 1 / 4
  secondIncidentWavelengthValue := 1 / 5
  wavelengthScaleFactorValue := 2
  firstIncidentTransverseMomentumValue := 2
  secondIncidentTransverseMomentumValue := 3
  firstEscapingTransverseMomentumValue := 3
  secondEscapingTransverseMomentumValue := 5
  diaphragmMomentumBeforeValue := 7
  diaphragmMomentumAfterValue := 4
  knownPositionDifferenceValue := -5
  knownOutgoingMomentumSumValue := 8
  positionSumDetermined := false
  momentumDifferenceDetermined := false

theorem
    physical_double_slit_preparation_realizes_position_difference_and_momentum_sum :
    physicalEPRDoubleSlitPreparationReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    FixedPositionDifferenceFormulaAt,
    MeasuredDiaphragmMomentumConservationAt,
    KnownOutgoingMomentumSumFormulaAt,
    ConjugateCombinationsRemainUndeterminedAt,
    physicalEPRDoubleSlitPreparationReadout]

noncomputable def insufficientSlitSeparationReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    slitSeparationScaleFactorValue := 6 }

noncomputable def wavelengthNotShortRelativeToSlitReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    firstIncidentWavelengthValue := 3 / 4 }

noncomputable def wrongPositionDifferenceReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    knownPositionDifferenceValue := 5 }

noncomputable def wrongMeasuredDiaphragmMomentumReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    diaphragmMomentumAfterValue := 5 }

noncomputable def wrongOutgoingMomentumSumReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    knownOutgoingMomentumSumValue := 7 }

noncomputable def falselyDeterminedPositionSumReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    positionSumDetermined := true }

noncomputable def falselyDeterminedMomentumDifferenceReadout :=
  { physicalEPRDoubleSlitPreparationReadout with
    momentumDifferenceDetermined := true }

theorem
    double_slit_geometry_momentum_balance_and_conjugate_scope_mutations_are_rejected :
    ¬insufficientSlitSeparationReadout.SourceFormulaAt ∧
      ¬wavelengthNotShortRelativeToSlitReadout.SourceFormulaAt ∧
        ¬wrongPositionDifferenceReadout.SourceFormulaAt ∧
          ¬wrongMeasuredDiaphragmMomentumReadout.SourceFormulaAt ∧
            ¬wrongOutgoingMomentumSumReadout.SourceFormulaAt ∧
              ¬falselyDeterminedPositionSumReadout.SourceFormulaAt ∧
                ¬falselyDeterminedMomentumDifferenceReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    FixedPositionDifferenceFormulaAt,
    MeasuredDiaphragmMomentumConservationAt,
    KnownOutgoingMomentumSumFormulaAt,
    ConjugateCombinationsRemainUndeterminedAt,
    insufficientSlitSeparationReadout,
    wavelengthNotShortRelativeToSlitReadout, wrongPositionDifferenceReadout,
    wrongMeasuredDiaphragmMomentumReadout, wrongOutgoingMomentumSumReadout,
    falselyDeterminedPositionSumReadout,
    falselyDeterminedMomentumDifferenceReadout,
    physicalEPRDoubleSlitPreparationReadout]

theorem
    fixed_correlation_values_do_not_supply_measured_diaphragm_momentum_balance :
    wrongMeasuredDiaphragmMomentumReadout.FixedPositionDifferenceFormulaAt ∧
      wrongMeasuredDiaphragmMomentumReadout.KnownOutgoingMomentumSumFormulaAt ∧
        ¬wrongMeasuredDiaphragmMomentumReadout.SourceFormulaAt := by
  norm_num [SourceFormulaAt, FormulaDomainAt,
    FixedPositionDifferenceFormulaAt,
    MeasuredDiaphragmMomentumConservationAt,
    KnownOutgoingMomentumSumFormulaAt,
    ConjugateCombinationsRemainUndeterminedAt,
    wrongMeasuredDiaphragmMomentumReadout,
    physicalEPRDoubleSlitPreparationReadout]

end Countermodels

end EPRDoubleSlitPreparationReadout

/-- The two alternative p. 699 predictions use separately performed local
position and momentum procedures; the four values are not a joint readout. -/
structure EPRAlternativeRemotePredictionReadout where
  localPositionMeasurementValue : Real
  predictedRemotePositionValue : Real
  localMomentumMeasurementValue : Real
  predictedRemoteMomentumValue : Real

namespace EPRAlternativeRemotePredictionReadout

def PositionPredictionFormulaAt
    (readout : EPRAlternativeRemotePredictionReadout)
    (preparation : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.predictedRemotePositionValue =
    readout.localPositionMeasurementValue -
      preparation.knownPositionDifferenceValue

def MomentumPredictionFormulaAt
    (readout : EPRAlternativeRemotePredictionReadout)
    (preparation : EPRDoubleSlitPreparationReadout) : Prop :=
  readout.predictedRemoteMomentumValue =
    preparation.knownOutgoingMomentumSumValue -
      readout.localMomentumMeasurementValue

def SourceFormulaAt
    (readout : EPRAlternativeRemotePredictionReadout)
    (preparation : EPRDoubleSlitPreparationReadout) : Prop :=
  preparation.SourceFormulaAt ∧
    readout.PositionPredictionFormulaAt preparation ∧
      readout.MomentumPredictionFormulaAt preparation

theorem alternative_predictions_retain_the_prepared_difference_and_sum
    (readout : EPRAlternativeRemotePredictionReadout)
    (preparation : EPRDoubleSlitPreparationReadout)
    (source : readout.SourceFormulaAt preparation) :
    preparation.SourceFormulaAt ∧
      readout.predictedRemotePositionValue =
          readout.localPositionMeasurementValue -
            preparation.knownPositionDifferenceValue ∧
        readout.predictedRemoteMomentumValue =
          preparation.knownOutgoingMomentumSumValue -
            readout.localMomentumMeasurementValue :=
  source

namespace Countermodels

open EPRDoubleSlitPreparationReadout.Countermodels

noncomputable def physicalAlternativeRemotePredictionReadout :
    EPRAlternativeRemotePredictionReadout where
  localPositionMeasurementValue := 2
  predictedRemotePositionValue := 7
  localMomentumMeasurementValue := 3
  predictedRemoteMomentumValue := 5

theorem
    physical_alternative_predictions_realize_distinct_position_and_momentum_values :
    physicalAlternativeRemotePredictionReadout.SourceFormulaAt
      physicalEPRDoubleSlitPreparationReadout := by
  refine
    ⟨physical_double_slit_preparation_realizes_position_difference_and_momentum_sum,
      ?_, ?_⟩
  · norm_num [PositionPredictionFormulaAt,
      physicalAlternativeRemotePredictionReadout,
      physicalEPRDoubleSlitPreparationReadout]
  · norm_num [MomentumPredictionFormulaAt,
      physicalAlternativeRemotePredictionReadout,
      physicalEPRDoubleSlitPreparationReadout]
    rfl

noncomputable def wrongRemotePositionPredictionReadout :=
  { physicalAlternativeRemotePredictionReadout with
    predictedRemotePositionValue := 6 }

noncomputable def wrongRemoteMomentumPredictionReadout :=
  { physicalAlternativeRemotePredictionReadout with
    predictedRemoteMomentumValue := 6 }

theorem alternative_remote_position_and_momentum_value_mutations_are_rejected :
    ¬wrongRemotePositionPredictionReadout.SourceFormulaAt
        physicalEPRDoubleSlitPreparationReadout ∧
      ¬wrongRemoteMomentumPredictionReadout.SourceFormulaAt
        physicalEPRDoubleSlitPreparationReadout := by
  constructor
  · intro source
    have wrong := source.2.1
    norm_num [PositionPredictionFormulaAt,
      wrongRemotePositionPredictionReadout,
      physicalAlternativeRemotePredictionReadout,
      physicalEPRDoubleSlitPreparationReadout] at wrong
  · intro source
    have wrong := source.2.2
    norm_num [MomentumPredictionFormulaAt,
      wrongRemoteMomentumPredictionReadout,
      physicalAlternativeRemotePredictionReadout,
      physicalEPRDoubleSlitPreparationReadout] at wrong
    exact (by norm_num : (6 : Real) ≠ 5) wrong

theorem correct_position_prediction_does_not_supply_the_momentum_prediction :
    wrongRemoteMomentumPredictionReadout.PositionPredictionFormulaAt
        physicalEPRDoubleSlitPreparationReadout ∧
      ¬wrongRemoteMomentumPredictionReadout.SourceFormulaAt
        physicalEPRDoubleSlitPreparationReadout := by
  constructor
  · norm_num [PositionPredictionFormulaAt,
      wrongRemoteMomentumPredictionReadout,
      physicalAlternativeRemotePredictionReadout,
      physicalEPRDoubleSlitPreparationReadout]
  · exact
      alternative_remote_position_and_momentum_value_mutations_are_rejected.2

end Countermodels

end EPRAlternativeRemotePredictionReadout

structure Bohr1935Types where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Preparation : Type uPreparation
  Intervention : Type uIntervention
  Quantity : Type uQuantity
  Arrangement : Type uArrangement
  Apparatus : Type uApparatus
  Record : Type uRecord
  Regime : Type uRegime

/-- Paper-local objects and proposition families; no field stores a proof. -/
structure ComplementarityFramework (T : Bohr1935Types) where
  quantumDescription : T.Description
  measuredParticle : T.System
  remoteParticle : T.System
  incidentPlaneWaveState : T.State
  postSlitState : T.State
  incidentPlaneWavePreparation : T.Preparation
  slitPassageIntervention : T.Intervention
  photographicSpotRecord : T.Record
  diaphragm : T.Apparatus
  eprPreparationDiaphragm : T.Apparatus
  commonSupport : T.Apparatus
  clockMechanism : T.Apparatus

  positionQuantity : T.Quantity
  momentumQuantity : T.Quantity
  timeQuantity : T.Quantity
  energyQuantity : T.Quantity

  fixedDiaphragmArrangement : T.Arrangement
  recoilControlledArrangement : T.Arrangement
  eprPositionArrangement : T.Arrangement
  eprMomentumArrangement : T.Arrangement
  eprDoubleSlitPreparationArrangement : T.Arrangement
  clockTimeArrangement : T.Arrangement
  energyTransferArrangement : T.Arrangement
  selectedRegime : T.Regime
  slitDiffractionFormulaReadout : SlitDiffractionFormulaReadout
  eprDoubleSlitPreparationReadout : EPRDoubleSlitPreparationReadout
  eprAlternativeRemotePredictionReadout :
    EPRAlternativeRemotePredictionReadout
  quantumDescriptionValidAt : T.Description -> T.Regime -> Prop
  stateEquivalentAt : T.State -> T.State -> T.Regime -> Prop
  preparesIncidentPlaneWaveAt :
    T.Preparation -> T.System -> T.State -> T.Regime -> Prop
  slitPassageRecordedAt :
    T.Arrangement -> T.Apparatus -> T.Intervention -> T.System ->
      T.State -> T.State -> T.Record -> T.Regime -> Prop
  slitTradeoffIdentifiedWithPreparedStateDispersionAt :
    Real -> Real -> T.State -> T.Regime -> Prop
  slitPositionWidthRepresentsAt :
    Real -> T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  deBroglieWavelengthRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  incidentMomentumRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  transverseMomentumUncertaintyRepresentsAt :
    Real -> T.Quantity -> T.System -> T.Arrangement -> T.Regime -> Prop
  diaphragmMomentumExchangeRepresentsAt :
    Real -> T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  planckActionRepresentsAt : Real -> T.Regime -> Prop
  eprDoubleSlitGeometryRepresentsAt :
    Real -> Real -> Real -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  eprIncidentWavelengthPairRepresentsAt :
    Real -> Real -> T.System -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprIncidentMomentumPairRepresentsAt :
    Real -> Real -> T.System -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprEscapingMomentumPairRepresentsAt :
    Real -> Real -> T.System -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprDiaphragmMomentumMeasurementsRepresentAt :
    Real -> Real -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  eprKnownPositionDifferenceRepresentsAt :
    Real -> T.System -> T.System -> T.Regime -> Prop
  eprKnownMomentumSumRepresentsAt :
    Real -> T.System -> T.System -> T.Regime -> Prop
  eprPositionSumUndeterminedAt :
    T.System -> T.System -> T.Regime -> Prop
  eprMomentumDifferenceUndeterminedAt :
    T.System -> T.System -> T.Regime -> Prop
  eprParticlesSeparatedAfterPreparationAt :
    T.System -> T.System -> T.Regime -> Prop
  eprLocalPositionMeasurementRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprRemotePositionPredictionRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprLocalMomentumMeasurementRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprRemoteMomentumPredictionRepresentsAt :
    Real -> T.System -> T.Arrangement -> T.Regime -> Prop
  eprAlternativeArrangementsJointlyPerformedAt :
    T.Arrangement -> T.Arrangement -> T.System -> T.Regime -> Prop

  quantityMeaningfulInAt :
    T.Quantity -> T.Arrangement -> T.Regime -> Prop
  descriptionRepresentsInAt :
    T.Description -> T.Quantity -> T.Arrangement -> T.Regime -> Prop
  predictionAvailableInAt :
    T.Quantity -> T.Arrangement -> T.Regime -> Prop
  mechanicallyDisturbsAt :
    T.Arrangement -> T.System -> T.Regime -> Prop
  arrangementsMutuallyExclusiveAt :
    T.Arrangement -> T.Arrangement -> T.Regime -> Prop
  quantityNotMerelyUnknownButUndefinedAt :
    T.Quantity -> T.Arrangement -> T.Regime -> Prop

  diaphragmRigidlyFixedToSupportAt :
    T.Apparatus -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  supportDefinesSpaceFrameAt :
    T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  positionLocalizedRelativeToDiaphragmAt :
    T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  momentumExchangeUncontrolledAt :
    T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  interferencePatternPredictedAt :
    T.System -> T.Arrangement -> T.Regime -> Prop

  diaphragmMomentumMeasuredBeforeAndAfterAt :
    T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  momentumConservationApplicableAt :
    T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  particleMomentumPredictableAt :
    T.System -> T.Arrangement -> T.Regime -> Prop
  diaphragmPositionUncontrolledAt :
    T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  interferenceErasedAt :
    T.System -> T.Arrangement -> T.Regime -> Prop

  correlatedPairPreparedAt :
    T.System -> T.System -> T.Regime -> Prop
  positionDifferenceFixedAt :
    T.System -> T.System -> T.Regime -> Prop
  momentumSumFixedAt :
    T.System -> T.System -> T.Regime -> Prop
  freeChoiceBetweenArrangementsAt :
    T.Arrangement -> T.Arrangement -> T.Regime -> Prop
  positionPredictionUsesRigidFrameAt :
    T.Arrangement -> T.Regime -> Prop
  momentumPredictionUsesConservationAt :
    T.Arrangement -> T.Regime -> Prop
  positionChoiceRemovesMomentumPredictionBasisAt :
    T.Arrangement -> T.Regime -> Prop
  momentumChoiceRemovesPositionPredictionBasisAt :
    T.Arrangement -> T.Regime -> Prop
  eprRealityCriterionAmbiguousAt : T.Regime -> Prop
  eprIncompletenessInferenceJustifiedAt : T.Regime -> Prop

  clockMechanismRequiredAt :
    T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  timePrecisionRequiresMovingPartsAt :
    T.Arrangement -> T.Regime -> Prop
  energyExchangeUncontrolledAt :
    T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  timeEnergyArrangementsComplementaryAt :
    T.Arrangement -> T.Arrangement -> T.Regime -> Prop

  apparatusDescribedClassicallyAt :
    T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  objectInstrumentDistinctionRequiredAt :
    T.System -> T.Apparatus -> T.Arrangement -> T.Regime -> Prop
  cutPlacementFlexibleWithinEquivalentRegionAt :
    T.Arrangement -> T.Regime -> Prop
  symbolsInterpretableForClassicalArrangementAt :
    T.Description -> T.Arrangement -> T.Regime -> Prop
  relativityAnalogyProposedAt : T.Regime -> Prop
  furtherMathematicalTreatmentDeferredAt : T.Regime -> Prop

  quantumDescriptionUsesAllUnambiguousPredictionsAt :
    T.Description -> T.Regime -> Prop
  quantumDescriptionCompleteWithinScopeAt :
    T.Description -> T.Regime -> Prop

  theoryUsesSharedOperationalErrorDisturbanceModelAt :
    BohrTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention
          T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
            T.Regime -> Prop
  sharedOperationalErrorDisturbanceModelRepresentsWorldAt :
    OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention
          T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
            T.Regime ->
      BohrWorld -> Prop
  theoryAcceptsSharedOperationalErrorDisturbanceClaimAt :
    BohrTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention
          T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
            T.Regime ->
        OperationalErrorDisturbanceClaim -> Prop
  worldRealizesSharedOperationalErrorDisturbanceClaimAt :
    BohrWorld ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention
          T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
            T.Regime ->
        OperationalErrorDisturbanceClaim -> Prop

namespace ComplementarityFramework

variable {T : Bohr1935Types}

/-- The actual p. 697 scalar values belong to Bohr's selected particle,
diaphragm, fixed slit arrangement, transverse momentum, and regime. -/
def SlitFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ComplementarityFramework T) : Prop :=
  let readout := framework.slitDiffractionFormulaReadout
  framework.slitPositionWidthRepresentsAt
      readout.slitWidthValue framework.measuredParticle framework.diaphragm
        framework.fixedDiaphragmArrangement framework.selectedRegime ∧
    framework.deBroglieWavelengthRepresentsAt
        readout.deBroglieWavelengthValue framework.measuredParticle
          framework.fixedDiaphragmArrangement framework.selectedRegime ∧
      framework.incidentMomentumRepresentsAt
          readout.incidentMomentumValue framework.measuredParticle
            framework.fixedDiaphragmArrangement framework.selectedRegime ∧
        framework.transverseMomentumUncertaintyRepresentsAt
            readout.transverseMomentumUncertaintyValue
              framework.momentumQuantity framework.measuredParticle
                framework.fixedDiaphragmArrangement framework.selectedRegime ∧
          framework.diaphragmMomentumExchangeRepresentsAt
              readout.exchangedMomentumUncertaintyValue
                framework.measuredParticle framework.diaphragm
                  framework.fixedDiaphragmArrangement
                    framework.selectedRegime ∧
            framework.planckActionRepresentsAt
              readout.planckActionValue framework.selectedRegime

def SelectedSlitDiffractionFormulaAt
    (framework : ComplementarityFramework T) : Prop :=
  framework.SlitFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.slitDiffractionFormulaReadout.SourceFormulaAt

def toArrangementContext
    (framework : ComplementarityFramework T) :
    ArrangementContext
      T.Description T.Quantity T.Arrangement T.Regime where
  meaningfulIn := framework.quantityMeaningfulInAt
  representedIn := framework.descriptionRepresentsInAt
  predictionAvailableIn := framework.predictionAvailableInAt
  mechanicallyDisturbsDistantSystem := fun arrangement regime =>
    framework.mechanicallyDisturbsAt
      arrangement framework.remoteParticle regime

/-! ## Fixed-diaphragm position arrangement, pp. 697-698. -/

def FixedDiaphragmSetup
    (framework : ComplementarityFramework T) : Prop :=
  framework.diaphragmRigidlyFixedToSupportAt
      framework.diaphragm framework.commonSupport
        framework.fixedDiaphragmArrangement framework.selectedRegime ∧
    framework.supportDefinesSpaceFrameAt
      framework.commonSupport framework.fixedDiaphragmArrangement
        framework.selectedRegime ∧
    framework.positionLocalizedRelativeToDiaphragmAt
      framework.measuredParticle framework.diaphragm
        framework.fixedDiaphragmArrangement framework.selectedRegime

def FixedDiaphragmCalculation
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedDiaphragmSetup ->
    framework.quantityMeaningfulInAt
        framework.positionQuantity framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
      framework.predictionAvailableInAt
          framework.positionQuantity framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
      ¬framework.predictionAvailableInAt
          framework.momentumQuantity framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
      framework.momentumExchangeUncontrolledAt
          framework.measuredParticle framework.diaphragm
            framework.fixedDiaphragmArrangement framework.selectedRegime ∧
      framework.interferencePatternPredictedAt
          framework.measuredParticle framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
        framework.SelectedSlitDiffractionFormulaAt

def FixedDiaphragmResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedDiaphragmSetup ∧
    framework.quantityMeaningfulInAt
        framework.positionQuantity framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
    framework.predictionAvailableInAt
        framework.positionQuantity framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
    ¬framework.predictionAvailableInAt
        framework.momentumQuantity framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
    framework.momentumExchangeUncontrolledAt
        framework.measuredParticle framework.diaphragm
          framework.fixedDiaphragmArrangement framework.selectedRegime ∧
    framework.interferencePatternPredictedAt
        framework.measuredParticle framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
      framework.SelectedSlitDiffractionFormulaAt

theorem fixed_diaphragm_establishes_position_prediction_scope
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation) :
    framework.FixedDiaphragmResult :=
  ⟨setup, calculation setup⟩

theorem fixed_diaphragm_retains_printed_slit_planck_product
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation) :
    framework.SelectedSlitDiffractionFormulaAt :=
  (calculation setup).2.2.2.2.2

theorem fixed_diaphragm_retains_local_momentum_exchange_and_qualitative_scope
    (framework : ComplementarityFramework T)
    (result : framework.FixedDiaphragmResult) :
    framework.momentumExchangeUncontrolledAt
        framework.measuredParticle framework.diaphragm
          framework.fixedDiaphragmArrangement framework.selectedRegime ∧
      SlitDiffractionFormulaReadout.PlanckScaleProductOfOrderAt
          framework.slitDiffractionFormulaReadout ∧
        SlitDiffractionFormulaReadout.TransverseMomentumExchangeRelationAt
          framework.slitDiffractionFormulaReadout := by
  have source := result.2.2.2.2.2.2.2
  exact ⟨result.2.2.2.2.1,
    source.2.2.2.2,
    source.2.2.2.1⟩

/-- The incident plane wave and the photographic spot are source-specific
apparatus inputs, not conclusions silently supplied by a shared model. -/
def FixedSlitOperationalPreparationAt
    (framework : ComplementarityFramework T) : Prop :=
  framework.quantumDescriptionValidAt
      framework.quantumDescription framework.selectedRegime ∧
    framework.preparesIncidentPlaneWaveAt
        framework.incidentPlaneWavePreparation framework.measuredParticle
          framework.incidentPlaneWaveState framework.selectedRegime ∧
      framework.slitPassageRecordedAt
        framework.fixedDiaphragmArrangement framework.diaphragm
          framework.slitPassageIntervention framework.measuredParticle
            framework.incidentPlaneWaveState framework.postSlitState
              framework.photographicSpotRecord framework.selectedRegime

/-- Bohr's selected slit-width/recoil pair has apparatus roles; it is not
identified with the two dispersions of the prepared incident state. -/
def SlitOperationalRoleAssessment
    (framework : ComplementarityFramework T) : Prop :=
  ¬framework.slitTradeoffIdentifiedWithPreparedStateDispersionAt
    framework.slitDiffractionFormulaReadout.positionUncertaintyValue
      framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue
        framework.incidentPlaneWaveState framework.selectedRegime

/-- The paper's local object/apparatus interaction inhabits the independent
philosophical state-change contract; no remote-system predicate is present. -/
def toSlitStateChangeMeasurementContext
    (framework : ComplementarityFramework T) :
    StateChangeMeasurementContext
      T.System T.State T.Intervention T.Arrangement T.Apparatus T.Record
        T.Regime where
  performs := framework.slitPassageRecordedAt
  stateEquivalent := framework.stateEquivalentAt

/-- Diffraction changes the completely momentum-known incoming state into the
post-slit state with a positive transverse momentum spread. Its physical
inequivalence is an explicit source-level bridge, not a global axiom. -/
def SlitDiffractionStateChangeCalculation
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedSlitOperationalPreparationAt ->
    framework.SelectedSlitDiffractionFormulaAt ->
      ¬framework.stateEquivalentAt
        framework.incidentPlaneWaveState framework.postSlitState
          framework.selectedRegime

theorem fixed_slit_diffraction_realizes_local_measurement_disturbance
    (framework : ComplementarityFramework T)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (formula : framework.SelectedSlitDiffractionFormulaAt)
    (stateChange : framework.SlitDiffractionStateChangeCalculation) :
    framework.toSlitStateChangeMeasurementContext.DisturbsAt
      framework.fixedDiaphragmArrangement framework.measuredParticle
        framework.selectedRegime :=
  ⟨framework.diaphragm, framework.slitPassageIntervention,
    framework.incidentPlaneWaveState, framework.postSlitState,
      framework.photographicSpotRecord, preparation.2.2,
        stateChange preparation formula⟩

/-- Grounding requires the actual prepared and recorded slit experiment and
the selected position/recoil observables, but no quantitative tradeoff. -/
def FixedSlitMeasurementSetupAt
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedSlitOperationalPreparationAt ∧
    framework.quantityMeaningfulInAt
        framework.positionQuantity framework.fixedDiaphragmArrangement
          framework.selectedRegime ∧
      framework.momentumExchangeUncontrolledAt
        framework.measuredParticle framework.diaphragm
          framework.fixedDiaphragmArrangement framework.selectedRegime

/-! ## Recoil-controlled momentum arrangement, p. 698. -/

def RecoilControlledSetup
    (framework : ComplementarityFramework T) : Prop :=
  framework.diaphragmMomentumMeasuredBeforeAndAfterAt
      framework.diaphragm framework.recoilControlledArrangement
        framework.selectedRegime ∧
    framework.momentumConservationApplicableAt
      framework.measuredParticle framework.diaphragm
        framework.recoilControlledArrangement framework.selectedRegime

def RecoilControlledCalculation
    (framework : ComplementarityFramework T) : Prop :=
  framework.RecoilControlledSetup ->
    framework.quantityMeaningfulInAt
        framework.momentumQuantity framework.recoilControlledArrangement
          framework.selectedRegime ∧
      framework.predictionAvailableInAt
          framework.momentumQuantity framework.recoilControlledArrangement
            framework.selectedRegime ∧
      ¬framework.predictionAvailableInAt
          framework.positionQuantity framework.recoilControlledArrangement
            framework.selectedRegime ∧
      framework.particleMomentumPredictableAt
          framework.measuredParticle framework.recoilControlledArrangement
            framework.selectedRegime ∧
      framework.diaphragmPositionUncontrolledAt
          framework.diaphragm framework.recoilControlledArrangement
            framework.selectedRegime ∧
      framework.interferenceErasedAt
          framework.measuredParticle framework.recoilControlledArrangement
            framework.selectedRegime

def RecoilControlledResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.RecoilControlledSetup ∧
    framework.quantityMeaningfulInAt
        framework.momentumQuantity framework.recoilControlledArrangement
          framework.selectedRegime ∧
    framework.predictionAvailableInAt
        framework.momentumQuantity framework.recoilControlledArrangement
          framework.selectedRegime ∧
    ¬framework.predictionAvailableInAt
        framework.positionQuantity framework.recoilControlledArrangement
          framework.selectedRegime ∧
    framework.particleMomentumPredictableAt
        framework.measuredParticle framework.recoilControlledArrangement
          framework.selectedRegime ∧
    framework.diaphragmPositionUncontrolledAt
        framework.diaphragm framework.recoilControlledArrangement
          framework.selectedRegime ∧
    framework.interferenceErasedAt
        framework.measuredParticle framework.recoilControlledArrangement
          framework.selectedRegime

theorem recoil_control_establishes_momentum_prediction_scope
    (framework : ComplementarityFramework T)
    (setup : framework.RecoilControlledSetup)
    (calculation : framework.RecoilControlledCalculation) :
    framework.RecoilControlledResult :=
  ⟨setup, calculation setup⟩

/-! ## Complementarity of the two slit arrangements, p. 699. -/

def SlitComplementarityAssessment
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedDiaphragmResult ->
    framework.RecoilControlledResult ->
      framework.arrangementsMutuallyExclusiveAt
          framework.fixedDiaphragmArrangement
            framework.recoilControlledArrangement framework.selectedRegime ∧
      ¬framework.toArrangementContext.JointlyMeaningfulAt
          framework.positionQuantity framework.momentumQuantity
            framework.selectedRegime ∧
      framework.quantityNotMerelyUnknownButUndefinedAt
          framework.momentumQuantity framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
      framework.quantityNotMerelyUnknownButUndefinedAt
          framework.positionQuantity framework.recoilControlledArrangement
            framework.selectedRegime

def SlitComplementarityResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedDiaphragmResult ∧
    framework.RecoilControlledResult ∧
      framework.arrangementsMutuallyExclusiveAt
          framework.fixedDiaphragmArrangement
            framework.recoilControlledArrangement framework.selectedRegime ∧
      ¬framework.toArrangementContext.JointlyMeaningfulAt
          framework.positionQuantity framework.momentumQuantity
            framework.selectedRegime ∧
      framework.quantityNotMerelyUnknownButUndefinedAt
          framework.momentumQuantity framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
      framework.quantityNotMerelyUnknownButUndefinedAt
          framework.positionQuantity framework.recoilControlledArrangement
            framework.selectedRegime

theorem slit_arrangements_establish_complementary_description
    (framework : ComplementarityFramework T)
    (position : framework.FixedDiaphragmResult)
    (momentum : framework.RecoilControlledResult)
    (assessment : framework.SlitComplementarityAssessment) :
    framework.SlitComplementarityResult :=
  ⟨position, momentum, assessment position momentum⟩

/-! ## Application to the EPR pair, pp. 699-700. -/

/-- The original p. 699 double-slit values belong to the selected two
particles, the independently measured preparation diaphragm, and the
preparation arrangement preceding either later EPR choice. -/
def EPRDoubleSlitReadoutRepresentsSelectedPhysicsAt
    (framework : ComplementarityFramework T) : Prop :=
  let readout := framework.eprDoubleSlitPreparationReadout
  framework.eprDoubleSlitGeometryRepresentsAt
      readout.firstSlitCenterValue readout.secondSlitCenterValue
        readout.slitWidthValue framework.eprPreparationDiaphragm
          framework.eprDoubleSlitPreparationArrangement
            framework.selectedRegime ∧
    framework.eprIncidentWavelengthPairRepresentsAt
        readout.firstIncidentWavelengthValue
          readout.secondIncidentWavelengthValue framework.measuredParticle
            framework.remoteParticle framework.eprDoubleSlitPreparationArrangement
              framework.selectedRegime ∧
      framework.eprIncidentMomentumPairRepresentsAt
          readout.firstIncidentTransverseMomentumValue
            readout.secondIncidentTransverseMomentumValue
              framework.measuredParticle framework.remoteParticle
                framework.eprDoubleSlitPreparationArrangement
                  framework.selectedRegime ∧
        framework.eprEscapingMomentumPairRepresentsAt
            readout.firstEscapingTransverseMomentumValue
              readout.secondEscapingTransverseMomentumValue
                framework.measuredParticle framework.remoteParticle
                  framework.eprDoubleSlitPreparationArrangement
                    framework.selectedRegime ∧
          framework.eprDiaphragmMomentumMeasurementsRepresentAt
              readout.diaphragmMomentumBeforeValue
                readout.diaphragmMomentumAfterValue
                  framework.eprPreparationDiaphragm
                    framework.eprDoubleSlitPreparationArrangement
                      framework.selectedRegime ∧
            framework.eprKnownPositionDifferenceRepresentsAt
                readout.knownPositionDifferenceValue framework.measuredParticle
                  framework.remoteParticle framework.selectedRegime ∧
              framework.eprKnownMomentumSumRepresentsAt
                  readout.knownOutgoingMomentumSumValue
                    framework.measuredParticle framework.remoteParticle
                      framework.selectedRegime ∧
                framework.eprPositionSumUndeterminedAt
                    framework.measuredParticle framework.remoteParticle
                      framework.selectedRegime ∧
                  framework.eprMomentumDifferenceUndeterminedAt
                    framework.measuredParticle framework.remoteParticle
                      framework.selectedRegime

def SelectedEPRDoubleSlitPreparationAt
    (framework : ComplementarityFramework T) : Prop :=
  framework.EPRDoubleSlitReadoutRepresentsSelectedPhysicsAt ∧
    framework.eprDoubleSlitPreparationReadout.SourceFormulaAt

def EPRPairSetup
    (framework : ComplementarityFramework T) : Prop :=
  framework.correlatedPairPreparedAt
      framework.measuredParticle framework.remoteParticle
        framework.selectedRegime ∧
    framework.positionDifferenceFixedAt
      framework.measuredParticle framework.remoteParticle
        framework.selectedRegime ∧
    framework.momentumSumFixedAt
      framework.measuredParticle framework.remoteParticle
        framework.selectedRegime ∧
    framework.freeChoiceBetweenArrangementsAt
      framework.eprPositionArrangement framework.eprMomentumArrangement
        framework.selectedRegime ∧
      framework.SelectedEPRDoubleSlitPreparationAt ∧
        framework.measuredParticle ≠ framework.remoteParticle ∧
          framework.eprParticlesSeparatedAfterPreparationAt
            framework.measuredParticle framework.remoteParticle
              framework.selectedRegime

theorem epr_pair_setup_retains_original_double_slit_and_momentum_balance
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup) :
    framework.eprDoubleSlitPreparationReadout.SourceFormulaAt ∧
      framework.positionDifferenceFixedAt
          framework.measuredParticle framework.remoteParticle
            framework.selectedRegime ∧
        framework.momentumSumFixedAt
          framework.measuredParticle framework.remoteParticle
            framework.selectedRegime :=
  ⟨setup.2.2.2.2.1.2, setup.2.1, setup.2.2.1⟩

theorem
    epr_pair_setup_keeps_conjugate_position_sum_and_momentum_difference_open
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup) :
    framework.eprPositionSumUndeterminedAt
        framework.measuredParticle framework.remoteParticle
          framework.selectedRegime ∧
      framework.eprMomentumDifferenceUndeterminedAt
          framework.measuredParticle framework.remoteParticle
            framework.selectedRegime ∧
        framework.eprDoubleSlitPreparationReadout.positionSumDetermined = false ∧
          framework.eprDoubleSlitPreparationReadout.momentumDifferenceDetermined =
            false := by
  rcases setup.2.2.2.2.1 with ⟨representation, source⟩
  exact
    ⟨representation.2.2.2.2.2.2.2.1,
      representation.2.2.2.2.2.2.2.2,
      source.2.2.2.2.1, source.2.2.2.2.2⟩

/-- The p. 699 local-position and local-momentum outcomes belong to different
arrangements and determine their respective remote values separately. -/
def EPRAlternativeReadoutRepresentsSelectedPhysicsAt
    (framework : ComplementarityFramework T) : Prop :=
  let readout := framework.eprAlternativeRemotePredictionReadout
  framework.eprLocalPositionMeasurementRepresentsAt
      readout.localPositionMeasurementValue framework.measuredParticle
        framework.eprPositionArrangement framework.selectedRegime ∧
    framework.eprRemotePositionPredictionRepresentsAt
        readout.predictedRemotePositionValue framework.remoteParticle
          framework.eprPositionArrangement framework.selectedRegime ∧
      framework.eprLocalMomentumMeasurementRepresentsAt
          readout.localMomentumMeasurementValue framework.measuredParticle
            framework.eprMomentumArrangement framework.selectedRegime ∧
        framework.eprRemoteMomentumPredictionRepresentsAt
            readout.predictedRemoteMomentumValue framework.remoteParticle
              framework.eprMomentumArrangement framework.selectedRegime ∧
          framework.arrangementsMutuallyExclusiveAt
              framework.eprPositionArrangement framework.eprMomentumArrangement
                framework.selectedRegime ∧
            ¬framework.eprAlternativeArrangementsJointlyPerformedAt
              framework.eprPositionArrangement framework.eprMomentumArrangement
                framework.measuredParticle framework.selectedRegime

def SelectedEPRAlternativeRemotePredictionAt
    (framework : ComplementarityFramework T) : Prop :=
  framework.EPRAlternativeReadoutRepresentsSelectedPhysicsAt ∧
    framework.eprAlternativeRemotePredictionReadout.SourceFormulaAt
      framework.eprDoubleSlitPreparationReadout

def EPRArrangementCalculation
    (framework : ComplementarityFramework T) : Prop :=
  framework.EPRPairSetup ->
    framework.positionPredictionUsesRigidFrameAt
        framework.eprPositionArrangement framework.selectedRegime ∧
      framework.momentumPredictionUsesConservationAt
          framework.eprMomentumArrangement framework.selectedRegime ∧
      framework.predictionAvailableInAt
          framework.positionQuantity framework.eprPositionArrangement
            framework.selectedRegime ∧
      ¬framework.predictionAvailableInAt
          framework.positionQuantity framework.eprMomentumArrangement
            framework.selectedRegime ∧
      framework.predictionAvailableInAt
          framework.momentumQuantity framework.eprMomentumArrangement
            framework.selectedRegime ∧
      ¬framework.predictionAvailableInAt
          framework.momentumQuantity framework.eprPositionArrangement
            framework.selectedRegime ∧
      framework.positionChoiceRemovesMomentumPredictionBasisAt
          framework.eprPositionArrangement framework.selectedRegime ∧
      framework.momentumChoiceRemovesPositionPredictionBasisAt
          framework.eprMomentumArrangement framework.selectedRegime ∧
      ¬framework.mechanicallyDisturbsAt
          framework.eprPositionArrangement framework.remoteParticle
            framework.selectedRegime ∧
      ¬framework.mechanicallyDisturbsAt
          framework.eprMomentumArrangement framework.remoteParticle
            framework.selectedRegime ∧
        framework.SelectedEPRAlternativeRemotePredictionAt

def EPRArrangementResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.EPRPairSetup ∧
    framework.positionPredictionUsesRigidFrameAt
        framework.eprPositionArrangement framework.selectedRegime ∧
    framework.momentumPredictionUsesConservationAt
        framework.eprMomentumArrangement framework.selectedRegime ∧
    framework.predictionAvailableInAt
        framework.positionQuantity framework.eprPositionArrangement
          framework.selectedRegime ∧
    ¬framework.predictionAvailableInAt
        framework.positionQuantity framework.eprMomentumArrangement
          framework.selectedRegime ∧
    framework.predictionAvailableInAt
        framework.momentumQuantity framework.eprMomentumArrangement
          framework.selectedRegime ∧
    ¬framework.predictionAvailableInAt
        framework.momentumQuantity framework.eprPositionArrangement
          framework.selectedRegime ∧
    framework.positionChoiceRemovesMomentumPredictionBasisAt
        framework.eprPositionArrangement framework.selectedRegime ∧
    framework.momentumChoiceRemovesPositionPredictionBasisAt
        framework.eprMomentumArrangement framework.selectedRegime ∧
    ¬framework.mechanicallyDisturbsAt
        framework.eprPositionArrangement framework.remoteParticle
          framework.selectedRegime ∧
    ¬framework.mechanicallyDisturbsAt
        framework.eprMomentumArrangement framework.remoteParticle
          framework.selectedRegime ∧
      framework.SelectedEPRAlternativeRemotePredictionAt

theorem correlated_pair_exposes_arrangement_relative_prediction_conditions
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.EPRArrangementResult :=
  ⟨setup, calculation setup⟩

theorem
    epr_arrangement_result_retains_alternative_position_and_momentum_values
    (framework : ComplementarityFramework T)
    (result : framework.EPRArrangementResult) :
    (framework.eprAlternativeRemotePredictionReadout
        |>.PositionPredictionFormulaAt
          framework.eprDoubleSlitPreparationReadout) ∧
      (framework.eprAlternativeRemotePredictionReadout
        |>.MomentumPredictionFormulaAt
          framework.eprDoubleSlitPreparationReadout) ∧
        framework.arrangementsMutuallyExclusiveAt
            framework.eprPositionArrangement framework.eprMomentumArrangement
              framework.selectedRegime ∧
          ¬framework.eprAlternativeArrangementsJointlyPerformedAt
            framework.eprPositionArrangement framework.eprMomentumArrangement
              framework.measuredParticle framework.selectedRegime := by
  rcases result with
    ⟨_setup, _positionFrame, _momentumConservation, _positionAvailable,
      _positionUnavailable, _momentumAvailable, _momentumUnavailable,
      _positionRemovesMomentum, _momentumRemovesPosition,
      _noPositionDisturbance, _noMomentumDisturbance,
      representation, source⟩
  exact
    ⟨source.2.1, source.2.2,
      representation.2.2.2.2.1, representation.2.2.2.2.2⟩

/-- The alternative quantity label selects the paper's actual remote position
or transverse momentum, not a simultaneous pair of possessed values. -/
def eprRemoteQuantity
    (framework : ComplementarityFramework T) :
    BohrRemoteQuantityChoice -> T.Quantity
  | .position => framework.positionQuantity
  | .momentum => framework.momentumQuantity

def eprRemoteProcedure
    (framework : ComplementarityFramework T) :
    BohrRemoteQuantityChoice -> T.Arrangement
  | .position => framework.eprPositionArrangement
  | .momentum => framework.eprMomentumArrangement

/-- Bohr supplies operational predictions and mechanical nondisturbance only;
his adapter contains no arrangement-independent reality interpretation. -/
def bohrRemoteObservationContext
    (framework : ComplementarityFramework T) :
    RemotePredictionObservationContext
      BohrRemoteQuantityChoice T.Arrangement T.Regime where
  predictableWithCertainty := fun procedure choice regime =>
    match choice with
    | .position =>
        procedure = framework.eprPositionArrangement ∧
          framework.predictionAvailableInAt
              framework.positionQuantity procedure regime ∧
            (framework.eprAlternativeRemotePredictionReadout
              |>.PositionPredictionFormulaAt
                framework.eprDoubleSlitPreparationReadout) ∧
              framework.eprRemotePositionPredictionRepresentsAt
                framework.eprAlternativeRemotePredictionReadout.predictedRemotePositionValue
                  framework.remoteParticle procedure regime
    | .momentum =>
        procedure = framework.eprMomentumArrangement ∧
          framework.predictionAvailableInAt
              framework.momentumQuantity procedure regime ∧
            (framework.eprAlternativeRemotePredictionReadout
              |>.MomentumPredictionFormulaAt
                framework.eprDoubleSlitPreparationReadout) ∧
              framework.eprRemoteMomentumPredictionRepresentsAt
                framework.eprAlternativeRemotePredictionReadout.predictedRemoteMomentumValue
                  framework.remoteParticle procedure regime
  leavesUndisturbed := fun procedure _ regime =>
    ¬framework.mechanicallyDisturbsAt
      procedure framework.remoteParticle regime

/-- Each local procedure uses its own original correlation, prediction basis,
value formula, and remote readout; it excludes the complementary basis. -/
def EPRAlternativeCorrelationCalculationAt
    (framework : ComplementarityFramework T) :
    BohrRemoteQuantityChoice -> Prop
  | .position =>
      framework.positionDifferenceFixedAt
          framework.measuredParticle framework.remoteParticle
            framework.selectedRegime ∧
        framework.positionPredictionUsesRigidFrameAt
            framework.eprPositionArrangement framework.selectedRegime ∧
          framework.predictionAvailableInAt
              framework.positionQuantity framework.eprPositionArrangement
                framework.selectedRegime ∧
            ¬framework.predictionAvailableInAt
                framework.momentumQuantity framework.eprPositionArrangement
                  framework.selectedRegime ∧
              framework.positionChoiceRemovesMomentumPredictionBasisAt
                  framework.eprPositionArrangement framework.selectedRegime ∧
                (framework.eprAlternativeRemotePredictionReadout
                    |>.PositionPredictionFormulaAt
                      framework.eprDoubleSlitPreparationReadout) ∧
                  framework.eprRemotePositionPredictionRepresentsAt
                    framework.eprAlternativeRemotePredictionReadout.predictedRemotePositionValue
                      framework.remoteParticle framework.eprPositionArrangement
                        framework.selectedRegime
  | .momentum =>
      framework.momentumSumFixedAt
          framework.measuredParticle framework.remoteParticle
            framework.selectedRegime ∧
        framework.momentumPredictionUsesConservationAt
            framework.eprMomentumArrangement framework.selectedRegime ∧
          framework.predictionAvailableInAt
              framework.momentumQuantity framework.eprMomentumArrangement
                framework.selectedRegime ∧
            ¬framework.predictionAvailableInAt
                framework.positionQuantity framework.eprMomentumArrangement
                  framework.selectedRegime ∧
              framework.momentumChoiceRemovesPositionPredictionBasisAt
                  framework.eprMomentumArrangement framework.selectedRegime ∧
                (framework.eprAlternativeRemotePredictionReadout
                    |>.MomentumPredictionFormulaAt
                      framework.eprDoubleSlitPreparationReadout) ∧
                  framework.eprRemoteMomentumPredictionRepresentsAt
                    framework.eprAlternativeRemotePredictionReadout.predictedRemoteMomentumValue
                      framework.remoteParticle framework.eprMomentumArrangement
                        framework.selectedRegime

/-- The p. 699 preparation arrangement, actual distinct particles, and two
alternative later procedures instantiate the exact shared EPR/Bell route. -/
def toRemoteCorrelationPredictionContext
    (framework : ComplementarityFramework T) :
    RemoteCorrelationPredictionContext
      T.Arrangement T.System BohrRemoteQuantityChoice T.Arrangement T.Regime where
  observation := framework.bohrRemoteObservationContext
  selectedExperiment := framework.eprDoubleSlitPreparationArrangement
  selectedLocalSubsystem := framework.measuredParticle
  selectedRemoteSubsystem := framework.remoteParticle
  selectedRegime := framework.selectedRegime
  selectedQuantity := fun _ => True
  procedureFor := framework.eprRemoteProcedure
  experimentPreparedAt := fun experiment regime =>
    experiment = framework.eprDoubleSlitPreparationArrangement ∧
      regime = framework.selectedRegime ∧
        framework.correlatedPairPreparedAt
            framework.measuredParticle framework.remoteParticle regime ∧
          framework.SelectedEPRDoubleSlitPreparationAt
  separatedAfterPreparationAt :=
    fun experiment localSubsystem remoteSubsystem regime =>
      experiment = framework.eprDoubleSlitPreparationArrangement ∧
        localSubsystem = framework.measuredParticle ∧
          remoteSubsystem = framework.remoteParticle ∧
            regime = framework.selectedRegime ∧
              framework.eprParticlesSeparatedAfterPreparationAt
                localSubsystem remoteSubsystem regime
  procedureAvailableAt :=
    fun procedure localSubsystem experiment regime =>
      experiment = framework.eprDoubleSlitPreparationArrangement ∧
        localSubsystem = framework.measuredParticle ∧
          regime = framework.selectedRegime ∧
            framework.freeChoiceBetweenArrangementsAt
                framework.eprPositionArrangement
                  framework.eprMomentumArrangement regime ∧
              (procedure = framework.eprPositionArrangement ∨
                procedure = framework.eprMomentumArrangement)
  remoteCorrelationCalculatedAt :=
    fun procedure localSubsystem choice remoteSubsystem experiment regime =>
      experiment = framework.eprDoubleSlitPreparationArrangement ∧
        localSubsystem = framework.measuredParticle ∧
          remoteSubsystem = framework.remoteParticle ∧
            regime = framework.selectedRegime ∧
              procedure = framework.eprRemoteProcedure choice ∧
                framework.EPRAlternativeCorrelationCalculationAt choice

def bohrRemoteCorrelationModel
    (framework : ComplementarityFramework T) :
    RemoteCorrelationCalculationModel
      T.Arrangement T.System BohrRemoteQuantityChoice T.Arrangement T.Regime :=
  framework.toRemoteCorrelationPredictionContext.selectedModel

theorem bohr_remote_correlation_model_retains_double_slit_semantics
    (framework : ComplementarityFramework T) :
    framework.toRemoteCorrelationPredictionContext
      |>.SelectedRemoteCorrelationSemanticsAt
        framework.bohrRemoteCorrelationModel :=
  rfl

/-- The exact selected setup needs the actual double-slit preparation, two
different separated particles, and both freely selectable later procedures. -/
theorem bohr_double_slit_realizes_selected_remote_correlation_setup
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup) :
    framework.toRemoteCorrelationPredictionContext
      |>.SelectedRemoteCorrelationSetupAt
        framework.bohrRemoteCorrelationModel := by
  let context := framework.toRemoteCorrelationPredictionContext
  have sharedSetup :
      context.SetupAt framework.bohrRemoteCorrelationModel := by
    refine
      ⟨⟨rfl, rfl, setup.1, setup.2.2.2.2.1⟩,
        setup.2.2.2.2.2.1,
        ⟨rfl, rfl, rfl, rfl, setup.2.2.2.2.2.2⟩, ?_⟩
    intro choice _
    cases choice with
    | position =>
        exact
          ⟨rfl, rfl, rfl, setup.2.2.2.1, Or.inl rfl⟩
    | momentum =>
        exact
          ⟨rfl, rfl, rfl, setup.2.2.2.1, Or.inr rfl⟩
  exact
    ⟨framework.bohr_remote_correlation_model_retains_double_slit_semantics,
      sharedSetup, ⟨.position, trivial⟩⟩

/-- Original pp. 699-700: the separated double-slit pair and the alternative
arrangement calculation supply certainty and mechanical nondisturbance. -/
theorem bohr_double_slit_inputs_make_shared_remote_correlation_route_applicable
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.toRemoteCorrelationPredictionContext
      |>.RemoteCorrelationRouteApplicableAt
        framework.bohrRemoteCorrelationModel := by
  let context := framework.toRemoteCorrelationPredictionContext
  rcases calculation setup with
    ⟨positionFrame, momentumConservation, positionAvailable,
      positionUnavailable, momentumAvailable, momentumUnavailable,
      positionRemovesMomentum, momentumRemovesPosition,
      noPositionDisturbance, noMomentumDisturbance,
      representation, source⟩
  have sharedCalculation :
      context.CorrelationCalculationAt
        framework.bohrRemoteCorrelationModel := by
    intro choice _
    cases choice with
    | position =>
        exact
          ⟨rfl, rfl, rfl, rfl, rfl,
            setup.2.1, positionFrame, positionAvailable,
              momentumUnavailable, positionRemovesMomentum,
              source.2.1, representation.2.1⟩
    | momentum =>
        exact
          ⟨rfl, rfl, rfl, rfl, rfl,
            setup.2.2.1, momentumConservation, momentumAvailable,
              positionUnavailable, momentumRemovesPosition,
              source.2.2, representation.2.2.2.1⟩
  have predictionBridge :
      context.PredictionReadoutBridgeAt
        framework.bohrRemoteCorrelationModel := by
    intro _ _ choice _
    cases choice with
    | position =>
        exact ⟨rfl, positionAvailable, source.2.1, representation.2.1⟩
    | momentum =>
        exact
          ⟨rfl, momentumAvailable, source.2.2,
            representation.2.2.2.1⟩
  have nonDisturbanceBridge :
      context.NonDisturbanceBridgeAt
        framework.bohrRemoteCorrelationModel := by
    intro _ choice _
    cases choice with
    | position => exact noPositionDisturbance
    | momentum => exact noMomentumDisturbance
  exact
    context.setup_calculation_and_bridges_make_route_applicable
      (framework.bohr_double_slit_realizes_selected_remote_correlation_setup
        setup)
      sharedCalculation predictionBridge nonDisturbanceBridge

/-- The separated-pair explanation reaches only alternative certainty without
mechanical disturbance, never arrangement-independent remote reality. -/
theorem bohr_double_slit_realizes_structural_remote_correlation_explanation
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.bohrRemoteCorrelationModel
      |>.DirectStructuralRemoteCorrelationPredictionExplanationAt :=
  framework.toRemoteCorrelationPredictionContext
    |>.applicable_route_realizes_structural_remote_correlation_explanation
      (framework
        |>.bohr_double_slit_inputs_make_shared_remote_correlation_route_applicable
          setup calculation)

def bohrRemoteCorrelationDerivationObtains
    (framework : ComplementarityFramework T) :
    BohrRemoteCorrelationDerivation -> Prop
  | .doubleSlitPreparationAlternativePositionMomentumAndMechanicalNondisturbance =>
      framework.EPRPairSetup ∧
        framework.EPRArrangementCalculation ∧
          framework.SelectedEPRDoubleSlitPreparationAt ∧
            framework.SelectedEPRAlternativeRemotePredictionAt

theorem
    double_slit_inputs_realize_source_structural_remote_correlation_explanation
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.bohrRemoteCorrelationModel
      |>.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
        .doubleSlitPreparationAlternativePositionMomentumAndMechanicalNondisturbance
          framework.bohrRemoteCorrelationDerivationObtains := by
  have result :=
    framework.correlated_pair_exposes_arrangement_relative_prediction_conditions
      setup calculation
  rcases result with
    ⟨_setup, _positionFrame, _momentumConservation, _positionAvailable,
      _positionUnavailable, _momentumAvailable, _momentumUnavailable,
      _positionRemovesMomentum, _momentumRemovesPosition,
      _noPositionDisturbance, _noMomentumDisturbance,
      selectedPredictions⟩
  exact
    framework.toRemoteCorrelationPredictionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_remote_correlation_explanation
        .doubleSlitPreparationAlternativePositionMomentumAndMechanicalNondisturbance
          framework.bohrRemoteCorrelationDerivationObtains
            ⟨setup, calculation, setup.2.2.2.2.1, selectedPredictions⟩
            (framework
              |>.bohr_double_slit_inputs_make_shared_remote_correlation_route_applicable
                setup calculation)

theorem bohr_double_slit_realizes_shared_remote_correlation_prediction
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.toRemoteCorrelationPredictionContext
      |>.EstablishedRemoteCorrelationPredictionAt
        framework.bohrRemoteCorrelationModel :=
  framework.toRemoteCorrelationPredictionContext
    |>.applicable_route_establishes_remote_correlation_prediction
      (framework
        |>.bohr_double_slit_inputs_make_shared_remote_correlation_route_applicable
          setup calculation)

theorem bohr_double_slit_exhibits_nonvacuous_shared_remote_correlation
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.bohrRemoteCorrelationModel
      |>.NonvacuousRemoteCorrelationPredictionAt :=
  framework.toRemoteCorrelationPredictionContext
    |>.established_prediction_exhibits_nonvacuous_remote_correlation_prediction
      (framework.bohr_double_slit_realizes_shared_remote_correlation_prediction
        setup calculation)

def toRemoteCorrelationPredictionInterpretation
    (framework : ComplementarityFramework T) :
    RemoteCorrelationPredictionInterpretation
      BohrTheory BohrWorld T.Arrangement T.System BohrRemoteQuantityChoice
        T.Arrangement T.Regime where
  theoryUsesRemoteCorrelationModel := fun theory model =>
    theory = .quantumMechanicalDescription ∧
      model = framework.bohrRemoteCorrelationModel ∧
        framework.EPRPairSetup
  remoteCorrelationModelRepresentsWorld := fun model world =>
    model = framework.bohrRemoteCorrelationModel ∧
      world = .eprDoubleSlitPairExperiment ∧
        framework.EPRPairSetup
  theoryClaim := fun theory model claim =>
    theory = .quantumMechanicalDescription ∧
      model = framework.bohrRemoteCorrelationModel ∧
        (framework.toRemoteCorrelationPredictionContext
          |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .eprDoubleSlitPairExperiment ∧
      model = framework.bohrRemoteCorrelationModel ∧
        (framework.toRemoteCorrelationPredictionContext
          |>.ClaimHoldsAt model claim)

/-- Pair grounding consumes preparation and explicit model interpretation,
not either later prediction, arrangement calculation, or reality criterion. -/
theorem bohr_double_slit_model_inputs_establish_theory_model_grounding
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup) :
    framework.toRemoteCorrelationPredictionContext
      |>.TheoryModelGroundingAt
        framework.toRemoteCorrelationPredictionInterpretation
          .quantumMechanicalDescription .eprDoubleSlitPairExperiment
            framework.bohrRemoteCorrelationModel := by
  apply
    framework.toRemoteCorrelationPredictionContext
      |>.theory_model_inputs_establish_grounding
        framework.toRemoteCorrelationPredictionInterpretation
          .quantumMechanicalDescription .eprDoubleSlitPairExperiment
            framework.bohrRemoteCorrelationModel
  · exact
      framework.bohr_double_slit_realizes_selected_remote_correlation_setup
        setup
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, setup⟩
  · intro _claim conclusion
    exact ⟨rfl, rfl, conclusion⟩
  · intro _claim conclusion
    exact ⟨rfl, rfl, conclusion⟩

theorem bohr_double_slit_establishes_grounded_remote_correlation_prediction
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation) :
    framework.toRemoteCorrelationPredictionContext
      |>.TheoryModelGroundedRemoteCorrelationPredictionAt
        framework.toRemoteCorrelationPredictionInterpretation
          .quantumMechanicalDescription .eprDoubleSlitPairExperiment
            framework.bohrRemoteCorrelationModel :=
  framework.toRemoteCorrelationPredictionContext
    |>.established_prediction_and_grounding_establish_theory_model_grounded_prediction
      framework.toRemoteCorrelationPredictionInterpretation
        (framework.bohr_double_slit_realizes_shared_remote_correlation_prediction
          setup calculation)
        (framework.bohr_double_slit_model_inputs_establish_theory_model_grounding
          setup)

theorem grounded_bohr_remote_correlation_transfers_every_shared_claim
    (framework : ComplementarityFramework T)
    (grounded :
      framework.toRemoteCorrelationPredictionContext
        |>.TheoryModelGroundedRemoteCorrelationPredictionAt
          framework.toRemoteCorrelationPredictionInterpretation
            .quantumMechanicalDescription .eprDoubleSlitPairExperiment
              framework.bohrRemoteCorrelationModel) :
    ∀ claim : RemoteCorrelationPredictionClaim BohrRemoteQuantityChoice,
      (framework.toRemoteCorrelationPredictionContext.toTheoryModelContext
          framework.toRemoteCorrelationPredictionInterpretation
          |>.theoryEntails
            (remoteCorrelationTheoryAt
              BohrTheory.quantumMechanicalDescription
                framework.bohrRemoteCorrelationModel)
            claim ()) ∧
        (framework.toRemoteCorrelationPredictionContext.toTheoryModelContext
          framework.toRemoteCorrelationPredictionInterpretation
          |>.trueIn
            (remoteCorrelationWorldAt
              BohrWorld.eprDoubleSlitPairExperiment
                framework.bohrRemoteCorrelationModel)
            claim ()) :=
  framework.toRemoteCorrelationPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded

def EPRCriterionAssessment
    (framework : ComplementarityFramework T) : Prop :=
  framework.SlitComplementarityResult ->
    framework.EPRArrangementResult ->
      framework.eprRealityCriterionAmbiguousAt framework.selectedRegime ∧
        ¬framework.eprIncompletenessInferenceJustifiedAt
          framework.selectedRegime

def EPRReplyResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.SlitComplementarityResult ∧
    framework.EPRArrangementResult ∧
      (framework.toArrangementContext
        |>.ContextualInfluenceWithoutMechanicalDisturbanceAt
          framework.eprPositionArrangement framework.eprMomentumArrangement
            framework.selectedRegime) ∧
      framework.eprRealityCriterionAmbiguousAt framework.selectedRegime ∧
      ¬framework.eprIncompletenessInferenceJustifiedAt
        framework.selectedRegime

theorem arrangement_change_without_remote_mechanical_disturbance_blocks_epr_inference
    (framework : ComplementarityFramework T)
    (complementarity : framework.SlitComplementarityResult)
    (epr : framework.EPRArrangementResult)
    (assessment : framework.EPRCriterionAssessment) :
    framework.EPRReplyResult := by
  rcases epr with
    ⟨setup, positionFrame, momentumConservation, positionAvailable,
      positionUnavailable, momentumAvailable, momentumUnavailable,
      positionRemovesMomentum, momentumRemovesPosition,
      noPositionDisturbance, noMomentumDisturbance, alternativePredictions⟩
  have contextualInfluence :
      framework.toArrangementContext
        |>.ContextualInfluenceWithoutMechanicalDisturbanceAt
          framework.eprPositionArrangement framework.eprMomentumArrangement
            framework.selectedRegime := by
    refine ⟨noPositionDisturbance, noMomentumDisturbance, ?_⟩
    exact ⟨framework.positionQuantity,
      Or.inl ⟨positionAvailable, positionUnavailable⟩⟩
  have assessed := assessment complementarity
    ⟨setup, positionFrame, momentumConservation, positionAvailable,
      positionUnavailable, momentumAvailable, momentumUnavailable,
      positionRemovesMomentum, momentumRemovesPosition,
      noPositionDisturbance, noMomentumDisturbance, alternativePredictions⟩
  exact
    ⟨complementarity,
      ⟨setup, positionFrame, momentumConservation, positionAvailable,
        positionUnavailable, momentumAvailable, momentumUnavailable,
        positionRemovesMomentum, momentumRemovesPosition,
        noPositionDisturbance, noMomentumDisturbance, alternativePredictions⟩,
      contextualInfluence, assessed⟩

theorem epr_reply_realizes_shared_contextual_influence_without_mechanical_disturbance
    (framework : ComplementarityFramework T)
    (reply : framework.EPRReplyResult) :
    framework.toArrangementContext
      |>.ContextualInfluenceWithoutMechanicalDisturbanceAt
        framework.eprPositionArrangement framework.eprMomentumArrangement
          framework.selectedRegime :=
  reply.2.2.1

theorem epr_reply_separates_mechanical_nondisturbance_from_prediction_condition_preservation
    (framework : ComplementarityFramework T)
    (reply : framework.EPRReplyResult) :
    (¬framework.mechanicallyDisturbsAt
        framework.eprPositionArrangement framework.remoteParticle
          framework.selectedRegime) ∧
      (¬framework.mechanicallyDisturbsAt
        framework.eprMomentumArrangement framework.remoteParticle
          framework.selectedRegime) ∧
        ¬(framework.toArrangementContext
          |>.PredictionConditionsPreservedAcrossAt
            framework.eprPositionArrangement framework.eprMomentumArrangement
              framework.selectedRegime) :=
  contextual_influence_separates_mechanical_and_predictive_nondisturbance
    framework.toArrangementContext framework.eprPositionArrangement
      framework.eprMomentumArrangement framework.selectedRegime
        reply.2.2.1

theorem epr_reply_refutes_mechanical_nondisturbance_as_sufficient_for_prediction_condition_preservation
    (framework : ComplementarityFramework T)
    (reply : framework.EPRReplyResult) :
    ¬(framework.toArrangementContext
      |>.MechanicalNonDisturbanceSufficesForPredictionConditionPreservationAt
        framework.eprPositionArrangement framework.eprMomentumArrangement
          framework.selectedRegime) :=
  contextual_influence_refutes_mechanical_nondisturbance_sufficiency
    framework.toArrangementContext framework.eprPositionArrangement
      framework.eprMomentumArrangement framework.selectedRegime
        reply.2.2.1

/-- Bohr accepts the complete separated-pair remote predictions while denying
EPR's arrangement-independent inference; no common-reality bridge is used. -/
theorem bohr_remote_prediction_and_contextual_reply_remain_logically_distinct
    (framework : ComplementarityFramework T)
    (setup : framework.EPRPairSetup)
    (calculation : framework.EPRArrangementCalculation)
    (complementarity : framework.SlitComplementarityResult)
    (assessment : framework.EPRCriterionAssessment) :
    (framework.bohrRemoteCorrelationModel
        |>.NonvacuousRemoteCorrelationPredictionAt) ∧
      (framework.toArrangementContext
        |>.ContextualInfluenceWithoutMechanicalDisturbanceAt
          framework.eprPositionArrangement framework.eprMomentumArrangement
            framework.selectedRegime) ∧
        ¬(framework.toArrangementContext
          |>.PredictionConditionsPreservedAcrossAt
            framework.eprPositionArrangement framework.eprMomentumArrangement
              framework.selectedRegime) ∧
          ¬framework.eprIncompletenessInferenceJustifiedAt
            framework.selectedRegime := by
  have epr :=
    framework.correlated_pair_exposes_arrangement_relative_prediction_conditions
      setup calculation
  have reply :=
    framework.arrangement_change_without_remote_mechanical_disturbance_blocks_epr_inference
      complementarity epr assessment
  have changedConditions :=
    framework.epr_reply_separates_mechanical_nondisturbance_from_prediction_condition_preservation
      reply
  exact
    ⟨framework.bohr_double_slit_exhibits_nonvacuous_shared_remote_correlation
        setup calculation,
      reply.2.2.1, changedConditions.2.2, reply.2.2.2.2⟩

/-! ## Time-energy extension, pp. 700-701. -/

def TimeEnergySetup
    (framework : ComplementarityFramework T) : Prop :=
  framework.clockMechanismRequiredAt
      framework.clockMechanism framework.clockTimeArrangement
        framework.selectedRegime ∧
    framework.timePrecisionRequiresMovingPartsAt
      framework.clockTimeArrangement framework.selectedRegime

def TimeEnergyCalculation
    (framework : ComplementarityFramework T) : Prop :=
  framework.TimeEnergySetup ->
    framework.energyExchangeUncontrolledAt
        framework.measuredParticle framework.clockMechanism
          framework.clockTimeArrangement framework.selectedRegime ∧
      framework.timeEnergyArrangementsComplementaryAt
        framework.clockTimeArrangement framework.energyTransferArrangement
          framework.selectedRegime ∧
      framework.quantityMeaningfulInAt
        framework.timeQuantity framework.clockTimeArrangement
          framework.selectedRegime ∧
      framework.quantityMeaningfulInAt
        framework.energyQuantity framework.energyTransferArrangement
          framework.selectedRegime

def TimeEnergyResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.TimeEnergySetup ∧
    framework.energyExchangeUncontrolledAt
        framework.measuredParticle framework.clockMechanism
          framework.clockTimeArrangement framework.selectedRegime ∧
    framework.timeEnergyArrangementsComplementaryAt
      framework.clockTimeArrangement framework.energyTransferArrangement
        framework.selectedRegime ∧
    framework.quantityMeaningfulInAt
      framework.timeQuantity framework.clockTimeArrangement
        framework.selectedRegime ∧
    framework.quantityMeaningfulInAt
      framework.energyQuantity framework.energyTransferArrangement
        framework.selectedRegime

theorem moving_clock_analysis_extends_complementarity_to_time_and_energy
    (framework : ComplementarityFramework T)
    (setup : framework.TimeEnergySetup)
    (calculation : framework.TimeEnergyCalculation) :
    framework.TimeEnergyResult :=
  ⟨setup, calculation setup⟩

/-! ## Classical apparatus and the movable object-instrument cut, pp. 701-702. -/

def ClassicalDescriptionSetup
    (framework : ComplementarityFramework T) : Prop :=
  framework.apparatusDescribedClassicallyAt
      framework.diaphragm framework.fixedDiaphragmArrangement
        framework.selectedRegime ∧
    framework.apparatusDescribedClassicallyAt
      framework.clockMechanism framework.clockTimeArrangement
        framework.selectedRegime ∧
    framework.objectInstrumentDistinctionRequiredAt
      framework.measuredParticle framework.diaphragm
        framework.fixedDiaphragmArrangement framework.selectedRegime

def ClassicalDescriptionAssessment
    (framework : ComplementarityFramework T) : Prop :=
  framework.TimeEnergyResult ->
    framework.ClassicalDescriptionSetup ->
      framework.cutPlacementFlexibleWithinEquivalentRegionAt
          framework.fixedDiaphragmArrangement framework.selectedRegime ∧
        framework.symbolsInterpretableForClassicalArrangementAt
          framework.quantumDescription framework.fixedDiaphragmArrangement
            framework.selectedRegime ∧
        framework.relativityAnalogyProposedAt framework.selectedRegime ∧
        framework.furtherMathematicalTreatmentDeferredAt
          framework.selectedRegime

def ClassicalDescriptionResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.TimeEnergyResult ∧
    framework.ClassicalDescriptionSetup ∧
    framework.cutPlacementFlexibleWithinEquivalentRegionAt
        framework.fixedDiaphragmArrangement framework.selectedRegime ∧
    framework.symbolsInterpretableForClassicalArrangementAt
      framework.quantumDescription framework.fixedDiaphragmArrangement
        framework.selectedRegime ∧
    framework.relativityAnalogyProposedAt framework.selectedRegime ∧
    framework.furtherMathematicalTreatmentDeferredAt
      framework.selectedRegime

theorem classical_apparatus_description_retains_flexible_cut_and_scope
    (framework : ComplementarityFramework T)
    (timeEnergy : framework.TimeEnergyResult)
    (setup : framework.ClassicalDescriptionSetup)
    (assessment : framework.ClassicalDescriptionAssessment) :
    framework.ClassicalDescriptionResult :=
  ⟨timeEnergy, setup, assessment timeEnergy setup⟩

/-! ## Scoped completeness conclusion, pp. 700-701. -/

/--
The universal arrangement-relative representation calculation. This is the
coverage part of contextual completeness; the classical-description route
supplies its separate meaningful-scope witness.
-/
def ContextualRepresentationCalculation
    (framework : ComplementarityFramework T) : Prop :=
  ∀ quantity arrangement,
    framework.quantityMeaningfulInAt
        quantity arrangement framework.selectedRegime ->
      framework.descriptionRepresentsInAt
        framework.quantumDescription quantity arrangement
          framework.selectedRegime

theorem classical_description_supplies_meaningful_scope_witness
    (framework : ComplementarityFramework T)
    (classicalDescription : framework.ClassicalDescriptionResult) :
    framework.toArrangementContext.MeaningfulScopeInhabitedAt
      framework.selectedRegime :=
  ⟨framework.timeQuantity, framework.clockTimeArrangement,
    classicalDescription.1.2.2.2.1⟩

theorem contextual_representation_calculation_realizes_shared_completeness
    (framework : ComplementarityFramework T)
    (classicalDescription : framework.ClassicalDescriptionResult)
    (calculation : framework.ContextualRepresentationCalculation) :
    framework.toArrangementContext.ContextuallyCompleteAt
      framework.quantumDescription framework.selectedRegime := by
  exact
    ⟨framework.classical_description_supplies_meaningful_scope_witness
        classicalDescription,
      calculation⟩

def CompletenessAssessment
    (framework : ComplementarityFramework T) : Prop :=
  framework.ClassicalDescriptionResult ->
    framework.EPRReplyResult ->
      framework.toArrangementContext.ContextuallyCompleteAt
          framework.quantumDescription framework.selectedRegime ->
      framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
          framework.quantumDescription framework.selectedRegime ->
        framework.quantumDescriptionCompleteWithinScopeAt
          framework.quantumDescription framework.selectedRegime

def ScopedCompletenessResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.ClassicalDescriptionResult ∧
    framework.EPRReplyResult ∧
    framework.toArrangementContext.ContextuallyCompleteAt
        framework.quantumDescription framework.selectedRegime ∧
    framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        framework.quantumDescription framework.selectedRegime ∧
    framework.quantumDescriptionCompleteWithinScopeAt
      framework.quantumDescription framework.selectedRegime

theorem contextual_completeness_and_assessment_establish_scoped_completeness
    (framework : ComplementarityFramework T)
    (classicalDescription : framework.ClassicalDescriptionResult)
    (reply : framework.EPRReplyResult)
    (contextual :
      framework.toArrangementContext.ContextuallyCompleteAt
        framework.quantumDescription framework.selectedRegime)
    (usesAll :
      framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        framework.quantumDescription framework.selectedRegime)
    (assessment : framework.CompletenessAssessment) :
    framework.ScopedCompletenessResult :=
  ⟨classicalDescription, reply, contextual, usesAll,
    assessment classicalDescription reply contextual usesAll⟩

theorem arrangement_relative_representation_establishes_scoped_completeness
    (framework : ComplementarityFramework T)
    (classicalDescription : framework.ClassicalDescriptionResult)
    (reply : framework.EPRReplyResult)
    (representation : framework.ContextualRepresentationCalculation)
    (usesAll :
      framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        framework.quantumDescription framework.selectedRegime)
    (assessment : framework.CompletenessAssessment) :
    framework.ScopedCompletenessResult := by
  have complete :=
    framework.contextual_representation_calculation_realizes_shared_completeness
      classicalDescription representation
  exact
    framework.contextual_completeness_and_assessment_establish_scoped_completeness
      classicalDescription reply complete usesAll assessment

def CompletePaperResult
    (framework : ComplementarityFramework T) : Prop :=
  framework.FixedDiaphragmResult ∧
    framework.RecoilControlledResult ∧
      framework.SlitComplementarityResult ∧
        framework.EPRReplyResult ∧
          framework.TimeEnergyResult ∧
            framework.ClassicalDescriptionResult ∧
              framework.ScopedCompletenessResult

theorem independent_routes_establish_complete_bohr_1935_result
    (framework : ComplementarityFramework T)
    (position : framework.FixedDiaphragmResult)
    (momentum : framework.RecoilControlledResult)
    (complementarity : framework.SlitComplementarityResult)
    (reply : framework.EPRReplyResult)
    (timeEnergy : framework.TimeEnergyResult)
    (classicalDescription : framework.ClassicalDescriptionResult)
    (completeness : framework.ScopedCompletenessResult) :
    framework.CompletePaperResult :=
  ⟨position, momentum, complementarity, reply, timeEnergy,
    classicalDescription, completeness⟩

/-! ## Original fixed-slit operational measurement, p. 697. -/

/-- Bohr's incident plane wave, local slit passage, photographic spot, slit
width, and diaphragm recoil select an apparatus-level measurement instance.
The EPR particle does not occur in this local-interaction adapter. -/
def toOperationalErrorDisturbanceContext
    (framework : ComplementarityFramework T) :
    OperationalErrorDisturbanceContext
      T.Description T.System T.State T.Preparation T.Intervention
        T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
          T.Regime where
  selectedDescription := framework.quantumDescription
  selectedSystem := framework.measuredParticle
  selectedPreparedState := framework.incidentPlaneWaveState
  selectedInteractionInputState := framework.incidentPlaneWaveState
  selectedPostState := framework.postSlitState
  selectedPreparation := framework.incidentPlaneWavePreparation
  selectedIntervention := framework.slitPassageIntervention
  selectedProcedure := framework.fixedDiaphragmArrangement
  selectedApparatus := framework.diaphragm
  selectedMeasuredObservable := framework.positionQuantity
  selectedDisturbedObservable := framework.momentumQuantity
  selectedRecord := framework.photographicSpotRecord
  selectedError :=
    framework.slitDiffractionFormulaReadout.positionUncertaintyValue
  selectedDisturbance :=
    framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue
  selectedBound := framework.slitDiffractionFormulaReadout.planckActionValue
  selectedRegime := framework.selectedRegime
  validity := { validAt := framework.quantumDescriptionValidAt }
  preparesAt := framework.preparesIncidentPlaneWaveAt
  preparationSuppliesInteractionInputAt :=
    fun preparation system preparedState interactionInputState regime =>
      preparation = framework.incidentPlaneWavePreparation ∧
        system = framework.measuredParticle ∧
          preparedState = framework.incidentPlaneWaveState ∧
            interactionInputState = framework.incidentPlaneWaveState ∧
              regime = framework.selectedRegime ∧
                framework.preparesIncidentPlaneWaveAt
                  framework.incidentPlaneWavePreparation
                    framework.measuredParticle framework.incidentPlaneWaveState
                      framework.selectedRegime
  performsAt := framework.slitPassageRecordedAt
  measuredObservableSelectedAt := fun observable system regime =>
    observable = framework.positionQuantity ∧
      system = framework.measuredParticle ∧
        regime = framework.selectedRegime ∧
          framework.quantityMeaningfulInAt
            framework.positionQuantity framework.fixedDiaphragmArrangement
              framework.selectedRegime
  disturbedObservableSelectedAt := fun observable system regime =>
    observable = framework.momentumQuantity ∧
      system = framework.measuredParticle ∧
        regime = framework.selectedRegime ∧
          framework.momentumExchangeUncontrolledAt
            framework.measuredParticle framework.diaphragm
              framework.fixedDiaphragmArrangement framework.selectedRegime
  errorRepresentsOutputDeviationAt :=
    fun error observable procedure apparatus state regime =>
      error =
          framework.slitDiffractionFormulaReadout.positionUncertaintyValue ∧
        observable = framework.positionQuantity ∧
          procedure = framework.fixedDiaphragmArrangement ∧
            apparatus = framework.diaphragm ∧
              state = framework.incidentPlaneWaveState ∧
                regime = framework.selectedRegime ∧
                  framework.slitPositionWidthRepresentsAt
                      framework.slitDiffractionFormulaReadout.slitWidthValue
                        framework.measuredParticle framework.diaphragm
                          framework.fixedDiaphragmArrangement
                            framework.selectedRegime ∧
                    framework.slitDiffractionFormulaReadout.SlitWidthRepresentsPositionUncertaintyAt
  disturbanceRepresentsObservableChangeAt :=
    fun disturbance observable intervention state regime =>
      disturbance =
          framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue ∧
        observable = framework.momentumQuantity ∧
          intervention = framework.slitPassageIntervention ∧
            state = framework.incidentPlaneWaveState ∧
              regime = framework.selectedRegime ∧
                framework.transverseMomentumUncertaintyRepresentsAt
                    framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue
                      framework.momentumQuantity framework.measuredParticle
                        framework.fixedDiaphragmArrangement
                          framework.selectedRegime ∧
                  framework.diaphragmMomentumExchangeRepresentsAt
                      framework.slitDiffractionFormulaReadout.exchangedMomentumUncertaintyValue
                        framework.measuredParticle framework.diaphragm
                          framework.fixedDiaphragmArrangement
                            framework.selectedRegime ∧
                    framework.slitDiffractionFormulaReadout.TransverseMomentumExchangeRelationAt
  operationalTradeoffCalculatedAt :=
    fun error disturbance bound procedure apparatus system state regime =>
      error =
          framework.slitDiffractionFormulaReadout.positionUncertaintyValue ∧
        disturbance =
            framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue ∧
          bound = framework.slitDiffractionFormulaReadout.planckActionValue ∧
            procedure = framework.fixedDiaphragmArrangement ∧
              apparatus = framework.diaphragm ∧
                system = framework.measuredParticle ∧
                  state = framework.incidentPlaneWaveState ∧
                    regime = framework.selectedRegime ∧
                      framework.slitDiffractionFormulaReadout.SourceFormulaAt ∧
                        framework.SlitFormulaReadoutRepresentsSelectedPhysicsAt ∧
                          framework.momentumExchangeUncontrolledAt
                            framework.measuredParticle framework.diaphragm
                              framework.fixedDiaphragmArrangement
                                framework.selectedRegime
  operationalScopeRetainedAt :=
    fun procedure apparatus system regime =>
      procedure = framework.fixedDiaphragmArrangement ∧
        apparatus = framework.diaphragm ∧
          system = framework.measuredParticle ∧
            regime = framework.selectedRegime ∧
              framework.diaphragmRigidlyFixedToSupportAt
                  framework.diaphragm framework.commonSupport
                    framework.fixedDiaphragmArrangement
                      framework.selectedRegime ∧
                framework.momentumExchangeUncontrolledAt
                    framework.measuredParticle framework.diaphragm
                      framework.fixedDiaphragmArrangement
                        framework.selectedRegime ∧
                  framework.interferencePatternPredictedAt
                      framework.measuredParticle
                        framework.fixedDiaphragmArrangement
                          framework.selectedRegime ∧
                    framework.slitDiffractionFormulaReadout.PlanckScaleProductOfOrderAt
  identifiedWithPreparedStateDispersionAt :=
    fun error disturbance state regime =>
      error =
          framework.slitDiffractionFormulaReadout.positionUncertaintyValue ∧
        disturbance =
            framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue ∧
          state = framework.incidentPlaneWaveState ∧
            regime = framework.selectedRegime ∧
              framework.slitTradeoffIdentifiedWithPreparedStateDispersionAt
                framework.slitDiffractionFormulaReadout.positionUncertaintyValue
                  framework.slitDiffractionFormulaReadout.transverseMomentumUncertaintyValue
                  framework.incidentPlaneWaveState framework.selectedRegime

def sharedOperationalErrorDisturbanceModel
    (framework : ComplementarityFramework T) :
    OperationalErrorDisturbanceModel
      T.Description T.System T.State T.Preparation T.Intervention
        T.Arrangement T.Apparatus T.Quantity T.Record Real Real Real
          T.Regime :=
  framework.toOperationalErrorDisturbanceContext.selectedModel

theorem operational_error_disturbance_model_retains_bohr_slit_semantics
    (framework : ComplementarityFramework T) :
    framework.toOperationalErrorDisturbanceContext
      |>.SelectedOperationalErrorDisturbanceSemanticsAt
        framework.sharedOperationalErrorDisturbanceModel :=
  rfl

theorem fixed_slit_preparation_supplies_interaction_input
    (framework : ComplementarityFramework T)
    (preparation : framework.FixedSlitOperationalPreparationAt) :
    framework.toOperationalErrorDisturbanceContext
      |>.preparationSuppliesInteractionInputAt
        framework.incidentPlaneWavePreparation framework.measuredParticle
          framework.incidentPlaneWaveState framework.incidentPlaneWaveState
            framework.selectedRegime :=
  ⟨rfl, rfl, rfl, rfl, rfl, preparation.2.1⟩

def toOperationalErrorDisturbanceInterpretation
    (framework : ComplementarityFramework T) :
    OperationalErrorDisturbanceInterpretation
      BohrTheory BohrWorld T.Description T.System T.State T.Preparation
        T.Intervention T.Arrangement T.Apparatus T.Quantity T.Record
          Real Real Real T.Regime where
  theoryUsesOperationalErrorDisturbanceModel := fun theory model =>
    framework.theoryUsesSharedOperationalErrorDisturbanceModelAt theory model
  operationalErrorDisturbanceModelRepresentsWorld := fun model world =>
    framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
      model world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
      theory model claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
      world model claim

theorem fixed_slit_source_inputs_realize_selected_measurement_setup
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt) :
    framework.FixedSlitMeasurementSetupAt := by
  have fixed :=
    framework.fixed_diaphragm_establishes_position_prediction_scope
      setup calculation
  exact ⟨preparation, fixed.2.1, fixed.2.2.2.2.1⟩

/-- The shared tradeoff is realized from Bohr's fixed-support source
calculation, incident-wave preparation, recorded slit passage, and explicit
apparatus-versus-state-dispersion distinction. -/
theorem fixed_slit_source_inputs_make_shared_operational_route_applicable
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.OperationalErrorDisturbanceRouteApplicableAt
        framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.fixed_slit_preparation_supplies_interaction_input preparation
  have fixed :=
    framework.fixed_diaphragm_establishes_position_prediction_scope
      setup calculation
  rcases fixed with
    ⟨fixedSetup, meaningfulPosition, _positionPrediction,
      _noMomentumPrediction, uncontrolled, interference, selectedFormula⟩
  rcases selectedFormula with ⟨representation, source⟩
  rcases representation with
    ⟨slitWidth, wavelength, incidentMomentum, transverseMomentum,
      diaphragmExchange, planckAction⟩
  rcases source with ⟨domain, widthIdentity, deBroglie,
    momentumExchange, planckProduct⟩
  rcases preparation with ⟨valid, prepared, performed⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.setup_calculation_and_scope_make_route_applicable
  · exact
      framework.operational_error_disturbance_model_retains_bohr_slit_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, meaningfulPosition⟩,
        ⟨rfl, rfl, rfl, uncontrolled⟩⟩
  · intro _measurementSetup
    exact
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, slitWidth, widthIdentity⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, transverseMomentum,
            diaphragmExchange, momentumExchange⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨domain, widthIdentity, deBroglie, momentumExchange,
            planckProduct⟩,
          ⟨slitWidth, wavelength, incidentMomentum, transverseMomentum,
            diaphragmExchange, planckAction⟩,
          uncontrolled⟩⟩
  · intro _tradeoffResult
    refine
      ⟨⟨rfl, rfl, rfl, rfl, fixedSetup.1, uncontrolled,
          interference, planckProduct⟩, ?_⟩
    intro identification
    exact role identification.2.2.2.2

/-- Exact source-level hypotheses behind Bohr's local slit argument; the EPR
inference and the movable-diaphragm branch are deliberately absent. -/
def bohrSlitOperationalDerivationObtains
    (framework : ComplementarityFramework T) :
    BohrSlitOperationalDerivation -> Prop
  | .fixedDiaphragmDeBroglieDiffractionLocalRecoilAndQualitativePlanckProduct =>
      framework.FixedDiaphragmSetup ∧
        framework.FixedDiaphragmCalculation ∧
          framework.FixedSlitOperationalPreparationAt ∧
            framework.SlitOperationalRoleAssessment ∧
              framework.SelectedSlitDiffractionFormulaAt

theorem
    fixed_slit_source_inputs_realize_structural_operational_tradeoff_explanation
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.RouteStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_realizes_structural_operational_tradeoff_explanation
      (framework.fixed_slit_source_inputs_make_shared_operational_route_applicable
        setup calculation preparation role)

theorem
    fixed_slit_source_inputs_realize_source_structural_operational_tradeoff_explanation
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.SourceStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel
          .fixedDiaphragmDeBroglieDiffractionLocalRecoilAndQualitativePlanckProduct
            framework.bohrSlitOperationalDerivationObtains := by
  have selectedFormula :=
    framework.fixed_diaphragm_retains_printed_slit_planck_product
      setup calculation
  exact
    framework.toOperationalErrorDisturbanceContext
      |>.source_derivation_and_applicable_route_realize_structural_operational_tradeoff_explanation
        .fixedDiaphragmDeBroglieDiffractionLocalRecoilAndQualitativePlanckProduct
          framework.bohrSlitOperationalDerivationObtains
            ⟨setup, calculation, preparation, role, selectedFormula⟩
              (framework.fixed_slit_source_inputs_make_shared_operational_route_applicable
                setup calculation preparation role)

theorem fixed_slit_realizes_shared_operational_error_disturbance
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.EstablishedOperationalErrorDisturbanceAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_establishes_operational_error_disturbance
      (framework.fixed_slit_source_inputs_make_shared_operational_route_applicable
        setup calculation preparation role)

theorem fixed_slit_realizes_nonvacuous_shared_operational_route
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment) :
    framework.sharedOperationalErrorDisturbanceModel
      |>.NonvacuousOperationalErrorDisturbanceAt :=
  framework.toOperationalErrorDisturbanceContext
    |>.established_result_exhibits_nonvacuous_operational_route
      (framework.fixed_slit_realizes_shared_operational_error_disturbance
        setup calculation preparation role)

/-- A genuine local diaphragm momentum exchange is compatible with Bohr's
explicit denial of mechanical disturbance for either distant EPR choice. -/
theorem
    fixed_slit_local_exchange_preserves_epr_remote_mechanical_nondisturbance
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment)
    (epr : framework.EPRArrangementResult) :
    (framework.sharedOperationalErrorDisturbanceModel
        |>.NonvacuousOperationalErrorDisturbanceAt) ∧
      framework.slitDiffractionFormulaReadout.TransverseMomentumExchangeRelationAt ∧
        framework.momentumExchangeUncontrolledAt
            framework.measuredParticle framework.diaphragm
              framework.fixedDiaphragmArrangement framework.selectedRegime ∧
          ¬framework.mechanicallyDisturbsAt
              framework.eprPositionArrangement framework.remoteParticle
                framework.selectedRegime ∧
            ¬framework.mechanicallyDisturbsAt
              framework.eprMomentumArrangement framework.remoteParticle
                framework.selectedRegime := by
  have fixed :=
    framework.fixed_diaphragm_establishes_position_prediction_scope
      setup calculation
  rcases epr with
    ⟨_pairSetup, _positionFrame, _momentumConservation, _positionPrediction,
      _positionUnavailable, _momentumPrediction, _momentumUnavailable,
      _positionRemovesMomentum, _momentumRemovesPosition,
      noPositionDisturbance, noMomentumDisturbance, _alternativePredictions⟩
  exact
    ⟨framework.fixed_slit_realizes_nonvacuous_shared_operational_route
        setup calculation preparation role,
      fixed.2.2.2.2.2.2.2.2.2.2.1,
      fixed.2.2.2.2.1,
      noPositionDisturbance, noMomentumDisturbance⟩

/-- The neutral philosophical claim concerns an actual state-changing local
measurement; neither alternative later EPR arrangement mechanically disturbs
the distant particle prepared by the independent double-slit construction. -/
theorem
    local_measurement_disturbance_and_epr_remote_nondisturbance_are_distinct
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment)
    (stateChange : framework.SlitDiffractionStateChangeCalculation)
    (epr : framework.EPRArrangementResult) :
    framework.toSlitStateChangeMeasurementContext.DisturbsAt
        framework.fixedDiaphragmArrangement framework.measuredParticle
          framework.selectedRegime ∧
      framework.eprDoubleSlitPreparationReadout.SourceFormulaAt ∧
        (framework.sharedOperationalErrorDisturbanceModel
            |>.NonvacuousOperationalErrorDisturbanceAt) ∧
          ¬framework.mechanicallyDisturbsAt
              framework.eprPositionArrangement framework.remoteParticle
                framework.selectedRegime ∧
            ¬framework.mechanicallyDisturbsAt
              framework.eprMomentumArrangement framework.remoteParticle
                framework.selectedRegime := by
  have slitFormula :=
    framework.fixed_diaphragm_retains_printed_slit_planck_product
      setup calculation
  have localAndRemote :=
    framework.fixed_slit_local_exchange_preserves_epr_remote_mechanical_nondisturbance
      setup calculation preparation role epr
  exact
    ⟨framework.fixed_slit_diffraction_realizes_local_measurement_disturbance
        preparation slitFormula stateChange,
      (framework.epr_pair_setup_retains_original_double_slit_and_momentum_balance
        epr.1).1,
      localAndRemote.1,
      localAndRemote.2.2.2.1,
      localAndRemote.2.2.2.2⟩

/-- The two separately earned technical frameworks coexist: fixed-slit
disturbance is local, while each counterfactual EPR prediction leaves its
distant particle mechanically undisturbed and does not join both procedures. -/
theorem local_disturbance_and_counterfactual_remote_prediction_are_compatible
    (framework : ComplementarityFramework T)
    (fixedSetup : framework.FixedDiaphragmSetup)
    (fixedCalculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment)
    (stateChange : framework.SlitDiffractionStateChangeCalculation)
    (eprSetup : framework.EPRPairSetup)
    (eprCalculation : framework.EPRArrangementCalculation) :
    framework.toSlitStateChangeMeasurementContext.DisturbsAt
        framework.fixedDiaphragmArrangement framework.measuredParticle
          framework.selectedRegime ∧
      (framework.sharedOperationalErrorDisturbanceModel
          |>.NonvacuousOperationalErrorDisturbanceAt) ∧
        (framework.bohrRemoteCorrelationModel
          |>.NonvacuousRemoteCorrelationPredictionAt) ∧
          ¬framework.eprAlternativeArrangementsJointlyPerformedAt
              framework.eprPositionArrangement framework.eprMomentumArrangement
                framework.measuredParticle framework.selectedRegime ∧
            ¬framework.mechanicallyDisturbsAt
                framework.eprPositionArrangement framework.remoteParticle
                  framework.selectedRegime ∧
              ¬framework.mechanicallyDisturbsAt
                framework.eprMomentumArrangement framework.remoteParticle
                  framework.selectedRegime := by
  have epr :=
    framework.correlated_pair_exposes_arrangement_relative_prediction_conditions
      eprSetup eprCalculation
  have compatible :=
    framework.local_measurement_disturbance_and_epr_remote_nondisturbance_are_distinct
      fixedSetup fixedCalculation preparation role stateChange epr
  have alternatives :=
    framework.epr_arrangement_result_retains_alternative_position_and_momentum_values
      epr
  exact
    ⟨compatible.1, compatible.2.2.1,
      framework.bohr_double_slit_exhibits_nonvacuous_shared_remote_correlation
        eprSetup eprCalculation,
      alternatives.2.2.2,
      compatible.2.2.2.1, compatible.2.2.2.2⟩

/-- Theory/model/world grounding consumes the actual prepared slit run and
explicit interpretation bridges, not the diffraction tradeoff itself. -/
theorem fixed_slit_model_inputs_establish_theory_model_grounding
    (framework : ComplementarityFramework T)
    (measurementSetup : framework.FixedSlitMeasurementSetupAt)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .quantumMechanicalDescription
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .fixedDiaphragmParticleExperiment)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .quantumMechanicalDescription
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .fixedDiaphragmParticleExperiment
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundingAt
        framework.toOperationalErrorDisturbanceInterpretation
          .quantumMechanicalDescription .fixedDiaphragmParticleExperiment
            framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.fixed_slit_preparation_supplies_interaction_input
      measurementSetup.1
  rcases measurementSetup with
    ⟨⟨valid, prepared, performed⟩, positionMeaning, localExchange⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.theory_model_inputs_establish_grounding
      framework.toOperationalErrorDisturbanceInterpretation
  · exact
      framework.operational_error_disturbance_model_retains_bohr_slit_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, positionMeaning⟩,
        ⟨rfl, rfl, rfl, localExchange⟩⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem fixed_slit_source_inputs_establish_grounded_operational_error_disturbance
    (framework : ComplementarityFramework T)
    (setup : framework.FixedDiaphragmSetup)
    (calculation : framework.FixedDiaphragmCalculation)
    (preparation : framework.FixedSlitOperationalPreparationAt)
    (role : framework.SlitOperationalRoleAssessment)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .quantumMechanicalDescription
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .fixedDiaphragmParticleExperiment)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .quantumMechanicalDescription
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .fixedDiaphragmParticleExperiment
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundedOperationalErrorDisturbanceAt
        framework.toOperationalErrorDisturbanceInterpretation
          .quantumMechanicalDescription .fixedDiaphragmParticleExperiment
            framework.sharedOperationalErrorDisturbanceModel := by
  apply framework.toOperationalErrorDisturbanceContext
    |>.established_result_and_grounding_establish_grounded_result
      framework.toOperationalErrorDisturbanceInterpretation
  · exact framework.fixed_slit_realizes_shared_operational_error_disturbance
      setup calculation preparation role
  · exact framework.fixed_slit_model_inputs_establish_theory_model_grounding
      (framework.fixed_slit_source_inputs_realize_selected_measurement_setup
        setup calculation preparation)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_bohr_fixed_slit_transfers_every_shared_claim
    (framework : ComplementarityFramework T)
    (grounded :
      framework.toOperationalErrorDisturbanceContext
        |>.TheoryModelGroundedOperationalErrorDisturbanceAt
          framework.toOperationalErrorDisturbanceInterpretation
            .quantumMechanicalDescription .fixedDiaphragmParticleExperiment
              framework.sharedOperationalErrorDisturbanceModel) :
    ∀ claim,
      (framework.toOperationalErrorDisturbanceContext
        |>.toTheoryModelContext
          framework.toOperationalErrorDisturbanceInterpretation).theoryEntails
            (OperationalErrorDisturbanceContext.measurementTheoryAt
              BohrTheory.quantumMechanicalDescription
                framework.sharedOperationalErrorDisturbanceModel)
            claim () ∧
        (framework.toOperationalErrorDisturbanceContext
          |>.toTheoryModelContext
            framework.toOperationalErrorDisturbanceInterpretation).trueIn
              (OperationalErrorDisturbanceContext.measurementWorldAt
                BohrWorld.fixedDiaphragmParticleExperiment
                  framework.sharedOperationalErrorDisturbanceModel)
              claim () :=
  framework.toOperationalErrorDisturbanceContext
    |>.grounded_result_transfers_all_claims_to_theory_and_world
      framework.toOperationalErrorDisturbanceInterpretation grounded

namespace Countermodels

structure ReducedDiaphragmArrangementReadout where
  positionResolutionValue : Nat
  recoilMomentumResolutionValue : Nat
  completedRecoilMeasurementCount : Nat

def ReducedDiaphragmArrangementReadout.HasFixedPositionArrangement
    (readout : ReducedDiaphragmArrangementReadout) : Prop :=
  readout.positionResolutionValue = 0

def ReducedDiaphragmArrangementReadout.HasRecoilControlledArrangement
    (readout : ReducedDiaphragmArrangementReadout) : Prop :=
  0 < readout.completedRecoilMeasurementCount ∧
    readout.recoilMomentumResolutionValue = 0

def fixedDiaphragmWithoutRecoilMeasurement :
    ReducedDiaphragmArrangementReadout where
  positionResolutionValue := 0
  recoilMomentumResolutionValue := 1
  completedRecoilMeasurementCount := 0

theorem fixed_position_arrangement_does_not_supply_recoil_route :
    fixedDiaphragmWithoutRecoilMeasurement.HasFixedPositionArrangement ∧
      ¬fixedDiaphragmWithoutRecoilMeasurement.HasRecoilControlledArrangement := by
  exact ⟨rfl, fun controlled => Nat.not_lt_zero 0 controlled.1⟩

structure ReducedContextualEPRReadout where
  firstPredictionConditionValue : Nat
  secondPredictionConditionValue : Nat
  localArrangementSwitchCount : Nat
  positionRemoteMechanicalImpulseValue : Nat
  momentumRemoteMechanicalImpulseValue : Nat

def ReducedContextualEPRReadout.HasChangedPredictionConditions
    (readout : ReducedContextualEPRReadout) : Prop :=
  0 < readout.localArrangementSwitchCount ∧
    readout.firstPredictionConditionValue ≠
      readout.secondPredictionConditionValue

def ReducedContextualEPRReadout.HasRemoteMechanicalDisturbance
    (readout : ReducedContextualEPRReadout) : Prop :=
  readout.positionRemoteMechanicalImpulseValue ≠ 0 ∨
    readout.momentumRemoteMechanicalImpulseValue ≠ 0

def changedPredictionConditionsWithoutRemoteImpulse :
    ReducedContextualEPRReadout where
  firstPredictionConditionValue := 0
  secondPredictionConditionValue := 1
  localArrangementSwitchCount := 1
  positionRemoteMechanicalImpulseValue := 0
  momentumRemoteMechanicalImpulseValue := 0

theorem contextual_influence_does_not_assert_remote_mechanical_disturbance :
    changedPredictionConditionsWithoutRemoteImpulse.HasChangedPredictionConditions ∧
      ¬changedPredictionConditionsWithoutRemoteImpulse.HasRemoteMechanicalDisturbance := by
  refine ⟨⟨Nat.zero_lt_succ 0, Nat.zero_ne_add_one 0⟩, ?_⟩
  intro disturbed
  cases disturbed with
  | inl impulse => exact impulse rfl
  | inr impulse => exact impulse rfl

structure ReducedLocalRemoteMeasurementReadout where
  incidentMomentumSpreadValue : Real
  postSlitMomentumSpreadValue : Real
  localDiaphragmExchangeValue : Real
  positionRemoteMechanicalImpulseValue : Real
  momentumRemoteMechanicalImpulseValue : Real

def ReducedLocalRemoteMeasurementReadout.HasLocalSlitStateChange
    (readout : ReducedLocalRemoteMeasurementReadout) : Prop :=
  readout.incidentMomentumSpreadValue = 0 ∧
    0 < readout.postSlitMomentumSpreadValue ∧
      readout.postSlitMomentumSpreadValue =
        readout.localDiaphragmExchangeValue

def ReducedLocalRemoteMeasurementReadout.HasRemoteMechanicalDisturbance
    (readout : ReducedLocalRemoteMeasurementReadout) : Prop :=
  readout.positionRemoteMechanicalImpulseValue ≠ 0 ∨
    readout.momentumRemoteMechanicalImpulseValue ≠ 0

noncomputable def localSlitStateChangeWithoutRemoteImpulse :
    ReducedLocalRemoteMeasurementReadout where
  incidentMomentumSpreadValue := 0
  postSlitMomentumSpreadValue := 3 / 2
  localDiaphragmExchangeValue := 3 / 2
  positionRemoteMechanicalImpulseValue := 0
  momentumRemoteMechanicalImpulseValue := 0

theorem local_slit_state_change_does_not_imply_remote_mechanical_disturbance :
    localSlitStateChangeWithoutRemoteImpulse.HasLocalSlitStateChange ∧
      ¬localSlitStateChangeWithoutRemoteImpulse.HasRemoteMechanicalDisturbance := by
  norm_num [ReducedLocalRemoteMeasurementReadout.HasLocalSlitStateChange,
    ReducedLocalRemoteMeasurementReadout.HasRemoteMechanicalDisturbance,
    localSlitStateChangeWithoutRemoteImpulse]

/-- Actual double-slit and conditional prediction values coexist with one
performed local branch and no supplied arrangement-independent reality. -/
structure ReducedExclusiveRemotePredictionReadout where
  preparation : EPRDoubleSlitPreparationReadout
  predictions : EPRAlternativeRemotePredictionReadout
  availablePositionProcedureCount : Nat
  availableMomentumProcedureCount : Nat
  performedPositionProcedureCount : Nat
  performedMomentumProcedureCount : Nat
  commonRemoteRealityIdentificationCount : Nat

def ReducedExclusiveRemotePredictionReadout.HasBothAlternativePredictions
    (readout : ReducedExclusiveRemotePredictionReadout) : Prop :=
  readout.predictions.SourceFormulaAt readout.preparation ∧
    0 < readout.availablePositionProcedureCount ∧
      0 < readout.availableMomentumProcedureCount

def ReducedExclusiveRemotePredictionReadout.HasJointlyPerformedProcedures
    (readout : ReducedExclusiveRemotePredictionReadout) : Prop :=
  0 < readout.performedPositionProcedureCount ∧
    0 < readout.performedMomentumProcedureCount

def ReducedExclusiveRemotePredictionReadout.HasArrangementIndependentReality
    (readout : ReducedExclusiveRemotePredictionReadout) : Prop :=
  0 < readout.commonRemoteRealityIdentificationCount

noncomputable def sourceValuedAlternativesWithoutJointMeasurementOrCommonReality :
    ReducedExclusiveRemotePredictionReadout where
  preparation :=
    EPRDoubleSlitPreparationReadout.Countermodels.physicalEPRDoubleSlitPreparationReadout
  predictions :=
    EPRAlternativeRemotePredictionReadout.Countermodels.physicalAlternativeRemotePredictionReadout
  availablePositionProcedureCount := 1
  availableMomentumProcedureCount := 1
  performedPositionProcedureCount := 1
  performedMomentumProcedureCount := 0
  commonRemoteRealityIdentificationCount := 0

theorem
    source_valued_alternative_predictions_do_not_imply_joint_measurement_or_common_reality :
    (sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
        |>.HasBothAlternativePredictions) ∧
      ¬(sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
        |>.HasJointlyPerformedProcedures) ∧
        ¬(sourceValuedAlternativesWithoutJointMeasurementOrCommonReality
          |>.HasArrangementIndependentReality) := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨EPRAlternativeRemotePredictionReadout.Countermodels.physical_alternative_predictions_realize_distinct_position_and_momentum_values,
        Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  · intro joint
    exact Nat.not_lt_zero _ joint.2
  · intro reality
    exact Nat.not_lt_zero _ reality

end Countermodels

end ComplementarityFramework

end PhysicsLogic.Papers.Bohr1935
