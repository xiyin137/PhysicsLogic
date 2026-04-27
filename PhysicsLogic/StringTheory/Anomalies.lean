import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Type IIB 10D anomaly-polynomial contribution data. -/
structure TypeIIBAnomalyData where
  i12Half : ℂ
  i12ThreeHalf : ℂ
  i12SelfDual : ℂ

/-- Type IIB anomaly-cancellation relation:
`-2 I12^(1/2) + 2 I12^(3/2) + I12^SD = 0`. -/
def TypeIIBAnomalyCancellation (data : TypeIIBAnomalyData) : Prop :=
  -2 * data.i12Half + 2 * data.i12ThreeHalf + data.i12SelfDual = 0

/-- Source-claim discharge definition for type-IIB anomaly cancellation relation from Appendix O. -/
def type_iib_anomaly_cancellation_via_source_claim
    (data : TypeIIBAnomalyData)
    (h_source : StringSourceClaim
      AssumptionId.stringAnomalyTypeIibCancellation
      (TypeIIBAnomalyCancellation data)) :
    TypeIIBAnomalyCancellation data :=
  h_source.discharge

/-- Type-I/heterotic factorization data for the 12-form anomaly polynomial. -/
structure TypeIHeteroticAnomalyData where
  gaugeGroupDimension : ℕ
  anomalyPolynomial : ℂ
  factorizedPolynomial : ℂ
  x8 : ℂ
  trR2 : ℂ
  trAdjF2 : ℂ

/-- Factorized 12-form relation used by type-I/heterotic Green-Schwarz cancellation. -/
def TypeIHeteroticFactorizedAnomaly
    (data : TypeIHeteroticAnomalyData) : Prop :=
  data.gaugeGroupDimension = 496 ∧
  data.factorizedPolynomial =
    (1 / ((768 : ℂ) * ((2 * Real.pi : ℂ) ^ (5 : ℕ)))) *
      data.x8 * (data.trR2 + (1 / (30 : ℂ)) * data.trAdjF2) ∧
  data.anomalyPolynomial = data.factorizedPolynomial

/-- Source-claim discharge definition for type-I/heterotic factorized anomaly-polynomial relation from Appendix O. -/
def type_i_heterotic_factorized_anomaly_via_source_claim
    (data : TypeIHeteroticAnomalyData)
    (h_source : StringSourceClaim
      AssumptionId.stringAnomalyTypeIHeteroticFactorization
      (TypeIHeteroticFactorizedAnomaly data)) :
    TypeIHeteroticFactorizedAnomaly data :=
  h_source.discharge

/-- Green-Schwarz cancellation interface: quantum anomaly variation plus GS-term variation. -/
structure GreenSchwarzCancellationData where
  quantumVariation : ℂ
  greenSchwarzVariation : ℂ

/-- Cancellation relation `δΓ_quantum + δΓ_GS = 0`. -/
def GreenSchwarzCancellation (data : GreenSchwarzCancellationData) : Prop :=
  data.quantumVariation + data.greenSchwarzVariation = 0

/-- Source-claim discharge definition for Green-Schwarz cancellation relation from Appendix O. -/
def green_schwarz_cancellation_via_source_claim
    (data : GreenSchwarzCancellationData)
    (h_source : StringSourceClaim
      AssumptionId.stringAnomalyGreenSchwarzCancellation
      (GreenSchwarzCancellation data)) :
    GreenSchwarzCancellation data :=
  h_source.discharge

end PhysicsLogic.StringTheory
