import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

abbrev StringFieldOperator (StringField : Type*) := StringField → StringField
abbrev StringFieldPairing (StringField : Type*) := StringField → StringField → ComplexAmplitude

/-- Kinematic data for the closed-string field space `H_0 = ker b_0^- ∩ ker L_0^-`. -/
structure ClosedStringFieldKinematicData (StringField : Type*) [Zero StringField] where
  field : StringField
  b0Minus : StringFieldOperator StringField
  l0Minus : StringFieldOperator StringField

/-- Closed-string kinematic package:
string fields satisfy `b_0^- Ψ = 0` and `L_0^- Ψ = 0`. -/
def ClosedStringFieldKinematicPackage
    {StringField : Type*} [Zero StringField]
    (data : ClosedStringFieldKinematicData StringField) : Prop :=
  data.b0Minus data.field = 0 ∧
  data.l0Minus data.field = 0

/-- Source-claim discharge definition for closed-string kinematic package for the `H_0` field space. -/
def closed_string_field_kinematic_package_via_source_claim
    {StringField : Type*}
    [Zero StringField]
    (data : ClosedStringFieldKinematicData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftClosedFieldSpaceHZero
      (ClosedStringFieldKinematicPackage data)) :
    ClosedStringFieldKinematicPackage data :=
  h_source.discharge

/-- Off-shell amplitude data from integration over a cycle in `P̂_{h,n}`. -/
structure OffShellAmplitudeCycleData where
  genus : ℕ
  punctures : ℕ
  cycleDimension : ℤ
  prefactor : ComplexAmplitude
  cycleIntegral : ComplexAmplitude
  offShellAmplitude : ComplexAmplitude

/-- Off-shell cycle package:
`dim S_{h,n} = 6h-6+2n` and `A_{h,n} = prefactor * ∫_{S_{h,n}} Ω`. -/
def OffShellAmplitudeCyclePackage
    (data : OffShellAmplitudeCycleData) : Prop :=
  data.cycleDimension = 6 * (data.genus : ℤ) - 6 + 2 * (data.punctures : ℤ) ∧
  data.offShellAmplitude = data.prefactor * data.cycleIntegral

/-- Source-claim discharge definition for off-shell amplitude cycle package. -/
def off_shell_amplitude_cycle_package_via_source_claim
    (data : OffShellAmplitudeCycleData)
    (h_source : StringSourceClaim
      AssumptionId.stringSftOffShellAmplitudeCycle
      (OffShellAmplitudeCyclePackage data)) :
    OffShellAmplitudeCyclePackage data :=
  h_source.discharge

/-- BRST variation data for the off-shell differential form `Ω[Ψ]`. -/
structure BrstExteriorDerivativeData (FormValue : Type*) [Neg FormValue] where
  brstVariation : FormValue
  exteriorDerivative : FormValue

/-- BRST differential-form package:
`Ω[Q_B Ψ] = - dΩ[Ψ]`. -/
def BrstExteriorDerivativePackage {FormValue : Type*} [Neg FormValue]
    (data : BrstExteriorDerivativeData FormValue) : Prop :=
  data.brstVariation = -data.exteriorDerivative

/-- Source-claim discharge definition for BRST-exterior-derivative identity for off-shell SFT forms. -/
def brst_exterior_derivative_package_via_source_claim
    {FormValue : Type*}
    [Neg FormValue]
    (data : BrstExteriorDerivativeData FormValue)
    (h_source : StringSourceClaim
      AssumptionId.stringSftBrstExteriorDerivativeIdentity
      (BrstExteriorDerivativePackage data)) :
    BrstExteriorDerivativePackage data :=
  h_source.discharge

/-- Plumbing-fixture compatibility data for cycles near a degeneration boundary. -/
structure PlumbingCycleCompatibilityData where
  sewingParameterNorm : ℝ
  fullCycleBoundaryLimit : ℂ
  plumbingReconstructionBoundary : ℂ

/-- Cycle-compatibility package:
near `|q| << 1`, the cycle boundary limit matches plumbing reconstruction data. -/
def PlumbingCycleCompatibilityPackage
    (data : PlumbingCycleCompatibilityData) : Prop :=
  data.sewingParameterNorm > 0 ∧
  data.sewingParameterNorm < 1 ∧
  data.fullCycleBoundaryLimit = data.plumbingReconstructionBoundary

/-- Source-claim discharge definition for plumbing-cycle compatibility package. -/
def plumbing_cycle_compatibility_package_via_source_claim
    (data : PlumbingCycleCompatibilityData)
    (h_source : StringSourceClaim
      AssumptionId.stringSftPlumbingCycleCompatibility
      (PlumbingCycleCompatibilityPackage data)) :
    PlumbingCycleCompatibilityPackage data :=
  h_source.discharge

/-- Siegel-gauge propagator data for internal closed-string lines.
`b_0^+`, `b_0^-`, and `(L_0^+)^{-1}` are represented as operators on the
closed-string field space, not scalar placeholders. -/
structure SiegelGaugePropagatorData (StringField : Type*) where
  b0PlusOperator : StringFieldOperator StringField
  b0MinusOperator : StringFieldOperator StringField
  l0PlusInverseOperator : StringFieldOperator StringField
  propagatorOperator : StringFieldOperator StringField

/-- Siegel-gauge propagator package:
internal-line propagator has operator form `b_0^+ b_0^- (L_0^+)^{-1}`. -/
def SiegelGaugePropagatorPackage
    {StringField : Type*} (data : SiegelGaugePropagatorData StringField) : Prop :=
  ∀ ψ : StringField,
    data.propagatorOperator ψ =
      data.l0PlusInverseOperator (data.b0PlusOperator (data.b0MinusOperator ψ))

/-- Source-claim discharge definition for Siegel-gauge propagator package for off-shell factorization. -/
def siegel_gauge_propagator_package_via_source_claim
    {StringField : Type*}
    (data : SiegelGaugePropagatorData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftSiegelGaugePropagator
      (SiegelGaugePropagatorPackage data)) :
    SiegelGaugePropagatorPackage data :=
  h_source.discharge

/-- 1PI effective-action data in the Siegel gauge. -/
structure OnePIEffectiveActionSiegelData (StringField : Type*) where
  kineticContribution : QFT.PathIntegral.ComplexActionFunctional StringField
  interactionContribution : QFT.PathIntegral.ComplexActionFunctional StringField
  effectiveActionFunctional : QFT.PathIntegral.ComplexActionFunctional StringField

/-- Siegel 1PI package:
`Γ = kinetic - interaction`, matching the SFT 1PI decomposition. -/
def OnePIEffectiveActionSiegelPackage
    {StringField : Type*} (data : OnePIEffectiveActionSiegelData StringField) : Prop :=
  ∀ ψ : StringField,
    data.effectiveActionFunctional.eval ψ =
      data.kineticContribution.eval ψ - data.interactionContribution.eval ψ

/-- Source-claim discharge definition for Siegel-gauge 1PI effective-action package. -/
def one_pi_effective_action_siegel_package_via_source_claim
    {StringField : Type*}
    (data : OnePIEffectiveActionSiegelData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftOnePiEffectiveActionSiegel
      (OnePIEffectiveActionSiegelPackage data)) :
    OnePIEffectiveActionSiegelPackage data :=
  h_source.discharge

/-- Classical closed-SFT equation-of-motion data. -/
structure ClassicalStringFieldEquationData
    (StringField : Type*) [Add StringField] [Zero StringField] where
  brstComponent : StringFieldOperator StringField
  higherBracketComponent : StringFieldOperator StringField
  equationResidual : StringFieldOperator StringField

/-- Classical SFT EOM package:
`E[Ψ] = Q_B Ψ + Σ (1/n!) [Ψ^n] = 0`. -/
def ClassicalStringFieldEquationPackage
    {StringField : Type*} [Add StringField] [Zero StringField]
    (data : ClassicalStringFieldEquationData StringField) : Prop :=
  ∀ ψ : StringField,
    data.equationResidual ψ = data.brstComponent ψ + data.higherBracketComponent ψ ∧
    data.equationResidual ψ = 0

/-- Source-claim discharge definition for classical closed-SFT equation package. -/
def classical_string_field_equation_package_via_source_claim
    {StringField : Type*}
    [Add StringField]
    [Zero StringField]
    (data : ClassicalStringFieldEquationData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftClassicalEquationWithBrackets
      (ClassicalStringFieldEquationPackage data)) :
    ClassicalStringFieldEquationPackage data :=
  h_source.discharge

/-- Data for the string-bracket duality pairing with the `(n+1)`-string vertex. -/
structure StringBracketDualityData (StringField : Type*) where
  braState : StringField
  ketState : StringField
  dualPairing : StringFieldPairing StringField
  vertexFunctional : StringFieldPairing StringField

/-- String-bracket duality package:
`⟨Φ|c_0^-|[Ψ^n]⟩ = {Φ,Ψ^n}_{0,n+1}`. -/
def StringBracketDualityPackage
    {StringField : Type*} (data : StringBracketDualityData StringField) : Prop :=
  data.dualPairing data.braState data.ketState =
    data.vertexFunctional data.braState data.ketState

/-- Source-claim discharge definition for string-bracket duality package. -/
def string_bracket_duality_package_via_source_claim
    {StringField : Type*}
    (data : StringBracketDualityData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftStringBracketDuality
      (StringBracketDualityPackage data)) :
    StringBracketDualityPackage data :=
  h_source.discharge

/-- Data encoding the geometric-master-equation / homotopy-Lie identity balance. -/
structure LInfinityHomotopyIdentityData
    (StringField : Type*) [Add StringField] [Zero StringField] where
  linearizedContribution : StringFieldOperator StringField
  nestedBracketContribution : StringFieldOperator StringField
  homotopyBalance : StringFieldOperator StringField

/-- Homotopy-Lie package:
the linearized and nested-bracket terms cancel (`Q_B E + [E,Ψ] + ... = 0`). -/
def LInfinityHomotopyIdentityPackage
    {StringField : Type*} [Add StringField] [Zero StringField]
    (data : LInfinityHomotopyIdentityData StringField) : Prop :=
  ∀ ψ : StringField,
    data.homotopyBalance ψ =
      data.linearizedContribution ψ + data.nestedBracketContribution ψ ∧
    data.homotopyBalance ψ = 0

/-- Source-claim discharge definition for homotopy-Lie identity package for classical closed SFT. -/
def l_infinity_homotopy_identity_package_via_source_claim
    {StringField : Type*}
    [Add StringField]
    [Zero StringField]
    (data : LInfinityHomotopyIdentityData StringField)
    (h_source : StringSourceClaim
      AssumptionId.stringSftLInfinityHomotopyIdentity
      (LInfinityHomotopyIdentityPackage data)) :
    LInfinityHomotopyIdentityPackage data :=
  h_source.discharge

/-- Massless-sector field-dictionary data in the flat-bracket frame.
Fields are represented as coordinate-dependent components rather than
single scalar values. -/
structure MasslessFieldDictionaryData (Point : Type*) where
  metricFluctuation : Point → ℝ
  antisymmetricFluctuation : Point → ℝ
  dilatonField : Point → ℝ
  covariantMetricComponent : Point → ℝ
  covariantBFieldComponent : Point → ℝ
  covariantDilaton : Point → ℝ

/-- Massless dictionary package (symbolic component-level truncation):
`G = 1 + h + 1/2 h^2 + 1/2 b^2`,
`B = b + h b`,
`Φ = φ + h/4 + h^2/32 - 3 b^2/32`. -/
def MasslessFieldDictionaryPackage
    {Point : Type*} (data : MasslessFieldDictionaryData Point) : Prop :=
  ∀ x : Point,
    data.covariantMetricComponent x =
      1 + data.metricFluctuation x +
        (1 / 2 : ℝ) * data.metricFluctuation x ^ (2 : ℕ) +
        (1 / 2 : ℝ) * data.antisymmetricFluctuation x ^ (2 : ℕ) ∧
    data.covariantBFieldComponent x =
      data.antisymmetricFluctuation x +
        data.metricFluctuation x * data.antisymmetricFluctuation x ∧
    data.covariantDilaton x =
      data.dilatonField x +
        data.metricFluctuation x / 4 +
        data.metricFluctuation x ^ (2 : ℕ) / 32 -
        3 * data.antisymmetricFluctuation x ^ (2 : ℕ) / 32

/-- Source-claim discharge definition for massless-sector field dictionary in the flat-bracket frame. -/
def massless_field_dictionary_package_via_source_claim
    {Point : Type*}
    (data : MasslessFieldDictionaryData Point)
    (h_source : StringSourceClaim
      AssumptionId.stringSftMasslessFieldDictionary
      (MasslessFieldDictionaryPackage data)) :
    MasslessFieldDictionaryPackage data :=
  h_source.discharge

/-- Background-independence data for infinitesimal maps between SFTs on nearby CFT backgrounds. -/
structure BackgroundIndependenceMapData where
  FieldConfiguration : Type
  pulledBackSymplecticDifference : FieldConfiguration → ℂ
  pulledBackMeasureActionDifference :
    QFT.PathIntegral.ComplexActionFunctional FieldConfiguration

/-- Background-independence package:
the map preserves symplectic structure and measure-weighted action. -/
def BackgroundIndependenceMapPackage
    (data : BackgroundIndependenceMapData) : Prop :=
  (∀ ψ : data.FieldConfiguration, data.pulledBackSymplecticDifference ψ = 0) ∧
  (∀ ψ : data.FieldConfiguration, data.pulledBackMeasureActionDifference.eval ψ = 0)

/-- Source-claim discharge definition for background-independence map package for closed SFT. -/
def background_independence_map_package_via_source_claim
    (data : BackgroundIndependenceMapData)
    (h_source : StringSourceClaim
      AssumptionId.stringSftBackgroundIndependenceMap
      (BackgroundIndependenceMapPackage data)) :
    BackgroundIndependenceMapPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
