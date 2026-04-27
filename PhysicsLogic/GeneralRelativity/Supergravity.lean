import PhysicsLogic.Assumptions
import PhysicsLogic.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.GeneralRelativity

open scoped BigOperators
open PhysicsLogic.PaperLogic

set_option autoImplicit false

/-- Kronecker delta on finite indices (real-valued). -/
def deltaFinReal {n : ℕ} (i j : Fin n) : ℝ :=
  if i = j then 1 else 0

/-- Curved-space spinor geometry package (frame field, gamma matrices, spin connection). -/
structure CurvedSpinorGeometryData (d : ℕ) where
  metric : Fin d → Fin d → ℝ
  localMetric : Fin d → Fin d → ℝ
  frame : Fin d → Fin d → ℝ
  inverseFrame : Fin d → Fin d → ℝ
  spinConnection : Fin d → Fin d → Fin d → ℝ
  gammaFlat : Fin d → Fin d → Fin d → ℂ
  gammaCurved : Fin d → Fin d → Fin d → ℂ

/-- Compatibility relations for spinors in curved space (frame metric, inverse frame, curved gamma). -/
def CurvedSpinorGeometryCompatibility {d : ℕ}
    (data : CurvedSpinorGeometryData d) : Prop :=
  (∀ mu nu : Fin d,
    data.metric mu nu =
      ∑ i : Fin d, ∑ j : Fin d,
        data.localMetric i j * data.frame i mu * data.frame j nu) ∧
  (∀ i j : Fin d,
    ∑ mu : Fin d, data.inverseFrame i mu * data.frame j mu = deltaFinReal i j) ∧
  (∀ mu a b : Fin d,
    data.gammaCurved mu a b =
      ∑ i : Fin d, (data.inverseFrame i mu : ℂ) * data.gammaFlat i a b)

/-- Source-claim discharge definition for curved-space spinor/frame compatibility package from Appendix N. -/
def curved_spinor_geometry_compatibility_via_source_claim
    {d : ℕ}
    (data : CurvedSpinorGeometryData d)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravityCurvedSpinorGeometry
      (CurvedSpinorGeometryCompatibility data)) :
    CurvedSpinorGeometryCompatibility data := by
  exact h_source.discharge

/-- 11D supergravity multiplet/form package. The four-form field strength and
`dC₃` are typed fields; their relation is carried as a proposition rather than
by pretending differential forms are complex numbers. -/
structure ElevenDSugraData (FourForm : Type*) where
  symmetricTracelessDim : ℕ
  threeFormDim : ℕ
  gravitinoDim : ℕ
  totalStates : ℕ
  G4 : FourForm
  dC3 : FourForm
  fourFormRelation : G4 = dC3
  fourFormRelationSupport : SupportId

/-- Core 11D supergravity multiplet content and 4-form field-strength relation. -/
def ElevenDSugraCorePackage {FourForm : Type*} (data : ElevenDSugraData FourForm) : Prop :=
  data.symmetricTracelessDim = 44 ∧
  data.threeFormDim = 84 ∧
  data.gravitinoDim = 128 ∧
  data.totalStates = data.symmetricTracelessDim + data.threeFormDim + data.gravitinoDim ∧
  data.totalStates = 256 ∧
  data.G4 = data.dC3

/-- Source-claim discharge definition for 11D supergravity core package from Appendix N. -/
def eleven_d_sugra_core_package_via_source_claim
    {FourForm : Type*}
    (data : ElevenDSugraData FourForm)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravity11dCorePackage
      (ElevenDSugraCorePackage data)) :
    ElevenDSugraCorePackage data := by
  exact h_source.discharge

/-- Type IIA supergravity form-data package. -/
structure TypeIIAFormData (TwoForm FourForm : Type*) where
  F2 : TwoForm
  dC1 : TwoForm
  F4 : FourForm
  dC3 : FourForm
  F4tilde : FourForm
  F4tildeFormulaRhs : FourForm
  f2Relation : F2 = dC1
  f4Relation : F4 = dC3
  f4TildeRelation : F4tilde = F4tildeFormulaRhs
  relationSupport : SupportId

/-- Type IIA field-strength relations used in this abstraction layer. -/
def TypeIIAFormRelations {TwoForm FourForm : Type*}
    (data : TypeIIAFormData TwoForm FourForm) : Prop :=
  data.F2 = data.dC1 ∧
  data.F4 = data.dC3 ∧
  data.F4tilde = data.F4tildeFormulaRhs

/-- Source-claim discharge definition for type IIA field-strength relation package from Appendix N. -/
def type_iia_form_relations_via_source_claim
    {TwoForm FourForm : Type*}
    (data : TypeIIAFormData TwoForm FourForm)
    (h_source : SourceClaimFor
      AssumptionId.stringSupergravityTypeIIAFormRelations
      (TypeIIAFormRelations data)) :
    TypeIIAFormRelations data := by
  exact h_source.discharge

/-- Type IIB pseudo-action form-data package. -/
structure TypeIIBFormData (ThreeForm FiveForm : Type*) where
  F3tilde : ThreeForm
  F3tildeFormulaRhs : ThreeForm
  F5tilde : FiveForm
  F5tildeFormulaRhs : FiveForm
  hatF5 : FiveForm
  dualHatF5 : FiveForm
  f3TildeRelation : F3tilde = F3tildeFormulaRhs
  f5TildeRelation : F5tilde = F5tildeFormulaRhs
  selfDualityRelation : hatF5 = dualHatF5
  relationSupport : SupportId

/-- Type IIB pseudo-action constraints (modified forms and self-dual five-form condition). -/
def TypeIIBPseudoActionConstraints {ThreeForm FiveForm : Type*}
    (data : TypeIIBFormData ThreeForm FiveForm) : Prop :=
  data.F3tilde = data.F3tildeFormulaRhs ∧
  data.F5tilde = data.F5tildeFormulaRhs ∧
  data.hatF5 = data.dualHatF5

/-- Source-claim discharge definition for type IIB pseudo-action/self-duality constraints from Appendix N. -/
def type_iib_pseudo_action_constraints_via_source_claim
    {ThreeForm FiveForm : Type*}
    (data : TypeIIBFormData ThreeForm FiveForm)
    (h_source : SourceClaimFor
      AssumptionId.stringSupergravityTypeIIBPseudoActionConstraints
      (TypeIIBPseudoActionConstraints data)) :
    TypeIIBPseudoActionConstraints data := by
  exact h_source.discharge

/-- Type I supergravity `H`-field package with Green-Schwarz completion. -/
structure TypeISupergravityData where
  Hhat : CouplingScale
  H3 : CouplingScale
  omegaAminusomegaL : CouplingScale
  kappa : CouplingScale
  gYM : CouplingScale

/-- Type I anomaly-canceling `Hhat` relation used in this abstraction layer. -/
def TypeIGreenSchwarzHatH (data : TypeISupergravityData) : Prop :=
  data.gYM ≠ 0 ∧
  data.Hhat = data.H3 - (data.kappa ^ (2 : ℕ) / data.gYM ^ (2 : ℕ)) * data.omegaAminusomegaL

/-- Source-claim discharge definition for type I Green-Schwarz-modified `Hhat` relation from Appendix N. -/
def type_i_green_schwarz_hat_h_via_source_claim
    (data : TypeISupergravityData)
    (h_source : SourceClaimFor
      AssumptionId.stringSupergravityTypeIGreenSchwarzHatH
      (TypeIGreenSchwarzHatH data)) :
    TypeIGreenSchwarzHatH data := by
  exact h_source.discharge

/-- 4D `${\cal N}=2` special-Kahler potential data. -/
structure N2SpecialKahlerData where
  kappa : CouplingScale
  kahlerArgument : DimensionlessCoupling
  K : ActionScale

/-- Special-Kahler potential relation `K = -kappa^{-2} log(argument)`. -/
def N2SpecialKahlerPotential (data : N2SpecialKahlerData) : Prop :=
  data.kappa ≠ 0 ∧
  data.kahlerArgument > 0 ∧
  data.K = -(1 / data.kappa ^ (2 : ℕ)) * Real.log data.kahlerArgument

/-- Source-claim discharge definition for 4D `${\cal N}=2` special-Kahler potential relation from Appendix N. -/
def n2_special_kahler_potential_via_source_claim
    (data : N2SpecialKahlerData)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravityN2SpecialKahlerPotential
      (N2SpecialKahlerPotential data)) :
    N2SpecialKahlerPotential data := by
  exact h_source.discharge

/-- Quaternionic-Kahler Ricci-curvature package for 4D `${\cal N}=2` hypermultiplet geometry. -/
structure QuaternionicKahlerData where
  nH : ℕ
  kappa : CouplingScale
  ricciCoeff : CurvatureScale

/-- Quaternionic-Kahler Ricci relation `R_ab = -(nH+2) kappa^2 H_ab` at coefficient level. -/
def QuaternionicKahlerRicciRelation (data : QuaternionicKahlerData) : Prop :=
  data.ricciCoeff = -((data.nH + 2 : ℕ) : ℝ) * data.kappa ^ (2 : ℕ)

/-- Source-claim discharge definition for quaternionic-Kahler Ricci relation from Appendix N. -/
def quaternionic_kahler_ricci_relation_via_source_claim
    (data : QuaternionicKahlerData)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravityN2QuaternionicRicciRelation
      (QuaternionicKahlerRicciRelation data)) :
    QuaternionicKahlerRicciRelation data := by
  exact h_source.discharge

/-- 4D `${\cal N}=2` gauged-supergravity scalar-potential decomposition data. -/
structure N2GaugedPotentialData where
  scalarPotential : PotentialScale
  momentMapTerm : PotentialScale
  hyperTerm : PotentialScale
  vectorTerm : PotentialScale

/-- Scalar-potential decomposition interface for gauged 4D `${\cal N}=2` supergravity. -/
def N2GaugedScalarPotentialDecomposition (data : N2GaugedPotentialData) : Prop :=
  data.scalarPotential = data.momentMapTerm + data.hyperTerm + data.vectorTerm

/-- Source-claim discharge definition for 4D `${\cal N}=2` gauged scalar-potential decomposition from Appendix N. -/
def n2_gauged_scalar_potential_decomposition_via_source_claim
    (data : N2GaugedPotentialData)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravityN2GaugedScalarPotential
      (N2GaugedScalarPotentialDecomposition data)) :
    N2GaugedScalarPotentialDecomposition data := by
  exact h_source.discharge

/-- 4D `${\cal N}=1` supergravity gauge/potential package. The gauge-kinetic
relation is a proposition over typed gauge-kinetic data, not an equality between
raw complex placeholders. -/
structure N1SupergravityData (GaugeKineticExpression : Type*) where
  scalarPotential : PotentialScale
  fTermPotential : PotentialScale
  dTermPotential : PotentialScale
  gaugeKineticLhs : GaugeKineticExpression
  gaugeKineticRhs : GaugeKineticExpression
  gaugeShift : GaugeKineticExpression
  gaugeKineticShiftRelation : gaugeKineticLhs = gaugeKineticRhs
  gaugeKineticSupport : SupportId

/-- 4D `${\cal N}=1` scalar potential decomposition plus gauge-kinetic shift relation interface. -/
def N1SupergravityGaugeAndPotentialPackage {GaugeKineticExpression : Type*}
    (data : N1SupergravityData GaugeKineticExpression) : Prop :=
  data.scalarPotential = data.fTermPotential + data.dTermPotential ∧
  data.gaugeKineticLhs = data.gaugeKineticRhs

/-- Source-claim discharge definition for 4D `${\cal N}=1` gauge/potential package from Appendix N. -/
def n1_supergravity_gauge_and_potential_package_via_source_claim
    {GaugeKineticExpression : Type*}
    (data : N1SupergravityData GaugeKineticExpression)
    (h_source : SourceClaimFor
      AssumptionId.grSupergravityN1GaugeAndPotentialPackage
      (N1SupergravityGaugeAndPotentialPackage data)) :
    N1SupergravityGaugeAndPotentialPackage data := by
  exact h_source.discharge

end PhysicsLogic.GeneralRelativity
