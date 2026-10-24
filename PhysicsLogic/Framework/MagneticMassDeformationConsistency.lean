import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Magnetic Mass-Deformation Consistency

Seiberg 1994 and Kutasov-Schwimmer 1995 independently use one narrow
consistency route for a proposed magnetic description: give one electric
flavor a nonzero mass, translate that perturbation to the magnetic variables,
calculate a nonzero magnetic condensate, use its Higgsing effect, and verify
that the resulting rank agrees with the magnetic dictionary evaluated on the
reduced flavor data.

The selected condensate and explicit rank data keep a one-color fundamental
Higgsing distinct from the adjoint-chain k-color Higgsing. Gauge groups, matter
representations, superpotentials, anomaly formulas, F-term mechanisms,
exceptional cases, and the duality proposals themselves remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uDescription uParameter uMass uCondensate uRegime uTheory uWorld
  uDerivation

structure MagneticMassDeformationModel
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  electricDescription : Description
  magneticDescription : Description
  parameters : Parameter
  reducedParameters : Parameter
  mass : Mass
  condensate : Condensate
  originalMagneticRank : Nat
  rankDrop : Nat
  higgsedMagneticRank : Nat
  regime : Regime
  validAt : Description -> Regime -> Prop
  proposedEquivalentAt :
    Description -> Description -> Parameter -> Regime -> Prop
  oneFlavorMassSelectedAt : Mass -> Parameter -> Regime -> Prop
  magneticDeformationSelectedAt : Mass -> Parameter -> Regime -> Prop
  ftermResponseCalculatedAt :
    Mass -> Condensate -> Parameter -> Regime -> Prop
  nonzeroCondensateEstablishedAt : Condensate -> Parameter -> Regime -> Prop
  condensateHiggsesRankAt :
    Condensate -> Nat -> Nat -> Nat -> Parameter -> Regime -> Prop
  reducedParametersCalculatedAt : Parameter -> Parameter -> Regime -> Prop
  reducedRankMatchesDictionaryAt : Parameter -> Nat -> Regime -> Prop
  massFlowSupportsProposalAt : Parameter -> Regime -> Prop
  massFlowProvesDualityAt : Parameter -> Regime -> Prop

/--
Proof-free constraint selecting one exact magnetic mass-deformation model. It
stores no setup, F-term, condensate, Higgsing, rank-match, scope, or endpoint
proof.
-/
structure MagneticMassDeformationConstraint
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  model : MagneticMassDeformationModel
    Description Parameter Mass Condensate Regime

/--
The selected constraint together with one typed paper-local derivation of the
mass-flow consistency test. The source relation stores no proof and prevents
fundamental one-color and adjoint-chain rank drops from becoming anonymous.
-/
structure MagneticMassDeformationDerivationConstraint
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  massDeformationConstraint :
    MagneticMassDeformationConstraint
      Description Parameter Mass Condensate Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated mass-flow consistency phenomenon explained by one complete route.
Its fields are selected physical data, not proofs of the route or proposal.
-/
structure MagneticMassDeformationConsistencyPhenomenon
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  electricDescription : Description
  magneticDescription : Description
  parameters : Parameter
  reducedParameters : Parameter
  mass : Mass
  condensate : Condensate
  originalMagneticRank : Nat
  rankDrop : Nat
  higgsedMagneticRank : Nat
  regime : Regime

structure MagneticMassDeformationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  theory : Theory
  model : MagneticMassDeformationModel
    Description Parameter Mass Condensate Regime

structure MagneticMassDeformationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  world : World
  model : MagneticMassDeformationModel
    Description Parameter Mass Condensate Regime

inductive MagneticMassDeformationClaim where
  | selectedMassFlowSemantics
  | validElectricAndMagneticDescriptions
  | proposedMagneticEquivalence
  | selectedOneFlavorMass
  | selectedMagneticDeformation
  | ftermResponseCalculation
  | calculatedFtermResponse
  | nonzeroCondensateCalculation
  | establishedNonzeroCondensate
  | condensateHiggsingCalculation
  | condensateHiggsing
  | reducedParametersCalculation
  | reducedParameterCalculation
  | reducedRankConsistencyCalculation
  | reducedRankConsistency
  | consistencyEvidence
  | dualityNonproof
  | routeApplicable
  | nonvacuousMassDeformationConsistency
  | establishedMassDeformationConsistency
deriving DecidableEq, Repr

structure MagneticMassDeformationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  theoryUsesMagneticMassDeformationModel :
    Theory -> MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime -> Prop
  magneticMassDeformationModelRepresentsWorld :
    MagneticMassDeformationModel Description Parameter Mass Condensate Regime ->
      World -> Prop
  theoryClaim :
    Theory -> MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime ->
      MagneticMassDeformationClaim -> Prop
  physicalClaim :
    World -> MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime ->
      MagneticMassDeformationClaim -> Prop

structure MagneticMassDeformationContext
    (Description : Type uDescription)
    (Parameter : Type uParameter)
    (Mass : Type uMass)
    (Condensate : Type uCondensate)
    (Regime : Type uRegime) where
  selectedElectricDescription : Description
  selectedMagneticDescription : Description
  selectedParameters : Parameter
  selectedReducedParameters : Parameter
  selectedMass : Mass
  selectedCondensate : Condensate
  selectedOriginalMagneticRank : Nat
  selectedRankDrop : Nat
  selectedHiggsedMagneticRank : Nat
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  proposedEquivalentAt :
    Description -> Description -> Parameter -> Regime -> Prop
  oneFlavorMassSelectedAt : Mass -> Parameter -> Regime -> Prop
  magneticDeformationSelectedAt : Mass -> Parameter -> Regime -> Prop
  ftermResponseCalculatedAt :
    Mass -> Condensate -> Parameter -> Regime -> Prop
  nonzeroCondensateEstablishedAt : Condensate -> Parameter -> Regime -> Prop
  condensateHiggsesRankAt :
    Condensate -> Nat -> Nat -> Nat -> Parameter -> Regime -> Prop
  reducedParametersCalculatedAt : Parameter -> Parameter -> Regime -> Prop
  reducedRankMatchesDictionaryAt : Parameter -> Nat -> Regime -> Prop
  massFlowSupportsProposalAt : Parameter -> Regime -> Prop
  massFlowProvesDualityAt : Parameter -> Regime -> Prop

namespace MagneticMassDeformationModel

variable
  {Description : Type uDescription}
  {Parameter : Type uParameter}
  {Mass : Type uMass}
  {Condensate : Type uCondensate}
  {Regime : Type uRegime}

def SelectedMassDeformationSetup
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.validAt model.electricDescription model.regime ∧
    model.validAt model.magneticDescription model.regime ∧
      model.proposedEquivalentAt
          model.electricDescription model.magneticDescription
            model.parameters model.regime ∧
        model.oneFlavorMassSelectedAt
            model.mass model.parameters model.regime ∧
          model.magneticDeformationSelectedAt
            model.mass model.parameters model.regime

/-- Paper-local calculation of the selected magnetic F-term response. -/
def FtermResponseCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ->
    model.ftermResponseCalculatedAt
      model.mass model.condensate model.parameters model.regime

/-- The calculated response and nonzero mass establish a nonzero condensate. -/
def NonzeroCondensateCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ->
    model.ftermResponseCalculatedAt
        model.mass model.condensate model.parameters model.regime ->
      model.nonzeroCondensateEstablishedAt
        model.condensate model.parameters model.regime

/-- Paper-local Higgsing calculation from the selected nonzero condensate. -/
def CondensateHiggsingCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ->
    model.nonzeroCondensateEstablishedAt
        model.condensate model.parameters model.regime ->
      model.condensateHiggsesRankAt
        model.condensate model.originalMagneticRank model.rankDrop
          model.higgsedMagneticRank model.parameters model.regime

/-- Paper-local elimination or flavor-reduction calculation after Higgsing. -/
def ReducedParametersCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ->
    model.condensateHiggsesRankAt
        model.condensate model.originalMagneticRank model.rankDrop
          model.higgsedMagneticRank model.parameters model.regime ->
      model.reducedParametersCalculatedAt
        model.parameters model.reducedParameters model.regime

/-- Final calculated comparison with the dictionary at reduced parameters. -/
def ReducedRankConsistencyCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ->
    model.condensateHiggsesRankAt
        model.condensate model.originalMagneticRank model.rankDrop
          model.higgsedMagneticRank model.parameters model.regime ->
      model.reducedParametersCalculatedAt
          model.parameters model.reducedParameters model.regime ->
        model.reducedRankMatchesDictionaryAt
          model.reducedParameters model.higgsedMagneticRank model.regime

/-- Complete ordered calculation route, with no stage hidden in a tuple. -/
def MassDeformationCalculation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.FtermResponseCalculation ∧
    model.NonzeroCondensateCalculation ∧
      model.CondensateHiggsingCalculation ∧
        model.ReducedParametersCalculation ∧
          model.ReducedRankConsistencyCalculation

def MassDeformationResult
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup ∧
    model.MassDeformationCalculation ∧
      model.ftermResponseCalculatedAt
          model.mass model.condensate model.parameters model.regime ∧
        model.nonzeroCondensateEstablishedAt
            model.condensate model.parameters model.regime ∧
          model.condensateHiggsesRankAt
              model.condensate model.originalMagneticRank model.rankDrop
                model.higgsedMagneticRank model.parameters model.regime ∧
            model.reducedParametersCalculatedAt
                model.parameters model.reducedParameters model.regime ∧
              model.reducedRankMatchesDictionaryAt
                model.reducedParameters model.higgsedMagneticRank model.regime

def ConsistencyScope
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.MassDeformationResult ->
    model.massFlowSupportsProposalAt model.parameters model.regime ∧
      ¬model.massFlowProvesDualityAt model.parameters model.regime

/--
Direct content of one magnetic mass-deformation consistency test. Unlike the
implication-valued calculation stages and scope bridge, the selected setup,
all five calculations, their five outputs, consistency evidence, and the
explicit duality nonproof hold together at one model.
-/
def NonvacuousMagneticMassDeformationConsistencyAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.validAt model.electricDescription model.regime ∧
    model.validAt model.magneticDescription model.regime ∧
      model.proposedEquivalentAt
          model.electricDescription model.magneticDescription
            model.parameters model.regime ∧
        model.oneFlavorMassSelectedAt
            model.mass model.parameters model.regime ∧
          model.magneticDeformationSelectedAt
            model.mass model.parameters model.regime ∧
            model.FtermResponseCalculation ∧
              model.NonzeroCondensateCalculation ∧
                model.CondensateHiggsingCalculation ∧
                  model.ReducedParametersCalculation ∧
                    model.ReducedRankConsistencyCalculation ∧
                      model.ftermResponseCalculatedAt
                          model.mass model.condensate
                            model.parameters model.regime ∧
                        model.nonzeroCondensateEstablishedAt
                            model.condensate model.parameters model.regime ∧
                          model.condensateHiggsesRankAt
                              model.condensate model.originalMagneticRank
                                model.rankDrop model.higgsedMagneticRank
                                  model.parameters model.regime ∧
                            model.reducedParametersCalculatedAt
                                model.parameters model.reducedParameters
                                  model.regime ∧
                              model.reducedRankMatchesDictionaryAt
                                  model.reducedParameters
                                    model.higgsedMagneticRank model.regime ∧
                                model.massFlowSupportsProposalAt
                                    model.parameters model.regime ∧
                                  ¬model.massFlowProvesDualityAt
                                    model.parameters model.regime

/-- The proof-free mass-deformation constraint selected by one model. -/
def selectedMagneticMassDeformationConstraint
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    MagneticMassDeformationConstraint
      Description Parameter Mass Condensate Regime where
  model := model

/-- The selected constraint together with one typed paper-local source. -/
def selectedMagneticMassDeformationDerivationConstraint
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MagneticMassDeformationDerivationConstraint
      Description Parameter Mass Condensate Regime Derivation where
  massDeformationConstraint :=
    model.selectedMagneticMassDeformationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated consistency phenomenon selected by one model. -/
def selectedMagneticMassDeformationConsistencyPhenomenon
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    MagneticMassDeformationConsistencyPhenomenon
      Description Parameter Mass Condensate Regime where
  electricDescription := model.electricDescription
  magneticDescription := model.magneticDescription
  parameters := model.parameters
  reducedParameters := model.reducedParameters
  mass := model.mass
  condensate := model.condensate
  originalMagneticRank := model.originalMagneticRank
  rankDrop := model.rankDrop
  higgsedMagneticRank := model.higgsedMagneticRank
  regime := model.regime

end MagneticMassDeformationModel

namespace MagneticMassDeformationContext

variable
  {Description : Type uDescription}
  {Parameter : Type uParameter}
  {Mass : Type uMass}
  {Condensate : Type uCondensate}
  {Regime : Type uRegime}
  (context : MagneticMassDeformationContext
    Description Parameter Mass Condensate Regime)

def modelAt
    (electricDescription magneticDescription : Description)
    (parameters reducedParameters : Parameter)
    (mass : Mass) (condensate : Condensate)
    (originalMagneticRank rankDrop higgsedMagneticRank : Nat)
    (regime : Regime) :
    MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime :=
  { electricDescription := electricDescription
    magneticDescription := magneticDescription
    parameters := parameters
    reducedParameters := reducedParameters
    mass := mass
    condensate := condensate
    originalMagneticRank := originalMagneticRank
    rankDrop := rankDrop
    higgsedMagneticRank := higgsedMagneticRank
    regime := regime
    validAt := context.validity.validAt
    proposedEquivalentAt := context.proposedEquivalentAt
    oneFlavorMassSelectedAt := context.oneFlavorMassSelectedAt
    magneticDeformationSelectedAt := context.magneticDeformationSelectedAt
    ftermResponseCalculatedAt := context.ftermResponseCalculatedAt
    nonzeroCondensateEstablishedAt :=
      context.nonzeroCondensateEstablishedAt
    condensateHiggsesRankAt := context.condensateHiggsesRankAt
    reducedParametersCalculatedAt := context.reducedParametersCalculatedAt
    reducedRankMatchesDictionaryAt :=
      context.reducedRankMatchesDictionaryAt
    massFlowSupportsProposalAt := context.massFlowSupportsProposalAt
    massFlowProvesDualityAt := context.massFlowProvesDualityAt }

/-- The unique mass-flow model fixed by the context's ten selections. -/
def selectedModel :
    MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime :=
  context.modelAt context.selectedElectricDescription
    context.selectedMagneticDescription context.selectedParameters
      context.selectedReducedParameters context.selectedMass
        context.selectedCondensate context.selectedOriginalMagneticRank
          context.selectedRankDrop context.selectedHiggsedMagneticRank
            context.selectedRegime

/-- Exact equality with the context-owned selected mass-flow model. -/
def SelectedMassFlowSemanticsAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model = context.selectedModel

def SelectedMassDeformationSetupAt
    (_context : MagneticMassDeformationContext
      Description Parameter Mass Condensate Regime)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.SelectedMassDeformationSetup

def MassDeformationCalculationAt
    (_context : MagneticMassDeformationContext
      Description Parameter Mass Condensate Regime)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.MassDeformationCalculation

def MassDeformationResultAt
    (_context : MagneticMassDeformationContext
      Description Parameter Mass Condensate Regime)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.MassDeformationResult

def ConsistencyScopeAt
    (_context : MagneticMassDeformationContext
      Description Parameter Mass Condensate Regime)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  model.ConsistencyScope

def MagneticMassDeformationRouteApplicableAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  context.SelectedMassFlowSemanticsAt model ∧
    context.SelectedMassDeformationSetupAt model ∧
      context.MassDeformationCalculationAt model ∧
        context.ConsistencyScopeAt model

def EstablishedMagneticMassDeformationConsistencyAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  context.SelectedMassFlowSemanticsAt model ∧
    model.NonvacuousMagneticMassDeformationConsistencyAt

/-!
Ordinary structural semantics for one selected magnetic mass-flow route. The
constraint is proof-free and satisfaction requires the complete raw route;
the explained phenomenon retains the selected descriptions, parameters,
condensate, rank data, and regime together with direct consistency evidence.
-/
def toStructuralExplanationContext
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    StructuralExplanationContext
      (MagneticMassDeformationModel
        Description Parameter Mass Condensate Regime)
      (MagneticMassDeformationConstraint
        Description Parameter Mass Condensate Regime)
      (MagneticMassDeformationConsistencyPhenomenon
        Description Parameter Mass Condensate Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedMagneticMassDeformationConstraint ∧
        scope = () ∧
          context.MagneticMassDeformationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedMagneticMassDeformationConsistencyPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousMagneticMassDeformationConsistencyAt

/-- Ordinary structural explanation of one selected magnetic mass flow. -/
def DirectStructuralMagneticMassDeformationConsistencyExplanationAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedMagneticMassDeformationConsistencyPhenomenon ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
derivation while retaining the same ordinary route constraint and phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (MagneticMassDeformationModel
        Description Parameter Mass Condensate Regime)
      (MagneticMassDeformationDerivationConstraint
        Description Parameter Mass Condensate Regime Derivation)
      (MagneticMassDeformationConsistencyPhenomenon
        Description Parameter Mass Condensate Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedMagneticMassDeformationDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedMagneticMassDeformationConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected magnetic mass flow. -/
def DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedMagneticMassDeformationConsistencyPhenomenon ()

theorem established_consistency_iff_selected_and_nonvacuous
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime} :
    context.EstablishedMagneticMassDeformationConsistencyAt model ↔
      context.SelectedMassFlowSemanticsAt model ∧
        model.NonvacuousMagneticMassDeformationConsistencyAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    MagneticMassDeformationClaim -> Prop
  | .selectedMassFlowSemantics => context.SelectedMassFlowSemanticsAt model
  | .validElectricAndMagneticDescriptions =>
      model.validAt model.electricDescription model.regime ∧
        model.validAt model.magneticDescription model.regime
  | .proposedMagneticEquivalence =>
      model.proposedEquivalentAt
        model.electricDescription model.magneticDescription
          model.parameters model.regime
  | .selectedOneFlavorMass =>
      model.oneFlavorMassSelectedAt model.mass model.parameters model.regime
  | .selectedMagneticDeformation =>
      model.magneticDeformationSelectedAt
        model.mass model.parameters model.regime
  | .ftermResponseCalculation => model.FtermResponseCalculation
  | .calculatedFtermResponse =>
      model.ftermResponseCalculatedAt
        model.mass model.condensate model.parameters model.regime
  | .nonzeroCondensateCalculation => model.NonzeroCondensateCalculation
  | .establishedNonzeroCondensate =>
      model.nonzeroCondensateEstablishedAt
        model.condensate model.parameters model.regime
  | .condensateHiggsingCalculation => model.CondensateHiggsingCalculation
  | .condensateHiggsing =>
      model.condensateHiggsesRankAt
        model.condensate model.originalMagneticRank model.rankDrop
          model.higgsedMagneticRank model.parameters model.regime
  | .reducedParametersCalculation => model.ReducedParametersCalculation
  | .reducedParameterCalculation =>
      model.reducedParametersCalculatedAt
        model.parameters model.reducedParameters model.regime
  | .reducedRankConsistencyCalculation =>
      model.ReducedRankConsistencyCalculation
  | .reducedRankConsistency =>
      model.reducedRankMatchesDictionaryAt
        model.reducedParameters model.higgsedMagneticRank model.regime
  | .consistencyEvidence =>
      model.massFlowSupportsProposalAt model.parameters model.regime
  | .dualityNonproof =>
      ¬model.massFlowProvesDualityAt model.parameters model.regime
  | .routeApplicable =>
      context.MagneticMassDeformationRouteApplicableAt model
  | .nonvacuousMassDeformationConsistency =>
      model.NonvacuousMagneticMassDeformationConsistencyAt
  | .establishedMassDeformationConsistency =>
      context.EstablishedMagneticMassDeformationConsistencyAt model

def massDeformationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    MagneticMassDeformationTheory
      Theory Description Parameter Mass Condensate Regime :=
  ⟨theory, model⟩

def massDeformationWorldAt
    {World : Type uWorld}
    (world : World)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) :
    MagneticMassDeformationWorld
      World Description Parameter Mass Condensate Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime) :
    TheoryModelContext
      (MagneticMassDeformationWorld
        World Description Parameter Mass Condensate Regime)
      (MagneticMassDeformationTheory
        Theory Description Parameter Mass Condensate Regime)
      (MagneticMassDeformationModel
        Description Parameter Mass Condensate Regime)
      MagneticMassDeformationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedMassFlowSemanticsAt model ∧
        interpretation.theoryUsesMagneticMassDeformationModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedMassFlowSemanticsAt model ∧
        interpretation.magneticMassDeformationModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesMagneticMassDeformationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.magneticMassDeformationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime)
    (theory : Theory) (world : World)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  let theoryUse := massDeformationTheoryAt theory model
  let representedWorld := massDeformationWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedMagneticMassDeformationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime)
    (theory : Theory) (world : World)
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime) : Prop :=
  context.EstablishedMagneticMassDeformationConsistencyAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_scope_make_route_applicable
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (selected : context.SelectedMassFlowSemanticsAt model)
    (setup : context.SelectedMassDeformationSetupAt model)
    (calculation : context.MassDeformationCalculationAt model)
    (scope : context.ConsistencyScopeAt model) :
    context.MagneticMassDeformationRouteApplicableAt model :=
  ⟨selected, setup, calculation, scope⟩

theorem technical_route_establishes_mass_deformation_result
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (applicable : context.MagneticMassDeformationRouteApplicableAt model) :
    context.MassDeformationResultAt model := by
  rcases applicable with ⟨_selected, setup, calculation, _scope⟩
  rcases calculation with
    ⟨fTermCalculation, condensateCalculation, higgsingCalculation,
      reducedParametersCalculation, rankMatchCalculation⟩
  have fTerms := fTermCalculation setup
  have condensate := condensateCalculation setup fTerms
  have higgsing := higgsingCalculation setup condensate
  have reducedParameters :=
    reducedParametersCalculation setup higgsing
  have rankMatch := rankMatchCalculation setup higgsing reducedParameters
  exact
    ⟨setup,
      ⟨fTermCalculation, condensateCalculation, higgsingCalculation,
        reducedParametersCalculation, rankMatchCalculation⟩,
      fTerms, condensate, higgsing, reducedParameters, rankMatch⟩

theorem applicable_route_establishes_mass_deformation_consistency
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (applicable : context.MagneticMassDeformationRouteApplicableAt model) :
    context.EstablishedMagneticMassDeformationConsistencyAt model := by
  have result :=
    context.technical_route_establishes_mass_deformation_result applicable
  rcases applicable.2.2.2 result with ⟨evidence, notProof⟩
  rcases result with
    ⟨setup, calculations, ftermResponse, condensate, higgsing,
      reducedParameters, rankMatch⟩
  rcases setup with
    ⟨electricValid, magneticValid, proposal, massSelected,
      magneticDeformation⟩
  rcases calculations with
    ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
      reducedParametersCalculation, rankMatchCalculation⟩
  exact
    ⟨applicable.1, electricValid, magneticValid, proposal, massSelected,
      magneticDeformation, ftermCalculation, condensateCalculation,
      higgsingCalculation, reducedParametersCalculation,
      rankMatchCalculation, ftermResponse, condensate, higgsing,
      reducedParameters, rankMatch, evidence, notProof⟩

/-!
The complete raw mass-flow route structurally explains the selected
consistency phenomenon without consuming an established endpoint or a
prepackaged result. The proof executes each implication-valued calculation
stage in order, so the explanation is not supplied by dormant hypotheses.
-/
theorem
    applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (applicable : context.MagneticMassDeformationRouteApplicableAt model) :
    context.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedMagneticMassDeformationConstraint
      model.selectedMagneticMassDeformationConsistencyPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, calculation, scope⟩
    rcases calculation with
      ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
        reducedParametersCalculation, rankMatchCalculation⟩
    have ftermResponse := ftermCalculation setup
    have condensate := condensateCalculation setup ftermResponse
    have higgsing := higgsingCalculation setup condensate
    have reducedParameters :=
      reducedParametersCalculation setup higgsing
    have rankMatch :=
      rankMatchCalculation setup higgsing reducedParameters
    have result : candidate.MassDeformationResult :=
      ⟨setup,
        ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
          reducedParametersCalculation, rankMatchCalculation⟩,
        ftermResponse, condensate, higgsing, reducedParameters, rankMatch⟩
    rcases scope result with ⟨evidence, notProof⟩
    rcases setup with
      ⟨electricValid, magneticValid, proposal, massSelected,
        magneticDeformation⟩
    exact
      ⟨rfl, rfl, rfl,
        ⟨electricValid, magneticValid, proposal, massSelected,
          magneticDeformation, ftermCalculation, condensateCalculation,
          higgsingCalculation, reducedParametersCalculation,
          rankMatchCalculation, ftermResponse, condensate, higgsing,
          reducedParameters, rankMatch, evidence, notProof⟩⟩

/-!
A realized typed paper-local derivation and the complete raw mass-flow route
source-sensitively explain the selected consistency phenomenon. This does not
consume an established endpoint or an ordinary explanation wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_magnetic_mass_deformation_consistency_explanation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.MagneticMassDeformationRouteApplicableAt model) :
    context.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedMagneticMassDeformationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedMagneticMassDeformationConsistencyPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, calculation, scope⟩
    rcases calculation with
      ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
        reducedParametersCalculation, rankMatchCalculation⟩
    have ftermResponse := ftermCalculation setup
    have condensate := condensateCalculation setup ftermResponse
    have higgsing := higgsingCalculation setup condensate
    have reducedParameters :=
      reducedParametersCalculation setup higgsing
    have rankMatch :=
      rankMatchCalculation setup higgsing reducedParameters
    have result : candidate.MassDeformationResult :=
      ⟨setup,
        ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
          reducedParametersCalculation, rankMatchCalculation⟩,
        ftermResponse, condensate, higgsing, reducedParameters, rankMatch⟩
    rcases scope result with ⟨evidence, notProof⟩
    rcases setup with
      ⟨electricValid, magneticValid, proposal, massSelected,
        magneticDeformation⟩
    exact
      ⟨rfl, rfl, rfl,
        ⟨electricValid, magneticValid, proposal, massSelected,
          magneticDeformation, ftermCalculation, condensateCalculation,
          higgsingCalculation, reducedParametersCalculation,
          rankMatchCalculation, ftermResponse, condensate, higgsing,
          reducedParameters, rankMatch, evidence, notProof⟩⟩

/-- Source-sensitive explanation exposes its typed paper-local derivation. -/
theorem
    source_structural_magnetic_mass_deformation_consistency_explanation_exposes_derivation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_magnetic_mass_deformation_consistency_explanation_entails_ordinary_explanation
    (model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the selected direct consistency content. -/
theorem
    structural_magnetic_mass_deformation_consistency_explanation_exposes_nonvacuous_consistency
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (explanation :
      context.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
        model) :
    model.NonvacuousMagneticMassDeformationConsistencyAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedMagneticMassDeformationConsistencyPhenomenon ()
        explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish it. -/
theorem
    structural_magnetic_mass_deformation_consistency_explanation_entails_established_consistency
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (explanation :
      context.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
        model) :
    context.EstablishedMagneticMassDeformationConsistencyAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_establishes_mass_deformation_consistency
      satisfies.2.2.2

/--
An established consistency test exhibits its complete direct content rather
than leaving any calculation or scope bridge as an unexercised implication.
-/
theorem established_result_exhibits_nonvacuous_mass_deformation_consistency
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.NonvacuousMagneticMassDeformationConsistencyAt :=
  established.2

theorem established_result_exposes_mass_deformation_result
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.MassDeformationResult := by
  rcases established.2 with
    ⟨electricValid, magneticValid, proposal, massSelected,
      magneticDeformation, ftermCalculation, condensateCalculation,
      higgsingCalculation, reducedParametersCalculation,
      rankMatchCalculation, ftermResponse, condensate, higgsing,
      reducedParameters, rankMatch, _evidence, _notProof⟩
  exact
    ⟨⟨electricValid, magneticValid, proposal, massSelected,
        magneticDeformation⟩,
      ⟨ftermCalculation, condensateCalculation, higgsingCalculation,
        reducedParametersCalculation, rankMatchCalculation⟩,
      ftermResponse, condensate, higgsing, reducedParameters, rankMatch⟩

theorem established_result_retains_evidence_without_proof
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.massFlowSupportsProposalAt model.parameters model.regime ∧
      ¬model.massFlowProvesDualityAt model.parameters model.regime := by
  rcases established.2 with
    ⟨_electricValid, _magneticValid, _proposal, _massSelected,
      _magneticDeformation, _ftermCalculation, _condensateCalculation,
      _higgsingCalculation, _reducedParametersCalculation,
      _rankMatchCalculation, _ftermResponse, _condensate, _higgsing,
      _reducedParameters, _rankMatch, evidence, notProof⟩
  exact ⟨evidence, notProof⟩

theorem established_result_exposes_complete_route
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    context.MagneticMassDeformationRouteApplicableAt model := by
  have result :=
    context.established_result_exposes_mass_deformation_result established
  have scope :=
    context.established_result_retains_evidence_without_proof established
  exact ⟨established.1, result.1, result.2.1, fun _result => scope⟩

theorem established_result_exposes_selected_semantics
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    context.SelectedMassFlowSemanticsAt model :=
  established.1

theorem established_result_exposes_selected_setup
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.SelectedMassDeformationSetup :=
  (context.established_result_exposes_mass_deformation_result established).1

theorem established_result_exposes_fterm_calculation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.FtermResponseCalculation :=
  (context.established_result_exposes_mass_deformation_result established).2.1.1

theorem established_result_exposes_fterm_response
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.ftermResponseCalculatedAt
      model.mass model.condensate model.parameters model.regime :=
  (context.established_result_exposes_mass_deformation_result established).2.2.1

theorem established_result_exposes_condensate_calculation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.NonzeroCondensateCalculation :=
  (context.established_result_exposes_mass_deformation_result established).2.1.2.1

theorem established_result_exposes_nonzero_condensate
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.nonzeroCondensateEstablishedAt
      model.condensate model.parameters model.regime :=
  (context.established_result_exposes_mass_deformation_result established).2.2.2.1

theorem established_result_exposes_higgsing_calculation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.CondensateHiggsingCalculation :=
  (context.established_result_exposes_mass_deformation_result established).2.1.2.2.1

theorem established_result_exposes_higgsing
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.condensateHiggsesRankAt
      model.condensate model.originalMagneticRank model.rankDrop
        model.higgsedMagneticRank model.parameters model.regime :=
  (context.established_result_exposes_mass_deformation_result established).2.2.2.2.1

theorem established_result_exposes_reduced_parameters_calculation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.ReducedParametersCalculation :=
  (context.established_result_exposes_mass_deformation_result established).2.1.2.2.2.1

theorem established_result_exposes_reduced_parameters
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.reducedParametersCalculatedAt
      model.parameters model.reducedParameters model.regime :=
  (context.established_result_exposes_mass_deformation_result established).2.2.2.2.2.1

theorem established_result_exposes_rank_match_calculation
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.ReducedRankConsistencyCalculation :=
  (context.established_result_exposes_mass_deformation_result established).2.1.2.2.2.2

theorem established_result_exposes_reduced_rank_match
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.reducedRankMatchesDictionaryAt
      model.reducedParameters model.higgsedMagneticRank model.regime :=
  (context.established_result_exposes_mass_deformation_result established).2.2.2.2.2.2

theorem established_result_exposes_consistency_scope
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.ConsistencyScope :=
  (context.established_result_exposes_complete_route established).2.2.2

theorem established_result_exposes_consistency_evidence
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.massFlowSupportsProposalAt model.parameters model.regime :=
  (context.established_result_retains_evidence_without_proof established).1

theorem established_result_exposes_duality_nonproof
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    ¬model.massFlowProvesDualityAt model.parameters model.regime :=
  (context.established_result_retains_evidence_without_proof established).2

theorem established_result_exposes_condensate_higgsing_and_rank_match
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    model.nonzeroCondensateEstablishedAt
          model.condensate model.parameters model.regime ∧
      model.condensateHiggsesRankAt
          model.condensate model.originalMagneticRank model.rankDrop
            model.higgsedMagneticRank model.parameters model.regime ∧
        model.reducedRankMatchesDictionaryAt
          model.reducedParameters model.higgsedMagneticRank model.regime :=
  let result :=
    context.established_result_exposes_mass_deformation_result established
  ⟨result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.2⟩

theorem established_result_realizes_every_shared_claim
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have route := context.established_result_exposes_complete_route established
  have result :=
    context.established_result_exposes_mass_deformation_result established
  have scope :=
    context.established_result_retains_evidence_without_proof established
  intro claim
  cases claim with
  | selectedMassFlowSemantics => exact established.1
  | validElectricAndMagneticDescriptions =>
      exact ⟨result.1.1, result.1.2.1⟩
  | proposedMagneticEquivalence => exact result.1.2.2.1
  | selectedOneFlavorMass => exact result.1.2.2.2.1
  | selectedMagneticDeformation => exact result.1.2.2.2.2
  | ftermResponseCalculation => exact result.2.1.1
  | calculatedFtermResponse => exact result.2.2.1
  | nonzeroCondensateCalculation => exact result.2.1.2.1
  | establishedNonzeroCondensate => exact result.2.2.2.1
  | condensateHiggsingCalculation => exact result.2.1.2.2.1
  | condensateHiggsing => exact result.2.2.2.2.1
  | reducedParametersCalculation => exact result.2.1.2.2.2.1
  | reducedParameterCalculation => exact result.2.2.2.2.2.1
  | reducedRankConsistencyCalculation => exact result.2.1.2.2.2.2
  | reducedRankConsistency => exact result.2.2.2.2.2.2
  | consistencyEvidence => exact scope.1
  | dualityNonproof => exact scope.2
  | routeApplicable => exact route
  | nonvacuousMassDeformationConsistency => exact established.2
  | establishedMassDeformationConsistency => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime)
    {theory : Theory} {world : World}
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (selected : context.SelectedMassFlowSemanticsAt model)
    (theoryUse :
      interpretation.theoryUsesMagneticMassDeformationModel theory model)
    (worldRepresentation :
      interpretation.magneticMassDeformationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (massDeformationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (massDeformationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selected, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_mass_flow_semantics
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime}
    {theory : Theory} {world : World}
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedMassFlowSemanticsAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime)
    {theory : Theory} {world : World}
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (established :
      context.EstablishedMagneticMassDeformationConsistencyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedMagneticMassDeformationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_result_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : MagneticMassDeformationInterpretation
      Theory World Description Parameter Mass Condensate Regime)
    {theory : Theory} {world : World}
    {model : MagneticMassDeformationModel
      Description Parameter Mass Condensate Regime}
    (grounded : context.TheoryModelGroundedMagneticMassDeformationAt
      interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (massDeformationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (massDeformationWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_result_realizes_every_shared_claim grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def selectedWithoutFtermContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 1
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => False
  nonzeroCondensateEstablishedAt := fun _ _ _ => False
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => False
  reducedParametersCalculatedAt := fun _ _ _ => False
  reducedRankMatchesDictionaryAt := fun _ _ _ => False
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def selectedWithoutFtermModel := selectedWithoutFtermContext.selectedModel

theorem selected_mass_deformation_does_not_supply_fterm_response :
    selectedWithoutFtermContext.SelectedMassFlowSemanticsAt
        selectedWithoutFtermModel ∧
      selectedWithoutFtermModel.SelectedMassDeformationSetup ∧
        ¬selectedWithoutFtermModel.FtermResponseCalculation ∧
          ¬selectedWithoutFtermModel.MassDeformationCalculation ∧
            ¬selectedWithoutFtermContext.MagneticMassDeformationRouteApplicableAt
                selectedWithoutFtermModel ∧
              ¬selectedWithoutFtermContext.EstablishedMagneticMassDeformationConsistencyAt
                selectedWithoutFtermModel := by
  simp [selectedWithoutFtermContext, selectedWithoutFtermModel,
    SelectedMassFlowSemanticsAt, SelectedMassDeformationSetupAt,
    MassDeformationCalculationAt,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt, selectedModel, modelAt]

def ftermWithoutCondensateContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 1
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => False
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => False
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def ftermWithoutCondensateModel := ftermWithoutCondensateContext.selectedModel

theorem calculated_fterm_response_does_not_supply_nonzero_condensate :
    ftermWithoutCondensateModel.SelectedMassDeformationSetup ∧
      ftermWithoutCondensateModel.FtermResponseCalculation ∧
        ftermWithoutCondensateModel.ftermResponseCalculatedAt
            ftermWithoutCondensateModel.mass
            ftermWithoutCondensateModel.condensate
            ftermWithoutCondensateModel.parameters
            ftermWithoutCondensateModel.regime ∧
          ¬ftermWithoutCondensateModel.NonzeroCondensateCalculation ∧
            ¬ftermWithoutCondensateModel.nonzeroCondensateEstablishedAt
                ftermWithoutCondensateModel.condensate
                ftermWithoutCondensateModel.parameters
                ftermWithoutCondensateModel.regime ∧
              ¬ftermWithoutCondensateContext.MagneticMassDeformationRouteApplicableAt
                  ftermWithoutCondensateModel ∧
                ¬ftermWithoutCondensateContext.EstablishedMagneticMassDeformationConsistencyAt
                  ftermWithoutCondensateModel := by
  simp [ftermWithoutCondensateContext, ftermWithoutCondensateModel,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt, selectedModel, modelAt]

def condensateWithoutHiggsingContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 2
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 1
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => False
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def condensateWithoutHiggsingModel :=
  condensateWithoutHiggsingContext.selectedModel

theorem nonzero_condensate_does_not_supply_higgsing :
    condensateWithoutHiggsingModel.SelectedMassDeformationSetup ∧
      condensateWithoutHiggsingModel.FtermResponseCalculation ∧
        condensateWithoutHiggsingModel.NonzeroCondensateCalculation ∧
          condensateWithoutHiggsingModel.nonzeroCondensateEstablishedAt
              condensateWithoutHiggsingModel.condensate
              condensateWithoutHiggsingModel.parameters
              condensateWithoutHiggsingModel.regime ∧
            ¬condensateWithoutHiggsingModel.CondensateHiggsingCalculation ∧
              ¬condensateWithoutHiggsingContext.MagneticMassDeformationRouteApplicableAt
                  condensateWithoutHiggsingModel ∧
                ¬condensateWithoutHiggsingContext.EstablishedMagneticMassDeformationConsistencyAt
                  condensateWithoutHiggsingModel := by
  simp [condensateWithoutHiggsingContext, condensateWithoutHiggsingModel,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt, selectedModel, modelAt]

def higgsingWithoutReducedParametersContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 2
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 1
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => True
  reducedParametersCalculatedAt := fun _ _ _ => False
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def higgsingWithoutReducedParametersModel :=
  higgsingWithoutReducedParametersContext.selectedModel

theorem condensate_higgsing_does_not_supply_reduced_parameters :
    higgsingWithoutReducedParametersModel.SelectedMassDeformationSetup ∧
      higgsingWithoutReducedParametersModel.FtermResponseCalculation ∧
        higgsingWithoutReducedParametersModel.NonzeroCondensateCalculation ∧
          higgsingWithoutReducedParametersModel.CondensateHiggsingCalculation ∧
            higgsingWithoutReducedParametersModel.condensateHiggsesRankAt
                higgsingWithoutReducedParametersModel.condensate
                higgsingWithoutReducedParametersModel.originalMagneticRank
                higgsingWithoutReducedParametersModel.rankDrop
                higgsingWithoutReducedParametersModel.higgsedMagneticRank
                higgsingWithoutReducedParametersModel.parameters
                higgsingWithoutReducedParametersModel.regime ∧
              ¬higgsingWithoutReducedParametersModel.ReducedParametersCalculation ∧
                ¬higgsingWithoutReducedParametersContext.MagneticMassDeformationRouteApplicableAt
                    higgsingWithoutReducedParametersModel ∧
                  ¬higgsingWithoutReducedParametersContext.EstablishedMagneticMassDeformationConsistencyAt
                    higgsingWithoutReducedParametersModel := by
  simp [higgsingWithoutReducedParametersContext,
    higgsingWithoutReducedParametersModel,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt, selectedModel, modelAt]

def higgsingWithoutRankMatchContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 2
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 1
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => True
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => False
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def higgsingWithoutRankMatchModel :=
  higgsingWithoutRankMatchContext.selectedModel

theorem condensate_higgsing_does_not_supply_reduced_rank_match :
    higgsingWithoutRankMatchModel.SelectedMassDeformationSetup ∧
      higgsingWithoutRankMatchModel.FtermResponseCalculation ∧
        higgsingWithoutRankMatchModel.NonzeroCondensateCalculation ∧
          higgsingWithoutRankMatchModel.CondensateHiggsingCalculation ∧
            higgsingWithoutRankMatchModel.ReducedParametersCalculation ∧
              higgsingWithoutRankMatchModel.reducedParametersCalculatedAt
                  higgsingWithoutRankMatchModel.parameters
                  higgsingWithoutRankMatchModel.reducedParameters
                  higgsingWithoutRankMatchModel.regime ∧
                ¬higgsingWithoutRankMatchModel.ReducedRankConsistencyCalculation ∧
                  ¬higgsingWithoutRankMatchModel.reducedRankMatchesDictionaryAt
                        higgsingWithoutRankMatchModel.reducedParameters
                        higgsingWithoutRankMatchModel.higgsedMagneticRank
                        higgsingWithoutRankMatchModel.regime ∧
                    ¬higgsingWithoutRankMatchContext.MagneticMassDeformationRouteApplicableAt
                          higgsingWithoutRankMatchModel ∧
                      ¬higgsingWithoutRankMatchContext.EstablishedMagneticMassDeformationConsistencyAt
                          higgsingWithoutRankMatchModel := by
  simp [higgsingWithoutRankMatchContext, higgsingWithoutRankMatchModel,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt, selectedModel, modelAt]

def completedContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 2
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 1
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => True
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def completedModel := completedContext.selectedModel

def technicalWithoutEvidenceContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit :=
  { completedContext with
      massFlowSupportsProposalAt := fun _ _ => False }

def technicalWithoutEvidenceModel :=
  technicalWithoutEvidenceContext.selectedModel

theorem completed_mass_deformation_does_not_supply_consistency_evidence :
    technicalWithoutEvidenceContext.SelectedMassFlowSemanticsAt
        technicalWithoutEvidenceModel ∧
      technicalWithoutEvidenceContext.MassDeformationResultAt
          technicalWithoutEvidenceModel ∧
        ¬technicalWithoutEvidenceModel.massFlowSupportsProposalAt
            technicalWithoutEvidenceModel.parameters
            technicalWithoutEvidenceModel.regime ∧
          ¬technicalWithoutEvidenceModel.ConsistencyScope ∧
            ¬technicalWithoutEvidenceContext.MagneticMassDeformationRouteApplicableAt
                  technicalWithoutEvidenceModel ∧
              ¬technicalWithoutEvidenceContext.EstablishedMagneticMassDeformationConsistencyAt
                  technicalWithoutEvidenceModel := by
  simp [technicalWithoutEvidenceContext, technicalWithoutEvidenceModel,
    completedContext, SelectedMassFlowSemanticsAt, selectedModel, modelAt,
    MassDeformationResultAt, ConsistencyScopeAt,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.MassDeformationResult,
    MagneticMassDeformationModel.ConsistencyScope,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt]

def evidenceWithoutNonproofContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit :=
  { completedContext with massFlowProvesDualityAt := fun _ _ => True }

def evidenceWithoutNonproofModel :=
  evidenceWithoutNonproofContext.selectedModel

theorem consistency_evidence_does_not_supply_duality_nonproof :
    evidenceWithoutNonproofContext.MassDeformationResultAt
        evidenceWithoutNonproofModel ∧
      evidenceWithoutNonproofModel.massFlowSupportsProposalAt
          evidenceWithoutNonproofModel.parameters
          evidenceWithoutNonproofModel.regime ∧
        ¬(¬evidenceWithoutNonproofModel.massFlowProvesDualityAt
            evidenceWithoutNonproofModel.parameters
            evidenceWithoutNonproofModel.regime) ∧
          ¬evidenceWithoutNonproofModel.ConsistencyScope ∧
            ¬evidenceWithoutNonproofContext.MagneticMassDeformationRouteApplicableAt
                  evidenceWithoutNonproofModel ∧
              ¬evidenceWithoutNonproofContext.EstablishedMagneticMassDeformationConsistencyAt
                  evidenceWithoutNonproofModel := by
  simp [evidenceWithoutNonproofContext, evidenceWithoutNonproofModel,
    completedContext, selectedModel, modelAt, MassDeformationResultAt,
    ConsistencyScopeAt,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.MassDeformationResult,
    MagneticMassDeformationModel.ConsistencyScope,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MassDeformationCalculationAt, MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt]

def completedResult :
    completedContext.EstablishedMagneticMassDeformationConsistencyAt
      completedModel :=
  completedContext.applicable_route_establishes_mass_deformation_consistency
    ⟨rfl,
      by simp [completedContext, completedModel,
        SelectedMassDeformationSetupAt,
        MagneticMassDeformationModel.SelectedMassDeformationSetup,
        selectedModel, modelAt],
      by simp [completedContext, completedModel,
        MassDeformationCalculationAt,
        MagneticMassDeformationModel.FtermResponseCalculation,
        MagneticMassDeformationModel.NonzeroCondensateCalculation,
        MagneticMassDeformationModel.CondensateHiggsingCalculation,
        MagneticMassDeformationModel.ReducedParametersCalculation,
        MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
        MagneticMassDeformationModel.MassDeformationCalculation,
        selectedModel, modelAt],
      by simp [completedContext, completedModel, ConsistencyScopeAt,
        MagneticMassDeformationModel.ConsistencyScope,
        MagneticMassDeformationModel.MassDeformationResult,
        MagneticMassDeformationModel.FtermResponseCalculation,
        MagneticMassDeformationModel.NonzeroCondensateCalculation,
        MagneticMassDeformationModel.CondensateHiggsingCalculation,
        MagneticMassDeformationModel.ReducedParametersCalculation,
        MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
        MagneticMassDeformationModel.MassDeformationCalculation,
        MagneticMassDeformationModel.SelectedMassDeformationSetup,
        selectedModel, modelAt]⟩

theorem completed_mass_flow_exhibits_nonvacuous_consistency :
    completedModel.NonvacuousMagneticMassDeformationConsistencyAt :=
  completedContext
    |>.established_result_exhibits_nonvacuous_mass_deformation_consistency
      completedResult

theorem
    completed_route_realizes_structural_magnetic_mass_deformation_consistency_explanation :
    completedContext.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
  exact
    completedContext.established_result_exposes_complete_route
      completedResult

/-!
A completed mass-flow result, reconstructed route, and ordinary structural
explanation do not manufacture the paper-local derivation that produced the
rank drop. This matters because fundamental one-color and adjoint-chain
Higgsing instantiate the same shared framework with different source logic.
-/
theorem
    completed_mass_flow_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedMagneticMassDeformationConsistencyAt
        completedModel ∧
      completedContext.MagneticMassDeformationRouteApplicableAt
          completedModel ∧
        completedContext.DirectStructuralMagneticMassDeformationConsistencyExplanationAt
            completedModel ∧
          ¬(completedContext
            |>.DirectSourceStructuralMagneticMassDeformationConsistencyExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  have route :=
    completedContext.established_result_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_magnetic_mass_deformation_consistency_explanation
        route
  refine ⟨completedResult, route, ordinary, ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_magnetic_mass_deformation_consistency_explanation_exposes_derivation
        completedModel sourced

def directOutputsAtUnselectedDescriptionContext :
    MagneticMassDeformationContext Bool Unit Unit Unit Unit where
  selectedElectricDescription := false
  selectedMagneticDescription := true
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 2
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 1
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt := fun _ _ _ _ => True
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => True
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def directOutputsOnUnselectedDescriptionModel :
    MagneticMassDeformationModel Bool Unit Unit Unit Unit :=
  { directOutputsAtUnselectedDescriptionContext.selectedModel with
      electricDescription := true }

def directOutputsAcceptingInterpretation :
    MagneticMassDeformationInterpretation
      Unit Unit Bool Unit Unit Unit Unit where
  theoryUsesMagneticMassDeformationModel := fun _ _ => True
  magneticMassDeformationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem direct_mass_flow_outputs_without_context_selection_cannot_ground :
    (directOutputsOnUnselectedDescriptionModel
        |>.NonvacuousMagneticMassDeformationConsistencyAt) ∧
      (¬directOutputsAtUnselectedDescriptionContext.SelectedMassFlowSemanticsAt
        directOutputsOnUnselectedDescriptionModel) ∧
      (¬(directOutputsAtUnselectedDescriptionContext
        |>.EstablishedMagneticMassDeformationConsistencyAt
          directOutputsOnUnselectedDescriptionModel)) ∧
        ¬directOutputsAtUnselectedDescriptionContext.TheoryModelGroundingAt
          directOutputsAcceptingInterpretation () ()
            directOutputsOnUnselectedDescriptionModel := by
  have direct :
      directOutputsOnUnselectedDescriptionModel
        |>.NonvacuousMagneticMassDeformationConsistencyAt := by
    simp [MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
      MagneticMassDeformationModel.SelectedMassDeformationSetup,
      MagneticMassDeformationModel.FtermResponseCalculation,
      MagneticMassDeformationModel.NonzeroCondensateCalculation,
      MagneticMassDeformationModel.CondensateHiggsingCalculation,
      MagneticMassDeformationModel.ReducedParametersCalculation,
      MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
      directOutputsOnUnselectedDescriptionModel,
      directOutputsAtUnselectedDescriptionContext, selectedModel, modelAt]
  have unselected :
      ¬directOutputsAtUnselectedDescriptionContext.SelectedMassFlowSemanticsAt
        directOutputsOnUnselectedDescriptionModel := by
    intro selected
    have electricDescriptionEquality :=
      congrArg (fun model => model.electricDescription) selected
    simp [directOutputsOnUnselectedDescriptionModel,
      directOutputsAtUnselectedDescriptionContext, selectedModel, modelAt]
      at electricDescriptionEquality
  refine ⟨direct, unselected, (fun established => unselected established.1), ?_⟩
  intro grounding
  exact unselected
    (directOutputsAtUnselectedDescriptionContext
      |>.theory_model_grounding_exposes_selected_mass_flow_semantics
        grounding)

def outputsWithoutSetupContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit :=
  { completedContext with validity := { validAt := fun _ _ => False } }

def outputsWithoutSetupModel := outputsWithoutSetupContext.selectedModel

theorem completed_mass_flow_outputs_without_setup_do_not_reconstruct_route :
    outputsWithoutSetupContext.SelectedMassFlowSemanticsAt
        outputsWithoutSetupModel ∧
      ¬outputsWithoutSetupModel.SelectedMassDeformationSetup ∧
        outputsWithoutSetupModel.MassDeformationCalculation ∧
          outputsWithoutSetupModel.ConsistencyScope ∧
            outputsWithoutSetupModel.ftermResponseCalculatedAt
                outputsWithoutSetupModel.mass
                outputsWithoutSetupModel.condensate
                outputsWithoutSetupModel.parameters
                outputsWithoutSetupModel.regime ∧
              outputsWithoutSetupModel.nonzeroCondensateEstablishedAt
                  outputsWithoutSetupModel.condensate
                  outputsWithoutSetupModel.parameters
                  outputsWithoutSetupModel.regime ∧
                outputsWithoutSetupModel.condensateHiggsesRankAt
                    outputsWithoutSetupModel.condensate
                    outputsWithoutSetupModel.originalMagneticRank
                    outputsWithoutSetupModel.rankDrop
                    outputsWithoutSetupModel.higgsedMagneticRank
                    outputsWithoutSetupModel.parameters
                    outputsWithoutSetupModel.regime ∧
                  outputsWithoutSetupModel.reducedParametersCalculatedAt
                      outputsWithoutSetupModel.parameters
                      outputsWithoutSetupModel.reducedParameters
                      outputsWithoutSetupModel.regime ∧
                    outputsWithoutSetupModel.reducedRankMatchesDictionaryAt
                        outputsWithoutSetupModel.reducedParameters
                        outputsWithoutSetupModel.higgsedMagneticRank
                        outputsWithoutSetupModel.regime ∧
                      outputsWithoutSetupModel.massFlowSupportsProposalAt
                          outputsWithoutSetupModel.parameters
                          outputsWithoutSetupModel.regime ∧
                        ¬outputsWithoutSetupModel.massFlowProvesDualityAt
                            outputsWithoutSetupModel.parameters
                            outputsWithoutSetupModel.regime ∧
                          ¬outputsWithoutSetupContext.MagneticMassDeformationRouteApplicableAt
                                outputsWithoutSetupModel ∧
                            ¬outputsWithoutSetupContext.EstablishedMagneticMassDeformationConsistencyAt
                                outputsWithoutSetupModel ∧
                              ¬outputsWithoutSetupModel.NonvacuousMagneticMassDeformationConsistencyAt := by
  simp [outputsWithoutSetupContext, outputsWithoutSetupModel,
    completedContext, SelectedMassFlowSemanticsAt, selectedModel, modelAt,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.MassDeformationCalculation,
    MagneticMassDeformationModel.MassDeformationResult,
    MagneticMassDeformationModel.ConsistencyScope,
    MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
      SelectedMassDeformationSetupAt, MassDeformationCalculationAt,
      ConsistencyScopeAt,
    MagneticMassDeformationRouteApplicableAt,
    EstablishedMagneticMassDeformationConsistencyAt]

def allClaimsDeclaredTrue :
    MagneticMassDeformationInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMagneticMassDeformationModel := fun _ _ => True
  magneticMassDeformationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutRouteContext :
    MagneticMassDeformationContext Unit Unit Unit Unit Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := ()
  selectedOriginalMagneticRank := 1
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 0
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  proposedEquivalentAt := fun _ _ _ _ => False
  oneFlavorMassSelectedAt := fun _ _ _ => False
  magneticDeformationSelectedAt := fun _ _ _ => False
  ftermResponseCalculatedAt := fun _ _ _ _ => False
  nonzeroCondensateEstablishedAt := fun _ _ _ => False
  condensateHiggsesRankAt := fun _ _ _ _ _ _ => False
  reducedParametersCalculatedAt := fun _ _ _ => False
  reducedRankMatchesDictionaryAt := fun _ _ _ => False
  massFlowSupportsProposalAt := fun _ _ => False
  massFlowProvesDualityAt := fun _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue rfl trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_mass_deformation_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.MagneticMassDeformationRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact route.2.1.1

def rejectingInterpretation :
    MagneticMassDeformationInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesMagneticMassDeformationModel := fun _ _ => False
  magneticMassDeformationModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_mass_flow_does_not_supply_theory_model_grounding :
    completedContext.EstablishedMagneticMassDeformationConsistencyAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

theorem theory_and_world_claims_do_not_reconstruct_fterm_response :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.MassDeformationResultAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  simp [groundingWithoutRouteContext, groundingWithoutRouteModel,
    MassDeformationResultAt,
    MagneticMassDeformationModel.MassDeformationResult,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    selectedModel, modelAt]

def physicalDataSensitiveContext :
    MagneticMassDeformationContext Unit Unit Unit Bool Unit where
  selectedElectricDescription := ()
  selectedMagneticDescription := ()
  selectedParameters := ()
  selectedReducedParameters := ()
  selectedMass := ()
  selectedCondensate := false
  selectedOriginalMagneticRank := 3
  selectedRankDrop := 1
  selectedHiggsedMagneticRank := 2
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  proposedEquivalentAt := fun _ _ _ _ => True
  oneFlavorMassSelectedAt := fun _ _ _ => True
  magneticDeformationSelectedAt := fun _ _ _ => True
  ftermResponseCalculatedAt :=
    fun _ condensate _ _ => condensate = false
  nonzeroCondensateEstablishedAt := fun _ _ _ => True
  condensateHiggsesRankAt :=
    fun condensate originalRank rankDrop higgsedRank _ _ =>
      condensate = false ∧ originalRank = 3 ∧ rankDrop = 1 ∧
        higgsedRank = 2
  reducedParametersCalculatedAt := fun _ _ _ => True
  reducedRankMatchesDictionaryAt := fun _ _ _ => True
  massFlowSupportsProposalAt := fun _ _ => True
  massFlowProvesDualityAt := fun _ _ => False

def physicalDataSensitiveModel := physicalDataSensitiveContext.selectedModel

def changedRouteCondensateModel :=
  { physicalDataSensitiveModel with condensate := true }

def changedRouteOriginalRankModel :=
  { physicalDataSensitiveModel with originalMagneticRank := 4 }

def changedRouteRankDropModel :=
  { physicalDataSensitiveModel with rankDrop := 2 }

def changedRouteHiggsedRankModel :=
  { physicalDataSensitiveModel with higgsedMagneticRank := 1 }

theorem condensate_and_rank_data_are_semantically_active :
    physicalDataSensitiveModel.FtermResponseCalculation ∧
      physicalDataSensitiveModel.CondensateHiggsingCalculation ∧
        ¬changedRouteCondensateModel.FtermResponseCalculation ∧
          ¬changedRouteCondensateModel.CondensateHiggsingCalculation ∧
            ¬changedRouteOriginalRankModel.CondensateHiggsingCalculation ∧
              ¬changedRouteRankDropModel.CondensateHiggsingCalculation ∧
                ¬changedRouteHiggsedRankModel.CondensateHiggsingCalculation := by
  simp [MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    physicalDataSensitiveModel, physicalDataSensitiveContext, selectedModel,
    modelAt, changedRouteCondensateModel, changedRouteOriginalRankModel,
    changedRouteRankDropModel, changedRouteHiggsedRankModel]

namespace ModelSensitivity

def sensitivityContext :
    MagneticMassDeformationContext Bool Bool Bool Bool Bool where
  selectedElectricDescription := false
  selectedMagneticDescription := false
  selectedParameters := false
  selectedReducedParameters := false
  selectedMass := false
  selectedCondensate := false
  selectedOriginalMagneticRank := 0
  selectedRankDrop := 0
  selectedHiggsedMagneticRank := 0
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  proposedEquivalentAt :=
    fun electricDescription magneticDescription parameters regime =>
      electricDescription = false ∧ magneticDescription = false ∧
        parameters = false ∧ regime = false
  oneFlavorMassSelectedAt := fun mass parameters regime =>
    mass = false ∧ parameters = false ∧ regime = false
  magneticDeformationSelectedAt := fun mass parameters regime =>
    mass = false ∧ parameters = false ∧ regime = false
  ftermResponseCalculatedAt := fun mass condensate parameters regime =>
    mass = false ∧ condensate = false ∧
      parameters = false ∧ regime = false
  nonzeroCondensateEstablishedAt := fun condensate parameters regime =>
    condensate = false ∧ parameters = false ∧ regime = false
  condensateHiggsesRankAt :=
    fun condensate originalRank rankDrop higgsedRank parameters regime =>
      condensate = false ∧ originalRank = 0 ∧ rankDrop = 0 ∧
        higgsedRank = 0 ∧ parameters = false ∧ regime = false
  reducedParametersCalculatedAt := fun parameters reducedParameters regime =>
    parameters = false ∧ reducedParameters = false ∧ regime = false
  reducedRankMatchesDictionaryAt := fun reducedParameters rank regime =>
    reducedParameters = false ∧ rank = 0 ∧ regime = false
  massFlowSupportsProposalAt := fun parameters regime =>
    parameters = false ∧ regime = false
  massFlowProvesDualityAt := fun parameters regime =>
    parameters = true ∨ regime = true

def sensitivityModel := sensitivityContext.selectedModel

def changedElectricDescriptionModel :=
  { sensitivityModel with electricDescription := true }
def changedMagneticDescriptionModel :=
  { sensitivityModel with magneticDescription := true }
def changedParametersModel := { sensitivityModel with parameters := true }
def changedReducedParametersModel :=
  { sensitivityModel with reducedParameters := true }
def changedMassModel := { sensitivityModel with mass := true }
def changedCondensateModel := { sensitivityModel with condensate := true }
def changedOriginalRankModel :=
  { sensitivityModel with originalMagneticRank := 1 }
def changedRankDropModel := { sensitivityModel with rankDrop := 1 }
def changedHiggsedRankModel :=
  { sensitivityModel with higgsedMagneticRank := 1 }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem all_ten_selected_indices_are_observable :
    sensitivityContext.SelectedMassFlowSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedElectricDescriptionModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedMagneticDescriptionModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedParametersModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedReducedParametersModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedMassModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedCondensateModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedOriginalRankModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedRankDropModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedHiggsedRankModel) ∧
      ¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.electricDescription) selected
    simp [changedElectricDescriptionModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.magneticDescription) selected
    simp [changedMagneticDescriptionModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.parameters) selected
    simp [changedParametersModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.reducedParameters) selected
    simp [changedReducedParametersModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.mass) selected
    simp [changedMassModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.condensate) selected
    simp [changedCondensateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.originalMagneticRank) selected
    simp [changedOriginalRankModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.rankDrop) selected
    simp [changedRankDropModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.higgsedMagneticRank) selected
    simp [changedHiggsedRankModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedMassFlowSemanticsAt at selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedProposalModel :=
  { sensitivityModel with proposedEquivalentAt := fun _ _ _ _ => False }
def changedMassSelectionModel :=
  { sensitivityModel with oneFlavorMassSelectedAt := fun _ _ _ => False }
def changedMagneticDeformationModel :=
  { sensitivityModel with magneticDeformationSelectedAt :=
      fun _ _ _ => False }
def changedFtermModel :=
  { sensitivityModel with ftermResponseCalculatedAt :=
      fun _ _ _ _ => False }
def changedCondensateRelationModel :=
  { sensitivityModel with nonzeroCondensateEstablishedAt :=
      fun _ _ _ => False }
def changedHiggsingRelationModel :=
  { sensitivityModel with condensateHiggsesRankAt :=
      fun _ _ _ _ _ _ => False }
def changedReducedParametersRelationModel :=
  { sensitivityModel with reducedParametersCalculatedAt :=
      fun _ _ _ => False }
def changedRankMatchModel :=
  { sensitivityModel with reducedRankMatchesDictionaryAt :=
      fun _ _ _ => False }
def changedEvidenceModel :=
  { sensitivityModel with massFlowSupportsProposalAt := fun _ _ => False }
def changedProofRelationModel :=
  { sensitivityModel with massFlowProvesDualityAt := fun _ _ => True }

private theorem changed_relation_breaks_selected_semantics
    (changed : MagneticMassDeformationModel Bool Bool Bool Bool Bool)
    (observe :
      MagneticMassDeformationModel Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue :
      observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedMassFlowSemanticsAt changed := by
  intro selected
  apply changedFalse
  rw [selected]
  exact selectedTrue

theorem all_eleven_relation_families_are_observable :
    ¬sensitivityContext.SelectedMassFlowSemanticsAt changedValidityModel ∧
      ¬sensitivityContext.SelectedMassFlowSemanticsAt changedProposalModel ∧
        ¬sensitivityContext.SelectedMassFlowSemanticsAt
            changedMassSelectionModel ∧
          ¬sensitivityContext.SelectedMassFlowSemanticsAt
              changedMagneticDeformationModel ∧
            ¬sensitivityContext.SelectedMassFlowSemanticsAt
                changedFtermModel ∧
              ¬sensitivityContext.SelectedMassFlowSemanticsAt
                  changedCondensateRelationModel ∧
                ¬sensitivityContext.SelectedMassFlowSemanticsAt
                    changedHiggsingRelationModel ∧
                  ¬sensitivityContext.SelectedMassFlowSemanticsAt
                      changedReducedParametersRelationModel ∧
                    ¬sensitivityContext.SelectedMassFlowSemanticsAt
                        changedRankMatchModel ∧
                      ¬sensitivityContext.SelectedMassFlowSemanticsAt
                          changedEvidenceModel ∧
                        ¬sensitivityContext.SelectedMassFlowSemanticsAt
                          changedProofRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedProposalModel
        (fun model => model.proposedEquivalentAt false false false false)
    · simp [changedProposalModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMassSelectionModel
        (fun model => model.oneFlavorMassSelectedAt false false false)
    · simp [changedMassSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMagneticDeformationModel
        (fun model => model.magneticDeformationSelectedAt false false false)
    · simp [changedMagneticDeformationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedFtermModel
        (fun model => model.ftermResponseCalculatedAt
          false false false false)
    · simp [changedFtermModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedCondensateRelationModel
        (fun model => model.nonzeroCondensateEstablishedAt false false false)
    · simp [changedCondensateRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedHiggsingRelationModel
        (fun model => model.condensateHiggsesRankAt
          false 0 0 0 false false)
    · simp [changedHiggsingRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedReducedParametersRelationModel
        (fun model => model.reducedParametersCalculatedAt false false false)
    · simp [changedReducedParametersRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedRankMatchModel
        (fun model => model.reducedRankMatchesDictionaryAt false 0 false)
    · simp [changedRankMatchModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedEvidenceModel
        (fun model => model.massFlowSupportsProposalAt false false)
    · simp [changedEvidenceModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedProofRelationModel
        (fun model => ¬model.massFlowProvesDualityAt false false)
    · simp [changedProofRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]

theorem all_twenty_one_model_components_are_observable :
    (sensitivityContext.SelectedMassFlowSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedElectricDescriptionModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedMagneticDescriptionModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedParametersModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedReducedParametersModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt changedMassModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedCondensateModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedOriginalRankModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedRankDropModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt
        changedHiggsedRankModel) ∧
      ¬sensitivityContext.SelectedMassFlowSemanticsAt changedRegimeModel) ∧
      (¬sensitivityContext.SelectedMassFlowSemanticsAt changedValidityModel ∧
        ¬sensitivityContext.SelectedMassFlowSemanticsAt changedProposalModel ∧
          ¬sensitivityContext.SelectedMassFlowSemanticsAt
              changedMassSelectionModel ∧
            ¬sensitivityContext.SelectedMassFlowSemanticsAt
                changedMagneticDeformationModel ∧
              ¬sensitivityContext.SelectedMassFlowSemanticsAt
                  changedFtermModel ∧
                ¬sensitivityContext.SelectedMassFlowSemanticsAt
                    changedCondensateRelationModel ∧
                  ¬sensitivityContext.SelectedMassFlowSemanticsAt
                      changedHiggsingRelationModel ∧
                    ¬sensitivityContext.SelectedMassFlowSemanticsAt
                        changedReducedParametersRelationModel ∧
                      ¬sensitivityContext.SelectedMassFlowSemanticsAt
                          changedRankMatchModel ∧
                        ¬sensitivityContext.SelectedMassFlowSemanticsAt
                            changedEvidenceModel ∧
                          ¬sensitivityContext.SelectedMassFlowSemanticsAt
                            changedProofRelationModel) :=
  ⟨all_ten_selected_indices_are_observable,
    all_eleven_relation_families_are_observable⟩

theorem sensitivity_model_realizes_nonvacuous_mass_deformation_consistency :
    sensitivityModel.NonvacuousMagneticMassDeformationConsistencyAt := by
  simp [MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem all_ten_selected_indices_directly_change_nonvacuous_mass_deformation_consistency :
    sensitivityModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedElectricDescriptionModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedMagneticDescriptionModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedParametersModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedReducedParametersModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedMassModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedCondensateModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedOriginalRankModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedRankDropModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedHiggsedRankModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedRegimeModel.NonvacuousMagneticMassDeformationConsistencyAt := by
  simp [MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    changedElectricDescriptionModel, changedMagneticDescriptionModel,
    changedParametersModel, changedReducedParametersModel, changedMassModel,
    changedCondensateModel, changedOriginalRankModel, changedRankDropModel,
    changedHiggsedRankModel, changedRegimeModel, sensitivityModel,
    sensitivityContext, selectedModel, modelAt]

theorem all_eleven_relation_families_directly_change_nonvacuous_mass_deformation_consistency :
    sensitivityModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedValidityModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedProposalModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedMassSelectionModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedMagneticDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedFtermModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedCondensateRelationModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedHiggsingRelationModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedReducedParametersRelationModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedRankMatchModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedEvidenceModel.NonvacuousMagneticMassDeformationConsistencyAt ∧
      ¬changedProofRelationModel.NonvacuousMagneticMassDeformationConsistencyAt := by
  simp [MagneticMassDeformationModel.NonvacuousMagneticMassDeformationConsistencyAt,
    MagneticMassDeformationModel.FtermResponseCalculation,
    MagneticMassDeformationModel.NonzeroCondensateCalculation,
    MagneticMassDeformationModel.CondensateHiggsingCalculation,
    MagneticMassDeformationModel.ReducedParametersCalculation,
    MagneticMassDeformationModel.ReducedRankConsistencyCalculation,
    MagneticMassDeformationModel.SelectedMassDeformationSetup,
    changedValidityModel, changedProposalModel, changedMassSelectionModel,
    changedMagneticDeformationModel, changedFtermModel,
    changedCondensateRelationModel, changedHiggsingRelationModel,
    changedReducedParametersRelationModel, changedRankMatchModel,
    changedEvidenceModel, changedProofRelationModel, sensitivityModel,
    sensitivityContext, selectedModel, modelAt]

end ModelSensitivity

inductive PhysicalMagneticMassDeformationSource where
  | seiberg1994FundamentalSQCD
  | kutasovSchwimmer1995AdjointSQCD
deriving DecidableEq, Repr

structure PhysicalMagneticMassDeformationReadout where
  source : PhysicalMagneticMassDeformationSource
  electricColors : Nat
  electricFlavorsBefore : Nat
  electricFlavorsAfter : Nat
  adjointTruncation : Nat
  magneticRankBefore : Nat
  magneticRankAfter : Nat
  magneticColorsHiggsed : Nat
  selectedFlavorMass : Nat
  lastFlavorCondensate : Nat
  mesonFTermTowerLength : Nat
  magneticLinearMesonDeformationPresent : Bool
  nilpotentAdjointVacuumSelected : Bool
  massiveFlavorIntegratedOut : Bool
  reducedMagneticDictionaryMatches : Bool
  massFlowSupportsDualityProposal : Bool
  massFlowProvesFullDuality : Bool
  exceptionalInstantonTermRequired : Bool

def physicalSeiberg1994FundamentalMagneticMassFlow :
    PhysicalMagneticMassDeformationReadout where
  source := .seiberg1994FundamentalSQCD
  electricColors := 3
  electricFlavorsBefore := 6
  electricFlavorsAfter := 5
  adjointTruncation := 1
  magneticRankBefore := 3
  magneticRankAfter := 2
  magneticColorsHiggsed := 1
  selectedFlavorMass := 1
  lastFlavorCondensate := 1
  mesonFTermTowerLength := 1
  magneticLinearMesonDeformationPresent := true
  nilpotentAdjointVacuumSelected := false
  massiveFlavorIntegratedOut := true
  reducedMagneticDictionaryMatches := true
  massFlowSupportsDualityProposal := true
  massFlowProvesFullDuality := false
  exceptionalInstantonTermRequired := false

def physicalKutasovSchwimmer1995AdjointMagneticMassFlow :
    PhysicalMagneticMassDeformationReadout where
  source := .kutasovSchwimmer1995AdjointSQCD
  electricColors := 3
  electricFlavorsBefore := 4
  electricFlavorsAfter := 3
  adjointTruncation := 2
  magneticRankBefore := 5
  magneticRankAfter := 3
  magneticColorsHiggsed := 2
  selectedFlavorMass := 1
  lastFlavorCondensate := 1
  mesonFTermTowerLength := 2
  magneticLinearMesonDeformationPresent := true
  nilpotentAdjointVacuumSelected := true
  massiveFlavorIntegratedOut := true
  reducedMagneticDictionaryMatches := true
  massFlowSupportsDualityProposal := true
  massFlowProvesFullDuality := false
  exceptionalInstantonTermRequired := false

def PhysicalSeibergFundamentalMagneticMassFlowAt
    (readout : PhysicalMagneticMassDeformationReadout) : Prop :=
  readout.source = .seiberg1994FundamentalSQCD ∧
    readout.adjointTruncation = 1 ∧
      readout.electricFlavorsAfter + 1 = readout.electricFlavorsBefore ∧
        readout.magneticRankBefore =
            readout.electricFlavorsBefore - readout.electricColors ∧
          readout.magneticRankAfter =
              readout.electricFlavorsAfter - readout.electricColors ∧
            readout.magneticRankBefore =
                readout.magneticRankAfter + readout.magneticColorsHiggsed ∧
              readout.magneticColorsHiggsed = 1 ∧
                readout.selectedFlavorMass > 0 ∧
                  readout.lastFlavorCondensate > 0 ∧
                    readout.mesonFTermTowerLength = 1 ∧
                      readout.magneticLinearMesonDeformationPresent = true ∧
                        readout.massiveFlavorIntegratedOut = true ∧
                          readout.reducedMagneticDictionaryMatches = true ∧
                            readout.massFlowSupportsDualityProposal = true ∧
                              readout.massFlowProvesFullDuality = false

def PhysicalKutasovAdjointMagneticMassFlowAt
    (readout : PhysicalMagneticMassDeformationReadout) : Prop :=
  readout.source = .kutasovSchwimmer1995AdjointSQCD ∧
    readout.adjointTruncation = 2 ∧
      readout.electricFlavorsAfter + 1 = readout.electricFlavorsBefore ∧
        readout.magneticRankBefore =
            readout.adjointTruncation * readout.electricFlavorsBefore -
              readout.electricColors ∧
          readout.magneticRankAfter =
              readout.adjointTruncation * readout.electricFlavorsAfter -
                readout.electricColors ∧
            readout.magneticRankBefore =
                readout.magneticRankAfter + readout.magneticColorsHiggsed ∧
              readout.magneticColorsHiggsed = readout.adjointTruncation ∧
                readout.selectedFlavorMass > 0 ∧
                  readout.lastFlavorCondensate > 0 ∧
                    readout.mesonFTermTowerLength =
                        readout.adjointTruncation ∧
                      readout.magneticLinearMesonDeformationPresent = true ∧
                        readout.nilpotentAdjointVacuumSelected = true ∧
                          readout.massiveFlavorIntegratedOut = true ∧
                            readout.reducedMagneticDictionaryMatches = true ∧
                              readout.massFlowSupportsDualityProposal = true ∧
                                readout.massFlowProvesFullDuality = false

theorem physical_seiberg_fundamental_magnetic_mass_flow_is_nonvacuous :
    PhysicalSeibergFundamentalMagneticMassFlowAt
      physicalSeiberg1994FundamentalMagneticMassFlow := by
  simp [PhysicalSeibergFundamentalMagneticMassFlowAt,
    physicalSeiberg1994FundamentalMagneticMassFlow]

theorem physical_kutasov_adjoint_magnetic_mass_flow_is_nonvacuous :
    PhysicalKutasovAdjointMagneticMassFlowAt
      physicalKutasovSchwimmer1995AdjointMagneticMassFlow := by
  simp [PhysicalKutasovAdjointMagneticMassFlowAt,
    physicalKutasovSchwimmer1995AdjointMagneticMassFlow]

def physicalSeibergWrongReducedMagneticRank :
    PhysicalMagneticMassDeformationReadout :=
  { physicalSeiberg1994FundamentalMagneticMassFlow with
    magneticRankAfter := 1 }

def physicalKutasovWrongAdjointHiggsing :
    PhysicalMagneticMassDeformationReadout :=
  { physicalKutasovSchwimmer1995AdjointMagneticMassFlow with
    magneticColorsHiggsed := 1 }

def physicalKutasovMissingNilpotentAdjointVacuum :
    PhysicalMagneticMassDeformationReadout :=
  { physicalKutasovSchwimmer1995AdjointMagneticMassFlow with
    nilpotentAdjointVacuumSelected := false }

def physicalKutasovMassFlowPresentedAsDualityProof :
    PhysicalMagneticMassDeformationReadout :=
  { physicalKutasovSchwimmer1995AdjointMagneticMassFlow with
    massFlowProvesFullDuality := true }

theorem physical_magnetic_mass_flows_reject_wrong_ranks_higgsing_and_proof_claims :
    ¬PhysicalSeibergFundamentalMagneticMassFlowAt
        physicalSeibergWrongReducedMagneticRank ∧
      ¬PhysicalKutasovAdjointMagneticMassFlowAt
        physicalKutasovWrongAdjointHiggsing ∧
        ¬PhysicalKutasovAdjointMagneticMassFlowAt
          physicalKutasovMissingNilpotentAdjointVacuum ∧
          ¬PhysicalKutasovAdjointMagneticMassFlowAt
            physicalKutasovMassFlowPresentedAsDualityProof := by
  simp [PhysicalSeibergFundamentalMagneticMassFlowAt,
    PhysicalKutasovAdjointMagneticMassFlowAt,
    physicalSeibergWrongReducedMagneticRank,
    physicalKutasovWrongAdjointHiggsing,
    physicalKutasovMissingNilpotentAdjointVacuum,
    physicalKutasovMassFlowPresentedAsDualityProof,
    physicalSeiberg1994FundamentalMagneticMassFlow,
    physicalKutasovSchwimmer1995AdjointMagneticMassFlow]

theorem
    magnetic_mass_flows_distinguish_fundamental_rank_one_and_adjoint_rank_k_higgsing :
    PhysicalSeibergFundamentalMagneticMassFlowAt
        physicalSeiberg1994FundamentalMagneticMassFlow ∧
      PhysicalKutasovAdjointMagneticMassFlowAt
        physicalKutasovSchwimmer1995AdjointMagneticMassFlow ∧
        physicalSeiberg1994FundamentalMagneticMassFlow.magneticRankBefore =
            3 ∧
          physicalSeiberg1994FundamentalMagneticMassFlow.magneticRankAfter =
              2 ∧
            physicalKutasovSchwimmer1995AdjointMagneticMassFlow.magneticRankBefore =
                5 ∧
              physicalKutasovSchwimmer1995AdjointMagneticMassFlow.magneticRankAfter =
                  3 ∧
                physicalKutasovSchwimmer1995AdjointMagneticMassFlow.magneticColorsHiggsed =
                    2 ∧
                  ¬PhysicalKutasovAdjointMagneticMassFlowAt
                    physicalKutasovMissingNilpotentAdjointVacuum ∧
                    ¬PhysicalKutasovAdjointMagneticMassFlowAt
                      physicalKutasovMassFlowPresentedAsDualityProof := by
  simp [PhysicalSeibergFundamentalMagneticMassFlowAt,
    PhysicalKutasovAdjointMagneticMassFlowAt,
    physicalKutasovMissingNilpotentAdjointVacuum,
    physicalKutasovMassFlowPresentedAsDualityProof,
    physicalSeiberg1994FundamentalMagneticMassFlow,
    physicalKutasovSchwimmer1995AdjointMagneticMassFlow]

end Countermodels

end MagneticMassDeformationContext

end PhysicsLogic.Framework
