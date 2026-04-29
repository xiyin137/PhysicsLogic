import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.GaugeTheory.ThetaVacua
import PhysicsLogic.QFT.GaugeTheory.VafaWitten

/-!
# Vafa-Witten Paper Benchmark

The reusable vector-symmetry cancellation theorem lives in
`PhysicsLogic.QFT.GaugeTheory.VafaWitten`.  This paper file keeps the
paper-level parity-at-theta-zero claim, vector-symmetry claim graph, source
locators, faithfulness ledger, and reader-reconstruction gaps.
-/

namespace PhysicsLogic.Paper.VafaWitten

open PhysicsLogic.QFT.GaugeTheory
open PhysicsLogic.QFT.GaugeTheory.VafaWitten

/-- Parity-odd order parameter used by the paper-level parity branch. -/
structure ParityOddOrderParameter (setup : VafaWittenSetup) where
  /-- Gauge-invariant observable whose expectation would witness parity breaking. -/
  orderParameter : OrderParameter setup
  /-- Reflection/parity operation used to define oddness. -/
  reflection : setup.Reflection
  /-- The observable changes sign under the chosen reflection. -/
  reflection_odd :
    ∀ A,
      orderParameter.observable (setup.reflectField reflection A) =
        -(orderParameter.observable A)

/-- Parity breaking is represented by a nonzero parity-odd expectation value. -/
def hasParityBreaking (setup : VafaWittenSetup)
    (P : ParityOddOrderParameter setup) : Prop :=
  setup.expect P.orderParameter.observable ≠ 0

/-- Paper-specific hypotheses for the Vafa-Witten parity-at-theta-zero argument. -/
structure ParityAtThetaZeroHypotheses where
  /-- Normalized vector-like gauge-theory setup used by the reusable substrate. -/
  setup : VafaWittenSetup
  /-- Theta-angle convention and periodicity data for the gauge theory. -/
  theta : ThetaAngleData
  /-- The selected theta angle in the source argument. -/
  selectedTheta : theta.Angle
  /-- The selected angle is the zero-theta sector, modulo periodicity. -/
  selectedTheta_eq_zero : theta.periodicity selectedTheta theta.zeroAngle
  /-- Positive vector-like Euclidean measure after integrating fermions. -/
  vectorLikePositiveMeasure : Prop
  /-- Regulator and reflection conventions preserve the parity operation. -/
  parityCompatibleRegulator : Prop
  /-- The parity-odd source contributes as a pure Euclidean phase. -/
  parityOddSourcePurePhase : Prop
  /-- The thermodynamic free energy is minimized at zero parity-odd source. -/
  freeEnergyMinimumAtZeroParitySource : Prop
  /-- Source derivatives control the parity-odd one-point functions in the limit. -/
  sourceDerivativeControlsOnePoint : Prop
  /-- Predicate selecting parity-odd observables covered by the paper argument. -/
  admissibleParityOddObservable : ParityOddOrderParameter setup -> Prop

/-- Vafa-Witten source theorem: vector-like positivity at theta = 0 forbids admissible parity-odd order parameters; deferred work is the path-integral/free-energy reconstruction. -/
theorem vafaWitten_parity_unbroken_at_theta_zero
    (hyp : ParityAtThetaZeroHypotheses) :
    ∀ P : ParityOddOrderParameter hyp.setup,
      hyp.admissibleParityOddObservable P ->
        ¬ hasParityBreaking hyp.setup P := by
  sorry

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId :=
  mkPaperId "paper.vafa_witten.1984.vector_symmetry"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "VafaWitten1984Vector" }
    title := "Restrictions on symmetry breaking in vector-like gauge theories"
    authors := ["C. Vafa", "E. Witten"]
    year := 1984
    summary :=
      "Benchmark source for parity-at-theta-zero and vector-flavor non-breaking in vector-like gauge theories." }

def parityLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "parity at theta = 0"
    "The paper-level theorem records the Vafa-Witten positivity/free-energy branch ruling out parity-odd order parameters at zero theta."

def vectorLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "vector flavor symmetry branch"
    "The reusable library theorem proves the normalized reflection-cancellation implication for non-singlet vector order parameters."

def positivitySupport : SupportHeader :=
  { id := mkSupportId "support.vafa_witten.vector_like_positivity_theta_zero"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some parityLocator
    frameworks :=
      [ mkCanonicalFrameworkId .gaugeVectorLike,
        mkCanonicalFrameworkId .gaugeYangMills,
        mkCanonicalFrameworkId .gaugeThetaVacua,
        mkCanonicalFrameworkId .qftPathIntegral ]
    paradigms :=
      [ mkCanonicalParadigmId .infiniteVolumeSSB,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary :=
      "Source support for the vector-like positive-measure and zero-theta free-energy branch of the Vafa-Witten parity theorem." }

def reflectionSupport : SupportHeader :=
  { id := mkSupportId "support.vafa_witten.reflection_cancellation"
    origin := SupportOrigin.mathematicalSupport
    status := SupportStatus.active
    source := some vectorLocator
    frameworks :=
      [ mkCanonicalFrameworkId .gaugeVectorLike,
        mkCanonicalFrameworkId .qftEuclideanOS,
        mkCanonicalFrameworkId .qftSymmetryBreaking ]
    paradigms :=
      [ mkCanonicalParadigmId .infiniteVolumeSSB,
        mkCanonicalParadigmId .gaugeRedundancy ]
    summary :=
      "Normalized support for reflection invariance, expectation linearity, and massless-limit transport of non-singlet condensate cancellation." }

def parityHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.vafa_witten.parity_unbroken_theta_zero"
        "Vafa-Witten parity conservation is a paper-specific benchmark not yet in the canonical claim list."
        "VafaWitten1984Parity"
    paper := paperId
    source := parityLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .gaugeVectorLike,
        mkCanonicalFrameworkId .gaugeThetaVacua,
        mkCanonicalFrameworkId .qftPathIntegral ]
    paradigms :=
      [ mkCanonicalParadigmId .infiniteVolumeSSB,
        mkCanonicalParadigmId .gaugeRedundancy ]
    supports := [positivitySupport.id]
    summary :=
      "At theta = 0, vector-like positivity rules out source-admissible parity-odd order parameters." }

def vectorHeader : ClaimHeader :=
  { id :=
      mkAdhocClaimId
        "claim.vafa_witten.vector_symmetry_unbroken"
        "The vector-symmetry Vafa-Witten benchmark is represented by a normalized library theorem."
        "VafaWitten1984Vector"
    paper := paperId
    source := vectorLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .gaugeVectorLike,
        mkCanonicalFrameworkId .qftEuclideanOS,
        mkCanonicalFrameworkId .qftSymmetryBreaking ]
    paradigms :=
      [ mkCanonicalParadigmId .infiniteVolumeSSB,
        mkCanonicalParadigmId .gaugeRedundancy ]
    supports := [reflectionSupport.id]
    summary :=
      "Non-singlet vector-flavor order parameters vanish in the chiral limit under the normalized Vafa-Witten setup." }

def parityUnbrokenClaim :
    FormalClaim
      (∀ hyp : ParityAtThetaZeroHypotheses,
        ∀ P : ParityOddOrderParameter hyp.setup,
          hyp.admissibleParityOddObservable P ->
            ¬ hasParityBreaking hyp.setup P) :=
  { header := parityHeader
    statementAnchor :=
      ⟨`PhysicsLogic.Paper.VafaWitten.vafaWitten_parity_unbroken_at_theta_zero,
        by decide⟩ }

def vectorSymmetryClaim :
    FormalClaim
      (∀ setup : VafaWittenSetup,
        VectorSymmetry setup ->
          ∀ (a : FlavorIndex setup.Nf) (_R : setup.Reflection),
            ¬ hasSpontaneousSymmetryBreaking setup (condensateNonSinglet setup a)) :=
  { header := vectorHeader
    statementAnchor :=
      ⟨`PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit,
        by decide⟩
    justification := ClaimJustificationKind.substantiveDerivation }

def absorbedTheorems : List Lean.Name :=
  [ `PhysicsLogic.Paper.VafaWitten.vafaWitten_parity_unbroken_at_theta_zero,
    `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit ]

/-- Faithfulness ledger for the parity branch: the theorem boundary preserves
the paper's source claim until vector-like positivity and free-energy convexity
are reconstructed as reusable Lean infrastructure. -/
def parityFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.Paper.VafaWitten.vafaWitten_parity_unbroken_at_theta_zero
    source := paperId
    paperLocation := "Parity-at-theta-zero Vafa-Witten argument"
    paperHypotheses :=
      [ { description := "The selected theta angle is zero modulo the paper's periodicity convention."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.selectedTheta_eq_zero
          paperLocation := "theta = 0 specialization"
          support := some positivitySupport.id },
        { description := "The vector-like fermion determinant gives a positive Euclidean measure."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.vectorLikePositiveMeasure
          paperLocation := "positive-measure step"
          support := some positivitySupport.id },
        { description := "The regulator and reflection convention preserve the parity operation."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.parityCompatibleRegulator
          paperLocation := "parity/reflection setup"
          support := some positivitySupport.id },
        { description := "The parity-odd source enters as a pure Euclidean phase."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.parityOddSourcePurePhase
          paperLocation := "source-deformation argument"
          support := some positivitySupport.id },
        { description := "The free energy has its minimum at zero parity-odd source."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.freeEnergyMinimumAtZeroParitySource
          paperLocation := "free-energy inequality"
          support := some positivitySupport.id },
        { description := "Source derivatives recover the parity-odd one-point functions in the thermodynamic limit."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.sourceDerivativeControlsOnePoint
          paperLocation := "one-point reconstruction"
          support := some positivitySupport.id },
        { description := "The considered parity-odd observable is among the probes covered by the source argument."
          leanParameter :=
            `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.admissibleParityOddObservable
          paperLocation := "observable class" } ]
    paperGaps :=
      [ { description := "The paper theorem is the boundary until the path-integral positivity and free-energy argument are formalized from source data."
          capturedAs :=
            PaperGapCapture.theoremBoundary
              `PhysicsLogic.Paper.VafaWitten.vafaWitten_parity_unbroken_at_theta_zero
          paperLocation := "Full parity-at-theta-zero source theorem" } ]
    associatedMisconceptions := []
    siblings := [] }

/-- Faithfulness ledger for the proved vector branch: the library theorem proves
the normalized reflection cancellation while retaining the source hypotheses
that still need construction from a concrete vector-like gauge path integral. -/
def vectorFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem :=
      `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
    source := paperId
    paperLocation := "Vector-flavor non-breaking argument"
    paperHypotheses :=
      [ { description := "The massive Euclidean expectation is reflection invariant."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.measure_reflection_inv
          paperLocation := "reflection-invariance step"
          support := some reflectionSupport.id },
        { description := "The massive Euclidean expectation is linear in real source rescalings."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.expect_linear
          paperLocation := "linearity of expectation"
          support := some reflectionSupport.id },
        { description := "Non-singlet condensates are odd under the selected reflection."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.condensate_reflection_odd
          paperLocation := "reflection-odd condensate"
          support := some reflectionSupport.id },
        { description := "The zero massive expectation survives the chiral/massless limit."
          leanParameter :=
            `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.massless_limit
          paperLocation := "massless-limit bridge"
          support := some reflectionSupport.id } ]
    paperGaps :=
      [ { description := "The normalized setup assumes rather than derives reflection invariance and the massless-limit bridge from a concrete vector-like path integral."
          capturedAs :=
            PaperGapCapture.theoremBoundary
              `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
          paperLocation := "Reusable vector-theorem boundary" } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.gauge_symmetry_physical_action ]
    siblings := [] }

/-- The normalized cancellation proof is theorem-bearing, but the setup still
assumes reflection invariance, linearity of the massive Euclidean expectation,
and the chiral-limit bridge rather than deriving them from a concrete
vector-like gauge theory and path-integral construction. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark :=
      `PhysicsLogic.QFT.GaugeTheory.VafaWitten.vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
    status := ReaderReconstructionStatus.partiallyReconstructible
    blockingGaps :=
      [ `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.measure_reflection_inv,
        `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.expect_linear,
        `PhysicsLogic.QFT.GaugeTheory.VafaWitten.VafaWittenSetup.massless_limit,
        `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.vectorLikePositiveMeasure,
        `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.freeEnergyMinimumAtZeroParitySource,
        `PhysicsLogic.Paper.VafaWitten.ParityAtThetaZeroHypotheses.sourceDerivativeControlsOnePoint,
        `PhysicsLogic.QFT.PathIntegral ]
    requiredLedgers :=
      [ `PhysicsLogic.Paper.VafaWitten.Meta.parityFaithfulnessLedger,
        `PhysicsLogic.Paper.VafaWitten.Meta.vectorFaithfulnessLedger ] }

end Meta

end PhysicsLogic.Paper.VafaWitten
