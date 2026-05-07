import PhysicsLogic.PaperLogic

namespace PhysicsLogic.Paper.WeinbergWitten

open PhysicsLogic PhysicsLogic.PaperLogic

set_option autoImplicit false

/-! ## Paper metadata -/

def paperId : PaperId :=
  mkPaperId "paper.weinberg_witten.massless_particles.1980"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "WeinbergWitten1980" }
    title := "Limits on Massless Particles"
    authors := ["Steven Weinberg", "Edward Witten"]
    year := 1980
    venue := some "Physics Letters B"
    sourcePath :=
      some "references/papers/weinberg-witten-1980-massless-particles/weinberg-witten-1980-massless-particles.pdf"
    summary :=
      "No-go theorem constraining massless particles carrying Lorentz-covariant conserved currents or stress tensors." }

def currentBranchLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "current branch"
    "Normalized locator for the Lorentz-covariant conserved-current branch of the Weinberg-Witten theorem."

def stressBranchLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "stress-tensor branch"
    "Normalized locator for the Lorentz-covariant conserved-stress-tensor branch of the Weinberg-Witten theorem."

def currentBranchSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.current_branch_no_go_input"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some currentBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Current-branch boost/scaling input used as an explicit, traceable assumption in the source-faithful theorem; the active path now factors it through typed forward-limit and vector-rotation bridge data." }

def currentForwardLimitSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.current_forward_limit_bridge"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some currentBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Forward-limit continuity and charge-normalization bridge for promoting a nonzero current charge to a nonzero off-forward vector-current rotation mode." }

def stressRotationSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_rotation_argument"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some stressBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Lean-proved off-forward rotation-weight argument for the stress-tensor branch." }

def stressForwardLimitSupport : SupportHeader :=
  { id := mkSupportId "support.weinberg_witten.stress_forward_limit_bridge"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.provisional
    source := some stressBranchLocator
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    summary :=
      "Forward-limit continuity and momentum-normalization bridge for promoting the off-forward stress argument to the local stress-tensor no-go theorem." }
def noCurrentChargeHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenNoCurrentChargeSpinGtHalf
    paper := paperId
    source := currentBranchLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
    summary :=
      "Massless particles with spin greater than 1/2 cannot carry a nonzero Lorentz-covariant conserved current charge." }

def spinOneNoCurrentChargeHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenSpinOneNoCurrentCharge
    paper := paperId
    source := currentBranchLocator
    role := ClaimRole.corollary
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [currentBranchSupport.id, currentForwardLimitSupport.id]
    dependencies := [noCurrentChargeHeader.id]
    summary :=
      "Massless spin-one particles cannot carry the nonzero current charge described by the current branch." }

def noLocalStressTensorHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenNoLocalStressTensorSpinGtOne
    paper := paperId
    source := stressBranchLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
    summary :=
      "Massless particles with spin greater than one cannot realize the local stress-tensor forward-limit data." }

def spinTwoNoLocalStressTensorHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .weinbergWittenSpinTwoNoLocalStressTensor
    paper := paperId
    source := stressBranchLocator
    role := ClaimRole.corollary
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ mkCanonicalFrameworkId .qftWightman,
        mkCanonicalFrameworkId .qftSmatrix ]
    paradigms := [mkCanonicalParadigmId .localityMicrocausality]
    supports := [stressRotationSupport.id, stressForwardLimitSupport.id]
    dependencies := [noLocalStressTensorHeader.id]
    summary :=
      "Massless spin-two particles cannot realize the local stress-tensor forward-limit data." }

def claimHeaders : List ClaimHeader :=
  [ noCurrentChargeHeader,
    spinOneNoCurrentChargeHeader,
    noLocalStressTensorHeader,
    spinTwoNoLocalStressTensorHeader ]

end PhysicsLogic.Paper.WeinbergWitten
