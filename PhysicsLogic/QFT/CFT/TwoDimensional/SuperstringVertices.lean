import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

set_option autoImplicit false

/-- NSNS picture-raising data expressed as CFT state/operator relations.
This captures the Section-08 relations around `\label{raisedfixedvop}` and
`\label{ccgunfix}` in the stringbook tex source. -/
structure NsnsPictureRaisingStateOperatorData (H : Type*) [Zero H] [SMul ℂ H] where
  pco : H → H
  pcoBar : H → H
  bMinusOne : H → H
  bBarMinusOne : H → H
  matterSupercurrentMinusHalf : H → H
  matterSupercurrentBarMinusHalf : H → H
  vertexMinusOneMinusOne : H
  vertexZeroZero : H
  matterPrimaryState : H
  /-- Singular contribution in the coincident picture-changing-operator limit. -/
  pcoCollisionSingularPart : H
  /-- Regularity means the singular contribution in the PCO collision vanishes. -/
  pcoCollisionRegular : pcoCollisionSingularPart = 0
  /-- Sphere correlator used to test eta-xi exact contributions. -/
  sphereCorrelator : H → ℂ
  /-- Eta-xi contribution produced in the picture-changing manipulation. -/
  etaXiContribution : H
  /-- Eta-xi terms vanish after insertion into the sphere correlator. -/
  etaXiTermsDropOutInSphereCorrelator : sphereCorrelator etaXiContribution = 0
  /-- Picture-raised NSNS vertex relation:
  `V^(0,0) = lim X X̃ V^(-1,-1)` at the insertion. -/
  pictureRaisedVertex :
    vertexZeroZero = pcoBar (pco vertexMinusOneMinusOne)
  /-- Integrated-vertex conversion relation from `b_{-1}\tilde b_{-1}` insertion:
  `\tilde b_{-1} b_{-1} V^(0,0) = (1/4) G^m_{-1/2}\tilde G^m_{-1/2} V^m`. -/
  integratedVertexConversion :
    bBarMinusOne (bMinusOne vertexZeroZero) =
    (1 / 4 : ℂ) •
      matterSupercurrentMinusHalf
        (matterSupercurrentBarMinusHalf matterPrimaryState)

end PhysicsLogic.QFT.CFT.TwoDimensional
