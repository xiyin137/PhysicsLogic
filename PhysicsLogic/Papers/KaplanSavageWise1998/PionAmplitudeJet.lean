import PhysicsLogic.Papers.KaplanSavageWise1998.PionDiagrams

/-!
# Retained Singlet Pion Amplitude

The expansion uses a common positive soft parameter Q:
physical (mu,p,mPi) = Q*(mu,p,mPi), C0 = c/Q+s, C2 = r/Q^2,
and D2 = d/Q^2. The data below are c,s,r,d and fixed M,gA,f.
They are not the exact nominal flow with C0 already combined.

The displayed graphs are the projected singlet-channel formulas in KSW
printed equation (15), author-TeX label 17, in its finite PDS convention. Identifying them with
the physical graph calculation remains an external input. No convergence,
error bound, chiral-limit formula, or coupled-channel extension is asserted.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998

/-- Seven real data: M,gA,f and the four scale functions c,s,r,d.
The existing coupling record is reused as data only, not as an assertion of
its nominal beta equations. -/
structure PionAmplitudeJet where
  couplings : PionInclusiveRGFlow
  firstC0 : Real -> Real

namespace PionAmplitudeJet
noncomputable section

/-- Printed equation (20)'s readout of (A_{-1}, A_0): the leading elastic S-matrix
and its local first phase increment. It selects no global logarithm branch
and does not treat a truncated amplitude as exactly unitary. -/
def retainedScatteringReadout (mass p : Real) (coefficients : Complex × Complex) : Complex × Complex :=
  let factor : Complex := ((mass / (4 * Real.pi) * p : Real) : Complex)
  let leadingS := 1 + 2 * Complex.I * factor * coefficients.1
  (leadingS, factor * coefficients.2 / leadingS)

def leadingCoefficient (jet : PionAmplitudeJet) (p mu : Real) : Complex :=
  jet.couplings.pionDiagramLeadingAmplitude mu p

def graphII (jet : PionAmplitudeJet) (m p : Real) : Complex :=
  ((jet.couplings.axialCoupling ^ 2 / (2 * jet.couplings.pionDecayConstant ^ 2) : Real) : Complex) *
    (-1 + ((m ^ 2 / (4 * p ^ 2) : Real) : Complex) *
      (Real.log (1 + 4 * p ^ 2 / m ^ 2) : Complex))

def graphIII (jet : PionAmplitudeJet) (m p mu : Real) : Complex :=
  ((jet.couplings.axialCoupling ^ 2 / jet.couplings.pionDecayConstant ^ 2 : Real) : Complex) *
    (((m * jet.couplings.mass / (4 * Real.pi) : Real) : Complex) * jet.leadingCoefficient p mu) *
    (-((mu : Complex) + Complex.I * (p : Complex)) / (m : Complex) +
      ((m / (2 * p) : Real) : Complex) *
        ((Real.arctan (2 * p / m) : Complex) +
          Complex.I / 2 * (Real.log (1 + 4 * p ^ 2 / m ^ 2) : Complex)))

/-- Coefficient of Q^0 in A: the first C0 correction to the resummed
leading graph, derivative contact I, and pion graphs II through V. -/
def firstCoefficient (jet : PionAmplitudeJet) (m p mu : Real) : Complex :=
  -(jet.firstC0 mu : Complex) / jet.couplings.pionDiagramDenominator mu p ^ 2 -
    ((jet.couplings.c2 mu * p ^ 2 : Real) : Complex) /
      jet.couplings.pionDiagramDenominator mu p ^ 2 +
    jet.graphII m p + jet.graphIII m p mu +
    jet.couplings.twoLoopPionAmplitude m mu p +
    jet.couplings.dressedMassInsertion m mu p (jet.couplings.d2 mu)

/-- Compare subleading contact values at a fixed subtraction scale. The
leading contact, derivative contact and physical constants are unchanged.
The constant replacements are not asserted to be RG trajectories. -/
def withSubleadingContacts (jet : PionAmplitudeJet) (s d : Real) : PionAmplitudeJet :=
  { couplings := { jet.couplings with d2 := fun _ => d }
    firstC0 := fun _ => s }

/-- Remove only graph V. All other data and their scale dependence stay fixed. -/
def withoutMassInsertion (jet : PionAmplitudeJet) : PionAmplitudeJet :=
  { jet with couplings := { jet.couplings with d2 := fun _ => 0 } }

/-- Printed equation (20)'s local first phase increment. Its reality is a derived
property, not a real-part projection or a choice of leading phase branch. -/
def firstPhaseIncrement (jet : PionAmplitudeJet) (m p mu : Real) : Complex :=
  (retainedScatteringReadout jet.couplings.mass p
    (jet.leadingCoefficient p mu, jet.firstCoefficient m p mu)).2

/-- The printed II/III formulas are used at p>0, not evaluated by totalized
division at threshold. The denominator is then nonzero by reality, not an
extra input. Graph IV/V separately retain their larger threshold domain. -/
def AdmissibleOn (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real) : Prop :=
  jet.couplings.PhysicalAt ∧ 0 < m ∧ 0 < p ∧
    ∀ mu ∈ scales, 0 < mu

/-- The retained grades of the printed beta equations. The inhomogeneous
C0 term runs s, not c. No equation for omitted grades is supplied. -/
def RunsAt (jet : PionAmplitudeJet) (mu : Real) : Prop :=
  HasDerivAt jet.couplings.c0
      (jet.couplings.mass / (4 * Real.pi) * jet.couplings.c0 mu ^ 2) mu ∧
  HasDerivAt jet.firstC0
      (2 * (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu * jet.firstC0 mu +
        (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu *
          (jet.couplings.axialCoupling ^ 2 / jet.couplings.pionDecayConstant ^ 2)) mu ∧
  HasDerivAt jet.couplings.c2
      (2 * (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu * jet.couplings.c2 mu) mu ∧
  HasDerivAt jet.couplings.d2
      (2 * (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu * jet.couplings.d2 mu +
        jet.couplings.pionLogCountertermSlope mu / mu) mu

end
end PionAmplitudeJet
end PhysicsLogic.Papers.KaplanSavageWise1998
