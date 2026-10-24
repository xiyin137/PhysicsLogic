import PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Checked Algebra for the Retained Pion Amplitude

Normal forms below support the source-readable PionAmplitudeJet definitions.
They introduce no independently assumed physical relations. Readback theorems
connect the normal forms, soft grading, and canonical diagram formulas.
-/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open scoped ComplexConjugate

namespace PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetCalculus

def denominator (c : Real -> Complex) (alpha ip : Complex) (mu : Real) : Complex :=
  1 + c mu * alpha * ((mu : Complex) + ip)

def leading (c : Real -> Complex) (alpha ip : Complex) (mu : Real) : Complex :=
  -c mu / denominator c alpha ip mu

theorem denominator_derivative
    (c : Real -> Complex) (alpha ip : Complex) (mu : Real)
    (running : HasDerivAt c (alpha * c mu ^ 2) mu) :
    HasDerivAt (denominator c alpha ip)
      (alpha * c mu * denominator c alpha ip mu) mu := by
  have scale := ((hasDerivAt_id mu).ofReal_comp).add_const ip
  have result := ((running.mul_const alpha).mul scale).const_add 1
  convert result using 1 <;> dsimp [denominator] <;> ring

theorem leading_derivative
    (c : Real -> Complex) (alpha ip : Complex) (mu : Real)
    (running : HasDerivAt c (alpha * c mu ^ 2) mu)
    (regular : denominator c alpha ip mu ≠ 0) :
    HasDerivAt (leading c alpha ip) 0 mu := by
  have result := running.neg.div (denominator_derivative c alpha ip mu running) regular
  convert result using 1 <;> dsimp [leading]
  symm
  rw [div_eq_zero_iff]
  left
  ring

/-- A dressed insertion separates its homogeneous running from the source.
This helper covers C2, D2, and the subleading part of C0. -/
theorem insertion_derivative
    (c k : Real -> Complex) (alpha ip source : Complex) (mu : Real)
    (running : HasDerivAt c (alpha * c mu ^ 2) mu)
    (insertion : HasDerivAt k (2 * alpha * c mu * k mu + source) mu)
    (regular : denominator c alpha ip mu ≠ 0) :
    HasDerivAt (fun v => -k v / denominator c alpha ip v ^ 2)
      (-source / denominator c alpha ip mu ^ 2) mu := by
  have dressed := (denominator_derivative c alpha ip mu running).pow 2
  have result := insertion.neg.div dressed (pow_ne_zero 2 regular)
  convert result using 1 <;> dsimp
  field_simp
  ring

def three (c : Real -> Complex) (alpha ip h m kernel : Complex) (mu : Real) : Complex :=
  h * (m * alpha * leading c alpha ip mu) * (-((mu : Complex) + ip) / m + kernel)

def four (c : Real -> Complex) (alpha ip h m kernel : Complex) (mu : Real) : Complex :=
  (h / 2) * (m * alpha * leading c alpha ip mu) ^ 2 *
    (-(((mu : Complex) + ip) / m) ^ 2 + kernel + (Real.log mu : Complex))

theorem three_derivative
    (c : Real -> Complex) (alpha ip h m kernel : Complex) (mu : Real)
    (running : HasDerivAt c (alpha * c mu ^ 2) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0) :
    HasDerivAt (three c alpha ip h m kernel)
      (alpha * h * c mu / denominator c alpha ip mu) mu := by
  have a := leading_derivative c alpha ip mu running regular
  have factor := (a.const_mul (m * alpha)).const_mul h
  have scale := ((((hasDerivAt_id mu).ofReal_comp).add_const ip).neg.div_const m).add_const kernel
  have result := factor.mul scale
  convert result using 1 <;> dsimp [three, leading]
  field_simp
  ring

theorem four_derivative
    (c : Real -> Complex) (alpha ip h m kernel : Complex) (mu : Real)
    (running : HasDerivAt c (alpha * c mu ^ 2) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0)
    (positive : 0 < mu) :
    HasDerivAt (four c alpha ip h m kernel)
      ((h / 2) * (m * alpha * leading c alpha ip mu) ^ 2 *
        (-2 * ((mu : Complex) + ip) / m ^ 2 + 1 / (mu : Complex))) mu := by
  have a := leading_derivative c alpha ip mu running regular
  have factor := ((a.const_mul (m * alpha)).pow 2).const_mul (h / 2)
  have scale := ((((hasDerivAt_id mu).ofReal_comp).add_const ip).div_const m).pow 2
  have log := (Real.hasDerivAt_log (ne_of_gt positive)).ofReal_comp
  have result := factor.mul ((scale.neg.add_const kernel).add log)
  convert result using 1 <;> dsimp [four]
  push_cast
  field_simp
  ring

/-- The subleading C0 piece is s. This is not the source's nominal A0
evaluated with the full C0: it includes the first variation of A_-1. -/
def firstCoefficient (c s r d : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV : Complex) (mu : Real) : Complex :=
  -(s mu + r mu * pSquared + d mu * m ^ 2) / denominator c alpha ip mu ^ 2 +
    kernelII + three c alpha ip h m kernelIII mu + four c alpha ip h m kernelIV mu

theorem first_coefficient_derivative_with_mass_source
    (c s r d : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV massSource : Complex) (mu : Real)
    (cRunning : HasDerivAt c (alpha * c mu ^ 2) mu)
    (sRunning : HasDerivAt s (2 * alpha * c mu * s mu + alpha * c mu * h) mu)
    (rRunning : HasDerivAt r (2 * alpha * c mu * r mu) mu)
    (dRunning : HasDerivAt d (2 * alpha * c mu * d mu + massSource) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0)
    (positive : 0 < mu) :
    HasDerivAt
      (firstCoefficient c s r d alpha ip h m pSquared kernelII kernelIII kernelIV)
      ((alpha ^ 2 * h * c mu ^ 2 / (2 * (mu : Complex)) - massSource) * m ^ 2 /
        denominator c alpha ip mu ^ 2) mu := by
  have contact := (sRunning.add (rRunning.mul_const pSquared)).add (dRunning.mul_const (m ^ 2))
  have contact' : HasDerivAt (fun v => s v + r v * pSquared + d v * m ^ 2)
      (2 * alpha * c mu * (s mu + r mu * pSquared + d mu * m ^ 2) +
        (alpha * c mu * h + massSource * m ^ 2)) mu := by
    convert contact using 1 <;> dsimp <;> ring
  have insertion := insertion_derivative c _ alpha ip _ mu cRunning contact' regular
  have pionIII := three_derivative c alpha ip h m kernelIII mu cRunning regular massive
  have pionIV := four_derivative c alpha ip h m kernelIV mu cRunning regular massive positive
  have result := ((insertion.add_const kernelII).add pionIII).add pionIV
  convert result using 1 <;> dsimp [firstCoefficient]
  dsimp [leading]
  have muNonzero : (mu : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt positive)
  field_simp
  dsimp [denominator]
  ring

theorem first_coefficient_has_zero_scale_derivative
    (c s r d : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV : Complex) (mu : Real)
    (cRunning : HasDerivAt c (alpha * c mu ^ 2) mu)
    (sRunning : HasDerivAt s (2 * alpha * c mu * s mu + alpha * c mu * h) mu)
    (rRunning : HasDerivAt r (2 * alpha * c mu * r mu) mu)
    (dRunning : HasDerivAt d
      (2 * alpha * c mu * d mu + alpha ^ 2 * h * c mu ^ 2 / (2 * (mu : Complex))) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0)
    (positive : 0 < mu) :
    HasDerivAt
      (firstCoefficient c s r d alpha ip h m pSquared kernelII kernelIII kernelIV) 0 mu := by
  simpa using first_coefficient_derivative_with_mass_source c s r d
    alpha ip h m pSquared kernelII kernelIII kernelIV _ mu
    cRunning sRunning rRunning dRunning regular massive positive

theorem omitting_the_mass_insertion_retains_the_logarithmic_derivative
    (c s r : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV : Complex) (mu : Real)
    (cRunning : HasDerivAt c (alpha * c mu ^ 2) mu)
    (sRunning : HasDerivAt s (2 * alpha * c mu * s mu + alpha * c mu * h) mu)
    (rRunning : HasDerivAt r (2 * alpha * c mu * r mu) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0)
    (positive : 0 < mu) :
    HasDerivAt
      (firstCoefficient c s r (fun _ => 0) alpha ip h m pSquared kernelII kernelIII kernelIV)
      (alpha ^ 2 * h * c mu ^ 2 * m ^ 2 /
        (2 * (mu : Complex) * denominator c alpha ip mu ^ 2)) mu := by
  have result := first_coefficient_derivative_with_mass_source c s r (fun _ => 0)
    alpha ip h m pSquared kernelII kernelIII kernelIV 0 mu
    cRunning sRunning rRunning (by simpa using hasDerivAt_const mu (0 : Complex))
    regular massive positive
  convert result using 1
  ring

/-- At a fixed mass, shifting the subleading part of C0 against D2 leaves
the entire first coefficient unchanged, including all the pion graphs. -/
theorem first_coefficient_only_sees_the_fixed_mass_combination
    (c s r d shift : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV : Complex) (mu : Real) :
    firstCoefficient c (fun v => s v - shift v * m ^ 2) r (fun v => d v + shift v)
        alpha ip h m pSquared kernelII kernelIII kernelIV mu =
      firstCoefficient c s r d alpha ip h m pSquared kernelII kernelIII kernelIV mu := by
  dsimp [firstCoefficient]
  ring

theorem fixed_mass_reparametrization_preserves_the_rg_jet
    (c s d shift : Real -> Complex) (alpha h m : Complex) (mu : Real)
    (sRunning : HasDerivAt s (2 * alpha * c mu * s mu + alpha * c mu * h) mu)
    (dRunning : HasDerivAt d
      (2 * alpha * c mu * d mu + alpha ^ 2 * h * c mu ^ 2 / (2 * (mu : Complex))) mu)
    (shiftRunning : HasDerivAt shift (2 * alpha * c mu * shift mu) mu) :
    HasDerivAt (fun v => s v - shift v * m ^ 2)
      (2 * alpha * c mu * (s mu - shift mu * m ^ 2) + alpha * c mu * h) mu ∧
    HasDerivAt (fun v => d v + shift v)
      (2 * alpha * c mu * (d mu + shift mu) +
        alpha ^ 2 * h * c mu ^ 2 / (2 * (mu : Complex))) mu := by
  constructor
  · convert sRunning.sub (shiftRunning.mul_const (m ^ 2)) using 1 <;> dsimp <;> ring
  · convert dRunning.add shiftRunning using 1 <;> dsimp <;> ring

open PhysicsLogic.Papers.KaplanSavageWise1998

def alpha (flow : PionInclusiveRGFlow) : Complex := (flow.mass / (4 * Real.pi) : Real)
def h (flow : PionInclusiveRGFlow) : Complex :=
  (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2 : Real)

def kernelII (flow : PionInclusiveRGFlow) (m p : Real) : Complex :=
  h flow / 2 * (-1 + ((m ^ 2 / (4 * p ^ 2) : Real) : Complex) *
    (Real.log (1 + 4 * p ^ 2 / m ^ 2) : Complex))

def kernelIII (m p : Real) : Complex :=
  ((m / (2 * p) : Real) : Complex) * ((Real.arctan (2 * p / m) : Complex) +
    Complex.I / 2 * (Real.log (1 + 4 * p ^ 2 / m ^ 2) : Complex))

def kernelIV (m p : Real) : Complex :=
  Complex.I * (Real.arctan (2 * p / m) : Complex) -
    (1 / 2 : Complex) * (Real.log (m ^ 2 + 4 * p ^ 2) : Complex) + 1

theorem source_denominator (flow : PionInclusiveRGFlow) (p mu : Real) :
    denominator (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p) mu =
      flow.pionDiagramDenominator mu p := by
  dsimp [denominator, alpha, PionInclusiveRGFlow.pionDiagramDenominator]
  push_cast
  ring

theorem source_leading (flow : PionInclusiveRGFlow) (p mu : Real) :
    leading (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p) mu =
      flow.pionDiagramLeadingAmplitude mu p := by
  dsimp [leading, PionInclusiveRGFlow.pionDiagramLeadingAmplitude]
  rw [source_denominator]

theorem source_four (flow : PionInclusiveRGFlow) (m p mu : Real)
    (massive : 0 < m) (positive : 0 < mu) :
    four (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p)
        (h flow) m (kernelIV m p) mu = flow.twoLoopPionAmplitude m mu p := by
  rw [flow.two_loop_formula_exposes_log_scale m mu p massive positive]
  dsimp [four, kernelIV, PionInclusiveRGFlow.pionLogPrefactor]
  rw [source_leading]
  dsimp [h, alpha]
  push_cast
  ring

/-- c0 is the leading coupling coefficient, s its subleading correction;
the source's nominal flow with both already combined is not substituted here.
Graphs II/III use the printed p > 0 formulas. Their p = 0 limits must not be
read from Lean's totalized divisions in this algebraic helper. -/
def sourceFirstCoefficient (flow : PionInclusiveRGFlow) (s : Real -> Real)
    (m p mu : Real) : Complex :=
  firstCoefficient (fun v => flow.c0 v) (fun v => s v) (fun v => flow.c2 v)
    (fun v => flow.d2 v) (alpha flow) (Complex.I * p) (h flow) m (p ^ 2)
    (kernelII flow m p) (kernelIII m p) (kernelIV m p) mu

/-- Algebraic normal form of all five nominal A0 graphs after common soft
scaling; the constants retain their explicit source readbacks above. -/
def normalizedSubleading
    (c r d alpha x h m pSquared kernelII kernelIII kernelIVWithLog : Complex) : Complex :=
  -(r * pSquared + d * m ^ 2) / (1 + c * alpha * x) ^ 2 + kernelII +
    h * (m * alpha * (-c / (1 + c * alpha * x))) * (-x / m + kernelIII) +
    (h / 2) * (m * alpha * (-c / (1 + c * alpha * x))) ^ 2 *
      (-(x / m) ^ 2 + kernelIVWithLog)

theorem nominal_graphs_have_the_declared_soft_scaling
    (c s r d alpha x h m pSquared kernelII kernelIII kernelIVWithLog q : Complex)
    (qNonzero : q ≠ 0) (massive : m ≠ 0)
    (regular : 1 + (c + q * s) * alpha * x ≠ 0) :
    normalizedSubleading (c / q + s) (r / q ^ 2) (d / q ^ 2)
        alpha (q * x) h (q * m) (q ^ 2 * pSquared) kernelII kernelIII kernelIVWithLog =
      normalizedSubleading (c + q * s) r d alpha x h m pSquared
        kernelII kernelIII kernelIVWithLog := by
  have dressing : 1 + (c / q + s) * alpha * (q * x) =
      1 + (c + q * s) * alpha * x := by
    field_simp
  dsimp [normalizedSubleading]
  simp only [dressing]
  field_simp

theorem source_kernels_are_invariant_under_common_soft_scaling
    (flow : PionInclusiveRGFlow) (q m p mu : Real)
    (qPositive : 0 < q) (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu) :
    kernelII flow (q * m) (q * p) = kernelII flow m p ∧
    kernelIII (q * m) (q * p) = kernelIII m p ∧
    kernelIV (q * m) (q * p) + (Real.log (q * mu) : Complex) =
      kernelIV m p + (Real.log mu : Complex) := by
  have qNonzero := ne_of_gt qPositive
  have mNonzero := ne_of_gt massive
  have pNonzero := ne_of_gt momentum
  have ratio : 4 * (q * p) ^ 2 / (q * m) ^ 2 = 4 * p ^ 2 / m ^ 2 := by
    field_simp
  have weight : (q * m) ^ 2 / (4 * (q * p) ^ 2) = m ^ 2 / (4 * p ^ 2) := by
    field_simp
  have amplitude : (q * m) / (2 * (q * p)) = m / (2 * p) := by
    field_simp
  have angle : 2 * (q * p) / (q * m) = 2 * p / m := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [kernelII, ratio, weight]
  · simp only [kernelIII, amplitude, angle, ratio]
  · dsimp [kernelIV]
    rw [angle]
    have sum : (q * m) ^ 2 + 4 * (q * p) ^ 2 = q ^ 2 * (m ^ 2 + 4 * p ^ 2) := by ring
    rw [sum, Real.log_mul (pow_ne_zero 2 qNonzero) (by positivity), Real.log_pow,
      Real.log_mul qNonzero (ne_of_gt positive)]
    push_cast
    ring

theorem source_nominal_graph_sum_is_normalized
    (flow : PionInclusiveRGFlow) (m p mu : Real) :
    sourceFirstCoefficient flow (fun _ => 0) m p mu =
      normalizedSubleading (flow.c0 mu) (flow.c2 mu) (flow.d2 mu)
        (alpha flow) ((mu : Complex) + Complex.I * p) (h flow) m (p ^ 2)
        (kernelII flow m p) (kernelIII m p) (kernelIV m p + (Real.log mu : Complex)) := by
  dsimp [sourceFirstCoefficient, firstCoefficient, normalizedSubleading, three, four, leading, denominator]
  ring

theorem normalized_dressed_first_coefficient_is_real
    (c s r d a u p g m ell theta k : Real)
    (massive : m ≠ 0) (momentum : p ≠ 0)
    (regular : 1 + (c : Complex) * a * ((u : Complex) + Complex.I * p) ≠ 0) :
    (-((s : Complex) /
        (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)) ^ 2) +
      normalizedSubleading c r d a ((u : Complex) + Complex.I * p) g m (p ^ 2)
        ((g : Complex) / 2 * (-1 + ((m ^ 2 / (4 * p ^ 2) : Real) : Complex) * ell))
        (((m / (2 * p) : Real) : Complex) * ((theta : Complex) + Complex.I / 2 * ell))
        (Complex.I * theta - (1 / 2 : Complex) * k + 1)) *
        (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)) ^ 2 =
      ((-(s + r * p ^ 2 + d * m ^ 2) - g / 2 +
        g * m ^ 2 / (8 * p ^ 2) * ell * ((1 + a * c * u) ^ 2 + (a * c * p) ^ 2) -
        g * a * c * m ^ 2 / (2 * p) * theta * (1 + a * c * u) +
        g / 2 * m ^ 2 * a ^ 2 * c ^ 2 * (1 - k / 2) : Real) : Complex) := by
  have mNonzero := Complex.ofReal_ne_zero.mpr massive
  have pNonzero := Complex.ofReal_ne_zero.mpr momentum
  dsimp [normalizedSubleading]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem source_dressed_first_coefficient_has_zero_imaginary_part
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu)
    (regular : flow.pionDiagramDenominator mu p ≠ 0) :
    (sourceFirstCoefficient flow s m p mu * flow.pionDiagramDenominator mu p ^ 2).im = 0 := by
  have reg : 1 + (flow.c0 mu : Complex) * (flow.mass / (4 * Real.pi) : Real) *
      ((mu : Complex) + Complex.I * p) ≠ 0 := by
    change denominator (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p) mu ≠ 0
    rwa [source_denominator]
  have identity := normalized_dressed_first_coefficient_is_real
    (flow.c0 mu) (s mu) (flow.c2 mu) (flow.d2 mu) (flow.mass / (4 * Real.pi)) mu p
    (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2) m
    (Real.log (1 + 4 * p ^ 2 / m ^ 2)) (Real.arctan (2 * p / m))
    (Real.log ((m ^ 2 + 4 * p ^ 2) / mu ^ 2)) (ne_of_gt massive) (ne_of_gt momentum) reg
  have imaginary := congrArg Complex.im identity
  simp only [Complex.ofReal_im] at imaginary
  rw [← source_denominator flow p mu]
  convert imaginary using 1
  congr 1
  dsimp [sourceFirstCoefficient, firstCoefficient, normalizedSubleading,
    three, four, leading, denominator, alpha, h, kernelII, kernelIII, kernelIV]
  rw [PionInclusiveRGFlow.pion_log_kernel_at_positive_scale m mu p massive positive]
  push_cast
  ring

theorem leading_s_matrix_is_conjugate_ratio (a p c u : Real)
    (regular : 1 + (c : Complex) * a * ((u : Complex) + Complex.I * p) ≠ 0) :
    1 + 2 * Complex.I * a * p *
        (-(c : Complex) / (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p))) =
      conj (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)) /
        (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)) := by
  let D : Complex := 1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)
  change 1 + 2 * Complex.I * a * p * (-(c : Complex) / D) = conj D / D
  apply (eq_div_iff regular).mpr
  calc
    (1 + 2 * Complex.I * a * p * (-(c : Complex) / D)) * D =
        D + (2 * Complex.I * a * p) * ((-(c : Complex) / D) * D) := by ring
    _ = D + (2 * Complex.I * a * p) * (-(c : Complex)) := by
      rw [div_mul_cancel₀ _ regular]
    _ = conj D := by
      dsimp [D]
      simp only [map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
      ring

theorem phase_correction_is_real_of_dressed_reality
    (a p c u : Real) (v : Complex)
    (regular : 1 + (c : Complex) * a * ((u : Complex) + Complex.I * p) ≠ 0)
    (reality : (v * (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)) ^ 2).im = 0) :
    ((a : Complex) * p * v /
      (1 + 2 * Complex.I * a * p *
        (-(c : Complex) / (1 + (c : Complex) * a * ((u : Complex) + Complex.I * p))))).im = 0 := by
  let D : Complex := 1 + (c : Complex) * a * ((u : Complex) + Complex.I * p)
  have dNonzero : D ≠ 0 := regular
  have conjugateNonzero : conj D ≠ 0 := by
    intro equal
    apply dNonzero
    simpa using congrArg conj equal
  have sMatrix : 1 + 2 * Complex.I * a * p * (-(c : Complex) / D) = conj D / D :=
    leading_s_matrix_is_conjugate_ratio a p c u regular
  have realNumerator : v * D ^ 2 = (((v * D ^ 2).re : Real) : Complex) := by
    apply Complex.ext
    · simp
    · simpa using reality
  have phaseFormula : (a : Complex) * p * v /
      (1 + 2 * Complex.I * a * p * (-(c : Complex) / D)) =
      (a : Complex) * p * (v * D ^ 2) / (Complex.normSq D : Complex) := by
    rw [sMatrix, ← Complex.mul_conj D]
    field_simp
  change ((a : Complex) * p * v / (1 + 2 * Complex.I * a * p * (-(c : Complex) / D))).im = 0
  rw [phaseFormula, realNumerator]
  simp [Complex.div_im, Complex.mul_im]

/-- The source's first phase correction alpha*p*A1/(1+2*i*alpha*p*A_-1)
is real. This does not choose a branch for the leading phase shift. -/
theorem source_first_phase_correction_is_real
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu)
    (regular : flow.pionDiagramDenominator mu p ≠ 0) :
    (alpha flow * (p : Complex) * sourceFirstCoefficient flow s m p mu /
      (1 + 2 * Complex.I * alpha flow * p * flow.pionDiagramLeadingAmplitude mu p)).im = 0 := by
  have realValue := source_dressed_first_coefficient_has_zero_imaginary_part
    flow s m p mu massive momentum positive regular
  rw [← source_denominator flow p mu] at regular realValue
  rw [← source_leading flow p mu]
  exact phase_correction_is_real_of_dressed_reality
    (flow.mass / (4 * Real.pi)) p (flow.c0 mu) mu _ regular realValue

/-- This family realizes C0=c/Q+s, C2=r/Q^2 and D2=d/Q^2 while
transforming the subtraction coordinate itself by Q. It is not an exact
solution of the full nominal beta system at every Q. -/
def softFlow (flow : PionInclusiveRGFlow) (s : Real -> Real) (q : Real) : PionInclusiveRGFlow where
  mass := flow.mass
  axialCoupling := flow.axialCoupling
  pionDecayConstant := flow.pionDecayConstant
  c0 := fun v => flow.c0 (v / q) / q + s (v / q)
  c2 := fun v => flow.c2 (v / q) / q ^ 2
  d2 := fun v => flow.d2 (v / q) / q ^ 2

theorem source_soft_flow_realizes_the_bookkeeping_amplitude
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (q m p mu : Real)
    (qPositive : 0 < q) (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu)
    (regular : 1 + ((flow.c0 mu : Complex) + (q : Complex) * (s mu : Complex)) *
      alpha flow * ((mu : Complex) + Complex.I * p) ≠ 0) :
    (q : Complex) *
      ((softFlow flow s q).pionDiagramLeadingAmplitude (q * mu) (q * p) +
        sourceFirstCoefficient (softFlow flow s q) (fun _ => 0) (q * m) (q * p) (q * mu)) =
      -((flow.c0 mu : Complex) + (q : Complex) * (s mu : Complex)) /
        (1 + ((flow.c0 mu : Complex) + (q : Complex) * (s mu : Complex)) *
          alpha flow * ((mu : Complex) + Complex.I * p)) +
      (q : Complex) * normalizedSubleading
        ((flow.c0 mu : Complex) + (q : Complex) * (s mu : Complex))
        (flow.c2 mu) (flow.d2 mu) (alpha flow) ((mu : Complex) + Complex.I * p)
        (h flow) m (p ^ 2) (kernelII flow m p) (kernelIII m p)
        (kernelIV m p + (Real.log mu : Complex)) := by
  have qNonzero := ne_of_gt qPositive
  have qComplexNonzero := Complex.ofReal_ne_zero.mpr qNonzero
  have massNonzero := Complex.ofReal_ne_zero.mpr (ne_of_gt massive)
  have scale : q * mu / q = mu := mul_div_cancel_left₀ mu qNonzero
  have cEval : (softFlow flow s q).c0 (q * mu) = flow.c0 mu / q + s mu := by simp [softFlow, scale]
  have rEval : (softFlow flow s q).c2 (q * mu) = flow.c2 mu / q ^ 2 := by simp [softFlow, scale]
  have dEval : (softFlow flow s q).d2 (q * mu) = flow.d2 mu / q ^ 2 := by simp [softFlow, scale]
  have alphaSame : alpha (softFlow flow s q) = alpha flow := rfl
  have hSame : h (softFlow flow s q) = h flow := rfl
  have kernelSame : kernelII (softFlow flow s q) (q * m) (q * p) =
      kernelII flow (q * m) (q * p) := rfl
  obtain ⟨two, threeKernel, fourKernel⟩ :=
    source_kernels_are_invariant_under_common_soft_scaling flow q m p mu qPositive massive momentum positive
  rw [source_nominal_graph_sum_is_normalized,
    ← source_leading (softFlow flow s q) (q * p) (q * mu)]
  dsimp only [leading, denominator]
  rw [cEval, rEval, dEval, alphaSame, hSame, kernelSame, two, threeKernel, fourKernel]
  have xScale : ((q * mu : Real) : Complex) + Complex.I * ((q * p : Real) : Complex) =
      (q : Complex) * ((mu : Complex) + Complex.I * p) := by push_cast; ring
  rw [xScale]
  push_cast
  simp only [mul_pow]
  rw [nominal_graphs_have_the_declared_soft_scaling _ _ _ _ _ _ _ _ _ _ _ _ _
    qComplexNonzero massNonzero regular]
  have dressing : 1 + ((flow.c0 mu : Complex) / (q : Complex) + (s mu : Complex)) *
      alpha flow * ((q : Complex) * ((mu : Complex) + Complex.I * p)) =
      1 + ((flow.c0 mu : Complex) + (q : Complex) * (s mu : Complex)) *
        alpha flow * ((mu : Complex) + Complex.I * p) := by field_simp
  rw [dressing]
  field_simp

theorem rescaled_amplitude_has_the_declared_first_jet
    (c s r d alpha x h m pSquared kernelII kernelIII kernelIVWithLog : Complex)
    (regular : 1 + c * alpha * x ≠ 0) :
    HasDerivAt
      (fun q : Complex => -(c + q * s) / (1 + (c + q * s) * alpha * x) +
        q * normalizedSubleading (c + q * s) r d alpha x h m pSquared
          kernelII kernelIII kernelIVWithLog)
      (-s / (1 + c * alpha * x) ^ 2 +
        normalizedSubleading c r d alpha x h m pSquared kernelII kernelIII kernelIVWithLog) 0 := by
  have contact : HasDerivAt (fun q : Complex => c + q * s) s 0 := by
    simpa using ((hasDerivAt_id (0 : Complex)).mul_const s).const_add c
  have dressed := ((contact.mul_const alpha).mul_const x).const_add 1
  have lead := contact.neg.div dressed (by simpa using regular)
  have lead' : HasDerivAt
      (fun q : Complex => -(c + q * s) / (1 + (c + q * s) * alpha * x))
      (-s / (1 + c * alpha * x) ^ 2) 0 := by
    convert lead using 1 <;> dsimp <;> congr 1 <;> ring
  have smooth : DifferentiableAt Complex
      (fun v => normalizedSubleading v r d alpha x h m pSquared
        kernelII kernelIII kernelIVWithLog) c := by
    have regularSquared := pow_ne_zero 2 regular
    unfold normalizedSubleading
    fun_prop (disch := assumption)
  have smooth' : DifferentiableAt Complex
      (fun v => normalizedSubleading v r d alpha x h m pSquared
        kernelII kernelIII kernelIVWithLog) (c + 0 * s) := by simpa using smooth
  have subleading := smooth'.hasDerivAt.comp 0 contact
  simpa using lead'.add ((hasDerivAt_id (0 : Complex)).mul subleading)

theorem source_first_coefficient_is_the_bookkeeping_derivative
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (regular : flow.pionDiagramDenominator mu p ≠ 0) :
    HasDerivAt
      (fun q : Complex =>
        -((flow.c0 mu : Complex) + q * (s mu : Complex)) /
          (1 + ((flow.c0 mu : Complex) + q * (s mu : Complex)) * alpha flow *
            ((mu : Complex) + Complex.I * p)) +
        q * normalizedSubleading ((flow.c0 mu : Complex) + q * (s mu : Complex))
          (flow.c2 mu) (flow.d2 mu) (alpha flow) ((mu : Complex) + Complex.I * p)
          (h flow) m (p ^ 2) (kernelII flow m p) (kernelIII m p)
          (kernelIV m p + (Real.log mu : Complex)))
      (sourceFirstCoefficient flow s m p mu) 0 := by
  have reg : 1 + (flow.c0 mu : Complex) * alpha flow *
      ((mu : Complex) + Complex.I * p) ≠ 0 := by
    change denominator (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p) mu ≠ 0
    rwa [source_denominator]
  have result := rescaled_amplitude_has_the_declared_first_jet
    (flow.c0 mu) (s mu) (flow.c2 mu) (flow.d2 mu) (alpha flow)
    ((mu : Complex) + Complex.I * p) (h flow) m (p ^ 2) (kernelII flow m p)
    (kernelIII m p) (kernelIV m p + (Real.log mu : Complex)) reg
  convert result using 1
  dsimp [sourceFirstCoefficient, firstCoefficient, normalizedSubleading, three, four, leading, denominator]
  ring

theorem source_first_coefficient_readback
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (massive : 0 < m) (positive : 0 < mu) :
    sourceFirstCoefficient flow s m p mu =
      -(s mu : Complex) / flow.pionDiagramDenominator mu p ^ 2 -
      ((flow.c2 mu * p ^ 2 : Real) : Complex) / flow.pionDiagramDenominator mu p ^ 2 +
      kernelII flow m p +
      three (fun v => flow.c0 v) (alpha flow) (Complex.I * p) (h flow) m (kernelIII m p) mu +
      flow.twoLoopPionAmplitude m mu p +
      flow.dressedMassInsertion m mu p (flow.d2 mu) := by
  dsimp [sourceFirstCoefficient, firstCoefficient]
  rw [source_denominator, source_four flow m p mu massive positive]
  dsimp [PionInclusiveRGFlow.dressedMassInsertion]
  push_cast
  ring

theorem source_mass_reparametrization_has_an_exact_prediction_difference
    (flow : PionInclusiveRGFlow) (s shift : Real -> Real) (referenceMass m p mu : Real) :
    sourceFirstCoefficient { flow with d2 := fun v => flow.d2 v + shift v }
        (fun v => s v - shift v * referenceMass ^ 2) m p mu =
      sourceFirstCoefficient flow s m p mu -
        ((shift mu * (m ^ 2 - referenceMass ^ 2) : Real) : Complex) /
          flow.pionDiagramDenominator mu p ^ 2 := by
  rw [← source_denominator flow p mu]
  dsimp [sourceFirstCoefficient, firstCoefficient, alpha, h, kernelII]
  push_cast
  ring

theorem every_retained_prediction_at_the_reference_mass_is_unchanged
    (flow : PionInclusiveRGFlow) (s shift : Real -> Real) (m p mu : Real) :
    sourceFirstCoefficient { flow with d2 := fun v => flow.d2 v + shift v }
        (fun v => s v - shift v * m ^ 2) m p mu =
      sourceFirstCoefficient flow s m p mu := by
  rw [source_mass_reparametrization_has_an_exact_prediction_difference]
  simp

theorem a_second_mass_distinguishes_the_reparametrized_predictions
    (flow : PionInclusiveRGFlow) (s shift : Real -> Real) (referenceMass m p mu : Real)
    (referencePositive : 0 < referenceMass) (domain : flow.PionDiagramDomainAt m mu p)
    (_momentumPositive : 0 < p) (massDifferent : m ≠ referenceMass) (shiftNonzero : shift mu ≠ 0) :
    sourceFirstCoefficient { flow with d2 := fun v => flow.d2 v + shift v }
        (fun v => s v - shift v * referenceMass ^ 2) m p mu ≠
      sourceFirstCoefficient flow s m p mu := by
  rw [source_mass_reparametrization_has_an_exact_prediction_difference]
  have massDifference : m ^ 2 - referenceMass ^ 2 ≠ 0 := by
    intro equal
    have massive := domain.2.1
    exact massDifferent (by nlinarith)
  have residualNonzero : ((shift mu * (m ^ 2 - referenceMass ^ 2) : Real) : Complex) /
      flow.pionDiagramDenominator mu p ^ 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero shiftNonzero massDifference))
      (pow_ne_zero 2 domain.2.2.2.2)
  intro equal
  exact residualNonzero (sub_eq_self.mp equal)

theorem source_first_coefficient_has_zero_scale_derivative
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (cRunning : HasDerivAt flow.c0
      (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu)
    (sRunning : HasDerivAt s
      (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * s mu +
        (flow.mass / (4 * Real.pi)) * flow.c0 mu *
          (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2)) mu)
    (rRunning : HasDerivAt flow.c2
      (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * flow.c2 mu) mu)
    (dRunning : HasDerivAt flow.d2
      (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * flow.d2 mu +
        flow.pionLogCountertermSlope mu / mu) mu)
    (domain : flow.PionDiagramDomainAt m mu p) (_momentumPositive : 0 < p) :
    HasDerivAt (sourceFirstCoefficient flow s m p) 0 mu := by
  apply first_coefficient_has_zero_scale_derivative
  · convert cRunning.ofReal_comp using 1 <;> dsimp [alpha] <;> push_cast <;> ring
  · convert sRunning.ofReal_comp using 1 <;> dsimp [alpha, h] <;> push_cast <;> ring
  · convert rRunning.ofReal_comp using 1 <;> dsimp [alpha] <;> push_cast <;> ring
  · convert dRunning.ofReal_comp using 1 <;>
      dsimp [alpha, h, PionInclusiveRGFlow.pionLogCountertermSlope] <;> push_cast <;>
      simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow] <;> ring
  · rw [source_denominator]
    exact domain.2.2.2.2
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt domain.2.1)
  · exact domain.2.2.1

theorem source_first_coefficient_agrees_across_a_connected_scale_domain
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p : Real)
    (physical : flow.PhysicalAt) (massive : 0 < m) (momentumPositive : 0 < p)
    (scales : Set Real) (openScales : IsOpen scales) (connected : IsPreconnected scales)
    (regular : ∀ mu ∈ scales, 0 < mu ∧ flow.pionDiagramDenominator mu p ≠ 0)
    (running : ∀ mu ∈ scales,
      HasDerivAt flow.c0 (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu ∧
      HasDerivAt s
        (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * s mu +
          (flow.mass / (4 * Real.pi)) * flow.c0 mu *
            (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2)) mu ∧
      HasDerivAt flow.c2
        (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * flow.c2 mu) mu ∧
      HasDerivAt flow.d2
        (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * flow.d2 mu +
          flow.pionLogCountertermSlope mu / mu) mu)
    (left right : Real) (leftIn : left ∈ scales) (rightIn : right ∈ scales) :
    sourceFirstCoefficient flow s m p left = sourceFirstCoefficient flow s m p right := by
  have zero : ∀ mu ∈ scales, HasDerivAt (sourceFirstCoefficient flow s m p) 0 mu := by
    intro mu inside
    obtain ⟨hc, hs, hr, hd⟩ := running mu inside
    exact source_first_coefficient_has_zero_scale_derivative flow s m p mu hc hs hr hd
      ⟨physical, massive, (regular mu inside).1, le_of_lt momentumPositive, (regular mu inside).2⟩
      momentumPositive
  exact openScales.is_const_of_deriv_eq_zero connected
    (fun mu inside => (zero mu inside).differentiableAt.differentiableWithinAt)
    (fun mu inside => (zero mu inside).deriv) leftIn rightIn

theorem missing_mass_insertion_has_distinct_nearby_scale_values
    (c s r : Real -> Complex)
    (alpha ip h m pSquared kernelII kernelIII kernelIV : Complex) (mu : Real)
    (cRunning : HasDerivAt c (alpha * c mu ^ 2) mu)
    (sRunning : HasDerivAt s (2 * alpha * c mu * s mu + alpha * c mu * h) mu)
    (rRunning : HasDerivAt r (2 * alpha * c mu * r mu) mu)
    (regular : denominator c alpha ip mu ≠ 0) (massive : m ≠ 0)
    (positive : 0 < mu) (alphaNonzero : alpha ≠ 0) (hNonzero : h ≠ 0) (cNonzero : c mu ≠ 0)
    (scales : Set Real) (openScales : IsOpen scales) (inside : mu ∈ scales) :
    ∃ other ∈ scales,
      firstCoefficient c s r (fun _ => 0) alpha ip h m pSquared kernelII kernelIII kernelIV other ≠
      firstCoefficient c s r (fun _ => 0) alpha ip h m pSquared kernelII kernelIII kernelIV mu := by
  let f := firstCoefficient c s r (fun _ => 0) alpha ip h m pSquared kernelII kernelIII kernelIV
  have slope := omitting_the_mass_insertion_retains_the_logarithmic_derivative
    c s r alpha ip h m pSquared kernelII kernelIII kernelIV mu
    cRunning sRunning rRunning regular massive positive
  have nonzero : alpha ^ 2 * h * c mu ^ 2 * m ^ 2 /
      (2 * (mu : Complex) * denominator c alpha ip mu ^ 2) ≠ 0 := by
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 alphaNonzero) hNonzero)
        (pow_ne_zero 2 cNonzero)) (pow_ne_zero 2 massive))
      (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt positive))) (pow_ne_zero 2 regular))
  change ∃ other ∈ scales, f other ≠ f mu
  by_contra absent
  have near : f =ᶠ[𝓝 mu] fun _ => f mu := by
    filter_upwards [openScales.mem_nhds inside] with v member
    by_contra different
    exact absent ⟨v, member, different⟩
  have zero := (hasDerivAt_const mu (f mu)).congr_of_eventuallyEq near
  exact nonzero (slope.unique zero)

/-- Rescaling the printed beta0 by Q exposes the leading and subleading
C0 equations and an explicit higher-order remainder. -/
theorem c0_beta_has_the_declared_first_two_grades
    (alpha h c s mu q : Real) (nonzero : q ≠ 0) :
    q * (alpha * ((c / q + s) ^ 2 + (c / q + s) * h) * (q * mu)) =
      alpha * mu * c ^ 2 + q * (alpha * mu * (2 * c * s + c * h)) +
        q ^ 2 * (alpha * mu * (s ^ 2 + s * h)) := by
  field_simp
  ring

theorem d2_beta_has_the_declared_leading_grade
    (alpha h c s d mu q : Real) (nonzero : q ≠ 0) :
    q ^ 2 * (2 * alpha * (d / q ^ 2) * (c / q + s) * (q * mu) +
        alpha ^ 2 * h / 2 * (c / q + s) ^ 2) =
      (2 * alpha * d * c * mu + alpha ^ 2 * h / 2 * c ^ 2) +
        q * (2 * alpha * d * s * mu + alpha ^ 2 * h * c * s) +
        q ^ 2 * (alpha ^ 2 * h / 2 * s ^ 2) := by
  field_simp
  ring

theorem c2_beta_has_the_declared_leading_grade
    (alpha c s r mu q : Real) (nonzero : q ≠ 0) :
    q ^ 2 * (2 * alpha * (c / q + s) * (r / q ^ 2) * (q * mu)) =
      2 * alpha * c * r * mu + q * (2 * alpha * s * r * mu) := by
  field_simp

theorem canonical_source_betas_have_the_declared_grades
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (mu q : Real) (qNonzero : q ≠ 0) :
    let a := flow.mass / (4 * Real.pi)
    let g := flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2
    let c := flow.c0 mu
    let sub := s mu
    let r := flow.c2 mu
    let d := flow.d2 mu
    q * (softFlow flow s q).beta .c0 (q * mu) =
      a * mu * c ^ 2 + q * (a * mu * (2 * c * sub + c * g)) +
        q ^ 2 * (a * mu * (sub ^ 2 + sub * g)) ∧
    q ^ 2 * (softFlow flow s q).beta .c2 (q * mu) =
      2 * a * c * r * mu + q * (2 * a * sub * r * mu) ∧
    q ^ 2 * (softFlow flow s q).beta .d2 (q * mu) =
      (2 * a * d * c * mu + a ^ 2 * g / 2 * c ^ 2) +
        q * (2 * a * d * sub * mu + a ^ 2 * g * c * sub) +
        q ^ 2 * (a ^ 2 * g / 2 * sub ^ 2) := by
  dsimp only
  have scale : q * mu / q = mu := mul_div_cancel_left₀ mu qNonzero
  refine ⟨?_, ?_, ?_⟩
  · convert c0_beta_has_the_declared_first_two_grades
      (flow.mass / (4 * Real.pi)) (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2)
      (flow.c0 mu) (s mu) mu q qNonzero using 1
    dsimp [softFlow, PionInclusiveRGFlow.beta]
    rw [scale]
    ring
  · convert c2_beta_has_the_declared_leading_grade (flow.mass / (4 * Real.pi))
      (flow.c0 mu) (s mu) (flow.c2 mu) mu q qNonzero using 1
    dsimp [softFlow, PionInclusiveRGFlow.beta]
    rw [scale]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
    ring
  · convert d2_beta_has_the_declared_leading_grade
      (flow.mass / (4 * Real.pi)) (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2)
      (flow.c0 mu) (s mu) (flow.d2 mu) mu q qNonzero using 1
    dsimp [softFlow, PionInclusiveRGFlow.beta]
    rw [scale]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
    ring

namespace Diagnostic

/-- A nonzero unitary-limit leading flow with its logarithmically generated
mass contact. It satisfies the graded equations, not the full nominal beta0. -/
def unitaryLeadingFlow : PionInclusiveRGFlow where
  mass := 4 * Real.pi
  axialCoupling := 1
  pionDecayConstant := 1
  c0 := fun mu => -1 / mu
  c2 := fun _ => 0
  d2 := fun mu => Real.log mu / (2 * mu ^ 2)

theorem actual_derivatives (mu : Real) (positive : 0 < mu) :
    HasDerivAt unitaryLeadingFlow.c0 (1 / mu ^ 2) mu ∧
    HasDerivAt (fun _ : Real => (-1 / 2 : Real)) 0 mu ∧
    HasDerivAt unitaryLeadingFlow.c2 0 mu ∧
    HasDerivAt unitaryLeadingFlow.d2 ((1 / 2 - Real.log mu) / mu ^ 3) mu := by
  have nonzero := ne_of_gt positive
  refine ⟨?_, hasDerivAt_const mu _, hasDerivAt_const mu _, ?_⟩
  · have result := (hasDerivAt_const mu (-1 : Real)).div (hasDerivAt_id mu) nonzero
    convert result using 1 <;> dsimp [unitaryLeadingFlow]
    ring
  · have result := (Real.hasDerivAt_log nonzero).div
      (((hasDerivAt_id mu).pow 2).const_mul 2) (by dsimp; positivity)
    convert result using 1 <;> dsimp [unitaryLeadingFlow]
    field_simp <;> ring

theorem regular_denominator (mu p : Real) (positive : 0 < mu) (momentum : 0 < p) :
    unitaryLeadingFlow.pionDiagramDenominator mu p ≠ 0 := by
  have nonzero := ne_of_gt positive
  have complexNonzero := Complex.ofReal_ne_zero.mpr nonzero
  have identity : unitaryLeadingFlow.pionDiagramDenominator mu p =
      -(Complex.I * ((p / mu : Real) : Complex)) := by
    dsimp [PionInclusiveRGFlow.pionDiagramDenominator, unitaryLeadingFlow]
    push_cast
    field_simp [complexNonzero]
    ring
  rw [identity]
  exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (ne_of_gt momentum) nonzero)))

theorem source_jet_really_cancels (m p mu : Real)
    (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu) :
    HasDerivAt (sourceFirstCoefficient unitaryLeadingFlow (fun _ => -1 / 2) m p) 0 mu := by
  have nonzero := ne_of_gt positive
  obtain ⟨hc, hs, hr, hd⟩ := actual_derivatives mu positive
  apply source_first_coefficient_has_zero_scale_derivative
  · convert hc using 1 <;> dsimp [unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  · convert hs using 1 <;> dsimp [unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  · convert hr using 1 <;> dsimp [unitaryLeadingFlow] <;> ring
  · convert hd using 1 <;>
      dsimp [PionInclusiveRGFlow.pionLogCountertermSlope, unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  · refine ⟨?_, massive, positive, le_of_lt momentum, regular_denominator mu p positive momentum⟩
    dsimp [PionInclusiveRGFlow.PhysicalAt, unitaryLeadingFlow]
    constructor <;> positivity
  · exact momentum

theorem actual_source_values_agree_at_every_positive_scale
    (m p left right : Real) (massive : 0 < m) (momentum : 0 < p)
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    sourceFirstCoefficient unitaryLeadingFlow (fun _ => -1 / 2) m p left =
      sourceFirstCoefficient unitaryLeadingFlow (fun _ => -1 / 2) m p right := by
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : Real)).isPreconnected
    (fun mu inside => (source_jet_really_cancels m p mu massive momentum inside).differentiableAt.differentiableWithinAt)
    (fun mu inside => (source_jet_really_cancels m p mu massive momentum inside).deriv)
    leftPositive rightPositive

end Diagnostic

/-- The source-level omission uses the same leading and derivative contacts,
not an independently selected amplitude family. -/
theorem source_missing_mass_insertion_changes_at_a_nearby_scale
    (flow : PionInclusiveRGFlow) (s : Real -> Real) (m p mu : Real)
    (physical : flow.PhysicalAt) (massive : 0 < m) (momentumPositive : 0 < p)
    (positive : 0 < mu) (regular : flow.pionDiagramDenominator mu p ≠ 0)
    (axialNonzero : flow.axialCoupling ≠ 0) (contactNonzero : flow.c0 mu ≠ 0)
    (cRunning : HasDerivAt flow.c0
      (flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2) mu)
    (sRunning : HasDerivAt s
      (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * s mu +
        (flow.mass / (4 * Real.pi)) * flow.c0 mu *
          (flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2)) mu)
    (rRunning : HasDerivAt flow.c2
      (2 * (flow.mass / (4 * Real.pi)) * flow.c0 mu * flow.c2 mu) mu)
    (scales : Set Real) (openScales : IsOpen scales) (inside : mu ∈ scales) :
    ∃ other ∈ scales,
      sourceFirstCoefficient { flow with d2 := fun _ => 0 } s m p other ≠
      sourceFirstCoefficient { flow with d2 := fun _ => 0 } s m p mu := by
  have hc : HasDerivAt (fun v => (flow.c0 v : Complex))
      (alpha flow * (flow.c0 mu : Complex) ^ 2) mu := by
    convert cRunning.ofReal_comp using 1 <;> dsimp [alpha] <;> push_cast <;> ring
  have hs : HasDerivAt (fun v => (s v : Complex))
      (2 * alpha flow * (flow.c0 mu : Complex) * (s mu : Complex) +
        alpha flow * (flow.c0 mu : Complex) * h flow) mu := by
    convert sRunning.ofReal_comp using 1 <;> dsimp [alpha, h] <;> push_cast <;> ring
  have hr : HasDerivAt (fun v => (flow.c2 v : Complex))
      (2 * alpha flow * (flow.c0 mu : Complex) * (flow.c2 mu : Complex)) mu := by
    convert rRunning.ofReal_comp using 1 <;> dsimp [alpha] <;> push_cast <;> ring
  have ha : alpha flow ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (ne_of_gt physical.1) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hh : h flow ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (pow_ne_zero 2 axialNonzero) (pow_ne_zero 2 (ne_of_gt physical.2))
  have hd : denominator (fun v => (flow.c0 v : Complex)) (alpha flow) (Complex.I * p) mu ≠ 0 := by
    rwa [source_denominator]
  obtain ⟨other, member, different⟩ := missing_mass_insertion_has_distinct_nearby_scale_values
    (fun v => (flow.c0 v : Complex)) (fun v => (s v : Complex))
    (fun v => (flow.c2 v : Complex)) (alpha flow) (Complex.I * p) (h flow)
    (m : Complex) ((p : Complex) ^ 2) (kernelII flow m p) (kernelIII m p)
    (kernelIV m p) mu hc hs hr hd (Complex.ofReal_ne_zero.mpr (ne_of_gt massive))
    positive ha hh (Complex.ofReal_ne_zero.mpr contactNonzero) scales openScales inside
  exact ⟨other, member, by simpa [sourceFirstCoefficient, alpha, h, kernelII] using different⟩

end PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJetCalculus

namespace PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet
open PionAmplitudeJetCalculus

/-- The former explicit denominator restriction was redundant on this
positive-momentum domain. This equivalence preserves its entire contract. -/
theorem admissible_on_iff_regular_domain
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real) :
    jet.AdmissibleOn m p scales ↔
      jet.couplings.PhysicalAt ∧ 0 < m ∧ 0 < p ∧
        ∀ mu ∈ scales, 0 < mu ∧ jet.couplings.pionDiagramDenominator mu p ≠ 0 := by
  constructor
  · rintro ⟨physical, massive, positive, scalesPositive⟩
    exact ⟨physical, massive, positive, fun mu inside =>
      ⟨scalesPositive mu inside,
        jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p positive⟩⟩
  · rintro ⟨physical, massive, positive, regular⟩
    exact ⟨physical, massive, positive, fun mu inside => (regular mu inside).1⟩

/-- The short source specification and the algebraic normal form agree;
there are not two independently chosen amplitude definitions. -/
theorem first_coefficient_eq_normal_form
    (jet : PionAmplitudeJet) (m p mu : Real) (massive : 0 < m) (positive : 0 < mu) :
    jet.firstCoefficient m p mu = sourceFirstCoefficient jet.couplings jet.firstC0 m p mu := by
  rw [source_first_coefficient_readback jet.couplings jet.firstC0 m p mu massive positive]
  dsimp [PionAmplitudeJet.firstCoefficient, graphII, graphIII, leadingCoefficient,
    kernelII, kernelIII, three]
  rw [source_leading]
  dsimp [alpha, h]
  push_cast
  ring

theorem coefficients_agree_on_connected_scales
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales)
    (openScales : IsOpen scales) (connected : IsPreconnected scales)
    (running : ∀ mu ∈ scales, jet.RunsAt mu)
    (left right : Real) (leftIn : left ∈ scales) (rightIn : right ∈ scales) :
    jet.leadingCoefficient p left = jet.leadingCoefficient p right ∧
      jet.firstCoefficient m p left = jet.firstCoefficient m p right := by
  have domain := (jet.admissible_on_iff_regular_domain m p scales).mp domain
  constructor
  · have zero : ∀ mu ∈ scales,
        HasDerivAt (leading (fun v => (jet.couplings.c0 v : Complex)) (alpha jet.couplings)
          (Complex.I * p)) 0 mu := by
      intro mu inside
      apply leading_derivative
      · convert (running mu inside).1.ofReal_comp using 1 <;>
          dsimp [alpha] <;> push_cast <;> ring
      · rw [source_denominator]
        exact (domain.2.2.2 mu inside).2
    dsimp [leadingCoefficient]
    rw [← source_leading, ← source_leading]
    exact openScales.is_const_of_deriv_eq_zero connected
      (fun mu inside => (zero mu inside).differentiableAt.differentiableWithinAt)
      (fun mu inside => (zero mu inside).deriv) leftIn rightIn
  · rw [jet.first_coefficient_eq_normal_form m p left domain.2.1 (domain.2.2.2 left leftIn).1,
      jet.first_coefficient_eq_normal_form m p right domain.2.1 (domain.2.2.2 right rightIn).1]
    exact source_first_coefficient_agrees_across_a_connected_scale_domain
      jet.couplings jet.firstC0 m p domain.1 domain.2.1 domain.2.2.1 scales
      openScales connected domain.2.2.2 running left right leftIn rightIn

theorem mass_insertion_omission_changes_a_retained_prediction
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales) (openScales : IsOpen scales)
    (mu : Real) (inside : mu ∈ scales) (running : jet.RunsAt mu)
    (axialNonzero : jet.couplings.axialCoupling ≠ 0)
    (contactNonzero : jet.couplings.c0 mu ≠ 0) :
    ∃ other ∈ scales,
      jet.withoutMassInsertion.firstCoefficient m p other ≠
        jet.withoutMassInsertion.firstCoefficient m p mu := by
  have domain := (jet.admissible_on_iff_regular_domain m p scales).mp domain
  obtain ⟨other, otherIn, different⟩ := source_missing_mass_insertion_changes_at_a_nearby_scale
    jet.couplings jet.firstC0 m p mu domain.1 domain.2.1 domain.2.2.1
    (domain.2.2.2 mu inside).1 (domain.2.2.2 mu inside).2 axialNonzero contactNonzero
    running.1 running.2.1 running.2.2.1 scales openScales inside
  refine ⟨other, otherIn, ?_⟩
  rw [jet.withoutMassInsertion.first_coefficient_eq_normal_form m p other domain.2.1
      (domain.2.2.2 other otherIn).1,
    jet.withoutMassInsertion.first_coefficient_eq_normal_form m p mu domain.2.1
      (domain.2.2.2 mu inside).1]
  exact different

theorem removing_the_mass_insertion_preserves_the_leading_coefficient
    (jet : PionAmplitudeJet) (p mu : Real) :
    jet.withoutMassInsertion.leadingCoefficient p mu = jet.leadingCoefficient p mu := rfl

/-- Complete retained-order counterterm argument. With the mass insertion
both coefficients are scale independent; removing that graph changes a
first-order prediction arbitrarily near an interacting admissible scale.
The other coupling data are held fixed. Absorbing D2 into s at one mass is
a different operation, whose prediction and modified RG law are given below. -/
theorem retained_rg_cancellation_requires_the_mass_insertion
    (jet : PionAmplitudeJet) (m p : Real) (scales : Set Real)
    (domain : jet.AdmissibleOn m p scales)
    (openScales : IsOpen scales) (connected : IsPreconnected scales)
    (running : ∀ mu ∈ scales, jet.RunsAt mu)
    (mu : Real) (inside : mu ∈ scales)
    (axialNonzero : jet.couplings.axialCoupling ≠ 0)
    (contactNonzero : jet.couplings.c0 mu ≠ 0) :
    (∀ left ∈ scales, ∀ right ∈ scales,
      jet.leadingCoefficient p left = jet.leadingCoefficient p right ∧
        jet.firstCoefficient m p left = jet.firstCoefficient m p right) ∧
    (∃ other ∈ scales,
      jet.withoutMassInsertion.firstCoefficient m p other ≠
        jet.withoutMassInsertion.firstCoefficient m p mu) := by
  exact ⟨fun left leftIn right rightIn => jet.coefficients_agree_on_connected_scales
      m p scales domain openScales connected running left right leftIn rightIn,
    jet.mass_insertion_omission_changes_a_retained_prediction m p scales domain openScales
      mu inside (running mu inside) axialNonzero contactNonzero⟩

/-- On a regular leading S-matrix, the source normalization loses neither
retained coefficient. Zero momentum and a zero leading S-matrix are not
covered by this equivalence. -/
theorem retained_scattering_readout_eq_iff (mass p : Real) (left right : Complex × Complex)
    (massNonzero : mass ≠ 0) (momentumNonzero : p ≠ 0)
    (regular : (retainedScatteringReadout mass p left).1 ≠ 0) :
    retainedScatteringReadout mass p left = retainedScatteringReadout mass p right ↔ left = right := by
  let factor : Complex := ((mass / (4 * Real.pi) * p : Real) : Complex)
  have factorNonzero : factor ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (div_ne_zero massNonzero (mul_ne_zero (by norm_num) Real.pi_ne_zero)) momentumNonzero
  have slopeNonzero : 2 * Complex.I * factor ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) factorNonzero
  constructor
  · intro equal
    have leading := congrArg Prod.fst equal
    change 1 + 2 * Complex.I * factor * left.1 = 1 + 2 * Complex.I * factor * right.1 at leading
    have sameLeading := mul_left_cancel₀ slopeNonzero (add_left_cancel leading)
    have first := congrArg Prod.snd equal
    change factor * left.2 / (1 + 2 * Complex.I * factor * left.1) =
      factor * right.2 / (1 + 2 * Complex.I * factor * right.1) at first
    rw [← sameLeading] at first
    exact Prod.ext sameLeading (mul_left_cancel₀ factorNonzero ((div_left_inj' regular).mp first))
  · rintro rfl
    rfl

theorem retained_scattering_readout_has_unitary_leading_value
    (jet : PionAmplitudeJet) (m p mu : Real) (momentum : 0 < p) :
    Complex.normSq (retainedScatteringReadout jet.couplings.mass p
      (jet.leadingCoefficient p mu, jet.firstCoefficient m p mu)).1 = 1 := by
  have regular := jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p momentum
  have dressing : 1 + (jet.couplings.c0 mu : Complex) * ((jet.couplings.mass / (4 * Real.pi) : Real) : Complex) *
      ((mu : Complex) + Complex.I * p) = jet.couplings.pionDiagramDenominator mu p := by
    dsimp [PionInclusiveRGFlow.pionDiagramDenominator]
    push_cast
    ring
  have identity := leading_s_matrix_is_conjugate_ratio
    (jet.couplings.mass / (4 * Real.pi)) p (jet.couplings.c0 mu) mu (by simpa only [dressing] using regular)
  rw [dressing] at identity
  have source : (retainedScatteringReadout jet.couplings.mass p
      (jet.leadingCoefficient p mu, jet.firstCoefficient m p mu)).1 =
      conj (jet.couplings.pionDiagramDenominator mu p) / jet.couplings.pionDiagramDenominator mu p := by
    convert identity using 1 <;>
      dsimp [retainedScatteringReadout, leadingCoefficient, PionInclusiveRGFlow.pionDiagramLeadingAmplitude] <;>
      push_cast <;> ring
  rw [source, Complex.normSq_div, Complex.normSq_conj,
    div_self (ne_of_gt (Complex.normSq_pos.mpr regular))]

theorem first_phase_increment_is_real
    (jet : PionAmplitudeJet) (m p mu : Real)
    (massive : 0 < m) (momentum : 0 < p) (positive : 0 < mu) :
    (jet.firstPhaseIncrement m p mu).im = 0 := by
  have regular := jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p momentum
  unfold firstPhaseIncrement retainedScatteringReadout
  rw [jet.first_coefficient_eq_normal_form m p mu massive positive]
  convert source_first_phase_correction_is_real jet.couplings jet.firstC0 m p mu
    massive momentum positive regular using 1 <;>
    dsimp [leadingCoefficient, alpha] <;> push_cast <;> ring

/-- The same finite-PDS prediction, with a compensating subleading C0
shift. This is not an exact finite shift of the full nominal C0. -/
theorem mass_reparametrization_changes_the_prediction_by_the_mass_difference
    (jet : PionAmplitudeJet) (shift : Real -> Real) (referenceMass m p mu : Real)
    (massive : 0 < m) (positive : 0 < mu) :
    ({ couplings := { jet.couplings with d2 := fun v => jet.couplings.d2 v + shift v }
       firstC0 := fun v => jet.firstC0 v - shift v * referenceMass ^ 2 } : PionAmplitudeJet).firstCoefficient m p mu =
      jet.firstCoefficient m p mu -
        ((shift mu * (m ^ 2 - referenceMass ^ 2) : Real) : Complex) /
          jet.couplings.pionDiagramDenominator mu p ^ 2 := by
  rw [first_coefficient_eq_normal_form _ m p mu massive positive,
    jet.first_coefficient_eq_normal_form m p mu massive positive]
  exact source_mass_reparametrization_has_an_exact_prediction_difference
    jet.couplings jet.firstC0 shift referenceMass m p mu

theorem subleading_contact_prediction_difference
    (jet : PionAmplitudeJet) (m p mu s d s' d' : Real) :
    (jet.withSubleadingContacts s d).firstCoefficient m p mu -
      (jet.withSubleadingContacts s' d').firstCoefficient m p mu =
    -((s + d * m ^ 2 - (s' + d' * m ^ 2) : Real) : Complex) /
      jet.couplings.pionDiagramDenominator mu p ^ 2 := by
  dsimp [withSubleadingContacts, PionAmplitudeJet.firstCoefficient, graphII, graphIII,
    leadingCoefficient, PionInclusiveRGFlow.twoLoopPionAmplitude,
    PionInclusiveRGFlow.pionLogPrefactor, PionInclusiveRGFlow.pionDiagramLeadingAmplitude,
    PionInclusiveRGFlow.pionDiagramDenominator, PionInclusiveRGFlow.dressedMassInsertion]
  push_cast
  ring

/-- The same complete coefficient, not a separate fit relation: at fixed
c,r,M,gA,f, one positive momentum already distinguishes different s+d*m^2.
Conversely, equal combinations give equal predictions at every positive p. -/
theorem subleading_contact_prediction_eq_iff_combination_eq
    (jet : PionAmplitudeJet) (m p mu s d s' d' : Real) (momentum : 0 < p) :
    (jet.withSubleadingContacts s d).firstCoefficient m p mu =
      (jet.withSubleadingContacts s' d').firstCoefficient m p mu ↔
    s + d * m ^ 2 = s' + d' * m ^ 2 := by
  rw [← sub_eq_zero, subleading_contact_prediction_difference]
  have regular := pow_ne_zero 2
    (jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p momentum)
  simp only [div_eq_zero_iff, regular, or_false, neg_eq_zero, Complex.ofReal_eq_zero,
    sub_eq_zero]

theorem evaluating_current_subleading_contacts_preserves_prediction
    (jet : PionAmplitudeJet) (m p mu : Real) :
    (jet.withSubleadingContacts (jet.firstC0 mu) (jet.couplings.d2 mu)).firstCoefficient m p mu =
      jet.firstCoefficient m p mu := rfl

/-- At one fixed mass, the entire retained formula can hide graph V in the
subleading contact. This changes s, unlike withoutMassInsertion. The literal
identity does not evaluate the separate physical threshold limits of II/III. -/
theorem absorbing_the_mass_insertion_preserves_the_fixed_mass_prediction
    (jet : PionAmplitudeJet) (m p mu : Real) (massive : 0 < m) (positive : 0 < mu) :
    let absorbed : PionAmplitudeJet :=
      { couplings := { jet.couplings with d2 := fun _ => 0 }
        firstC0 := fun v => jet.firstC0 v + jet.couplings.d2 v * m ^ 2 }
    absorbed.leadingCoefficient p mu = jet.leadingCoefficient p mu ∧
      absorbed.firstCoefficient m p mu = jet.firstCoefficient m p mu := by
  constructor
  · rfl
  · simpa using jet.mass_reparametrization_changes_the_prediction_by_the_mass_difference
      (fun v => -jet.couplings.d2 v) m m p mu massive positive

/-- Absorbing D2 does not eliminate its mass-dependent running. This is the
RG equation of s+d*m^2, not the original mass-independent equation for s. -/
theorem absorbed_contact_running_contains_the_mass_source
    (jet : PionAmplitudeJet) (m mu : Real) (running : jet.RunsAt mu) :
    HasDerivAt (fun v => jet.firstC0 v + jet.couplings.d2 v * m ^ 2)
      (2 * (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu *
          (jet.firstC0 mu + jet.couplings.d2 mu * m ^ 2) +
        (jet.couplings.mass / (4 * Real.pi)) * jet.couplings.c0 mu *
          (jet.couplings.axialCoupling ^ 2 / jet.couplings.pionDecayConstant ^ 2) +
        jet.couplings.pionLogCountertermSlope mu / mu * m ^ 2) mu := by
  convert running.2.1.add (running.2.2.2.mul_const (m ^ 2)) using 1 <;> ring

/-- At fixed real dressing, momentum and scale, the explicit logarithmic
coefficient cannot be canceled at two masses by a single mass-independent
constant/derivative contact shift. The quantified a,b are shared between the
masses. This tests the retained operator basis, not arbitrary scheme changes
or the chiral identification of m_pi^2 with quark masses. -/
theorem mass_independent_contacts_do_not_cancel_the_pion_log_at_two_masses
    (jet : PionAmplitudeJet) (mu p m1 m2 : Real)
    (physical : jet.couplings.PhysicalAt) (momentum : 0 < p)
    (axial : jet.couplings.axialCoupling ≠ 0) (contact : jet.couplings.c0 mu ≠ 0)
    (positive : 0 < m1) (distinct : m1 < m2) :
    ¬∃ a b : Real,
      jet.couplings.pionLogPrefactor m1 mu p =
        ((a + b * p ^ 2 : Real) : Complex) / jet.couplings.pionDiagramDenominator mu p ^ 2 ∧
      jet.couplings.pionLogPrefactor m2 mu p =
        ((a + b * p ^ 2 : Real) : Complex) / jet.couplings.pionDiagramDenominator mu p ^ 2 := by
  have regular := jet.couplings.real_dressing_cannot_vanish_at_positive_momentum mu p momentum
  have slopePositive : 0 < jet.couplings.pionLogCountertermSlope mu := by
    unfold PionInclusiveRGFlow.pionLogCountertermSlope
    exact mul_pos (div_pos (mul_pos (sq_pos_of_pos physical.1)
      (sq_pos_of_ne_zero axial)) (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_ne_zero Real.pi_ne_zero)) (sq_pos_of_pos physical.2)))
      (sq_pos_of_ne_zero contact)
  rintro ⟨a, b, first, second⟩
  rw [jet.couplings.pion_log_prefactor_is_dressed_mass_slope,
    div_left_inj' (pow_ne_zero 2 regular)] at first second
  have firstReal := Complex.ofReal_injective first
  have secondReal := Complex.ofReal_injective second
  have equal : m1 ^ 2 = m2 ^ 2 :=
    mul_right_cancel₀ (ne_of_gt slopePositive) (firstReal.trans secondReal.symm)
  nlinarith

namespace Diagnostics

def unitaryJet : PionAmplitudeJet :=
  ⟨PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow, fun _ => -1 / 2⟩

theorem unitary_jet_runs (mu : Real) (positive : 0 < mu) : unitaryJet.RunsAt mu := by
  obtain ⟨hc, hs, hr, hd⟩ := PionAmplitudeJetCalculus.Diagnostic.actual_derivatives mu positive
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hc using 1 <;> dsimp [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  · convert hs using 1 <;> dsimp [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  · convert hr using 1 <;> dsimp [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow] <;> ring
  · convert hd using 1 <;>
      dsimp [PionInclusiveRGFlow.pionLogCountertermSlope, unitaryJet,
        PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow] <;>
      field_simp [Real.pi_ne_zero] <;> ring

theorem unitary_jet_is_admissible (m p : Real) (massive : 0 < m) (momentum : 0 < p) :
    unitaryJet.AdmissibleOn m p (Set.Ioi 0) := by
  refine ⟨?_, massive, momentum, ?_⟩
  · dsimp [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow,
      PionInclusiveRGFlow.PhysicalAt]
    constructor <;> positivity
  · intro mu inside
    exact inside

theorem the_actual_model_needs_the_mass_insertion (m p : Real)
    (massive : 0 < m) (momentum : 0 < p) :
    (∀ left > 0, ∀ right > 0,
      unitaryJet.leadingCoefficient p left = unitaryJet.leadingCoefficient p right ∧
        unitaryJet.firstCoefficient m p left = unitaryJet.firstCoefficient m p right) ∧
    (∃ other > 0,
      unitaryJet.withoutMassInsertion.firstCoefficient m p other ≠
        unitaryJet.withoutMassInsertion.firstCoefficient m p 1) := by
  have domain := unitary_jet_is_admissible m p massive momentum
  constructor
  · intro left leftPositive right rightPositive
    exact unitaryJet.coefficients_agree_on_connected_scales m p (Set.Ioi 0) domain
      isOpen_Ioi (convex_Ioi (0 : Real)).isPreconnected unitary_jet_runs
      left right leftPositive rightPositive
  · exact unitaryJet.mass_insertion_omission_changes_a_retained_prediction m p (Set.Ioi 0)
      domain isOpen_Ioi 1 (by norm_num) (unitary_jet_runs 1 (by norm_num))
      (by norm_num [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow])
      (by norm_num [unitaryJet, PionAmplitudeJetCalculus.Diagnostic.unitaryLeadingFlow])

end Diagnostics

end PhysicsLogic.Papers.KaplanSavageWise1998.PionAmplitudeJet
