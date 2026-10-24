# Ramsey 1950 Formalization Target

## Primary Source

Norman F. Ramsey, *A Molecular Beam Resonance Method with Separated
Oscillating Fields*, Physical Review 78 (1950), 695-699,
doi:10.1103/PhysRev.78.695.

The original publisher PDF and a search-only text extraction are archived
under:

`references/paradigm/atomic-molecular-optical/ramsey-1950/`

The article ends in the upper part of journal page 699. The unrelated Ramsey
article beginning below it on the same scanned page is outside this target.

Torrey's original supporting reference is archived in the same directory:
`torrey-1941-original.pdf` and its text extraction. H. C. Torrey,
*Notes on Intensities of Radiofrequency Spectra*, Physical Review 59 (1941),
293-299, [doi:10.1103/PhysRev.59.293](https://doi.org/10.1103/PhysRev.59.293).
Equations (7)-(9), (11), (14), and Appendix II ground the response-parameter
conversion, numerical optimization, and full-width convention. The article
ends above the unrelated Hartree paper on page 299. This is a supporting
reference, not an additional active paper target.

## Laboratory Initial-Value Solution

The equation-(4) pulse now retains arbitrary entrance time and initial
complex vector in the laboratory basis. Its frame rates are the common
angular energy minus/plus half the applied angular frequency. Lean
differentiates the actual phases, reconstructs the equation-(3) generator
with the diagonal frame correction, and proves the initial condition and
normalization. `SourceLaboratoryPulseSolutionAt` is derived from the
existing calibrated source inputs and retained by the established transition.

The result concerns each constant-drive pulse segment, not a single
constant-drive equation across the switched apparatus. A normalized free
upper-state history provides an inhabited test: a vanishing rotating
generator does not make its nonzero laboratory energy disappear.
The conjugation-only generator fails the actual differential equation,
even though the correct frame transformation preserves both energy-basis
probabilities.

## Required Formal Content

`PhysicsLogic/Papers/Ramsey1950.lean` must distinguish:

1. a two-state molecular beam and its ordered first-pulse, intermediate, and
   second-pulse regions;
2. absence of the oscillating drive in the intermediate region from continued
   fixed-field evolution there;
3. matched oscillating fields from the time-dependent Schrodinger, pulse,
   free-phase, space-mean-energy, successive-evolution, amplitude, and
   probability calculations, with the actual energy-valued Hamiltonian in
   equations (1)-(3), its rotating-frame reduction, and the three complex
   endpoint vectors in equations (8a-f); derive equation (12) by composing
   those vectors and taking the selected squared modulus, while retaining
   equations (5) and (11)'s detuning, generalized pulse frequency, mixing
   coefficients, and pulse/free phases;
4. the spin-one-half magnetic-moment specialization, its weak perpendicular
   field rotating about the fixed field, and the imported Majorana-formula
   extension to higher spin from the generic two-state probability;
5. actual equality between the drive frequency and the intermediate-region
   mean transition frequency, which makes the free-flight phase
   `(omega_mean - omega_drive) * L / v` vanish for every positive molecular
   velocity, from an off-resonant nonzero-integer `2*pi` phase coincidence
   at one velocity that fails at a distinct positive velocity;
6. a single-velocity transition probability from its average over the beam's
   velocity distribution, with fixed apparatus dimensions, selected pulse and
   free transit times inverse to the selected velocity, distribution-level
   transit-time variation as a local setup, and the single-velocity
   transition result consumed explicitly; every positive-speed integrand is
   the actual coherent response of the calibrated pulse Hamiltonian and
   intermediate spatial profile, not an arbitrary bounded function;
7. the near-resonance and far-from-resonance approximations from the explicitly
   interpolated intermediate interval, with distinct inhabited frequency
   domains and explicit pointwise near-error and pulse-envelope-weighted
   far-dephasing estimates; distinguish the literal equation-(18) half
   harmonic from the doubled harmonic derived from equation (15);
8. the selected `0.600 pi` pulse-strength optimization from the sharper but
   weaker `0.200` alternative, as printed in equations (20) and (21);
   import the unrounded Torrey maximum separately and require a response-error
   bound before deducing near-optimality of the printed setting;
   distinguish equation (21)'s literal `0.200` from Figure 1's one-third
   field prescription, which instead gives `0.200 pi` at the selected setting;
9. the central maximum, subsidiary spacing, and broad-envelope widths;
10. theoretical curves and widths from Kusch's reported potassium observation
   in Fig. 3 and Table I, including the actual `24 cm` separation,
   `2.5 cm` interaction-region length, `4.3 x 10^4 cm/sec` molecular speed,
   theoretical `1.16`, `2.2`, and `24.0 kc` entries, independently observed
   `1.2`, `2.3`, and `30.0 kc` entries, explicit cycle-to-kilocycle conversion,
   and the nonzero residuals of both printed coefficient sets against Table I;
   the observation setup remains local while the calculated beam curve is a
   separate predecessor input;
11. qualitative agreement and two close width comparisons from the reported
    broad-width discrepancy, retaining both narrow differences as nonzero and
    below five percent, the source's observed-normalized
    `(30.0 - 24.0) / 30.0 = 0.20`, the distinct theory-normalized value
    `(30.0 - 24.0) / 24.0 = 0.25`, and the separate frequency offset between
    the sharp resonances and broad background;
12. Ramsey's two probable but unestablished interpretations separately: the
    sharp-versus-broad offset from different intermediate-versus-wire-vicinity
    mean fields, and the broad-width discrepancy from local field-strength
    variations near the oscillating-current wires;
13. longitudinal fixed-field averaging from the still-required transverse
    uniformity across the beam;
14. the same-length `0.6` width comparison from the experiment-specific
    roughly twentyfold narrowing relative to a broad inhomogeneity-limited
    background, with the actual Table I observed ratio
    `30.0 / 1.2 = 25` and no assertion of exact twentyfold or universal gain;
    the conventional response is Torrey's single-region integral, with
    cyclic-frequency scaling, actual FWHM and a separate rounded nominal
    coefficient; common effective length gives `40/67`, not exact `0.6`,
    while common total magnetic length retains the finite `2l/L` correction;
15. high-frequency convenience and proposed neutron-in-iron spectroscopy from
    completed applications;
16. operational access to the intermediate-region mean splitting from the
    directed separated-field procedure, implementing apparatus, and agent
    access, without asserting actual performance or observer-independent
    existence.

## Shared-Layer Decision

The paper realizes `PhysicsLogic.Philosophy.Observability`: the separated-
field apparatus, procedure, and inferred intermediate-region mean splitting
establish `OperationalAccessContext.OperationallyAccessible`. The paper does
not populate the separate performance or physical-existence contexts. Its
selected-agent access also projects to the weaker nonvacuous system-scoped
availability sector for the intermediate splitting; that projection forgets
the procedure and apparatus rather than replacing them.

After the independent Rabi et al. 1939 benchmark, Ramsey also realizes the
narrow `PhysicsLogic.Framework.ResonantTransitionSpectroscopy` route. The
shared route retains only controlled drive, calculated transition response,
resonance-locating readout, and access to a selected spectroscopic quantity.
Ramsey's two pulse regions, drive-free fixed-field evolution, velocity
average, interpolation, and fringe-width structure remain paper-local. The
complete Ramsey result also projects to the direct nonvacuous shared
spectroscopy proposition, which keeps the selected transition, averaged
resonance readout, resonance location, and operational access together on one
model.

The adapter must consume the shared route stage by stage. The complete physical
result does not store any implication-valued calculation contract. Instead,
the adapter receives the pulse/free/pulse, resonance-mechanism, beam-average,
middle-interval, and pulse-strength/width contracts as independent hypotheses.
It reconstructs the separated-field setup from the shared controlled setup,
replays those contracts, reconstructs the local transition from the shared
driven-transition result, and takes the readout selection and mean frequency
from the shared resonance readout before exposing operational access. Cached
complete-result outputs alone are not enough.

`separated_field_setup_realizes_shared_selected_transition_setup` maps the
paper's distinct states, two applied matched oscillating fields, and selected
apparatus into the shared pre-output setup. Route assembly and grounding reuse
that same adapter. Grounding consequently requires the actual separated-field
setup but no pulse evolution, velocity average, line shape, resonance readout,
or operational splitting output. The output-led established result records
the realized spectroscopy facts and reconstructs its implication-valued route.

The source-sensitive theorem
`separated_field_interference_realizes_source_structural_spectroscopy_explanation`
starts instead from `SeparatedFieldSetup`, the pulse/free/pulse calculation,
`VelocityAveragingSetup`, the interference and beam-average calculations,
the intermediate-interval assessment, line-shape calculation, application
assessment, and `MethodAdvantagesSetup`. It retains
`separatedPulseFreePulseInterferenceAndVelocityAveragedFringe` as Ramsey's
paper-local derivation and constructs the no-drive-region extraction from the
application assessment. It does not accept `CompleteRamseyConclusion` or an
established shared spectroscopy endpoint.

The field-free magnetic-interference framework remains inapplicable: Ramsey
removes the oscillating drive between the interaction regions but retains a
fixed field and relative phase evolution. The paper also does not compare a
coherent prediction with an incoherent mixture, so no coherence/decoherence
adapter is claimed.

## Acceptance Criteria

- All thirteen source-faithful routes terminate in substantive Lean theorems:
  pulse/free/pulse transition, magnetic-moment specialization, resonance
  mechanism, beam average,
  interpolation scope, pulse strength and widths, empirical comparison,
  offset interpretation, discrepancy interpretation, field averaging and
  precision, applications, operational access, and complete scoped result.
- Undischarged mathematical calculations are explicit theorem hypotheses with
  their exact downstream outputs visible. The finite two-state matrix algebra,
  rotating-frame Schrodinger solution, and equation-(12) amplitude calculation
  are checked locally.
- Function-shaped evolution, averaging, and empirical-comparison contracts
  remain independent imported hypotheses; the established outputs consume
  their selected setup and certified predecessor results together with the
  corresponding contract.
- No established physical result stores the implication-valued calculation or
  assessment contract used to derive it.
- Velocity-distribution, empirical-observation, and method-access setups stay
  local; their calculations consume certified transition, resonance, and
  empirical results explicitly.
- The central transition theorem requires both pulse interactions and the
  intermediate free-phase calculation.
- `SeparatedEvolutionCalculation` supplies `SeparatedEvolutionInput`, not the
  desired final probability. Its calibrated Hamiltonian, three actual
  amplitude relations, and Born readout derive `SeparatedEvolutionOutput`.
  The final-amplitude and probability-from-amplitude relations are definitions
  of complex-vector and squared-modulus equalities, not assignable fields.
  The certified route retains a nonvacuous unitary transition and the source
  Hamiltonian's rotating-frame equation.
- `SourceFreeRegionProfile` retains the actual Hamiltonian of each positive-
  length spatial segment and the common energy basis used in equations
  (6), (8c-d), and (9). Its chronological laboratory product solves the
  segment equations. Constant positive molecular speed derives equality of
  time and space means, and removing the common energy and drive-frame phases
  derives equation (11)'s `lambda T/2`. The selected source supplies this
  profile evolution, not an independently assigned free-phase conclusion.
- Equal lengths, Planck constants, and both space-mean energies imply equal
  laboratory propagators. Equal mean splittings suffice for equal complete
  coherent responses at every drive frequency and positive speed, including
  the same normalized velocity average. A genuinely nonuniform two-segment
  profile and a uniform profile instantiate the theorem. A common energy
  shift preserves the fringe without preserving the individual mean energies.
- The precision assessment supplies only its remaining width and empirical
  comparisons. The longitudinal-invariance and transverse-caution outputs are
  derived. Physical controls distinguish time weighting at unequal speeds,
  a static Hamiltonian with correct eigenvalues but a misaligned basis, and
  an average of transverse probabilities from the probability at the average
  splitting. No theorem asserts that every transverse nonuniformity must
  broaden every possible fringe.
- Actual balanced-pulse controls distinguish constructive and destructive
  interference from the incoherent probability one-half, and show that a
  region without the oscillating drive can change the final transition.
- The central transition result retains Ramsey's own equation (12): the
  interaction detuning `ω₀-ω`, intermediate detuning `λ`, generalized pulse
  frequency `a`, `sin θ`, `cos θ`, pulse phase `aτ/2`, free phase `λT/2`, and
  selected probability value appear in one checked equality.
- Nonzero oscillating coupling is retained with equation (12), and a checked
  theorem derives positive generalized pulse frequency so the mixing ratios
  do not rely on Lean's totalized division at zero.
- `nonzero_coupling_normalizes_mixing_coefficients` derives the actual
  two-state `sin(theta)^2 + cos(theta)^2 = 1` identity, and the full printed
  equation-(12) probability is proved to lie in `[0,1]`; a physical
  countermodel obtains `16` from the same algebraic expression when the
  mixing coefficients are not normalized.
- The selected equation-(12) transition and complementary no-transition
  outcome form a normalized single-velocity probability pair.
- `MolecularBeamVelocityAverageReadout` retains positive selected and
  most-probable speeds, positive pulse/free lengths, the corresponding
  inverse-speed transit times, the original `2 y^3 exp(-y^2)` weight on
  `y > 0`, and the actual continuous integral. Lean proves its normalization
  and the integrability of the coherent response. Order arguments require
  integrability; unrestricted monotonicity of Lean's totalized integral is
  false and is explicitly rejected by a countermodel.
- `SourceBeamIntegralInputAt` supplies physical readout calibration, the
  coherent response at every positive speed, and the numerical evaluation.
  `source_beam_integral_input_derives_exact_average` derives the selected-
  speed consistency, integrability, normalized probability bounds, and
  equality to the exact continuous average. This theorem is usable without
  any near/far approximation inputs.
- `VelocityDistributionAverageCalculation` supplies
  `VelocityDistributionAverageInput`, not the desired output. Its separate
  `SourceBeamApproximationInputsAt` retains user-chosen accuracy controls,
  pointwise near-error envelopes, and bounds on both actual weighted
  oscillatory moments. Lean derives inhabited near/far frequency sweeps and
  their averaged error bounds. No numerical error budget is attributed to
  the original paper.
- The original equations (14)-(16) are actual integrals. Lean derives printed
  equation (17), and derives from equation (15) a final term involving
  `I(2*a*l/alpha)`. The original equation (18) instead prints
  `I(a*l/(2*alpha))`. Both expressions remain available, with a checked
  physical counterexample showing that the actual integral need not equal
  the literal printed expression.
- Countermodels preserve bounded single-velocity probabilities while deleting
  weight normalization and preserve named bounded averages while choosing
  zero selected velocity. Further actual coherent examples separate matching
  one speed from the whole beam, bare phase cancellation from pulse-weighted
  phase mixing, and coherent resonance from the dephased average.
- `complete_ramsey_result_exhibits_normalized_shared_resonant_spectroscopy`
  uses the normalized beam-averaged outcome, not the distinct selected-speed
  equation-(12) outcome.
- A finite countermodel keeps a named transition-probability label while
  falsifying the explicit equation-(12) value. It retains nonzero coupling,
  an admissible probability, normalized sine/cosine mixing, and explicit
  pulse/free phases, so the missing relation is the probability equality
  itself rather than its physical domain.
- The magnetic route requires an explicit spin-one-half field geometry and an
  imported Majorana bridge before obtaining the higher-spin extension.
- The beam resonance theorem requires velocity averaging and records the
  interpolated middle interval as interpolation rather than calculation.
- The selected pulse/free transit-time relation and distribution-level
  transit-time variation remain distinct: one selected velocity does not by
  itself supply the beam-wide reason for averaging. The finite witness
  retains positive region lengths and velocity plus both inverse-velocity
  transit equations while the minimum and maximum beam velocities coincide.
- The line-width countermodel retains positive most-probable speed,
  separation length, and central width while falsifying the independent
  `0.64 alpha/L` equation-(22) coefficient.
- The selected `0.600 pi` prescription is calibrated to the same actual
  `2*b*l/alpha` used by the Hamiltonian and positive-speed beam integral.
  Equation (19) follows exactly at resonance in both regions. With only
  free-region resonance, the near approximation yields that expression,
  and the established line-shape route retains the supplied error bound on
  the actual beam response. This does not prove a numerical optimizer or
  assign an error estimate that the original paper did not give.
- `ResonanceLineShape.nearResponse` is the actual normalized integral as a
  function of dimensionless frequency. Lean proves its probability bounds,
  symmetry, and central maximum. `CentralFWHMAt` requires positive width and
  peak, a global central maximum, the first half-height crossing, and symmetry.
  Its width is unique and scales to physical frequency by `alpha/L`.
  The source spelling "half-width" is retained in legacy identifiers, but
  Torrey's equations (11) and (14) identify this as full width at half maximum.
- `TorreyPeakOptimizationInputAt` is an independent imported result about
  the integral at an unrounded parameter. The numerical calculation retains
  separately supplied validation controls, including response error below one
  and the difference between nominal equation-(22) width and actual FWHM.
  Those controls are not claimed historical error estimates. The source map
  propagates the imported-result status only to conclusions using optimization,
  not to the independently retained printed formulas. Numerical quadrature and
  the actual near-profile half-height roots remain explicit calculation inputs.
  These widths belong to the near approximation. Transferring them to the
  exact response would require control over the relevant frequency interval
  and stability of the half-height crossing; an amplitude-error bound alone
  is not asserted to establish an exact-response linewidth.
- `WidthComparisonReadout` separates nominal widths, actual widths of the
  calculated profiles, and the two numerical error bounds. Its source adapter
  uses `alpha/L` for the near profile and the conventional cyclic coupling for
  the reference profile. `CalculatedProfileWidthsAt` retains both actual FWHM
  propositions and both controlled errors on that same readout.
- A strict nominal gap larger than the sum of the width errors implies strict
  narrowing of these calculated profiles. The nominal source comparison also
  suffices when the error sum is below `(2/5 - nominalRatioError)` times the
  nominal reference width. No width-order conclusion is stored as an input.
- When `nominalReference - referenceError` is positive, the ratio error is
  bounded by `(narrowError + abs(nominalNarrow/nominalReference) * referenceError)`
  divided by that lower bound. The actual ratio's error from `0.6` is at most
  this allowance plus the independently established nominal-ratio error.
  Positivity of the actual reference width alone does not justify this bound.
- Four inhabited bounded-profile controls reject ignoring either width error,
  using a nonstrict gap to conclude strict ordering, and using an unresolved
  denominator. The independent `RamseyWidthValidationClient` has computed
  FWHM values `61/100` and `103/100`, nonzero errors, and three audited public
  API uses. Its ratio bound is `11/240` while its actual error from `0.6` is
  `4/515`. The eight named source theorems are checked individually; no
  production countermodel is imported. These are diagnostic profiles, not
  historical fits. The fidelity matrix now contains 47 inhabited boundaries.
- `FirstPositiveSidePeakAt` requires a positive noncentral strict local
  maximum, lower than the central peak, nearest among positive strict local
  maxima, and separated from the center by a lower valley. Its location is
  unique and scales by `alpha/L`. The near-profile peak-location calculation
  and its difference from the nominal subsidiary spacing remain explicit
  numerical inputs. A positive plateau fails the strict-peak condition.
- `SourceBackgroundReadout` contains a completed probability curve, its peak
  angular frequency, actual cyclic FWHM, and validation tolerances, not proofs.
  `SourceBroadBackgroundInputAt` separately requires continuity, probabilities
  between zero and one-half, a symmetric central FWHM, a nominal-width error,
  and peak-frequency calibration to the interaction-region transition.
  Its tails match the derived equation-(15) integral only on the controlled
  far-frequency domain. This is an explicit completion, not a claim that the
  original paper calculated the entire background. Figure 2's dotted middle
  interval remains interpolated. The literal equation-(18) expression is
  still distinct: its equality with this completion requires the separately
  retained harmonic condition.
- The line-shape input supplies that completion and the actual subsidiary
  peak, not the named width/structure outputs. Lean derives those outputs,
  their physical frequency scaling, and the completed background's inherited
  exact-response error bound only at far-domain frequencies. The completed
  broad FWHM is strictly greater than the near-profile central FWHM. No global
  exact-response linewidth follows from these assumptions.
- Two continuous, symmetric bounded diagnostic backgrounds agree at every
  frequency outside a common interval but have different actual FWHM values.
  They disprove unique recovery of the completed width from the tails alone;
  they are not asserted to match the Ramsey integral. The independent
  `TailOnlyLineWidth` consumer uses shared record-access logic to reject width
  identification from an outer probe and recover it from a calibrated inner
  probe. The plateau test independently rejects mistaking a flat response for
  a resolved local peak.
- Figure 2 and equation (22) now have distinct `SourceWidthCoefficients`:
  `(0.65, 1.22, 1.4)` and `(0.64, 1.23, 1.4)`. Their first two entries use
  `alpha/L`; their broad entries use `alpha/l`. Lean derives the two opposing
  near-feature differences with magnitude `alpha/(100 L)` and the equality
  of the broad nominal widths. No explanation of the printed differences or
  exact identity of the numerical roots is inferred.
- Fitting one actual central width to both nominal displays requires that
  the two error allowances sum to at least `alpha/(100 L)`. This reuses the
  existing width-comparison API; neither display supplies the actual root or
  either error. A bounded-profile witness fits both with nonzero errors while
  rejecting exact identification. Another physical beam rejects use of the
  narrow-feature frequency axis for the broad background. The independent
  five-theorem client uses fresh geometry and a computed positive profile.
- A normalized coherent pulse with transition probability one-half satisfies
  a one-half near-optimality budget but is not an exact maximizer. A diagnostic
  Lorentzian pair has actual positive FWHM values two and one, yet the weaker
  peak is below a fixed threshold. Neither witness claims to fit Ramsey's data.
  The independent `WeakLineIntensity` consumer uses the shared measurement
  logic: bounded detector error permits identical records with and without a
  weak line at low intensity, while a higher intensity admits a calibrated
  decoder. No statistical noise law or experimental precision is inferred.
- The paragraph after equation (20) now has an explicit velocity-selection
  reconstruction. The transition probability is `sin(area/y)^2`; weighting
  the incident `2 y^3 exp(-y^2)` beam and normalizing by its actual transition
  probability gives the speed law among transitions. At double resonance,
  this uses the existing coherent beam and its established averaging route.
  Conditioning requires strictly positive total transition probability.
- Removing the common `area^2` factor gives the dominated integrand
  `2 y exp(-y^2) sinc(area/y)^2`. Lean proves its integrated continuity,
  the quadratic signal limit, and the positive-field selected-density limit
  `2 y exp(-y^2)`, normalized to one. Its ratio to the incident density is
  `1/y^2`, so the enhancement is relative, not an assertion that more slow
  molecules arrive in absolute numbers. Zero drive has zero transition mass
  and cannot be identified with this conditioned limit.
- Within `0 < area/slow <= pi/2`, slower positive speeds have longer transit
  times and larger transition probabilities. Halving the field retains a
  strictly larger fraction of slow-speed than fast-speed transitions. These
  are qualified finite-field deductions, not a global monotonic law over the
  whole beam. Every nonzero area has supported speeds outside the small-phase
  domain, and coherent oscillations can reverse a speed comparison. The
  actual FWHM comparison remains an independent numerical input; selection
  alone does not establish a linewidth. Six independent client theorems test
  fresh beam dimensions, retuned coupling, speed selection and the limits.
- Dividing the actual near-response profile by its positive center yields
  the cosine-squared interference average over the transition-selected speed
  density. Lean proves the normalized weak-field profile limit using dominated
  integration; the limit is not evaluation of the totalized zero-drive ratio.
  It is an average of the speed-dependent phase, not the phase at mean speed.
  A normalized two-speed witness has average response zero at a coordinate
  where the mean-speed substitution gives one half.
- Positive amplitude scaling and positive peak normalization preserve the
  actual central FWHM in both directions. The established line-shape route
  therefore retains its computed width in the selected-speed representation.
  This transport uses the existing root calculation; the pointwise weak-field
  limit alone does not establish convergence of widths or their ordering.
- The controlled near-frequency sweep retains its error after normalization
  by the specified near-model peak. The bound is absolute error divided by
  that positive peak, not an unchanged error or a comparison with an
  independently normalized exact peak. Two bounded diagnostic curves retain
  FWHM values two and four and normalized discrepancy `3/10` while their
  uniform absolute discrepancy is bounded by an arbitrarily small positive
  signal scale. A concrete `1/10000` instance is an inhabited fidelity
  boundary, not a fitted historical error model. Seven independent client
  theorems test the averaging, limits, root transport, and error amplification.
- The fixed-coordinate weak-field profile limit concerns the calculated near
  model, not automatically the exact experiment. Nonzero interaction detuning
  forces `abs(detuning) < abs(2 coupling)` within the near regime. An inhabited
  same-geometry, same-detuning beam leaves that regime when the coupling is
  weakened; the independently audited sweep theorem retains its applicability
  hypothesis and positive reference peak.
- The weaker `0.200` prescription changes the actual coupling while retaining
  the geometry, speed scale and detunings. Two inhabited diagnostics separate
  a correctly quoted area from its physical calibration, and equal calibrated
  areas/equal on-resonance beam response from the speed-dependent width scale.
  The independent consumer uses only shared coherent-evolution APIs and obtains
  equal areas and resonant peaks with distinct off-resonance probabilities.
- The original Figure 1 caption says one-third oscillating-field strength,
  whereas equation (21) prints `0.200`, without pi. The caption model changes
  the same coupling by exactly one-third and therefore has area `pi/5`, not
  `1/5`. Lean derives this difference from the calibrated selected area.
  Both source statements are retained; no silent correction or asserted
  explanation for the discrepancy is made. An inhabited physical-beam test
  excludes identifying their two areas.
- `ConventionalBeamParameters` specifies positive cyclic coupling, driven
  length and speed scale. `conventionalResponse` is Torrey equations (4)-(7)'s
  actual single-pulse integral. Its integrand realizes the shared nonvacuous
  coherent-transition contract, its center is the equation-(19) integral,
  and its FWHM scales with cyclic coupling. The near-resonant effective model
  is not claimed to be an exact linearly driven laboratory solution.
- The conventional nominal coefficient is the separately printed `1.072`
  in Torrey equation (12). Multiplying the printed `1.787` and `0.600`
  coefficients gives `1.0722`; their difference `1/5000` is checked, not
  suppressed. Actual conventional FWHM and its difference from the nominal
  value remain explicit numerical-validation inputs.
- At a common effective length, the displayed nominal widths give
  `0.64/1.072 = 40/67`, with difference `1/335` from `3/5`. The physical
  pulse/free/pulse region has total length `L+2l`; a conventional region of
  that same length gives nominal ratio `(40/67)*(1+2l/L)`. The formal
  comparison therefore consumes a finite-pulse allowance `2l/L <= eta`
  and a ratio budget at least `1/335+(40/67)*eta` and below `2/5`.
  Lean derives both the qualified `0.6` comparison and strict nominal
  narrowing. These are validation controls, not historical error bars or a
  calculated finite-pulse correction to the exact line shape.
- A positive, nominally tuned long-pulse diagnostic has common total length
  but nominal ratio `80/67`, excluding unqualified extrapolation of the
  displayed width formulas. It lies outside the controlled short-pulse
  comparison; it is not a claim that the exact Ramsey experiment is broader.
- The empirical theorem preserves qualitative agreement, quantitative width
  comparisons, sharp-versus-broad frequency offset, and broad-width
  discrepancy. Two later routes preserve the probable explanations as
  distinct, unestablished interpretations.
- `OriginalPotassiumApparatusValuesAt` retains the actual `24 cm`, `2.5 cm`,
  and `43000 cm/sec` apparatus values; the two Table I columns retain all six
  independent theoretical and observed kilocycle entries. The former
  displayed-precision predicate is now explicitly named coarse consistency;
  the old name remains a compatibility alias. Its `0.1 kc/s` envelope is not
  a decimal-rounding certificate or a historical uncertainty.
- The established empirical route retains signed equation-(22)-minus-Table-I
  residuals `(-1/75, 3/800, 2/25) kc/s`. Figure 2's corresponding residuals
  are `(11/2400, -17/1200, 2/25) kc/s`. The equation-(22) central residual
  exceeds the `1/200 kc/s` bound necessary for rounding to a hundredth. Thus
  coarse consistency cannot certify that Table I was obtained by decimal
  rounding of equation (22). No alternative historical calculation or cause
  of the discrepancies is asserted.
- The selected observed widths retain their cycles-to-kilocycles conversion,
  and `observedWidthsReportedAt` cannot be satisfied by an opaque named
  observation without the complete apparatus, both table columns, coarse consistency,
  and measured-unit evidence.
- The narrow-width agreement predicates require distinct nonzero relative
  errors below five percent; the broad discrepancy predicate derives the
  stated twenty percent only with the observed `30.0 kc` denominator, while a
  separate checked theorem gives twenty-five percent with the theoretical
  `24.0 kc` denominator.
- The experiment-specific narrowing predicate is supported by actual positive
  measured widths and a ratio between twenty and thirty. The exact Table I
  ratio is twenty-five, not exactly twenty, and neither this one experiment
  nor the quoted approximate description establishes a universal gain.
- Concrete source-valued countermodels separate rounded output from exact
  theoretical equality, close narrow agreement from the missing broad-width
  observation, both table columns from the actual apparatus and its width
  formula, cycle values from kilocycle values, observed-normalized from
  theory-normalized percentages, and approximately twentyfold gain from
  exactly twentyfold gain. A nonvacuous witness simultaneously realizes the
  complete original apparatus and both printed table columns.
- Independent empirical-atom coverage and the complete paper conclusion
  retain all of the original Table I values rather than erasing them inside
  generic curve-agreement or width-discrepancy relation names.
- The method theorem derives operational accessibility and its weaker
  nonvacuous availability projection without deriving performance or physical
  existence.
- Countermodels protect every major non-implication listed above.
- The shared spectroscopy source diagnostic also uses the actual comparison
  length `L+2l` and Torrey's separate nominal `1.072` coefficient. Its former
  exact `0.6` assertion and Boolean same-length flag have been removed.
  Positive short-pulse data give a controlled, inexact nominal comparison;
  wrong length, forced ratio, insufficient budgets, and long-pulse data fail
  their corresponding stronger claims. The independent nominal-width client
  uses different dimensions and no production diagnostic witnesses. It
  retains the distinction between nominal coefficients and actual FWHM.
- A broad-width discrepancy does not supply the separate probable explanation
  of the sharp-versus-broad resonance offset.
- Every source-map route has exhaustive semantic coverage.
- The shared spectroscopy adapter realizes the model-native nonvacuous route,
  and every retained selected object and relation family is directly active
  in that proposition.
- The shared adapter replays controlled setup, driven transition, and located
  readout through retained Ramsey calculations instead of bypassing shared
  inputs with cached complete-result outputs.
- The source-sensitive theorem consumes the raw separated-field route and
  cannot consume the complete paper conclusion, ordinary structural
  explanation, or established shared spectroscopy endpoint.
- All source, policy, build, formal-logic, and axiom audits pass.
