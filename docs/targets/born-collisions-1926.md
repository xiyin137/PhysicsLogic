# Born 1926 Collision Mechanics Target

## Primary source

Max Born, *Quantenmechanik der Stossvorgaenge*, *Zeitschrift fuer Physik*
38 (1926), 803-827.

The archived original article is:

- `references/paradigm/quantum-mechanics/born-collisions-1926/born-1926-original.pdf`

No author TeX exists. Source anchors use the original German journal pages.

## Formal scope

`PhysicsLogic/Papers/BornCollisions1926.lean` captures:

1. Born's introduction-level test scope: periodic processes are unsuitable,
   the aperiodic stationary collisions of this paper are only a partial test,
   and the decisive nonstationary question of whether damped probability-wave
   interference explains apparently spacetime-free coupling remains open;
2. normalized discrete eigenmodes, superposition coefficients, additive
   state frequencies, the explicit individual weight `|c_n|^2`, and the
   associated mean-energy calculation;
3. mean normalization for the continuous spectrum, the finite-periodic
   limit fixing a momentum cell, and continuum momentum frequencies;
4. one-dimensional short-range potential scattering, convergent asymptotic
   iteration, incoming/reflected/transmitted channels, and flux balance;
5. three-dimensional free-motion asymptotics and the directional particle
   frequency assigned by the outgoing spherical-wave intensity;
6. the elastic first-Born route from a potential calculation to a directional
   scattering probability and particle-number balance;
7. the inelastic electron-atom channel equations, their explicit reduction to
   the previously established scattering method, matrix elements, shifted
   electron energy, and transition probability function;
8. excitation thresholds, elastic-only subthreshold scattering, the selected
   elastic and first inelastic channels above the first threshold, and energy
   transfer from de-excitation;
9. the tentative noncentral dipole approximation, its induced-transition
   comparison, its exclusion of spontaneous emission, and its failure for
   elastic scattering and the Ramsauer effect;
10. diffraction interpretation and qualitative interference evidence while
   retaining the deferred quantitative formula test;
11. the established collision transition weight as the probability input for
    causal evolution of the guiding field, together with Born's separate
    conservation-law scope: energy and momentum conservation restrict
    admissible paths but do not select the individual path; the proposed
    description still fails to determine individual outcomes, possible hidden
    phases remain open, and indeterminism is practical rather than
    demonstrated ontic indeterminism;
12. the expected radiation analogy, free emission as a decay initial-value
    problem for coupled matter/electromagnetic equations, and the coupling,
    lifetimes, transition probabilities, damping, and linewidths left open.

## Logical cautions

- An admissible amplitude associated with a selected state does not by itself
  calculate a probability weight.
- A calculated squared-amplitude weight requires a separate physical
  interpretation as an outcome probability or ensemble frequency.
- The section-1 coefficient rule is formula-level: the selected real weight
  equals the complex norm square of the selected coefficient. An amplitude
  label alone does not supply that equality, and the later elastic/inelastic
  scattering weights remain distinct paper-local calculations because the
  inelastic formula carries additional channel factors.
- The paper's periodic ensemble frequency and its field-assigned collision
  probability inhabit separate shared role interfaces even when both are
  represented by squared-amplitude weights.
- Energy conservation constrains open channels but does not calculate their
  amplitudes.
- Reusing an earlier section does not license importing all of its conclusions.
  Section 7 consumes the established scattering method from section 6;
  thresholds consume only the inelastic energy-balance output; the dipole and
  practical-indeterminism branches consume the inelastic transition-weight
  output; the diffraction-evidence branch consumes the directional-frequency
  output.
- An implication-valued calculation or assessment clause is a sourced physical
  contract, not a conclusion earned merely by naming its antecedent setup.
  Route certificates establish predecessor availability only. Each composite
  setup is reconstructed from the exact selected `ClaimsHold` atoms, and the
  route result is the later step that applies the supplied contract to those
  checked inputs.
- One dependency-aware route-certification path handles both root and
  dependent branches. Raw paper-local inputs construct the complete declared
  route list through `all_routes_are_semantically_realizable`; per-identifier
  exhaustiveness projects from that construction instead of accepting finished
  route certificates as assumptions.
- Elastic-only scattering below the first excitation threshold does not by
  itself establish which channels open after the incident energy is raised;
  the selected first-excitation channel and above-threshold regime remain
  separate source premises.
- The short-range asymptotic argument explicitly excludes Coulomb and dipole
  tails in that stage of the paper.
- The later dipole calculation is tentative, restricted to noncentral
  collisions, and does not cover the Ramsauer effect.
- The inelastic proportionality is to induced absorption/emission
  coefficients, not spontaneous-emission probabilities.
- Qualitative interference evidence does not complete the promised
  quantitative comparison of the formula with observations.
- Successful aperiodic stationary collision formulas do not complete Born's
  decisive nonstationary test of whether damped probability-wave interference
  explains apparently spacetime-free coupling.
- Predictive branching and practical indeterminism do not establish ontic
  indeterminism without a completeness premise that Born explicitly leaves
  open through possible additional parameters.
- A particle carrying energy and momentum does not by itself state Born's
  path restriction. Energy-momentum conservation restricts admissible
  collision paths but does not select one individual path; the guiding-field
  probability assignment remains a separate logical step.
- The proposed radiation theory is an expectation and research obligation,
  not an achieved consequence of the collision calculation. Recasting free
  emission as an initial-value problem does not itself supply the missing
  coupling law or the lifetime, transition-probability, damping, and linewidth
  predictions.
- The finite countermodels retain physical values rather than truth labels:
  nonzero scattering factors can coexist with a false displayed formula;
  amplitude support, calculated weight, and interpretation are distinct;
  an inelastic energy jump can balance without an amplitude calculation; two
  electron directions can preserve the same total energy and momentum through
  recoil; a raised energy can remain below threshold; observed maxima need not
  include a quantitative formula comparison; stationary success need not
  include a nonstationary interference test; and coupled initial data need not
  supply a radiation coupling or its four prediction classes. In particular,
  performing a test is not conflated with obtaining agreement.

## Acceptance criteria

- All twelve substantive routes terminate in checked Lean theorems.
- Every source-map claim and inference has an original-paper anchor.
- Every source atom has paper-local proposition-valued semantics.
- Every route has a semantic realization theorem and exhaustive coverage.
- Raw paper-local inputs certify every source-ordered route before the
  exhaustive theorem projects individual route identifiers; no completed
  route certificate is an input to exhaustiveness.
- Every dependent route states its own setup locally, recovers inherited and
  local inputs from its exact `ClaimsHold` premise map, reconstructs composite
  setups only from those checked atoms, supplies implication-valued
  calculation and assessment clauses as independent source hypotheses, and
  applies those contracts only in result steps.
- Policy rejects certificate-output extraction, premise-ignoring step helpers,
  and ignored premise maps in Born's semantic coverage.
- Imported mathematics, approximations, evidence, interpretations,
  expectations, and open obligations remain visible in theorem signatures.
- No conclusion is projected from a proof-carrying data field.
- Countermodels block the principal invalid implication shortcuts.
- Countermodels use value-level source-shaped witnesses. No Born countermodel
  predicate may be defined as constant `True` or `False`, no label-only test
  enumeration may substitute for amplitude, outcome, or path data, and no
  existential over arbitrary propositions may stand in for the stationary and
  nonstationary test distinction.
- The periodic and continuum routes use the proposition-valued equality
  `weight = normSq(amplitude)` rather than an opaque
  `weightCalculatedFromAmplitudeAt` field; a checked theorem exposes the
  equality and derives nonnegativity.
- The practical-indeterminism route retains a separately sourced
  `ConservationRestrictedChannelScope`, and
  `probabilistic_interpretation_retains_conservation_restricted_channel_scope`
  exposes it from the completed interpretation. A finite countermodel keeps
  two distinct paths conservation-admissible while neither is selected by
  conservation alone.
- The complete paper result retains the introduction-level partial-test scope,
  and stationary success does not imply a completed decisive nonstationary
  test.
- The probability-role adapter derives both roles from their independently
  anchored paper routes; it does not identify predictive probability with
  empirical frequency or objective chance.
- Shared amplitude-to-probability semantics may be extracted only after an
  exact comparison with an independent primary-paper realization.
- The raw elastic setup and asymptotic calculation must realize the ordinary
  structural amplitude-probability explanation without a paper token. Born's
  typed `asymptoticElasticScattering` relation must separately reconstruct the
  same raw route and realize the stronger source-sensitive explanation,
  without consuming the established shared endpoint or ordinary explanation.
- The output-led shared result must contain exact selected semantics together
  with the direct setup, calculated weight, and assigned probability. The
  elastic-weight calculation, probability-interpretation bridge, and complete
  route must be reconstructible from those facts rather than stored in the
  terminal certificate.
- Shared grounding must consume Born's elastic setup and calculated admissible
  amplitude, but not the elastic weight, probability interpretation, complete
  route, nonvacuous endpoint, or established shared result.
- Typed shared countermodels must keep amplitude-state association, weight
  calculation, probability interpretation, and theory/model/world grounding
  logically independent; the exact shared model must retain all eight selected
  indices and all eight relation families.
- The established shared result must project to
  `NonvacuousAmplitudeOutcomeProbabilityAt`, where all eight route-used
  relations hold together at one selected situation. A false-setup model may
  keep implication-valued calculation contracts true but must fail that direct
  proposition. The shared finite model must realize it, and direct activity
  theorems must show that every selected index and relation family destroys it.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-goals

- proving Fourier analysis, Green-function estimates, perturbation
  convergence, or scattering integrals internally;
- retrofitting modern Hilbert-space, POVM, S-matrix, or cross-section
  foundations into the 1926 paper;
- promoting Born's tentative guiding-field language into a completed hidden-
  variable theory;
- treating the open radiation program as Dirac's later field quantization.
