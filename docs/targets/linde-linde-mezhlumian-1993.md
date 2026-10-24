# Linde, Linde, and Mezhlumian 1993 Target

## Primary Source

A. Linde, D. Linde, and A. Mezhlumian, *From the Big Bang Theory to
the Theory of a Stationary Universe*, original arXiv v1,
`gr-qc/9306035v1` (June 29, 1993), later published in Physical Review D 49
(1994), 1783-1826.

The archived primary materials are:

- `references/paradigm/cosmology/linde-linde-mezhlumian-1993/linde-linde-mezhlumian-1993-v1.pdf`
- `references/paradigm/cosmology/linde-linde-mezhlumian-1993/linde-linde-mezhlumian-1993-v1.tex.gz`

The v1 author TeX is used for semantic parsing and the stable v1 PDF for
pagination.

## Formal Scope

`PhysicsLogic/Papers/LindeLindeMezhlumian1993.lean` must capture:

1. in the light-field, flat-potential regime, random-phase Hubble-time field
   increments yield linear variance, square-root-time rms spread, and an
   ordinary comoving Fokker-Planck diffusion equation;
2. self-reproduction of sub-Planckian inflationary h-regions and no-hair
   separation yield local statistical stationarity;
3. physical-volume weighting turns scalar-field diffusion into a branching
   diffusion process;
4. the first-order domain split, Langevin generator, endpoint derivative,
   and adjoint relation yield the expected-volume, backward, and forward
   equations, including the separate branching term;
5. comoving-point probability `P_c` and physical-volume probability `P_p`
   have different stationarity behavior;
6. stationary normalized `tilde P_p=exp(-lambda_1 t)P_p` solutions require
   model class, high-field suppression or cutoff, boundary conditions, and
   an imported spectral calculation; the unnormalized physical-volume
   density `P_p` grows as `exp(lambda_1 t)`;
7. proper-time and scale-factor-time descriptions can both possess a
   stationary distribution while selecting different detailed
   distributions;
8. stationary post-inflationary relative volumes are inherited from a
   stationary high-field source and downward flow, not from local
   self-reproduction at the final low field;
9. runaway potential classes can lack global stationarity;
10. exact Planck-boundary physics, invariant time-parametrization-independent
   formulation, and exact quantum interpretation remain unresolved.

## Shared Foundation

The paper directly realizes `Framework/RandomDisplacementDiffusion.lean`
through the controlled flat-potential random-step calculation of linear
variance, root-time spread, and ordinary comoving diffusion.
Its established route must also derive
`NonvacuousRandomDisplacementDiffusionAt`, with all seven retained relations
holding at the same selected coarse-grained field model. The paper adapter
must preserve Eqs. (2.19)-(2.21) as the random-step spread route and
Eqs. (3.8)-(3.13) as the distinct comoving diffusion route.
Those same granular calculations now directly realize
`RouteStructuralRandomDisplacementExplanationAt`: the selected random-phase
Hubble-step structure necessitates linear field variance, root-time spread,
and ordinary comoving diffusion. The theorem does not use the established or
nonvacuous endpoint and does not import physical-volume branching,
stationarity, clock choice, or measure weighting into the explanation.
The stronger source-sensitive theorem must use the typed derivation
`randomPhaseHubbleStepsAndLangevinFokkerPlanck`. Its realization relation
retains the ordinary diffusion setup, Brownian step-spread calculation, and
comoving diffusion calculation. It must derive
`RouteSourceStructuralRandomDisplacementExplanationAt` from those raw inputs
and route applicability, without consuming the established endpoint or the
ordinary structural explanation.

Measure- and clock-indexed stationarity remains paper-local. The former
`CosmologicalMeasureContext` had no independent second paper client, and this
paper did not realize its generic measure-robustness or invariant-stationarity
propositions. The paper's exact `stationaryUnder` relation therefore appears
directly in its definitions, theorems, and exhaustive coverage proof.

The stochastic model is grounded from its inhabited flat-potential,
random-phase coarse-Hubble-step setup in semiclassical stochastic inflation
and the selected coarse-grained inflaton process. The formalization
also states the paper's more precise result that stationary-distribution
existence can hold for each selected clock even when the selected
distributions differ.

This grounding uses exact selected-model semantics through that pre-output
setup, theory use, world representation, and conditional claim transfers. The
independent Brownian step-counting and comoving
Fokker-Planck calculations remain downstream and are not consumed by
grounding.

The proof-free shared stochastic model retains the exact flat-potential
validity and drift restriction, Hubble-step control, random-phase and
independence predicates, field-variance laws, and ordinary comoving diffusion
relation. The adapter proves
`random_displacement_model_retains_paper_selected_data`. Its context owns the
selected stochastic description, coarse-grained field system, Hubble-step
model, time, and flat-potential regime; changing any selection or retained
relation fails exact semantics for that context.

No shared inflationary technical framework is extracted. Guth 1981 studies
first-order bubble nucleation, converted volume, percolation, wall
collisions, and graceful exit. Linde-Linde-Mezhlumian 1993 studies
stochastic scalar-field diffusion, independent h-region branching,
physical-volume weighting, boundary-conditioned spectral evolution, and
stationarity. Their common word "inflation" is not a common technical
inference.

## Logical Cautions

- Local microstationarity does not imply global macrostationarity.
- Linear variance in the controlled flat-potential regime does not transfer
  automatically to field-dependent drift.
- Ordinary diffusion omits the physical-volume branching term.
- Stationary normalized `tilde P_p` is conditional on the solved model class
  and boundary assumptions; raw `P_p` grows exponentially and is not
  stationary.
- Classical stochastic evolution is not asserted above the Planck boundary.
- Boundary-condition robustness is qualitative and does not make the exact
  distribution boundary-independent.
- Clock-robust existence is not equality of detailed distributions.
- Stationary existence under each selected clock does not establish one
  common clock-independent distribution or an invariant formulation.
- The paper's runaway discussion is a qualified obstruction, not a theorem
  for every inflationary potential.
- Post-inflationary stationarity does not assert post-inflationary
  self-reproduction.

## Printed-Formula Domain Audit

The stochastic-inflation countermodel retains positive Hubble scale, the
selected Stratonovich convention, and all comoving and branching
differentiability obligations while withholding the printed evolution
equations. No constant named-output predicate replaces these distinctions.

## Original Hubble Fluctuations, Daughter Domains, And Normalized Volume

The original author TeX gives `delta_phi=H/(2 pi)`, `delta_t=H^-1`,
`N=Ht`, `<phi^2>=H^3t/(4 pi^2)`,
`sqrt(<phi^2>)=H sqrt(Ht)/(2 pi)`, and the distinct diffusion coefficient
`D=H^3/(8 pi^2)`. Its light-mass late-time variance is
`3H^4/(8 pi^2 m^2)`. The inhabited source model uses `H=2 pi`,
`t=1/pi`, two Hubble steps, variance `2`, diffusion coefficient `pi`,
light mass `pi/10`, and massive variance `600`.

Each Hubble-time expansion produces `e^3` daughter regions, approximately
`e^3/2` of which fluctuate upward. Two successive steps give `(e^3/2)^2`,
and the rising-domain growth exponent is `3-log(2)`. Quantum increase `1`
exceeds the separately selected classical decrease `1/4`.

The printed spectral asymptotic is
`P_p(phi,t|chi)=exp(lambda_1 t)psi_1(chi)pi_1(phi)`, so only
`tilde P_p=exp(-lambda_1 t)P_p` is stationary. The inhabited source model
has `lambda_1=2`, `lambda_2=1`, `psi_1=3`, `pi_1=5`,
`P_p(t)=15 exp(2t)`, and `tilde P_p(t)=15`. Its spectral gap is `1`,
relaxation time is `1`, both absorbing Planck-boundary eigenfunctions vanish,
the proper-time and scale-factor densities are independently `15` and `7`,
and the comoving density decreases from `1` to `1/2`.

These values propagate through the actual Brownian, microstationarity, and
spectral-stationarity routes. **Twenty-three inhabited
Linde-Linde-Mezhlumian inflation boundaries** separately reject incorrect
Hubble kicks, variance and diffusion coefficients, unselected rising-domain
fractions, missing spectral gaps, incorrect relaxation times, conflation of
raw growth with normalized stationarity, absent independent Planck boundary
conditions, equal-clock overclaims, and comoving stationarity.

## Acceptance Criteria

- Every route ends in a substantive Lean theorem.
- Every source-map route has an exhaustive semantic realization theorem.
- The ordinary-diffusion route retains its flat-potential setup, independent
  step-counting spread calculation, and Langevin/Fokker-Planck calculation.
- That route directly realizes the shared structural explanation only for
  ordinary comoving diffusion; physical-volume branching and stationary
  measure claims remain outside it.
- The shared stochastic model has a checked selected-data certificate for all
  retained validity, control, spread, and transport relations.
- The expected-volume and forward/backward equations are equalities in the
  paper-local distribution language, not metadata labels.
- Imported stochastic and spectral calculations are explicit theorem
  hypotheses.
- The Brownian, comoving-diffusion, microstationarity, expected-volume,
  Kolmogorov, spectral, clock-dependence, inheritance, and runaway
  calculations remain premise-free implication-valued source contracts;
  conclusion steps apply them only after reconstructing exact premises.
- Every nonempty result step reconstructs its semantic inputs through
  `ClaimsHold`; route certificates certify dependency availability only and
  are never used to extract physical-volume, measure, clock, or inherited
  stationarity conclusions.
- The boundary-stationarity route reconstructs the inherited forward equation
  before applying boundary, solved-model, and spectral hypotheses; its
  measure, clock, and post-inflationary descendants reconstruct the checked
  physical-volume output rather than accepting it as a free parameter.
- Comoving and physical-volume measures remain distinct.
- Local and global stationarity remain distinct.
- Time-parametrization dependence and unresolved invariant formulation remain
  visible.
- Countermodels reject ordinary-diffusion, local-to-global, and
  stationary-existence-to-unique-distribution shortcuts.
- The ordinary stochastic-inflation route has a paper-local grounded
  certificate transferring all four shared diffusion claims, including exact
  selected-model data, to the selected semiclassical theory and
  coarse-grained inflaton process.
- `llm_diffusion_model_inputs_establish_theory_model_grounding` establishes
  that certificate from the flat-potential setup without assuming either
  diffusion calculation or the completed route.
- All source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Langevin or Fokker-Planck equations;
- solving the spectral boundary-value problem;
- deriving the quartic or exponential stationary distributions;
- supplying quantum gravity at the Planck boundary;
- endorsing physical-volume weighting as a unique cosmological measure;
- proving eternal inflation occurs in nature.
