# Parker Cosmological Particle-Creation Target

## Primary Source

Leonard Parker, *Quantized Fields and Particle Creation in Expanding
Universes. I*, *Physical Review* **183** (1969), 1057-1068.

The original APS journal PDF is archived in:

- `references/paradigm/qft-curved-spacetime/parker-1969/`

## Formal Scope

`PhysicsLogic/Papers/Parker1969.lean` must capture:

1. canonical quantization of a neutral spin-zero field on an unquantized
   expanding spatially flat background;
2. propagation of bosonic commutation relations by the field equation and
   Parker's continuity-based spin-statistics argument;
3. the Bogoliubov transformation between initial and time-dependent particle
   operators, including equation (13)'s selected
   `a_k(t) = alpha*(k,t) A_k + beta(k,t) A^dagger_{-k}` formula,
   equation (39)'s phase-hyperbolic coefficient parameterization, equation
   (40)'s `U(t) A_k U(t)^(-1)` implementation and side conditions, a selected
   creation coefficient, its nonvanishing, representation of the selected
   number expectation by a mode occupation, equation (52)'s occupation-norm
   relation, positivity, the separate interpretation of positive represented
   occupation as particles produced from the initial vacuum, vacuum overlap,
   pair creation, stimulated creation, and particle density;
4. the separate description-relative particle-content conclusion: only after
   Parker's minimization-selected physical particle operator is available may
   the same scalar-field state be retained as initially vacuum but positively
   occupied and nonvacuum under the observation-time description;
5. the infinite-volume nonseparability conclusion when a nonzero particle
   density is produced;
6. statically bounded expansions, adiabatic invariance of mode occupation,
   and generic nonconstancy away from the infinitely slow limit;
7. Parker's paper-local physical-particle definition through the
   minimization postulate, including the rejection of instantaneous
   Hamiltonian diagonalization as a general definition;
8. exact no-creation results for massless spin-zero particles in the
   radiation expansion and infinitely massive spin-zero particles in the
   dust expansion;
9. the identification of those conditions with the corresponding flat
   Friedmann equations;
10. the separately qualified minimization and backreaction hypotheses used to
   infer the Friedmann forms without assuming Einstein's equations;
11. the rough infinite-mass approximation used for the present universe;
12. the conformal-invariance argument excluding creation of massless
   nonzero-spin particles for statically bounded expansions, followed by the
   paper's explicit extension to arbitrary scale-factor evolution.

## Shared Framework Boundary

No shared technical framework is extracted from Parker alone.

Parker's in-time particle operator is fixed by a paper-specific minimization
postulate, whereas Hawking's later collapse calculation uses asymptotic
in/out modes, horizon ray tracing, wave packets, and a thermal spectrum.
Only after both paper-local formalizations are complete may a narrow shared
Bogoliubov particle-production route be extracted. The particle-definition
criteria, exact formulas, cosmological equations, and backreaction claims
remain local.

The Parker adapter context owns the six selected indices and all seven
route-used relation families and constructs one named shared model. A checked
`bogoliubov_particle_production_model_retains_paper_semantics` theorem proves
exact equality with that context-owned model. Route
applicability consumes that certified model. Theory/model/world grounding
uses the same exact named model, Parker's actual equation (46) incoming-vacuum
setup, and his explicit grounding bridge; it does not assume the Bogoliubov
calculation, occupation output, established production, or route
applicability. The paper theorem delegates to the generic setup-bounded
grounding constructor rather than rebuilding the transfer proof locally.

The source-anchored
`parker_bogoliubov_route_exhibits_nonvacuous_shared_particle_production`
adapter projects Parker's pp. 1061-1062 route to the shared direct proposition:
equations (13), (39), and (40) now remain visible as the selected operator
and coefficient formula package, (46) supplies the actual incoming vacuum,
and (52) supplies the selected occupation-norm relation. Parker's
observation-time particle interpretation remains an explicit paper-local
premise.

The source-sensitive adapter goes one step earlier. The typed token
`canonicalModeTransformationVacuumAndCreationCoefficientOccupation` is
realized exactly by `BogoliubovSetup`,
`SharedBogoliubovProductionCalculation`, and
`BogoliubovParticleInterpretation`. The full `BogoliubovCalculation` entails
that narrower source calculation, which omits vacuum persistence, pair
statistics, stimulation, and density. The adapter constructs the complete
shared route from those inputs and invokes the generic source theorem without
using Parker's established shared production, direct nonvacuous result, or
ordinary structural explanation. Hawking's asymptotic beta-row token is a
different Lean type and cannot be substituted.

Parker also directly realizes `Paradigm/ParticleContent.lean`. This adapter is
not a second production calculation: it holds the scalar field and initial
vacuum fixed, compares the initial and observation-time descriptions, and
uses the minimization-selected physical particle operator plus a separate
paper-local interpretation bridge to establish nonvacuum status under the
latter.

## Logical Cautions

- A Bogoliubov expansion by itself does not establish nonzero creation; the
  selected creation coefficient must be nonzero, its norm must be connected
  to a represented positive occupation, and that occupation must receive the
  paper-local particle interpretation.
- Positive represented occupation does not alone imply changed vacuum status;
  the source-local production-to-nonvacuum interpretation remains explicit.
- Produced particles do not by themselves make the observation-time
  description Parker's physical particle description; the separate
  minimization-selected operator must be supplied before the
  description-relative vacuum-status conclusion.
- Adiabatic invariance in the infinitely slow limit does not make particle
  number a strict constant for a finite expansion.
- Section E's physical-particle definition is not a consequence of the
  statically bounded adiabatic route: Parker explicitly releases the later
  discussion from that restriction. The minimization route is therefore an
  independent physical postulate, not an adiabatic descendant.
- Exact no-creation results depend on their field equation, mass/spin regime,
  and expansion condition.
- Section H's detailed frequency-split calculation retains its statically
  bounded expansion condition. The broader regardless-of-form conclusion is a
  separate paper-local interpretive extension, not an automatic output of conformal
  transport.
- A countermodel blocks promotion from statically bounded conformal
  no-creation alone to arbitrary-expansion no-creation.
- Parker's minimization postulate is a physical interpretation rule, not a
  theorem derived from canonical quantization.
- Hypotheses (A) and (B) are heuristic cosmological principles and must not
  be classified as consequences of the Einstein equations.
- The present-universe infinite-mass conclusion is explicitly a rough
  approximation with observational and dynamical assumptions.
- Conformal invariance for massless nonzero-spin fields is logically separate
  from the minimally coupled massless scalar analysis.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map atom has a proposition-valued paper-local interpretation.
- Every route has an exhaustive semantic realization theorem.
- Dependent routes recover inherited physical outputs from checked
  `ClaimsHold` premise maps instead of mining predecessor certificates or
  restating predecessor-bearing setups as fresh parameters: canonical
  propagation feeds statistics and Bogoliubov mixing; Bogoliubov production
  feeds infinite-volume separation; physical particle selection feeds
  radiation and dust; those two no-creation results feed heuristic feedback;
  and dust plus conformal no creation feed the present-epoch estimate.
- Local setup atoms remain local: the source map checks that Section E does
  not claim adiabatic output. Source-supplied calculations, interpretations,
  and postulates remain independent hypotheses, while result steps explicitly
  name every certified predecessor output and local contract they consume.
- The particle-definition result step retains its setup and minimization
  postulate alongside the selected physical operator, and the
  description-relative particle-content step retains canonical evolution
  alongside the local Bogoliubov setup. Neither result is allowed to rely on
  a route certificate to fill a missing premise.
- Canonical, Bogoliubov, adiabatic, minimization, Friedmann, heuristic
  feedback, approximation, and conformal routes remain distinguishable.
- Deferred calculations and external physics occur as explicit theorem
  hypotheses used downstream.
- The grounded Bogoliubov certificate transfers every retained production
  claim while preserving the selected coefficient, selected occupation,
  equation (52) relation, and expanding-universe mechanism. The shared
  thirteen-component mutation audit proves that every changed index or
  relation family fails the original context's exact semantics. A separate
  finite witness realizes the complete route with nonzero mixing and positive
  occupation and its direct nonvacuous result, and direct activity theorems
  make every retained component destroy that completed result when changed.
- The paper-local Bogoliubov calculation retains one complete formula package
  containing equations (13), (28), (39), (40), (52), and (55). The operator
  package records complex coefficient values, the phase-hyperbolic
  parameterization, unitary conjugation, inverse/dagger equality, and
  `U(t_1) = 1`; a checked projection exposes it before particle
  interpretation is applied.
- `equations_thirteen_and_forty_identify_selected_operator_forms`
  checks that the retained Bogoliubov sum and retained unitary conjugation
  are two formulas for the same selected annihilator; it does not infer
  either formula from the named mixing predicate.
- The reduced operator countermodel retains nonzero initial/opposite-mode
  components and the unitary-conjugated selected annihilator while
  falsifying the Bogoliubov sum and phase-hyperbolic coefficient formulas;
  the reduced value countermodel retains nonnegative coefficient norms,
  occupation/density data, and a positive scale factor while falsifying
  equations (28), (52), and (55).
- The remaining logical countermodels retain physical premises: normalized
  zero-mixing expansion without production; a finite adiabatic error bound
  with changed occupation; canonical commutator and positive represented
  occupation against a non-minimizing particle operator; one no-creation
  species against another with nonzero mixing; feedback-reduced creation
  against a nonzero Friedmann residual; and bounded/nonzero-spin conformal
  no creation without minimal-scalar or arbitrary-expansion conclusions.
- The Parker adapter exposes direct shared particle production only after the
  actual incoming vacuum, selected coefficient calculation, positive
  occupation, and paper-local interpretation are supplied.
- Those same inputs realize the typed structural explanation of the selected
  vacuum-to-outgoing-particle phenomenon. Its constraint retains the creation
  coefficient and occupation-norm route, while the distinct phenomenon
  retains the incoming vacuum, represented positive occupation, and produced
  particles. Expansion dynamics and particle-operator minimization remain
  outside that explanation.
- Those raw inputs also realize the source-sensitive explanation carrying
  Parker's canonical transformation/vacuum/creation-coefficient token. A
  complete generic production route with an unrealized source relation has
  no such explanation, so endpoint agreement cannot reconstruct Parker's
  derivation.
- The Bogoliubov route semantically realizes the production conclusion. The
  later description-relative particle-content route consumes the
  minimization-selected operator before checkedly refuting vacuum-status
  invariance for applicable descriptions.
- `all_routes_are_semantically_realizable` and
  `route_semantic_realization_is_exhaustive` construct all thirteen routes
  from twenty-seven raw paper-local inputs rather than accepting completed
  route certificates.
- Bogoliubov grounding requires the actual incoming vacuum but remains
  independent of the completed technical route. Countermodels show that exact
  selection without that vacuum cannot ground, while an inhabited vacuum setup
  can ground with mode mixing and production still false.
- Epistemic qualifiers are compile-checked in the source map.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Klein-Gordon mode equation or Bogoliubov formulas analytically;
- constructing Fock space or operator algebras in Lean;
- proving the oscillator adiabatic theorem;
- proving Einstein's equations or the Friedmann solutions;
- endorsing Parker's minimization postulate as the modern unique particle
  definition in arbitrary curved spacetime;
- upgrading the heuristic backreaction argument to a semiclassical gravity
  theorem;
- importing Hawking's black-hole calculation into the cosmological paper.
