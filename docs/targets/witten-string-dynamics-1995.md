# Witten 1995 String Dynamics

## Primary Source

- E. Witten, *String theory dynamics in various dimensions*,
  arXiv:hep-th/9503124v2 (1995).
- Complete 56-page PDF, SHA256
  `9c974e46fae88192cb500efa86e5e808099981a1cd348443714dde8231f666ca`.
- Author TeX, SHA256
  `7a202541c3c17f7254c9111f0337b2e31b756a23b6e330cc30e5360124d340b9`.
- `references/paradigm/string-theory/witten-string-dynamics-1995/` contains
  the original arXiv PDF, compressed author TeX, extracted author TeX, and
  reading text. The PDF and both TeX artifacts are checksum-audited.

## Target

Parse twenty-three source-ordered routes rather than flattening the paper into
one duality slogan:

1. conjectural Type IIB `SL(2,Z)` and generated U-duality;
2. Ramond-Ramond charge provenance and all-charge expectation;
3. the protected RR BPS tower;
4. its sparse strong-coupling spectrum diagnosis;
5. Kaluza-Klein state identification and eleven-dimensional interpretation;
6. the separate coupling-radius and decompactification calculation;
7. lower-dimensional U-duality and BPS-mass framework;
8. reduction of moduli-space infinity to NS-NS boundary directions;
9. the explicit seven-dimensional `SL(5)` limit classification;
10. the partially saturated-state test;
11. the general lower-dimensional Type II classification;
12. the unresolved five-dimensional heterotic instanton puzzle;
13. conjectural six-dimensional string-string duality;
14. its five-dimensional scaling limit;
15. the three-sector BPS state match;
16. the resulting five-dimensional dual description;
17. the four-dimensional S-duality consequence;
18. enhanced gauge symmetry at K3 singularities;
19. the independent heterotic-on-`T^3`/M-theory-on-K3 proposal;
20. its ordered seven-dimensional strong-coupling derivation;
21. the qualified heterotic/Type I proposal;
22. unresolved scope; and
23. complete synthesis.

## Logical Cautions

- Continuous supergravity symmetry does not establish exact discrete string
  duality. Type IIB `SL(2,Z)`, six-dimensional string-string duality, and the
  heterotic/Type I relation remain conjectural inputs.
- Charge conservation and a BPS bound do not produce charged states. The
  nonzero RR seed state and the expectation of one multiplet at every allowed
  charge remain separately visible.
- The RR tower now retains the author-TeX formula spine rather than a named
  mass claim: `lambda = exp(phi)`, NS-NS prefactor `e^(-2 phi)`, RR prefactor
  `1`, `W = n q`, `M >= (c_1/lambda)|W|`, saturated
  `M = c|n|/lambda`, the distinct `e^(-1/lambda)` and
  `e^(-1/lambda^2)` scales, and the nonzero-charge weak/strong mass limits.
  These are selected physical formula inputs; they do not create the BPS
  states or prove protection.
- A protected inverse-coupling tower does not identify Kaluza-Klein states.
  Charge/mass matching, state identity, origin interpretation, and the later
  radius calculation are distinct obligations.
- The qualitative radius-scaling predicate does not replace the displayed
  Weyl chain: the formalization now retains
  `e^(-2 phi) = e^(-3 gamma)`,
  `r(lambda) = e^(2 phi / 3) = lambda^(2/3)`, and the asymptotic
  `exp(-gamma / 2) / r(lambda) ~ lambda^(-1)` Kaluza-Klein mass scale as
  separate value-level content.
- The strong-coupling tower is sparse: its spin-two content and one-minimal-
  multiplet-per-charge structure are retained together with the absence of a
  known ten-dimensional field or string description.
- Lower-dimensional classification depends on an explicit dynamical-scale
  assumption. Fully saturated BPS limits do not determine the behavior of
  partially saturated string states.
- The heterotic five-dimensional chain separates dual-circle scaling, three
  charge-sector matching, and final interpretation. Weak coupling at the
  compactification scale is not promoted to control at all scales.
- The four-dimensional route records the failed direct Type II limit before
  transferring T-duality to conditional S-duality and its orbifold extension.
- The ADE/K3 lattice match retains collapsed-cycle geometry, the order of weak
  coupling and orbifold limits, and the unresolved microscopic charged-state
  mechanism.
- The seven-dimensional K3 proposal is independent of its ordered limiting
  derivation. `Paradigm/OrderedLimits.lean` records circle
  decompactification before strong coupling, the independent scaled-K3
  applicability assumption, and the absence of a source-certified reversed
  order without asserting physical noncommutation.
- The Type I proposal distinguishes nine, eight, and lower dimensions and
  leaves missing spinor states and the ten-dimensional `E8 x E8` dual open.

## Lean Semantics

`PhysicsLogic/Papers/WittenStringDynamics1995.lean` supplies typed physical
objects, proposition-valued relations, twenty-two component results, a
complete synthesis, and seventeen finite countermodels. The Type IIA RR
tower owns a selected `RRBPSMassFormulaReadout` attached to the paper's
coupling, dilaton, and all-charge mass data. It retains author-TeX formulas
`bospar`, `ospar`, `guho`, and `momss`, plus the two nonperturbative scales
and weak/strong mass limits; Lean checks that positive fixed charge
quantization rewrites the `guho` lower-bound scale into the `momss` scale.
The independent Type IIA radius route also owns selected real coupling,
dilaton, circle-exponent, radius, and mass-scale values. It retains the
author-TeX `normo`, `ormo`, and `kormo` formula chain as a proposition-valued
output; the final `~ lambda^(-1)` comparison remains an explicit imported
asymptotic relation rather than an exact equality. Imported group theory,
BPS formulas, reductions, Weyl rescalings, and spectrum calculations remain
explicit hypotheses rather than hidden Lean proofs.

`SourceMap.lean` records seventy-five sourced claims and steps in twenty-three
routes. Calculation and interpretation contracts have no fake predecessor
premises; dependent result steps name only outputs actually inherited from
certified routes. `Coverage.lean` gives every atom paper-local semantics,
reopens each nonempty step's exact `ClaimsHold` map, applies the matching
paper-local theorem to those premises, certifies every transitive dependency,
and proves exhaustive route realization. Route certificates establish
availability of predecessor claims; they are not used as a shortcut for
replaying propositions inside step-soundness proofs.
The RR-tower route now projects `SelectedRRBPSMassFormulaPackageAt` as its
own checked source output only after `EstablishedRRTower` is constructed.
Thus the printed BPS mass spine is available to later formal reading without
being accepted as a free premise or folded into the generic tower name.

The shared `KaluzaKleinTowerOrigin` adapter remains deliberately narrow. It
reuses the protected RR/KK tower, charge-and-mass match, state identity, and
origin support retained by the terminal
`SupportedElevenDimensionalTowerOrigin`. The route/result adapters no longer
accept or replay `KaluzaKleinTowerMatchingCalculation` or
`KaluzaKleinOriginInterpretation`; the paper-local constructor consumes those
contracts first. The setup adapter
`witten_local_data_realize_selected_compactification_setup` derives the exact
shared prerequisite from `KaluzaKleinIdentificationLocalSetup`. Independent
theory/world grounding therefore requires the selected compactification setup
without consuming tower calculations or conclusions; the final grounded
theorem extracts that local setup from the terminal origin result. The
paper-local sparse-spectrum diagnosis and the independent
coupling-radius/decompactification argument are not smuggled into that shared
framework. A staged countermodel makes all three implication-shaped matching,
identity, and origin contracts true while the terminal result remains false.

The terminal route also proves
`witten_tower_origin_realizes_compactification_derivational_reduction`.
The selected compactified eleven-dimensional description, calculated KK
tower, charge/mass match, protected Type IIA RR tower, and physical state
identity realize the scoped reduction interface. Witten's separate
strong-coupling origin interpretation and radius/decompactification argument
remain outside that projection.

The source-facing theorem
`witten_source_inputs_realize_compactification_derivational_reduction`
starts earlier. It applies the RR charge-quantization calculation and
all-charge expectation, constructs charge provenance, calculates the
protected RR tower, performs the sparse strong-coupling spectrum calculation
and interpretation required by the paper-local matching setup, calculates the
KK tower and charge/mass match, and finally applies only the state-
identification bridge. It consumes neither
`SupportedElevenDimensionalTowerOrigin` nor either shared endpoint, and it
does not use `ElevenDimensionalOriginInterpretationBridge`. This preserves the
dependency order of original arXiv pp. 4-10 while keeping the later radius and
decompactification calculation separate.

The source-sensitive theorem
`witten_source_inputs_realize_source_compactification_derivational_reduction`
additionally retains the typed token
`rrBpsSparseSpectrumAndKaluzaKleinIdentification`. Its proposition-valued
relation contains the raw RR setup and seed, charge-quantization calculation,
all-charge expectation, protected-tower calculation, sparse-spectrum
calculation and interpretation, local compactification setup, KK matching,
and state-identification bridge. It deliberately excludes
`StrongCouplingRadiusSetup`, the radius calculation, and decompactification.
Consequently the framework can expose Witten's actual RR/BPS/sparse-spectrum
route even when another paper realizes the same shared tower endpoint.

The full source route now separately realizes structural explanation of the
supported eleven-dimensional origin. The helper
`witten_source_inputs_make_shared_kaluza_klein_tower_route_applicable`
executes RR provenance, protected tower, sparse-spectrum assessment, KK
matching, state identification, and
`ElevenDimensionalOriginInterpretationBridge` directly from raw inputs. The
ordinary theorem
`witten_source_inputs_realize_structural_kaluza_klein_tower_origin_explanation`
therefore consumes no terminal origin result or reduction wrapper. The
source-sensitive theorem
`witten_source_inputs_realize_source_structural_kaluza_klein_tower_origin_explanation`
uses the distinct token
`rrBpsSparseSpectrumKaluzaKleinIdentificationAndOriginInterpretation`, whose
relation extends the narrower reduction token by exactly the origin bridge
while still excluding `StrongCouplingRadiusSetup`, radius calculation, and
decompactification.

## Acceptance

- Original author TeX anchors every claim and substantive inference.
- All conjectural, expected, imported, interpretive, and unresolved inputs
  remain visible through the complete result.
- Every dependent route certifies full transitive dependencies while each
  nonempty result step reconstructs inherited physics from its declared
  `ClaimsHold` premises and keeps local calculations explicit.
- The twenty-five calculation/interpretation contracts and twenty-seven setup,
  conjecture, expectation, open-obligation, and scope atoms remain
  premise-free source hypotheses. The twenty-two nonempty result steps are
  audited in early, middle, and late exact-input families.
- Seventeen countermodels separate tempting but invalid strengthenings,
  including vacuous tower contracts from direct compactified-origin evidence.
  Their value-level witnesses retain positive coupling, nonzero integer RR
  charge, `M = c |n| / lambda`, finite-radius KK mass matching, inverse
  couplings and action/moduli matches, BPS and probe-scale data, three charge
  sectors, gauge ranks, and heterotic/type-I multiplicities while falsifying
  only the missing state identity, unbounded-radius limit, exact duality,
  microscopic massless mechanism, non-BPS/all-scale control, ordered limit,
  or spinor-spectrum input. No constant proposition, one-case truth table,
  or assumed countermodel conclusion replaces these physical distinctions.
- Policy requires the selected RR tower to retain its value-level dilaton,
  charge, BPS-bound, saturated-mass, correction-scale, and mass-limit package;
  a named protected tower alone is rejected by a finite countermodel.
- Policy requires every output-led shared tower route/result consumer to accept only the
  terminal paper result, rejects reintroduction of matching or interpretation
  contracts, and keeps grounding dependent only on local setup plus physical
  grounding declarations.
- Policy separately requires the source reduction to execute RR provenance,
  tower, spectrum, matching, and identity stages and forbids terminal origin
  evidence, shared endpoints, and the eleven-dimensional-origin bridge.
- The source-sensitive reduction retains Witten's distinct derivation token;
  policy excludes the ordinary reduction and the later radius stage from that
  theorem.
- The source-sensitive structural explanation retains a separate origin token
  including `ElevenDimensionalOriginInterpretationBridge`; policy requires the
  raw full route while excluding terminal outputs, ordinary explanation,
  reduction wrappers, and the later radius stage.
- Source, policy, build, formal-logic, axiom, and HTML audits pass.
