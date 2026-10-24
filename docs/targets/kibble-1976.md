# Kibble 1976

## Primary Source

- T. W. B. Kibble, *Topology of Cosmic Domains and Strings*, Journal of
  Physics A: Mathematical and General 9 (1976), 1387-1398.
- DOI: `10.1088/0305-4470/9/8/029`.
- `references/paradigm/cosmology/kibble-1976/` contains a complete scan of
  the original article, layout-preserving OCR, provenance, and checksums.

The formalization follows the original paper rather than a later review or a
modern defect-formation reconstruction.

## Target

Parse the paper's distinct logical routes:

1. retain the illustrative `O(N)` model's source-valued equation (3),
   `V(phi,T) = (g^2/8)*(phi^2-eta^2)^2 +
   (((N+2)*g^2 + 6*(N-1)*e^2)/48)*T^2*phi^2`;
2. retain equation (4)'s gauge-dependent critical temperature,
   `T_c = eta/sqrt((N+2)/12 + ((N-1)/2)*(e^2/g^2))`;
3. retain equation (5),
   `<phi>^2 = eta^2*(1-T^2/T_c^2)`, and prove the selected below-critical
   order parameter is genuinely nonzero;
4. derive the broken-phase vacuum manifold `G/H` from the selected
   finite-temperature symmetry-breaking setup;
5. use random, sufficiently separated local vacuum choices and the imported
   correlation-length calculation to establish a nonequilibrium
   protodomain structure;
6. separate smooth interpolation between two domains from the disconnected
   vacuum-component obstruction that traps a domain wall;
7. separate a null-homotopic loop, which permits three-domain fusion, from a
   noncontractible loop around an edge, which traps a string;
8. separate a contractible surface, which permits four-domain fusion, from a
   noncontractible surface around a vertex, which traps a monopole;
9. evaluate the one-in-four string and one-in-eight monopole estimates as
   normalized three-domain and four-domain orientation-configuration sums,
   explicitly assuming unbiased independent choices and the separate
   shortest-path geometric reduction;
10. retain wall and string evolution as a route separate from initial defect
   formation;
11. retain present monopole density, a detailed string mechanism, and the
   physical relevance of a possible `pi_3` invariant as unresolved scope.

## Logical Cautions

- Symmetry breaking alone does not form a protodomain family.
- A named normal/broken phase does not determine the one-loop thermal
  potential, and omitting the gauge-field thermal term changes the source
  equation even when the same scalar sector and phases are retained.
- The illustrative `O(N)` one-loop formulas are not universal claims about
  every phase transition, and multiple-transition or symmetry-nonrestoration
  scenarios are explicitly outside Kibble's selected scope.
- A nontrivial vacuum homotopy group does not show that the selected local
  interpolation carries a nontrivial element.
- Independent local choices do not supply collective domain assembly.
- Collective assembly does not perform the topological obstruction
  calculation.
- A topological obstruction does not by itself identify a physical defect.
- The one-in-four statement concerns strings at initial edges, not domain
  walls.
- Three circular-vacuum orientations and four spherical-vacuum orientations
  are distinct geometric configuration spaces; their simplex coefficients,
  obstruction events, and denominators cannot be exchanged.
- Unbiased one-domain marginals do not imply independent domain choices,
  and independent biased choices do not give Kibble's stated fractions.
- Shortest-path obstruction is a separate geometric input. The continuum
  reduction to finite orientation chambers is not proved in the source.
- Favorable configuration weight is not a normalized event probability.
- The one-in-eight statement is an initial monopole-production estimate, not
  a prediction of present monopole density.
- Wall and string evolution use additional dynamical, matter-interaction,
  and gravitational inputs.
- The paper's string-cosmology discussion is expectational, not a completed
  mechanism.

## Lean Semantics

`PhysicsLogic/Papers/Kibble1976.lean` defines paper-local types for the
universe, symmetry data, vacuum manifold, transition, domains, order
parameters, boundaries, edges, vertices, paths, loops, surfaces, defects,
scales, times, and regimes. Its `CosmicDomainFramework` stores physical data
and proposition-valued relations, never proofs of the desired conclusions.

The main deductions keep the routes distinct:

- `equation_five_forces_nonzero_broken_phase_order_parameter`;
- `finite_temperature_formula_forces_nonzero_order_parameter`;
- `symmetry_setup_retains_printed_thermal_potential_formulas`;
- `finite_temperature_symmetry_breaking_establishes_vacuum_manifold_setup`;
- `independent_random_vacuum_choices_form_nonequilibrium_protodomains`;
- `disconnected_vacuum_components_trap_domain_wall`;
- `noncontractible_loop_traps_cosmic_string`;
- `noncontractible_surface_traps_monopole`;
- `independent_shortest_path_chambers_compute_original_defect_fractions`;
- `source_chamber_assumptions_establish_actual_defect_production_claims`;
- `actual_vacuum_chamber_sums_realize_shared_physical_defect_fractions`;
- `shortest_path_rule_yields_qualified_initial_defect_estimates`;
- `tension_matter_and_gravity_yield_qualified_wall_string_assessment`;
- `final_scope_retains_annihilation_string_and_pi_three_obligations`.

The corresponding positive interpolation theorems prevent topology labels
from replacing the actual local extension question. The final theorem
assembles the independently established routes without making one route
supply another's calculation.

The numerical-estimate route carries distinct circle and two-sphere vacuum
manifolds and distinct illustrative domain families. The one-in-four string
estimate therefore depends on the `S¹` specialization, while the one-in-eight
monopole estimate depends on the `S²` specialization; Lean never treats them
as simultaneous properties of one undifferentiated manifold. Both fractions
are computed event probabilities: two favorable sign configurations among
eight three-domain possibilities and two among sixteen four-domain
possibilities. Actual rational unit-circle and unit-sphere vacuum vectors
carry signed triangle and tetrahedron coefficients whose weighted vector
sums cancel. Alternative unit-vacuum configurations remain within a
semicircle or hemisphere and do not trap the corresponding defect. Biased
independent choices produce `7/16` and `41/128`; unbiased but perfectly
correlated choices produce probability `1`; dropping the shortest-path
event gives probability `0`. The original paper does not derive the
continuum geometric probability rigorously, so the geometric reduction
remains an independent controlled assumption rather than a Lean theorem.

`SourceMap.lean` records nine primary-source routes and preserves author
expectation, controlled approximation, imported result, and open-obligation
statuses. `Coverage.lean` interprets every source-map atom and proves a
semantic realization theorem for every route.

The symmetry-breaking route exposes equations (3)-(5) as a separate
value-bearing source claim. The protodomain result explicitly consumes that
claim together with the independent random-choice and correlation-scale
calculation. Its broken-phase magnitude cannot be recovered from the names
of the symmetry predicates: Lean derives strict positivity from the positive
vacuum scale, the below-critical temperature inequality, and equation (5).
Two inhabited countermodels retain a named broken phase with no thermal
potential and a positive-domain scalar potential with the gauge contribution
deleted; neither satisfies Kibble's original formula.

The source map treats each local setup and implication-valued calculation as
an independent proposition-valued source contract. Only substantive result
steps consume inherited physics: each reconstructs its exact setup,
calculation, and predecessor atoms from `ClaimsHold` before applying the
paper-local theorem. Route certificates establish availability only; they are
not a second channel for extracting a protodomain, wall, string, monopole, or
scope conclusion. Each dependent route theorem accepts precisely the
transitive `routedArgument.routeDependencyIds` bundle computed from the
declared graph. The raw `all_routes_are_semantically_realizable` theorem
assembles those bundles from the twelve source inputs in dependency order;
`route_semantic_realization_is_exhaustive` is only its compatibility alias.

## Shared Extraction

Kibble 1976 realizes `Framework/CausalDomainDefectFormation.lean`; Guth 1981
reuses the same semantic pattern while explicitly importing Kibble's
production argument.

For Kibble, protodomains are the local domains, the four-domain vertex is the
collective assembly, `orderParameterIn` is retained as the selected
domain-to-vacuum-value assignment, the selected interpolating surface is the
obstruction, and the produced defect is the monopole. The same assignment is
threaded through assembly, extension failure, obstruction, and defect
interpretation. The shared established-result adapter is downstream of
Kibble's complete monopole route; its separate model grounding stops at the
independent-domain setup. Neither exports the vacuum manifold, homotopy
groups, wall and string routes, shortest-path estimates, network evolution,
or cosmological assessments.

The adapter makes Kibble's paper-local context own the description,
transition, domain family, `orderParameterIn` assignment, monopole vertex,
interpolating surface, monopole, and formation regime. It constructs the
shared model as that context's unique `selectedModel` and proves
`defect_formation_model_retains_paper_semantics`. The applicability
theorem consumes that exact certificate, so the model retains the selected
indices and all ten Kibble relations used by the shared route. The shared
output-led established result stores exact selection and the direct
`NonvacuousCausalDomainDefectFormationAt` endpoint, so Kibble's
independent domains, collective vertex, failed extension, surface
obstruction, and monopole production hold together at the selected model.
A further theorem,
`monopole_route_realizes_structural_defect_formation_explanation`, projects
the complete protodomain, vertex, noncontractible-surface, and trapped-phase
route to the mature structural-explanation interface. The typed constraint
retains Kibble's exact domain family, `orderParameterIn` assignment, assembly,
surface obstruction, transition, and regime; the distinct phenomenon is
formation of the selected monopole. The physical trapping/monopole bridge is
required, so noncontractibility alone is not treated as defect production.
A source-sensitive theorem now uses the typed token
`protodomainsAndNoncontractibleFourDomainSurface`. Its relation retains the
independent-protodomain predecessor, four-domain meeting, interpolating
surface, nontrivial second-homotopy input, noncontractibility, and
`MonopoleTopologyCalculation` as separate raw premises. The source theorem
executes these premises directly and consumes neither the paper's terminal
monopole result nor a shared established or ordinary explanatory endpoint.
A separate
paper-local `SelectedIndependentMonopoleFormationSetup` requires a valid
selected transition and independent protodomains; a checked bridge maps it to
the exact selected model plus shared independent-domain setup. Grounding also
requires explicit theory-use and hot-big-bang-world
representation premises. It does not require collective assembly, the
topological calculation, the defect interpretation, or an established
monopole. The final grounded theorem combines that independent semantic
grounding with the complete technical route before shared claims transfer to
theory and world. The mutation audit proves that changing any one of the eight
selections or ten relation families fails Kibble's original exact semantics;
the separate finite direct audit proves that every one of those eighteen
components can also destroy realized nonvacuous formation. A separate
setup-complete grounding countermodel has no collective assembly and hence no
nonvacuous or established defect formation.

## Non-Goals

- proving finite-temperature symmetry breaking;
- constructing `G/H` or calculating its homotopy groups;
- proving the correlation-length estimate;
- constructing classical defect solutions;
- proving the continuum vacuum-manifold-to-orientation-chamber reduction;
- calculating annihilation or network evolution;
- updating Kibble's 1976 phenomenological judgments;
- proving that the selected defects occur in nature.

Every omitted calculation has an exact proposition-valued interface and is an
explicit theorem hypothesis where used.

## Acceptance

- The original primary paper is archived and source-audited.
- Every substantive route ends in a checked Lean theorem.
- Local choices, collective assembly, topological obstruction, and physical
  defect interpretation remain separate propositions.
- The selected domain-to-order-parameter assignment is model data and remains
  active through assembly, extension failure, obstruction, and defect
  production.
- Wall, string, and monopole routes use their own selected cells and
  interpolation data.
- The `S¹` string estimate and `S²` monopole estimate retain separate vacuum
  manifolds, domain families, independence premises, and shortest-path
  assumptions.
- Initial estimates and later evolution are not conflated.
- Source qualifiers and open obligations survive semantic coverage.
- Source setups and implication-valued calculations enter as independent
  hypotheses; only result steps apply them to the exact predecessor outputs
  recovered from `ClaimsHold`.
- The source map proves both the immediate route graph and its transitive
  dependency closure. Dependent route theorems consume only their computed
  `routeDependencyIds` bundles, while exhaustive coverage starts from raw
  source inputs rather than completed route certificates.
- The shared technical result is reached through the complete paper-local
  monopole route, while model grounding stops at independent domains and
  cannot reconstruct assembly, obstruction, or defect formation.
- The completed shared route exposes a direct nonvacuous formation result;
  implication-valued obstruction and interpretation bridges alone cannot
  supply it when the domain setup is absent.
- The final grounded result transfers every retained shared claim through
  explicit theory/model/world bridges.
- Countermodels block the main tempting invalid implications. A broken
  symmetry with a nonzero order parameter but only one independently
  oriented domain does not form protodomains; two count-conserving histories
  with the same one-in-eight initial monopole estimate and different
  annihilation counts have different present densities; and a nonempty,
  tension-bearing, interacting string network need not have an analyzed
  inhomogeneity mechanism. No formation-stage or status-enum truth table
  replaces these value-level distinctions.
- All source, policy, build, formal-logic, and axiom audits pass.
