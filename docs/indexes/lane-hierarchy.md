# PhysicsLogic Lane Hierarchy

PhysicsLogic is organized by logical dependence, not by paper order.

1. Philosophy/paradigm layer: measurement, observable, naturalness, emergence,
   approximation, explanation, and the status of assumptions.
2. Technical framework layer: QFT frameworks, RG, phases, universality,
   thermalization, gauge redundancy, EFT, UV completion, AQFT, Wightman,
   Osterwalder-Schrader, path integrals, and nonperturbative definitions.
3. Mathematical support layer: Hilbert spaces, distributions, operator
   algebras, supergeometry, manifolds, bundles, and theorem-support tokens.
4. Domain theory layer: particle physics, condensed matter, GR, string theory,
   quantum information, fluid mechanics, and other physics sectors.
5. Benchmark paper layer: files in `PhysicsLogic/Papers/` and examples used to
   stress-test whether the library can represent real papers faithfully.

Paper formalizations should import downward from the paradigm and technical
framework layers before stating paper-specific claims. They should not define
new foundational concepts merely because a paper uses them.

The benchmark paper layer is held to the reconstruction standard: paper-specific
argument chains, supports, and gaps must be visible in Lean declarations rather
than supplied only by docstrings or notes.

Paper examples should use the canonical ID constructors from
`PhysicsLogic.PaperLogic.Basic`/`PhysicsLogic.Philosophy.Basic` directly in
claim headers, supports, bridges, and faithfulness ledgers; for example,
`mkCanonicalFrameworkId .qftWightman`. Identifier catalogs are not separate
ontologies. Domain and example files that need a load-bearing
framework client should use `PhysicsLogic.Philosophy.FrameworkRealization` or a
richer domain-specific relation, not paper-facing shorthand.
