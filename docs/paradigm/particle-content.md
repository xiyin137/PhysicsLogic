# Description-Relative Particle Content

`PhysicsLogic/Paradigm/ParticleContent.lean` formalizes a narrow claim used in
quantum field theory on nonstationary backgrounds: one physical state of one
physical system can be a vacuum under one physically applicable particle
description and have positive, nonvacuum particle content under another.

The neutral context keeps five relations separate:

- a state belongs to a system;
- a particle description applies to that system;
- a state is vacuum according to a description;
- a description assigns an occupation to a state;
- an occupation is positive.

`DescriptionRelativeParticleContent` requires two distinct applicable
descriptions, the same state and system, vacuum status under the first,
positive occupation under the second, and explicit nonvacuum status under the
second. It therefore refutes `ParticleVacuumStatusInvariant` by checked Lean
deduction.

The definition does not identify a particle description with a conscious
observer, an arbitrary coordinate chart, or an unconstrained relabelling. A
finite countermodel has two descriptions and positive occupation while both
still call the state vacuum; this proves that occupation positivity alone
does not supply the needed interpretation bridge.

Parker 1969 realizes the context with initial and physically selected
observation-time particle operators for one scalar field state. Hawking 1975
independently realizes it with asymptotic incoming and outgoing descriptions
of one quantum-field state. Their mode equations, Bogoliubov calculations,
selection criteria, and production mechanisms remain paper-local or in the
separate shared technical framework.
