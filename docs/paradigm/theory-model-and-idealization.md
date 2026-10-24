# Theory, Model, and Idealization Foundation

This audit note records the primary-source pressure behind
`Philosophy/TheoryModel.lean` and `Paradigm/Idealization.lean`.

## Primary-source pressures

- Maldacena 1997 separates two descriptions surviving one decoupling limit,
  evidence from matching symmetries, a conjectured exact duality, an
  observable dictionary, and a controlled supergravity approximation.
- Komargodski and Schwimmer 2011 use a weakly coupled spectator-dilaton
  description that recovers the original flow only through a controlled
  limiting argument.
- Lee and Yang 1952 distinguish every finite-volume system from the
  infinite-volume singularity and require an additional bridge from
  accumulating zeros to a physical phase boundary.
- Kadanoff 1966 uses projected cell variables and approximate closure; the
  projected description is not automatically the full microscopic theory.
- Hohenberg and Kohn 1964 establish determination only on a stated admissible
  class, illustrating why a model theorem does not silently become an
  unrestricted claim about every realization.
- Einstein 1905 assigns coordinate tuples in two inertial frames to one
  event, providing a clean case where distinct mathematical representatives
  do not multiply the represented physical event.
- Hohenberg and Kohn 1964 additionally state that positivity and integer
  normalization were not proved sufficient for arbitrary density
  representability, separating mathematical admissibility from physical
  realization.
- Bardeen, Cooper, and Schrieffer 1957 distinguish the zero-temperature gap
  calculation from the finite-temperature free-energy calculation and use the
  latter to retain a positive gap only below the critical temperature.
- Oppenheimer and Volkoff 1939 distinguish the roughly `0.7`-solar-mass bound
  of the ideal cold-neutron equation of state from a potentially larger but
  still finite upper bound under an extreme repulsive-force correction and a
  stated pressure/positive-energy condition.

## Archived originals

- `references/maldacena-1997/maldacena-1997-v1.pdf`
- `references/komargodski-schwimmer-2011/komargodski-schwimmer-2011-v1.pdf`
- `references/komargodski-schwimmer-2011/source-v1/ver6.tex`
- `references/paradigm/statistical-mechanics/lee-yang-1952/lee-yang-1952-part-i.pdf`
- `references/paradigm/statistical-mechanics/lee-yang-1952/lee-yang-1952-part-ii.pdf`
- `references/paradigm/statistical-mechanics/kadanoff-1966/kadanoff-1966.pdf`
- `references/paradigm/condensed-matter/hohenberg-kohn-1964/hohenberg-kohn-1964.pdf`
- `references/paradigm/spacetime/einstein-special-relativity-1905/einstein-1905-original.pdf`
- `references/paradigm/spacetime/einstein-special-relativity-1905/einstein-1905-english-translation.pdf`
- `references/paradigm/condensed-matter/bcs-1957/bcs-1957.pdf`
- `references/paradigm/astrophysics/oppenheimer-volkoff-1939/oppenheimer-volkoff-1939-original.pdf`

## Formal distinctions now enforced

- model entailment transfers to a theory only through a model-to-theory
  soundness bridge;
- model entailment transfers to a physical world only through a
  representation-soundness bridge;
- the two bridge laws may be stated independently of any model conclusion,
  but a substantive `GroundedModelConclusionAt` contains a concrete model
  claim together with both bridges before deriving its theory-level and
  world-level interpretations;
- an admissible mathematical representative yields a physically possible
  state only through an explicit representation-soundness principle;
- physical possibility and mathematical completeness are directional, while
  arbitrary mathematical admissibility requires the stronger grounding
  principle;
- representation soundness and admissibility grounding are independent
  without additional uniqueness or closure assumptions, as witnessed by
  finite countermodels in both directions;
- one physical state may have distinct mathematical representatives;
- agreement requires a nonempty selected feature family, and matching those
  selected features still does not establish physical equivalence;
- exact duality gives mapped empirical agreement only with a total scoped
  observable dictionary, a prediction-preservation bridge, and at least one
  selected observable that belongs to the source description;
- a formal limit and a property of its ideal object do not justify physical
  extrapolation without de-idealization robustness;
- ideal and less-idealized systems may carry differently typed properties, so
  transfer can require an explicit property-translation relation rather than
  an assertion that the property is literally unchanged;
- an ideal result, a selected de-idealization relation, and a property
  translation do not by themselves supply the concrete result;
- robustness over every admitted de-idealization entails a selected transfer,
  while one successful selected transfer does not establish uniform
  robustness;
- BCS realizes the identity-property special case, whereas
  Oppenheimer--Volkoff realizes a genuinely translated property: the mass
  value may change while finiteness of the upper bound is retained;
- the two orders of an iterated limit are explicit and need not agree.

## Argument Scope and Inconclusive Evidence

`Paradigm/ScaleAndRegime.ScopedArgumentContext` distinguishes an argument's
sufficient premises from its physical conclusion. `Sound` is their checked
implication, not a proof field. Failure of those premises does not mean the
conclusion is false or the underlying theory invalid. Mermin-Wagner 1966,
p. 1135, supplies the concrete axial-anisotropy exception to the isotropic
argument's scope.

`InconclusiveOn` requires two cases satisfying the same retained constraints,
one realizing the conclusion and the other its negation. It therefore
rejects both uniform entailments and requires distinct realizations. An
empty class, or a singleton whose conclusion is already fixed, is not
inconclusive merely because the sufficient argument cannot apply.

Einstein 1911, p. 905, independently motivates this distinction through
pressure and temperature confounds in solar line shifts. Additive-shift
controls retain one record while admitting gravitational and
nongravitational explanations; a strict contamination bound restores
identification. The empirical assessment is a separate paper input, not
part of the Doppler calculation. An independent mechanics consumer repeats
the inference with positive mass, acceleration, and a biased force record.
These diagnostics establish constraint-relative logical possibilities, not
complete physical realizability of every abstract case.
