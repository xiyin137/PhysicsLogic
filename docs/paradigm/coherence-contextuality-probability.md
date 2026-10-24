# Coherence, Contextuality, and Probability Roles

This note records the cross-domain pressure behind
`Paradigm/CoherenceAndDecoherence.lean`, `Paradigm/Contextuality.lean`, and
`Philosophy/ProbabilityRoles.lean`. The Lean definitions and theorems are the
formal content.

## Primary-source pressures

- Aharonov-Bohm 1959 starts with one coherently split electron beam and derives
  a flux-dependent relative phase in the recombined interference pattern. A
  phase-erased mixture is used only as an explicit formal comparator; the paper
  does not claim to prepare that mixture.
- Zeh 1970 distinguishes the coherently evolved total state from the diagonal
  density matrix obtained by phase averaging. One density matrix represents
  inequivalent preparation ensembles and does not establish a selected
  outcome. The paper's environmental argument instead correlates and
  dynamically decouples branches while retaining both in the universal state.
- Bell 1966 distinguishes quantum averages from dispersion-free assignments,
  explains why incompatible measurements cannot share von Neumann's
  additivity assumption, and makes value assignment depend on the complete
  disposition of the apparatus.
- AMPS 2012 uses the destruction of two-slit fringes by available which-path
  information, reduced density matrices, unitary evolution, and typical-state
  assumptions as logically different inputs.
- Jarzynski 1997 distinguishes an exact ensemble identity, repeated
  preparation, measured work samples, and practical frequency estimation.
  None of these by itself determines whether a probability is ontic or
  epistemic.
- Bell 1964 averages over hidden states while deriving deterministic
  response constraints, demonstrating that statistical averaging and
  deterministic completion are compatible notions.
- Born 1926 separately uses squared-amplitude weights as ensemble state
  frequencies and as field-assigned collision probabilities, while leaving
  additional outcome-determining parameters open.
- Bohm 1952 identifies wave-assigned outcome weights with probabilities in a
  statistical ensemble while treating the statistics as a practical
  consequence of uncontrolled initial configurations.
- Dürr-Goldstein-Zanghì 1992 distinguishes a typicality measure over possible
  initial universal configurations from actual relative frequencies sampled
  across space and time inside one universe.
- GRW 1986 postulates random-time localizations with a Poisson rate for each
  individual process while deriving a deterministic nonselective master
  equation that maps a pure ensemble state to a statistical mixture. Distinct
  possible individual final states and the one final state of each realized
  transition are therefore different propositions.
- Einstein 1905 calls the Gaussian displacement distribution a frequency law
  over a population of suspended particles. Its density is positive at two
  selected distinct displacements, but the paper does not classify the law as
  a complete catalogue of fundamental possibilities.
- Smoluchowski 1906 assumes equal probabilities for positive and negative
  collision excesses in his binomial calculation. This supports stochastic
  branching in the model without deciding whether microscopic dynamics are
  ontically indeterministic.
- Gamow 1928 derives a nonzero finite-barrier transition probability and a
  probability-current decay constant before interpreting the positive rate
  as spontaneous alpha emission.
- Gurney and Condon 1928 explicitly describe radioactive decay as independent
  of prior history and governed by chance, then identify the disintegration
  rate with probability per unit time from a small but finite wave overlap.

## Archived originals

- `references/paradigm/quantum-foundations/zeh-measurement-1970/zeh-measurement-1970.pdf`
- `references/paradigm/quantum-mechanics/aharonov-bohm-1959/aharonov-bohm-1959.pdf`
- `references/paradigm/quantum-foundations/bell-hidden-variables-1966/bell-hidden-variables-1966.pdf`
- `references/paradigm/quantum-foundations/kochen-specker-1967/kochen-specker-1967.pdf`
- `references/amps-2012/amps-2012-v1.pdf`
- `references/amps-2012/source-v1/Joe11.tex`
- `references/paradigm/statistical-mechanics/jarzynski-1997/jarzynski-1997-v1.pdf`
- `references/paradigm/statistical-mechanics/jarzynski-1997/source-v1/iden1.tex`
- `references/bell-1964/bell-1964.pdf`
- `references/paradigm/quantum-mechanics/born-collisions-1926/born-1926-original.pdf`
- `references/paradigm/quantum-foundations/bohm-1952/bohm-1952-part-i.pdf`
- `references/paradigm/quantum-foundations/bohm-1952/bohm-1952-part-ii.pdf`
- `references/paradigm/quantum-foundations/durr-goldstein-zanghi-1992/durr-goldstein-zanghi-1992.pdf`
- `references/paradigm/quantum-foundations/grw-1986/grw-1986.pdf`
- `references/paradigm/statistical-mechanics/einstein-brownian-1905/einstein-brownian-1905.pdf`
- `references/paradigm/statistical-mechanics/smoluchowski-brownian-1906/smoluchowski-brownian-1906.pdf`
- `references/paradigm/nuclear-physics/gamow-1928/gamow-1928-original.pdf`
- `references/paradigm/nuclear-physics/gurney-condon-1928/gurney-condon-1928-original.pdf`

## Formal distinctions now enforced

- coherent combination and statistical mixture are separate preparation
  relations;
- interference is an operational witness against mixture-equivalence in a
  named measurement sector;
- nonselective reduction and its environment-indexed decoherence specialization
  are mechanism- and sector-relative;
- prediction agreement with a comparison mixture does not entail that the
  reduced state is a proper mixture without an explicit bridge;
- possible outcomes belong to a state description, while actual outcomes are
  indexed by realized histories;
- multiple stochastic possibilities are compatible with one actual outcome in
  each realized history;
- nonselective reduction does not entail a selected actual outcome;
- identical reduced predictions do not identify a unique preparation
  ensemble;
- a value assignment can satisfy every local context while failing to arise
  from one context-independent global assignment;
- failure of context independence is equivalent to an explicit witness: one
  observable is available in two contexts and receives different assigned
  values there;
- a global assignment obstruction yields that witness for a locally
  satisfying model only when every observable occurs in an available context
  and the constraints depend only on available observables;
- without observable coverage, a global obstruction can be vacuous because
  the value type supplies no global assignment at all;
- Bell 1966 realizes the contextual witness as dependence on the complete
  apparatus disposition, while Kochen-Specker 1967 establishes only the
  conditional statement that any locally consistent context-indexed values
  must contain such a witness;
- contextuality requires an explicit constraint-preservation bridge and is
  not identified with noncommutativity or nonlocality;
- predictive probability, objective chance, ensemble probability, and
  empirical frequency have separate active types; Jaynes' epistemic
  probability remains paper-local rather than being folded into a universal
  probability registry;
- soundness of positive support for physical possibility, coverage of every
  physical possibility by the statistical description, and exact agreement
  of the two remain distinct;
- predictive branching reaches physical-possibility branching through support
  soundness, and reaches ontic branching only when the conditioning state is
  additionally complete;
- physical-possibility coverage alone supplies neither support soundness nor
  ontic branching;
- no active generic law transfers objective chance into prediction or ensemble
  probability into observed frequency; such bridges must be supplied by a
  paper route before they can be shared;
- a completed finite-barrier probability-and-rate calculation reaches
  objective chance only through a paper-local role bridge; Gamow and
  Gurney-Condon supply distinct bridges, while a complete technical decay can
  coexist with an absent objective-chance relation;
- paper-specified typicality may mean overwhelming measure rather than exact
  measure one, and neither form implies universality or dynamical approach.
