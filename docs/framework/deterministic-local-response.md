# Deterministic Local Response

`PhysicsLogic/Framework/DeterministicLocalResponse.lean` is the narrow shared
technical component independently earned by Bell 1964 and CHSH 1969.

The proof-free calculation model retains exactly two physical data objects:
the unrestricted bipartite deterministic responses, whose two wings may
initially depend on both settings, and the proposed local response pair, whose
left and right functions receive only their own setting and the shared hidden
state. `SelectedDeterministicLocalResponseModelAt` fixes both objects exactly.
`SelectedDeterministicLocalResponseSetupAt` additionally requires a nonempty
hidden-state type and two distinct settings before theory use, world
representation, or entailment is considered.

The technical route is the exact functional factorization of the unrestricted
responses through that selected local pair. Route applicability remains a
derivation premise, but the established result is output-led: it records the
nontrivial response domain, exact factorization, support factorization, total
joint support, and possibility-level no-signalling. A checked reconstruction
theorem recovers the complete route from those outputs. Rectangular singleton
support is also derived but is not evidence for locality, since even
distant-setting-dependent deterministic responses have that property.

The direct proposition `NonvacuousDeterministicLocalResponseAt` closes the
empty- and singleton-setting loopholes in the universal factorization law.
The generic established-result projector extracts its hidden-state and
distinct-setting witnesses from `NontrivialResponseDomain`; a second theorem
accepts paper-selected left, right, alternative, and hidden-state witnesses.
At the selected witness, the local functions must support-screen the outcomes,
the deterministic response must have total joint support, and
possibility-level no-signalling must hold. Empty- and singleton-setting
countermodels satisfy universal factorization but cannot establish the shared
result or realize this direct proposition.

The framework now also projects that direct proposition through
`Paradigm.ExplanationModes`. A proof-free
`DeterministicLocalResponseConstraint` selects the exact response
calculation, a proof-free `DeterministicLocalResponsePhenomenon` selects the
same unrestricted and local response functions, and
`DirectStructuralDeterministicLocalResponseExplanationAt` says that the
selected nontrivial setup plus raw factorization route structurally explain
the witnessed support-level phenomenon. The necessitation proof derives the
nonvacuous endpoint from those raw inputs; it does not consume an established
response wrapper.

The source-sensitive version adds
`DeterministicLocalResponseDerivationConstraint`, which stores a typed
paper derivation and a proposition-valued source relation. Bell's source
relation retains the complete-state local functions inside its dichotomic,
normalized hidden-variable account. CHSH's retains locally carried shared
information together with its normalized, setting-independent hidden-state
distribution. Both source explanations forget to the ordinary explanation,
but a checked false-source countermodel proves that an established response
and ordinary explanation do not reconstruct source provenance. The explanation
endpoint remains support-level: it does not contain a probability
distribution, correlation inequality, detector assumption, or experiment
verdict.

A finite two-setting model realizes the direct proposition. Changing either the
unrestricted bipartite responses or the selected local response pair destroys
it, so both retained model fields are active in the physical route and not
merely visible through record equality. Bell and CHSH each expose the direct
result from their own factorization premise and explicitly supplied selected,
alternative, and hidden-state witnesses.

Bell's singlet preparation, EPR predetermination, hidden-state distribution,
correlation average, original inequality, and quantum violation remain
paper-local. Bell's paper-local predetermination proposition now reuses the
same `NontrivialResponseDomain`; its EPR inference therefore supplies an
actual hidden state and two distinct settings before the candidate-realization
bridge establishes shared local factorization. A separate paper theorem
composes the nonvacuous remote-correlation and local-response endpoints
without adding the Bell inequality or an independent domain premise. Empty
hidden-state, empty-setting, and singleton-setting countermodels distinguish
formal function existence from physical predetermination. CHSH's
correlated-pair ensemble, setting-independent normalized
distribution, imperfect-correlation inequality, detector bridge, and proposed
optical experiment also remain paper-local. The source-sensitive constraints
retain only the paper premises needed to identify the local-response route;
they do not transfer those surrounding paper-local calculations into the
shared phenomenon. Fixed-hidden-state support
screening is not identified with probabilistic conditional independence or
with independence after averaging over the hidden-state distribution.

Theory/model/world grounding is independent of factorization but requires the
exact selected calculation and the same nontrivial response domain. Bell
grounds that setup in a candidate deterministic completion and separated
spin-pair experiment. CHSH grounds it in a local deterministic hidden-variable
account and selected two-channel experiment. Countermodels show that technical
completion does not create grounding, grounding does not create factorization,
declared theory/world claims do not reconstruct the route, and factorization
outputs over a vacuous response domain cannot be promoted to grounding.

The CHSH paper-local countermodels also retain the experimental distinction
between local responses and detected rates. The reduced equation-(3) witness
keeps a positive reference rate, normalized coincidence and single rates,
four bounded polarizer efficiencies, the cascade factor, and the relative
angle. Separate witnesses retain the number of appropriate and removed-
polarizer configurations, the equation-(4) efficiency threshold, and a
positive counting-rate violation with zero distant-setting dependence of both
responses but nonzero detector-setting dependence. A failed detector bridge
can therefore explain the violation without turning the selected responses
nonlocal.
