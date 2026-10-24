# Complete-Integral Dynamics

## Independent primary-paper clients

- W. R. Hamilton, *On a General Method in Dynamics* (1834), printed
  pp. 247-308.
- C. G. J. Jacobi, *Ueber die Reduction der Integration der partiellen
  Differentialgleichungen erster Ordnung ...* (1837), printed pp. 97-162.

The papers do not share a generic modern Hamiltonian formalism. They share
one narrower inference: a complete parameterized scalar integral of a
selected first-order characteristic equation can reconstruct selected
dynamics when separate derivative calculations give momentum data and
trajectory-selection constants.

## Shared route

`PhysicsLogic/Framework/CompleteIntegralDynamics.lean` retains exactly:

1. a selected description, system, initial and final configurations,
   elapsed time, motion, momentum datum, scalar characteristic, first-order
   equation, parameter family, constant family, and regime;
2. validity, system representation, and the selected evolution, represented
   through `Paradigm.Dynamics.Dynamics`;
3. the assertion that the scalar function is a complete integral of the
   selected first-order equation;
4. a paper-local calculation identifying a configuration derivative with
   the selected momentum;
5. a separate paper-local calculation selecting the motion through
   parameter-derivative constants;
6. a paper-local calculation that the selected motion solves the selected
   dynamics; and
7. a final paper-local calculation that the derivative family supplies
   complete motion integrals.

The established result is output-led: it retains exact selected semantics and
the nine direct physical facts, not the implication-valued calculations that
produced them. The complete setup and all four calculation views are
reconstructed from those facts, so the full applicable route remains
available without making it part of the terminal claim.

Theory/model/world grounding requires the same valid represented evolution,
first-order equation, and complete parameter family. It consumes none of the
momentum-readout, trajectory-selection, dynamics-recovery, or completeness
outputs and can be combined with the technical result only afterward. Every
shared claim then transfers through explicit theory and world bridges.

`NonvacuousCompleteIntegralDynamicsAt` states the route without framework or
paper names: validity, system representation, selected evolution, first-order
equation, complete parameter family, momentum readout, trajectory selection,
solved dynamics, and complete motion integrals must all hold at the retained
indices. Every established result realizes this proposition.

## Structural explanation boundary

The framework projects the applicable route to a typed structural
explanation. `CompleteIntegralReconstructionConstraint` retains all twelve
selected data fields, while satisfaction requires the actual selected setup
and four implication-valued calculation contracts. Neither the solved-motion
relation nor the complete-motion-integrals relation occurs in the constraint.
The distinct `CompleteMotionReconstructionPhenomenon` obtains only when both
outputs hold at the selected model and regime.

The necessity theorem applies momentum readout, parameter selection, dynamics
recovery, and completeness in that order. It does not consume
`EstablishedCompleteIntegralDynamicsAt`, whose direct outputs can reconstruct
calculation views. A finite model keeps both terminal outputs true while
invalidating the selected setup; the phenomenon occurs, but no constraint or
structural explanation is realized.

The branching audit is independent. Its route directly realizes the
structural explanation while the projected dynamics has two distinct forward
continuations. Structural reconstruction therefore entails the selected
solved motion and complete integrals, not forward determinism, unique forward
evolution, global existence, or well-posedness.

## Source-sensitive explanation

The ordinary structural explanation deliberately forgets how the complete
integral was obtained. The proof-free
`CompleteIntegralDynamicsSourceConstraint` restores that distinction by
storing the exact selected model, a typed paper-local derivation token, and a
proposition-valued interpretation of the token. It stores neither a proof that
the token obtains nor either reconstruction output.

Hamilton's `varyingActionEndpointParameterAndEquationRoute` token requires
the general and stationary scopes, the dynamically possible varying-action
calculation, both oppositely signed endpoint readouts, the complete-family
recovery calculation, and the independent characteristic-equation setup and
verification. Jacobi's
`arbitraryCompleteIntegralReconstructionTheorem` token instead requires the
endpoint-derived time-dependent PDE, a separately selected arbitrary complete
integral with a complete parameter family, and the theorem reconstructing
momentum, trajectory constants, solved dynamics, and finite integrals.

Both source adapters derive the common applicable route before invoking the
generic source-sensitive explanation theorem. Neither accepts an established
shared result or nonvacuous endpoint. The resulting explanation exposes its
paper-local derivation relation and, after forgetting only that provenance,
retains the ordinary complete-integral reconstruction explanation. A finite
converse model retains the
complete route, established reconstruction, and explained phenomenon while
making the derivation predicate false. Thus equal reconstructed dynamics do
not identify an endpoint-defined action derivation with an arbitrary-complete-
integral theorem.

## Dynamics Boundary

Every established result now projects its selected evolution to
`Paradigm.Dynamics.HasForwardEvolutionAt`. The witness is the retained final
configuration at the retained elapsed time and initial configuration. Hamilton
and Jacobi each expose this nonvacuous existence result from their own complete
paper route.

Existence of that selected continuation is weaker than forward determinism.
A finite `Bool` model satisfies exact selection, the complete-integral setup,
both derivative readouts, motion recovery, and complete motion integrals while
its projected dynamics admits two distinct final configurations from the same
initial configuration and time. The model therefore has forward branching and
neither `ForwardDeterministicAt` nor `UniqueForwardEvolutionAt`.

This countermodel audits the shared framework's logical boundary. It does not
claim that Hamilton's or Jacobi's paper-local mechanics is physically
branching. Neither global determinism, global existence, well-posedness, nor
predictive accessibility is exported without an additional paper-local
premise.

The paper-local formula countermodels also retain their physical domains.
Hamilton's one-particle, one-coordinate witness keeps positive mass and the
final inverse-mass-weighted characteristic equation (F) while falsifying the
independent initial equation (G). Jacobi's principal-equation witness keeps
positive mass, vanishing coordinate derivatives, and a vanishing imported
kinetic sum while its potential and time derivative violate the displayed
balance. His complete-recovery witness keeps positive mass together with the
velocity, momentum, and Newton equations while falsifying only the
parameter-derivative constant relation. The non-implications therefore do
not depend on truth-value labels.

## Paper realizations

Hamilton realizes the shared route with the accumulated living-force action,
final characteristic equation, initial configurations as parameters,
endpoint momentum derivatives, and energy derivative for elapsed time. His
adapter consumes both the derivative-recovery theorem and the later theorem
identifying the selected first-order characteristic equation.

His explanation adapter starts earlier: it takes the general and stationary
setups, varying-action calculation, endpoint-derivative calculation, complete
parameter family, recovery calculation, and selected final characteristic
equation. It
derives the shared route without accepting either
`EstablishedCharacteristicRecovery` or
`EstablishedCharacteristicEquationVerification` as a premise.

His source-sensitive adapter is stricter about provenance: it takes the raw
characteristic-equation setup and calculation rather than a bare selected
final equation, derives both paper-local established intermediates internally,
and only then enters the shared route.

Jacobi realizes it with the time-dependent principal function and an
arbitrary complete integral. Configuration derivatives give momenta and
parameter derivatives fixed to new constants select the complete trajectory
family. Jacobi proves directly that these relations solve the mechanical
equations.

His explanation adapter takes the time-dependent mechanical setup, principal-
variation calculation, separately selected arbitrary first-order solution,
complete parameter family, and recovery calculation. It does not accept
`EstablishedCompleteIntegralRecovery` as a premise.

The same raw inputs realize Jacobi's typed source token. In particular, the
endpoint-defined principal function and arbitrary complete integral remain
different selected objects throughout the adapter.

Both adapters expose source-anchored nonvacuity theorems. Hamilton's theorem
uses both the endpoint-derivative recovery and his later verification of the
selected characteristic equation. Jacobi's theorem uses the arbitrary
complete-integral reconstruction theorem directly. Neither adapter imports
the other paper's action or principal-function interpretation.

## Deliberate exclusions

The component does not define or assert:

- stationary or varying action;
- a Hamiltonian, symplectic form, Poisson bracket, or canonical
  transformation;
- conservation of energy or an autonomous reduction;
- Hamilton's initial endpoint equation;
- Jacobi's general characteristic ODE system or Pfaffian theory;
- centre-of-mass separation, binary quadratures, conic orbits, Lambert's
  theorem, or perturbation theory; or
- existence, uniqueness, or analytic solvability of the PDE.

These are absent because the two papers either realize them differently or
only one paper requires them.

## Countermodels and sensitivity

Checked countermodels establish that:

- implication-valued derivative calculations are vacuous without an actual
  complete-integral setup;
- a represented momentum does not select or solve a trajectory;
- technical completion does not manufacture theory/model/world grounding;
- grounding is impossible without the selected complete-integral setup;
- setup-complete grounding does not manufacture any of the four technical
  outputs, the applicable route, or the established result;
- declared solved-motion and complete-integrals outputs do not reconstruct an
  invalid complete-integral setup or structural explanation;
- a complete route and both reconstruction outputs do not reconstruct a
  paper-local derivation or source-sensitive explanation;
- a completed reconstruction supplies forward existence but does not imply
  selected-state forward determinism or unique forward evolution; and
- changing any selected index or any of the nine retained relation families
  breaks exact selected semantics.

The finite audit model additionally realizes the complete route. Direct
activity theorems mutate each of the twelve selected physical fields and each
of the nine relation families in turn; every mutation falsifies
`NonvacuousCompleteIntegralDynamicsAt`. Thus semantic activity is checked
independently of whole-record equality and implication-valued calculations.
