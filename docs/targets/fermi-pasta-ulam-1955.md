# Fermi-Pasta-Ulam 1955 Formalization Target

## Primary source

Enrico Fermi, John Pasta, and Stanislaw Ulam,
*Studies of Non Linear Problems*, Los Alamos report LA-1940, May 1955.

The archived original LA-1940 typescript is:

`references/paradigm/statistical-mechanics/fermi-pasta-ulam-1955/fermi-pasta-ulam-1955-la1940-original.pdf`

The preserved collected-papers reprint is:

`references/paradigm/statistical-mechanics/fermi-pasta-ulam-1955/fermi-pasta-ulam-1955.pdf`

The formalization uses original report pages and reprint pages 979-988. Ulam's
later introductory note on reprint pages 977-978 is historical context, not a
source for the 1955 deductions.

## Required formal content

`PhysicsLogic/Papers/FermiPastaUlam1955.lean` must distinguish:

1. the finite one-dimensional chain from the corresponding continuum
   equation, including the report's printed quadratic equation (1) with
   fixed endpoints and the finite interior-particle scope;
2. the primarily linear dynamics from the weak quadratic, cubic, and
   broken-linear perturbations;
3. the physical setup from the finite-difference numerical protocol;
4. total-energy and linear-control checks from a proof of the exact
   continuous trajectory;
5. the printed discrete sine transform in equation (4), original particle/modal
   equations (5a)/(5b), repeated as (5a) in the reprint, and their omitted nonlinear
   potential-energy correction from particle-coordinate evolution and exact
   total-energy conservation;
6. initial transfer into successive low modes from later energy exchange
   confined mainly to a few modes;
7. return of first-mode energy within one percent, with the explicit numeric
   inequality `|E_return-E_initial| <= E_initial/100`, from exact recurrence
   of the full state or an equipartition-interpretation bridge;
8. finite-run absence of equipartition and mixing from asymptotic
   nonergodicity;
9. failure of rapid equipartition in all selected runs from a universal
   theorem about weakly nonlinear systems;
10. Figure 1's specific `N=32`, `alpha=1/4`, `(delta-t)^2=1/8`, approximately
    30,000 cycles, five displayed modes, and higher-mode energy bound 20 from
    generic finite-chain assumptions;
11. the report's quasi-state and finite time-average-class proposals from
    established numerical conclusions.

Figure 1 prints the square of the integration step, not the step itself.
Reprint p. 987 explicitly explains that the horizontal axis counts cycles
of duration `delta-t`, whereas the captions give `delta-t` squared because
that quantity enters the acceleration computation. `IntegrationClock` keeps
`delta-t > 0` and `(delta-t)^2 = 1/8`, derives `delta-t = sqrt(1/8)`, and
computes elapsed simulation time as `n*delta-t`. The selected run's
`FigureOneQuadraticRunParameters` consumes this actual clock condition.
For every positive executed count, `n/8` is rejected as the corresponding
duration. The approximate reported count is not made exact; `30,017` cycles
is only a constructed control. Four independent internal client theorems
use an independently defined `sqrt(2)/4` step, not a production witness.

An implication-valued modal calculation, family observation calculation, or
quasi-state interpretation is a sourced contract, not a conclusion earned
merely by naming its antecedent run or result. The concentration bridge is
now proved from actual modal inequalities. Downstream result steps apply
these contracts or checked implications to the selected physical inputs.

For the selected quadratic run, the formalization now retains reprint p. 979
equation (1) as a real-valued second-order lattice ODE:
`x_i'' = (x_{i+1} + x_{i-1} - 2 x_i) +
alpha ((x_{i+1} - x_i)^2 - (x_i - x_{i-1})^2)`.
The proposition includes `1 <= i <= N <= 64`, regular second time
derivatives, and `x_0 = x_{N+1} = 0`. It is carried by the quadratic
pure-mode setup and the checked modal-return result; finite-difference
integration and Fourier analysis remain separate calculation hypotheses.
The report's modal-energy bookkeeping explicitly neglects the quadratic or
higher force contributions to potential energy. The paper model therefore
retains both `nonlinearPotentialContributionNeglectedInModalEnergy` and an
value-level correction: a declared positive conversion of the reported
mode-energy sum plus the reported nonlinear correction equals the separately
checked total-energy readout. A scalar diagnostic with conversion one has
reported modal sum 100, reported correction two, and constant total readout
102; it does not compute the underlying nonlinear Hamiltonian. The strict ten-percent admissibility
bound is deliberately conservative; the selected correction is approximately
two percent and is not misrepresented as an exact source-stated constant.

Equation (4) is retained as `a_k = sum_i x_i*sin(i*k*pi/N)`, with a positive
64-slot literal-formula witness preserving the denominator 64 in the printed
display. Figure 1 is separately the `N=32` instance. The original typescript
prints the particle and mode energies as `(5a)` and `(5b)`; the reprint
duplicates `(5a)`. Both source editions are retained without changing the
displayed formulas. These formulas retain particle velocity,
the two neighboring displacement differences, mode velocity, mode
amplitude, and the half-angle factor `sin(pi*k/(2*N))^2`.

The independently sourced Fourier/modal calculation identifies the prior
first-mode neighborhood predicate with the actual numeric energy inequality.
The resulting source-graph deduction depends on the validated run, selected
quadratic setup, numerical trajectory calculation, and Fourier/modal
calculation. It provably does not depend on the separate concentration bridge
or on the conjectural quasi-state proposal.

## Force-Derived Energy Validation

`HamiltonianEnergy` reconstructs the potential from each actual bond force
and fixes its zero at zero stretch. With endpoint span B, moving sites
1..B-1, unit masses, and unit linear spring constant, it computes
`H = sum_i v_i^2/2 + sum_b U(x_(b+1)-x_b)`. A separate count dictionary
selects B from the reported count; it does not resolve the literal Fourier
denominator or identify numerical samples with continuous solutions.

The selected run's force and Hamiltonian share every coefficient. The
formal derivative matches the bond force, and equation (1)'s acceleration
is the negative local potential gradient. The exact identity
`H = H_linear + U_nonlinear` is distinct from the reported energy readout R.
`NumericalEnergyRepresentationAt` requires separate error bounds for the
calibrated modal sum and the nonlinear component. Those are explicit
evaluation inputs, not numerical tolerances stated in the report.

`NumericalProtocol` now includes that representation. A reported energy
check and these component bounds derive `HamiltonianEnergyValidationAt`;
the shared validation adapter and the paper's reliability bridge require
it. The source route exposes the result for all three selected runs.
For each checked cycle, `|H_n-H_0| <= epsilon*R_0 + delta_n + delta_0`.
A relative bound requires `delta_0 < R_0` and comparison with `R_0-delta_0`.
Neither a numerical readout nor an evaluation error is an exact-trajectory
claim. The nonlinear omission bound likewise retains its component error.

Seven inhabited controls reject stronger conclusions: constant approximate
readout need not mean constant H; equal linear modal energies need not fix
nonlinear H; a static curve can conserve H while violating Newton's law;
zero net nonlinear energy need not give weak bond forces; checked samples
need not control unrecorded cycles; initial weak forces need not persist;
and an unresolved positive readout need not supply a positive Hamiltonian
reference, despite the totalized zero-over-zero fraction being zero.
An independent internal client uses beta=1/8 and three moving sites. Its
computed H is 41/8 while two readouts, 83/16 and 81/16, differ by 1/8.
The combined budget is 163/640, not the reported-drift budget 83/640.
It tests paper-local semantics without importing production countermodels;
it is not a new historical run or a second independent primary-paper client.

## Continuous Dynamics and Boundary Work

The actual `ContinuousChain.NewtonAt` contract now requires time derivatives
of positions and velocities, with the same potential and force, including
the differentiable broken-linear thresholds. Summing the local work terms
gives `dH/dt = F(r_(B-1))*v_B - F(r_0)*v_0`. Fixed endpoint velocities remove
the boundary work. On a connected time interval carrying an actual solution,
Lean derives equality of the full nonlinear Hamiltonian at both times.

The existing equation-(1) regularity and endpoint hypotheses supply this
contract for the selected continuous quadratic-chain model, and its certified
source route now exports the derived conservation theorem. This uses the
chosen interior-count endpoint B=N+1, not the separately calibrated numerical
grid or the unresolved literal Fourier denominator. It proves neither global
solution existence nor numerical trajectory accuracy, mixing or equipartition.

A driven cubic-chain control satisfies the actual interior Newton equation
while endpoint work changes H from zero to 17/16; its power at time one is
9/4. The independent continuous client uses a moving one-interior-site chain
with alpha=1/7 and amplitude 3/2. Its nonzero nonlinear bond forces cancel
only in the net force, giving frequency sqrt(2) and conserved H=9/4. A frozen
phase history has the same positive energy but fails the derivative law.
These are constructed tests, not original FPU runs or a new primary-paper
client justifying shared-framework extraction.

## Paradigm integration

The paper realizes
`Paradigm/EntropyAndIrreversibility.EvolutionReturnContext.NearRecursAt`
using a paper-local neighborhood for the first Fourier-mode energy with
one-percent tolerance. The report does not state that the entire modal profile
returns componentwise within one percent.
It does not realize exact `RecursAt`.

The active paradigm layer makes no entropy inference from neighborhood
recurrence. The FPU report does not supply a thermodynamic-entropy
interpretation, a coarse-graining that preserves entropy over the selected
modal neighborhood, or a universal entropy-growth law, so the paper
formalization does not invent any of them. A former generic bridge from near
return to coarse-entropy preservation is archived with the unexercised
equilibrium-and-arrow prototype.

The established validated prediction and its selected return state also
realize `Paradigm/ComputationalEvidence.ScopedComputationalEvidenceAt` for the
finite-chain regime. This records model scope, run representation and
execution, output production, the paper's selected validation suite, and
support for the reported state. Its proof-free return type contains no
mathematical-certification, physical-establishment, or long-time-transfer
relation.

## Shared technical infrastructure

Comparison with Zabusky-Kruskal 1965 earns only
`Framework/ValidatedNumericalNearReturn.lean`: a finite numerical protocol,
explicit validation checks and reliability interpretation, and a separate
paper-local calculation placing the evolved state in a declared observable
neighborhood at a positive time.
The adapter first constructs `NearReturnRouteApplicableAt` from the selected
quadratic run, its executed protocol, validation and reliability bridges, and
the paper-local modal-return calculation. It then derives
`EstablishedValidatedNumericalNearReturnAt`; the implication-valued
calculations alone are not treated as a realized route. The established
result must directly retain exact selected semantics, finite-run setup,
executed protocol, passing checks, reliability for the first-mode criterion,
evolution to the reported state, and membership in that neighborhood.
Projections reconstruct the validation and return calculations, complete
route, existential recurrence, and flattened compatibility result.
The selected return calculation is then represented as proof-free data
retaining its six selected values, including the first-mode-energy
neighborhood criterion, and all nine relation families used by the route. It
is grounded separately in the weakly nonlinear chain theory and
selected finite physical chain. The grounding itself requires only exact
selected-model semantics and finite-chain setup, not protocol execution,
validation, reliability, evolution, modal-neighborhood return, selected
result, or established near return. Once those downstream claims are
established, its transfer bridges carry them to theory and world. They do not
add exact recurrence, ergodicity, or asymptotic thermalization claims.
`finite_quadratic_chain_realizes_selected_near_return_setup` is the named
paper-local adapter certifying this pre-calculation grounding boundary.
The adapter must expose a named theory/world transfer certificate for all
ten shared near-return claims, including exact selected semantics and the
selected observable-neighborhood criterion.
The near-return context owns the selected system, quadratic run, reported
final state, and first-mode-energy neighborhood criterion; initial state and
return time are derived from that run. Its
`selectedModel` is therefore fixed before any candidate is tested.
The established result must itself prove
`quadratic_run_exhibits_nonvacuous_shared_validated_near_return`. Its result
is the model-native direct proposition requiring finite-chain setup, executed
protocol, passing checks, reliability for the first-mode-energy criterion,
evolution to that reported state, and membership in that same neighborhood at
one selected model. The shared finite audit must show that changing any of
the six selected values or nine route-used relations destroys this direct
proposition.

The same raw inputs now realize two explanation levels. The ordinary theorem
`quadratic_run_realizes_structural_validated_numerical_near_return_explanation`
constructs the complete validated route and explains the distinct selected
positive-time first-mode-energy near-return phenomenon. The stronger
`finite_difference_modal_energy_inputs_realize_source_structural_validated_near_return_explanation`
also realizes
`FPUValidatedNearReturnDerivation.finiteDifferenceModalEnergyValidationAndOnePercentReturn`
through `fpuValidatedNearReturnDerivationObtains`. That source relation
requires the finite nonlinear chain, particle-coordinate finite-difference
protocol, Fourier modal-energy analysis, total-energy and linear-control
checks, pure first-mode setup, and one-percent return calculation documented
on reprint pp. 981 and 986. It does not consume the established endpoint, the
ordinary explanation, exact recurrence, or any asymptotic thermalization
claim.

`fixed_endpoint_quadratic_chain_and_approximate_modal_energy_realize_source_sensitive_near_return`
now joins the independently sourced validated-prediction and near-return
explanations through an additional report-specific derivation. It retains the
printed fixed-endpoint quadratic equation, selected equation-(4) sine
transform, original (5a)/(5b) particle/modal energies with the reprint's
repeated (5a) label, value-level omitted
nonlinear-potential correction, complete Figure 1 parameter package, finite
particle bound, actual weak-force bound, particle-coordinate finite
differences, separate total-energy checks and available linear controls,
selected numeric first-mode return, the finite-run concentration bridge,
and explicit open exact/asymptotic scope. It
cannot import periodic KdV dynamics, exact momentum conservation, soliton
identification, or waveform focusing from Zabusky-Kruskal.

Comparison with Zabusky-Kruskal 1965 and Creutz 1980 additionally earns the
lower-level `Framework/ValidatedNumericalPrediction.lean` interface. The FPU
near-return result realizes it with the first-mode-energy one-percent
criterion as the lower adapter's selected observable and the evolved final
state as the reported value. The initial modal state remains an input to the
evolution and comparison. This extraction
retains separate protocol, validation, reliability, calculation, and
prediction-identification propositions. The adapter passes the named
near-return applicability route through the checked route-to-route
realization before deriving the lower-level established result; that result
must retain the exact selected setup and direct reported-state outputs, then
reconstruct the generic route, calculations, and interpretation bridges. The
adapter must define a paper-named
calculation model fixing the selected system, quadratic run, run-scoped regime,
initial modal state, reported return state, first-mode-energy return
criterion, and all nine shared semantic
relations, and prove its exact retention before using it in the route. The
regime index is now the quadratic run itself, rather than `Unit`; validity,
observable selection, checks, reliability, and the selected result are all
scoped to that run. A
separate paper-local interpretation
must ground the finite calculation model in the weakly nonlinear chain theory
and the selected finite chain represented by the run. This grounding uses the
finite-chain setup and exact model semantics without assuming the numerical
protocol, evolved state, modal near return, selected result, or established
prediction. The final theorem combines the output-led established result,
including its selected evolved state, with the explicit theory/model and
model/world bridges.
The selected near-return state must pass through the shared witness-level
bridge to the lower numerical result, and the adapter must expose a named
theory/world transfer certificate for all thirteen numerical-prediction
claims.

The lower adapter must also expose its raw generic
`RouteApplicableAt` theorem before establishment, reuse
`FPUValidatedNearReturnDerivation` as a typed source contract, and derive
`DirectSourceStructuralValidatedNumericalPredictionExplanationAt` from that
source relation plus the raw route. It may not consume the established
near-return or numerical-prediction endpoints, the ordinary near-return
explanation, exact recurrence, or asymptotic thermalization claims.

The established lower-level output must also expose the selected return state
and derive the direct nonvacuous numerical-prediction proposition, with protocol,
validation, reliability, evolution, representation, and prediction all
holding at the same selected model. This adapter is anchored by the modal
exchange and near-return report on reprint p. 981 and the numerical controls
on reprint p. 986.
The lower numerical context likewise owns all five indices and its named model
is exactly that context's `selectedModel`. The shared mutation audit rejects
every index or relation change through the selected-semantics predicate.

The chain equations, modal observables, few-mode exchange, force-law
comparison, equipartition, mixing, thermalization, and quasi-state proposal
remain paper-local. No generic nonlinear-dynamics, recurrence, ergodicity, or
thermalization framework is extracted.

## Acceptance criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map route has a compile-checked semantic realization theorem.
- Coverage recovers validated families, finite-run evidence, scope-qualified
  conclusions, and the quasi-state premise through checked `ClaimsHold`
  maps; predecessor route certificates establish availability but do not
  replay physics atoms.
- Every dependent coverage theorem consumes the exact transitive
  `routeDependencyIds` bundle declared by the source graph. The raw
  all-routes theorem assembles those bundles from the independently
  reconstructed validation, finite-family, and scope routes; no dependent
  theorem accepts an ad hoc predecessor certificate list.
- The all-routes theorem reconstructs the complete report graph from raw
  finite-chain, validation, numerical-calculation, scope, and quasi-state
  inputs rather than assuming completed route certificates.
- Numerical integration and Fourier analysis remain explicit calculation
  hypotheses.
- Source-map validation/setup inputs and calculation/interpretation contracts
  are independent hypotheses; result steps apply them only to selected runs
  or certified predecessor outputs.
- The three selected force-law families remain visible in the formal logic.
- The selected quadratic branch retains the real-valued equation (1) lattice
  ODE, fixed endpoints, finite particle scope, and regular second derivative;
  a named quadratic run is not allowed to stand in for that formula.
- Near return is expressed through a declared neighborhood relation.
- `quadratic_run_establishes_first_mode_energy_return_criterion` proves that
  the established shared route uses the first-mode-energy one-percent
  criterion, not an unindexed or whole-profile substitute.
- `quadratic_run_exhibits_nonvacuous_shared_validated_near_return` proves that
  the selected reported state satisfies the complete direct near-return
  proposition at one model; it is not merely a witness chosen after an
  existential route.
- The ordinary structural-explanation theorem is constructed from the six raw
  FPU route inputs, and the source-sensitive theorem additionally exposes the
  report-specific finite-difference/modal-energy derivation token without an
  established-result or ordinary-explanation shortcut.
- `validated_numerical_prediction_selects_first_mode_energy_criterion` proves
  that the lower validated-prediction model retains that same criterion as its
  observable rather than substituting the initial state.
- The selected numerical result and its theory/world grounding are both
  recoverable from the final validated-prediction theorem.
- `quadratic_run_realizes_scoped_computational_evidence` classifies the
  selected finite run as scoped support without strengthening its exact or
  asymptotic status.
- `fpu_near_return_model_inputs_establish_theory_model_grounding` establishes
  the near-return interpretation from the finite-chain setup alone.
- `fpu_numerical_model_inputs_establish_theory_model_grounding` establishes
  the finite-run interpretation before protocol execution or near-return
  calculation.
- The qualified conclusion retains controlled-approximation and open-scope
  provenance.
- The quasi-state proposal retains conjecture provenance.
- Countermodels separate finite non-equipartition from eventual
  equipartition, modal return from full-state recurrence, and selected-run
  evidence from universal nonthermalization; a separate countermodel blocks a
  name-only quadratic run from supplying equation (1).
- The 37 fidelity boundaries include actual phase histories, kinetic
  averages, a harmonic flow, optional linear controls, and an actual
  quadratic weak-force function. The assigned finite-evidence residuals,
  deficits, and counts have been removed. The existing clock, printed
  Fourier/energy, parameter, and separate-control boundaries are retained.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits must pass.

## Actual numerical evidence

`ModalHistory` stores cycle-indexed modal coordinates and velocities and an
explicit active mode set. Kinetic and full modal energies are computed, not
assigned. Equipartition uses the cardinality of that set; the high-mode tail
uses its actual filtered membership. A strict concentration inequality
implies failure of the declared finite-tolerance equipartition test. An
individual upper bound on each higher-mode energy does not imply this tail
bound. Changing the active sector can change the equipartition test without
changing any phase sample.

`RecordedModalRepresentationAt` links numerical phase samples, indexed modal
energies, selected state readouts, omitted-potential accounting, and the
actual cycle clock. Numerical particle positions and velocities are separate
from the continuous model coordinates in equation (1). The printed Fourier
calculation remains an explicit input; a numerical sample is not silently
identified with a point on a certified exact continuous trajectory.

Figure 9 averages kinetic energy over cycles `1..nu`, not full modal energy.
It belongs to the Figure 6 broken-linear case and selects modes `1,3,5,7`.
The run parameters retain reported effective N=16, positive step with square
`1/64`, the unit-amplitude cutoff `5/128`, and a slope increase of `1/4`.
The observed cutoff is positive and lies within the finite run. The numeric
kinetic-average separation is independent of the mixing assessment and the
quasi-state proposal in the checked source graph. The authors' mixing and
rapid-thermalization assessment is now a separate interpretation input.

The report uses linear controls only in some cases and gives their accuracy
as one percent or so. Validation therefore uses optional linear controls,
requires at least one available selected control, and checks only those
actually present. Each control compares actual samples to a harmonic
reference with declared error and rounding budgets. Energy drift has its
own tolerance. The nonlinear-to-linear force ratio is computed from the
actual force at the initial bond-stretch scale and bounded by a declared
weakness parameter, not set identically to one tenth for every run.

The finite-record controls agree at every phase sample through a cutoff and
conserve positive modal energy. Their later continuation has kinetic
averages tending to the same value. The harmonic control proves its actual
equations, energy conservation, and a half-period state reversal despite
energy return. These diagnostic histories are not solutions of the nonlinear FPU
equations. They test what the finite observation or selected observable
alone determines, not what follows from the complete nonlinear equations.
An independent consumer uses frequency two, initial momentum three, and a
half-percent neighborhood; it imports only public frameworks/paradigms.

## Coordinate and energy calibration

The effective N in Figure 6 is recorded without identifying it with the
number of active independent modes. Equation (4) is kept literally: its
terminal mode vanishes, and a perturbation of the terminal listed coordinate
is invisible to every coefficient. It therefore cannot invert all N listed
free coordinates. The fundamental profile vanishes at site N but is nonzero
at N+1. The latter is the endpoint used by the continuous model's chosen
interior-count convention, not an index explicitly printed in the source.
These facts prevent a silent assertion of coordinate equivalence.

`FixedEndPhase` supplies a separate coherent convention with endpoints 0,B
and moving sites 1 through B-1. Its Hamiltonian sums particle kinetic energy
and each spring bond once. Kinetic and spring Parseval identities remain
explicit calculation inputs; the checked deduction yields
`H_linear=(2/B)*sum E_raw`. A nonzero B=4 phase realizes both inputs. Other
actual phase samples give raw modal sum one versus Hamiltonian one half, and
printed particle sum two versus Hamiltonian one. The source displays are
preserved, not silently normalized or redefined as an additive Hamiltonian.

The formula readout and numerical protocol now retain a positive energy
calibration and require the velocity as well as displacement Fourier map.
The total accounting is `E_total=c*sum E_reported+U_omitted`, with `c>0`.
The legacy 100-plus-two accounting control uses c=1 as a declared diagnostic
choice, not a normalization inferred from the report's sine formula.
The calibrated-return deduction consumes the selected source formula and
the actual relative one-percent result. A common positive energy calibration
preserves that relative inequality; it need not preserve an unconverted
absolute bound such as the reported higher-mode cutoff. Four new independent
consumer theorems check relative return and absolute bounds after a
factor-seven energy-unit conversion without importing this paper.

## Long-Time Logic and Quasi-State Quantifiers

Original pp. 986-987 distinguish computational cycles from characteristic
linear periods, matrix directions from raw vectors, and a conjectural
extension to nonlinear iterates. The main formalization no longer stores
these claims as `observedForManyLinearPeriods`, `quasiStatesConjecturedFor`,
or `finiteTimeAverageClassesConjecturedFor` proposition-valued fields.

`linearPeriodObservation` computes elapsed time from the actual step and
last cycle, and the characteristic frequency from the selected active mode
in the printed modal-energy convention. `ManyPeriodsAt` compares the
elapsed time to a declared threshold of periods greater than one. The
report describes a several-hundred-period scale but does not give one exact
universal threshold. This is not a common period of an arbitrary multimode
solution. A consistent time-unit change preserves the number of periods;
30,000 very short steps need not span even one linear period.

`PositiveMatrixComparison` computes matrix action and sum-normalized
direction. The Perron result is an explicit mathematical input with
strictly positive matrix entries and positive initial vectors. Its output
is a normalized attracting eigenvector and uniqueness of nonnegative
eigenvectors after normalization. The all-ones two-dimensional matrix
fully realizes this contract. Its raw iterates grow as `3*2^n*(1,1)` from
`(1,2)`, and `(1,1)` and `(2,2)` are different eigenvectors on the same ray.

`QuasiState.QuadraticModel` has actual linear and quadratic coefficient
arrays. Nearlinearity is a declared relative L1 bound on an inhabited,
nonzero, invariant regime; failure of additivity is witnessed within it.
The general proposal is separately quantified over every initial vector
whose iterates never vanish, retaining the source's all-direction scope.
Cone occupation is the finite average of actual membership indicators of
`Q^1 x` through `Q^N x`. A cone is a nonzero region invariant under positive
real rescaling; no probability or solid-angle measure is being assumed.

`FiniteValuesForEachConeOn` means that each cone has a finite set of possible
limiting occupation values as initial data vary. The stronger
`UniformFiniteDirectionClassesOn` means that a single finite, inhabited,
ray-invariant partition works for all cones simultaneously. A checked
finite-image argument proves the stronger-to-weaker implication. The
conjectural route does not assert the converse, despite the original's
"in other words" transition.

The planar map `Q(x,y)=(17/16-x/16)*(x,y)` is genuinely quadratic and has a
relative remainder bounded by `1/8` on `0<x<=1, 0<=y<=x`. Every cone has only
zero-or-one occupation limits for all nonvanishing initial orbits, yet the
continuum of unit-segment directions excludes a uniform finite partition.
The public dynamics paradigm nevertheless proves unique evolution. This
map is not an FPU return map and its linear part is not the strictly
positive matrix of the separate Perron analogy. The control rejects an
unqualified quantifier equivalence, not the possibility of quasi-states
for some more restricted class of systems.

Six routes now separate the positive linear comparison from the numerical
evidence. Both nonlinear proposals inherit the explicit conjectural bridge.
The external consumer imports no paper and uses a different triangular
quadratic map; nine new theorems and two public-API uses distinguish unique
evolution, a fixed direction, and a raw-vector limit of zero.

## Remaining source-fidelity work

The numerical hypotheses are not a recovered computation log or a proof of
global integration error. A historical identification of the reported N,
the continuous fixed-end convention, active sector, and numerical energy
normalization is not inferred from the literal displays. The transform
obstructions and conditional Parseval conversion make these obligations
explicit; they do not reconstruct the original computation. Long periods
and the quasi-state proposal now have actual clock, iteration, cone, and
limit semantics. The historical reference-mode and threshold assignments,
an identification of a nonlinear map with the chain's dynamics, the
appropriate class of such maps, and the truth of the nonlinear proposal
remain explicit source-realization or conjectural obligations.
