# Landau 1941 Formalization Target

## Primary Source

L. Landau, *Theory of the Superfluidity of Helium II*, Physical Review
**60** (1941), 356-358.

The original APS PDF and searchable extracted text are archived under
`references/paradigm/condensed-matter/landau-superfluidity-1941/`.

## Target

Parse the paper's distinct logical routes:

1. introduce microscopic density, momentum-density, and velocity operators;
2. derive zero-vorticity conservation under explicit operator-domain inputs,
   while separating state existence, vorticity-domain separation, the extra
   energy-interval inference, and the physical potential-below-vortex premise;
3. state the phonon and roton elementary-excitation spectrum in the
   low-temperature regime with the displayed formulas
   `ε_ph(p) = c p` and `ε_rot(p) = Δ + p²/(2μ)`, and export
   those formulas as a separate checked source-route claim projected from
   the established spectrum;
4. reconstruct the dilute ideal phonon-roton gas using actual energy and
   population functions, derive heat capacities from those energies, and
   retain the comparison with experiment and the distinct printed heat law;
5. specialize the spectrum explicitly to the unexcited absolute-zero state,
   including both actual dispersion equations and the absence of an initial
   phonon-roton population, before calculating the branchwise `ε(p)/p`
   wall-excitation thresholds;
6. derive the phonon threshold `c` and the attained roton minimum `√(2Δ/μ)`
   from the actual dispersion equations, exhibit its minimizing momentum
   `p = μ√(2Δ/μ)`, prove positivity of the selected critical speed, and
   expose the roton minimum as an independently checked source-route claim
   before excluding the selected wall-mediated momentum-transfer and
   dissipation channel;
7. derive equation (3) from actual momentum-current response and radial
   moment identities with per-unit-mass normalization, propagate a
   quantitative roton-statistics error, and then retain the separate
   rotating-vessel inputs and lambda-point endpoint;
8. interpret those fractions as simultaneous normal and superfluid motions,
   not literal particle species;
9. obtain the two-velocity hydrodynamic equations and second-sound prediction
   while retaining omitted normal-viscosity terms and other qualifications.

## Logical Cautions

- The potential-vortex spectral ordering is supposed, not derived.
- The low-temperature spectrum and zero-temperature flow argument are
  different regimes; their specialization must be visible.
- A named critical velocity is not enough: the route must retain the
  branchwise `ε(p)/p` calculation and the formulas `c` and `√(2Δ/μ)`.
- A named elementary spectrum does not supply the displayed phonon and roton
  dispersion equations.
- The dilute-gas heat-capacity calculation precedes but does not itself imply
  the rotating-vessel two-motion interpretation.
- Phonons are Bose excitations. The source leaves roton statistics uncertain
  and uses Boltzmann statistics in a sufficiently dilute regime. The weak
  inequality `kT < Delta` alone does not give a chosen relative accuracy.
- The original quadratic roton minimum is at zero momentum. Its
  three-dimensional classical population includes a `T^(3/2)` prefactor;
  the activation factor alone is not the full population.
- The p. 357 printed phonon heat statement is quartic, as is the p. 358
  energy statement. The derived heat of a quartic energy is cubic. These
  readings remain distinct; no author-approved erratum is asserted.
- Thermal integral evaluations and radial moment identities remain explicit
  mathematical inputs. Fixed-parameter heat derivatives do not establish
  experimental `C_p = C_v` or validity up to the lambda point.
- Excluding selected elementary excitations at a wall does not exclude
  vortices, nucleation, or every possible dissipative mechanism.
- The two-fluid language does not divide helium atoms into two species.
- An elementary spectrum does not by itself yield the statistical or
  hydrodynamic routes.
- The short article promises fuller details later; those details are not
  silently imported.

## Microscopic Operators And Sector Logic

Equation (1), p. 356, is now represented before taking statistical means.
Particle masses, localization operators, and canonical gradients act on one
whole-system wavefunction. The representation input includes differentiability,
square integrability, the actual inner-product integral, multiplication by
position tests, and differentiation on the same configuration space.
Density and symmetrized momentum density use those operators.

The chosen sufficient implementation uses real Schwartz tests and regulated
localization kernels. Local velocity is the symmetrized product of inverse
density and current. Both inverse identities, the delta-kernel limit,
integrability, and the density, current, velocity, and inverse-density-curl
matrix-element limits are explicit mathematical inputs. The inverse density
acts to the left of the curl in equation (2). This is a conditional
interpretation, not a constructed joint representation of Landau's
distributional operators. The short paper does not prove these domains or
limits, and they are not asserted to be necessary for every implementation.

The curl is the actual distributional derivative of that same velocity.
The printed commutators remain exact source-calculation inputs. An explicit
mixed-derivative pairing identity derives density-curl commutation. The
zero-vorticity sector is the joint operator kernel, not the set of states
with zero mean vorticity. Weak limits of sums with a rightmost curl factor
give field invariance. Actual polynomial Hamiltonian limits, a closed
kernel, actual Schrodinger partial-sum limits, and norm preservation then
derive conservation of normalized potential motion.

Conservation does not provide an inhabited kernel, stationary ground states,
or an energy interval. Those spectral obligations are separate. The actual
ground-state certificate uses normalized eigenvectors, pure-sector energy
lower bounds on every normalized state, and a vortex ground state
orthogonal to the potential sector. The whole-liquid energies are not
single-atom energies. The additional source inference from sector existence
and vorticity separation to unequal energies is an explicit open hypothesis.
Only the separate physical ordering premise makes
`Delta=E_vortex-E_potential` positive.

The state domain of the small-vorticity assertion is explicit: all normalized
states, stationary eigenstates, or the union of the two pure motion sectors.
A fixed test normalization is retained. These are alternative mathematical
readings, not a claim that the short source rigorously selects one of them.
Actual superpositions distinguish the readings. The formalization does not
silently turn conservation into a prohibition on all small nonzero quantum
superpositions.

Seven new boundaries supplement the repaired ordering boundary. Actual
Hermitian matrices, normalized states, and exponential evolution show that
conserved, separated pure sectors can have equal ground energies; commuting
operators need not have a normalized zero-curl state; commutation with the
Hamiltonian need not mean zero vorticity; zero mean curl need not mean curl
annihilation; and stationary separation need not exclude weak superpositions.
Further operator controls distinguish symmetrization from a one-sided
quotient and mean velocity from the ratio of mean current to mean density.
These finite systems diagnose individual inferences, not the full
density-velocity algebra of a quantum liquid.

A separate three-state client uses energies `5,5,11` and curl values
`0,0,2`. Seventeen checked theorems establish actual sector minima, a gap
of six, preserved normalized potential states, explicit vorticity scope, and
a nontrivial Schrodinger phase. It consumes the generic paper-local operator
API without reusing production counterexample instances. No new shared
framework is extracted from this single-primary-paper refinement.

## Shared Extraction

Together with Bogoliubov 1947, the zero-temperature flow route earns
`Framework/SubthresholdExcitationStability.lean`.

The adapter exports only a selected elementary-excitation spectrum, the
paper-local phonon-roton pair used by the threshold calculation, a positive
energy-per-momentum threshold for that pair, subthreshold relative motion,
positive moving-frame excitation energy, exclusion of the same selected
excitation-mediated momentum-transfer and dissipation channel, and the scoped
frictionless-motion interpretation. On the Landau side that threshold
relation is no longer opaque or assumed by the wall calculation: the
zero-temperature dispersion equations prove `ε_ph(p)/p = c`, the global
bound `√(2Δ/μ) ≤ ε_rot(p)/p`, its attainment at `p = μ√(2Δ/μ)`, and the
positivity of the selected critical speed. The source map exposes the roton
minimum as a separately certified intermediate consumed by the wall-flow
conclusion.

Together with Feynman 1954, the actual momentum-current derivative earns
`Framework/EquilibriumExcitationResponse.lean`. Both primary-paper proofs
consume its positive physical response, with Landau's mass-current and
Feynman's number-current normalizations kept distinct. See
`docs/framework/equilibrium-excitation-response.md`.

Potential/vortex operator algebra, the original phonon-roton spectrum,
three-dimensional thermal evaluations, radial identities, statistics-error
control, rotating-vessel interpretation, two-fluid densities, hydrodynamic
equations, and second sound remain paper-local.

The Landau context owns the selected description, helium system,
phonon-roton content, elementary spectrum, flow velocity, critical velocity,
and zero-temperature regime, and exposes their unique shared model. That model
retains all fifteen relations used by the selected wall-channel route. A checked
`subthreshold_excitation_model_retains_paper_semantics` theorem certifies
exact paper-local meaning. Applicability consumes that certificate together
with the complete technical inputs. Grounding instead consumes the
certificate, `SelectedPhononRotonSubthresholdSetup`, explicit paper-local
theory use and world representation, and conditional claim-transfer bridges.
That direct setup retains the unexcited absolute-zero spectrum and actual
flow relative to the capillary walls below the selected critical velocity.
It does not consume the positive-threshold, moving-frame, dissipation,
frictionless-interpretation, or established-flow conclusions. Universal
absence of dissipation remains a stronger context-only predicate and is not
part of the selected model.
The direct adapter
`subthreshold_flow_exhibits_nonvacuous_shared_excitation_stability` projects
the completed p. 357 wall-excitation route to the model-native
selected-channel result without adding universal absence of dissipation.
The source-facing
`landau_source_inputs_make_shared_subthreshold_route_applicable` theorem
begins from `QuantumLiquidSetup`, the explicit
`PotentialVortexOrderingAssumption`, `QuantumLiquidSpectrumCalculation`, and
`SubthresholdFlowCalculation`. It executes those stages and constructs the
shared route without accepting `EstablishedSubthresholdFlow` or a terminal
shared stability result. The ordinary structural theorem consumes that route.
The stronger
`phonon_roton_wall_threshold_realizes_source_structural_frictionless_motion_explanation`
also proves `landauSubthresholdExcitationDerivationObtains` for the typed
phenomenological spectrum and wall-threshold derivation. Thus the ordinary
shared endpoint no longer erases Landau's source route. The terminal-flow and
ordinary source adapters remain compatibility paths.

## Acceptance

- Every main route ends in a substantive Lean theorem.
- Every source atom has paper-local semantics.
- Every named route has a semantic realization theorem.
- The spectrum, thermodynamic, absolute-zero flow, rotating-vessel, and
  hydrodynamic calculations remain independent implication-shaped hypotheses.
  Only their result steps apply them to the exact selected predecessor
  outputs.
- Every nonempty-premise result step reconstructs its exact semantic inputs
  from `ClaimsHold`; route certificates establish predecessor availability
  but are not mined for paper-local witnesses.
- Every dependent route theorem consumes the exact transitive
  `routeDependencyIds` bundle computed from the source graph. Only the raw
  `all_routes_are_semantically_realizable` theorem assembles those bundles
  from the eight source-facing inputs and certifies
  `routedArgument.routeIds`; the old exhaustive name is its checked alias.
- The quantum-liquid setup, non-derived potential-vortex ordering, and
  qualified scope remain independent inputs. The exact route graph preserves
  the parallel spectrum-to-thermodynamics and spectrum-to-flow branches before
  the later thermodynamics-to-statistics-to-hydrodynamics chain.
- The ordering assumption, controlled low-temperature approximation,
  interpretive steps, and open scope retain their epistemic classifications.
- The source map keeps excitation thermodynamics separate from the intervening
  absolute-zero wall-flow branch and requires the later rotating-vessel route
  to consume the thermodynamic certificate.
- Exhaustive coverage starts from eight raw setup, ordering, calculation, and
  scope inputs and constructs all seven route certificates in dependency
  order rather than accepting completed routes as assumptions.
- The shared adapter grounds the selected model from an inhabited direct
  spectrum-and-flow setup independently of the threshold and stability
  outputs, then joins grounding to the established result and transfers
  claims through explicit theory/model/world bridges.
- The shared model retains the selected phonon and roton classes as physical
  data rather than treating "selected excitation" as an inert label.
- The paper-local spectrum retains explicit real-valued phonon and roton
  dispersion formulas, and the completed wall route exposes the branchwise
  energy-per-momentum threshold package.
- The spectrum source route exports a separate phonon-roton formula package
  only after recovering the checked established spectrum result; a finite
  readout blocks replacing those branch equations by a spectrum label.
- The phonon dispersion theorem checks that `ε_ph(p) = c p` supplies the
  constant positive-momentum ratio `ε_ph(p)/p = c`; the quadratic roton
  formula supplies its algebraic lower bound and explicit attaining momentum.
- A checked bridge proves that the selected minimum critical speed is below
  both branchwise `ε(p)/p` ratios, so the shared bounded-threshold relation
  is not justified by naming alone.
- The Landau adapter proves the direct model-native nonvacuous selected-channel
  result from the complete absolute-zero wall route.
- The source-facing Landau adapter executes the spectrum and wall-flow
  calculations directly and realizes the structural explanation without a
  terminal paper or shared endpoint.
- The provenance-sensitive adapter additionally establishes Landau's typed
  derivation relation; the framework countermodel proves that a complete
  common route and ordinary explanation cannot reconstruct it.
- Changing any of the shared model's seven selected indices or fifteen route
  relations fails the original context's exact semantics in the framework
  mutation audit.
- Direct framework mutations also show that every selected index and every
  route-used relation can destroy the model-native nonvacuous result.
- Countermodels block the principal invalid implications, including the
  attempt to recover branch threshold formulas from a named critical
  velocity alone. Their finite readouts retain a positive potential-vortex
  interval with a nonzero ordering residual, actual additive energy
  derivatives with a moving vessel but a non-corotating excitation gas, a valid
  two-branch spectrum with a nonzero hydrodynamic momentum residual,
  subthreshold wall stability with nonzero vortex dissipation, a valid
  phonon formula with an incorrect roton formula, and a positive selected
  critical speed with an incorrect `sqrt(2 Delta / mu)` roton threshold.
  No constant proposition, truth table, or assumed countermodel conclusion
  substitutes for these data.
- A framework countermodel has complete selected-model grounding with true
  spectrum and subthreshold motion while the threshold and technical route
  are false; a second model blocks vacuous setup-free calculations.
- Source, policy, build, formal-logic, and axiom audits pass.

## Source-Valued Physical Witnesses

The original 1941 spectrum is `epsilon_rot(p)=Delta+p^2/(2 mu)`, not the
later displaced-roton convention. With `Delta=8`, `mu=4`, and sound speed
`c=3`, the energy minimum is at momentum `0`, but the wall-threshold ratio
`epsilon_rot(p)/p` attains its minimum `2` at momentum `8`. The phonon
threshold is independently `3`; selected flow speed `1` lies below both.
The thermal sample instead uses `k=hbar=rho=g=1` and `T=1/4` with the same
gap, effective mass, and sound speed. Its actual energy functions are
`E_ph=alpha T^4` and `E_rot=N_rot[Delta+(3/2)kT]`, with
`N_rot=A T^(3/2) exp(-Delta/(kT))` and the explicit three-dimensional
phase-space prefactors. Heat is their actual derivative, not an assigned
number. The sample realizes a one-percent statistics-response error budget
and the source's `Delta/k=8-9 K`, `mu=7-8 m_He` ranges.

For `q=exp(-Delta/(kT))`, the gap gives the response-weight error factor
`delta(q)=q(2+q)/(1-q)^2`. Integrability, differentiation, and isotropy for
the quantum comparison yield
`|f_quantum-f_classical| <= delta(q) mu N_rot`. The source route retains the
same bound with its selected tolerance. This controls statistics only, not
interactions, temperature-dependent material parameters, or transition-point
extrapolation.

The source normal fraction is derived from two radial moment identities and
the same current-response calculation:
`rho_n/rho=(4/3) E_ph/c^2+mu N_rot`. Both readouts are per unit mass, and all
functions and coefficients are tied to the same selected liquid and regime.
Neither the desired density formula nor independently assigned heat values
are calculation inputs.

A positive single-level Boltzmann gas has the activation factor but not the
three-dimensional population family. A separate actual Bose mode has
`Delta=8`, `mu=4`, `p=(4,0,0)`, and `T=4`; it satisfies `kT<Delta` but fails
one-percent response accuracy. This is an ideal-model counterexample to the
weak inequality, not physical helium II at 4 K. A full thermal family with
vessel angular velocity `1` and gas angular velocity `0` separately rejects
wall equilibration. Literal quartic heat and quartic energy can both be
recorded, but cannot have the asserted derivative relation on `0<T<U`.

The simultaneous-motion witness computes its currents from densities
`rho_n=1`, `rho_s=3`, specific entropy `s=1/2`, temperature `T=2`, and
velocities `v_n=3`, `v_s=-1`. The mass current is zero, the entropy current is
`6`, and the reversible thermal current is `12`, not `6`. In general,
`q_relative=T(j_S-rho s j/rho)` is heat relative to mass flow; it agrees with
`T j_S` only at zero mass flux. A Galilean boost changes the frame currents
while preserving this relative heat current. Clamping the normal motion to
the aperture frame gives no entropy or thermal flux from pure superflow,
but does not make the relative heat current vanish.

The separate rotating probe computes angular momentum and measured inertia
from the same density coefficients and geometry moment. Its carried inertia
is `3`, below the full value `12`. Rotational response does not imply nonzero
axial counterflow. The absolute-zero and lambda-point fractions use their own
positive total densities, not the selected finite-temperature total density.
All coefficients and current families are matched to the selected liquid and
source regime.

The hydrodynamic coefficients admit kinematic heat-carrying counterflows
inside every positive speed window by choosing
`v_n=B rho_s/(2rho)` and `v_s=-B rho_n/(2rho)`. This does not solve the vessel's
boundary-value problem or infer a finite flow from rotation. The expression
`J_energy_linear=mu j+T j_S` is a reconstructed first-order thermal and
chemical-work decomposition, not a full nonlinear energy flux printed in the
three-page article.

The former assigned-count test is removed. A finite six-direction phonon
gas has `E(p)=(log 3)|p|`, Bose occupation `1/2`, and an actual isotropic mass
response coefficient `3/2`. With total density `100`, unit atom mass, and unit
volume, no subset of one hundred atoms can have this exact mass. The
partition predicate quantifies over every subset and matches both component
masses. Conversely, the integer coefficients `1` and `3` admit an arithmetic
four-atom partition. These diagnostics do not construct microscopic helium,
rule out fluctuating-population descriptions, or derive the author's full
nonliteral interpretation from density arithmetic; that interpretation
remains a separate source input.

The sound readout no longer stores endpoint values or supplied sound speeds.
It selects two mode functions from one temperature family, one specific
Helmholtz free energy, density functions, and explicit squared-speed error
budgets. Entropy, energy, heat, and pressure come from that potential. Actual
derivative witnesses are required, so a totalized `deriv` value at a
nondifferentiable point does not supply a thermodynamic response.

The four longitudinal balances use the same mass current, pressure and
entropy perturbations, and normal-velocity entropy flux. Their equivalence
to actual cosine-profile differential equations requires nonzero wave
number. Eliminating the amplitudes gives the coupled characteristic.
Computed mixing corrections control the approximate speeds and, with a
branch gap, distinguish the two positive modes. Equation (9) is not treated
as exact when these corrections are nonzero. The source does not specify
the held variables in its pressure derivative or heat capacity; the
reconstruction distinguishes isothermal and adiabatic slopes, and
fixed-density and fixed-pressure heats.

Positive common amplitude rescaling preserves all four balances, phase speed,
and computed mixing corrections. The same nonzero waves therefore admit
independent, arbitrarily small density, temperature, and velocity bounds
uniformly in spacetime. Small perturbations do not by themselves justify
neglecting thermal mixing or restoring viscosity without changing the model.

For the fixed-parameter excitation model, `F_ex=-E_ph/3-k T N_rot`,
`s=-d_T F_ex`, and `C_v=d_T(E_ph+E_rot)`. The roton population is proved
smaller than every temperature power at `T->0+`. Thus the same thermal
and normal-response functions give the second-sound estimate `c^2/3`.
Actual mode limits also require a pressure-slope limit and vanishing
computed coupling. The lambda result uses separate superfluid-density,
thermal-prefactor, and coupling control; a finite prefactor limit is a
sufficient condition, not a necessary one. It does not certify extrapolating
the dilute gas to the transition.

The leading-phonon diagnostic `F=4 log(rho)-T^4/64`, `rho=4`, and
`rho_n=T^4/16` has `u_1=2`, `u_2=1` at `T=2`, with actual second-sound
limits `2/sqrt(3)` at zero and zero below the diagnostic `sqrt(8)` endpoint.
Changing the response to `rho_n=T^2/4` retains the complete state and both
speeds at `T=2`, but changes the zero-temperature limit. A coupled potential
gives distinct held-variable coefficients and non-decoupled mode speeds.
A separate potential has `rho_s->0` and `C_v->0` together while its second
sound tends to one. These are local constitutive diagnostics, not fitted
helium data. The value of a totalized speed formula at zero temperature is
not a physical propagating state or a substitute for its one-sided limit.

Normal viscosity is now tested through an actual spatial-curvature term.
The ideal density wave at `T=2`, unit wave number, and unit longitudinal
normal viscosity has momentum residual `1/2` when viscosity is restored.
An independent client constructs its own potential, with density `28`,
normal density `T^4/4`, speeds `3` and `2` at `T=2`, and residual `9/7`
at wave number `2` and viscosity `3`. It reuses no production countermodel
witness. General mode construction, the passage from the original
nonlinear equations to the homogeneous-rest linearization, physical regime
validity, and vessel boundary-value solutions remain explicit calculation
or scope obligations. The certificate has **forty-six physically inhabited
Landau superfluidity boundaries**.
