# Nakano 1956 Formalization Target

## Primary Source

H. Nakano, *A Method of Calculation of Electrical Conductivity*, Progress of
Theoretical Physics 15 (1956), 77-79.

The complete original article and a search-only OCR are archived under:

`references/paradigm/statistical-mechanics/nakano-1956/`

## Required Formal Content

`PhysicsLogic/Papers/Nakano1956.lean` must distinguish:

1. equilibrium and linear-response validity from the conductivity
   calculations;
2. the arbitrary-time electric-field protocol and selected current response;
3. the upper-limit-`t` convolution formula from the pulse-response
   calculation;
4. occurrence, dependence, temporal order, and response-kernel support as
   separate relations, with a nonvacuous retarded response derived from
   past-supported kernel representation and a witness;
5. the equilibrium thermal current-correlation representation of the kernel;
6. the static kernel integral and exact spectral conductivity formula as a
   direct calculation from the certified current response, without an empty
   wrapper setup;
7. the exact formal result from its stated present non-evaluability;
8. the local decomposition into independent subsystems and pair interactions,
   separate from the certified exact static-conductivity result;
9. perturbative interaction treatment from the one-relaxation-time ansatz;
10. kernel decay and approximate conductivity evaluation;
11. the typical-case approximation from the suggested broader application.

## Shared Framework Test

Nakano 1956 and Kubo 1957 must independently realize
`LinearResponseTransportContext`: a retarded linear response, an equilibrium
correlation representation of the response kernel in a declared sector, and
a transport value extracted from the kernel family.
The response bridge must include a checked realization of
`Paradigm.ResponseCausality.RetardedResponseAt`; the adjective "causal" alone
is not accepted as semantics.
Nakano's adapter must separately prove the complete shared
route-applicability proposition before deriving the established transport
result. That established result must retain exact selected semantics, the
inhabited setup, all three calculation facts, and the causal-response,
thermal-kernel, and static-conductivity outputs directly. The three bridges
and exact shared route must be reconstructible rather than stored in the
endpoint.
The arbitrary-time setup must contain an actual member of its selected time
sector, and a named theorem must expose the resulting nonvacuous
response-kernel-transport route.
Nakano must construct a named context-derived calculation model, prove that
it retains all shared indices, relations, value maps, and calculation
predicates, and consume that exact-selection certificate in route
applicability.
`linear_response_transport_model_retains_all_physical_indices` must expose
the selected conductor, equilibrium regime, temperature, arbitrary-time
field protocol, electric field, and selected current directly.
The selected calculation, exact conductivity theory, and represented
equilibrium conductor must be distinct Lean objects. The established result
must realize all eight shared claims: exact selected semantics, setup, all
three calculations, causal response, selected-time-sector kernel
representation, and represented conductivity readout. A named grounded
theorem must transfer that complete family through explicit
theory/model/world bridges. Calculation claims at the world level express
applicability and soundness of Nakano's calculation, not literal calculation
by the conductor. Grounding must use the arbitrary-field response setup rather
than an established response or transport result. It must delegate to the
generic grounding constructor, whose model and world membership premises
require exact selection and the complete shared setup but no route
calculation.

The shared kernel argument is intentionally neutral. Nakano realizes the
time-domain route, while Kubo realizes a selected frequency-domain route.
Hamiltonians, current operators, thermal traces, spectral sums, relaxation
times, conductivity tensors, susceptibilities, and the source-specific
kernel dynamics and normalizations retain their source-specific roles.

The canonical operator-correlation core is now independently shared with
the unsubtracted term in Kubo's equation (3.11b), whose response derivative
is equation (3.9). The selected current products, thermal means, and
kernel values are computed from common Hamiltonian exponentials and traces.
`CanonicalOperatorKernelDomainsAt` supplies a faithful energy representation,
the same physical Hamiltonian and hbar, Hermitian currents, trace domains,
imaginary-time interchange, and summability, not finished equations (2)-(4).
The main route derives their normalized trace and full spectral sum.
The equal-energy coefficient is `beta*exp(-beta*E_m)`, including degenerate
off-diagonal terms, as a consequence of the original imaginary-time integral.
Neither invariant subtraction nor a commutator quotient replaces this full
correlation. Countable discrete bases and finite controls are supported;
generalized continuum states and DC distributional limits are separate.

The regular scalar operations now have a narrower shared implementation:
`RetardedLinearResponse`, independently used by FNS. Equation (1), an actual
nonzero current, and a selected sole past force component give an integrable,
nonzero shared convolution. The full three-component formula is insensitive
to changes only in future fields when the kernels agree. Its integrable
force histories superpose with the same kernels. Equation (5) and
nonzero static conductivity give the shared zero-frequency kernel readout.
Neither result replaces the thermal correlation or spectral-sum inputs.

An ideal pulse is represented by Dirac measure, with an actual derivative
with respect to pulse amplitude. Unequal-time nonzero pulse response derives
retardation; no equal-time contact convention is attributed to the paper.
A regular decaying-channel countermodel distinguishes nonzero impulse area
from a force function nonzero at only one instant. The latter has zero
Lebesgue integral. This is not a constructed microscopic conductor or a
derivation of the later relaxation-time approximation.

## Original interaction sectors, memory kernel, and conductivity

Equations (7)-(9) now remain inside the certified relaxation approximation.
The original mode-selection rule is `E_m=E_n+hbar omega`; the inhabited
source model has `E_0=0`, `E_1=1`, resonant `omega=1`, and a vanishing
off-resonant `omega=2` matrix element. Its equilibrium current variance is
`<j^2>=2`, and its double-commutator memory function is
`f(t)=(2+cos(t))/2`.

The second-order response retains
`phi(t)=2[1-int_0^t(t-tau)f(tau)dtau]`; its separate long-time ansatz is
`phi(t)=2 exp(-t)`. Only the zero-frequency interaction sector contributes
to the printed DC conductivity: collision weight `2` gives `sigma=2/pi`,
while doubling that weight gives `sigma=1/pi`. Doubling temperature changes
the inverse temperature to `1/2`, relaxation amplitude to `1`, and
conductivity to `1/pi` without changing the collision weight.

The fidelity certificate has **twenty-six inhabited Nakano transport
boundaries**. Frequency-resolved interactions do not supply a DC collision
channel, second-order memory does not imply exponential relaxation, and
neither a positive named conductivity nor the exact spectral identity
supplies the source's separate approximate equation (9).

Five new operator-level boundaries use actual matrix Gibbs systems. A
polarization-derived current with `H=diag(0,log 2)`, `hbar=log 2`, and
`P=sigma_x` has `j=sigma_y` and `phi_jj(t)=2*cos(t)/(3*log 2)`.
Its finite-time integral is `2*sin(T)/(3*log 2)`: neither quantity has an
ordinary late-time limit. This does not supply (5)'s ordinary DC domain or
(8)'s assumed relaxation. The separate `H=0`, `A=sigma_x` observable control
has full canonical correlation one, while naive zero division and invariant
subtraction give zero. Its lack of a finite polarization current realization
is proved; a Hermitian matrix alone is not certified as an electric current.

## Acceptance Criteria

- All four deductive routes terminate in substantive Lean theorems.
- Pulse-response identification, operator and analytic domains, the separate
  static-conductivity calculation, and relaxation assumptions are explicit.
  The thermal trace and spectral kernel are derived from the operator data.
- Static conductivity consumes the certified current response directly, and
  the local relaxation setup consumes the certified static result only in its
  downstream calculation.
- The pulse calculation exposes kernel past-support, exact dependence
  representation, and a nonvacuous witness, from which Lean derives retarded
  current response.
- The established shared transport result is output-led and reconstructs
  the shared route and its three bridges, without inferring the stronger
  operator-calculation premises or source provenance from finished outputs.
- `nakano_inputs_realize_equilibrium_transport_derivational_reduction` must
  use the arbitrary-field response, equilibrium current-correlation kernel,
  and static-conductivity calculation directly to realize typed equilibrium,
  driven, and transport-behavior roles. It must not consume the established or
  nonvacuous terminal transport wrapper.
- `nakano_inputs_realize_source_equilibrium_transport_derivational_reduction`
  must additionally retain the typed
  `pulseThermalKernelAndStaticConductivity` source relation; the shared route
  or transport readout alone cannot recover that provenance.
- `nakano_inputs_realize_structural_linear_response_transport_explanation`
  must derive the ordinary explanation directly from the arbitrary-field,
  thermal-kernel, and static-conductivity route, without consuming an
  established endpoint or the derivational-reduction bundle.
- `nakano_source_inputs_realize_source_structural_linear_response_transport_explanation`
  must retain the typed pulse/thermal-kernel source relation and obtain its
  raw shared route through
  `nakano_source_derivation_makes_shared_linear_response_transport_route_applicable`;
  forgetting provenance may recover the ordinary explanation, not conversely.
- The arbitrary-time setup witnesses an inhabited selected time sector, and
  `nakano_routes_exhibit_nonvacuous_shared_linear_response_transport` exposes
  a concrete represented thermal kernel together with the retarded response
  and static-conductivity readout.
- The grounded shared result transfers all eight claims to the exact
  conductivity theory and represented conductor through explicit bridges.
- The grounding theorem is derivable from `ArbitraryFieldResponseSetup`
  without an established current response, conductivity calculation, or
  shared transport result.
- Generic grounding itself requires exact model selection and the complete
  shared setup, and the Nakano proof delegates to that constructor.
- A model lacking the shared equilibrium linear-response setup cannot be
  grounded, while setup-complete grounding still does not supply a response
  calculation or technical route.
- A completed transport calculation does not by itself supply theory/model
  grounding, and declared theory/world claims do not reconstruct the route.
- Exact conductivity and the relaxation-time approximation remain distinct.
- The named-output countermodel retains positive `k`, `T`, `hbar`, inverse
  temperature, partition trace, and nonzero current/static outputs while
  falsifying the printed current convolution and static kernel integral.
- The causal-response countermodel retains an earlier pulse, nonzero field,
  nonzero kernel, and the pulse-convolution equality while falsifying the
  thermal-current-correlation kernel equality.
- The exact-static countermodel retains the positive-time kernel integral,
  positive spectral weight, and the factor `pi hbar/(kT)` while falsifying the
  actual relative long-time exponential-tail condition, despite positive
  amplitude and decay rate.
- Hamiltonian decomposition does not imply perturbative control: the
  countermodel retains two independent subsystem energies, `H0`, nonzero
  pair interaction, and `H = H0 + H'`, while violating an explicit
  small-interaction bound.
- No constant proposition, `Unit` truth table, or assumed proposition pair
  replaces these four value-level non-implications.
- One selected kernel point does not establish a sector-wide relation.
- The broad-material claim remains an author suggestion, not a deduction.
- Every source-map route has exhaustive semantic coverage.
- All source, policy, build, formal-logic, and axiom audits pass.
