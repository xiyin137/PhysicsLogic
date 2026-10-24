# Quantized Brane RR-Flux Charge

`PhysicsLogic.Framework.QuantizedBraneRRFluxCharge` is the narrow shared
technical boundary independently realized by Polchinski 1995 and Maldacena
1997. It does not define D-branes or Ramond-Ramond fields in general.

## Shared Semantics

The proof-free model retains:

- one selected brane source, RR field strength, linking cycle, integer charge
  unit, and regime;
- a functional integer charge-assignment context and its paper-local charge
  map;
- source admissibility, RR sourcing, linking-cycle, and flux-quantization
  relations.

`QuantizedBraneRRFluxChargeRouteApplicableAt` separately requires an inhabited
brane/field/cycle setup, an established functional charge assignment, and a
calculation identifying the assigned integer with the quantized flux unit.
The output-led `EstablishedQuantizedBraneRRFluxChargeAt` retains the setup,
quantized flux, exact integer value, and occupied charge sector. It does not
retain the implication-valued calculation contract.

## Independent Derivations

Polchinski's source route constructs an admissible electric-magnetic D-brane
pair, obtains the RR source coupling from the mixed Ramond boundary state,
normalizes it by open/closed annulus factorization, applies Hodge duality and
Dirac-string invisibility, and proves that the pairing quantum is exactly one.
The shared carrier is the pair because the paper fixes the product and Dirac
quantum while explicitly leaving an individual normalization comparison
unresolved.

Maldacena's route starts from the charged D3 supergravity solution. It retains
the nonzero self-dual five-form, flux through the linking five-sphere, flux
quantization, and the equality of the selected flux units with the stack rank
`N`. It does not consume the later decoupling or AdS/CFT conclusions.

These derivations inhabit distinct paper-local types and relations. A generic
established flux charge, or even its ordinary structural explanation, cannot
reconstruct either derivation.

## Checked Boundaries

- Functional charge assignment and an admissible brane setup do not supply
  flux quantization.
- Quantized flux without an admissible source does not establish a brane
  charge.
- A completed route and ordinary explanation can coexist with a false source
  relation, so no source-sensitive explanation follows.
- Theory/model/world grounding is separate from the technical route and is
  realized independently by both papers.

The component intentionally excludes boundary-state algebra, annulus
evaluation, theta-function asymptotics, generalized Dirac quantization,
supergravity field equations, harmonic-function calculations, D3 decoupling,
and holographic duality.
