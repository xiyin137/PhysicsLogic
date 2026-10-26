# Callen-Welton 1951 Primary Source

H. B. Callen and T. A. Welton, *Irreversibility and Generalized Noise*,
Physical Review 83 (1951), 34-40.

- DOI: `10.1103/PhysRev.83.34`
- Publisher landing page:
  `https://journals.aps.org/pr/abstract/10.1103/PhysRev.83.34`
- APS full-text endpoint:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.83.34/fulltext`

## Archived Files

- `callen-welton-1951.pdf`: complete seven-page publisher PDF of the
  original Physical Review article, obtained from the APS full-text endpoint.

## Checksums

```text
60962680a28fa433bd27b1ac68316b57db36c630339a02b56852f6316f7079c4  callen-welton-1951.pdf
```

No author TeX source is known to exist for this 1951 article. The archived
PDF, rather than later textbook presentations of the fluctuation-dissipation
theorem, fixes the source wording, equations, and pagination used by the
formalization.

## Spectral Review, August 2026

The original pp. 35-37 were checked directly. Equation (2.8) gives the
canonical population ratio. The change of integration variable in section IV
leads to one common transition integral with factors 1-exp(-hbar*omega/kT)
and 1+exp(-hbar*omega/kT) in (4.4)-(4.5). Its density of states and convergence
remain physical representation inputs, not consequences of a finite model.

The printed (4.6) coefficient is pi*omega, not pi*omega/hbar. Equation (4.7)
retains |Z|^2*hbar*omega^2 in the force-noise integrand, including the Q-dot
conversion. Comparing the two produces (4.8)-(4.9). The full fluctuation sum
is not the half-symmetrized convention used in Kubo's later correlation
definition. The archive itself is unchanged.

The fixed-system review checks (2.1)-(2.3) and (3.1) against sections II-IV:
the same unperturbed Hamiltonian H_0 and coordinate Q are used across
frequencies. The energy-basis evolution is exp(iH_0 t/hbar) Q exp(-iH_0 t/hbar).
In (3.1)-(3.3), Q-dot supplies the squared-frequency factor; the conversion
from energy to frequency supplies the separate hbar Jacobian. A finite
undamped transition model is not the source's dense-spectrum calculation.

The band-reconstruction review preserves the energy-density convention in
the common J integral of (4.4)-(4.7). A reference measure per energy gap is
not interchangeable with one per angular frequency: dDelta=hbar*domega.
The new contract reconstructs both ordered state-pair band sums on the
declared window. Their full coordinate sum is twice the symmetrized sum;
neither is alone the force-noise integral, whose Q-dot, impedance, and
Jacobian factors remain separate. The original PDF is unchanged.

The static-sector review rechecked p. 37. Equations (4.6)-(4.9) retain the
positive-frequency resistance, force-noise, and oscillator-energy factors.
The high-temperature or low-frequency comparison in (4.10)-(4.11) does not
establish a complete zero-frequency invariant-sector formula. The new
positive-gap canonical-response corollary is derived with the shared
kernel, not attributed to an imaginary-time argument in this 1951 paper.
A realized finite positive line has nonzero singleton spectral mass and
cannot itself be an ordinary integrable energy-gap density. It therefore
does not realize the original continuous density-of-states and golden-rule
assumptions. The original PDF is unchanged.
## Response, Velocity, And Classical-Control Refinement

The original seven-page publisher article remains the reference, with PDF
SHA-256 `60962680a28fa433bd27b1ac68316b57db36c630339a02b56852f6316f7079c4`.
No new primary artifact or substitute review was introduced. The unrelated
article beginning below the conclusion on journal p. 40 is outside this scope.

Sections II-IV distinguish the rate coefficient pi*V0^2/(2*hbar), absorption
minus emission energy, complex impedance relating force to Q-dot, and the
actual cycle average V0^2*Re(Z)/(2*|Z|^2). Extracting the resistance from that
comparison requires a nonzero drive. The dense-spectrum/golden-rule and
linear-response power correspondence is retained as a physical input, not a
proof of exact finite-amplitude Hamiltonian dynamics.

Equation (3.1) uses (i/hbar)[H0,Q]. The Lean derivative and velocity spectra now
retain that same H0 and Q, the zero energy-diagonal velocity, the omega-squared
factor, and the separate dDelta=hbar*domega Jacobian. The section III input is
the actual velocity spectral sum converted by |Z|^2, not the final FDT formula.
Comparing it with section II derives (4.6)-(4.9).

Equations (4.10)-(4.11) are approximate. The implementation derives the
conservative bound |E-kT| <= hbar*omega/2 and its relative and integrated
versions. These epsilon estimates are a quantitative formal refinement, not
formulas printed by the authors. The response-band small-gap condition is
sufficient, not necessary or optimal. It does not restrict the exact quantum
theorem. A finite mean-square readout needs actual integrability; the radiation
application's infinite zero-point contribution is not silently totalized to a
finite observable.

The finite Gibbs, spectral-bin, and prescribed continuum controls test these
logical boundaries. They are not claimed as microscopic dense-spectrum or
reservoir realizations. The Brownian, radiation, acoustic, and section VIII
coherence interpretation retain their separate calculation and scope inputs.

## Thermal-Probe Converse Diagnostic

The original publisher pages 35-37 were visually re-read on 2026-09-07.
Equation (2.8) assumes Boltzmann weighting; (4.3)-(4.5) use it with the
same transition matrix elements to relate the spectral difference and sum.
Equations (4.6)-(4.9) then give the equilibrium force-noise relation. These
pages do not establish a converse from one accessible probe to a thermal state.

The independent `ThermalProbeCompleteness` consumer constructs two positive,
normalized, stationary four-level density matrices and an actual Hermitian
probe with identical matrix-trace correlations in both. The alternative is
not canonical at any real inverse temperature. The selected line still
satisfies the shared forward FDT; other individually resolved probes distinguish
the states. This is our inference diagnostic, not a result or error attributed
to the authors. Its half-symmetrized Q correlations are not identified with
the paper's full force-noise spectrum, and its discrete lines do not realize
the dense-spectrum golden-rule assumptions. No reference artifact was changed.

The coherence diagnostic re-read the same original pp. 35-37 on 2026-09-08.
The source averages energy eigenstates with the Boltzmann weights of (2.8);
it does not infer an arbitrary density matrix from individually observed
autocorrelations. The extended finite consumer keeps that distinction explicit:
all three separately resolved probes can miss a positive off-diagonal
coherence, while a cross correlation detects it. The positive identification
result uses commutation with the fixed nondegenerate Hamiltonian as well as
normalization and the adjacent population balances. Its explicit unitary
counterexample and completeness condition are independent diagnostics, not
source claims of tomography, relaxation, or a converse FDT. The PDF is unchanged.

The direct-record diagnostic goes beyond that balance-based conditional result:
the calibrated finite probes' zero-time noise and positive-time response decode
their populations. This is an algebraic property of our explicit four-level
model, not a reconstruction of an additional statement in the original paper.
It supplies no empirical error model, microscopic relaxation mechanism, or
continuum force-noise formula. Commutation is a separate condition for full
state identification; the records themselves do not establish it. All source
artifacts and the production forward FDT are unchanged.

The relative-calibration diagnostic visually re-read original pp. 35-36 on
2026-09-08. Equation (2.1) uses +VQ, and (2.15) and (3.1)-(3.5) use the same
Q matrix elements for dissipation and fluctuations; Q-dot carries separate
frequency factors. The finite diagnostic observes A = gQ and perturbs by
+V(t)B with B = hQ. Its coordinate noise and retarded response have gains
g squared and g h respectively. Matched nonzero gains permit a conditional
Gibbs identification without absolute calibration. Independent relative-gain
uncertainty admits a positive stationary counterexample with identical records
in every nonzero channel. This is our inference test, not a converse or a
calibration-error analysis attributed to Callen and Welton. The different
state is excluded only at the declared inverse temperature. The original PDF
and production forward definitions are unchanged; human review is pending.

## Recovery Verification, 2026-10-25

The publisher PDF was downloaded through an authenticated institutional browser
session from the APS article page at `https://link.aps.org/doi/10.1103/PhysRev.83.34`.
Its SHA-256 exactly matches the repository's original pinned artifact:
`60962680a28fa433bd27b1ac68316b57db36c630339a02b56852f6316f7079c4`.
The restored file contains 7 PDF pages, covering original journal
pages 34–40, and is 641,781 bytes. The downloaded bytes
were preserved without PDF rewriting. The original source artifact and prior
scientific review records are unchanged by this exact-hash restoration.
