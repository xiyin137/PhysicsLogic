# Kubo 1957 Primary Source

Ryogo Kubo, *Statistical-Mechanical Theory of Irreversible Processes. I.
General Theory and Simple Applications to Magnetic and Conduction Problems*,
Journal of the Physical Society of Japan 12 (1957), 570-586.

- DOI: `10.1143/JPSJ.12.570`
- Original article PDF:
  `https://courses.physics.ucsd.edu/2020/Fall/physics210b/Kubo_Linear%20Response%20Theory.pdf`
- Publisher landing page:
  `https://journals.jps.jp/doi/10.1143/JPSJ.12.570`

## Archived Files

- `kubo-1957.pdf`: complete 17-page scan of the original journal article,
  obtained from the University of California San Diego course archive.
- `kubo-1957-ocr.txt`: local OCR produced from the archived scan to support
  source search. The PDF, not the OCR, fixes the authoritative wording,
  equations, and pagination.

## Checksums

```text
98a0e757adae35b489269c279dd026eddfcabc922a0360af35d0a1eeaec60af8  kubo-1957.pdf
bf7bfe56ef78ccbc539bda7c21878e8c3833968f5816f2a3bd2bddd6a8762ecc  kubo-1957-ocr.txt
```

No author TeX source is known to exist for this 1957 article. The OCR was
generated locally from 300-dpi page images with Tesseract page segmentation
mode 3 and is retained only as a reading aid.

## Spectral Review, August 2026

The original pp. 578-579 were inspected visually. Equation (4.4) uses the
half-symmetrized operator product. Equation (4.5) subtracts invariant operator
parts; the mean-centering condition displayed in (4.6) alone is weaker.
Equal-energy blocks, not merely the diagonal of a chosen degenerate basis,
are relevant. A scalar continuation of the oscillator factor at zero
frequency is not a derivation of the invariant spectral contribution.

Equation (4.7), the calculation immediately above (4.14), and (4.15) use a
negative Fourier exponent. The last integral printed in (4.14) instead has a
positive exponent. The formalization distinguishes the literal mixed-sign
reading from the consistent negative-sign spectral reconstruction; it does
not declare an author-intended correction. The discrete spectral-series and
alternative decay/analytic-strip arguments remain separately scoped source
methods. A finite line-spectrum control is not an ordinary integrable
Fourier transform of an undamped system. The archive and OCR are unchanged.

The fixed-system review also checks sections 2-3 and the double-series
argument on p. 579. One Hamiltonian, canonical state, and observable pair
underlie the frequency family. In an energy representation,
A_ij(t)=exp(i(E_i-E_j)t/hbar) A_ij; the ordered product A_ij B_ji(t)
has the positive time phase for Delta=E_j-E_i. The negative Fourier kernel
in (4.7) selects Delta=hbar*omega. Subtracting invariant blocks leaves
nonzero-gap coefficients unchanged, but does not prove a full static or
singular spectral relation. Section 3 explicitly distinguishes undamped
discrete oscillations from continuous spectral and convergence prescriptions.

The band-reconstruction review follows the double state sum on p. 579 and
the Fourier convention (4.7). Both ordered spectral weights must be
reconstructed on each measurable sub-band; local detailed balance does not
fix multiplicities. The Theorem 3 oscillator factor varies with the gap and
stays inside a band integral. For an ordinary density the reference is
angular-frequency volume; a discrete line measure is a distinct reading.
No zero-frequency or ordinary-Fourier-existence claim follows from the band
algebra alone. The original PDF and OCR are unchanged.

## Static And Invariant-Sector Review, August 2026

The original pp. 576-577 were inspected visually. Equation (3.11b) subtracts
beta times the invariant correlation from the full imaginary-time canonical
integral; this subtraction is not part of that integral's kernel. The
kernel at zero internal gap is beta, not the totalized quotient zero.
Equation (3.12) distinguishes a long-time limit, when it exists, from its
time-average reading; undamped lines require the separately stated
convergence prescription.

Equations (3.15)-(3.16) have a common full canonical integral but subtract
different terms: beta times the invariant correlation versus beta times
the mean product. Equation (3.17) states the exact factorization condition
for equality. The p. 577 discussion of ideal magnetic isolation and large
heat capacity distinguishes exact identities from practical approximations
and physical expectations. Equation (3.25) additionally involves the
relevant correlation's ergodic condition. A large finite bath alone is not
an exact equality theorem.

The zero external frequency in static admittance is not evaluation at a
zero internal transition gap. Invariant-subtracted static response retains
the integral over nonzero internal gaps. An atomic finite spectrum is a
measure, not an ordinary integrable density against frequency or energy
volume; this leaves regulated and continuum interpretations separate.
The original PDF and OCR are unchanged.

## Retarded Density And Observation Review, August 2026

The original journal pp. 572-574 were inspected visually. Equations
(2.5)-(2.6) concern the first-order classical density equation and retarded
solution. Conserved phase volume moves the natural evolution onto the
observable before (2.8)-(2.10), all on p. 572. The Poisson convention is
`{A,B}=sum(A_q B_p-A_p B_q)`, and the perturbation is `H'=-A F(t)`.
The response coefficient has the minus sign `-integral {A,f} B(t)`.
Reversing the density-bracket slots is antisymmetry; moving the bracket
onto the observable in (2.24a) additionally needs its boundary conditions.

Equations (2.11)-(2.19) use a stationary density with `[H,rho]=0`, not
necessarily a Gibbs density. With `U(t)=exp(-i H t/hbar)`, the observable is
`B(t)=U(-t) B U(t)` and the quantum response is
`-Tr([A,rho] B(t))/(i hbar)`. Admissible trace cyclicity moves the density
evolution to the observable; the further rearrangement (2.24b) has its own
trace-domain requirement. Normalization and reality are physical density
and observable requirements. The added classical zero-net-source and joint
integrability conditions are explicit sufficient analytic domains for the
Lean normalization and Fubini deductions, not a claim that the paper proves
all required boundary estimates.
The Lean natural-motion interface uses a unitary group and a weak generator
equation against separating admitted evolution probes. Their domains are
distinct from density-normalization tests. The Hamiltonian of a specified
propagator is fixed by these probes; existence or uniqueness of a general
unbounded propagator given its Hamiltonian is not proved.

The harmonic calculation (2.20)-(2.23) keeps the convergence factor and the
negative Fourier sign. A finite Abel limit requires additional convergence;
the time-domain theorem alone does not imply it at a resonance. Complex
force notation is reconstructed from two real force responses. A fixed-time
switching limit is not a uniform-in-time limit or an exact finite-amplitude
solution. The full Liouville generator retains the omitted quadratic term.

The p. 574 discussion distinguishes fresh preparations for ensemble means
from following one observed system. Negligible macroscopic measurement
disturbance is a separate, unproved identification; optical readout needs
further treatment. The formal higher-order construction does not establish
convergence or a finite-error estimate. The finite matrix diagnostics in
Lean illustrate these logical boundaries and are not attributed to Kubo as
examples from the article. No source artifact or checksum was changed.

## Operator And Energy-Series Review, August 2026

The original journal pp. 573 and 575-579 were inspected visually. Section 3,
unlike section 2, imposes the canonical state. Its energy-diagonal calculation
in (3.6)-(3.9) uses the same Hamiltonian and observables as the response
calculation. Equations (3.11)-(3.12), followed by (4.5), remove invariant
energy blocks, not just scalar means or entries diagonal in a chosen basis.
On p. 579 the author explicitly offers the double series over energy states
as one derivation; the alternative contour argument has separate analytic
and large-time decay requirements.

The Lean reconstruction now specifies ordinary energy-state coefficients
with counting measure, identity and adjoint rules, and injectivity. Actual
left/right Hamiltonian, Gibbs-density, and propagator actions and admitted
double-sum trace products derive the operator spectral kernel. No final
response equality is supplied as a coefficient-representation input.
The main correlation deductions retain that result. The negative derivative
of the full imaginary-time canonical correlation follows after a separate
scalar derivative-integral interchange, proved outright for finite matrices.
General continuum eigenvectors, operator-domain existence, and the contour
argument are not thereby established.

Four new diagnostic boundaries test the separation of trace domains, the
need for separating evolution probes, the actual selected Hamiltonian, and
the normalization of coefficient maps. Their finite matrices and infinite
diagonal series are independently constructed models, not examples claimed
to appear in Kubo. The original PDF and OCR checksums remain unchanged.

## Force-Removal And Relaxation Review, August 2026

The original scanned journal p. 575 was reinspected for (3.1)-(3.5), together
with the archived section-3 text and the previously inspected pp. 576-577.
The ordinary limit in (3.1) is conditional on its existence; (3.2) uses a
positive convergence factor. Equation (3.3) integrates a force applied in
the remote past and removed at zero, and (3.4) defines its Abel relaxation
tail. The canonical Gibbs state is imposed only after the general response
and Theorem-2 discussion. Equations (3.11)-(3.12) subtract full invariant
energy blocks. The perturbed-Gibbs derivative in (3.16) is a separate
isothermal preparation, not a consequence of isolated adiabatic driving.

The reconstruction retains the actual positive-rate source integral, the
`exp(epsilon*t)` fixed-time factor, both integration-by-parts versions of
(3.5), their weighted boundaries, and the invariant Abel average. It derives
the finite relaxation transform at nonzero probe frequency. At zero probe
frequency the response follows directly from the tail at the origin, without
requiring a finite half-line integral of the relaxation function. The source's
unregulated reading still needs its convergence or averaging interpretation.

Finite matrix realizations verify the Duhamel density integral, preparation,
post-cutoff weak equation, and fixed-time density readout. An oscillating
canonical model proves that an Abel tail does not imply ordinary settling;
a degenerate model distinguishes the full canonical correlation from its
invariant-subtracted relaxation and computes different isolated/isothermal
susceptibilities. These are added diagnostic models, not examples credited
to Kubo. The original PDF and search-only OCR have not been modified.

## Independent Canonical Trace Reuse

The full imaginary-time correlation, the first term in (3.11b) before the
invariant subtraction, is now independently tested against Nakano's original
(2)-(4). The shared finite realization uses the same Hamiltonian, Gibbs
density, and real-time propagator as the existing Kubo density model.
Its actual imaginary-time trace yields the canonical time function and the
negative response derivative in (3.9). The p. 576 scan was rechecked: (3.6)
is the preceding commutator identity, not the full correlation. Only this
common correlation machinery is
shared; the force-removal relaxation and electrical-current kernel retain
their different roles. The original PDF and OCR hashes remain unchanged.
