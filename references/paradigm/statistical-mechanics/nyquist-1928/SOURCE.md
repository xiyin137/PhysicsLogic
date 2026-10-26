# Nyquist 1928 Primary Source

H. Nyquist, *Thermal Agitation of Electric Charge in Conductors*, Physical
Review 32 (1928), 110-113.

- DOI: `10.1103/PhysRev.32.110`
- Publisher landing page:
  `https://journals.aps.org/pr/abstract/10.1103/PhysRev.32.110`

## Archived Files

- `nyquist-1928.pdf`: complete four-page publisher PDF of the original
  Physical Review article. Its embedded APS metadata records the original
  title, author, DOI, and journal pagination.

## Checksums

```text
b9b6b7592e93eaa36997a883d3fd3ead6c2b1621b6ab4bdf98e769e89d7e3055  nyquist-1928.pdf
```

No author TeX source is known to exist for this 1928 article. The archived
publisher PDF fixes the source wording, diagrams, equations, and pagination
used by the formalization.

## Thermal Circuit And Source-Fidelity Review

The four original publisher pages, journal pp. 110-113, were reread and
visually inspected on 2026-08-28. The equation-(7)/(8) region on p. 113 was
also enlarged. The original PDF is unchanged; its SHA-256 is
`b9b6b7592e93eaa36997a883d3fd3ead6c2b1621b6ab4bdf98e769e89d7e3055`.

The selective circuit attenuates a frequency band without dissipating its
reflected power. Zero total average power before and after that admitted
modification implies zero net band power. Equal total power alone does not.
The Lean reconstruction uses actual positive-frequency integrals; equal
integrals determine densities only almost everywhere unless a local spectral
representation is supplied.

The loaded, matched line has zero reflection, whereas the subsequently
shorted line has reflection coefficient -1. For positive integers n its
standing frequencies are n*v/(2*l). The finite count is a floor difference,
not exactly 2*l*dnu/v. Nyquist explicitly takes a long line with many modes.
The formalization proves the endpoint error and then takes the long-line
limit. Magnetic and electric quadratures each receive k*T/2, and the two
propagation directions share the trapped energy. The source/line trapping
correspondence remains a physical input; Joule heating derives the factor 4.

Local spectral-density readout is taken after the long-line limit. A
constructed line/bin family proves that reversing these limits changes its
noise density from 1 to 0. This is an explicit mathematical diagnostic of
the source's long-line qualification, not a claim that Nyquist printed an
iterated-limit theorem. The shared OrderedLimits paradigm checks the
noninterchangeability.

Equations (2)-(4) use the real part of the network impedance as dissipation
and keep its imaginary part in the common circuit denominator. Equations
(5)-(6) require modulus-squared transfer admittance, the ordinary-to-angular
Jacobian, and a finite current response. The admitted classical passband is
distinguished from an unfiltered infinite white-noise total.

Literal equation (8) prints `4*R_nu*h*dnu/(exp(h*nu/(k*T))-1)`, without an
additional numerator nu. Substituting equation (7) in the preceding power
argument instead gives `4*R_nu*h*nu*dnu/(exp(h*nu/(k*T))-1)`. These are now
separate Lean readouts and a positive-frequency counterexample distinguishes
them. No author-approved erratum is claimed. The Planck mean-energy
evaluation remains an explicit imported calculation; its spectral-power
substitution is checked, without assuming constancy across a finite band.

The finite-support mode and voltage laws used in diagnostics are explicitly
constructed moment models, not canonical Gibbs distributions or recovered
experimental records. The gas/receiver kinetic-theory calculation remains
the author's expected but unperformed alternative, and the experimental
indistinguishability statement remains a source-scoped assessment rather
than equality of the two mathematical predictions.

## Recovery Verification, 2026-10-25

The publisher PDF was downloaded through an authenticated institutional browser
session from the APS article page at `https://link.aps.org/doi/10.1103/PhysRev.32.110`.
Its SHA-256 exactly matches the repository's original pinned artifact:
`b9b6b7592e93eaa36997a883d3fd3ead6c2b1621b6ab4bdf98e769e89d7e3055`.
The restored file contains 4 PDF pages, covering original journal
pages 110–113, and is 204,215 bytes. The downloaded bytes
were preserved without PDF rewriting. The original source artifact and prior
scientific review records are unchanged by this exact-hash restoration.
