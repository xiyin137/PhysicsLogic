# Kolmogorov 1941 Primary Source

A. N. Kolmogorov, "Local structure of turbulence in an incompressible
viscous fluid for very large Reynolds numbers," *Doklady Akademii Nauk
SSSR* **30** (4), starting at p. 299 (1941). The manuscript was submitted
on December 28, 1940.

No author TeX exists. The authoritative archived primary text is the exact
Russian reprint published by *Uspekhi Fizicheskikh Nauk* in 1967. Its first
page states that it reproduces the 1941 *Doklady* paper. The adjacent
publisher-hosted English translation by D. ter Haar is retained as a reading
aid and for transparent English source anchors; it does not replace the
Russian primary text.

## Archived Files

- `kolmogorov-1941-local-structure-russian-reprint.pdf`: six-page exact
  Russian reprint, UFN **93** (1967), 476-481.
- `kolmogorov-1941-local-structure-english-translation.pdf`: authorized
  three-page English translation, *Soviet Physics Uspekhi* **10** (1968),
  734-736.
- `kolmogorov-1941-local-structure-english-translation.txt`: search-only
  extraction from the English PDF. Equations and pagination must be checked
  against the PDFs.

## Publisher Locations

- Russian exact reprint:
  `https://ufn.ru/ufn67/ufn67_11/Russian/r6711h.pdf`
- English translation:
  `https://ufn.ru/ufn68/ufn68_6/ufn686b.pdf`
- Russian reprint DOI: `10.3367/UFNr.0093.196711h.0476`
- English translation DOI: `10.1070/PU1968v010n06ABEH003710`

## Reading Qualifications

- Original p. 477 compares local and Taylor isotropy along two axes: local
  increment laws require time stationarity, while constraining differences
  rather than absolute velocities is a weaker velocity-scope requirement.
  The source does not impose a blanket stronger/weaker ordering.
- Equation (14) has `epsilon = 15 nu a^2`, and equation (17) visibly
  includes `lambda = sqrt(nu/a)`. Equation (18) on p. 480 prints
  `sigma = (1/a) sqrt(nu/epsilon)` without a visible equals sign before
  the square root. A literal-product reading and a possible equality-chain
  interpretation must be kept distinct. The formalization separately checks
  these readings against the gradient relation and unit normalization.
- The p. 478 outer-time text prints `T=U/L`; it is not silently
  replaced by the dimensionally different crossing-time expression `L/U`.
- The English first- and second-similarity statements reverse the direction
  of determination. The Russian statements that the laws are determined by
  the stated physical parameters are authoritative.

These notes do not alter the archived PDFs or the search-only text.

## Explicit Regime and Limit Choices

The p. 477-478 locality restriction continues to apply to the later similarity
argument. Equation (20) therefore applies on admissible local separations,
and the physical laws (23)-(24) are not limits with physical separation
tending to infinity while the outer flow length is held fixed.

The Lean interpretation selects a family with computed `R_n -> infinity`,
`r_n/lambda_n -> infinity`, and `r_n/L_n -> 0`, using actual field moments
and strain dissipation. The original text does not construct this family or
specify numerical thresholds for "large", "small", or "away". These are
explicit formalization choices, not new calculations attributed to the source.

The nontrivial leading two-thirds coefficient is positive but numerically
unspecified. The passage from (23) and (12) to (24) exposes a separate
normalized-derivative asymptotic calculation. A value asymptotic is not by
itself a license to differentiate it. The diagnostic polynomial family is
anisotropic and tests this selected inference, not the entire K41 hypothesis
package or the existence of a turbulent Navier-Stokes flow.

## Full Finite-Point Similarity Interpretation

The original pp. 479-480, equations (15)-(16), transform length, time,
velocity, viscosity, and dissipation together. The Lean model uses actual
finite-point pushforward measures and proves the corresponding transformation
of actual gradients and strain dissipation. Equal normalized parameters plus
the first hypothesis derive complete joint-law agreement; agreement is not a
second supplied hypothesis.

The scoped ensemble catalogue and representative selection are explicit
interpretation choices. Universal laws are optional measures on the union of
supported configurations, not an extrapolation of one bounded reference flow.
Representative independence and consistent marginals are checked. A real
profile's zero totalization outside that domain is not a physical zero-variance
prediction.

Section 5 requires every spatial offset AND every distinct pairwise spatial
difference to be large compared with the viscous length. Equation (21) has
length factor k^3 and time factor k^2, giving velocity factor 1/k, viscosity
factor 1/k^4, and unchanged dissipation. Both compared configurations retain
their local inertial-domain conditions. Exact equalities belong to the
retained ideal description; finite-Reynolds actual/retained correspondence
and the asymptotic calculations remain separate explicit obligations.

The six diagnostic controls use actual finite-ensemble fields or actual
geometry. Their anisotropic fields test the selected non-implications and
do not refute the complete K41 hypothesis package.

## Conditional Versions and Physical Access

The original p. 477 defines the finite-point law at a given base velocity
and keeps every moving sampled point inside G. Definition 1 is pointwise in
base position, time, and velocity. The modern disintegration formulation,
however, fixes a kernel only almost everywhere under the actual base-velocity
distribution. The source supplies no regularity-based choice of version.

The Lean definition remains pointwise. Separate checked results establish
almost-everywhere version agreement, agreement at positive velocity atoms,
and agreement at supported velocities when both versions are weakly continuous
there. Weak continuity means continuity of bounded continuous readouts, not
continuity of every measurable-event probability or of unbounded moments.
Countable probe families have one common full-probability agreement set;
per-probe disintegration alone does not grant that for uncountable families.

Positive measurable finite velocity cells have version-independent normalized
laws computed directly from the actual joint measure. A local physical cell
must keep the moving sampled events inside G almost surely. Openness of G,
finitely many admissible sampled points, and a supported nominal velocity
give a positive admissible neighborhood, not a cell-to-point approximation
estimate. A null cell returns no distribution, not a physical zero measure.

These are explicit formalization qualifications and derived mathematical
facts, not additional results attributed to Kolmogorov. Seven regular-field
controls separate the associated non-implications without claiming turbulent
Navier-Stokes realizations or refuting the full K41 hypothesis package.

## Checksums

```text
866df0ba7dfaae376e936c37cff5d318f5ddebdc6f45974ffd5ed77ef11fe975  kolmogorov-1941-local-structure-russian-reprint.pdf
1cbc8a6a0a810c4cb036fdb7ae50539716ba4de2da69a7594c15466faa68e94c  kolmogorov-1941-local-structure-english-translation.pdf
e1132ab1305d175f8f7c540ceef4d542c9d716582d3088cc78afc17798456325  kolmogorov-1941-local-structure-english-translation.txt
```
