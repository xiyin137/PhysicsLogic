# Blatt-Jackson 1949 Primary Source

John M. Blatt and J. David Jackson, *On the Interpretation of
Neutron-Proton Scattering Data by the Schwinger Variational Method*,
*Physical Review* **76** (1949), 18-37.

## Archived File

- `blatt-jackson-1949-original.pdf`: original 20-page journal article.

## Source Location

- DOI: `https://doi.org/10.1103/PhysRev.76.18`
- APS article record:
  `https://journals.aps.org/pr/abstract/10.1103/PhysRev.76.18`
- APS version-of-record full-text service:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.76.18/fulltext`

The file was retrieved from the American Physical Society full-text service
on June 8, 2026. No author TeX source is available for this 1949 article.

## Checksum

```text
e6f6c128e2ff13024ee52ba6bf5d5080684b0f90a8dd267cb393d3bc8660b940  blatt-jackson-1949-original.pdf
```

The archived journal PDF is the semantic parsing source. Bethe's companion
paper, later effective-field-theory treatments, reviews, and textbooks are
not substituted for Blatt and Jackson's variational derivation, numerical
analysis, or qualifications.

## Low-Energy Expansion Reading

The original pp. 18-22 were reread, with pp. 19 and 22 visually checked.
Equation (1.3) retains the full expansion; (1.4) is the shape-independent
approximation. The stationary functional is not generally an upper or
lower bound. The normalized interaction-region wave error of order `k^2`
gives a phase error of order `k^4`, retaining the first two coefficients.
The formalization expresses this with explicit uniform norm and overlap
controls, not as a claim that the original supplies these bounds for every
short-range operator.

The shared error/limit component now captures this output jointly with
Bethe's independently derived radial result. Blatt-Jackson's integral
functional, normalization, and trial expansion remain paper-local. The
first two coefficients are actual limits, not evaluation of a quotient at
zero momentum. Their uniqueness does not determine the full phase law or
well shape. The source permits broader operator interactions; it is not
universally restricted to a local multiplicative potential. The archived
PDF is unchanged, and no new download is claimed.

## Bound-State Reading

The original printed pp. 26-27 were reread and visually inspected. In (5.1),
u(r) is asymptotic to exp(-i*k*r)-S*exp(i*k*r). Continuing to k=-i*gamma,
gamma>0, makes the first component decay and the second grow. The absence
of the growing component gives the lower-half-plane S zero in (5.2), not
an upper-half-plane S pole value. The full selected wave is nonzero, regular
at the origin, and decaying; the exterior comparison is not its interior.

The representation S=(cot(delta)+i)/(cot(delta)-i) must retain a nonzero
denominator before a zero of S implies cot(delta)=-i. This matters in Lean,
where a quotient with zero denominator has a totalized value of zero.
These exact radial and representation steps precede the continued
effective-range approximation in (5.3). A retained shape remainder changes
both the binding relation and the range inferred from it.

On p. 27 the authors explicitly reject an exact solution of the approximate
quadratic and instead iterate it through (5.5); the omitted r0^3*k^4 phase
term prevents determination of the next binding coefficient. Positive roots
of the truncated quadratic are not thereby physical bound states. The
source's singlet "virtual level" energy is the positive parameter
hbar^2*gamma'^2/(2*m), with gamma'<0. That historical convention is not
silently replaced by a modern negative analytic pole-energy convention.
The tensor-force omission and empirical extraction remain separate inputs.

## Literal Table V Reading

The original printed p. 37 was visually reviewed for all twelve interpolation
formulas, the three strict intervals, and the stated 0.02 percent accuracy.
The coordinates are inverse scattering length times effective range,
inverse scattering length times intrinsic range, and binding momentum times
intrinsic range. The main route now evaluates the literal approximations at
one selected physical parameter tuple and compares all three with the same
positive depth. Accuracy remains a supplied numerical input. The ellipses
in part III are not replaced by an assertion that the physical depth is
exactly polynomial.

The literal Yukawa part-I ratio at x=9/25 has numerator 2749/6250000 and
denominator -12617/1562500, hence value -2749/50468. This point is strictly
inside the printed interval and the denominator is nonzero. It cannot
approximate a positive depth to the quoted accuracy. Lean therefore rejects
an unrestricted uniform positive-depth reading of the interval report.
This is a literal-formula diagnostic, not an author-approved erratum or a
claim that this input is realized by a physical Yukawa well. No coefficient
or interval is silently repaired. The actual application remains conditional
on accuracy at its selected physical inputs; the universal reported-interval
reading is formalized separately. The original PDF is unchanged.
