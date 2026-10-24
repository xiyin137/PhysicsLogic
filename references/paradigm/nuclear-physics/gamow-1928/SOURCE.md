# Gamow Alpha-Decay Primary Source

G. Gamow, *Zur Quantentheorie des Atomkernes*, Zeitschrift fur Physik 51,
204-212 (1928), received August 2, 1928.

DOI: `10.1007/BF01343196`

## Archived Files

- `gamow-1928-original.pdf`: the exact nine-page original article, extracted
  from the complete 1928 journal volume.
- `gamow-1928-ocr.txt`: local OCR of that exact article for semantic search.

No author TeX is known for this 1928 paper. The PDF is therefore the
authoritative parsing source.

## Source Location

- Internet Archive journal volume:
  `https://archive.org/details/zeitschrift-fuer-physik-a-atoms-and-nuclei_1928_51`
- Complete volume PDF used for extraction:
  `https://archive.org/download/zeitschrift-fuer-physik-a-atoms-and-nuclei_1928_51/zeitschrift-fuer-physik-a-atoms-and-nuclei_1928_51.pdf`

The archived article was extracted from PDF pages 212-220, corresponding to
journal pages 204-212.

## Checksums

```text
2b4e445210e0ea5301ec2eae2b5f1bf512347a8d8734e96946a4195b8c1c2a56  gamow-1928-original.pdf
3c62c069a01454076f02ece672e5c636c61695585dd05c05e08e9bd3105a3604  gamow-1928-ocr.txt
```

Later tunneling reviews and modern textbook derivations are not substituted
for Gamow's original barrier, damping, radial, and Geiger-Nuttall argument.

## Wave And Radial Readings

The complete scan, including equations, was visually checked. Incidence in
section 2 is from right to left. The coefficient C in equations (2)-(3) is
the right standing-wave amplitude, not a transmitted-wave coefficient.
Equation (4a) combines two quadrature standing solutions into a travelling
wave. The following exponential is the dominant energy-dependent factor,
not the exact transmission probability including its prefactor. The text
before equation (4) explicitly assumes large barrier opacity.

The p. 207 matching line literally prints a cosine on the differentiated
right-hand side. Actual differentiation of the preceding cosine gives a
sine instead. Lean retains actual derivative matching and a separate
literal-reading diagnostic. No author-approved erratum has been established.

Pages 208-209 use a positive time phase and E = E0 + i h lambda/(4 pi).
Probability conservation concerns the finite interval bounded by the two
barriers, not normalization over all space. The small ratio lambda/(E/h)
justifies retaining the old spatial shape at leading order; the exact
complex-energy spatial solution is explicitly not pursued. Selected small
cutoffs and an order-one normalization bound in Lean are calculation inputs,
not numerical accuracy claims supplied by the paper.

Page 210 prints 2 pi in both the amplitude factor and equation (6)'s rate
exponent. Page 211 instead prints 4 pi in the logarithmic comparison, agreeing
with squared-amplitude suppression and equation (5). The two readings have
separate Lean definitions. They are unequal for common positive mass, h,
prefactor, and barrier action. The comparison deduction does not silently
replace equation (6), nor certify that both are one consistent exact law.

The displayed equation-(7) slope has natural-log normalization. A selected
different log base requires dividing the slope by log(base); the same base
is used for the intercept and rate. This is an algebraic normalization
statement, not a claim about every historical use of the notation lg.
The source's sqrt(r'/r2) replacement scale, small energy increment, frozen
reference charge and prefactor, and finite model/Taylor error obligations
remain separate from the imported Coulomb-action derivative calculation.

The centrifugal term is n(n+1)/r^2 with its printed dimensional coefficient.
The author's prior-transition-to-n=0 restriction is retained as an adopted
selection, not derived from a smaller positive rate. A finite centrifugal
barrier control explicitly has stronger suppression and nonzero escape.
The accompanying-gamma claim and the proposed causal mechanism remain
distinct source inputs.

## Calibrated Comparison Refinement

Journal pp. 211-212 were rechecked visually for the reference Coulomb
intercept, positive equation-(7) slope, approximation qualifications, and
comparison with empirical rates. The original files and their checksums
above are unchanged. `LogRateComparison.lean` introduces an explicit
reference-rate calibration and a sufficient strict signal-over-error
condition for deriving actual rate order. These are logical refinements of
the approximation argument, not numerical error bounds certified in the
paper. They are not silently inserted as historical facts into the source
route. The counterexamples test log-rate inference, not nuclear dynamics.

## Statistical Lifetime Representation

The finite interior probability on pp. 208-209 yields the exponential
normalized ratio used in Lean. The shared lifetime-record probability law
is a mathematical representation of that ratio, not global normalization
of the spatial resonance. Applying it to actual experimental records
requires a separate representation premise; no repeated-measurement or
first-exit rule is derived from the one-time wave alone. The normalized
two-state revival control tests precisely that unqualified identification
and is not presented as Gamow's open nuclear-resonance solution.
