# Kadanoff 1966 Primary Source

Leo P. Kadanoff, *Scaling Laws for Ising Models Near Tc*, Physics Physique
Fizika 2 (1966), 263-272.

- DOI: `10.1103/PhysicsPhysiqueFizika.2.263`
- Local PDF: `kadanoff-1966.pdf`
- Downloaded from the APS archival full-text endpoint:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysicsPhysiqueFizika.2.263/fulltext`
- SHA-256:
  `8c06edc4ba18a444a6c4a5ff1aea6adc0ce89c78b1a91dcbc231e8fa3d80eb9f`

The local file is the original ten-page journal article. No author TeX source
is known to be available.

## Projection and Model-Closure Review

The original pp. 264-265 were reread for the actual-law refinement. The
two-valued cell representation and nearest-neighbor model closure are
separate assumptions. The regularity of the effective coupling is further
qualified. An exact marginal law does not by itself establish these model
assumptions or equation (11)'s microscopic-spin replacement. The independent
finite-star diagnostic in the consumer suite is not a calculation claimed
in this original paper.

## Correlation Window and Printed-Power Review

The original pp. 264-265 and 268-269 were reread on 2026-08-22, with the
displayed formulas visually checked against the archived PDF. The cell
length is large microscopically and small compared with the coherence
length; equation (11) applies at distances much larger than the cell.
Original and transformed temperature and field parameters must stay near
criticality. Equation (27) rewrites that correlation comparison and inherits
its scope. Declared numerical tolerances in the Lean working window are not
numbers or error estimates supplied by the author.

Page 269, equation (30), visibly prints `xi = |h|^(-(s-psi))`, not the
reciprocal exponent. This is not an OCR correction. The Lean source keeps
that literal assertion and separately tests it against the conditional
covariance `xi(0,h) = L*xi(0,h*L^(s-psi))`. For nonzero amplitude, nonzero
field, a block factor greater than one, and positive field weight, a
covariant power must have exponent `-1/(s-psi)`; the printed power is
compatible only at field weight one. This is a compatibility inference,
not an attribution of a corrected formula or a claim about the cause of
the printed discrepancy.

The final relation (32) uses (26) and the critical correlation comparison
(31), with the zero-field length interpretation (29); it does not need
(30). The derived correlation bundle therefore keeps (27)-(29) and (31).
The literal printed collection remains separately represented. Covariance
requires its own physical length interpretation and continuation premise;
the code does not derive it from the above-critical equation (27) alone.

The two explicit positive length profiles and the field-window failure test
are conditional source-logic diagnostics, not constructed microscopic Ising
measures. The selected-point correlation theorem separately combines (4),
(9), (11), (13), and (17), retaining actual parameter and observable
coordinate agreements.

## Connected-Length and Composition Refinement

Rechecked journal p. 264 and pp. 268-269: the source describes a correlation
range and scales the raw spin product, but does not specify a logarithmic
exponential-decay convention. The optional finite-length interpretation in
Lean therefore explicitly uses `C(r)=g(r)-m^2`, eventual nonzero activity, and
`lim -log|C(r)|/r = 1/xi` with `xi>0`. Raw and mean-square reexpression
plus this interpretation at both parameter points derive length covariance.
The critical-isotherm tail remains an additional input, not a consequence
of the above-critical equation (27). This does not amend the printed (30).

Successive cell comparisons use the actual intermediate transformed
temperature, field, and distance window. Quantitative residual budgets are
conditional inputs to the shared composition theorem; the original source
is not claimed to supply them. The new raw/connected and absolute-tail
profiles are diagnostic functions, not microscopic critical measures.

## Approximation-Control Qualification

The new logarithmic subexponential criterion is a conditional refinement of
the explicitly selected exponential-length convention, not an additional
claim attributed to the original paper. Relative connected-tail error below
one and algebraic prefactors preserve that convention's finite decay rate.
Relative error in a plateau-bearing raw correlation does not. The scalar
ordered-state profiles used to show this have mean 1/2 and tunable variance;
they are not advertised as normalized microscopic unit-spin correlators.
The original paper still does not supply the numerical remainder bounds or
the critical-isotherm continuation needed to apply these sufficient criteria.

## Elimination and Closure Inspection

Reread pp. 263-266 and visually checked p. 265 on 2026-09-06. The text
explicitly separates a two-valued cell representation from the nearest-neighbor
interaction closure in (7); effective-coupling regularity has a further
confidence qualification. Equations (8)-(11) then use that model, with original
and transformed near-critical parameters and a long-distance spin replacement.
An exact marginal law alone supplies none of those physical model assumptions.

The coarse-graining review therefore labels its finite Ising star and
one-dimensional transition chain as independent diagnostics. The nonzero
four-spin coefficient tests exact pairwise-family closure; it does not assess
the accuracy of the source's near-critical approximation. A separate atomic decoder
obstruction concerns recovery of a discarded spin, not its conditional
probability distribution. The finite-temperature star has positive mass on
both conflicting microscopic states; a Dirac control separates null-state
pointwise disagreement from almost-sure information loss. Neither model
realizes the source's thermodynamic critical regime or supplies an error bound.
