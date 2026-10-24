# Bethe 1949 Primary Source

H. A. Bethe, *Theory of the Effective Range in Nuclear Scattering*,
*Physical Review* **76** (1949), 38-50.

## Archived File

- `bethe-effective-range-1949-original.pdf`: original 13-page journal
  article.

## Source Location

- DOI: `https://doi.org/10.1103/PhysRev.76.38`
- APS article record:
  `https://journals.aps.org/pr/abstract/10.1103/PhysRev.76.38`
- APS version-of-record full-text service:
  `https://harvest.aps.org/v2/journals/articles/10.1103/PhysRev.76.38/fulltext`

The file was retrieved from the American Physical Society full-text service
on June 8, 2026. No author TeX source is available for this 1949 article.

## Checksum

```text
4c5ddd9f4cb1ee19542401ac98215e6da2a060a63705ff0268e89f347089424b  bethe-effective-range-1949-original.pdf
```

The archived journal PDF is the semantic parsing source. Later effective
field theory treatments, reviews, and textbook presentations are not
substituted for Bethe's derivation or its original epistemic qualifications.

## Neutral Radial And Approximation Reading

Original pp. 39-40 were reread and visually checked for equations (5)-(16).
The reduced regular wave has u(0)=0; the normalized comparison has psi(0)=1
and the actual origin derivative k cot(delta). The two finite-radius
Wronskian identities (6) and (8) precede subtraction and the boundary limit
used in (9)-(10). The formalization retains actual overlap integrability and
that boundary limit, including when a short-range tail is not compactly
supported. Its integral radial equation permits finite potential steps.

Equation (13) defines the energy-dependent range by the actual overlap;
equation (14) contains both an approximate replacement and an exact
zero-energy definition. They are now separated. A sufficient quantitative
reconstruction bounds the integral of the absolute replacement integrand,
then derives the range and phase errors. Bethe does not provide the selected
numerical tolerance used by this reconstruction. A uniform quadratic range
estimate is an additional rate condition for quartic phase accuracy, not a
consequence of continuity alone.

The unmatched free waves, scalar remainder controls, and independent elastic
unitary amplitude are formal diagnostics, not additional results attributed
to the original or fixed-potential nuclear-scattering realizations. The
existing higher-order potential calculations and empirical interpretations
remain explicit obligations. The archived original PDF is unchanged.

The shared expansion refinement retains this source order with one fixed
potential and zero-energy reference across the positive-momentum family.
Uniform interior integral control derives the fourth-order phase bound;
actual limiting coefficients and their uniqueness follow from that bound.
These common error semantics are independently needed by Blatt-Jackson's
different variational derivation. Neither first-two-coefficient agreement
nor the shared result supplies a potential reconstruction, empirical
tolerance, or negative-energy continuation. No new original-source
download or source equation is claimed by this extraction.

## Bound-State Reading

The original printed pp. 39-40 were reread for the radial bound-state route.
The regular reduced radial solution u has u(0)=0. The normalized comparison
wave in equation (15) is instead psi_g(r)=exp(-gamma*r), gamma>0, so
psi_g(0)=1 and psi_g'(0)=-gamma. It is an asymptotic comparison, not the
regular interior solution. Substituting its derivative and k^2=-gamma^2
into the exact equations-(10)-(11) comparison identity derives the first
equality in (19), alpha=gamma-gamma^2*rho(0,-epsilon)/2.

Replacing that bound-energy overlap range by r0 is a separate approximation.
The resulting binding residual is gamma^2*(rho-r0)/2; an exact equation-(19)
comparison does not make this residual vanish. Control of the scattering
law at positive energy does not itself control the bound-energy replacement.
The source's nearby comparison of range definitions also distinguishes
Schwinger's bound-energy range from the zero-energy effective range. No
completed tensor-force treatment or exact nuclear-potential reconstruction
is inferred.

## Charged Scattering Reading

The original printed pp. 43-45 were reread and visually checked for
equations (37)-(52). The two-proton radius is D=2*hbar^2/(M*e^2), with
reduced mass M/2. The actual and comparison radial functions solve the
nuclear-plus-Coulomb and pure-Coulomb equations, respectively. Positive-radius
integral equations permit finite nuclear-potential steps without assigning a
finite comparison derivative at the singular origin.

Equation (42) uses the actual regular/irregular combination
phi=C0*(G+F*cot(delta)). The normalized basis and matching inputs now derive
its unit origin limit and the relative phase in both comparison and physical
scattering waves. The common far-field phase offset is an explicit basis
input. In particular, the printed Gamma-phase convention in (40) is not
silently replaced by a modern convention or independently derived here.

The function g in (47a) is retained as its actual convergent series and
logarithm. The plotted f in (51) is dimensionless; f/D, not f, is the reduced
phase expression g/D+C0^2*k*cot(delta). The leading comparison derivatives
diverge logarithmically at the origin. Same-radius differences cancel their
common logarithm before taking the limit. The finite-radius integration and
boundary-limit calculation remains an explicit analytical input.

Equation (52) makes two different approximations. The first replaces the
charged finite-energy overlap by the charged zero-energy overlap. The second
removes Coulomb distortion while retaining the same nuclear potential.
Separate L1 controls give separate range errors and an additive combined
phase budget. Their numerical tolerances are sufficient reconstructions,
not estimates reported by Bethe. These unweighted controls do not establish
the logarithmically weighted section-VII charge-comparison calculation.

The threshold route retains k=1/(D*eta), scattering realizations with the
same nuclear potential, and an explicit finite-intercept/noncancellation
condition alongside the imported large-eta g limit. Those conditions imply
vanishing isolated nuclear partial-wave strength. Penetration suppression
alone does not: a separately specified resonant phase family supplies a
checked counterexample. That family is not asserted to arise from one fixed
nuclear potential, and the conclusion is not a vanishing total charged
cross section. The finite-energy empirical fit is independent of this route.

The new leading-expression, scalar-error, and resonant-phase diagnostics
test only their stated inference boundaries. An independent public-API
client constructs unitary Coulomb-relative on-shell amplitudes and propagates
the dimensionless plot error through the Coulomb scale and amplitude
denominators. It neither imports this paper's controls nor reconstructs a
nuclear potential. The original PDF and checksum are unchanged.

## Weighted Charge Comparison Reading

The original printed pp. 47-49 were visually checked for equations (55)-(72),
with the interpretation on pp. 49-50. Equations (57) and (57a) use different
lower endpoints: zero for the actual regular waves and strictly positive r1
for the Coulomb comparison. Weighted integrability and the actual boundary
limit are necessary before (58) gives the logarithmic-derivative equality
in (59). The neutral exterior in (60) fixes the exact inverse readout
`alpha_P=-phi'/(phi-r*phi')`.

Equations (56a-b) and (61) are approximations, not identical rational
expressions. Their explicit algebraic remainder and separate radius, fit,
and wave errors are retained. Coefficients depend on logarithmic radius, so
a displayed radius-squared factor is not itself a uniform quadratic error
bound. The model-specific finite-radius series has a retained remainder;
intrinsic range is not silently identified with finite-length effective range.

Equation (72) literally prints `1+alpha*r-exp(-beta*r)`, while (60) prints
`1-alpha*r`. Global matching of these formulas requires a sign
reparameterization; this is a checked obligation, not an author-approved
erratum. Restricted-domain trial accuracy would be a separate claim.

The reported inverse-length coordinates are -0.585 and -0.517 before the
finite-length correction, -0.582 and -0.529 afterward, and -0.421 for the
neutron singlet, in units of 10^12 inverse centimeters. The stated expectation
for other exponential/Gaussian potentials belongs to the uncorrected
bracket. It is not silently tightened to the corrected bracket.

The cited 1.5-3 percent potential-depth comparison remains a separate input
under common range and shape. A small inverse-length response does not
establish a pointwise potential norm by itself. Lack of experimental proof
of common range/shape is not a physical proof that they differ. The rigorous
error budgets in the Lean reconstruction are sufficient conditional inputs,
not new empirical results attributed to the paper. The PDF is unchanged.

## Finite Empirical Fit Reading

The original pp. 39 and 45-47 were checked for equations (4), (51), (53),
Table I, and Figures 3-4. Equation (4) and the conversion repeated as (53b)
use laboratory energy, E=2*hbar^2*k^2/M, with nucleon mass M. The slope of
dimensionless f is therefore D*M*r0/(4*hbar^2), not its relative-energy
counterpart. The reported 0.942/MeV slope and (2.71 +/- 0.13)*10^-13 cm range
are approximate measurements, not exact physical constants.

The line was drawn with selected Ragan-Kanne-Taschek low-energy and Blair
et al. high-end low-energy points. Herb et al. supply separate agreement.
Bethe explicitly discusses the off-line Hafstad-Heydenburg-Tuve data; the
selected-sample contract does not assert that all historical points fit.
Finite calibration and held-out validation are reconstructed data selections,
not statistical independence or a continuum error theorem. Point-error,
slope-error and rounding bounds remain explicit empirical inputs.

Wilson's higher-energy deviation is within the quoted error, whereas the
Dearnley point is off the line in the concentrated/square-well direction.
The latter exceeds the expected square-well departure, reported as roughly
fourfold; the refinement does not independently certify that ratio. The
excluded explanation concerns a tensor-force effect on P waves. Direction,
exclusion and unresolved explanation are not collapsed into potential-shape
determination or disagreement of every higher-energy measurement.

Section VII uses the same fitted intercept as Figure 3. The formal charge
readout now consumes that intercept directly, retaining a separate bound
against the true zero-energy intercept. No literal k=0 substitution into
the singular positive-energy Coulomb formula establishes this extrapolation.

The new controls have actual measured-phase source functions, laboratory
kinematics and unitary relative S matrices at positive energy. Their finite
samples, opposite actual curvatures, intervening discrepancy and factor-two
conversion error test logical sufficiency only. They are not historical
measurements or realizations by one fixed nuclear potential. The original
PDF and its checksum are unchanged.

## Triplet Intensity and Binding Sensitivity Reading

The original printed pp. 38-41 were rechecked, with visual inspection of
pp. 40-41, against Blatt-Jackson p. 28. Bethe (20c) reports the squared
quantity `(3*a_t+a_s)^2`. Blatt-Jackson (6.6) uses the signed coherent
amplitude `f=(3*a_t+a_s)/2`, and (6.8) reports negative central values.
Consequently the squared readout is `4*f^2`, not `f` or `f^2`.
The signs `a_t>0` and `a_s<0` alone do not fix the sign of `f`.

The Lean decoder explicitly selects `f<=0`. Its exact record-determination
theorem applies to that restricted set of alternatives. The pairs `(1,-7)`
and `(3,-5)` have the same free cross section and parahydrogen squared
quantity while giving opposite coherent signs and different triplet lengths.
They test information loss, not physical realizability by a nuclear potential.
A common positive binding momentum and positive algebraically inferred ranges
do not remove this ambiguity; the examples do not assert a weak-range regime.
This does not claim that the original authors lacked other sign information.

Equation (19)'s first equality determines the bound-energy overlap range
`rho(0,-epsilon)`. Replacing it by `r0` is a distinct approximation. The new
paper join consumes the actual reciprocal-length identification, negative-energy
radial comparison, bound-state relation, and a separate replacement-error bound.
Finite measurement errors are not replaced by exact physical values.

Equation (25) visibly prints `1/gamma=4.332*(1+epsilon1/2)*10^-13 cm`.
With mass and hbar fixed, (2) and (20a) instead give the local radius slope
`-R0/2`. The Lean file preserves the printed plus sign and proves this
conditional first-order incompatibility; it does not declare an approved
erratum. Propagating the two radius slopes into the inverse range formula
at `R0=4.332`, `a_t=5.28` gives opposite signs. The fixed-mass sign agrees
with (27), but its exact nominal coefficient is not identified with the
printed rounded `2.7`. The affine source uncertainties are not asserted as
exact finite-change laws or rigorous confidence intervals. The original PDFs
and their checksums remain unchanged; human semantic review is pending.
