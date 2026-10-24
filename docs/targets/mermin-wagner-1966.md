# Mermin-Wagner 1966 Formalization Target

## Primary Source

N. D. Mermin and H. Wagner, *Absence of Ferromagnetism or
Antiferromagnetism in One- or Two-Dimensional Isotropic Heisenberg Models*,
*Physical Review Letters* **17** (1966), 1133-1136.

The original APS article is archived as:

- `references/paradigm/condensed-matter/mermin-wagner-1966/mermin-wagner-1966.pdf`
- DOI `10.1103/PhysRevLett.17.1133`
- SHA-256
  `03e3ba6c8de44ef73731180bde30defa92baa8a622d22e8573a5fa60a111d5dd`

No author TeX is known. Source anchors use original journal pagination.

The author's original erratum, *Physical Review Letters* **17**, 1307
(26 December 1966), is also archived:

- `references/paradigm/condensed-matter/mermin-wagner-1966/mermin-wagner-1966-erratum.pdf`
- DOI `10.1103/PhysRevLett.17.1307`
- SHA-256 `f99e19fd6dfef67cf3f0a059b1f9feb6f30a6eddcb82f64cba81d43618f1033c`

It corrects the extra field factor in (2), the squared magnetic numerator
and exchange Fourier argument in (8), the spin-pair arguments and signs in
(9), the real-space omega sum, and the positive square-root arctangent
argument in (14). Corrected expressions cite the erratum, not just the
uncorrected pages. The original article is preserved unchanged.

## Required Formal Content

`PhysicsLogic/Papers/MerminWagner1966.lean` must distinguish and connect:

1. positive temperature, dimension one or two, isotropic spin-S exchange,
   spin density, and the first-Brillouin-zone scale;
2. finite range from the strictly weaker sufficient condition that the
   exchange second moment converges;
3. compatible even periodic Bravais boxes, the dimension-correct lattice
   origin `J([0, ..., 0]) = 0`, `J(-R) = J(R)`, first-Brillouin-zone
   restriction, noncommuting finite spin matrices, the spin-S Casimir,
   ladder operators, the exact exchange-plus-ordering-field Heisenberg
   Hamiltonian (7), both forward and inverse spin and exchange Fourier
   transforms, and the uniform `K = 0` ferromagnetic channel from the
   alternating two-sublattice antiferromagnetic channel;
4. the exact finite Gibbs partition function, positive-temperature
   `beta = 1/(k_B T)`, normalized Boltzmann energy-eigenstate weights,
   thermal operator trace, spectral inner product with equal-energy pairs
   omitted, coefficient bound, Schwarz inequality, equation-(6) commutator
   identities, the selected `C = S_+(k)` and `A = S_-(-k-K)`, and the
   separately evaluated scalar thermal readouts entering the Bogoliubov
   inequality;
5. the specialized finite mode estimate, strictly positive denominator,
   second-moment denominator bound, and spin sum rule in equations (8)-(10);
6. the uniform finite-volume infrared estimate (11), including its actual
   finite inputs, from the separate thermodynamic preservation bridge;
7. the infinite-volume infrared integral and spin-density factor in (12);
8. the two-dimensional logarithmic bound (13), the one-dimensional
   arctangent bound (14), and the source scale
   `omega = S(S+1) k_0^2 sum_R R^2 |J(R)|`;
9. the distinct small-field scalings
   `T^(-1/2) |log |h||^(-1/2)` and `T^(-2/3) |h|^(1/3)` in (1)-(2);
10. actual convergence of finite magnetizations to the thermodynamic readout,
    followed by suppression and identification of the small-field limit;
11. separate ferromagnetic and antiferromagnetic absence conclusions and the
    corresponding obstruction to spontaneous spin-rotation breaking;
12. the source's precise anisotropic exception `J_y = J_z != J_x` with an
    aligning field in the z direction, without extrapolating to generic
    anisotropy;
13. the fact that zero magnetic order does not exclude divergent
    susceptibility or other transitions, and the source's separate
    crystalline and classical-spin comparisons.

Finite range is formalized by quantifying over every lattice displacement of
the selected dimension and requiring `J(R) = 0` whenever `|R|^2` exceeds the
square of the reported interaction radius. The weaker footnote-7 alternative
is an actual Lean `HasSum` of `|R|^2 * |J(R)|` to the reported exchange
second moment; neither condition is an uninterpreted physical predicate.
Independent inhabited countermodels distinguish a positive radius label from
genuine exchange-support cutoff and a nonnegative reported moment from the
actual weighted lattice sum. Both conditions remain explicit in the
two-channel no-order theorem and the source-scope fidelity interpretation.
The reported exchange moment must equal that actual sum in the finite-range
branch too. Finite support does not validate an independently assigned moment.

The periodic Bravais box, J(0) = 0, J(-R) = J(R), and
first-Brillouin-zone restriction remain the source's original selected
lattice hypotheses, now interpreted by their actual dimension-indexed
displacements and finite reciprocal vectors.

The original `J(0)` assumption is now a dimension-indexed zero displacement;
the former empty-list test was physically wrong in one and two dimensions.
An inhabited countermodel has `J([])=0` but `J([0,0])=1`. Seven further
independent boundaries separate a finite box from its noncommutative spin
algebra, a reciprocal-lattice label from the actual Fourier transform, a
periodic-box label from Hamiltonian (7), a positive partition function from
Boltzmann weights, a Gibbs ensemble from exclusion of equal-energy spectral
pairs, a selected reciprocal mode from the raising/lowering operator choice,
and that operator choice from its actual thermal scalar readouts. Explicit
spin-half matrices satisfy the noncommuting source algebra and Casimir;
a separate one-state Gibbs ensemble proves that the thermal assumptions are
inhabited rather than mere proposition names.

## Field Response Refinement

The infrared-calculation input supplies the dimension-specific inequalities,
not their zero-field limit. Each small-field estimate has a radius and one
coefficient, both strictly positive, before quantification over the field.
Lean derives suppression at the selected positive temperature, then uses
the actual successive-limit relation to identify spontaneous magnetization.
This does not assert uniform constants across a family of temperatures.

The finite selected readouts explicitly identify `m_N` with the thermal
`S_z(K)` mean divided by `N`, the double commutator with four times the mode
denominator, and the squared commutator mean with `4 N^2 m_N^2`. The actual
Bogoliubov inequality and denominator positivity then imply the scalar
mode estimate. The full finite operator identities, wave-vector-to-magnitude
coverage, spin-sum calculation, and integral evaluation are still explicit
inputs, not reconstructed microscopic dynamics.

Equations (13)-(14) retain their positive-omega and nonzero-field domain.
Multiplying by denominators does not justify extending either ratio formula
to zero exchange. A normalized noninteracting spin-half readout has zero
omega and zero spontaneous limit but positive magnetization at every
positive field. The denominator upper estimate uses its nonstrict closure
so the zero-mode equality is not excluded; the original strict signs and
the author's corrections remain separately identified.

`DivergentSusceptibilityAt` and `FiniteSusceptibilityAt` require an actual
`HasDerivAt` witness eventually as the positive field approaches zero, then
an infinite or finite limit of that same derivative. They never infer
response from the totalized value of `deriv` at a nondifferentiable point.
The bounded odd function with positive-field form
`sqrt(h)/(4*(1+sqrt(h)))` satisfies both corrected bounds at temperature one,
has zero positive-field limit, and has derivative
`1/(8*sqrt(h)*(1+sqrt(h))^2)` tending to infinity. It is a response-level
consistency witness, not a constructed short-range Heisenberg Hamiltonian.

Twenty-three inhabited fidelity boundaries now include actual finite-versus-
divergent susceptibility, zero-temperature failure, field-dependent rather
than common coefficients, the uncorrected extra field factor, and the
zero-exchange domain. The independent client supplies
`m(h)=h/(3*(1+|h|))` at temperature three, proves both estimates, reuses
both zero-limit deductions, and computes finite susceptibility one-third.
Its audited proof dependencies contain no production diagnostic witnesses.
This remains a paper-local API test, not a new framework or external paper.

## Shared-Layer Decision

The formalization uses four foundation paradigms directly.
`ThermodynamicLimit` forces the finite-family, uniformity, limit relation,
and preservation bridge to remain distinct. `ScaleAndRegime` records the
restricted source scope. Its `ScopedArgumentContext` also separates the
isotropic argument's complete premises from its no-order conclusion. The
checked argument is sound under the actual finite-volume, infrared, and
ordered-limit inputs. The original p. 1135 axial exception can establish
the same conclusion through its separate calculation even though
`J_y = J_z != J_x` rejects the isotropic premises. An inhabited axial
parameter/readout control makes this distinction concrete; it is not a
construction of an entire anisotropic Heisenberg ensemble. Failure of these
sufficient premises is not a refutation of no order, and does not alone
establish inconclusiveness over a class of systems. `SymmetryBreakingAndAnomaly` supplies the semantic
meaning of spontaneous spin-rotation breaking, whose failure follows only
after the magnetic order parameter vanishes.

`Paradigm/OrderedLimits.lean` records that the thermodynamic limit precedes
the positive small-field limit. Its observable-family interface now requires
actual `m_N(h) -> m_infinity(h)` as `N -> infinity`, eventually for `h -> 0+`,
and then `m_infinity(h) -> m_sp`. Both approach filters are nontrivial. The
thermodynamic-transfer and spontaneous-limit inputs retain this inner limit;
the magnetic-suppression step returns its outer limit directly rather than
manufacturing a thermodynamic realization from it.

A normalized two-orientation control has `m_N(0)=0` for every finite `N`,
but volume-then-field limit one and reverse limit zero. It is not a
short-range low-dimensional Heisenberg model satisfying the source's full
hypotheses. A separate noninteracting spin-half readout has actual normalized
weights and both mathematical orders equal to zero, while only the source's
volume-then-field order is certified. This readout does not construct every
finite lattice operator in the full route. Independently assigning finite
values zero and thermodynamic values one fails the actual inner-limit
contract. Source noncertification is not mathematical nonexistence or
noncommutation.

The active generalized-global-symmetry target independently realizes the
narrow pattern "charged order parameter plus infrared suppression implies an
unbroken symmetry." This earns
`Framework.InfraredOrderSuppression`: three clients construct an exact shared
model, its actual setup and suppression, the physical no-breaking bridge,
the established result, source-sensitive structural explanation, and explicit
theory/model/world transfer. Mermin-Wagner's source token retains its
finite-volume Bogoliubov packages, thermodynamic transfer, infrared bounds,
and ordered small-field limit; the completed shared endpoint cannot recreate
that provenance. The
higher-form Coulomb expectation law is not the Bogoliubov/Fourier
calculation here. Finite spin modes, exchange moments, Brillouin-zone
integrals, higher-form degree, Wilson loops, and Coulomb potentials stay
paper-local.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- Both source routes terminate in checked Lean certificates with exhaustive
  semantic realization.
- The magnetic route consumes its actual scope, ordering channels, operator
  averages, inequality calculation, finite-mode inputs, finite estimate,
  thermodynamic bridge, infrared calculation, and spontaneous-limit input.
- Equations (3), (8)-(14), and the distinct small-field bounds remain visible
  in value-bearing proposition definitions rather than named truth tables.
- Equation (7), both spin/exchange Fourier transform pairs, the finite Gibbs
  trace, spectral inner product, omitted degenerate pairs, equations (4)-(6),
  and the selected ladder operators are actual matrix-valued Lean relations.
- The certified ordering atom retains the dimension-correct zero exchange,
  full Hamiltonian, spin algebra, and Fourier transforms; the certified
  operator-average atom retains Gibbs weights, spectral identities, and the
  selected thermal readouts.
- Finite zero-field magnetization alone cannot establish thermodynamic
  no-order: a common normalized family exhibits distinct actual orders.
- The thermodynamic and spontaneous inputs retain actual successive limits;
  independent assignments to finite and infinite descriptions do not suffice.
- The source-selected thermodynamic-then-zero-field order does not certify
  its reversed order or assert a physical noncommutation result.
- The isotropic theorem does not silently extend to generic anisotropy; the
  `J_y = J_z != J_x` case remains an independently supplied calculation.
- Magnetic no-order does not erase crystalline order, other order, or
  divergent susceptibility, and the separate classical-spin statement is not
  inferred merely from the name of a spin parameter.
- The vanishing field limit is derived from the two estimates, not included
  in the imported infrared-calculation premise or an assigned response flag.
- The exact derivative and its limit discriminate finite from divergent
  susceptibility while retaining actual vanishing magnetization.
- Both original primary artifacts are checked, corrected formulas cite the
  erratum, and weakened-domain or quantifier changes have regression tests.
- The original source checksum, policy, build, formal-logic, and axiom audits
  pass with no unfinished proof or custom axiom.
