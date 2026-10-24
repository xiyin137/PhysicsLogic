# Fermi-Pasta-Ulam 1955 Primary Source

Enrico Fermi, John Pasta, and Stanislaw Ulam, *Studies of Nonlinear Problems*,
Los Alamos report LA-1940, May 1955.

## Archived Files

- `fermi-pasta-ulam-1955.pdf`: a scan of the original report as reprinted in
  volume 2 of *Collected Papers of Enrico Fermi*. The scan identifies the
  original title, authors, report number, and May 1955 date.
- `fermi-pasta-ulam-1955-la1940-original.pdf`: the 22-page original LA-1940
  typescript scan from the US Department of Energy's OSTI archive. Report
  page numbers are printed separately from PDF page numbers.

## Download Location

- University-hosted scan:
  `https://web.physics.utah.edu/~detar/phys6720/handouts/fpu/FermiCollectedPapers1965.pdf`
- Original typescript:
  `https://www.osti.gov/servlets/purl/4376203`

The university hosting server presented an expired TLS certificate. The archived
bytes were downloaded from that university URL without changing the content.

## Checksum

```text
c86a1114a5fb6b619b34f90d8dfcfb661afb737e5691e13d5b3a4642c7e6f906  fermi-pasta-ulam-1955.pdf
3155813b1851da4fa6fba5818986718b197d68873d38965f3cd7489c14f396f1  fermi-pasta-ulam-1955-la1940-original.pdf
```

The report is used narrowly: it records the finite nonlinear chain, numerical
protocol and checks, failure of the anticipated rapid equipartition,
near-return of energy to the initially excited mode, and the authors'
quasi-state conjecture. The formalization uses the original report on reprint
pages 979-988, not Ulam's later introductory note on pages 977-978. It is not
treated as an exact recurrence theorem, a proof of asymptotic nonergodicity,
or a universal theorem against thermalization.

## Integration clock reread

The original Figure 1 caption on reprint p. 982 gives `(delta-t)^2 = 1/8`,
not `delta-t = 1/8`. The final paragraph on p. 987 explicitly distinguishes
the computational-cycle duration `delta-t` from its square printed in the
captions, which enters the acceleration computation. Both complete pages
were visually inspected in the archived scan.

The formalization now keeps a positive step with square `1/8` and computes
elapsed simulation time from the actual executed count. The original
approximate 30,000-cycle report is not promoted to an exact count or duration.
The 30,017-cycle contrast is a constructed diagnostic, not original run data.
This corrects a transcription in the formalization; the original paper and
its archived bytes are unchanged.

## Modal-history and validation reread

Reprint pp. 979-981 and 984-988 were visually reread on 2026-08-28.
The modal energy in the second (5a) display contains both kinetic and linear
potential parts. Figure 9 instead plots finite averages of kinetic energy,
with the sum running from cycle 1 through nu. Its numbered curves use mode
indices 1,3,5,7 and refer to the Figure 6 broken-linear case, not to every
run in the report. Figure 6 gives effective N=16, squared step 2^-6, a
cutoff of 2^-5+2^-7 of maximum amplitude, and a 25-percent outer slope
increase. Page 988 supplies the unit-amplitude convention.

The formalization retains an explicit active mode set, separate from
reported point counts and plotted-curve counts. Mean energies, tail bounds,
and equipartition tests use its actual membership. The numerical phase
samples, Fourier-calculation inputs, and continuous equation-(1) model are
not identified by definition. A complete coordinate-equivalence theorem
relating the printed Fourier denominator to the fixed-end indexing remains
a separate obligation.

Page 986 reports linear control runs only in some cases, accurate within
one percent or so after ten thousand or more cycles. It does not give an
exact error norm, a complete per-run control log, or a one-percent tolerance
for total-energy drift. The selected-control interface therefore has actual
harmonic reference functions, explicit comparison/rounding budgets, and
optional availability. Those budgets are model inputs, not new numerical
measurements attributed to the paper. The energy check has its own budget.
Page 979 describes a small nonlinear force, for example of order one tenth;
it does not assert an exact common ratio. The formalized bound now applies
to an actual bond-force function and the initial displacement scale.

The original mixing assessment and quasi-state suggestion remain distinct
interpretive and conjectural inputs. The Figure 9 numerical test is checked
independently of them. Constructed conserved-energy phase records show the
scope of finite observations; a separate harmonic flow tests energy return
versus state return. They are not reconstructions or solutions of the
nonlinear FPU simulation. The original PDF and checksum are unchanged.

## Coordinate and normalization audit

The complete original pp. 979-981 were visually reread on 2026-08-28, with
the Figure 6 caption and p. 988 conventions retained from the preceding
review. The caption says effective N=16; the earlier formalization's equation
identifying that report with active-mode cardinality is removed. The source
does not itself provide the coordinate dictionary needed for that equation.

The sine sum in (4) literally uses denominator N and lists modes through N.
It has a zero terminal mode and a terminal-coordinate null direction if
all N coordinates are free. A sine profile obeying the boundary at N need
not obey one at N+1. Thus the previously chosen continuous interior-count
endpoint convention cannot silently be identified with a complete inverse
of the printed transform. The displayed equations and archived source have
not been changed or attributed a modern corrected indexing.

The unnormalized coefficients and the first (5a) particle expression also
need care in total-energy accounting. For a separate unit-mass fixed-end
convention with endpoint span B, kinetic and spring Parseval calculations
give H_linear=(2/B)*sum E_raw. A B=4 phase with a central velocity impulse
has raw modal total one and Hamiltonian one half; a central displacement
impulse has printed per-particle sum two and Hamiltonian one. These are
checked diagnostic states, not historical numerical measurements. The
formalization keeps a positive energy conversion explicit and also requires
the same Fourier map on the sampled velocities. The source's relative
one-percent return is invariant under a common positive conversion, whereas
an absolute plotted bound is not invariant without converting its units.

## Long-Time and Quasi-State Reading

The complete original reprint pp. 986-987 were visually reread on
2026-08-28. Page 986 distinguishes elapsed computational cycles from the
characteristic periods of the corresponding linear problem and describes
an order of several hundred periods, not a universal exact threshold.
The formal observation contract now computes a selected reference-mode
period and compares the physical clock with a declared threshold.

Page 987 invokes the positive-matrix Frobenius-Perron theorem as an analogy.
It asserts convergence of directions, not raw vectors. The eigenvector's
uniqueness is represented after normalization; positive rescalings are not
distinct invariant directions. A strictly positive all-ones matrix checks
that distinction with actual growing iterates.

The nonlinear proposal first states that each cone has finitely many
possible limiting occupation fractions, then describes one finite partition
of initial directions valid for every cone. These quantifier orders are not
equivalent. Actual quadratic iterates and membership sums now represent
both claims, with every nonvanishing initial orbit retained. A weak radial
quadratic map has only zero-or-one cone limits but no common finite
partition. This is a diagnostic of the stated implication, not an asserted
FPU return map or a refutation of quasi-states for some restricted class.
Neither the matrix theorem nor finite numerical evidence removes the
nonlinear conjectural input. The source PDF is unchanged.

## Original Typescript and Force-Derived Energy Review

The original LA-1940 typescript was archived and compared with the reprint
on 2026-09-01. Complete original pp. 4-6 and 9 were visually inspected.
The original labels the two energy displays (5a) and (5b); the reprint
duplicates (5a). Their formulas agree. This corrects the earlier statement
that the duplicated label was present in the original typescript; neither
formula nor the unresolved endpoint/normalization convention is silently
corrected. The original Figure 6 caption also specifies the 25-percent
increase in the outer broken-linear slope.

The bond-force primitives give r^2/2 + alpha*r^3/3, r^2/2 + beta*r^4/4,
or the continuous squared-hinge potential for the broken-linear case.
The fixed-end Hamiltonian uses actual recorded positions and velocities,
unit masses, and each bond once. Lean checks that its local potential
gradient gives equation (1)'s force, using the same parameters.

Original p. 9 reports a check of the quantity representing total energy.
It does not specify the complete energy-evaluation algorithm, an exact
drift tolerance, or an ODE error norm. The formalization therefore retains
explicit coordinate identification and separate linear/nonlinear component
evaluation errors. If the readout drift is at most epsilon*R_0 and the
energy-evaluation errors are delta_n and delta_0, the Hamiltonian drift of
the sampled states is bounded by epsilon*R_0 + delta_n + delta_0. The
relative physical bound requires a resolved positive reference energy.
None of these evaluation bounds certifies distance to an exact trajectory.

The numerical validation route now requires these physical energy checks.
Constructed controls distinguish equal modal energies from equal nonlinear
Hamiltonians, energy conservation from equations of motion, cancellation
of nonlinear potential from weak bond forces, and finite or initial checks
from later-time conclusions. A separate zero-energy control rejects physical
relative-error normalization from an unresolved positive readout, even though
Lean's totalized fraction evaluates to zero. The independent cubic-chain client uses three
moving sites and beta=1/8, not a historical FPU run or a shared-framework
extraction earned by a second paper. The reprint's archived bytes are unchanged.

## Continuous Energy-Balance Review

Complete original LA-1940 pp. 4-6 and 9 were visually reread on 2026-09-04.
The fixed-end force equations and the numerical energy check are distinct
claims. The continuous formalization now derives the boundary-work identity
from actual position/velocity derivatives and the same force primitives.
The endpoint velocities vanish for the selected equation-(1) model, yielding
conservation of its full nonlinear Hamiltonian on every solution interval.
This is the mathematical basis of an energy diagnostic, not an inference
from numerical energy constancy to a correct continuous trajectory.

The driven-boundary and one-site moving/frozen examples are constructed
scope tests. Neither the endpoint indexing nor the printed modal-energy
normalization is silently changed, and the archived source bytes are unchanged.
