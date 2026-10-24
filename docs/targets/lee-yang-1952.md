# Lee and Yang 1952 Formalization Target

## Primary sources

C. N. Yang and T. D. Lee,
*Statistical Theory of Equations of State and Phase Transitions. I. Theory of
Condensation*, Physical Review 87 (1952), 404-409, and T. D. Lee and
C. N. Yang, *Statistical Theory of Equations of State and Phase Transitions.
II. Lattice Gas and Ising Model*, Physical Review 87 (1952), 410-419.

The archived original journal PDFs are:

- `references/paradigm/statistical-mechanics/lee-yang-1952/lee-yang-1952-part-i.pdf`
- `references/paradigm/statistical-mechanics/lee-yang-1952/lee-yang-1952-part-ii.pdf`

## Required formal content

`PhysicsLogic/Papers/LeeYang1952.lean` must distinguish:

1. finite-volume grand partition polynomials from the infinite-volume
   thermodynamic description, retaining Part I equation (4) as the finite
   complex polynomial `g_V(y) = sum_{N=0}^M Q_N y^N / N!`, the positive
   coefficient statement, and equation (8) identifying finite roots with
   `g_V(y)=0`;
2. the actual positive real value represented by a physical activity label,
   strict positivity of every printed finite-polynomial coefficient and term,
   derived absence of positive-real finite zeros, and the separate existence
   of the pressure limit;
3. a zero-free complex region from the separate calculation establishing
   limiting analyticity and derivative interchange;
4. analytic pressure and density from the physical bridge identifying a
   single phase;
5. a phase transition from the theorem that it requires finite zeros to
   accumulate nonvacuously on the positive activity axis, with an actual
   containing region and eventual zeros in every containing region;
6. zero accumulation from the separate bridges to a limiting singularity and
   a physical phase boundary;
7. pressure continuity from the generally discontinuous density behavior at
   condensation;
8. the Ising-lattice-gas dictionary from the existence of a transition in
   either description;
9. a nonempty finite grand-partition root family and the source's quantified
   `Re(z)^2 + Im(z)^2 = 1` theorem for every actual polynomial root, distinct
   from accumulation at the physical point;
10. localization of every possible ferromagnetic transition at unit activity
    from proof that a transition exists there;
11. the one-dimensional circle theorem specialization from the exact root
    gap that excludes positive-axis accumulation;
12. the exact two-dimensional Ising calculation from transport of its
    transition to the lattice gas;
13. the qualified shrinking-lattice continuum claim from the unresolved
    finite-field solution and full root distribution.

## Shared infrastructure

The paper realizes the existing
`Paradigm/ThermodynamicLimit.lean` distinction between regular finite stages,
the possibly vacuous universal neighborhood law, nonvacuous exceptional-point
accumulation, a singular limit, and a phase-boundary interpretation. Together
with Biskup, Borgs, Chayes, and Kotecky 2004, it now
realizes the narrower shared
`Framework/PartitionZeroPhaseBoundary.lean` interface: a regular finite
partition family, physical-boundary-to-zero-accumulation calculation,
zero-accumulation-to-limiting-singularity calculation, and a separate
singularity-to-phase-boundary bridge.

The finite polynomial setup, positive-activity interpretation, actual
positive-coefficient polynomial proof, zero-free analyticity theorem, circle
theorem, Ising-lattice-gas dictionary, and exact root-density statements
remain paper-local. Part I, p. 405, is implemented as a genuine Lean
derivation: positive physical activity is connected to its strictly positive
real complex value; every term `Q_N y^N / N!` is positive; the nonempty finite
sum is therefore positive; its complex value is nonzero; and equation (8)
then excludes a finite root. The finite setup does not assume the conclusion.
The shared framework does not identify Lee-Yang's positive-activity route
with BBCKK's contour and metastable-phase machinery.

Part II, p. 414, is represented at the same value level. Unit-circle membership
means that the actual complex activity has `Re(z)^2 + Im(z)^2 = 1`. The circle
theorem retains an existing finite grand-partition root and quantifies over
every activity whose finite polynomial value vanishes; each such root must be
represented by the finite-zero relation and lie on the actual complex unit
circle. Ferromagnetic interaction and the imported circle-theorem calculation
remain separate premises. The one-dimensional specialization inherits the
same nonempty, value-level result without acquiring a phase transition.

The source map keeps three logically different Part I inputs as sibling
contracts: the finite-to-infinite pressure-limit calculation, one selected
zero-free region witnessing analyticity and a single phase, and the universal
transition-to-zero-accumulation theorem. The selected analytic witness does
not prove the global transition criterion. Every substantive result step in
`Coverage.lean` reconstructs exactly its declared `ClaimsHold` premises, and
dependent routes receive only the exact `routeDependencyIds` bundle computed
from the source graph. The raw all-routes theorem starts from paper-local
physics contracts rather than assuming completed route certificates.

The paper's
`transition_route_exhibits_nonvacuous_shared_partition_zero_phase_boundary`
adapter uses Part I, p. 406, exactly conditionally: the localization route is
combined with an explicit actual selected transition before it exposes the
shared direct nonvacuous boundary, zero-accumulation, and limiting-singularity
proposition. The localization criterion alone still does not prove that a
transition exists, and Part II's circle theorem remains paper-local.

`transition_source_inputs_realize_structural_partition_zero_accumulation_explanation`
uses the positive activity, inhabited finite regular family, localization
calculation, accumulation-to-singularity bridge, and actual selected
transition to realize the ordinary one-way explanation. The typed
`transitionLocalizationAtPositiveActivity` relation then reconstructs that
same raw route and yields the stronger source-sensitive explanation. Neither
uses the converse singularity-to-transition bridge, an established shared
endpoint, or the ordinary explanation as source evidence.

The paper constructs a named shared model retaining the selected activity,
region, finite and limiting descriptions, and all eight relation families,
then proves exact retention by reduction. Shared theory/model/world grounding
uses the paper's inhabited finite-volume setup, positive physical activity,
containing selected region, finite definition and regularity, plus explicit
theory-use, representation, and conditional transfer bridges. It does not
consume transition localization, a phase boundary, zero accumulation,
limiting singularity, either physical phase-boundary bridge, or an established
correspondence.

The reduced countermodels retain the source's quantitative distinctions. A
degree-one finite polynomial has positive constant and linear coefficients
but fails the printed grand-partition/root equations. The positive-coefficient
polynomial `1 + y` still vanishes at `y = -1` when that negative physical
value is merely mislabeled positive, so the value-level activity bridge is
indispensable. The positive-coefficient polynomial `z^2 + 3z + 2` has the
unit-circle root `-1` and the off-circle root `-2`, so positivity and one
selected circle root do not imply the ferromagnetic theorem for every root.
The constant polynomial `1` satisfies a universal claim about all its roots
vacuously while having no finite root, establishing why the source-faithful
theorem retains a separate inhabited-root witness. Two explicit
unit-circle zeros stay separated from the positive physical point; a
localized activity has zero density jump; equivalent gas/condensed density
descriptions agree without a transition; regular finite derivatives coexist
with unequal limiting densities; and zero accumulation with equal limiting
densities supplies no physical transition. No enum, empty-list, or `Unit`
truth table replaces these value-level non-implications.

## Acceptance criteria

### Square-Lattice Applicability

Part II, p. 412, section III specifies a square lattice with uniform
nearest-neighbor interaction; footnote 4 distinguishes its coordination from
other lattices. The exact input now requires actual geometry rather than a
label, a uniform coupling, or a coordination number alone.

`SquareLattice.lean` equips the same finite spin sites with a coordinate
bijection to `Fin rows × Fin columns`. Its nearest-neighbor relation changes
one coordinate by one and holds the other fixed, including wrap bonds only
on selected periodic axes. `MatchesBonds` requires this relation to be
exactly the unoriented incidence of the microscopic model's actual bonds.
The builder chooses one orientation per bond; Lean checks the physical
domain and proves the site count equals the product of the lengths.

Free and periodic boundaries are independently selectable per axis.
Periodic lengths are at least three to exclude collapsed self or multiple
bonds. These rectangular representatives encode an applicability domain;
they do not attribute a finite boundary convention to the original authors.
They do not prove boundary independence or the exact solution.

`TwoDimensionalExhaustion` requires eventual agreement with these actual
graphs and divergence of both side lengths along the same volume filter.
Unbounded area alone is not sufficient. The main physical domain separately
retains a nontrivial filter, the matched temperature, and uniform interaction.

`TwoDimensionalMagnetizationConvergence` separately identifies the selected
readout with limits of the same microscopic ensemble at every nonzero field.
Its source step is anchored to Part II, p. 414, footnote 10 and the spin-gas
dictionary. The exact calculation has the explicit conditional type:
square-lattice domain, matched convergence, and subcritical regime imply
equation (47) and the positive-field spontaneous limit. Geometry does not
silently supply this convergence or the calculation. Coverage obtains each
premise from the declared source-step premises.

Three inhabited countermodels retain positive uniform couplings with an
extra diagonal, growing physical volume in a fixed-width strip, and a genuine
growing square lattice with an unmatched constant magnetization readout.
The independent client uses a 4-by-5 cylinder, tests wrap bonds, absent
diagonals and relabeling, and builds a growing cylindrical family with
different dimensions, coupling and temperature from the production witnesses.
It uses the public volume and spin-reversal APIs and rejects a bounded
constant one-half readout. Neither this client nor the diagnostic families
claim to construct the actual thermodynamic magnetization limit.

### Derived Coexistence And Root Density

`SpinReversal.lean` reconstructs Part II, p. 413, equation (21), its even/odd
field argument, and footnote 8 from the actual finite configuration ensemble.
Complementation preserves unlike bonds; simultaneous field reversal preserves
energy and Boltzmann weight. Reindexing the full sum gives even partition
function and free energy, odd magnetization, zero finite-volume magnetization
at zero field, complementary densities and the pressure offset `2H`. With a
common fugacity scale the opposite-field fugacities multiply to `sigma^2`,
not to one. These finite statements do not need ferromagnetic bond signs.

Thermodynamic symmetry is a deduction from those finite identities, convergence
of the same microscopic family, and a nontrivial volume filter. Since the
magnetization convergence contract concerns nonzero field, the resulting
oddness law is explicitly restricted to that domain. The square-lattice exact
input now supplies only the positive-field limit; field reversal derives its
negative partner inside the main coexistence theorem. Setting zero field
before the volume limit instead gives zero and cannot recover a positive
spontaneous amplitude. No arbitrary value of the limiting curve at zero is
identified with a selected broken-symmetry phase.

Three further inhabited fidelity boundaries separate a positive-field limit
from its opposite partner, a bounded odd nonzero response from spontaneous
magnetization, and finite ensemble invariance from invariance of each aligned
configuration. The diagnostic response curves are not attributed to the paper
as exact finite-field Ising solutions. Independent reuse includes a three-site
mixed-sign bond model as well as the existing positive-amplitude limit profile.

`Coexistence.lean` reconstructs the two-dimensional application from separate
inputs. The microscopic family's magnetization converges at each nonzero
field; the exact finite spin-gas identity then transports its density limit.
The volume limit precedes the one-sided zero-field limits. The zero-field
value itself is not substituted for either one-sided limit.
The designated unit activity must have actual complex value one and agree
with the same positive-temperature Boltzmann field readout. Lean derives
that its field is zero; positivity or a point named `unitActivity` is not
sufficient.

Equation (47), p. 417, is represented by its nonnegative eighth-power form:
`m^8 (1-x^2)^4 = (1+x^2)^2 (1-6x^2+x^4)`. With positive temperature,
`x=exp(-epsilon/kT)` and `0<x<sqrt(2)-1`, Lean derives `0<m<1` rather than
assuming a nonzero magnetization or a phase transition. The square-lattice
exact result remains an explicit calculation input for the selected
microscopic family; this is not a derivation of that result for arbitrary
graphs.

The angular density is a real function with nonnegative values, half-circle
integral `1/2`, and continuity at the selected angle. Equation (31) is the
actual integral with kernel `(z-cos(theta))/(z^2-2z*cos(theta)+1)`.
Its two boundary values are explicit mathematical calculation inputs,
`1/4 +/- pi*g(0)/2`, not an assumed liquid-gas density jump. At positive
temperature, positive field approaches `z=1` from inside, and negative field
from outside. Composition and uniqueness of limits give `m=2*pi*g(0)`.

Lean derives `rho_g=(1-m)/2`, `rho_l=(1+m)/2`, the constant diameter,
strictly positive and distinct phase densities, finite one-sided specific
volumes, and `rho_l-rho_g=2*pi*g(0)`. The physical interpretation of the
discontinuous magnetization as a phase transition is a separately classified
source premise, not part of the imported exact result. The source graph now
has 42 claims and 42 steps in the same nine routes.

Five countermodels distinguish positive activity from zero field,
a zero-field value from continuity, the
density jump from the full magnetization jump, equation (38)'s normalization
from its reciprocal, and the critical endpoint from strictly subcritical
coexistence. The independent client uses `x=1/3`, constructs the positive
amplitude with `m^8=175/256`, and exercises actual one-sided profiles,
densities and specific volumes. Its piecewise profile and chosen local
root-density readout are diagnostics of these public deductions, not an
independent construction of the infinite square-lattice ensemble or a proof
of the angular-integral boundary calculation.

The original p. 417 prose following (49) describes the quoted magnetizations
as `g(theta)/(2*pi)`. This conflicts with the printed p. 415 equation (38),
the normalized integral (29), and the density relation (37). The Lean
normalization follows those numbered equations and records the discrepancy
instead of silently adopting the incompatible prose factor.

### Activity Coordinates

The Part I configurational polynomial uses raw gas fugacity `y`. Part II's
circle theorem instead uses `z = exp(-2H/(kT))`, with
`y = sigma*z` and `sigma = exp(-q*epsilon/(kT))` for the regular
nearest-neighbor example of coordination `q`. The displayed simple cubic
example has `q=6`; the periodic chain has `q=2`. The general framework retains
a separate scale and requires its positivity in the finite-volume setup;
it does not restrict the general circle theorem to a uniform regular lattice.
The explicit coordination formulas calibrate the relevant examples, not an
implicit choice of units that makes both activities one at zero field.

`activityValueAt` now explicitly denotes normalized `z`; `fugacityValueAt`
computes raw `y` from the description's scale. Equation (4) evaluates
the polynomial at `y`. Its positive-axis proof derives positive fugacity
through the actual rescaling. The circle theorem still constrains `z`, and
Lean derives the raw zero circle's squared radius `sigma^2`. The certified
localization atom now retains `y=sigma` as well as the normalized point.
The one-dimensional root data calibrates that scale with the same thermal
parameters used by equation (43), giving `sigma=x^2`.

An independent three-spin test uses `x=1/2`. It proves that
`1+3y+12y^2+64y^3` becomes `1+3z/4+3z^2/4+z^3` under `y=z/4`, checks an
actual complex zero, and obtains its raw squared modulus `1/16` rather than
one. The same bond weight on a cubic lattice instead has `sigma=1/64`.
Two additional fidelity boundaries reject unit raw fugacity at zero field
and an unscaled raw zero circle. The microscopic reconstruction below now
supplies the configuration, energy, pressure and density correspondence.

### Microscopic And Thermodynamic Dictionary

Part II, p. 411, equations (1)-(12), is reconstructed from finite spin
configurations and independently defined gas energies. A downward spin is
occupied, an upward spin empty. Each bond is counted once. Lean proves
`U_grand = U_Ising + N H`, reindexes the partition sum under spin
complementation, and derives `G = exp(-NH/kT) Z`, `p = -F-H`, and
`rho = (1-I)/2`. Normalized expectation transport holds for every real-valued
configuration observable, including correlations, not only mean density.
The identities do not require ferromagnetic couplings.

For arbitrary weighted lattices the chemical energy at site `i` is
`-2H - sum_incident epsilon`. A single fugacity is available precisely when
the incident energy is constant, at nonzero temperature. The regular-lattice
specialization recovers the previous activity-coordinate helper. An open
three-site chain gives an inhabited counterexample to uniform fugacity.
Other countermodels reject identical spin/gas partition functions and the
wrong spin-to-occupancy convention.

The main dictionary contract no longer assumes empirical equivalence or a
phase-transition equivalence as its conclusion. It supplies an unbounded
volume family with a nontrivial size filter, fixed interactions and positive
temperature; the existence of a free-energy limit; and explicit physical
interpretations of limiting observables and nonanalyticity. Actual finite
expectation equality then transports limits and supplies the existing
philosophy-layer empirical-equivalence theorem, with an inhabited prediction
sector. The certified prediction atom additionally exports every finite
dictionary and convergence of the actual finite pressures to `-F-H`.

Phase correspondence uses the proved invariance of analytic points under
the additive field term. Interpreting the gas in this common field chart,
connecting nonanalyticity to a physical phase label, and existence of the
required limits remain explicit inputs. No phase transition is inferred from
the finite bijection alone. Neither convergence rates nor the full root
density are obtained here. An independent four-site ring checks concrete
states, energies, weight ratios, two-point observables and public API reuse.

### Microscopic Complex Polynomial

`SpinGasPartition.lean` now constructs the normalized complex polynomial
from the very configurations used by the finite dictionary: each coefficient
is a zero-field weight and the exponent is the actual number of occupied
sites. Part II, p. 414, equations (25)-(26), follows from the field-dependent
energy decomposition. At `z=exp(-2H/kT)` it evaluates to the actual gas
ensemble sum, which is `exp(-NH/kT)` times the spin partition function.
The abstract readout used by the zero arguments is now explicitly calibrated
to this polynomial, not an unrelated complex-valued function.

For a pure pair-energy gas with constant incident bond energy `c`, Lean proves
the full complex identity `P(z)=G(sigma*z)`, where `sigma=exp(-c/kT)`.
Grouping configurations by their natural particle count gives the Part I
coefficients. The labelled integral is `n!` times the unlabelled sector
weight, so the polynomial coefficient is `Q_n/n!`. Every allowed sector has
an actual configuration; its coefficient is strictly positive because its
Boltzmann weights are positive. The certified dictionary route derives the
existing equation-four and positive-coefficient interfaces from these
microscopic quantities when the raw fugacity calibration is supplied.

The normalized construction does not require regularity or ferromagnetism.
The homogeneous raw-fugacity specialization is explicitly conditional and
does not restrict the circle theorem's general normalized-variable domain.
Two interacting-site controls distinguish normalized from raw polynomial
values and labelled integrals from sector coefficients. A separately
constructed antiferromagnetic client derives `P(z)=1+4z+z^2` and
`G(y)=1+2y+y^2/4`, checks the rescaling `y=2z`, and exhibits an actual root
off the unit circle. Positive coefficients are therefore not silently
promoted to the ferromagnetic circle theorem.

### Ferromagnetic Domain And Appendix II

The main `ferromagneticPairInteraction` is no longer an arbitrary
description-indexed predicate. It is defined by nonnegative coupling energy
on every bond of the description's actual microscopic family. The dictionary
selects the lattice-gas member of this same family map, so the sign condition
and partition polynomial cannot refer to unrelated models.

Part II, p. 414, equation (27), and Appendix II, pp. 417-419, are connected by
checked deductions. The gas pair energy is `-2epsilon`; nonnegative unlike-spin
cost is exactly nonpositive gas pair energy. At positive temperature the
factor `exp(-epsilon/kT)` lies in `(0,1]`, and the converse sign inference is
also checked. The zero-field configuration weight is the product of these
factors over bonds joining unlike spins, identifying the microscopic
polynomial with Appendix II's cut polynomial.

The general Appendix II polynomial theorem remains a named mathematical
hypothesis with its actual real factor function, absolute-value bounds,
nonempty finite domain, root existence and root-modulus output. The main
circle route derives the physical factor bounds and reconstructs its
represented roots from that theorem and explicit readout/root-lifting
calibrations. It no longer takes a label-to-circle implication as the
calculation. This finite theorem does not require a thermodynamic limit,
regular lattice, fixed coordination number or positive coupling on every
bond; zero couplings are allowed.

Three new boundaries retain that distinction: a zero bond gives factor one,
positive bond signs at negative temperature need not give bounded factors,
and a net attractive graph can contain a repulsive pair. An independent
interacting two-site client has factor `1/3` and proves the two-spin
Appendix II calculation for all real factors in `[-1,1]` before applying the
library to its microscopic polynomial. The general many-site mathematical
proof remains imported, not silently supplied by a stored conclusion.

### Fixed-Temperature One-Dimensional Roots

Part II, p. 416, equations (43)-(44), now supplies the actual closed-chain
formula, not an assumed absence of accumulation. The selected positive
interaction energy and positive thermal energy give
`x = exp(-epsilon/(kT))` with `0 < x < 1`. Every represented finite root is
identified with an actual partition zero and has an admissible index
`1 <= j`, `2j <= N+1` in
`Re(z) = -x^2 + (1-x^2) cos(pi(2j-1)/N)`.

The circle theorem and that formula derive
`normSq(z-y) >= 4*y*x^2` for every positive real physical activity `y`.
This is uniform in chain length at the same temperature. The region
interface must resolve actual complex neighborhoods; the proof uses its
small containing region and the paradigm's actual finite-zero witness to
contradict accumulation. A named root-arc relation and a no-accumulation
conclusion are no longer fields or outputs of the imported calculation.
The existing transition-to-accumulation interpretation is still separate.

Both conjugate arc endpoints retain equation (44), with checked unit modulus
and exact squared distance `4*x^2` from one. Every factor in `(0,1)` has a
positive-temperature realization with interaction energy fixed to one.
There is no common positive endpoint gap over these temperatures; the formal
`x=0` endpoint lies at one. This does not assert a positive-temperature
transition or evaluate the totalized thermal formula at zero temperature.
Real-part root data alone also need not put a root on the unit circle, and
an antiferromagnetic factor above one does not obey the ferromagnetic gap.

An independent three-spin client checks a genuine zero of
`z^3 + z^2/3 + z/3 + 1` at `z = 1/3 + 2*i*sqrt(2)/3` for `x=1/3`.
It derives the library's gap bounds and distinguishes the finite root's
squared distance `4/3` from the limiting arc endpoint's `4/9`.
The general transfer-matrix solution, full root-density formula, and
thermodynamic analytic continuation are not proved by this finite test.
Four new inhabited fidelity boundaries and continuous source mutations
check these qualifications. The source map's previous p. 417 citations for
this example have been corrected to p. 416.

- Both original 1952 papers anchor every substantive claim and inference.
- Every source-map route has a compile-checked semantic realization theorem.
- Source contracts enter independently; result steps recover their exact
  declared premises rather than certifying a conclusion while ignoring its
  inputs.
- The thermodynamic-limit route retains equations (4) and (8) as explicit
  value-level finite partition data and consumes them before applying the
  imported pressure-limit calculation; a named finite-polynomial predicate
  cannot substitute for the polynomial sum or zero equation.
- Positive-real finite-root exclusion is a separately sourced, checked
  conclusion derived from the actual coefficients, printed polynomial,
  root equation, and positive-real activity-value bridge; it is not an
  imported finite-setup premise.
- A positive activity label disconnected from its actual negative value does
  not exclude the explicit positive-coefficient root of `1 + y` at `y = -1`.
- The circle theorem contains an actual finite grand-partition root and
  constrains every vanishing polynomial value by its genuine complex modulus;
  neither a root label nor an empty root family can replace this content.
- Positive coefficients and one unit-circle root do not put every root on the
  unit circle; the ferromagnetic hypothesis and imported theorem are separate.
- The selected zero-free analytic region and the global
  transition-to-zero-accumulation theorem remain separate source contracts.
- Dependent semantic routes consume exact computed dependency bundles, and
  the exhaustive realization theorem is constructed from raw physics inputs.
- The thermodynamic-limit, analyticity, circle-theorem, one-dimensional, and
  two-dimensional calculations remain explicit proposition hypotheses.
- The exact Ising result reaches the lattice gas only through the explicit
  dictionary.
- The Ising/lattice-gas prediction dictionary includes at least one selected
  thermodynamic observable and a value predicted on both sides; universal
  agreement over an empty thermodynamic sector is not empirical equivalence.
- Circle location alone does not imply zero accumulation or a phase
  transition.
- A universal eventual-zero law over containing regions does not count as
  accumulation unless at least one region actually contains the selected
  activity.
- The shared named model retains every selected index and relation used by the
  route, and its retention theorem is required before route applicability.
- The shared framework has a nonvacuous finite model realizing the complete
  correspondence and direct nonvacuous result, and every selected index and
  relation directly changes that completed proposition.
- The paper-local transition adapter requires an actual transition in addition
  to the conditional p. 406 localization route.
- The source-sensitive explanation stops at accumulated zeros and limiting
  singularity; it neither consumes nor derives the converse physical bridge,
  and completed output cannot reconstruct a missing Lee-Yang derivation.
- Zero accumulation alone does not acquire physical meaning without explicit
  singularity and phase-boundary bridges.
- The output-led established result contains the actual boundary,
  zero-accumulation, and limiting-singularity propositions; grounded transfer
  consumes that result without separately supplied endpoints.
- Shared model grounding requires the inhabited selected finite-family setup
  but does not imply the partition-zero technical route or any of its physical
  outputs.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
